import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (lf 1017906985415508131) (lf 1613893) (lf 61029942616135)) (node (node (lf 1433745) (lf 1376296) (lf 1433745) (lf 1433745)) (lf 1035927981531660455) (lf 1925325) (lf 13429720636300764741676)) (node (node (lf 118207768879251) (lf 139651399532616) (lf 118207768879251) (lf 118207768879251)) (lf 130303739125925) (lf 47834326425623) (lf 8523833451)) (node (lf 270367) (lf 12349513892) (lf 12913288357932669026334) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 125907571875973) (lf 9076843046387410583718)) (node (node (lf 14026940557) (lf 100067638165556) (lf 14026940557) (lf 14026940557)) (lf 101716705222823) (lf 14027432077) (lf 69826438291503)) (node (node (lf 17593863946260) (lf 1835104) (lf 17593863946260) (lf 17593863946260)) (lf 7449468967) (lf 123709622509769) (lf 68727732019293)) (node (lf 53328528793625) (lf 106115288719513) (lf 53332622934048) (lf 3195163))) (node (node (node (lf 9740205143287027277828) (lf 117657945423896) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 99517413499013) (lf 15436792007) (lf 128108608430249)) (node (node (lf 115459056910483) (lf 117659958689846) (lf 115459056910483) (lf 115459056910483)) (lf 32438747488291) (lf 1728595) (lf 811059)) (node (lf 7969822190145161576584) (lf 35737416572945) (lf 14967070875) (lf 572024230805094494)) (node (lf 106113677910173) (lf 4362559543) (lf 7181492323) (lf 3326251))) (node (node (node (lf 42334217805837) (lf 125354795368476) (lf 42334217805837) (lf 42334217805837)) (lf 56628540137507) (lf 128106595147913) (lf 15906726059)) (node (node (lf 46732801122309) (lf 109964048269376) (lf 46732801122309) (lf 46732801122309)) (lf 1053944579064422562) (lf 51132995624981) (lf 8523800663)) (node (lf 981886983952621714) (lf 3959873587) (lf 68725718556749) (lf 3187075)) (node (lf 8265006124671624773776) (lf 11732417493144888000542) (lf 486445941139456068) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 1335429) (lf 1335429)) (lf 55528088969251) (lf 46734143692805) (lf 4353927054535982596134)) (node (node (lf 1140957193) (lf 100067101294636) (lf 1140957193) (lf 1140957193)) (lf 57727112241161) (lf 5436448837) (lf 139104127639725)) (node (node (lf 100615985488019) (lf 126458065109076) (lf 100615985488019) (lf 100615985488019)) (lf 130303739076749) (lf 531472590289027094) (lf 8255135803)) (node (lf 778271) (lf 3691307031) (lf 140202833862871) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 125908377182341) (lf 7047274597)) (node (node (lf 11879587985) (lf 116560312827956) (lf 11879587985) (lf 11879587985)) (lf 128104984289445) (lf 1062963875027648652) (lf 140203773452463)) (node (node (lf 88520954929289) (lf 1867876) (lf 88520954929289) (lf 88520954929289)) (lf 16040468655) (lf 123709622493337) (lf 68727664902236)) (node (lf 53328528777241) (lf 101716973658265) (lf 123710025179297) (lf 3211553))) (node (node (node (lf 92919001325701) (lf 138548666662936) (lf 92919001325701) (lf 92919001325701)) (lf 6641602578041397330052) (lf 44535120453641) (lf 128108541313192)) (node (node (lf 29139004465171) (lf 138550679928886) (lf 29139004465171) (lf 29139004465171)) (lf 96218878664867) (lf 6107619411) (lf 2023651)) (node (lf 10404368998033204142098) (lf 106114751783085) (lf 53332555817045) (lf 1153061709118554334)) (node (lf 123708011454623) (lf 4362526767) (lf 15504023779) (lf 3309873))) (node (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (lf 10847144912193109418018) (lf 128106595131529) (lf 15772442795)) (node (node (lf 30238247673875) (lf 125357211287616) (lf 30238247673875) (lf 30238247673875)) (lf 26941055082509) (lf 50583239802900) (lf 17114783975)) (node (lf 51129505521677) (lf 3959840787) (lf 105180088500219139439820828) (lf 3260675)) (node (lf 2617548835) (lf 1581121) (lf 486445941139210276) (lf 3162443)))) (node (node (node (node (lf 872488965) (lf 3293535) (lf 872488965) (lf 872488965)) (lf 29140078370853) (lf 11953868503918762827780) (lf 131407277777123)) (node (node (lf 3288473609) (lf 116559775957036) (lf 3288473609) (lf 3288473609)) (lf 468400752277372964) (lf 6241755205) (lf 139104127393965)) (node (node (lf 963870386419859607) (lf 123159664394326) (lf 963870386419859607) (lf 963870386419859607)) (lf 1062944631225090188) (lf 8191327264458147414166) (lf 16980598971)) (node (lf 10671579287) (lf 135252279746726) (lf 140202699612319) (lf 3195157))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 125905692565667) (lf 1630279) (lf 7047274537)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 8560081976655523119240) (lf 53331750363153) (lf 1007735)) (node (node (lf 119309428007063) (lf 138553901154406) (lf 119309428007063) (lf 119309428007063)) (lf 1071953480082866342) (lf 977398781112287384) (lf 140754468946156)) (node (lf 35736342700049) (lf 864792845361676440) (lf 1153045214564909216) (lf 3309861))) (node (node (node (lf 110511187435657) (lf 98966515908636) (lf 110511187435657) (lf 110511187435657)) (lf 8412526040113757855876) (lf 468418346611163204) (lf 7315742819)) (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (lf 129204227498147) (lf 14698586323) (lf 1859795)) (node (lf 120407194837147) (lf 106114751766673) (lf 51133398294557) (lf 141304359002305)) (node (lf 106113677893777) (lf 8523358239) (lf 15504007331) (lf 3277119))) (node (node (node (lf 112710479093893) (lf 102265856147496) (lf 112710479093893) (lf 112710479093893)) (lf 100617059377319) (lf 8560262138234951729288) (lf 68726792478821)) (node (node (lf 47832447000599) (lf 139650862661696) (lf 47832447000599) (lf 47832447000599)) (lf 3984712917445207425036) (lf 119311307530437) (lf 16577781943)) (node (lf 414347110381682700) (lf 3557179412) (lf 53332690034775) (lf 3350935)) (node (lf 2886000675) (lf 141300197695665) (lf 130307766132933) (lf 3293515)))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (lf 55528894308389) (lf 125907840344261) (lf 131407143297191)) (node (node (lf 5436219409) (lf 126455380754476) (lf 5436219409) (lf 5436219409)) (lf 97318121824421) (lf 7315496973) (lf 1135037413930401964)) (node (node (lf 13745439023113) (lf 138552827412566) (lf 13745439023113) (lf 13745439023113)) (lf 401455) (lf 9076798001593970114710) (lf 16846250171)) (node (lf 1318945) (lf 106115288719541) (lf 53332690051105) (lf 3211543))) (node (node (node (lf 40133852274697) (lf 102264782405656) (lf 40133852274697) (lf 40133852274697)) (lf 125905692598437) (lf 179227241136199) (lf 57731139051561)) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (lf 1400875) (lf 123709085556881) (lf 1007715)) (node (node (lf 828750302635278472) (lf 139654889193596) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737416622121) (lf 6376104027) (lf 2089087)) (node (lf 87045020344130017658339344) (lf 16778748074) (lf 1859683) (lf 3260711))) (node (node (node (lf 900812294115631236) (lf 109961632350236) (lf 900812294115631236) (lf 900812294115631236)) (lf 56627600613411) (lf 119310502125765) (lf 7449960491)) (node (node (lf 46732801155093) (lf 126456320278586) (lf 46732801155093) (lf 46732801155093)) (lf 129205167022243) (lf 14698569875) (lf 974951)) (node (lf 102815008776339) (lf 3691421747) (lf 53332555767837) (lf 141304291885248)) (node (lf 123705863905425) (lf 8523309103) (lf 59930162520133) (lf 3195205))) (node (node (node (lf 253969) (lf 117659019165736) (lf 253969) (lf 253969)) (lf 127005875298467) (lf 876621) (lf 68726792429613)) (node (node (lf 10256777031044749778962) (lf 125357748158536) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 97318390292645) (lf 14295908548) (lf 8523849851)) (node (lf 10738704538) (lf 12349513892) (lf 53332690001951) (lf 3326217)) (node (lf 15235063971) (lf 140750441873584) (lf 1044961022799544484) (lf 3244369))))) (node (node (node (node (node (lf 286739) (lf 3244381) (lf 286739) (lf 286739)) (lf 1351717) (lf 46734412161093) (lf 61029808365639)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 1925339) (lf 13429788191944845393964)) (node (node (lf 100615985504407) (lf 117661971955796) (lf 100615985504407) (lf 100615985504407)) (lf 130303739125901) (lf 52232641372183) (lf 8523833435)) (node (lf 6375612447) (lf 1499191) (lf 12913288357382577635358) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 125908377247941) (lf 9076870068535266164902)) (node (node (lf 10805715081) (lf 102266661453876) (lf 10805715081) (lf 10805715081)) (lf 97318121824393) (lf 15906480325) (lf 1648378493627318318)) (node (node (lf 13745371906056) (lf 138553498501216) (lf 13745371906056) (lf 13745371906056)) (lf 909359) (lf 123709622509721) (lf 68727664902236)) (node (lf 53330676293663) (lf 101717107875993) (lf 53332622835744) (lf 3244315))) (node (node (node (lf 9740205152083120300036) (lf 123155503644696) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 125906229502117) (lf 1646665) (lf 128108474212521)) (node (node (lf 15944596496403) (lf 123157516910646) (lf 15944596496403) (lf 15944596496403)) (lf 10994736874783114616866) (lf 5839167571) (lf 679987)) (node (lf 972878685320454280) (lf 11215841098488869093392) (lf 14698569883) (lf 9445881521099734106334)) (node (lf 123705863954589) (lf 4362559535) (lf 6913024035) (lf 3178801))) (node (node (node (lf 9887797112474236461060) (lf 126454307012636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10846928735012546469922) (lf 114912455598217) (lf 16040943843)) (node (node (lf 83418980732527781374738436) (lf 116561118134336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1417261) (lf 46734814781461) (lf 7986798679)) (node (lf 1286173) (lf 3691405347) (lf 51132995575837) (lf 3195139)) (node (lf 8265006124671624741008) (lf 11732696719620588290078) (lf 486445941139456036) (lf 3227975)))) (node (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (lf 29140078338083) (lf 55530236715013) (lf 4353900032388126785574)) (node (node (lf 2214731789) (lf 102266124582956) (lf 2214731789) (lf 2214731789)) (lf 26940786647049) (lf 6241787981) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 1736788) (lf 118209782145171) (lf 118209782145171)) (lf 792728653582860428) (lf 531476438915268630) (lf 17114833147)) (node (lf 10805829787) (lf 531454995955236886) (lf 123710025162911) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 99517145063587) (lf 954875284611965060) (lf 57731273498697)) (node (node (lf 14027071633) (lf 117659824472116) (lf 14027071633) (lf 14027071633)) (lf 128104984289417) (lf 1712209) (lf 139654017663206)) (node (node (lf 101715631349911) (lf 138553766936676) (lf 101715631349911) (lf 101715631349911)) (lf 11745452199) (lf 119311307448473) (lf 8389492828)) (node (lf 35736342732817) (lf 106115288604825) (lf 141302345441441) (lf 3326241))) (node (node (node (lf 110511187370117) (lf 139648178307096) (lf 110511187370117) (lf 110511187370117)) (lf 8412526040113757855906) (lf 44535120437257) (lf 128108407095464)) (node (node (lf 46731190509587) (lf 139650191573046) (lf 46731190509587) (lf 46731190509587)) (lf 102816082665643) (lf 5839151123) (lf 2023635)) (node (lf 10404369013426501148690) (lf 106114751783081) (lf 68725987057755) (lf 1153061708850118878)) (node (lf 88521223381137) (lf 4362526751) (lf 15772459235) (lf 3162431))) (node (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (lf 96218610196643) (lf 128107668906121) (lf 16846250155)) (node (node (lf 47830433718291) (lf 126456722931776) (lf 47830433718291) (lf 47830433718291)) (lf 59926672416805) (lf 46734747664404) (lf 17114783959)) (node (lf 144131132739452940) (lf 1482805) (lf 105181121531399715726917660) (lf 3285391)) (node (lf 2885984291) (lf 4362477601) (lf 130307497681093) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 24741763391493) (lf 11953940561512800755716) (lf 131407277777063)) (node (node (lf 5435957257) (lf 117659287601196) (lf 5435957257) (lf 5435957257)) (lf 468396903785332744) (lf 7315497029) (lf 1135037413930598604)) (node (node (lf 963870386419851410) (lf 125358687682646) (lf 963870386419851410) (lf 963870386419851410)) (lf 1062946280693858444) (lf 9076798002144061571222) (lf 17114816747)) (node (lf 14966579355) (lf 135252279746710) (lf 1008928926708973726) (lf 3227925))) (node (node (node (lf 40133852209157) (lf 94568200896536) (lf 40133852209157) (lf 40133852209157)) (lf 125906229436579) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 1543675923) (lf 1474612) (lf 1543675923) (lf 1543675923)) (lf 8560118005452542083208) (lf 1513254010118275088) (lf 974947)) (node (node (lf 101715631349897) (lf 139653412798566) (lf 101715631349897) (lf 101715631349897)) (lf 1450033) (lf 1008925627905540248) (lf 17181942010)) (node (lf 53328528744465) (lf 1531963) (lf 1153045214564843680) (lf 3162407))) (node (node (node (lf 110512261243017) (lf 100066027552796) (lf 110512261243017) (lf 110512261243017)) (lf 1368103) (lf 468414498119122952) (lf 7315742763)) (node (node (lf 46731190542357) (lf 117660227125306) (lf 46731190542357) (lf 46731190542357)) (lf 129205167038635) (lf 14295916691) (lf 137455464104146)) (node (lf 102814874558611) (lf 106114751733905) (lf 68725718605853) (lf 141304358772929)) (node (lf 123705863938193) (lf 3959873583) (lf 15772442787) (lf 3309887))) (node (node (node (lf 112711552835717) (lf 105564391079976) (lf 112711552835717) (lf 112711552835717)) (lf 127005338443943) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 47832446984211) (lf 116561655005256) (lf 47832446984211) (lf 47832446984211)) (lf 486415151055323148) (lf 118761551708356) (lf 16577650871)) (node (lf 88521223397517) (lf 29140413874196) (lf 69825498701915) (lf 3178761)) (node (lf 3615787041520735256611) (lf 141300197695649) (lf 130307497435301) (lf 3342667)))) (node (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (lf 55528088969221) (lf 112713432342661) (lf 9076870068535266394310)) (node (node (lf 9731940489) (lf 1409068) (lf 9731940489) (lf 9731940489)) (lf 101716168335525) (lf 3984911095072614285324) (lf 1135037413527748780)) (node (node (lf 18143619768329) (lf 139652339056726) (lf 18143619768329) (lf 18143619768329)) (lf 7449485359) (lf 123709622509781) (lf 16846119099)) (node (lf 18144022470681) (lf 101717107974313) (lf 53332689952801) (lf 3227927))) (node (node (node (lf 40134926016521) (lf 105563317338136) (lf 40134926016521) (lf 40134926016521)) (lf 99517145063557) (lf 127008023060679) (lf 7047028777)) (node (node (lf 3422740499) (lf 105565330604086) (lf 3422740499) (lf 3422740499)) (lf 32438747504683) (lf 123159329734856) (lf 1007699)) (node (lf 972865490711134344) (lf 35737416605737) (lf 6241869907) (lf 69827243663455)) (node (lf 87046200935750735069642768) (lf 16778748058) (lf 6913040483) (lf 3309863))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (lf 30239724216359) (lf 128106595147973) (lf 7181459499)) (node (node (lf 29139004465157) (lf 1523770) (lf 29139004465157) (lf 29139004465157)) (lf 1053937981860438178) (lf 981902380739747986) (lf 974935)) (node (lf 120409073901723) (lf 3959857203) (lf 68725987057741) (lf 141304291655872)) (node (lf 123708011454617) (lf 8523309087) (lf 59930162520101) (lf 3227973))) (node (node (node (lf 385041) (lf 123156577386536) (lf 385041) (lf 385041)) (lf 127005875364007) (lf 876635) (lf 59930162339885)) (node (node (lf 10256777044239291965458) (lf 126457259802696) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 97318390292621) (lf 14497259716) (lf 8389615723)) (node (lf 87971467575436) (lf 1507509) (lf 69825498701855) (lf 3178765)) (node (lf 11476983971) (lf 140750441873568) (lf 1062975421309026468) (lf 3342673))))) (node (node (node (node (node (lf 141839281831940) (lf 3277149) (lf 141839281831940) (lf 141839281831940)) (lf 24741763391523) (lf 55530505183301) (lf 61029808136231)) (node (node (lf 11678236816) (lf 139649252048936) (lf 11678236816) (lf 11678236816)) (lf 26940786663461) (lf 15705260236) (lf 139104127639781)) (node (node (lf 118208171548823) (lf 123159530176596) (lf 118208171548823) (lf 118208171548823)) (lf 97318390243469) (lf 531476438915366982) (lf 8523833403)) (node (lf 253979) (lf 3691405351) (lf 123710025195735) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3309935) (lf 13221568645) (lf 13221568645)) (lf 88255274378863047984037892) (lf 117111747289221) (lf 9076870067985174806694)) (node (node (lf 11879456905) (lf 105565196386356) (lf 11879456905) (lf 11879456905)) (lf 101716168335497) (lf 13758931085) (lf 1648386740300103726)) (node (node (lf 17593863946248) (lf 139653010145376) (lf 17593863946248) (lf 17593863946248)) (lf 11879702699) (lf 119311441666201) (lf 8389607532)) (node (lf 18143888220177) (lf 106115288703145) (lf 53332488618016) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 125354526933016) (lf 84122371432581) (lf 84122371432581)) (lf 125905692565637) (lf 44535120453701) (lf 128108541542600)) (node (node (lf 29138736029715) (lf 125356540198966) (lf 29138736029715) (lf 29138736029715)) (lf 10994736881380318609451) (lf 6107603027) (lf 549504032302579762)) (node (lf 1269787) (lf 11215908654132681342992) (lf 16846119067) (lf 1153061709118619886)) (node (lf 106113677910169) (lf 4362559519) (lf 7181459491) (lf 3211569))) (node (node (node (lf 9887797121270329483268) (lf 1277980) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10847144907794660253730) (lf 128107668906181) (lf 16846282987)) (node (node (lf 83418980840614172431630340) (lf 117660629778496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 59926672416811) (lf 51132995510293) (lf 7986798647)) (node (lf 18143888187405) (lf 3691405331) (lf 68725718556701) (lf 3227907)) (node (lf 8265006124671490523280) (lf 11732696719620319854622) (lf 468429893160960036) (lf 3260743)))) (node (node (node (node (lf 10872832132) (lf 3244383) (lf 10872832132) (lf 10872832132)) (lf 55528357404707) (lf 55531042086981) (lf 4353927054535982366758)) (node (node (lf 5435957261) (lf 105564659515436) (lf 5435957261) (lf 5435957261)) (lf 57727649128457) (lf 7315529805) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 138552693194836) (lf 118209782210711) (lf 118209782210711)) (lf 1062946280693907620) (lf 119311441649815) (lf 16980599019)) (node (lf 10805829783) (lf 135801968320663) (lf 140202833862815) (lf 3326223))) (node (node (node (lf 882795696314450053) (lf 3219847) (lf 882795696314450053) (lf 882795696314450053)) (lf 125905424130211) (lf 1026932878649892996) (lf 57731273498665)) (node (node (lf 14027202705) (lf 123157382692916) (lf 14027202705) (lf 14027202705)) (lf 6789194545579406164104) (lf 53331750395977) (lf 131407344877742)) (node (node (lf 119307817394327) (lf 139653278580836) (lf 119307817394327) (lf 119307817394327)) (lf 16040452267) (lf 123709622395033) (lf 141304224768237)) (node (lf 53328528777233) (lf 833265998702641304) (lf 1153045214564909264) (lf 3178789))) (node (node (node (lf 110512261111941) (lf 92369446043676) (lf 110512261111941) (lf 110512261111941)) (lf 8412490009117514285188) (lf 57729259970569) (lf 1925227)) (node (node (lf 46732801122323) (lf 105565599039546) (lf 46732801122323) (lf 46732801122323)) (lf 129204361732267) (lf 12470404365078758055954) (lf 2056419)) (node (lf 87421711769747) (lf 106114751766697) (lf 53332555816989) (lf 1148555360443678942)) (node (lf 106113677893785) (lf 8523358263) (lf 15369789603) (lf 3211583))) (node (node (node (lf 112710479126669) (lf 98967321215016) (lf 112710479126669) (lf 112710479126669)) (lf 100616656707747) (lf 7969930299079227113608) (lf 9224444023324234498218)) (node (node (lf 30238650343447) (lf 1572928) (lf 30238650343447) (lf 30238650343447)) (lf 216197523944275980) (lf 414377900465750036) (lf 17114783927)) (node (lf 414348759850500116) (lf 29140480991253) (lf 105181121517887267174711324) (lf 3293443)) (node (lf 3422855203) (lf 4362469408) (lf 130307497681061) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (lf 55528357437477) (lf 11953940565911115702276) (lf 128108608413863)) (node (node (lf 3288604689) (lf 123156845821996) (lf 3288604689) (lf 3288604689)) (lf 468400752277372936) (lf 7315628109) (lf 1135037413930598572)) (node (node (lf 1253401) (lf 126458199326806) (lf 1253401) (lf 1253401)) (lf 1433647) (lf 9076770979996205891734) (lf 17114816731)) (node (lf 14966579351) (lf 1107986675685179542) (lf 1144037465621479582) (lf 3277077))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 179226167279687) (lf 7047258185)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 8560118009301034123400) (lf 1513262256791060496) (lf 974931)) (node (node (lf 119309428072601) (lf 2064508) (lf 119309428072601) (lf 119309428072601)) (lf 26941189365801) (lf 1008925627771322520) (lf 16980590828)) (node (lf 53330676293657) (lf 549471593488007194) (lf 9445746397715736690848) (lf 3211559))) (node (node (node (lf 756688309946753156) (lf 102265050841116) (lf 756688309946753156) (lf 756688309946753156)) (lf 25841275035683) (lf 468418346611163144) (lf 7449960547)) (node (node (lf 29138736029701) (lf 123157785346106) (lf 29138736029701) (lf 29138736029701)) (lf 102816082649251) (lf 14698602707) (lf 2023543)) (node (lf 120407060603027) (lf 797232803100295312) (lf 53332555767885) (lf 141304224555201)) (node (lf 123708011454621) (lf 3959873567) (lf 1053968771944571042) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 109962437656616) (lf 112711552966797) (lf 112711552966797)) (lf 127005875314855) (lf 8560262142083443753096) (lf 68726792478765)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 486413501586505740) (lf 14497259730) (lf 1144050110474928310)) (node (lf 87971467575436) (lf 29140413874196) (lf 53332690034719) (lf 3211529)) (node (lf 11208532131) (lf 141300197630113) (lf 1062977070778040516) (lf 3178833)))) (node (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 125908377215173) (lf 9076870068535266394278)) (node (node (lf 10805715085) (lf 138550008840236) (lf 10805715085) (lf 10805715085)) (lf 92919941079177) (lf 14027432133) (lf 1957999)) (node (node (lf 18143619751945) (lf 125359358771296) (lf 18143619751945) (lf 18143619751945)) (lf 385067) (lf 119311441764553) (lf 9372081034554964132026)) (node (lf 35736342749213) (lf 101717107974297) (lf 53332555735073) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 125906229469349) (lf 14362935495) (lf 128108608659657)) (node (node (lf 10403111059) (lf 109963377180726) (lf 10403111059) (lf 10403111059)) (lf 32438613270563) (lf 114912656949392) (lf 1007667)) (node (lf 972878685320454294) (lf 26941055115281) (lf 6241869851) (lf 8523833455)) (node (lf 87046201075363972919820304) (lf 137451504222362) (lf 7181475939) (lf 3195179))) (node (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 56628003282983) (lf 110514274869385) (lf 16040960235)) (node (node (lf 46731190509573) (lf 138550948364346) (lf 46731190509573) (lf 46731190509573)) (lf 1053944579064430763) (lf 1744981) (lf 974903)) (node (lf 120409073868947) (lf 3557187619) (lf 53332555702301) (lf 141304157438144)) (node (lf 123708011454609) (lf 8523276335) (lf 59930430971941) (lf 3293509))) (node (node (node (lf 148437157003280) (lf 125355600674856) (lf 148437157003280) (lf 148437157003280)) (lf 819750800968704162) (lf 181426532859980) (lf 68726792233005)) (node (node (lf 87421443301523) (lf 1638472) (lf 87421443301523) (lf 87421443301523)) (lf 130304007577771) (lf 1761367) (lf 8389615707)) (node (lf 10537353356) (lf 12349513892) (lf 69825364418591) (lf 3195149)) (node (lf 15235080355) (lf 140750441808032) (lf 1062977070777794724) (lf 3227987))))) (node (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 29139809902627) (lf 55531042054213) (lf 4353927054535982596166)) (node (node (lf 1187857) (lf 98967589650476) (lf 1187857) (lf 1187857)) (lf 26940786663433) (lf 1679437) (lf 130307900350637)) (node (node (lf 118209782161559) (lf 125358553464916) (lf 118209782161559) (lf 118209782161559)) (lf 130304007577741) (lf 531476438915366934) (lf 8255266875)) (node (lf 253975) (lf 3691405335) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (lf 88255274414894044026257412) (lf 125907840311429) (lf 1908841)) (node (node (lf 14026940553) (lf 109963242962996) (lf 14026940553) (lf 14026940553)) (lf 97318121808009) (lf 15906480269) (lf 140203773485287)) (node (node (lf 17593863929864) (lf 126459138850916) (lf 17593863929864) (lf 17593863929864)) (lf 11879702695) (lf 123709622493385) (lf 8389607516)) (node (lf 35736342732825) (lf 106115288703129) (lf 141302345490649) (lf 3178785))) (node (node (node (lf 92918464454789) (lf 1245208) (lf 92918464454789) (lf 92918464454789)) (lf 125906229436549) (lf 40136939708425) (lf 128108541542568)) (node (node (lf 46730922074131) (lf 1490998) (lf 46730922074131) (lf 46730922074131)) (lf 10994736881380318601250) (lf 5704933395) (lf 2056439)) (node (lf 50031738724379) (lf 97318524526761) (lf 1126021967331868826) (lf 1153061709118619870)) (node (lf 123705863954585) (lf 8523358267) (lf 13060772241828668530722) (lf 3244337))) (node (node (node (lf 86321394720901) (lf 138548935098396) (lf 86321394720901) (lf 86321394720901)) (lf 10847144912193109426215) (lf 119310502109321) (lf 16040943787)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 59926403964965) (lf 50583239802948) (lf 7986667575)) (node (lf 51129505521685) (lf 3959840803) (lf 68725718491165) (lf 3252619)) (node (lf 1335331) (lf 11732696716321784971294) (lf 486444291670442020) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 55528894275619) (lf 55531042021381) (lf 4353927053985891008550)) (node (node (lf 2214731785) (lf 109962706092076) (lf 2214731785) (lf 2214731785)) (lf 216195324652584968) (lf 5436448781) (lf 130307497500845)) (node (node (lf 963857191877664914) (lf 139652204838996) (lf 963857191877664914) (lf 963857191877664914)) (lf 1062946280693907596) (lf 9076798002144061571270) (lf 16980599003)) (node (lf 14966595743) (lf 101167352037526) (lf 140202699612375) (lf 3178773))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 99517413499043) (lf 1026937276964839556) (lf 7047274569)) (node (node (lf 7674638256168252833928) (lf 125356405981236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034123428) (lf 53331750395921) (lf 139654017663150)) (node (node (lf 101715094462601) (lf 1884262) (lf 101715094462601) (lf 101715094462601)) (lf 16040452263) (lf 1008925627905638600) (lf 140754468946156)) (node (lf 53330676293661) (lf 864792845495894168) (lf 1013431976446263456) (lf 3195173))) (node (node (node (lf 92919001391241) (lf 94568469331996) (lf 92919001391241) (lf 92919001391241)) (lf 8412526040113556504708) (lf 57729796874249) (lf 7449976939)) (node (node (lf 15944596496389) (lf 109963645616186) (lf 15944596496389) (lf 15944596496389)) (lf 102815948431523) (lf 14430150867) (lf 2056403)) (node (lf 102815008792731) (lf 97318390276241) (lf 68725718605909) (lf 141304359002337)) (node (lf 123705863938201) (lf 8523358255) (lf 15772475619) (lf 3244351))) (node (node (node (lf 95118293049477) (lf 100066832859176) (lf 95118293049477) (lf 95118293049477)) (lf 127004935774371) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 47830836387863) (lf 138551351017536) (lf 47830836387863) (lf 47830836387863)) (lf 486415151055323172) (lf 50583239688212) (lf 16577781975)) (node (lf 414348759850500108) (lf 3557179428) (lf 1826911) (lf 3326211)) (node (lf 6644080675) (lf 106115288670369) (lf 125909316706469) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (lf 29139809902597) (lf 117111747322053) (lf 131407143526567)) (node (node (lf 5436088337) (lf 125355869110316) (lf 5436088337) (lf 5436088337)) (lf 468400752277356552) (lf 6241755149) (lf 1067481769849749676)) (node (node (lf 18143619768341) (lf 1753174) (lf 18143619768341) (lf 18143619768341)) (lf 3288719399) (lf 9076798002144061472918) (lf 17114816699)) (node (lf 999887088878043286) (lf 135252212498582) (lf 1843297) (lf 3326229))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 179227241021511) (lf 7047258153)) (node (node (lf 5570207763) (lf 139650057355316) (lf 5570207763) (lf 5570207763)) (lf 8560118009301034107016) (lf 123709085556937) (lf 974899)) (node (node (lf 119309428007049) (lf 2080894) (lf 119309428007049) (lf 119309428007049)) (lf 35737416622125) (lf 1794139) (lf 17181941996)) (node (lf 53330676293649) (lf 12550750362) (lf 1153045214162190496) (lf 3227943))) (node (node (node (lf 900803498022609028) (lf 105563585773596) (lf 900803498022609028) (lf 900803498022609028)) (lf 30239321546787) (lf 468418346611146760) (lf 8255299691)) (node (node (lf 46730922074117) (lf 125356808634426) (lf 46730922074117) (lf 46730922074117)) (lf 129205167055019) (lf 14430134419) (lf 1040503)) (node (lf 120409073885339) (lf 864788446912512144) (lf 68725987057749) (lf 141304291885280)) (node (lf 106113677861009) (lf 8523309111) (lf 1876069) (lf 3178821))) (node (node (node (lf 918828891648401540) (lf 116559507521576) (lf 918828891648401540) (lf 918828891648401540)) (lf 100617059360931) (lf 745549) (lf 68726792429645)) (node (node (lf 10256632915856673923090) (lf 123158724870216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 486415151055273996) (lf 118761551708356) (lf 2056315)) (node (lf 87971467575436) (lf 3557064724) (lf 69825498701911) (lf 3227913)) (node (lf 11476967587) (lf 106115221553312) (lf 1062977070778040484) (lf 3211601)))) (node (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 117111478853765) (lf 8781695141208057757862)) (node (node (lf 11879456909) (lf 139649520484396) (lf 11879456909) (lf 11879456909)) (lf 128104447402149) (lf 15906513101) (lf 69826438324327)) (node (node (lf 144128933447761928) (lf 126458870415456) (lf 144128933447761928) (lf 144128933447761928)) (lf 385063) (lf 119311441764505) (lf 2072701)) (node (lf 35736342749209) (lf 106115288719529) (lf 53332622934096) (lf 3326231))) (node (node (node (lf 9740061028098951421956) (lf 116558433779736) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905424130181) (lf 15436677319) (lf 128108608659625)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (lf 58826892337187) (lf 123159329734800) (lf 811091)) (node (lf 972878684850667656) (lf 35737416605713) (lf 4501428942933745877018) (lf 8523735135)) (node (lf 88521357631641) (lf 137451504222362) (lf 6778806307) (lf 3309867))) (node (node (node (lf 24740957888517) (lf 123155772080156) (lf 24740957888517) (lf 24740957888517)) (lf 56628540153895) (lf 128107668906183) (lf 15906726115)) (node (node (lf 46732801187861) (lf 139650460008506) (lf 46732801187861) (lf 46732801187861)) (lf 1053944578930204834) (lf 51132995625029) (lf 8523800679)) (node (lf 981871590655615122) (lf 3557187603) (lf 68725987057693) (lf 3162371)) (node (lf 8265006124671624773784) (lf 8523276319) (lf 59930162274341) (lf 3342661))) (node (node (node (lf 1302673) (lf 126455112319016) (lf 1302673) (lf 1302673)) (lf 1035923583082487970) (lf 1794253) (lf 13429788191944845590604)) (node (node (lf 100615582834835) (lf 138551887888456) (lf 100615582834835) (lf 100615582834835)) (lf 95119232770189) (lf 52232641470487) (lf 8389615675)) (node (lf 10738704524) (lf 1482916) (lf 12913153249393756520478) (lf 3260685)) (node (lf 15235113123) (lf 1153027619828400288) (lf 1892455) (lf 3277139))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15dc4694b5380d605d25a8c0d9105d2d3e1ac896094231bac2c4852114221d1a5a6c4c309cd2d2e38c84848bb3176436244e38d7e138c2f24b4987260e4408189f6968f2cac49b4b4581ce141a5a1c21f042221f25a0c35912cd2cfe59f863b0c5e21fa59fc8750c6223ea4e3c353138d2cf637687490e8e19941c882750d591d2e08381408e931d2c363874896771b744634b398e4e1aec2734b378986142259ac67912512cce0278084966328d41b74b2f946a259a596c6b706e12cae37c8726965328d41b84b278ade144a592c66705b52c8e16782008ae313242b88504964301ac0e5817e963f20ac3af80048fb720a43ed4b1d81e2048a58dc0e70a112c6607481228eef20a43bb4b178dd217443694b158d9e1cca589c39f139d2c4628a851709aa1652587c0df161b2b8c1b84b0b89f213ec267853296131bfc583c55f0e4d2c163f9847c9607094c1cb4b0185b60efa57fc66f0e692bf61ac838a95f71b2c2794af9899e147427a4af78a4e13ea57ac4b108a92bce06c812695e317042e1894c95df155c2744ae1805e2b82576c6bb09d12bae1ac836e95d303b4074895495cf08644e84ae586e62b8e36184e895c3094c14a4adf8e321c6c2424add86a20d240424adb835216923c2c78500f92b6619d83ec95af13e4200845295a71b3c5694ad58d9e13e2569c5b7093a13ca568c19302c12b3e03a8310959b12cc03e87f510561e0a565c27507212b260d783ec958f0ca43574ac5898613a2561c39906f52b0611e83a506f12afe121837e957b12942fd4abb81a62aaa55cc6dd11951fb63f6847c956f1b3c3638ab5820e1452559c1b502412a3605e8a8c9563179435f84ea955f101c2774aad820e0e4a555c1a9155300f40934aa7839a05fa552c10715470e8c1c94aa18c7e17da54fc07502fd2a7606c84ea9537129c0bf4a9982520ab252dc70b126d27f64fe86cf14b52a5e1368390952b108c2fd4a9384260a5a3f7c8050ed711f43b587ee952301d41894a8f865607ec1704a8d83220582545c03d02452a2639486b90bc52a1e1ad896694bf172431f8a5e92ef071c4bb4a858b921bbc21d863d0c412a0e31f82ae9503178c35c872494ff18b412f829094fb097c319829284a303641bb424b849600241284a7b83ae0d4c1d583fe94f30e9c1bc4a7780fa0f9c3e8c78910461f4253ac0a901091e3e00280e30ebe20ac3c74a73848a08c40064a7189a213e2537c5c9083a18f42fc4a6d8e1e29ae211848494d308fc21485f894cf161426a850e94cb040c0424a6384060dba530c4d109e5297e11685f694bb012c20f847094b7105c2794a5981520ca40424a5788261fa441587d68ec31d843f4847c94ab0d6c1b74a538b76178a528c82d0ec5293e2208641087929361dd85410e99292e37c8724949319740f2c6af065a0ee20efc1df00fe0792523c1930a821652522c4c30a0d290e229809308a129060e581bf010928fe06c8a3d86e228ee36184ea94731ae42f24a378d3e1d0251ac6bd0e4d28ce5168a31810a28be0a783ba945b0b2c1dc4a2b8596284a514c41d0be9289e379839293331d444cc4a2582a626aa511c5cd0bed28863488484943f1fac23e4a1d89a6251250dc6ed072528663a78a178b121bac3a34a1587ae23c2509c14f010928463678512941f1d6c3994a0d859e0ef2503c3cd140e0eea505c1530019282626784f4940f1c4438b89388ee31e7c23e87710fe528160c583ba94070d1c0424a0185da0bdc32982c693ff1b4427a49fd8e1a27ee387848493f30ad40fa82b693ef09c404242b3845a0aca4fac5c90be927ce117837e93e3090c34685f693df09d415949ed936224ba4f5c79d0fcb208c3f249e98e8a24da4f3c43b0dde14524f2c6f913c719e439249e1801a277e26984f693bb1bfc39349db8c321d324ecc6c70775275e47589b111d1275620e85f893a726dc15b49d186b20dca4e7c271071d2736136838e939714ac48549c9869609c415a49c7869602124e2c22d0019270e1d4837a938308ac1bc49bf8a5a24824dec4d109e926ee26184ea93731bac28947a1905a1e824dbc89b069a23b24dac68d0e6126ce2ac84ee8f7b20b43de49b18b7618a42f249af883a17d44d6c6d109e5076e0ed89209357134c06049a98e9e239a4d3c52b027d26961d383a910e5268e131879d0f73208c3dc49a18d0a26124cfc19302bd267603e847d0f0a266e41687ea89e31b4427885f893331c2c3984997899e14524cac559132706bc2d049918e221b4a4c7c98909a61b4a4c6c4d30019262e2bb85a0931308cc123800c930f133c28949858d1612124c1c25f0c112606267850e92ff19bc392497d89a613d24bcc5f912f217da4bdc5650e4d25e6251842a92ef0764042497589821b124b9c07d00861e0c415877292e31b9430486c1071525be035831292db1f9c3c6c07d0ee21e324b5c1c503ae02124b4c55f0b41259e108836e92cb087c1b7496383920774042496184320dba4afc35b06e12576189830f03ee0b824adc5bb12b308542f14957800e002c1264955800a01f43b1882d0f09254e00287678ece1d924a8c35906e1253e206894d800a11f43b288290fd9252e37f872492931c4c38a8484928f074c0e18084928b08ac11d800c928707dc00649418a9a15c42d0493f883a13ca49ec9290c5224ba49dc22b0019) (ReplayFast.packedGroup 6 0x22ca0f5c36703d60ed2620c4c3098e294652880fa987f1e0c3c287d70ec6131c27484eb0922104a61ecb6b037930ee1b382090b7e138c3624c398d1a226a61bc0e7024130d6262854909d130ce20c863d0be930c6013824c985f1c343428734985b1d843bd4c2b84a6039c1cb49fb8d121a444fd873296b308445ac4c2988621a7430d4c278d1a1cd4386870f184b2a7c2424c23886e1412610c57b01f5307e1e783d10ed930762dd862d0bc5306e25987610fe9306632e86ac90bf06d40d3885e982f034c2ac84e8982b090c1bc4c1388021792608c43b0b922a1430d832f0d5e09f432e81f50bed303e06680e112990ca619486ac981b101c2f24c0b8a9215545824c09896212b45fe4c078eda1f8c21b4c058dca097c3168c038b76182a600c639080e2ac25ffc1f90da52ff62b9857b13392fee01b8bf98366049a5fbc2bd0b8607ca17bc0310525017619e805d05ed2fd6386870f13092fce26384e897e31a44344848497df03641b84bed8ade16c25f5c20306fd015602a846c97d31ccc39b870d0e1e28825f2c25b17c92f9e2b7874697cb095c5744be3881213ba5f0c257040a0a4a4b6c96d08712f7e10a829697bb1ba4353861a97b7157c0d7816c97b3247431b887a97af064405e811297ab1b3c27a4a03841e2552152c2530716039c09d82a502790d3e1a78a02966703fc40b8139139e2cca5e8c3a117a60fdc1a48add02062f425e9c34d07560fda5e8c38f07261b1c37883b9059e09fa5b1c2cf16c612125e7cb6509092f3638d85469797144428986ef087d2f262e586d28ecb055c3b24bc786ba0d7c4a94bc58e36056c1dd4bc397820c3c25284f89783128c27c4bbf8e3605741dd4b7b8e2e0ee250fc047015d20b638b83ba902b0d241a88814905716f436248298ae615dc582876b0f0e1dbc411c5bf0d89205e26980fd02b2030240ac0851027053c1db48118e561c942a985670df61fb2311c6cf09ed187e30f86c90c4505760ae800c90132c7c4a987ad0fda19dc11247d58dce2dea3b7c7d50edd1f063ea87c08f571f543d5479f8faa1e7a3cbc7d50f2d1e063ea87808ef31f543bc447d902611f203ec81300f9001640980048fbb204c3ee4801902620423b4c8230ed11dfe411877e899b20a426647b790521eda3cdc8290f351e4e41487928fc720a43f1478b905a1e2a3ffc82d143d1d8e41687628ffb20b440047d9905a1f623c8c82d0f211df6416877c8f0720ac3c147cb90561f2a3d9c82b0f651fc641588088b8f205c2e3478b902a171a266c7fd09991e1e3ff84cc88fb1fc423e407d8f1601f23c1c78300f91db63c3807c800b1db400247698ed200123b7c76f00092d261d18b48949b1c6c526495b8c5a256a52ec52b14b9294e3148a5293930e7c4e44b25865a2c925dec5bb0c112eee46c862f119d2ee6576872697431d4c2c485b085a30b445c5c56517150b461688864973f1bbc21d861a96f7130c07885068f131e2403e4a51800a29443cc484b8ea624823f9c6ed0e2e1d3232dc6d7126d0b4632d88ed0fe62e841fb839f16f60ff43a9884b0df2236c1ad895f0e4a0dbc06c866f04062df40bf817915220c34035806f05a11f461af835d042e254a1f0c7d107c1212e46f8bb710952dee5d0865b0fe62dec4764b2d81b22cb25bdcb9f11aa155c5bd4b9f93ba257c2ab80d91085196e3f98b9f0cb620dc45c8bb781b2257a32dcb9f0cb5266e23e899b10152ec607888d28ec71d8c0024b9f8fe623b41b583f7075a2e7c0bf823704520bfc0068153076d1fce47687f307420fda3f9c7f30cb6231a515c25f05250b461688bb10109196e0b1865b11b51fce3f98a2a976b22045d9c63712510b460a8814d090a003453982d106192ec616682c9090a2ebe0aa800c975b155c39147578b2e1d5a5d5c55715c92ea62e68200974f1b042f14ba58df21c8a5d1c10b07252e865b28b9f02fe01d417f848502ae0eda5cfc7a30fe71fcc0bf4b9d80d605fa3afc005044a1d7c41587ac8fd311f43f4882b10321a024edc9db072d2e6636083728fe701d45cc47a3861a2a4418982cf05a601bc006848502a61d9638d83ba8cb71bfc1ac86dd06e2277427086c512be0334070835906de07bc002876510521e8c3b787d50fe61bfc2a7856108fa0f5432d8b9b82920ed25cbc25307152d2e16783b894572e5c5908a2b00ea0bfc5a54a2b945605ea5ccc30316970edc1dc815716952e5e189806b06260c34548806f05960b3c1698085001a12140a780fd09b203025cac2d104012e4e2ab89dc97231a3c34384848ecf052400287670f451fae23e86a30fd620b440f4b8f845200321a9c35306960fec0e08084971b1bcc08683929717037c5944b89967a2e1e1388390970b003c4a94b81970202125c1c1070a212e06081813c96ff014c0a14b7d906208644224b7b87ee0e845b9884696f303645724b77843224a25bac7190cc20ee25b9c0d916512dc627184e696d72dac03e4b6f8b3e11142824b6d8b921bbc31241b980fa06e45b5c78310561e9a5b4c75307f92d9e082858b0a21145e06f83708a231444365851696cb0b4c5b1c71907711ebe41687ae96c31bbc21d851694af295c23e4b5f8ec21f5a5aec02f02752d6e1f187d18fa201f23c4c8230f112ae636b8ab896b3086444b4a2b94560c3a5abc6db0dba23025aac8d511be)) (q (ReplayFast.packedGroup 6 0x1f943dc843504d21a7c30347cb844e31043d884eb0fba104a1f2c29504a60a5c4fd80e707d20dac1f28c231376115c66c825f126e1f2c66fc8fd122e2846542892e8f97247447c8a1112250f9611387ad0f962c7c07483e499bb328459d4cdb87aa336665088c699a71afc3054ca3963e328a64cc78500fa1d8c3e983670b8a1b1436b86dd07c91ad665686ff0d6a1c9a160c03709de049c2ef8095052d095616080c701ae254c1b382090b7e0952160c4e909de331436186bf098e177c4a9825584aa0b040f942bd8fda326406380d712a60d9c15e8185076932660c08ba08f572c143d587810fda1e340de83351742031c06b8c9912a52e86093812115522e8235accad19a61ad44764cd78fda16fc4a946b5996e0f0c1e285610a9e155c2b286ff133a1db43c486510ca619c43d286b5018e035c4a9814906ce0ed235ac6b50eda1e243d28cd509d61b141b3836912a600c461183eb024d335636184c71735334e4a58cac99a310c428c4cab8b1232aa667c557165533361c4829499970f444ce4cb5996a236a664c00d00de05fa663c7bd0f0932d665a8846998b103c10d8ab0998704340424cb5996a310c4854cc186de1e1465ec2070ec532d6656890b0dfe32d439385571979176603e87c906890c16432889b02fe0c1446386dd06c230ec4a987ed098a17642734cbf957e24a265ec9210ea6317449b4cb5996a23b205cc369017132ee04a8126997313142734cb58dfe0f0c3928727092a153c65a83c5133a32de1a081b107d932d633a8671196724a4629cabf11351ad662586b50db61b7436c84eb078a1e0c629896d0fea00f425a8454860b0e641824cb1834203b409247ef807a114a2b4c7ef0ad12e860188b050ec21e7c3eb841309d626ec2638ba1030e03ea5d0c03707aa2ae61e9899c860b0e0418283f69187046414948bd8dba2d5c55c88c3174222f2640c5bf190132be2e4863d0bed32b602e8880995714842d84ca989aa1b4a653cca512a62a4e0188a92994b081412b829099471eb41134ca187320fea64fc1b10ed932762c485b2993717342fd4c99840a0af417782ed0932018a64bc03104360a5a384c6bb0e0e1c244028b04992b01bc0164c8d92a627ee14b81e90529017602e893483d706a409040b981720ed202ec90b108e07ac46d8c9100ba18dc4c2c7370e661c34387853f930a24a202ec05d01a6036445987370e661c3438783c711da2b0c1eb8c8c85770cf414b4147806e0694093405d87b61c1439b87330cde1c34387898512520aec0a38a211136085455885e300ba10342de87ff07b21e1215dc7370e661c343878985125219bc4fd889b0dae0f6c38282151562294c2f1840d081e1afc2df85bd09d20aec29f874107ae0f643518821104e1edc3c68269067a0a4215dc54917f61ffc58287850f020cd415d806305e12e862908ba099271b6c5224c9194b61cca647c3ed0676226a646c4851536214a645cbe9111932262838c8781ce0e4a0f5c1eb11b532161ef83dd0f09320e5e387ec990308242f14c7d86ba0d7c10b8c7c98ff2c0c1484c7d92a6307a625c0370362049a0f5c1eb108d14fe62584e9100a14fa62fc291002a0a520f5cc4303d6317c6388289078e23b263cc8950486247262fc59718f2317a63dc3d7118d31e639c8c5d0eb531de01e829298eb15242d04c738b86182a62fcc5f18a115d62ba85a098bf296c06981b518be18dc639803706822fac14b4c5f87da0cec62f837e98e7034c06380d714b606d41f6833b0e6a0dfc337820318e61acc35c8c5f187617a44a984e5081a101c3fc84b30b49317e62f873498e71cd41bf866f0bc6317e44d8243061205fc43041eb988607ac62f8bfb18e1317e62f8c70924b1d443aa8924935326a44784c71926e31be3a7892098db122c24484ee98bf317c1e28c5098d71cd4634c89b18cb1a344944c5f98be1ad440286db186a31946284c678062049a632c1b515520f0c3c187890fea203c25985830b45317e62f81a118c7061c0904c61960a1d843b787d706ce208c2094c5f98a20f0c0da812700622aa455981b5186a1e0c3c287890eda1f5c3fa880f0f3a31844028c5f0e0e1ffa630c4c3098e0f0407d4c5f986a13ac40287ff0966104c2d185bd0b061b14075836712a5316620989ba984f124c2774c238062008414b41eb878e07aa402c4e9092213aa29fc76b100a15aa0f5c1eb17f614fa0f5c1eb0a7f23b4144c755124107ae36b83db03d62aa4090812700620f5c1ec87050f0a14fc3b687e30f121e7461a828901f6130c2bb85050d8a1d04301843685131e1400184c7187e13ac362840d0b7a1ffa0f5c3d90dae30d41ed87050f0a1db43f181eb0d860d841b3836909d213ac3b185550b32102420787ff18a61d0434f8c2283d71b5c1ed87050f121e743c287a10f061f0c0d48c3518b21afc26184c702920f5c07d812300621d8c0f58c5d10ae317c31b828911d207cc61382bd1119317e0f583b5057a07c41a2829098bb0f5c62dcac3118d316661a84e90d8a15542cc87ff0caa1d0229fc36706d21d8a0a3c4c5028e1544625853e98af13143624c118dde18f46084c5586660a42629c7830f121f5c3ce8413000200c407d812298a323b4627c751126d313634687349017202c2bf4c4b898a14e42744c498e72311e2cb875a988b15dc07d4c43976e) (ReplayFast.packedGroup 6 0x37d625884569be71014205894c9be31be43a04def89b61b4a6f6c42914d237ae36884f89bd3134c27c4cd399a614226f3c04d084211ba6f2c20b12a5375605e8dd49bc7127c25f4de1964a1d326efc711077537763fa84b29bb735cc1fb4dd9887611c26ebc1b5155137560c8810e9ba7187422f86249ba314ac27d4dcf81aa00cc0934dcd8b0e1c543a34cff99fe00326e5c2790729185630a843e9b93002413f4b998c722e626e3c0df01a220fa6e2c6f9160d271611f89c49b8710cc37085770c0e1ae43a04dc1831629d26dfc68d133132a638a86eb19512af62538abc9b7b0e9c1bd4dbb911208444374db981be2b12576caed0e4536de10c835f018a0dca6dac6fb0ce21c926d9c4eb0d7e17826d8c35912c936be2a685730b41335e2de8cd69b5b03fc4d34dab820e1bcc28f89969b53083c11180c91011369e2af8da581a22ca26cbc6e91b2d35262a98d489a5f0ddc1b780c901b61af41ae8a3512a61c942a985671a5d368e10f86791b430dbc6cfc6bd0e4936762a685730b3d29963788a649b37124c6cccb1f0fae10426cbc6a90e8936562ac8b0e93df0e8c4f74d938312168a6c8c09114ed363e1d181030281363618c85a50b4202640c4876c9b171edc3b64d898192254a6c3c3c90ed90c6e18d83170c113616024800c9b0709d437883a30721360636089609aff083c1118bc70ec635f606483709af70dbc36085e49aef08646bb4d79841e254a6bbc21f068535d610c85e89ae707040e880849ae3172454287cb173d35be00b8414991b10ec6464d6d8126023c2d14d6b99a614126b4c1510a8d359e1058d349ac30f241e5878d0f061f0c6b0854b0ab62c146b2c3431ac71bec33a87249ac31e0c3e187270e561bec37e899d0cfa0d0a6afc1b507d935761ac8bee9ab71a7c4ce4d598866142a6abc25b04ae25526aac6e501e210cc28486c30715354e2ab85a09aa319c4104894c9a9f048c6a6c0c701ae1d8a666cccd0249352e2a58d498dfa1c9a6a3c7270e4a12546a2c54b0fd928e631c8219080e28e43d44d4383320fda6a0c3ed07960f2469fc1b7133934f61a08d3b836e0fb269cc37706de03545e34d37821e0e5a69ac7850eda1d8c5e380c506e134ce5d3836e9a630cbc3a44d2f8ce21fb25ccc407173134b61e78cca9a57100427c47d186ee1f441b84d29835225a2693c4ad13393496539888a9a4702cc07b409b81360162690c79b01ed347e120800c9a3b15dc2bc8a769a371b443648ab49a331bc413c83969a2f2e345884d158f061dec0314d078e02341a689c21911ad344626185049a1f102c5e34d0d852a00bc0a04d0b817603da684c4cf09e5341e381899c9a0b039c2884d038d7e181a680c5cf0da533fe27b8025027d33f6381874099f71b0c2834cf981a22aaa60ec219183933de218850a981f15242aa8c0e99eb104c679c76f0fbd33c60c7859299df1c3c3994be997d2222a5ccc0d9173133b62e4862099d712142148a7094db29b427c4ce989f217cc39a4ce787161da40c3879d01f133963b187e1086933761958cdc99c7088c1b94ce182a60eea66ec1fb05b5335611a8378973308645cc8cd499b7094c1c84cd98fc61fb266ac2190bc932d60f48608994300c40678126993b03441b84a6587420e441c9827b14c90c16339830499331324265894c991b1bcc083899698870b6410040eb81de03ac4aa4c3b86c60d943b14c29883a26b42fc4ba18d9e143a55cc25f052922f637085770e81208e370850518521d023eec67912b11f2e197827c8f73153c39347b38caa1b123d5c75319391ad61ea83d30ed9000e00188da89bf136436940038006242c6218846829315945954003921632b400186b5108e18c431d86370c4e0fa437f88fd125e32fc3d4889b1252172437f82550e4a1c9c432866f0cfa19d42a785f518660524210808709bd1ea62ab87268d6b32b400186370c7618c437f88ed125223f4393892f078e24dc37485c90aca21944a5866f195e30cc1238233001a05e40aa80bf090a1c4c36944df80ee05fa1f2c92911fa0f9449744c58b9224ba1f2c243195d0c162de89588007000c46d42bd875e0e02001c8471216310c0018846837b00c409140038006242a05cc3671045000e65686ff196a1ad44a5800301721c9c06b80c704aa0fa437f85570a9e158465986750fda052401b833d1919052615e87aa81731bfc393800304aa252c1f486ff0aae153c2b081490cea1fb45d087dd012a00dc4fd829702460b9c10980b912a5052666e8cdb06d61fa43288653060a052403d80370246049c04b809507ca0f5c3d9414987d213140188127037a1ea43d08cd902920d841da44c587d21ee464c87850f423352182c3690583131c362400384aa252c37f86790ce219dc00180c701ae0b04182432186420c6c14842c18cee19c437f85570a9e139406b80c70ffe1fb43f08ab91876254a12ac6ff12f5000e4a586770ce2000c27484c505821fb412a8cdb1339000e4a586770ce21bfc2ab854f198a1fb465080030f9633644a980371631000e00182091562300426f88bd18c1308e113829295731b6c36c843919421fbc45e47dd8ffe2e843d4818103791f2e66d8ab919b11ee61e98cd88f670a5414b89fb0f72115c26f8c23044e1eb43d98b1f04d20da42e086c48f731f2c0008c2309d626ec35f80fb0f3a))) (q (q (ReplayFast.packedGroup 6 0x2a4278eceef0cb63c04389871514d62b52780c90b1e023bba78dc4b30b3d3c0636c892f0db61b542e48f009dbb3b7448b4f198ea21cca78bc5cd0da53c56211868f0bf93c4e20f800c923f2cb448f86db122e242c788c4cf0a3613d2787c70b0e653c363a789349e1709e41c8491f923e3c1635b8bef121531ae2eb8c6a923f220448f8eee9983107c27d491f8db61b6432d86b70daa3c14473891f122217242678f0711aa0dc406a80c5078a32dc1e18cc09e0b196c78288ec9e0f1c5c3694f058db61b640da8f051e1623ec48a84cf1e0d3c2e36d85c9122e133c36a86d319521c4c784ca6b09f13c1e36d86d90c7600f41f68341067213e40928401030e25b42294f058db61b6420e8f05122a133c28e84f69e0b175c31e85c914523c141f6833b1db13c16358863d0b9225fc5144f038db224ba780c917099e1b4a77fc63b11f93bf636d89169df7061c0924ef98b9208e42fc4ef7863234d277ac253071d3bce108833b052d2d0e5a18b5910d53bc62d285390b053bbe1b586b716ee0dba6b3c21d1acd3b762678edc9bb3013420d8dd89ddb291c2894eeb884a13ea774c5e7080213ea773cdb51dcb083c4044ee381b22aca770c3f307253b7e062876e9dbb147449f4b9992522e6447e4edb83a605fa5cccb9912153b6663489349daf1d6c39b4ed5883a13ea769c5a10916168a768c40715392a963798aa49d9f00ac2164ecd84a6039c1c74ecb839a2f4a764c0c501aa1dba763c4470c0d3b161a682d09d8710cc2824ec1805213e275fc0f30ec53af66ab838a9c070e44701838e9d770e8475cc1cd07ed3ade33782f09d6b15dc5224e5d8432397272fce5f06ed362e6c582689d671c4439a4eb19c621fb2757c57713293ab62df81f284fb07ec13e4eab8a721c9a754c0e70a153a9e1ce837c9d4b08441bb4ea3873a0dea750c25d05292ab63798aac9d3f02644ce4e9d80821ddc3b64d3b983e0cfc69d4e9b806a0a5a74cc33b1abd3a5e0db878c9d2b155c2038b389c9708dc7254e938a02182a748c51f13013a3e20385e89d1b08641494d899b121fb2745c0b307153a2619f8d609d0b0cfc4ce4e81834e0fb273dc7ff066e0cfc3c24e7787360de2734c33b04220bba704c36501d20e2a506c8131cd239ec11485d1059e39dc459822f06163a04054817e90270b3c5bd8e77141a12043558e8510260ccc47683ed033205fa409c2cf1cee2834409848116f61aac52c8465061607d4198808502fe2c844a382cf061608bc48588b3108e38244904e8786ee03845e34e85859e39dc40a830b03ea0cc46aacd7302fd2d8e6aa88fc941b28345b14e838666094c1484e818616080419383569cd308a450682cf1cee39a41b58b771ce239fe1148881059e283473b8e69125239fc16785d104f208042328a0d1cee39a41018b7b14b2242c49b86f9176636041bb85e509ca1c9a73fc2cf0ba209e4100822f116539f638c865d0da6189421d84da9cf739dc0bf82cf102a39dc185822f0406119452c81d5039a242c4598921108e03645d54e79898603c42844a59926a0b3c4f6c7110771119673b8a0d059e2d2c5b186cf08ca07d45e0831088cb28341678e771cd227b42e88b6316961b3c1148bc3076e053c0bf86c70d9e296430e8bd509f211943254e77941a01d45b1422984de08a26f9cdf31b3127b65a586cd141a2d8c54a82cf13d939d610c83769ce7080c2f149ed80ea1b3c0bf8bc109f22f0c0cc831108020ccc40a820313da0fb44744b7791022ddc4594e7195d6231a737c7110e6539b64768e6b879a231a734c23117220c4254ac2310d1e2a52733c7111ccb2fc439a4e63925218e447e4af580762bd2730c17902fa027403b4e5f81b62f1a506c1570e362832215c6d109a217ec2fb8643085539765d3837289d303642744e5b81ae331272cc0c717e5395e1f980029cab1d8c3da82689ca70d6c1da836f05ce1c92728c21d178d36ce2038db29c9f155c2774e4d84660dfa725c06f0625392619187409c8f06cc722c0370249390e03e88249c830b5c1dc4e3f85960c2a71ec157077538ee0e88e3980ce05fa71bc6771c6b156c3954e338df236d452587270cee152c4ce4e31842e081c4a94e2f87420e4a5b5cb6b0375347e03a817a964708bc68f42298ba208a45914bdf8c722f7a716c3590dca097c1c54e2b82ae05f2714c1571799389e36885f49c3b0eac02781389bcf034c70e4c4380722bd234dc5d318851a5634a84810d352cce1d18b329a071b8c6814d71847e379a64ec63d1ae11ee637e87b897ef0d6c64e436786ce2fda712c6ed170d2ad63798ab4986717246194dff97e2226a4d4c6f31bfd249649289a897bb173c5ee4e2382fe05e40378a0a9c430fb41e181b70ed9387e0fd827e9c3b15942744e1b84760df270cc0a300b10ef616983bc9c2f004c3c74e1586e20dbc06d8cbc9c27036c064820706822552708c24d06fd383e35d87249aab097c6aa4e0d8816088c2f24e0b803a038a704c55716e5381e24e84bc80d301a4015830109512efe0058007177d340e68185088d931b242fb4de78c8610846f38de30bf9381613a86f119d9380e3798dd488bf146422f851299db18fc676435386a60fe2601c5d104de1872315c62b1805380621684f89bff135c08585189bfb12c40db85a49bf712c42d14df982a605f26fbcdb51a8d) (ReplayFast.packedGroup 6 0x22f47a6c54b0ab6193c3f54f479b2a397e66788669c27397c1b748df80e228e47a78f4d1b9621a446f8a550786257c56483c51c253cc619d8ac888cb0cec148407180e23d1c2328f309eab2cac6b185770a96156c79e4f538a96156c4ce4f4f9cc622da798c5ff126e39a428f8c0d0df22cac525854b0ab60f1c5aa8f531be111967a380710bfe119445b88b511521be428f8f59115528067aa8a4a88cb3d1c03885ff08ca221443b88830a3e1be45958a4b1eae21e2232c3b307062804480890f0c76119444f833b04222b6414881a3036e0c7c53b4465944a1194006806f1642388c0be81351e6128061d986f10bfe0f3c7a7851f1eba3d6c19d821112ce0fb41ae8199034606dc0bf805b198e28027aeca2508ca2c8451986cf0e321c6c27c800d084a12127adc89d11261be47accb2b14963d5e2bb88bd1eab152c2ad8f538c9e3cf27a7c52f121a041c37c8b2b1dfa152c2ad8f291122358c56c85991e793ca65068f2919913d367a488849e8f3d1c3ad8c909e8f28e40388e691e9a283c378870f1e5e3d1c54681789e9b04d4507817f0e1a1c3c7a98ad514d612942164e69878e234224cc71102c60f3c19d821107da0ddc0d181b707720ae473482ed0932006468a4a398eb639ba201c901127228e42ab8b390e56100c393407180e224da201c6fb0dfa2cbc20187e89b970f1c46d4b71880e08645b84c018de2372a038cf4f026a30040388ccf181b0f1c46e407189ba14bc0838d190de21374794852f020e3c740068e39010a28c40a78adf00e205d2600c4dd0a5e041c68c8f4f026a137429781070de2300426b8cff01820554242817f094e3b5a600cc011e9e04d426e852f0de23d247aa8f57181a398e1e388a2981b398c7a686c106b6233c46b821918193d361e38f4c9eaf172436984d513423d427aac00d1ea71c3c3868485181f01c40bf4c019e9e04d426e852f020e1c446708d191ea600325b8c5e5155e30042de85bf181d2abe2038b71155d26d63ad89b49ea71c4471c8a309ea31d6c3984045808a00327a7c4dd0a5e041c7a34f4d9146258446b4f4b934224a27a4c3c710e13d1e37883929e8b1c443984f4197821a5a757c87910ee3abc4264f3d9c921fac3a04f31829e1bc4042827b07213cbe09683929e031c447804f2981fe054c77e81789e3f084419d83cf07da0f440db876d178e0dba512c0ff144928c65188f1d8de209ec1cb4efd826a0e4a777c4d70216030452389a89ddb135c0858eed018133fe3868d00997b17447944b59841e1d8a086c6d9021a24ba59dc1530181043636e810d118d1b562298a43007d043678f86d51dfa041c78e810c920f041c28f8cfe821b220436e88c71e3e043436a8efd11ef041c71746b795ba226a32dc06d02fd04360868b3b1dfa196c29188468cb723b432d8efd16761b6c36c86b10d6e3c7c28f85251216241c49188f70c760dc465e87250e4e1f843fb849509ca10e42288a430969241e59d865b1e3e3bf428f8f311215196e7a0865b1dfa2cec35b8f1f0a3e0dc41b7821916b2247448380df019a32f44328e311e5e3cac46b4b3b9e3e3bbc79e8b3a9e8710642424f3d8daa196c77e8589020e26e428886cf13b53bbe79e82831ddd3cf679e89211e823cc679889349e83196c38586b712ce31aa79fc045039604ea79ecefd1412242a79dc3a304ea0e3a79cc7150b1e1d3279bc71719c13cd621482450bf53cce28f8a089e631ac43d44f2f87860f143c283411c413cb638a8a6a9e571c5c7804f2984f21882159c26d0565019e11f806700592f265e48a6a997b1adc1b8836f003a033465e4f27808a050a792c0511e413c8e02880849e43072c0a14f1f821a211a78ec3a304ea0e52782cb03051d3c0e3888a329e032c845194ee7819a38c2086c10d1e09293e3128a4f0c3904360868efc9b9b285c48b4b998d4e173c312410d9e220432596c74f19212b2e2ab8934821b2cb4485810d1e05188e34285fa821b1b7446386d5021a188c1cf8aca8c4723b436c8623125d1ace3898bc88c471b74463865b1dfa1acc490810d05061ac435b81b50c460dc41f680d5018a0dbc392872705d6152c77389288c47043413a84cf0daa33b454287130e2a29ac1cb850d0c452a162e486d28d671b6477e892f0dba231c5428b99126a196c3858cab022a1acc585840112522bfc2f04cab925218d447e4b99821a09d436a851d087619044ff8620950b043413a865b022a1b5431f85c9150a18743538ca914d62c2a569c1570909247e24884508f57105c24245ad89ae1b4a086c881123e3c0432d86d90b5a1eac06c810d12111eae48f8f010cb61b643a98efd142e1c5c3d5810d9e02247c32d8753021a16b477e85890e921aa45cc8963195516b63a986d51b9a3bf42c48a170e921c4c24286cf0b121d4c28d8ad30b5a1aa44b1410d923e3c0432d8efd1e3a1c5438987170dba1b6436a8f1f01b21eac08688c68f57257c46c410d8ea616243a486a912c61eac08684849e3f3c7c3a985890e92242445f84850d5204344b185b29e3f146c5358d089e3b247c780865b0ea6285c77e45ad8a1e16b425b843e95a7146c569410d8972127c24e808513ea043430983969e031adc5f7891f022a196c780870b0e2e1c4c38a8f1d120a24342428da710b6234435886b7150e0dbc00187251122080c0e0866f15ba)) (q (ReplayFast.packedGroup 6 0x3cbc09c4f5788060e8c26e8aad0a5d3c064588d9510c53bbe1e388d89d63041c37983a3072a3cbc777826d1ec923c634f8c0888073a8c20148eb895a167a473cccf126123861dc839110af0cac70f440380e2045442b8403114a23c443988e711d623bc6e28ccf11c6147c29588e51d62238269fc59f0302348604b81b88807248442b80710706100c7ac8d21110a24e443481af0abe2b246858d7d1b1934867ab8f47126614ac59f851f022a3e347c482e30aee0f3c1e88d211b8a2cac525855b0a963c7c4314d218aee219c7b088fe9267216c6e2890c8807215c0388383022a100c45b88b110da22d43188933115615dc1e88a9f115214ac45384330a0a2bd428584cb1a42307a54fc557158924ce45a851f199e22a2201c85700e20e0c08a8403110a21fc44183d10df2333c43b851f0a5621e443a8577117a10cc34f850b1237351c487c79b0175100e42b816300e20e0c08a8403153e34fc499891b121e18c47af852b120210cc282850915ea15e405d879d0f120974191860c9a7f01c442b8403153e058c1c181151a4e14ac59f8115070601c40b18a9f1a4e14ac69f8e9b122a3c044984e9b85c6058c08a8e9b14962cac1e783d10ab60f1c2a58f1f1eba2d52794c6c714653c7e6f8869f0fd2267410c83411dfb35b414b4e9b92323ac447f4d3f9a7e23ec44c833b04223a6c78f4d3f87a20f3c69f8b2b0a96156c5b88893111e3ac62bb8f909a7f246444e85771ebe3dfa693c909121a240c37c8b2b0aee3d7c1e888bd0ab6152c283869f1a3f1ffc3cc80ba953f2a7c49c891b0f52155c59486bd0df61bf45a68eb10e552a7e26e8383022a333c6068eb501ce34ec44e8b2114661b1c56f8efd153d100e42b86f3020e147c201890f121a2cac73483cf07a2156c2a58efd16e23ca44484b719ac634fc56c44038a4a215c2018857199e01c42928b3f16e23034292843f020e1bcc4098efd1dde332263fcd070d892dc608386f3199e227419d821118fd215e0388383022a3e1445288f110e6239c475863116e2215c68f88e50aee36e4471852b11c210cc6e18f630a16141435084cb030e1e243ce80f69a3f215c473851f1b2a238a5b8cf8511ce23c443988a500e223ac3188b7111ca15dc68f88e30a5623842198dc30a1615c42828af50d3e1a8426084f90802061c69384509a3f239c478857710e623ac2618c931d0e039c7c5888d1f06347c466870506b63dc645e86030d89347e38888131ee12dc64738873114a1bcc083851f0a4a238c21f88e116e223a47cd888d189a1b3c386870f1dfa14642428a471a3d05d60df81749f3721cc4528f8b950e28e44664f89822a3e2426e852b167e3e2a7ccca391e913e5e649890a9e9b342c6be83cf1e993e5619d821115b20f3c1e8829716d7023c5b54f859f0a24da7c9c1fb1ee13e462198f5f0a093e3e431843310b13e36455885d1dcf342c5648d7d1dcd3e2e1e88f8d1f163e3c19d821112ce2b2470bc377052e0d741af8e169f1f15dc427888f1ec33d8c7b04f8d90ba3cc44494f899f12216c79888909f133e1c2bb8c931f123e2e4438f3110a13e266ca8d3b109d3e1e455885d1b2a240a7c2ca391b953e0e3638a0e9f030f1c4694f7f9a76141a7becd070f1220143ce8d22893312644544d3b87a202ec3cd8d3a9ef70cfc1f64f79871e0cac1dc4b5382a62d4c0424f518e223d4224cc49911212b161e88577158a324c2d08d23036e1e6c60f4f778da613545f88f5083f70e5c0fd83b89eeb1a4439a4f7390a2216c42c8b7110c13dc61cb83b9065609fa0cecd491ac62b64582819d03561e327b7c57719253ad648c8eb5121901c675180709edb039c6494f6b878e235a6dcc5591b7101c66c18070998f1b141da85bd0786331c1614f6984ea3d9e37883909ecb361409c4f619a1635f47b08e490ed93d8e0d68dfa9ec3342c35e86bb06e2385428387991a453d7e36184cb06e20dbc10b82070f1d201e40388270ada11ec3514f5b825a3bf2038c8ed00e224827a6cdfd07da3b9e1a08c1e9bfb06740d5876c9afb38c47094d0b86be35f2038c5ff0706045403884430a4a14ac6fe88b7115622a42bb84c31d0e324c21b87e10fce1e7c6858eaf034606dc1e78c069d5f168476985490ffd342e38088bd0caa0f4468586c49bfb01c42958525088617fc1c181151bfa3abc4348d95121d3abe1e88eaf079e27ac481885b0aee06bc1f68ed30b460d0456649eb87a236544f5885c9bfb01c42958525088617fc1c181151bfa3b9c4428939121e155c3d48b29167228d439586fb0dfa3ac606684931d620dba773c3d11dce240c4868f018aee0f3c5958a4b1e9a37c2773cccf13d624626fec071126e14ac48583d10a4a110c2ff8383022a37f443c89eb8aee3a1c649843713d602ee69180f701760dc26fec525088617fc1e78dfd1dce0fb41e3834107a2234c6038e869dcf068c0db8c071d0e234c3b68a551dce257a6fec3cf0a4a110c2ff8f5b07da0d041e88c071e023a1c6fe4f5b879e110c0d181b7180e245c743c5771a2137f6449876d04223a1c4b348df86be03da038c38300e2237c6fe8f59916e3d3e45a8dc510a137f67a78885120221a449c81af12d2157c56481891bfa0ce45848a769e9f3d1c7a74f57910637144264f4f8bfe0f3c7a78dc512693d3e42d88670a3e1be45958a4b10ba) (ReplayFast.packedGroup 6 0x84456c8469052d20661e883cf0c62227444986f916561c942bb84950a963c7a22dc6f308b61a0e19d821115b23c14234c19916b9116e1e883cf0c62227444886f916561c9426784950a962c9c78f440396a60112028c05111d909fe1a0876c849709fc367871b01061654289405180a215dc2618b4500a20e74667824b0d8e100c50788b48807333c1c1811503fa3e0c44141fd9d0e15dc64984c307a20f3c56281fd0aaa152422d8d6d1efa100c4ce445b8a92155431884330aee0a5c14a8219042e18143a0870118161fb43cf87db1a463162125c051073a333c1e3824b114628e445a424b999e0f1c1258883147221c2125c115070615dc64980710c6207f4125813b03320fb2125c02f16060a520fec3d10682243c60f405180a2245a0bbc19903962b641e388931e06234a028c051073a22ca099c57318e901467bf807108b611a434188190266092c2ff86f3020e00bc6678c57010601c46ad805100960e5c129827f03fa05dc22e85f91ed611862dd86290c1505de2ff8d5b020e1bcc55a8ab70a221354523817708c22d0c7bb8883043224aa62bc083072e094c13f8a5914722274441833b04220a3a40cc0710bfe356c34186f31dda344a341c24b00e217fc6ad86f31dda041c09d81bf0396021462b86f3010a066466783c7072e094c193832b0d0621c446e863115b2182c44585bb00de319418946838332382c6e4800f16861a0c43e862910311a0e3188ad90d06225a705c4210bfa11d4016849f02e6378e56f83ba9b9301bc185424b80e217fc6ad86f31dda041c125804b001a346e0fa83969a27012c08386f318ae3c8a588ca5511b5092e2ff8d5b0de63bb4083839d027606640df81cb010a1bcc62b86f30056009c23a84ab0b4615bc28986d10d9e1354588824b146605840be4b119bc617d2234c5ff1ab6041c3798431156a346c55b8b110a221354041807f037e291c09d8397005e012c129827f1c3e07d41df81771a26118652a8e0b10e218b446b41778bf217dc20c8b9100ee05da22dc0710bfe356c3798eed020e116c017804b08d2118455a8d1b156e2c4428884d5001a020c523839704a6387c0fa83bf0c4e333c6e48e0b1a270f1c68988709c17295414988709b9317ec6b8c9a11269116e03885ff1ab61bcc7768107027606fc0e5808508b6315e0068277072d116e0cc845a9033333c3418ad91e9228e444146838b76333c529860713621a7c2068683103620645e387610e06315a22dc6f31622116c6b8802d00de35926b8c5ff0c8e09146b2cc8f1101356e08386f3087e2c44041807f037e04ec1cb8dc900b1332e3ff881f0d492cce26580b30a1101c60388936940310cc47e49f784e20ab2038c0711241019e21080671ae1272e3b187b504c501c675180708ee3141435f8ef50c1501c603888ec88071a7c45e40719e5e100c1418071022a27dc4e5877101ce041c50187930aee246437c87251656371424a859910ba0fb41e78a01010e0cfc5a48f29112528062bd807d17fa1f246b247939bca058c3c988b1114e356445547938f2624c44e6c6f9165628046f84793939a141c28586c30d76132c219874111fe1a7c6a3836f06e21e4c70549cd923223d45958df1079e0f442ad854b0d3e26740db8dfa8ee327dc2018071154a14bc07b857716660f1c74f88d281ef0a0c1c181150ee23a7c6f280f71262371443140f78746273c1c18115199603dc1e880bb0f360e8c4e6800d009204e40cc85a307da026460f47719ab63bbc7318c0d07a2292c5958df1017612542a5869f0ee13a7e5128f6093ef3cbc03889f701ce041c4e58a3914052e167098203055a094c1368609001a170c5c24de59d3e22c447d891510c606bc68583ed0a0e0f447b186c3079e307c03e837106de1f2406d8de506853a7e75885070a161aec2648f8f0e820f3c0d783d10d3e0fb42d18ed31d3d3ac647a885d035e3d8c1e883cf1ed9280e5018d5b9dde0f1c4678d5911a527de79789cb13ed28de1e780991a0e28dc4ce4b558a3e22aa599c5770ae60e8c5528915115623d442e862f035e342c1e7873f071e094c30486c10b820dc460480db0b4a157457849f793ee01c421f84031d6228e4501c3c716a927de038892f080601c44fb8aa50a5e280c43283d1035e36bc1e383cf0b463b4c46788d3177612c46ad8dc29407332c1d189cf140603de1c1811501622ccc40b8199010a021c2d18ed307a20f3c7b6878d183e1fec3cd84b301ee35627b6ced310ba341c3c68daf0e821a7c5824ccb914e214445584330c5e06bc6e1869f0d4215c47b18ed31995280e38883a3022a0f441e789cd07261b2c006800f009204e40cc85a31da613e420084290056280c7b68a0503c13db6141808701521e0c15b87730fea189c01f8f650965280e47a885d122612c46858a03136127de038843f08060e8c758852f1eae3d844d5814d13ed3d861d18f571eda3d8409c4f6d874601244e6800c9ecb10cc2294f57809e3d92797cf2f1eae14947c28f910aee3db47c54f91999e24627c2ce5f1b2a3e127c5c40300a60e8c4e78a4102713e1645a855916553cbe7ab8f2f0a4a3d660738f589edf3dbc48a4f599eb23e127c4c4350c193e1664989169eff36544324f2f9f063cba7b2c1cb02713cbe7ab8f2f08053d860df89f69eb315dc48b49f793ee0e3a797c0530746)))) (q (q (q (ReplayFast.packedGroup 6 0x24ea022cea3124223b40228d8300ce01140388863037e12647c28283022a100c2bb80bb00a603dc07387928177100c2bb83cf07a20e8c14180bb01ce040c6f28443028606640f085a31da6021c56644039232371442e41bf80e2246c36584f500ce218c02283a3050601c408a8403009e014c48a80e7139e02140df813c8807019c43188b1124e039c2018b451d69245645885770f263dbc4da8914924f01141d18071027d246e02283a300e22a8c0818927009e246a493caa302060e8c0a181cb12372e1c042491591fe333c47948b19f22240a431caa5008912667a78f471265019e03388ec88c318fc4e289ee80cf01146c180668567014c20e864308e102ee1d1813e80cf3e0c03880450746019c159849908c202ec2208053074622c448a88630aee06bc2d184ab152e0e4c23680ff1e2522c631485bb1162250443248b1874621741e881af15920c6c1c88b4904a6021c304873f1ed902ee7c385770176250442d8c871925118602283a30932041c03882b300a60e541298067140622c421884610175126602282b300e22a945078498921310042f444998746014c4848577078e12644688c9301ce04fa24cc3a300a62e1c3888a2f010a072c24c814092130e8c02989031f022e1c3888a2f010a072c7ac8140856701141d18071087e22c44848045074601c421f88b10565218626084f485670e8c1598f810aee0f1c77788cf1776246a159c3a3170e1c445178085009e3c82033c04500e2019c4f58aa508820acc49388611282244a159c0530746190c15984710842003407f83929407041c4d349eb808a0e8c038843f1162242648483a3050615dc6438de492130e8c45588f5122a21743178ac91a160ccc758873f16920e4c043804f01fe2e1460f4067808a0e8c038890900ce0f1c46b8b870e2228bc792808480cf0e8c02989cd0c860acc0068aad0882019a4e6c0ff027d242602283a300e210fc45889091226249c47c8577136b18bc48dc4330ee12426484868d1dad24260388045074610fc45881150eb60e0c7378e63078e222c69d8a028ee33aa43b848e795c20502458c1071a2d213e506800c808b248402288ec9033061c28348139e7e02123d4cd6d05291a0e2a184da88b7157c594440391ce242205dcf011211011605d8045080621e42bb845b139a220a22dc0bb1f31100e05d8071078e21c451c8883199e282443b424b848e08cc4f040bb9b963a8c05d8f4d116502ee02280710706045412585770176218c42886f10d06100c72f881310cd100e427885109fa0e0c388840310b6116c22189ea8807213c0fec4f509a2399a05dc24b0aee01140388a39017622d437c8ccf1c9222a41e88f5d116a221c52581fd165502ee08a838310321bc42bb87a90176039c6498b2681773d742bb83d1079e02ec4e6890c81770b8c2bb8383022a333c52284030176054c3ce80c10f121b3c0438a328f5315dc1c1811507a21ea4341c68312ce039c67d47a98aee227437c8ccf14961ea46f848198aee22c4473893110271be45258df107a21ea67af864f1236141a24cc0e71f2d092e02280710496218c428885d0de2041c341884f0932397c504885a89331c44504845b020e2d8452383ba88b7216431d89b51ee5092e038824b115628e445a86f90f522824454424b808a28e41258f911232240c5258b2b07a20f3c2a5849516e22b12125c0710de6041c776824b1e3a1a0c2018ccf1412116a234cd810bc9116e4488e7f16420034042806f037e05fa201cf1d113a39fc006806f1e7e02140bac14f02e9092e08389310496292c59583d1079e22640fec54b092a2dc2022c045124101466858d7c808b23b4028804500e23034028804509ba28da0bbc9b110f901460288aad008a28e40bb8879168a220a0bbc37b155a05dc7c684031dce2d144334177955a05dc0fe8403968a22d20fecaad02ee15dc0b184dd022a116c0738b2682ef28940b1863109ba17fc038811511562ad440c84fb10263c4c74d404580a201141c18115155a05dc0fe8ea3115107f65568383022a3a8c4558a9f116905de2ff840302ee349c43b4177999e3e440fe8882808b0144038804502ee0dec731417786f622a45568711115615dc522899501ce214409e81bf02ed011602880451cd20e0c08a8aad1e9207f47c0404580a22ab4022840382c60dac4a08f86808b01c4028871106d61c7c022887710b612645178a2d14b202140e58403028501160388051008905de09f813d1ef2028c0424045955a1c44022884d10f228bc2bb8e87192610cc0738875027e3de47914045955a1c441b5871f0706045431881fd1f0e05dc09e814301fe00bc0228ef3112501165198a5900890146476846900a22d4c0388e69181b282460683c7168a234a5aec21914a92d4e2348051146f01c47348a0f97aa283a234c39d116611a44404941835e15dc1f683d10b463b4c4a08a36968b15dc595855b0a960f3c6f883d10d3e26740db83ed156f02642d1446980a2045423480e7020e2adc773885d0aee2c9e7af85069607107c0164ab794722ada562cf5d11252ade0b186310bfe0e0c08a8d27156a3d7440c4ab58676084470b896688d311a47738864921f0d041f6446980a228e422dc1630bfe01c41c1811508b6092c7ae8d268497204c379839704963e4a22dc63108d2116c40c44698676) (ReplayFast.packedGroup 6 0x3b344b94a458e7e193c68f8a4497db0f3455288c696cf04041e688138f36231a080c9351ace22041e388db18fa1ce41f487591ace22041e688c71e9a219437c80690b2e211c0e78d7f0c4e2ed43188eff0c7624bc29685c90de204042618bed10450406296892f122e337c080843b020e09e413d800d16ce204a6bfc8651f2a349c44d4d7d879a35ae75188c6985730ac0924d679ace24d437c88811166052443287251ad619d444d8c671b9535ae37c8725196e2cac24a854f1a59359e73588b31ab73a8c4234d3b8cbe1752247c19f091d209e6fc8075104d327e0cf8c9e98cf28346334d27941a388a68ac03d0529340e56f8e3d0909320e0108bc698fb32dc5f78c7d04a10d5e165835698cf0dfc12089a3801a237e0a98df900ea0eec38d8826821304240a680c08ee3013c0a1462b8b7610cc26183830d8a237c31583cf06ba268a39dc6b90e761dc246fc4c307061dc43628b370afa237a604c1f9001925de2968977027a050c0818f2297fb08541774be99c0a24ba39dc73b0c0d29662618ec2944726d431784330e7e340a4b9c9b50c5e10cc39f860c82b3056404244af952e0032247c1b10f0901a60348920811308cc511406987d21ce426e8069011222ca178c8c90736220a044cbeb0e720fa426e8088857f035c63340898112250207dc03d0c760a5a046c6710e4502264908a59190601145f480fb0aaa15641e783d1078e06d4044833f06761e0c3bd82bf024e12bc04642bf878e035c031808d811a12643cd8870811b1c441dc8735057219bc17a40898ab20bc41e383cd036a236c04382e30e220afc1dc873506fe016c046808916ea07dc2d1812519ba0b6c2bb80e70106078c0bf885310ba1bcc1cb42f1836a15542ac83cf07a20f1c2478127095e0bc23cdc39b06f512be0088d14891f0f441e787830ef60f1c06b806305e3236c15fc71107721cd415c8eb681f72fa452c81b507a20f1c1e68e59026616842d28577091e12bc19f8093011a049c09280fb0f321ffc6a682bf05e219bc7a888da891f06d42d0873f0aee169472c83cf07a20f3460f87850f361edc07d8ab3024a035c6a6848f067625cc2258c090892113c27382bf0b8a349a247c1b507a20f3c3c28e590b4215dc1e68c1f0f3603ec5598d4d024a1e343fd87b70e7e16941e38bfd091e123417882b913da236a5fecbfd057e1714259803d0896112422784e71a4f181c361826703e52fa61e3875b0e661c445f44d2387363352641c069116531b63c68bfd0ff63c6a3bcc31f0c1113be345873480d301a4476404389de1694093809318da112c25980430ef21fea622c40f178d30fe6b18e84984335b40924b73843208443f44b519ac62ca41b8854f190524ce5f78e5104a1241634482d30619210e20684ee8f47172c2fb4069808a01a4421883f120a24340da83ed12660f1c19988d107a2292c622866f05d6080c3d18890908701a40228b511086248c06c837116e61b0c1ae835f0a9e15841bb8a9d149600842ef8bc7163e1fb43d68d63044a32dc60f4b5196a20364610855516192d4666788489473005406c8219006e00f41038c3e80d324840348b51078e28e44684d218122005469a4c45879a06d41b783771a720d741af80d5183e1d8c048891b0f3231140924b518aaa2d44610c1b515e62fbc1288ee307da0f341458d2118412d460228d2280d301141e883c700d22d4441f885b036a342c1f68daf079e0ba25a8cd9516a22c32034c045078e0f44693883f11a206d438883ed0b4a0f3c1998d8d013212ac1dd815700d222446b38d389a4f011458680d91a470f1c51c883898431b0c1ae835f153a005c3b18b1f0f321f5c209844b088e168c7438c209a431b0c1ae835f1da22a7420787630eea1e640218079188a35b252cc045108d01a63888a2f145a021438f8a5916ca33841dc8485001a1a44034896e924f12444934c41840e310268bc3cb1cf63502689cd491b513416367871b0e323c2205dc3cb1ac63a146a04049809210a405d424b883a092c5374c95992a2cda67dc03b1aad0116022893684ff0fb4028827e992b1f8421b46238b96188a643c63f0bf131d63998c598e6e1b3c387870d18af2f0424247a58f0a1db46bf8e1285d316946c680991c261e243c187a50ef6052c0b6816f01b6123c174806497e701bc11b8bf2981b08f41d4837897e726dc1894bbd846e0ac25ddc63f125d2e3e11b8b8e970b0ea466a4b71868e38fa5b0cbc704160dba59dc633086635aa413c4850e322cea3f5c6a30fd6209c257878c96a700ac0064b45819a2fca59dc153077a1212593c25f0c6218344b884311a09011602288ec9643097c5de4acd89ca2b1666b85e4956f01f43e48342956b01fc03b48b1843622c2551c29518be010254fc915001901161e68045118d29b62ae8d0693e318f42e489f0948f037c4a84a3783463a5a507c3cd10dd280e61789eb8d9e29b24e7c029085927362d08d210b3d040608081e09283333c49a493b8e223132493c4950bd11f2e310861b03ea1f2a48dc095156d2456120837e9163103c2f248638d8a1cf4304479382a6338436780c089330f341e388b888cb26241bf440384be11920f0c4d7167506fe6b18f530e4d03de10f8376808b011449b40bb848a3252033c3a30176273403340bb80920df41158071931a13d2033c37d1c36)) (q (ReplayFast.packedGroup 6 0xb9453b8b39030e04940908e5908fa1fb400982350f7620943ed841304ce1a942268ec6910b22141d98a77030e25ea442c6f70e2e1c9444288cb0cf2312a4bdc1210ac21ee406b8d6312f62c3c3924c4b96a224b2587c881158b2cd45a888c692f71c843b0877b00c60ee415c8beb05e922661e587b91ac6226459c872b092630fa44cc33f161d0406080887b92f61aec6f341018202214e18c83ec909b1ee46da8c831339139633b872a820304046318101076601a42728c4b14ee139408083b307da0d040908127057e01f41c4838705162ba43df8cb31b6a1f161628eac89cb04041f68c67024d08d63dc8a3503e62532080c23500f20f2c0c3818901ae031c03483ed024a354c08085611672103465941018f8a1ee40808b390e4e28d439586f70df611f43f683b90f92254c15c8cb30686177c1438eac82031394080828b051a2b146594101909a226443d81d302011f1642987c519071584462c40d16711f163dc87c490a7231442947c585060d0c3e2889b118a36d43ff48c5957e348c4624235846a0ecc03483e9022a0fb453b8383156e2fb6141890f875e0dea11ac069010e08d44878899909a221443587c18e2e28ca11ac2350db21b746fc88891c0a226211ac06907da0ccc04881250f72021c11a8bed16721cac24987c097db021c11a85610f8108d66da86fb0e4a1c9c337865109c21b141c3823510a7225c5a888888f83035c06383b30ffe2c143e687c10ede0f9c162838906c6214c59c87270e561ae43f485df03e5214e04384e110a61c9437b83bb0772226c1658a1394262192429c7e90e42335c362462b9906094211ac23507020c4c186839b0c560b2c5098852961f15844ce4101909a349c43540698dae04040348dca92670cdc3b6406980d22fb41e788b3113624cc60f8c9f1ef501a65f68b0f05061c7c36b80690b2e0b8c64388b301b209445f78b0d147a00845e38491100615ac29b8e66990f069c06983ed024e0f441e78c6781222ada5f6cb0f022a2fb47598711079a377c1dc8b75118e33741cd8e0297db348c7354b0f9b962c3c5f688b3113622045fec21104a12fb658788b31102036473a893b12512c3e5878bed0e22226c440886506763acc3378b750eca0ee429f82b917f92fb658781a71ac92c3e1718c671102219465b83cf034e034c15f83d11bbe1e140a2877d02d605b424b8064937725141bf48fb91f6335c2f28d510bc118ae31583b6877b1c641de475982fa01d46f1462b85fe0dfa2a8c00d069e392a296c8471dae14b47a68d7d116514b676b805b108e14b444088fd0aa2303445945639b0a0ada2a8c6d71102037c5878d0b148e18ac3ac8a3d06e2158c2a882030fda100420486c106ba321c002892f0f7618bc1e7869f04c61822296c8471d52016c76b88810c8614b402983cd17da231c48b83a31d463da4459844101be11c420089ba9db324ec46d4ed79c3a016c1e388db0e222194768c4ef185e340a3acc0df0eb228f2766ce9f1d6f038475ac21d06ed3a7e5b089529973349c46d4973938622ca47dc54f197118ae06f837680b7242c1e688c7078e236c4948ea91d3e211c751862b12e622cc3888865039e0ee447d82b9043e0dbc1bb8a2306ba03844a9817f183e016c19f82ec92e73ad406f8f4d06ee220410f897311353ad675188b28c5718ac45948fb90ca226c0e78d268c5723ec47e840708d222041d18aa51ed2245c315892e9d63101c51e4ea98dae1ce41f4804500d220fa74fce1d1215202e3ff880b1e7911a610c84689b07086477248fb8c5218dc31a88fb1b0621d274dc235075d3a5e2b087e89d1f1eac279422f845e226a6eeced31bba168a743c6cf09a63e4c517810e97bf00f419d8bde9d0b03441bb4e7f99ba0e5a73bc54b1cf92d4611e8e76947f036451f840916a139f633e8675160939ce2dc8e729cf71c6c3694e698e3629aa731c64f0b82181a3e8cd391c6203143e84e5f8992141a72bc6771a59394e29c84c90a09394620584529c7f190c6144e238d3629aa67dc42909f506ae1a081aa8e77082c4a6462b8866043439d862a865f00d467d428185b21a6c336832f0501387e29c899c9c3b1b5c0804e178cee1782705c6f104ea0e5a702c39b1ed1175633481ff0ba9289e1cd8a269bf308d41bf4d81966e049401e8037180d1a0e05f868283c3042c0f04c3f866e30fa593c5cf1b011b963728b269bcb18d47474dd98dfe394a316c6e50c5937263768b489b5f1bc478548f78de623da6d4c70b1e310ba618c82e89b03120c73e4b3b8dc62cea4edc6ed13b52c861418e56950b1bc45424907899e241a001c283000518b63168b209aff1b8474346418c82376257ec10d15f910ae23f842a990f17246434a598dc629626b3c3a91c35323628e8c8c9a3f1bb4783463f8c7e3be265ec1d71c392a562e68a9498fb1bac79c4b998dda0e5a5b3c6e917312a763788cbc939f175c76c44a5894a273a13ec32b04f9291602782ac89db1afc2764a23819a25de1af8370835706ac1f6497387461c4451689768eb3384c6418370820324d4080828316ce22cc5258b2b0ac21d6406c83710d860d741af8377153a177c0108b510ebd1d6637c897b10ca01a442381cf16ce22cc595854f0ac2292c080873907d21d641e683d117da231c48b83a31ed224bc52287410ade16c429688fd1446) (ReplayFast.packedGroup 6 0x222c48d871717cd221e05b86c4820324d44cf8b57020225ec444888711260d64078837101aa0e2c57583c9079607a469a81b1165925ee5ab85970e72231c2c0cb9f033e06c42c089168c5725ec10e8d388b0303c41e485808203267c44d8b570b2e1ce461288c70362067c0d381990b2e1ce41e088db079218ac0804c2596ae231c5cfc3c907da0cfc1e58b0f122d2cb609283ed01220f241e58ab68c5718ac1bf4b0f81e216063c4878d101e160439387251cfa132429c85068b031aec37e85810a0d04066b18b0f08ee19f47078100961f21744ce80f10dfa132475585068203217407887890202141a29fc53f06fd2c0e79b800c933f25e458188da8e7706d41f6833f066e358c39d876d14ee25ec06a895e8e7706d40c48ac51da616844cf80d5018a152c39d4b038e2e285a566c00512152ace07889188ad708dc0378b71084a15ac0bf8a3f940a0212026c06f009928f626884848f471a1c3d1404d809a2c0a510c0d112a128663858ed094171fb437e8d4692f72f1c4bd499f86de34e435e87ed0a961c9a4bdc371018a3a7a4b7c5cd164925767448d5e909b088c6bc480592ba01ac04245918b2235a22a4c5550a922b32401cb910bf51c260be809d02f11aa61dc832d0e9918ae0bc823b0456282a2b5c04708bf08dc01643678dda0e5c3a689db0c2611ba18acd3b0da50a8628c845f087d0a6e1ac835b117108963dc86b90b7617043938e970e490406407858080d31aa44974005909a01a41128a5b02020364086836b000a0fa408a82a109fa130c5878367034e06d438483830dda0dc41ad8b0d147a201431587cf10060f9c2b583150a72324c0738393072e0ec413a88db07d204544b7874f0536217a4b7c6ed0e8a1ab43338b7a8e13040406c85ed86e2113e1ac88c687cb14f41da429b96f6286c1d88b9904e21bb45178765053622143a687450e9e164a150c069044a296c1508a19122d0a861b381b512410a6e1dc82d30776053c5cf8a1b17323e4c14d82a1010a28844b7436787ca040406c806906e20d9c1f643e59aba04021b3c35b06322b146c88af2851b18ec318863718ca0f92143c37f1d360dea0fcca9b0e69077e0fb837e82db0f04464410183be089445986db00d22cb452d81010dda267c49081b507da0c640b68c93156604942b780910e9a1e6c3c2869d110235341438d81051a170c304416d80d22cb452d86ed0db624840da83ed0986039c1c983970736094c0b6888111b60afc19d8d3d01d6226c3c6837f157e080c4948bb5052602e408c8708820307e426183e9022a31bc4638c170782219446d8f3702020dea0fdc667065a1ab20fcc0691921077e48b822503f622cc0348a5b03be06d422741df8782231c1b3806914b628641d9800509ba0fa408a81f903be32b20fcc97b147e120c2c784d519521cd42a3815506fe17b40fc8a9f0d2d28fe4408a3f07d92a5e48a8994947f0cec513ce651135265644d89f30019113e50c892086cf1bac513839b152e042c70d800c84b3081412c8366844b001449a41fb800a08940fd844f126a22cc46d879b02db377c0a28921036a265443280d302d926564bd8d0311022d94647416d8ab205b24bdc8811eea323a227c005044a24d445988c711b60f241e58ddf12420fa408a844f01a60dec1bf8865075e14fe79b8944889f06d41f68069024e30d404887890f061e1440787f50b06265476985a31d5e2194259864d02ae3acc01e853f089e210e2aa8842889f06d403483ed024e30d404887890f06267455b880f0fea19cc2c185a30966113c6d9422583f63c346e641fb8e161c5c46e406d832615042c9400580da03644bd838300d20dc459486bd06b60d741af856104a22b1451e87250042177c3b18005163e1f343d887d707ce104c18f8319147e07ec1124b9f9c160ec450d4b0f83122062562c18118c5267e0c381891925266e3dc894c80db01b4459497b918e01b46ae88b2928f2e7c497487d90d6278c43e484d80d224da036c06d12f6251c1e183c5109a06c40cc86ff022a13743c687b90e4a39f4001889b1a462202426c3ed0dfe1c9c2b087b9187e226c69188810682213465f497b928e25e61e088c6928f01b446d48cb8db63442429c541133d1fde16a82d9090a251c3c0c65b010904061bf8945075d01b6080806d0332069c03482ef90ca0bbc1dc876511360b4c61242b9890e1212036c069046a01b20fdc63b1a2901b608081b50362067c1d9806900da1ee46b1889f10a629dc18a8069126e069c43283bb029e338408a84fd1baa066446386ed03f60ae2036c06900da24da25cc24706fd01b6465810107d606d40d8819f034e0664034886507760ecc08a8ce1029e01b44608dd50dda29dc0fd83150573003471c808480db248437583bb029e1d941dc82b905c613742c4874d065a199c592800903ee07fc2428085090e01b425c85af0a4225e43dc8d630ffe2c143fb878100c619bc56284a9096a23f44408401007a115a4bcc62712f232aa465c1010362067c1e487b91ac6267444fc56104cd0bbe38b889f1a4e21a2031c2f305de006c03148998dda2a5a442c66719b9040643d810090a701a41e587d5089b266c2c042e580f20f9a133c67d0e550406429810107d908d638b893682030404034833f067622641d987b91ac62214393872b0d621ae433e867905d6))) (q (q (ReplayFast.packedGroup 6 0x24761ad8bef12231bfc1ad810d13ba36d439284950ad2176c474c53b0d8917262e48aa091b31cac33c87270df63524111820f1012032459448cd80a6147c1d18107027d22766b1889f0f721fb2022c10d09aa143c533858f0089225e1028213129922562a08ad0912704341ad87050d89223657a899d0f0a12b43b1803508a91d660ab875881f30e2c0c380f89117007469a439589822c6c1ca45098406087c4e9425b81e2130c28487d50716095c12f825b0312301c21b80371a9e1f8243ec36107aa3af2435c0d717c520ce3198d14900b0b8c5f947f78e3239a2046c6fb01191d3e38b83b903f61d12384c36f0d823ba2359c4fb09a63c4a358c5770a151a2637683908cd31c9439384951cc61fa232fcd630e56156c3f645ef86b625922d5cd7305960eda25cc6ed16f6347c4b78a4c881737ac2fd42d985b20ee21b3c00b0ba210ec6f7430998a23242126c47f09061a5a07ec0fd02710806283850501ea301a0d5c7410632341a0c7ce2709f105de6b18d468213101c31a8ab1019a03842a48aae81531be40d58d491cae1c92051c37b01520e741cd86ed0e160dfc39a80b902ee0424344865f0cc21b4c5bd84cf09a6063c43f80a30056346c12640a386fe05dc3858735073a042434486ed0cbe1b4c3308b7b031e134c26780b90e661d3c0518b0a831f05e40bf897b004e2ad2084c109090905de38580b90e661d3c39a839d1782128c25384cf09a62c2c051817e82131bb438580b90e661d3c39a837f158611fc2688a710d2e063c01583090e1205fa05cc37f09de30bc51e8ce881530e741cd86ed158602a455f80b90212173411982f10d9e133c1b3840b09722cfc2d584010c9217dc33786610402094c2f78177126117be39286b90dfe234c46788ad11b116ae32485f88973107457b88e888171bb417884d1099e1b3c1cd8ac314d617ec2fc864915ee1d743a287471832020c2c943678b9a1bb45378279087a08045b38625065a0b72178c4f90d663cb436941779106212448c88ff007a3d92084c0a90dda042427c84f50d661074214800d14d617bc0aa89ab161e042c2c3899e8213134c25c800c81731c5c1bf8ce1131102a61ce839b0dda02a478880b90e2e0dfc1dc83bb19c228bc3b282f11d0e1fdc6ea800d1462009c76d40b9815202e44f9837f04820424293807082133c441ce86ed131a13e427a84a5021205f40bf8dd503a616ac2d480851a620e5a05cc0a91e22165c1ce839b1586058c26e8177112620cc446889d112e21ac44586db0c6e1bfc1b387250ce219dc2b483c3078a32dc26485390a7a02e42838cc701d61b0410d85e50802102c57b888e82ef24d41cd817711ae21c4331c637062b085433c8a8082ef1bfc59a8724815305dc26784f909ea147425282f10152002c004842d08fe05f40bf818b02c102a60bb84cf09f202a4015837e815305dc26782f109f213d428e84a5085a04242408bc101520dfa0f1c33b110102a61ce839b158605fc12681e3010202a440242f189f21c5c1bf8d1f19c200ac60441778dda0e7417884f909ea14cc20b8177031e0dfa0bbc39d05e213e427a8533083e105c0bb839b1c2105de4f9837f02ee04240bc89490dda1b4c18a815516450c563768593090a198c3a642f19586130436784d309a20dfc46686ed05e20ee451781f70b263782178c39d07360c54358887d0cd22254488892305e22272488cdb51ac6225a43ec87111061bfc43e48959222225449388451d32247244ac833112a227444583c5196e2eba493c63706762b6410a8297011e249c148818104a60c7c1cb80e71c3e141a488c91111263a6442046b18d621b6c489891913c6224a474c6ed0bf619743ae87448cd30d9c491889d0cd2220a178c383073a0bc4334ce9910910d9e39386ff1116235c33c872a831f25245ff40a3831e028c27d418f8f362bdc3768ac3031a062c0c7839706ce1b3c3a3875d06fe1cd40be81f5061230c21b3c17703ea0dfa051c8e90dda3d6c43f8af71586078c05180ab08de0d9c538859286cf1e6c32380ab014634641b386cf0cd123a63768f5b10fe2bdc22088e91a3219a436784d119e2276a474c98914dd23364f98a9e90ff0634087466995ee13dc28e8176862b23bc44688cd11d219e44a5417786f60e740bb8b9e8213042400641778dda2cb418a837f0f360dec1ce8ac309f2105c4a4802b049a0b8c20082030dda1b4c38485b90cd219345bd817717b2179463c41779256275c0bb887e925724ac4d8893093af30945f389d6984b23644d888d697cf1bfc1e287271a7a2ebe1e18f52862b1c2c18a8734965b0dec1ce8b2d173f14cc27a4b2d8dda0dfc1bd839d15862cb427c802b082e2524384c4850b22078c5d78708965b1c4c6804b0f8e2a151a2f7c47f0e2a10b42f786d2933f0df41ce853292f7134c268816091ab07644b58044915b1b6c219862f0c1522261cc83908b03060477d41018202231a24bc49705e5040644d81010dba1ce444485970b010406566810107d23c443ae453f9c861a92080c935118e040439c853f1112224c44a80f1036a2cb2444c6dd07960f2442f895d161e244242fc1b11ef514fe08086eb0a7e22241e4895d10be25ea444c8891129217e456862b193d14fe080889b078225ec29f81b511a914fe4bd853f10bd25ee1f68e89124122266af83c11ac2) (ReplayFast.packedGroup 6 0x155c5d682d10d760734274884696d307545b44a9b926a19bc5f9892103aa2dd454d869897e7155c39549eb8d26222e52388c68eeb1594395475b95d62544408821d01923a7a349c71711da0eec44582e30d2624d460485411bfd1a4e4768b7b11160bf438b8a2d130a24841dd8b750dda1c7c3ba88b307321d6c60a8ddb171a2e8c349847f02bd26164b18b688eeb23b44458717169628b43ba88471b4e219479b8d731991222e5bd8b750dda19bc44d8cdd072222241cf88b31102084442f8da11269217e38b8f188eeb0e843448b7516f633741958bf28eb71bb44168b7b073222245ba8a1b19ba37541808ea68deb041c1d0813c8bd710d463944b98eca21920a8c73303ce12e41448c4f0ea21cd47a584d1125229c42f586d3083a23f42f8847f153e3194634810d02a2236c5f38a4910ca03444238f33122e10f42bb86f51102084457588c70de20e844da46f5875613bc4da86f489df09bc30f4151821a2a1c44084ef108e03440a8886489df3ccc1d589170aee0f5c46389b50de112e639a8f4b137a1ccc268892914e217ac3698c6518d223b427784b911b6217c42385290eb60f0437688c6897326f4476847f153e13445f388651a16034406d8763108e14a4490875b159212e419b833f118e0f2c3c244ef8e6a3d2c268892914e217ac3698c69083a23f4200847f153e31944af83710bda0ddc46d835f0de212e4379821d04222f9c3b1862f126e245c4328775133e10cc36a4151822a0b8c4458087150e17bc4408929185e26144f584ef0e6a121454f8a711cc201dc20e85f102aa05440bf8057001a271c1f989f890bf23b4254c85f095134c649b85878b0e248215cc9291216100415c841491170d6c1b880d5018a0dbc105876f1a4624d4254830907b60f644454d238dfe1c944ee8dd90a7a39f2254c35b06de082c1b883c50786222a212c425095115ee2bd81810b41348628e850e83d703440f544038c62100a68dcdb5124e368c51a87270e560dbc63c86fd1b0517fe37c8176865317fc1944af78bfe2bda2eac5ff0ba907ee2ff81fa925f3d9c49745c98b9224ba3a7c5ff0e9d0d9e1b3892e983317fc60c42a18bfe0a8268cce0b125d0a062ff82809807300c4974d159ed224ba125c24b125d23862ff88e088c311844974d018bfe3e4a3e5c7cb125d27c64f8892e991b32344974cff9e3a24ba600cc01125d33c667f892e99db36bc49749db93b624ba5b3cb67125d2a16542892e8c7f18fc4974a9d953a24ba675cf3b125d293e527892e8c83190449748578bfe215a593cb27125d08a6114892e99c7374c4974cc799da24ba659cd97125d27d64fa892e995f34644974c9d993a24ba4f7c9ef125d208e411892e94cb29944974c33986624ba654ccaf125d2f765ee892e982330444974b3f8bfe2cfa5b6cb6d125d2c5e58b892e94bf297c4974a6f94de24ba541ca83125d279e4f3892e84f709ec497427384e624ba30cc619125d09be137892e84f309e4497443b887624ba309c613125d1a9e353892e8ba31744497427584ea24ba374c6e9125d1bbe377892e8de31bc4497463d8c7a24ba356c5ff0d591896312892e8c3f187c497461d8c3a24ba310c621125d186e30d892e8d5717fc355493d8bfe24f2308c611125d185e30b892e8b9f173c49744418bfe1102323c5ff0c8d19162ff8644887f17fc21f46498bfe192237ac5ff0de912f638b8b1a82cf059c09244a1894212f2647c6bd1759321e1488091052528ae01e8a2a8faf00f407d8a7d0fae0a4a641c0f10dba0e2c18f825f180d30860d98c2098f303546714bbd8166141a5b1c8471102245c5b188c6808f011c5de4c678dfe0d6c758872501c20dbc107892a97c70dc407080cd17c5318e4e983ec91b336d46a4895115d6036c06488d9041e159c4a64c4b99f601c2586c565161930c606886710cee249c1b8837706ba088c4a68c258aa62ca23a5c053020e1d2c589896a98131bb438587510e8d2b861d083f706662b74081813915c20e3a5ffc71117a228b44b54bf392d62f421bac415003e00841ba412d92d604b458942b38a560aca5f3c1571cc106460c889c697c73a7c44e4bd980a60eac15b4b5993a22d646424baf909a1fb23a5c5250e952e7e2958e3e96d735cc2d582cb02e60c3a1dac35b076905de31581769677035475a4b2d8a5630a2311c37106ba0ddc0da8121024e0fb40c38091002a3bda174c55f1a16352417442b98c4629c415c4b238dfa152c3914b0f8b261aa250bc1a51c8926ce076819b02411fc638b8753142d1f5e18b896c889715640698127024226cc61a85a1161e112c04980ed002e122420987d70fe21e0c1ee858296371bac3a24b0f8ab22b6a17cc2f9064a0b6a57bcea30e22377c1dc879b10ae380a568c0e7151529161d1826d148a372255ac3a301fe3d5c6e44aaf8b5605ea296c0050a5924ae4af835b0e4e1254086892309c224aa550c41d1ba12a7e6178cea950329c42424a67980e142a518c4b10b3d278e5c88c9a93af1c9c73b872493a70a4414b8181063e2daa4cfc1a701a20dc41f683d1079e0d741bb8d21024d266e4268d38845708ac1bf497b836600dc2d28099052d25be69585e8911b18ec36d825f08662cec45685710c1a15e436085c30b820e2c19180f3111924c6670800c925719443624927818a25da491ca231335)) (q (ReplayFast.packedGroup 6 0x112a4dac6df136932ce1418cb284031b9c100410185060402515c3e91d8918ce3198a2a97cf11fc5f34a9987562a62604c52b18111b863718ec28d631b84358477187561dc23a5c3a10e9527f61cf83fa9243149c4fe48d5810223522cbc52b198114be2cb852e8a6b165c29a45338b2e14ca3aec5970eb912fe2cb84be8977165c25d45958b2e16522c9c5970b2516d62da89208b5f16bc49045b18b6224822dbc5b7124107660ec892083bb077449041c3838624820e3c1c7124107260e489208b0b161449045a98b52248228dc51b1241148e29189208a431484490458b8b1624822c6c58d124116262c48920896f12dc49041cf839e24820e9c1d31241169e2d389208a5314a449041d583aa2482293c5271241346e3428a288ed71a2c61946a58dde10ec310462b84721722307c63b007a11521a1cd8d0ab6351203cc1b507da01e439587270b4a363468d86fd091a18ac3f44079836a043431180d5124e0fb418c855b0a96282c3b5847d129a2bc43158d39101e1f2441281e906861a9403c80911236183c09285030b0534ee52a881b129534d6256855b0b492946493810d03d62fdc06881a906e2049c1bb89510d7a0d7400a8ac514a215dc6b68baf9c920f825b0c1b507da0cfc31180d516c234d240dcbaf0fd11a0631886d90d7a1b0451a8bc70e4a182440d84950c9e1a0253ec0950f8e327c1a24447888e26c24d6c41d0a5626b2223ca7d088e301268fc2191a5d319e3748746902b20541854a9992d609c454c8b12947f1c5c7128a3e943708e4186832b055e0ab432180568e9f1bb43a749238746286a46ccaeb041e00746da88d90f1e1cac2b08922943703fc50d491198ce244452a491d923a2952671c2d30d0e0c42664c0d106e21af4618872499671c7c0518100994f329c14a80370ed931ce1d2837a8ee3075c3b842b78a56092a027c04f056d315e0eb8a64986f367c4b34c29863e0a3a60ac3230d49302620e82b31a121102278c41d185213c427c4bd3898a1b4a557c81515ba0bec0a78aae978b14744f34bbf873e1c441fc83bb07f60d2c6e04b9d92d605020d2c127024606945744b698ba22d8e37886d285fb233421f8daa82b71ba43698a4d07760ee430b806902b60bf4023c04701092d6618e82ec964b2dec2ea8d1e962f09f43124b0f87562c2e4e38a9b82060e3a53ac3f713db0eec0a789c693d70e8c68a49d387da08444e94985874638946e48a411739258e5b58d2690a70fec193818d14e91fc612f8359021a0e2c0c38a7f1d1a0c640488e9c8d2710c421d8e79122d07161fd83f9038a2b722d9c06d02a21a4a279c5b3124107fe00589f313d5054646d806d00522dd40a886d10e2207fc1dd815d18ad07fe0ff83b882a301b449b88db11da00a45ba86d700561c4427989291e962efc268800d0da61d4c45981510fe20e0c1dc8bc50de60b5448b80850aee0dc404386bd0d863924283818707c11fc638881510bd91d4e5df846489e71b5c01587110bae1d4c42387f11166214c33089170aee2b0c46380f109e60f741ef850b1842128c2168443180d13ce2bb859701e20f741ef850b0a0e308460384c1088614cc27948538cde294c1018379074a1a544ad88808fe31fc417186948fe300ac42385d70dae1c44337889b0d2e087c2518a530cc2245c2bb87f1118e0eec1dc86f11baa39fa3f8c0f10a0e130427c47558de20e5a3a9c7110cde36f44598753118e0ee41d08bff0d2a337410f8a53125d1d4e1ac89650d2b1c441dd889b1bfe2d2c0ae46919b7a22ca330c4cf083f1bbc36942db944222ca090c64b0c3900ae1448e6e805300a44f68692805324dc47686610d261c4473782890eaa00ac1dd8ac3116604842428bc509a21d9427a8865153e13e434b8029004a107c16582fd17fe12ec2998085108e02bc37981a901a230dc77041218cc20024003847f094e1a4466e82db01060c940af8ebb02fe0fcc701402b8cc21c4400480070cde00ac23f84a709461a447a58dff19ba2c9416d80830242057c1dd41219cde1d54775817f09f207341f986d10d962c2c1bd8ce31166087c529402b8cc21214268802b10ca3b04715402b8cc2121426888c71cde0a24007866f153e13e44948697080200ac20f82cb06fe23f465588b31aea220434a884701a2048234ac96b17a504860d48121024e03a401c8b588d2724dc49a84bd8cde292a036c8ed11b61c5c02a806d0ea21d4c5bd83bb0cc2248425e8f370eca053c24284a709461a4c00682d51aa91a4e3b287171c76021427c86cb099e2c3a25ec865126a157c337872a83bf13a4459406d96f61c5c03687490e8e07ec374406d80aa20b45ba8541090a128c27d88ed0d260154416819316ea01b44c285290b520fec1fe8325138e0b6c0ef83ac80db23b402a882d0a8215bc38b892100da1bac26784bd0e9e0cb434a8b1716491a565f882fd126a0ff40cc8d7312d22192274cda7108d015647686930e2e13a44598f1916ea2dec416890b118e1c5c54d87530fe2245c4c286950d322b0424f84a312c60204192832d19660fe41fe874908820e9c0ea88530b522d8c003805492c71d4c4b183fb0b660e9c2b787d5108d261617e82cb13092a6e4858921126a19bc5f949eb88ca1a52274c90b11da1c5c33789eb10ca3cdc42f893515362d2c006806f155e053c56e8b691242) (ReplayFast.packedGroup 6 0x15b20b8c59f0b4606b42b6405f8aee0e1c1ee83df07ae0f3464287830f86017c0b885070a0a03cc1c4803518be0a543b1844903de167c2d186c514da06e20b8c07d104a1e0c3e187fd0f421db42bb86bb0986132c26488bd006a052c35184790cb236bc0d582951aae008400e801b02e2115a0d5c4cb0f4213240a58e3109861e443ec877d065e00541c5876301ca253c2808ca51ade0194228817182e216740b5405f87be0f743c187c30ee632141e68577180e080435884cb07122a8c01ac28b068a084c5f0876280231b742bb83871b3e22bc1ee83df079a36cc642878300fa1dcc3e1882500be0e2c149829101e60d1401a820100821aec00888bd0d46196417a40358aee01f441280350ec606ac28286bb0d7e22f40f986590d4506ae2bb85010892167c2d181b91b3a157468387ff0f6606aa02fc3dd07be15dc36e8db300fa20946cf88af0e3e0e2464985070a161aec26584c9117a301c35184790cb2017a6d9c5771a1e3bf202fc3dd07be0f342bb832f052e343c64287831aae1ff43e183451b5e017c17a4daf837215b42d04d9f915e0f741ef83cd0aee1b7407883870a0e142c610838b0d76132c2188c070f0601f412988bd0f86209434e861f0c4e367c01e8d571516007400c86a3052e196432782f50689367e2bb80f10dba142c21883870716094c45785070d7622f434e861f07ba0f7c610807d104a1eec35f8d9784ca07a431386a30c9e178c4948d9197762202457c5770dba22bc07883870a0e142c1c586bb0c0a22f2457c5770dba22bc6c2c25f0c62360443183878d860e1c283486390c60e2a6c0c5770d7e180c28248639d26218a457cd81079a15dc6498a5901ce22bc6dc88ed1102211c47e88650756014c0e681388c071ae430188bc9b030f5c1e68d8111b5360e3888c470e6536063888d7d921635e62d98734915f22bc43688311b7a21ca457c8b306f60e944d2883a8c5318bc31488af1102354c49e48af915220d443688a7056622ba6b4c0530a56050a6b2c0970b3d1ea62bb87a91a1f15dc48d4ab986822ae20e4c39f051227f40e489c707f132066d0867106de35ec6878a0a97cb0e7c68a45eb842e03544e844ed81e203b43b68ae90fc617aa0d2c257034a2f9406181250336355a0acc15907750b1604682f70cee11f43f687bf129e0c7416240dd81ba103c27688b0929f254c66b820906c6095c0f942f7811a320439186b90bc222c44a7421b84360bda586c0d116191dd639286bd0d721bec37e83710bc21cac3ba80c9092237ca690c6770ce23524685881a91b3202446c4ceb87763aec7014cad8c8627525fac6fb0e4a2ec6328864f0c0d2e5e010801f06ed2dce5118ecc8ecf288c3dc872716721cac51a86fb09260dbc5f1881a893b087c6bd4473879634f46c3447188e61274238446199d603fc23046078c5e10cc30343b586b604341e286c5016e1d9c3b183b5063a1e12563c1d301092af673e8e34955b0cec318825f07da0f2414a8c5f194a358c1e5808f0a7e1e1475f897094ff02043984a0584de00324c9c215067629fa1bcc56f1326162217cc5771369062e1d283f907f6271c502818b0e320edc1bc89c105f12a3e2c4850e83bb07240ee8084948731bc39948d58cf2294a443c25f007a18cc4198be104260cd419e8ae890ab07541fe46538dd616243a340b5803a081c5b98653076a061405a87668fcb043442685db06be1b1405b83708b8f11f44a685c7110d14be41086a28a23125432787e88a1b0e9c09e44eb8a821652213c4d1127d0c9e3f2880e86231bbc2678d208493100453840818102359209bc0d906e504162ac8ae481030414459808104061c44588412f800e002c1244105810208f45fa8a030e221c7c6de8737195a0fcc1bd408186fe22cc387870d090a1b3434585fb0802280c388808106e21b0c1ad84eb11a10206366868b157a3594501870f0e221b1c040835b05360c4439b817d02fe2a3477040818d9a1a2c2fd842708322af46b28a0314b61b5c385870f0e2202042e4843f020a1cdc0be817f1ae607041448a8d07e607441fa81cd0b2a14d4589851100ae231c1568253025d041643280df121502963638b4881030414366868b0bee189c2fd8427093a10642008abd1aca280c52d86d70e161c3c38687110dee1b1c367871f0e6e0a24324836f014a020409b8cad02fe2994193413787e604dc53281cd064f36ec1eb831191a2037c42a4137803a1b5c29a8dc7026e05f40e08161151a165405883930a2636ec21e812f04a607a431287630d3a1f8464283d7117a10e452188ce825f0f5c1c58bb11071020604086af025e23546b98dc7026f216c5f7882e825f01fc2ca808706de32b4057817f07ee0e8409b812f1b76144c21e862504a60f5c1c58c8510e2215446980f31c2902961fa83f1158e32b418880a5028604e429780e70a1a2ab45b68b971b750c4602c8355028604e4193852f0a1a1892082c6cd0d1617dc2fd842708322af46b28a030e161c3438886c70e3e1cdc1898311069a2b741a883f507e22b1c547864900b232b4312843d020a04e26b2c8ed1406296c296890a8a8b192413c45438a8615143694d618a8a05826aec005108d355610183809aa708f41be4d5183b604f2125c5270495353e31e84c51451348621d8d209a8b24843994cc1937e076c2db444b8352))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24da0f7c7a31e2a340a07ac01d10ca03240f7888101ea0c2e1e6893683df01441e483cb1bfa09fa07ac865008a226c07a893b126903d602285d705061d7c51088470dba01cc1018b9f11fa175c44d866f0c5610fc6a4862f03de07a44568609122e144437583791d2101ce39588110abe254c29481e71895011644d835906d624a402283c111b601cc49a83cd06de24dc101820f04462ddc07a890b02ea2194137cd210ee905d638b8a0d1e6e0034037856b1c561214169830b076e053c1a740f586b20dbc111820f169e25446da80050f72288c46c40738782236c44d807310ca1c4439a8759068901ce02283c111b639bc388889b12520d645238a2106de242c4238203079a0f241e58c710f4a2b241998091013224147ba8eb3090a1a5453885970802115c47e404d9bfe1cda022c045008f0f0446d4045808e011448b8cab176a24f4313892911360d641148073108e014c0268865148e25441b7890b0192080c4268597001a205c1a782b104a609cc042808715fa03d46c3404d908e014c1c1804d00b624dc79b800d046e01bc0ba8b710226290409d4073913600144858a2110ca01361ac836f040601344d14047808a245c6558bb5127a189c44d80730a56149c423818b01e224dc1e088db15fa07ac38b822904a6011c432407399562ed449e889b12160014523884700b6219449b83c111b608a438b80531c7a33845b28072808f0eec67083b9029e0034165834f008d01ce242800d083601cc22f404599560114292851d159a211a022c627127a2ed4655843b0dde0fa413789e701ce12342e789ff121600144238053008a11c4242448d8d4a094c57e426f84de1b4426a84cf09ae00344a3890b0c820014242805b08f31a9c49b426f8ba209bc3524445981224f21a2cf4b1b6237fa197cbeb01f600f419a833d187a049217ac52912f90a2e4df8b7e835b073443240b78dba15dc0b48359031604540d684dd0efa37c46e283cd07be0f744e6855b0a9602da100c86511362abc46d41f3899603cc28340b786de0dc4525801d0c9e2c143cb80e3016e2ef20d6c1ab126a06b4100890a835b05a46e286dd0aee37c437c818b06b20f5c1e6832f0ab6152c2ab88e310b623440e68d27112236c4575821d04160dc46b185c719321b820c5c1690dba0f741ef8577031637c46e2869d035a07cc41f80f1184211e457e85070a1601f42ce82530d7e10c430287bb104a0a0c6cb861e83e7062c0d585770e7a111410041ad908e1b742bb818b1be213f407884790a0e110c1a2418b8dba06ac2bb84fd109203c43ea8507121a130435d88bd08f2110c29984f482d322cc1bd8577079a0f5c1ef81ab1166062c0d681f307ba1b746f88479091a1ac42b880e7071205a447683a7107220bc1bf87931312211414586370ab61ea417a448d8dba15dc6f883870df222cc0c5860100be156c2a5848d0a021b14301865519b210da246c38b0c0a10dc3f087ff0c9e1c9223cc57701e23084300850a83e71b74477837b18e60e9c441884901e230842858387190506b6459818b03560f741ef83cd0aee1b740d6855f11de0dec1d383a51092220c07881f31842299a0d6c8b30dba06ac1e685770b4206a40d68df111de36f442441ad87be15dc36e88b307ba017c3c187f50b4206a42cf81ad09fa062c0d583cd0c021ac4282857107121afc2598479091a1fac5d2844103e6182c4778849074e18a2300c577070e0f741ef8c071b0218043028862835b1b742bb838707ba0f7c2618559119606b4273805f0b3e180c2448c7e8317062c6e2877d835624d2222c8cb169a11142cf473d8faa155c424459d8dba15dc1c381ab07be243443b883f065e18ec01e80f1024604946108507071616742658457003e355a2b6c3a71d71062e0d5857703161b746f8893483170f5c46d873903561d5c49a83cd11da1cf4221857709fa1b740c5888103e60e1c19785570a96156c4858f3d06f619541d386c5068b14cc430432f87ba0f7c1e685770dba2e942d0805f0b3e193c0dc84ad01e2397c4ce42f58aee1e0c3c6899d0fea1f9c34f84b3086e168c35880f103710a2e0468ba500be19dc63642018df20f741ef85770dba130c2ab83871afe3dc4465805f180d07ce2bb86dd1b0906ae0088881079a23b41e683d7115e367c36e884707ba236c2bb8711035635f40d6c05f0986139c5b7820083571c440d588650ab235f20d5c3ab039a05c61fb89c7029e05e20b4c9a510760e94418405f9aca1682008cd9f115e1c7c1ee83df079a15dc36e80110c6e18ec0d58c850f0601f460382010ffa1fd44128d110ae21aec45e86a300be11e432c8daf0966167c2d1816902e20bd46348bb301021cd20d5c0110dba367c45783cd0aee343c6b681ab117a1aec283838902e20a3a0d5c0111b3e15dc6b68d0f0dba22bc313869d03560a3c1e681708357094c1c48cf70c3d05c61018171042223b44598a79108d05c631b862718d22ecc010c4c50bed00462bb88af07ba0f7c0108db3002201f4412805f117a1aec6838201092a23aa02fc64f0d4500862bb86dd1b3e22bc38f83dd07be0f5c02f87a91ada0e2412b8c930a0e142c35d84cb099222f40b887e1103e10dc3518f63146237d423c880700421dba0b8cd6d0f421ff43b1814b0042007400d8df5086e1f8c41086a308f205c404b85a102d6) (ReplayFast.packedGroup 6 0x3c5424284d1137a13e428d840103633d9448b411d82d6052c025890b0036220408e81b10e4a292c35e86fd0df624dc1b7872b040615a4245849103b223f421f84510866245c28d84cf0dd62a3a0ecc64309e106c6313862f1bda23f4293893f00e21b441168cac823b05ac0a5804b121619bc08e86270c5e23f429389ae823b19bc440804b121605ac2eb814b003604ac423810d124e07641b8836f01aa07bc0d8875f0cfa04720d8c1e70b8607a4038860b0a4e146c47e8433122d047609588470096006c0a5816b1102043449381d906e203541b785d71d921d7c4a987e70fbe1fec73e82eb06ea1bf41f687270362327c08b811d0a7614e425a8323063e141c22b8f8883b319bc4858865021a0d641ad8a35118e236c24a81d9113619d42b4853703de0784116826d1c46326a0f0c00d00e2078429389170453280472941ef847e10a420541d9941a1d940ec416b8296006c432812b108e0434494893d1b4616ec44d891d11b6249c4cd8db5141a05ac33786770fda14dc37e87270a7614e4362835d03de076444041ef821a249c025890b08d210045cb8d991d8613ec28d89168297052c11488da8297252c1f4812b06d6052c1d8804b121619bc11488db0782231c3788263098a09bc1428ced001a3cd40f7889a850b134c178426f878e24da131c01b0256211c48e892884530fa4095836b02960ec400d886503de226c0228d27118e070c0e986f1010a09ec1c841ef910204ac42381ed83c608441f68ea50fa204746148c9e8297012c00d88650256211c493814b125224744cd8db51b46236c44d822902d619bc33b87ed0a6e07666938827038615420b5ca4b126e1f040e98d268297219438f890b177613146f6811f0cde292c3958725129624dc35e86f70dfa1bec46d836f0ad2080c243866114de07bc34c843d17b9047e5dd8a5f0b9227d4006820309a6295457588db118e1fdc542401b8256211c06881a703b2220400d83ed1442249c1bb8371118e07b435e8d190e4a039c61882eb023e00543af401b8256211c664892903b22204068804b12160ddc101801b0c5e23f42938e3e803703441b886c10d7a0ddc0f68bf7124e288466481a7021a0fb439282eb16521d7c18d8d490a22005400d8609023e05ac13181870f6a1e840a541d98256211c0d380d105062b6423885d703b20dc41f68377042e0a1434041d98256211c06881a715b2011414184710096242c5fb8377040629bc47e8a8b07da061c4cf8341067229da095c04b12160454095826f03b2220477f8395118e127444d852919f625f427d89ff137a00345358231172a15143d1449d9102078c20d89d2872b2d0402242a586ee358c10e894c84d735244a641d98096242c137812b11fa14a40868cfb12fa13ec27a89bd1e66003453589170516231c1ac839504d60a940e3c1d9038e02121cac22d0d36011a145c6cb074634541368433072909be09588fd125232ac6d1889b04de219448881cf197104ae025890b0a5204ac0e78dd11daa1004494846105160e8c4638db1008911864948881176a11a2095c8650256231c24e841b0096242c1598da312510ace02988cd05661104230449d8256231c432804b1216226c24e844504de24a411c8b9e84df34bc111820f04dd1276432804b121614a4238841d009613ec48544719102347c494445f927e08c4122898c888b189c2228053074627bc6d68b8e883722040f18ad904223a94028816516b237f2095c04506b2012c485812b079a24dc20d83c10dd2236c38b845f12ca24a222fca6f098a1b4c26983b90b2e250a20dc045122e0f34025890b1b462ab4220892905662202095c04b1216133c2948da3127e24a2025c12b126a0b5c0254379847e003216bcb731139012e02588db113604ac70e8937126a001442387670aca3cac432404b8256387449b8045118e1bb449a8005108e2e4c16b89170a46162408385130d9e00144238045118e0b5c48b81070256387449b89351726148c2c48b8308360d6c28b8865039e0de4006813b009610fc4ed42d7825624d437f835b021a130c1b8876705ae03342b0854f0d8a171469d441b86b604ac49a851710ca387449b8005108e2ad444082d7040e29521bcc12b126a079c16b4225844a1b1216bc6ff06b60dc4070892b129504ae0028847091a1ccc20d893718e2365443284710256226c02288c71e56117c46d412b88e224a42468733083631c46ca8865126e001442382e31b6217bc46388db0dda1d941dc8a2f05ae33745cc8689020e04ac2c984850cb61aa404241f983f2121216bc47112521234399841b18e236c44638d9510ca17bc46d8a2f12ca24dc1dc8eb7178e1fe4511835d0ede087c084864d06f2199c16b8c0b093a1fcc042840d0ade021c78d4471891a1ccc20d8c711b2a219449b84b31d6e288c23884d59432236a259cc6b091b001426e8a5b0102016a238ca55078a082c4a983571c41117e1b58a55130a2dda20dc4dd0a590de63768627127a2ed46558bdd0b9e1a9c13a843b149d0d5e19f893281eb189c4d080210bee17f431785cb1e8623f2022c04701ea242c5238865000a211c022889b127624d43b38557068b073c69340f586b22bac1b880470406011444d83e901ea28341a289a3005b10a4037802d1c56338c242868f084a2b3c54880a706ad0d1644d83cd02ea)) (q (ReplayFast.packedGroup 6 0x231c575809d02573ccc48b411f821a012c4858091108e0124027802d008a2eec32188fd01ea0d5c19f8337087e006c49a838307460bf448b82f914ee027452a40f58796231c17e81870312356448b4091803624d40168081036a188c1f6831901a221940488c4d11362d841ab40458092006c49a802d0102012c48583e9022a01144328f331542313448b843d11fa226c027803f066e02441ab809d14aa236c50c8d82813b1edc3bb87db0506175c101820b043a254c5e382b906e21b54059843317d2099457e88c681230f441e2809c807f012400d8935005a0204025890b189a226c02782831e66245c55088fd087a04542eb83ed034606dc048803f183e388404ec4d5126d02460168aeb06de024446386c1063e22b45f4403f8eee1f6c0868203041608744a98bc7057200fc265837108ae02cc2cd850681230fb40d181b700fa1f4c0168aeb14aa231c1f38d1d074626d45f4404f9102078c69e8ad912ce084475282970522068c1ae835f00260c7c4aa4045805a006c49a81af15920c640228881083609fc44d83c51db101165648333005a006c04e8091008a273c46386c90746013c5a44091812223f407a809d1a162b24199833f041608744a98357183e0f2c49b88c7124629141d1856281eb0a0c6858ac906322bac1b78377118e1b041ae80db154a27ac4e588ad122d0276564802d040608e411f822d15d6384c44d800d118e0d5c49183d1126d0246016804b121614ac596820308be2bac44d88c70566106a024c02d0096242c02488fd083a189c2eb801b126a29c47a5818e8093012427e802d0096242c00d8935088618ec317843d110213145f488c703562bac49b82030dd203d426882f08093006c49a802d0102012c4858917099e3b7447e862f098a107a016c929003624d4025802d05c6087c2f7896511b61b041ae835f0e221cd43378d330bce2dd431a8b970d2e121c6cc402d8096242c00d893507d20dac44d8045118e00b446d871107761ccc62386ed0e6a37fc34a84d10a86293427a8b250c22185c0ad892f173204c41d8402d925200b40248ac9063201144638bf7078e0f145ae8847126e2adc44080871b91012600d893510ca01241e38b5d14aa24dc4408223041e012c485801b126a011446388650092257c44d870b0e6a37fc26885370dda0d6c08689850da6211c2dc81b5124e1b141da83ed0ed21e1c048891b09fe0492024c8db0e221cd43b28dfe805b1bdc00d893515fe24a435e8965008a231c1b8836f041e088c1b58b770406006c49a804b12160fa40248865159203240168319109a1dbc2a6855d0f8e1f3c5828d770e021c1c172404991361ae437b89290e6a1ccc6ff8c47137a1344538859108020d3c2f08627127a32ac13a8467056100b649481af159203244268d8c8037012c485801b005a22040248929013a368c35e86f90dfe226c1b7893711b6080c0ba88650abe3484395409d80360124494807911fa00b4440804b1216368c6fb87270e4a226c02287db0ab6231c04e811f0bba111469c8846823f1f946bd409d972e104203cc7270c6a156c392867119021f946a34049805a220400d804b1216012403c86bd06ba0d7c04e88fd0e4e157c1bb87250cde07bc08f862f0256211c3c78f33003e004c0d8412b813a23f4025890b005a2204086801b00f21af439387250cde07bc08f862f0a960d7c1ae83590d82175c0da8dcf1abe05dc18c85111396182204ec0790d7a012c485802d1102190c20e87250cde063a03cc36f009301e437f804911b501e6101802d1102012c485807911fa190c20e897f0bf901e6101804b1216175c016888100360434393854b0ab61c9433785c90c5e01e44238f33122e2fd42198d470fd21f6c3bb821d082a1b5203cc10d0e4a006c393855b0a9600b40bb8623124e0354288875f15e232d2024c20300f2012447e40798df61be401688810036012c4858b9f14de01e44234049821a1af41b8801d0df224dc35d86f704060274432802d11020fa438f801b0eba012c485812b036a211c024889b04161e3c0598f33122e141c599856f0866319a024c0491e6e213a095c10d0df224dc37e86bb005a220400d804b12160fb469a831902ea226c61f80bb0e76061c0c488c7108e141c055caa5122d027600d855f035e1c9c1f686ff05d206244b4402d87d21c7c00d875d0096242c141812b072a052c463889b013a080c05586f70df21bfc49b88db0dda1d1c2b7802d10ca06bc4b4402d941a00b458140ab81560dc404e82030036052c44d82830256012c48583e90e4a1c9c58384950a96219405a88db1a0a2834016893081570274101801b0296226c1ca88c7050604ac025890b07d21af41ad836d160e236c3118865108e2834512802d0019027600d814b11360a0c09585d70096242c1b78a550d7a28d446d8725160e152c2ad866f10ca341469387e9141a28cc326876519c202ac04e8485084a00320a5c21106de0d7c1ae8377072a0a0c0f1801b0096106c74c8d3d15b21e3c0d1801900260bb414b828f063a18c46c5412b80360dac4948b7708c23684249867106de2e5c5e38a0a8037012c485816b003623f42938ed4823b278c44d401b82960474318828302d6012c485801b10ca04ac4238443007a19240f4889b03c2080c118824514aa003446f88da83d30a0c0f641e18f46) (ReplayFast.packedGroup 6 0x441ef891701f618cc11b84cf062e0cf44b68ad6801723b46d4834f08860dac63a80230e6a1b3c363871101021c3c5ea84f9080212940bf817d154e07046b981d107e60fd40d28a8d0a66358428c8007001610fc02b824f08c209cc15640238886226c0148023185e2a7c730807f14d62f9c1b68f33154e01dc04f829b17ae32f409c436d888631d40148023153e3984617807f14d6055400689bd09a21cb4299836d06eb1bcc78b436d8b6631ec184413992ce220203fcc2f150100a625184a7178213ec55383368047110c1268697005213e427d84cf09a614cc55381cd02f2008c006807700fe0b640b04023839a05e41268b7500462a3409c83a107560a6c5a1836e8053110c6d484a5085a05fc0be8007038200a40b043578e2235e21a7c33f11d90d1e26989ba867f0a2462c81ec866f133c29943318e3207540bc8e3b029e390404242d98e320b62195c1a90ab203641ac844b15ce31e4021431f896e121218dc55f15b50bf6386873285e30e1c1c542098c6e1b7412f862d180a382421a87e10ec630ec19182090716321c27642e985123512172c1930b250b7e2418dfe85831d8c64242b994c629ba15ac6f9149619c433b836f16561f942ed88e90fd90ace29384268553195c3d9412786b22bf40c387850eda1ef43b1884d0f89005e208801f002e049a02dc00500b50a9e333862485470a2439b41a5832613aa0d0c1a10ae9048e092812306c20f541e9838b187a033c0d2429f89f22f04767837e83d31bfc4bf81e8853b00fc2db42998ade1b82145c6fb0dfa1fb200ec6bf098e385c47d401380260074149428586ca3a2a132c5610b761784458872104ca23ea13fc4e1044903f64e382a701f909be199829484db1b74318898284cb0d9416042638ac2309a11fc0810e6508de31d8c76845b02045e941fd83b60fea0fac85307f107be1dc83f51ae60cac675409f954e3aec04f8a9f00ed07b614487328297271c0a541e994aa080c20541e18a363422087c2030041020e0878dd501062c020ebc36f1af634cc1ae835f172e366a0d8c5270d6613d20d5c5cd195904ce2b987030266392469f4175898615dc411416b8a5235420adc4910e51052e42581dd07fd050636584d3099e21fc1c9412d87ee0fe43ab81dc8253146c4cb411f9c062762089c51b141103d62a18546814b14a417a8b5309f502461ce8392809f080c484404b868e27da013c62f11f900261d18009025a0244153812907ed0026004810702810026004804b029603fc048837900961dc405283a3028607340cc80f50122052c07f800916a6009c08989eb0882013c54d89c7056a191423684ab097e11fc240800d02be08dc08f81ab0ea216942ac855710cd047e355833107760b7a004c113009627ac220804f07462a6c4e3802709ba024400481f7045a047c07a87711c4a0cc43558481085e12fc236411f812208b402783a31536271c0ad82b48227012c1d181db0285013e1d18091053209c408f402782ea242c0f089c912d602444f583a305fa05ac0d88b5303ae08fc01382370282063c0738103138e021415a8a1f04a60e3453d804f097611fc24085930d5a2b543a6404f922e044c44788f91202279402741e181220e8c0fa8b0b13f1075e0b5800c836327ac17e844102d627244b583a30a5629746c7800d138e27e20bac3a302ea06c4485852b1b5a075c57d84ae82970e8c0a541d7874636b43218091053e0aa42008b5303ee078444c874b13d6024410181e903ae25ac05283310d3a0ee44d8892d1226235c38288bc83d30e8c6b441e18746063a0d8c597121506ae37683a317120ffc2c981da82eb06ac0b58175001906ae4f58091047e19120c7c1db0a52050a0bac091045a056a0b5c0ff0281056e32289ea82972c4c5ce414187462c4c4b58138825b02441d1829d071d044e219862f0db2334a048c09104e2044c1d18103138e047e4b583f682270244138896b0746012c0a082a307ed03d64b583a30ee22e02048c3a3161e2a641fb404f91fa24d417c8288809704b41d1804b138e2c3c08182a30271012e09683a307ed012648b890b10ca36e445940458aca2ee201fc4fb1c0e01fc0538143027625f479983a10225006e086804b121600b401f801b06b601144638049108e14a417a804f122e024447e8967110213d44b2892919f60a2c0064091805a012c4858049108e006c01f8091013b17bc49440918a523b52027c04b1216012479988468093006c254803e808b0f0400dc8db003624d4388804500921cd2022c8db008a219401f802d0096242c294884701a2267c7408951066e0cfc5628a768093006c49a804b121601244de8f4a8093012c485803f0cde087c3844045803624d4388803f0096242c01687350cde01147a589a1043e1c242938cab1a650116016801b126a012c4858e6f09a238a42d384f4807f0114423803f0092236a01fc01b126a00b40278dff0e1e00fc399404f803624d4016803f0e6d012644d801b126a00b438887331d6631c46ff899f0eb22192022c02d0096242c294889b003624d402281fd11b50116025890b003624d401689bd17aa37fc397803f878e31c2016c01b126a00b4040803f139e1cd201fc091108e0114564803f10c9011608f810d0096242c04888470092013c01680451776190c47e80f506ae0cdc21f801b126a))) (q (q (ReplayFast.packedGroup 6 0x17ec79a823113c1056e1368b4115d616e444d82031005045e49a811702b623b400083c1079a236c6388e6e822f000400d88ed0056236c1eb8937003618b4494842f150e226a079c4330c1902ce10c80130fe1024e375893680c70e9c4c4837c807702047a587348003097c31886dd12e209b430681870b86109c1e48001111a03cc281803b06820fac3c18ddc8077317c14a89531ada1db2000c631084e0f241e083cd04da17042e186b90d82097c4b881870dba18343168099022a00ec000811700c500ee1e483cd030e097c31886dd012600ec3c4879d01f202cc4a840938dba0fac62f847306e20a144a9400187920f3412f800107d607bc1488c5f0f5e089a000c25f00761e2403e878d101e1e743d887e7089603e421a80010892308a01dc03b1571018e19d8ac918be0a5403181b70077024c01d844b064e10d2031c78900fa1e0c40787bf103a1dcc3bd82c70082112403184770b06167c24a849680c719fc031444b9de2168a222c291190e0c642ec4427884a09b42e085c30d721b0412f86310dba026408a842712a20dbc14280131c621d8c6a386dd12a20a143cc80f9016e259c44d8937085f24d46df88ec884f23b40adc6910131046653c856d0406315208bc7251a961c9c69e849513390266423842f02b6109412f86310dba38244b8826d0c1a03b42dc85c302320c642138435007a18cc44382030132273c08b8df5080217ea08bc31901da045c6eb85d88133097c3188971108e1b74217860d1c1209b42e186b9084a175c04c442f84be18c4078897082b7211c21784250bae097c31886dd1c1225c4136860d0d72170c04cc63104be046418c80ed013210d43f087e70ec61e3401880131975026618c80ed04be18c431988870132045c2ec83eb1551026601e809501322aa422b80130ede2c7c3ef87ad044e036420a849302b510be2178113122d10be49a842f084a211c12f8631050623f4324863304da080c2dc89710bee221c4e7442f884a02042eb88471216245c002852111da0a2432986e5126e16141eb8f4b1e8a236a213c7e10fce1d8c3c6801317f510963168928823320cc62f8ce4822f046408b8013199a0c64574441f850a1e3a20dc28519cd0b961dd83b903f62934172874c81c3038466243f58e161d1460c872e87cf156c05a43858a7215a20d5c4cf09a6263421e89c503550ae62938e00817f02fc27c42438f721c9c3958b3917721bec249801f14ad08fe321823917b107965068d730b560b2c0a98173102a2d4c27c86cf0771071e5d68aaf0cde2dac16840bb97660fd436e862704be094c262823f0e3e3bfc05d890b038e387449b86e90c4210c41c48b36838f0fd4129825f0c4e08fc77f80bb1216130c26286370c761b7412b81e50dd2188430e8431038e155c5a68b3715de03cc00f876f0fbe104c2498bf2838f01a435386e911da212c3498847038e0f9c24241e589861b7412989370df20e241eb8b3711b610c421b861f0c421f8436383850d8a1e2c32681e4817713144ea80bb048624dc05b824b11660d6415c4243898a28a4036866f129502ee00d88b30486092c05d889a85bb03c46a68c94847f3bfc12f83f50c4e24d420f890b0836211c16e84251166006c11f4425921636f429688ec85bb097c3b58081098a189c12989370dd218743538069090a109445989f109be26242fc8421001a2ea416e85431bbd109649b801b11da31446df8a7f11362a1c036441f898a28a420e8a711341106e002823f91da08fc208cc4f016e0a221facbb304a6097c31d8cde838f26fc0e38419096e0fd423a440b8462226a1f7c3ef061d0fd62da858d1e450f9e42587150b0e1d1a1e5cd6313ae1bf455e8d40877f08e444d43b584f602121d8c1db10960ffa1d1c57910310e565f9867d0cea352c68b40bb9a960f2405d82678ab6099a1c6ce4900be1e1200ec639080e396c00e84e6829716340a54387895613ca1bccc2d00c90db63a38745032607ec1df42f78aae396459182f686af0eac1fd896b06960fe20f3cb0503ce1dba1a7c3a703b60a241fd42ad88d6015a03fc35b07d20ab45f7807e866f2fdc46d42ad81023132024c39f00121c441dc83bb1c0601246268c2f19b9072606880f680932efc1cf871117ca2bdc0e483b90baa0ab403b83b307d20d5c02442ad873e1c441dd8bbf00ee1bcc5c68ba30a86057a153cb5f082900e601c8455012e0492077c4330dc2142c26480ef1339093e28d8980815702ac6d5887883f315cc67e41ef834606dc3c241a586461de20c5c65f0e4a3a7c35e821d06dd02e60e18ac6814704f470c813e813b1b4436584cf09a613444c485f70bf629ac20e8429001a10f43248279054e2ea203fc00b11fa02e403f8733047e1cdc386869680ff242c03f82e911d901fe05180b91216226c03f81690e6a16cc04e88b282d31b3c386870f0f5613e203fc41d00fd028e4858af90146316c1848161816e245a09cc18b1081028e4858139014622ea09ccaf911ca02dc18440b9921602e447640a38146311a05cc417090211fc27c86cf09a607e439a81c1094e05f40b083b30b65027e1ab88da8017002c4854077873e07bc53a4011914205a4455400b91da002c34888ed00160d3c44d8011116600a604080b8804713e419b84fa80230c244598c73116624a44238bb511022b0c01e8215118e) (ReplayFast.packedGroup 6 0x252c6a589270ab619bc40d88051b6a286c49441d998e623b20dcc02906f506c60dc83e9003606c440988b283731ce401488ed18a20d4a014c029074a22cc03388470372242c06c839f0bd906e60dc802907d20ecc2d983a511660e7c463835903b2089444d89b712c508964b28d05125107660dc8067108e00a41d288b3073e231c1f483b30b663acc49a81d913da089444d820b10a908961f483b30b66258a0ecc1b900520fa41d985b31d6624d41cf88c7074a22cc033884707e633840ec889b044a303c105833115a605e2105c35906de352c1b8820b018a3b2473e818a844b06e40148ce107e600341dc876507760b6416a8485029e1e020ecca0d100a00320dcc029073e231c1f488db03720f5c184404d99de01320dcc029074a22cc46d8935073e231c1ac8067108e06e444d81cd86de257c691820b043a3b7a0dcc029073e231c1a681b903aa0f5c49b884b07f906e6014834d05c60e9445986ff073e231c1ac83e900ce211c1b783710e4e352c10180c50ab60f5c4a589370cde206c402830d152219346da8485125210ac31581d909ea07ec63e85328053019c423828311da006c459839b118e00a40d8893512ba37e444d41b191da006c45981b10e220dfc67089448363011c4764029803622cc0338847000a242c11581b9126a06c4023822b06fe3acc014823b131a0a7a0dcc067108e006c4598005121637e41bf889b196608f449b8b351495019e03383a907560646459813d803623b2033c067126a04244768119126e002446381cd07ee271c0bc814f01fb0f5c46d4067821223b40338ecb1135019e08488ed0012231c07e88b306b21b74033811502c604f45f185ed121614ac28f896506de23f421e89171252087410580b70f1e24dc1428b3304a610cc3748cc6827b03f4459810911da00244638359039a019c294819081fb042447681cd14f2251407e856c8213006c09f406780ce24a40848d531165042600d88ed039a042409e41919216050e5f18a2b1135042600d88ed039a0fdc0c8817880cf019c00d88ed0012050c463406780ce073c09e88b3070205e405e894480cf04fc084890b00ce231c00d88ed02873b2c6d8889a80cf002403388ed005b00b445941098372050c02988fd027e006c4768109043e07964db83f683730734476802d027f0dec459413b87d2226c4db81e507ed046e165889a82331d441ab40e38f2e038a059c25f01662b9a053cda30abe34bc0468b291a261caa02cc05902b608c46d480a71596277449a40a780b200d40ad80a704621b74318811b04be0464459811504fd046e08a86dd0c62097c1b0838b01ce216c13f8851074e046c42e888d10b2269c0178d550525046e375851f099e265c09f84f708ba10fa053c3c1014e23b201ac3d7126e00d442341178372023c04a8294806b045c36e863104be01641b083d507160f5c1e983c101321a74704811b0e9215bc01a83d506c208943c2853f0f4211ec38386591735046e36e825f06c20e2c078863101ce0f4c04c869d023615bc48b86eb0e9a1b3436789b90a320a84218843f08b23014221813b006e00c4276413b8526080c2fc89288237016436e825f1c120d841ea838b07ae0f4c1e08c5102361684565863106c201641128ed30b421b7412f838b01e238241e98099126a152c09d4225806e246c666413b87aa0d8435a899d099a0aa208dc25f0c6200d60d9811b00fa1e1414a82930f9200d208bc05906c21b7412f838b07ae0f0404c869d1612029c41d811711de03c438588e518a22c6a053c059161224d46d4815a80b3097c1eb83c101321a7402c813b126e1b741b0838b07ae029c3a485891e1e2acc424413b80b20f5c1e080990d3a04ec4768a871136076c12a80a70e92163411242559272089e1448c90827701641eb813b022e24e41a788b6827701641eb83c1014e04ec78788ee82770d8404c869d0782097c1eb8059014e1d242c486dd0716039c09d856f0c62076c1138919116a29641d388ff076226fc1998d0c844f0d3c459413b921614a447681db0a1a22ca053c925109623ba02cc6dd04be0f0404c8631044e095413683610716039c14188ed1096242c0ed85290b6e13ec09d8463014e009402c426d822a0f5c1e9811704da21a408c88b704ff257c52a8217040e107a12ac2270dba0f5c04c8631126e097c1b0838b01ce0f541eb83d307821a7413688471c1203c412a827f1136358c653833d0a7d09b637f8d490e4a1c9c32785671995095647188e5099e146c37585890a25089e36e836104be0e2c1eb83d307820264113825504da226c49b869d11da09fe42587490b12163456e8855105e03c442e426d913e358c3dc8cca844f095436e83610782026434e825f0c62056c113823102322192118c3c111d9089e37f8227114a2774543827f12bd089e0ed884b0e921634112889b150e22ca112cadd07f9056e1eb8936822f0f0450a40f386b20894103836e8133026400080f30a461b7413686e50d7215bc2c48741126d03ce21280f3122e056c08b88b311da0f345568c5281e7245c0ad80990002076c36e863104be03cc47e88b3137e0e9c13686c10716039c09e415b822e056c48b422586b20dbc4a882170835056e36e835902b6242c261826d16821ae4112415b8c621b7412f80f30c5a24a400088fd083a0acc0ad41b79722)) (q (ReplayFast.packedGroup 6 0xbdc47d8b350bbe25ec6ab844480db155c72c801511020e2c12980bb04ae337c4948e5b1c8e2314046894d0342355a025c84b009501564768383002a2204360836111b601b438b882d16f638f4670814f04fa337c5b38929176612143ee889b141a2b7400682411521014e078825b166e0d8c1b2843705ba1f8458e80310ec5012e37485890a4210ec5d08652804b21ec485401580a6211c025802511da2f94463801510ca0b6c024c1d9004b006c459881300a6211c00d88b3004a24d41c18100804b0054432805511660124012406780ce211a02ac1d9004a1c44029884700360014459890b00aa1cd41bf8a1d06fe13d45e0823d04760ae202ac055003622cc0298847004a001448583e90096311c3748df902320d1c6788f411d650156737802480a725cc01283b3003601cc49a805500da23b400488c706b2012c1b782030b9200544328073126a006c4768009118e35241ac836f12a2036c68582831252014c6d8820f1b6a20243ba407f9116242a02ac937003623b400488c706b20152029c627003623b41d589291956014c28440558df2043402582830e4a0ad433789291b22043c1b7404b8096211c4b98055126a01ce012801510ca012600d88ed0092231c0398a47121501ce0128711076635e202ac04b108e03dc459801b11da0024463807f002a21943ad804b108e03dc459801b11da002446383ab002a219403f889b038a01544a880c901b6037c039890a80ab03dc459801b11da005443282831252029c02a812d909624da07bc04b108e0ea407b8cd5113503de096813f01ee003209fc04b1ace211a096c04b108e02c46068929002a219403f88d5044208344a9881081ef012c42383a9138101fe025884700fe22cc1d48b851136354c59a407f8096211c00d88ed07560054432828300aa24dc03f8679014e26dc1d8407f803623b402588470012231c1ac8371002a219402588470cde006c4768055126e24a406f890b181201fc47e80db01920024463835907560dbc6a482030e4e1bec07b8109136e1fa46a18d34821319f474f828a81ef009438b804b108e0eac0c7884b0762271c15586c906d901fe2af852903b6212c14e40558096211c00d88ed0012231c1ac801510ca1b6437c8951148e032406d890b1a922cac6e285670a5213d4578897480971b6400a8865009624d402a8929021222cc06880f700fe0ad45258d2f06be19dc3388c25103501fe01281091166006c476801510ca012c49a8da7126e212c3a7807e8213012c63988ed126a0dec1cd88c702030f3449b8df9020101fe00a886500cf03442f6405580aa012c49a801510ca22cc00d8067113626dc03f8b0d121501fe11c80251166006c4768935002a21940688da7076616cc18682cb0bda0e7c03f812c80cf012c49a801510ca22cc0688da700ce24dc59583711a16154c2b3835d0549019e00d88ed002a2194068807f0bd9015602a8ac111d9015602589351bf22d4446381010615012e0128eb300aa00940338937003622cc025800512162dd408486cb027e37e47a0413f80aa019c00d88b3023308f41bf41098e220ee40fd82e5149a133c4d085d51321019e49b802510be23b202ac067003622cc02a839b1cd5019e02a801510ca23b41d288b314a200ac0124055827e019c4858025021223b402488c7002a219402a893700ee00aa02ac8ed00aa266203bc0b70655019e012810911da0ecc00a8865005605441bd8f45116629446274025802a219403383e9004a05044598077118e00241cf88471b4e294449a893718a21bb471283f51a2901de0a088b311b600544328bf7004a236c00a886500ee236c0ad80670232211a012c067004a231c09d80670012211c00a833710c90096033802511b6019c0a5884b02b5052e033814b002a2194068884703b60eac1fd414b91b60d841b84143854624d20a0cc7300cd01fe425807e82772b0c459407f873e38940a58b3c80ef2c2449a4047808e231a033c8ed11b6006c459837b073625e2025c70b1485010e37689368053174c5ca401580ee0054012cc7311650056021893500ce211c1f48015013e242c06c8043126a005446d80490bd9005600a893718f60fa40338847002a24dc021893500fe24a42f789b711360f6c1ad8029124e2edc1ec836f1216080c426876d027605040438d7309f213d4138804b055e0094156404380520d4c00a871f00521d5c0ea804302e2236a021c0150e3e1d5c0ea80430052058c0d8813b87d20792021c0150e3e00a41a9875703aa28ac16b889a802b00a40338847002a010c485800511da04ec45980d906a61ce4627884b126a155c57181428277019c4238043121600140ec4043808601de476801b037222ca021c02900ce211c6d489350086236c1a9837b0e2e01dc42588b30276082c46340439b52010c49a41b18dfe252c39386750cfa376429e85688087010c0338847037222cc0bbc35b0399010e1f480150052079200ac067108e0a0c0cc81b1126a06e4459801b11da35cc0ea81d1002a242c02188db0dfe05dc11240438506019c4238199036224d40dc88b3003623b40ea8015121600a4115813a802b03645d5855715e60054021422b80ce211c0dc88b3003623b40ea81b1126a0744014820b02ee231c37f8a3f11b508960338847003623b41a58029113604ec46d8a5513ba) (ReplayFast.packedGroup 6 0x1f639c875680bf04342bd82650ae607e4191838d00be01f43b183e1104a049c13086a284cb1fb45e3810d0af61ffc1c6881b16f220a212dcc57030509562b98bae837f1bfc1e981be823b102c08e42098c6e082412f821a8317062c6b18e9f0212351a126c94b0dfe27741f38a54848b08447424243946e0f2a120c015110108fe0a881ff001908ee11884f8845f016c117898c84731b3c0ff81bd131908c60a8837f00b62632115c22f16a5089626e801c836f06dc44d4221847e226a0e3c1c71135084e1f7889a81070b8c041400b85c6002a106cf751135081679a889a83ff245444d412f85c604ba0f9c63f113507c65ff889a83df2b8444d40298052226a0f2c2871135078e3d1889a83b30ef444d41cd85c622120e2cb91113506f65a5889a83772a5444d41b985c633720d8ca73113506865e7889a833b2f0c44d418397a2226a0b8c2d1113505965b2889a82b728b444d415193e6226a035c06b1135052e166889a82830c0c44d413f85fe226a08cc2c91135043e183889a82030bec44d40f78692226a06ec2d31135035e171869881971a1c44d40bb8602226a053c2e30d2d01be037889a812f0b3c44d4095869a226a045c30f113501d603a889a80f71a3c44d4073861a226a036c3131135016e120889a808b091444d402586a2226a00ec90b003a009402d8935108e0054440803511da38740368abf1136078c44e889f15b2358c3dc87e30f6e06043b0847d089a1e9c3df8825182a01140dd807b011e022c04b80730406081444b808905e619bc75388c70dba02640f98021195210e4313845511f90226173894b058d01ce14b828f05da18c405d81f104d101163dc8d6315b2227c0ce80450196059418e889705d901b600a888112522ecc331889b1d46231c1e088db011201cc06e8045019601b2044c56500e70d14432405b80b600d4476406d8f720b1202dc935108e0054440805b00da24a42ab808d118a3a543958b391a7a1ee45058c1b0bbe103c3ff87770b4a07bc0208339052d01b662983951ad5016e00a88810c7618dc2ab8242804b242c00e8847004a36f4476848d0e6900964858025003a211c00a88810cde01b4171828d0d1a31945f8870f1b7a23b402d89370dd22a5c26f8e7306fd01b603688ed003a00d2036c89b0cde242c012801d108e005444081e300da24a45d9805b049a085449b86e905220a5c4ac85e904a600bc2dc8401080e3a8c47e88c70782236c4c8837f12ae136c593852508761a5c24f846c80db007442389a10ea6236c751897880a70074423890b1b7a23b4029852d126d014e6378dbd11da123439940359b7a211a012c01d108e00946de88ec804b00744238d6b004a005444080591326236c44d89151216123434a8734804b00744238929004a231c00a888100b2236c6de88ed1276226c1bf8203080500966ad801d92160014476801d126a0094029806d18b624a400a8881022a00c444d80351db101b600a88810c6216ec5f5808880a7242c00288ed003a24d43888a5b18ba236a012c01d126a242c01288c700a61c4407e8a5a80a70dfc00a88811216007449a8025118e1b740368bb31252080c04485b900e61cd4377866f122e3794029408995fe178a039c37b0406242c00e8935004a231c36e806d1252001447681150da61cd43378de511fa1a4c58a8935002a22043a883f300ba0ee45248b1680db242c00e8935004a231c00288ed098a0204036837f131216b426f891713421044398406d81021bbc48b84110e65012e01b82ba803b242c00e88c7004b001456188ec803b242c00a88810dba009431880311136012c65f801d080e0992025c015110200c444d86dd04be18c404c8323009603c4076806d041232fa036c005057e317c04a85d88097097c704838b06c601b46a681bd0ec500c636e825f0c62382404c804b00e60a4c6438321006213b41c58c3b00d901ce102825f1c12084c3b1832300da0e2c0768ae9067a329a036c3230f9a1f8400286c106c2182c21a87d50e7e06241f1404b84be00f4319883317c2084c19e833512a616043b64025921600144768015110204540128865009624dc37c806d03aa01cc0018d271136022447e8eff014e031e01e8237052a0bac39240a787be0e2419740898ac2153c00a8881126e1be436e83830886014c48b8c1112522ecc18283df101501ce0258b4680db012c49b8055999e242a025c90b000a009443286dd002a220408a8739009623f477f803d00e6015448b853101e21f5458e812501ae06640c1806d1c8e355c43e829506322d6a036c7d50ade0014476884b0b610156485801511020094432804b11fa00f40398eff000a23b41b5805503aa212c2c4806d08120e1c22b4073818e2c62036c00511da212c2c48015110200f403680870e92194c1fe806912920ccc1aa848701f627ec1718ca3080e23ea036c58107fa355c1374055802a2204485802510ca012c47e803d1dfe1ba400286dd022a155c29a8cb11cb200744358929098a01542188453188610046ab8237052a080c2fd866f191e0e2c18c8ae9040a176202ac0151102015428786d30a2a15bc38b80e7184221f446d405589ae1192025c00511da1b741c1871f002a2204221869300a6245c02a804b00da03b4039863d193a07fc04440738aae396400a8881000a24a45d98e5b118a)))) (q (q (q (ReplayFast.packedGroup 6 0xec65a788b282bf04b411a83210da60eec18c8d3109a6057a1d7c23507710d0609681fc8223146c088416781e2059c58e4111859e0c2408885b08553192c21e84a509f21b443e5837e84470e841be40f981f20eba05ec0bd0481083e1938d2f041e088c6a48db5129a0b744bb41a79a920b7205ec0bd034e02f46488934834f31c449a40bd91da0aec1d880bd12520aa442381a715b2079402181a715b218dc1f6833906820ef446d823504721b4c1bf85b909f2080c60943bd8dfe0c9c39283c50ce235244ce43b192520aec16686370762296c638872f05ca19bc6ff8401042a17a21d8c935057614a449481910c6e0c5411743278ace1392155cd1f114108ae17188b483a71b3c19341c38c6e1cdc3378e5c817b090447682ab125202f43318847000a0bac0e1852717aa0a3c49a41c397be23fc52d828e817b24a415588ed1aba0bac0c8822f03ca0d8c11d837f0a4e010c0e181d308021294101822b010a05f44d880bd04f60e5a1d7c28501090d16187830b06890aae08a892911da0ebc1558241042a0cec63143af874a0bac29483ab845e06421d4c23506ad0e9626e82ba874706b41fb810182021ada1cdc095073e0fda080c14f020102ee29480ba83d70c841fe83190d6d01de0f580d100ee156460b8ae50af631020bdc0d9026e2de4153835d06be155467a405d89ba045451c8af3033201720a0c15702f605041db43959a620d4a1c6cd57052a0e2e1ee85d883f708d418e83b9064207ec1874363845e08ec2938362871301d40bf438783a20fda1c2ca1307750e0636e80f1071507d602181f486fb0fec0e086b707f10de60e880848263054c4d5813109e903e611a80f8850b08d40ad40f9829e0eea009c63104be0a1400980f9086a182c36085c319cd03e63f087e718761e7c07c40ed807a03a407680f105260b0c7288d5680c312b4030436d859e0c820b6c16d11b90d2e56c824085bf0c3c23c830b058e189208fc271023e2e1a14fc06f037a08360068153077507de5ea81b982fe05e40de806f069502ee1b184fa814b26f4513404f809e0aa2041c70d05be1cd2027c04f126a0afc1f483cd002a020c0dc886f09321c446ef83b906f60dfc1d781f7014a06bc56c805b041a037405d41b98106372c751884706fe0d9438883b903ee377c02d8165041a02ee0ae848481070f1c15f836d11b60dfc75187111bbe0ee47598153017607dc5ba829f03721b2c2678083072d0db61f484990e220ee4737837b06fe0ebc0fb8c490149013e49a836d057e248439a866f0a4e24a41bf84fb0556013a1b6c935057e05a41f48c490e650d9612081a715b10d8e252817e864f0b3c0498326849f0b3c049824e86af010c4f4435591060264464435380860c821a8c30b09090d3e4188835150e20e20cac51d0329018633d855d00c2101424d432b82ae0eea184c4cf0a36024c167830917950c462928440854f28ec1b9410182f604041db426d846a0caa019c2a7133a00cc00f8bf8832b09b41888195137a0cc21a6c515032a0cc21a5c153001907660a981d8868f0d1c369434982ae05e21a3c68307750d162e78479064e1894167843c832f053c0cb4163814205fa0afc16302bd05ee0bd886482fb05f4432417982f221920e1c1c310c9074e0e9886483830704432406b80d62192037c06f10c907460e888648397072c432407580ea21920abc15710c9053e0a78864829b0534432417382e621920aac15510c9054e0a98864867b1ce438e43318e721652197c7390d5d0cae3a68936864f1d0c49b43218e8e24da18ec749126d0c662c689368627163c49b406980d224da187c6e9126d0c3638a893686171c4c49b43098a3a261a183c57b07190b0e31d87d68113022416142e78dce0b9a140c01b14a1028e2e98280800f001c05143038db62ec2180c6df1b010bfe371860685f7280c67440978816025a01dc5d7007507f61d081fc8233102c08c42f78b96346a165c5cb05950bce1d08a9a85e300545da42ed802a2dda050c0a109410bae15f88e285cf03c417842e58a5213ea171c0531165043636584f481e7043407940b98172219216ec0db1b1107d61cc888903ea0e4a16dcc3506e62ac462287ec85b320fc6d388a885ab0b4428342d39a9236d471b837885a316641c242cf8b1224da005c0d101b2002c43241c787d21be46e281c6837f37d40df41c7838e2192166c4d10a5213d20bfc17f10c90b2e06582048593042c267854301810b1e13e866c816b2e2c100895f14aa27744a587b90ac202d2162c919016e232215fc3e9057700740c842b98df222f20c6c3a11e4e2992088c18d0226044215acc0309de1bbc21e42b3880e10342078c60855b16f433985e2854b231c208891680030f7c000873f05490aae31b82408553006c45942a5939a392435c81a482c3058446340a381fe028a150c0b710f10a76724852e839f073c4324297810231aa13bc20704ae27444618afc83572fa45dd84c5150a29a40d5411984ee04645d4427f886609fa121cad907920cec121428f98e21cca0eac1d510c908be1bf822f09e90a365ae88da85171b5c1ad82b4812f326c04b87f70771018e20e852b13be018a143c9271676062a13fce530ad2122c48f426f8aee1b82136c4cf1789088604a822084d31c1c415426587461e12130c3391d41049e103835d06dd) (ReplayFast.packedGroup 6 0x4fe02581d506c5020e49482410106347c10c8a5511b60754025816501c70e2407181788107020c17489348107211c12088fd027e03440ea8083126904fe494821906e624a431b82190d82012c07d82371552383418b8bc714f9048607f816a81f31b3c38d8e8e8107012c041817f0712129454040e595be0a7a05dc11b19fe37541db4069869a143a030c08502360eda025c2a900960184002804f11da007419f893480970aa40308929048208541788005009e23b405d8847009601a206ec917032a23f2034c241003a2b0c46380b707be245c57c84cf00d223f205dc005009e23b46de80608167016446e4069807a0b0c56b40619166018403489290392211a030c9291b460184002804f11da24d4059828903f902ce12083391251018603088b2814f0a04423406180d224a410f80050dae0bc4120816f00c2259c68581270d7a0ddc15680db05ba1d8c2b9854d060d01a645989291b460014494804f048201a447680a7126a0a2439b81c3015b2a1c2d940a7800a013c120806911da073c49a82890e6e029c48582e90175029e33782891252087c6f288fd198212dc17e80a680d324a431b8005009e087c5438305015a24d446d88470e2235f406c884300d102be13b85eb058102b605689290c6e087c04381ad1682231c1d0892f1d060fda056c9290c6e0014182804f043e307433d80ad126a211c03480af00160dda057c637043e075a056c929043e00144d88401150e0a0c08a80b3010e06b446383a1126a191c46d871111ee0ee41dd891707ee053c17c8325010a23f479180ad0289021e002804f11d901a606c82da805f001449485bd0b7e335c4148953053a07e2002c92900d20014169826d01f20bbc1208121063612ac0d489690ade157c4ee8ca118b618dc00e88db09ba08d41d78285077608e40ff81bd03f6072c06e800d02ba0dec1bf80b102b212141f883f3040604fc0438487015e03942f2802f1b32095c1494121800a03e462d80f906fe0904169800501f2007411f88db00b20c3c0a88231070624a431b828304060dec1b686cd061a0c2c242807507122f04109823b04fa0b84196841702410db60e5801e847f08d41dd8153047d0d862a0817885df03e401a800481f322cc07c82ef04da369c03442ef92520b4c177800482e705cc1db42ef8482086452a820f062a236a107c2ef11b503e613682d3000a01a4494824101f222cc10c820f0abe2cc2107c847043229541d188da81f30904494826d05060b4c0028361106a2df41078a55107203e403581d102fd0d864598929048200141d08339843239c2059c2190c6e111c059432187ee0c560e880f8862305c44ee820085d70c3c2e784790c39005e10c801685a709b4154c9290cc60902136c005035e24d2124c1c106f1089e54388da8387211c098890a835f313c64841a18b2607341364185846a010c1cf8b870776053c1c289c7070d05be6ca81d6828b11d4188846e820b0e0c0b6837f140e054c4a240798e4201e2002c015048201a40028105026b3a64476413181b2070a00cc637049235d2002c06911da04147988005003224a4082821514b618dc15d88470e6a3ccc751866f14a60c3c1bd85e9080213ec2958135055205fa082c00514b624a41d282eb003218dc118837f0396080c2f2840104750066476802d00d1005e06f8104800b220449a801911da01a449481150cc600b40f2837f0086080c09881b50c6e001400b86710cee0fb465b8d4b0672306c6c9899c82630dfc10181b501db00f4615823681cb18dc01e80ed0249005e5918a890bd2178c2ad85bd16be005a00cc241003224d205eccdb0521007e69585e48033211c00f8ea3003e24a400c8637062a079200cc01f11da0aec49486630032011a032c22f0a5608c427c837b03fe04d41c4842c803308d41b584dd00d207fc11c837b02a20a1411f80b10262205c2af81af010a021c1dd814502ba2f6c0b781a10032121c07280650efe1e5200fc8ed057613740348929017a007c41a40bd80d224a426e801f0cc6061405e88a31a7a36d471b8d4b07860f144ce41858abe06bc6a4808d07da34f471b8339133a06145ed816f00320b4a05ec235017a06e2071c1570909007e31b82191b4219c433b896106ee35ec6a5835f146a007c582855f01c507d610788a4839716e42dd830f0da502f60e580f880d302f4113806883bb024c1b64069802a24d4120892903ea0e9c05e832106c204b418e86790086085431b812d12b634cc03488b303ba0e644448e8307fd0d861d381f50642010c49480bd0ade0b3c10a86370cf2245c36d8ba706de1f7445986bf07323222190c0bd125204b41b0831d07de077433c88c712b60c821b0c9290ade0b3c5ab8637118e245c07885070d7e1f720fac241074e02f4096836103ea0fac1a9823511660fd61768b1087d702f409683a706c207d44598929017a0e9c09683190d6e0f5410c8e8486c324a405e812d07d60c7434e83ef03ba231c04c8321861e0c84366823511b60d845a788b3003a16c4293851b0c9610f448b862104a60e021f7c69d00d2026446343eb918e04b418c86b707fa16a45a788b3045e00721f3c01d11650e9e42380bd074e0d0446343e1820638ba1eac1d507f90f2e24283bd861e0c2c23c89e8874f02f41de8847025a076c1d383fa878300741dec9290482)) (q (ReplayFast.packedGroup 6 0x17e0c9833080a700a41978624809704b418683948093044c0ea817902fe3754037806b195e0564006404789a239ea01ac005098a17ec16f8a6a803322cc00c8035000a0c3c26288ed0096011a01fc2b7000900d673680199166006401a4039800a13142fd802114d60b7c30a83448067076c294817912fa07dc44a803f0b5d006600c8934803f0c3469884d101e9006600c88b3003e04545f68005005e0454019824b022610f44878005061e13145dd823d0b9217e430d842308f2035a019c04910e62574437401f803222cc08a8bed0092283c4394019848222cc019800500a6092c1f484c500320c3c0af88c71dfe23f446d86dd007a0f4c00f8917049e0c2421880e70072048a00cc8c700a60014125811311fa245c01e801880a700142628dc5061e2c2402588da806700cc00281d502f205fc12584c5118e014c187812d009602842798d31112a02fc1de8a6a80a70f5c00281d502f2236c0a984648097017c0024033800a0fa426284dd118e012c18780531dfe23f4017803311b6017e11a898f06fd00ce00b803d19620f4c4a581bf1a96358c33e803280a700146a7804f8cde252c2d9404b800a131405b83d7122e236c26786ef1a0a1b4a017cc530009007e01e80f1142e048c092819b16b500660b38b2a802f175c002c01700a6001400c8dc5009d005e05488ed003e005c494804b0276017c03c81f1005d01e609d88f7088224a400483a100a6001400c804b00f20be46e2888311fe0a34295818312d603a40ad4079803224a40558d1f1231017e00b801f027624a4025825b005f0a34120400780120e8428f8c8d020e001c6008906803f231c043801700a6001400f88bb016e3ccc472401f8d22005e00b801900a6029c002401791da04ec00b890b108e0904459801f118e097c017805b97d608da017c053000a24a405b8208803f012c00f8231118e0014029892907be02dc00c81a9007a04940738aab0186328431b804b122e0e343778f6315ea15bc668401f918e014c00280b700a6037400240198032014c025800500b600bc00c801f048200144948053079e34f41e88e3280b71c7c0278c49191500be00c88ec803f001402788ee8033005c48580051252033c02f83e9158600642dd809f11660bb444989b1098234aa00cc0cf1586017c120801f12520bc402580191165007e03c80cf1586017c02d82410cde1cd4367870d0e1e001438286d71252014c178801711660bb4242835b1b6e121c63c802f003d006600c8d750802029203cc3e9013e017e49a80050df2016c02986d71252033c1c183e9048218dc09d82191b6e295403c8723011a15ec4bd805f0cee09544ce8c97062e086a03cc9290c6e086469980530ab6152c00286f9002e24a433880790fda1f940eb40cf8152033c120405f92520014029828b0df2012c5d2808d0cee017a067c8c7019e0f5c00240cf91b6016c08a82830096022e1f48201011616cc032408b82fe05e41fb806f02a626541d640658382074435b8085023605cc045405b802e016c42380651215016e02d80cf01a62124002804b12522b0c41a828b1072059407181c103a21adc042815b02361b3c38d819d0909034e025805301760012067c05b0096005c0298005107e02ee03e822280cb012c0d6817f00ca129453880a589f21b3c51340658a5605a4052405b8482211c02d88c7015202ec002804b019e01941eb88a2819f06b402581f700ca2d5205dcb4f125102a600b890a80b7014c00280b7118d005e26e82bb09ba090400b80bb09ba090402d80a9044a033c00287050dae24a402984dd048218dc15f83e705da03841ad808306e61524271813309ce09a415940cf8096211c0f888da819b13741f34017802e0f9a05dc0bb118d02a605483e6817713741e0408792522d3c120405b80b624d200bc929002e014a041c35f019a0dca02dc053199e0012029c05b1216021c04181d50482001402d82bf0096014c37c83e7017302d40b84053926a02e404181d50096016c494828900a60a8c176866f1bfe379447e89bf06c216c205cc9290482016c4238935051204c417140a992520864128407580ea0392041c05b1216020c05c80a9108e0904494863701a6021c02d822b1cba19bc0a140a980b6007405480b9971622ca054c24100b608ac494808703b6012c06f828d15ce060c463408780b60aea041c01d00b7020c02580a900b601940c8405b819e03e4293851b000a020c1208087125218dc054871f00960794118837f04760d8c101805b080202e44d885e5085a02ec37885b908fe120419e86d281f3020c02583aa81d31c6407c40cf81060642054c0870482020c0548529108e23b400280cf125102a6043824101060014494816b03ea292c338892901520012067cdb5064e352465b8d2c810f021c041c04b019e020c0ed852903ee36f41fa80e8819f033c02580831b7a076c120892903060a3445940cf82a2090449480831b7a0ec415540838096020c07480cf0a4e08bc0ae40e9827e22ca067c0830276211c463804b02ba09040a880e9046208ec20080cf018624a431b804b03fe0dfc2168203090e25bc2f286710b7e09aa074c24107d2051c4d980e911f905ae025822e81d324a431b800500960e2c64b803d151603a41c6415d810622ca0acc755029a0ed20a8c04b029f24d40a2c2890099) (ReplayFast.packedGroup 6 0x1bc400682790721007e37c86d7000a001c7aa8916803712f40108005000e075c21e819b03ea096c00c83a1003604840228052803701f46e28222800b00b400d88ed003e06bc002402d805a00143788119005a0274002c8470032006c47680050032012400d80cb015a0902065c02d003e012c09683bd027e2f941b586f1033602ac053812f03c213e4367835306ae0c643098d368093001400c812b126900a66f4800c800b00b400f802900f6032c00f8049147a0014016404d861a1b4a024c30d090900a60cd81f50de200a4369830b061a04fc56a402989a22634099827903e600a4242401f805a007c4238049024a006c04081ab029603e406986f103360134056801b10ea1214005804712be21c2092c02d003e1bc404e811981a603e424280c789a2078a04ec8b3010206ac04e800480930204024813304f207cc0148a3d16d101260cd81f703ea1bc44c681e2803f211c00c802d003e24d425e86f90706075c493813511fa09040638211024e03ec1bb833501aa395200fc9350032006c00f802d11da006c02786f1033609040248da501a201445fb8d4906ee159c3f688db04061934023813f014d007e4238019003623b400c801f0bfe24d200fc01f1269017e2678125021626a402f80c0803f006400d804f003d01ce05f8022803f006400f802d033607d40398533087a25f409880538de2066c006811904f2014a039c19b005a00640fa8da7003e133c039820314aa04c408580c102a6236a098c1f300190496164800c80e7066c0fa86611b4e1bc4053840100e6003408c827900520cbc0df843111fa04441204073814e033c267810b05920304242814d0cd61adc03940458262080c52a401f805a007c0eb866f00360114378819b1496220c54388dd008e0822022cbe5149623ba016c125008a0204016828e809b01e40c981c3038a2a02016c02d118e032400a81af121e22ca016c02f005a31440264045808a24d2092c0210316067407180e5131a04920cec02102aa062c19f80150579062e0f8817d918e09045a088b282f3090412288b282ab008446380b70102066c3308916827304e441b414b81021cd2088c63b0fdd011638f8019008a021606488c6808b01140428019004207fc1b583ad06d60644083c12d00ce0df2022c8c7008a032400c4045810a0064010836b03220dac033812d03060c3c0cd837d02220eb421e81bb020e01145028620810b0214463412b9a960a1a042c0d7003204ac042408b931a022a07ec1ff0336057c055813f061611e416382ea8163263418689bd001a14cc0aa83130a8d022e46d82350da5021600c819b0306022c5758b41041608746a58831031606ec08380b1001a021415a40f5814e032c242408b802a019c12089511a96093404588da80430064010813c81af04f400c4021804224d2042c1bb0336067407a865d019e035a019c52902e600ca010c8c7004200641ac80fd14c60214064cb41048102160c18529033600cc04280bf12a2036c06482cd1656352427a813f0ace263432681e6826b3bfc12040fd81fa0082095c20315d5043e0ec800c81fb02dc09540af81ea054409f406b835a01ac79983d711a50086010893480d713440ab83611799008600c80af00d60064525866f0042072c074c44f12cd01ae49a806b003202be1018e7080d7006437c806700d625fc04b80fd118d021625e80a680d700641b5801f002a0eb40878627026a100405f80e9001a02c405781d502f205fc0aa814d00d604fc35b8085029601ca057c241118e23f4423803d1bea02ba09ac3e90336013c053410f8336054401080f5027e02fc006815502f205f40ea810f00af01f41fc404583ca06ec0a8813f012a066c083815502f207040e88057010a09cc158401f830607cc022898d00f213e200cc0191166086475182050436211c378819b005e04d400f837f01ca263400284f9061604fa10dc21b0336059c5b1821f86fe134c0a1421b9b9623b209ac1350481086609d801882f71bc40cd86210c3609ec332832e800b2a140024017802e05ea10ac2cb0009084e1ba8004841335c40024097812e0012102ce4d000906ae0d5800480c7018c002411982320012022c045000907fe1df800483f7088400241f9935a00120d8c1b1000907de61c800483eb081400241b7836e00120f9c40b000907c614b800483d324fc002403b807600120f2c1f30009078e116800483af353c002409d813a00120e7c1e90009020604080048397364400241c9802e1442010c0210009071617b800483871dac00241bf96da00120ddcbbb000906762e48004833713140024195995200120c9c63d0009060e537800482e73b54002416f942200120b5ca830009047608e800482d330cc00241679a0a00120afc1c50009057600b866882b72f240024159993600120a8c1e30009051e67d800482872624002413f94d60012099c1bb000904c66928004824b0bec0024123802e1fa208dc9a10009041e53480048197032c00240f98d0a001207ac5f9000903a62f8800481cb091c00240e384660012070c4210009037e00b841281bb005c20a407b80f60012069c68b0009033e2118004818717cc00240bf88520012055c5f5000902a62fb8004814f17ec00240a58bfa0012050c5cd000902362e58004810f10640024079883a0012037c6430009))) (q (q (ReplayFast.packedGroup 6 0xfa005c00b1215006600286d90c6217ac13b825f013238b47048323030e2ba43b18953006e06cc3e6829506861a7c1f1400b8016081403c837f01ca00a2005c015001624d400c88b300fe01e4036407f80f2047425c81cf11b5004611a8010803301e400c88b300db2be4036805480eb2cbc594872b0e4e20c406280d5021101b627c81670d96004202ac12b069d004600283bb1baa3402005c005002a002c42488b51192220c1ac825f07022be448c400b802a0fa40058010809b0014450886d00b2228a005c00b15f20134095883700a72d04418404d800a228441a886d1156016412f809901e20b9c7238579008f0c8c5ad4011802a0eb403c83e90022073c00c81f30b66056200dc08d0909006603c801789f21b44268801b1319004600288a110da01644518af9002208d419080f7004a0e12005caf90031001e753809101fe050a002c053000a0aec00380470016013400f8016809b02043788005033623dc1a3400b80aa211c0058179002f07c4003400b800e011c00282bf009a07c4002809d108e0e0c485800b027603641088017054e102447e40178422020c00b813701f608dc1ae83351ca9002e5f2886d10ea002c4af8871097200ea026c007035e011c0038be5000a1bc404e81f100ea064c040804d00da09e454e816f072210c41b38d7f097221e4590873280eb1bc409781e3032a136408d406d800e07c40c9819b116609040068a8701c2236c05584b90235001e0298055000e24d445980051716242a02ec557165e0902003c007008e22cc49a800500ba0b5c485405d800a242c0d683e902e20094532400780aa24d400388b3009a01265868846800f001c00280491166017403a806d121501d609680470de200141ea80f7004a034c065853106a60c7466186cf072e186428c405d9166001401a88b3009a012e2ab89dd007101260238007009a0124025812d077a22cc02e806d84822ff4423405d83aa04b4065831f09e5012600285571166277401a8038807f0fa418a8060800f001c49a81490099001e02a800703aa011c5f2803f009222cc002800310622edc4384049800a000c43b403f809a24d40ea8005057e22cc16b8060800f00140238055007e01245f2800680932504024800500aa011c5f280b48093012402a803f008e1bc45f2804d199e22d442488ff1106036431d803d1516039c1cb8253046e0a5410182110666057c03a806c809325040238055097214dc002890d1152234441f807f02ee09d41cf81ff012a05aa01fc055000a011c5f2805d000a011c02a8be5007e021c05a8ccf009102d64868d4b00fd021e02a8be503261bc40cd8087199e22d4424888301b202d410883730d7a05d448c894702de10ec0e6817b077102d60af816502d21212043c193000a066c48688a9006a0594242808700f602aa01fc04700aa2f94002803f00bb01746e28559116a21244418b79042e01da02ec2d9121900fe29b8005008e2f9425c807f007e012645a88491106237406c835b07b60dcc1ec805c807f001429b804717ca12e403f80b50df2155c0c98bad0cde00fc5bc80d90406012472740b5972620e203fc90d115221dc468835b049a0dc2023c04700fe02d4463800501920f9a04ec289013902d60028145057501fe029803f016a001403f40b580aa00fc05a8015010a031a069c1d5025a032c2d840c7808e0754096837d075a031c065816309e5032e09683190d6e0f52063c9bf025a16c46608d31096e0f2a05ac005057605f402388b3126a0fa40ea8005121605c437c80b5048101860808170808f01540298047035e0182057cd9512150276040873280c3231c49a88b306b201342ab8b8b13ba2f8c01cc3e911b608040b880650072057a023c0050576001400e804700c2027402688b31b2a06b4056c1f702360904543834911b50276023806101f2034c0268081013a20dc450848501b236544af832b11710276023806103ee013445983590117211c1208211026d01860a5804680ab001415d4053800a0072026c0051215012620080a4808f24d40028054807f00141f3403982ae05040e881c100c100d616b812b107d006609c801102560b12003cdc5121a21244418abb11fd00160038005003200ea00fc02d1165006637880c6800b007c00380050072006401f843d000a270c023830f018e04fc27c8a8109a6050c0698034808f066c07c82de803f00140aa8529028e006410280708033064400381af000e02040f68019003e001401c8dbd005a004201cc0070102066c330401987d20ecc2d9800700320a947a24021854221ba00cc4cf0031007e0f880068033066c3778990800f0064003813c803708540fa807b0909001e00f801b000a0d0400d801f0042001c00c802d844e0902003c005000e0e84187819b008e08d44978393020606841dc4021926a007c00c800504b6090446d86ff160e073c0d68079026a07ba00fc01f010a006200fc93500320dac00d8191061e001400f802d0a5204b40ed80450072057c01040399a6216c2010c8db0042001452a8203059a00e2022c12d046a07aa016c2411a9600b414d837111b62c24126402d87d20c3c0cd83b3046a06f42d981f501150086002852b0326060c07e84d103d1007e187819b037607fc05784d10099006e06b89350042006c00f80050a52076c0c683a10242) (ReplayFast.packedGroup 6 0xc16b8019122d000e002800911660904000800b087e004c48b86f3003a075400d80f7004a1adc661858b0252065c001401d908e018c0688ad10251006e1f481d502e20066089890a801322cc000891700ce231c08980388003002400081ae8013000400c801b00120e84459801d126a2c2403088da803b001402183a100120074023802c803b001412081ad0016009c0f7401b8032000400d88b3000a0fa412088c712a202647168059024e342c06d81870646254c3e783e2803722cc002811500160fa4463824111fa04d402c8e2d0132097c1918187022e0f8c5ad87d315ea12c440084330895006600c88b3126a04ac42340198016006400a801f1166006c5c5801d19f2212200fc8b3009624d200cc019116613a449a401d91fe369c41e4019800a000400c800b07d222cc1208283126a242c47e88470c92013c021800b003a007c05f80cf131a02c41a8815a803f010c05281cf0406083c0cc80ec8037220c6d3883080330fa446388b3126a0904423800500b20062000c0010036007c06680811b2a06b40568734803f0014000801b003e033404084dd0042365400a8013048200b4423803b01b22a2c37980e71a010086000801f019a113c045401f83e2006e4a08001921601240004013801623f2000c0050002002c00988f300360e8417c88f71205006e002801500262434454800b11e6371459f86df087e14d441f8035016a12e40b28485090e01ec03281b90d9e1b1c034890308660ae42bb8c430d42007a009c0150002004c010800500160e8421f8dab003600fc005802911fd00fe002800b087e36ac1d082f9122d00a6002800b167e1b7c43a88f504222cac52582b90a96156c33a86a106de1ffc3618db304c90086002800b074210fc6d580bb1b8a23fc17c89188037001445382f91155004e4598021000a005436f800b167e004c00d80291092220c48c8211086615dc6e18db30c1e1a8434f84ad01dd00a600280290bfe259c42086c304dd006e00084cf002a002c00d8213007e220c543816711b900fe0b38054805317fc4184021800a0054000800b126a1924011801b0a660082011c4bd003900860398070803f1a7c077401d814207cc054401b800a1bcc267843f00e6008c00680cf00be042c4d4801b0a820302009c8ff025620f2000c18b002a004c0008005022a22cc6e288c9110602dc12f80f2800300140098115002a1b7c00583e9167e22cc00e890d11e622fc43b825f0132000439f83df07ba1a7c2a5855b022e37ec4ce401d889e00744b38f33004100760d688c7016e0f5c035815f003a3ccc469401d8712025c2428215021d004e00a8013001600746e288ff109233e4441401d800a22d443688a1114e20d404c831b1a521a844784013800a002c59f88b3002623fc464884906aa220c13b85eb0d4238b412f8ae90e7e246c4194013875a22cc463801300ae03dc124807d07f5004e09580528017004c00e800b051207f400980290016051404282e28027007401f801d0026002c0d7801f116602bc00283a10012002c04081ad1216017448b85770986324c18080e71126236c1dc8857071d007e1d0800900f214ac0fc8a61036e001400580790102007c57d88e08027007400581af022a01b400286d90886231c45980b70482084400989d080db07c4005401d8016007404e402985d2002a00ec01d035e002a00ec06d003a01b4561802880db002c03681ae8077001448b88b31216130c1808893007612e446d406d80da211c03781a91166242c1208ca100ed01be0058081116607c4016832b007501b60058049916607c412083e9150e027a014caf902c1002e49a8029001600c44858b8b07cd00a6014800b121601241f340638292242a014c037005224d2030c0050086011e11a88e0805300a401f80290016011c05783e6808f07e403c855f0e5619bc0538203166222ca01fc063003900a649a803f0052211c561800b0352157c1f48b091a52245c4c58579000a231c120809901e2391c023403f926a077c0054029926a2be400e800b15f222cc6e3845a801700fc6de8935001600fc014806105ae22ca030c90b137e05ca014c005001600fc1208631137e07541f4802900c20e8448588b302e20ccc35b82f30206239a030c8c7001600fc01489bf01a600e61eb88b30072242a01fc00b007e00dc00e403f926a002c1208061116608444238251007d01860ea8037116600fc026c3e900c2000a01fc90b006f01e429384fa8017002c6de800b006e00fc026893480bb149437a404d8aae090459788b2807f002c026803f1269013600581ad0742088c03e804307ee0f8435b403f806e155c0fd81ad07d200fc188804c807f06b401b83e900c222ca014c1ad005100de48580318a5605ca014c0790a5607e40f48389137a134c0d880f48017002c1128935001600c402e800b00522e4c4514031806200a40058935006e110c2ab80cd168a277441c887101b22de45768e4f04c6085c1038cf301bd00de037809503fe0e7c157827104920e6a018c0050052002c1f480150062232405988828063155c02689dd117220e400c8870805300a40058031006e24d426e803f07cd00de0c2839f023e092403e89fc806300a40058005002a00dc01f8849119200c4441403f8aae01d201bc005114220d4018886c8053002c49a88b3038e)) (q (ReplayFast.packedGroup 5 0x19bc051400b8016004c007400b801624d200ac0310005002e00782410002001431886d9005e0cec56c81a31a96358c69e82671416090c3bb800b000a000c4ce826104ba0c8c1488c5f0c1a080c0208ea708663ccc460400b822a000a004c2bf0001000e00082bf108e000400183650021000e000800f002613740088017006e000c00488ff11ba044c48c816d0f36220c002803d00020cec219862f00320f0c64f87db15263d9422a848901b900260028001001e004400b8003001600dc08984dd0db2358c00a8b3f00120cec56c8a93196e067c00e803d01f620cc13089fb04be327c247878d12a629dc00d87bd06d2252c393808907ca39f200ec0050db232dc56c8d63119e23d437f894b07860964393867d193203ac16a4009800a2cfc36c800913ba21c200bc017108d006e00286b90dfe069453b4019801e000456c88830f3604144644017800206d41a580108017211c005801106ca0002005c00f108e004400a8001057e004c49a824115b206d401b800a80030004476401381020dfc39a821f018613e2008c02f001f00040c8400b800a211c59f8a4b0cfa358c59583cf09ba1b7c089800300122b6465b83c705a2233c07788d28013001443a827f10f1000e1bf816701c60394106400180022b0c00188c7000a090412f80130002016c42340039b7a0006000800300120d04000800900060014096800b087e23f412088c7000a097c04c869d001e245c16780930a46074c287400f800a22b435f829906390026004800b0002000c09682410022010c459800f1716005c47e884701a20cdc55481990089005e0028283087e09144b3883d069e20fc36083a9049e1a7417f8840801f001445980030022002c0008241050604b447e88470c92005c016823503ba003a00bc005025a0f5419986b701f60c64101831d02a20ca2008c0010006090414183ad116603a4083400f80860042001c0010482000c459814f126a00ac11340038006090400081db022a0a0c00580171166084452586750cfa0dbc1bb835d06be021416b81a70f1e0e84485800f031e026c0bf4017800a1be431886d90016005c4598a4b1a922cac47e8051039205744068741086606242bf40178df2076c1f488b3006602e4485400380060026000809d1269000e002800b0006090437c86d9000222cc0048211186e0ddc33a867d0e4e049c16b81a7045215a2004c0051166002c00182410c621be436c800914961c9c6a48495024605740e483030ca21d0441e81a500a215f42818a170ed9002600288b30016000c12082830002002447e88470c9210cc01181110802005a004c1d5009a242a001c0011166) (q (ReplayFast.packedGroup 2 0xa0c00082f50236050c00a89ff0c9202a2000c001000e004449a80050006090419d8631001e2b646b1800d118e0e747538043040602f2006c005067618c40c0809904be0f2414a808f0a7d001e1208001126a000c00283c70506002c00782cd0a520b94086897d028e2f5400683cd149604fc00381431172) (ReplayFast.packedGroup 0 0x2400180050016003c16685290482)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h56 h58 h60 h64 h74 h89 h94 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z859 u89 89),Z1712,Z2600⟩,⟨⟨(R u71 Z321 71),(R (R Z3995 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z968 u67 67),(R u101 Z1892 101),(R Z2776 u56 56)⟩,⟨⟨Z523,Z4113,Z523,Z523⟩,Z1109,Z2185,(R u57 Z3116 57)⟩,⟨(R u31 (R u7 Z713 7) 31),(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z2406 u39 39),Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,Z1754,Z2644⟩,⟨⟨(R u71 Z364 71),Z4017,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1001,(R u101 Z1935 101),Z2824⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z4149 u56 56) u120 120),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u7 Z1148 7),Z2254,Z3166⟩,⟨Z765,Z1426,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3952,(R Z163 u3 3),(R Z163 u3 3)⟩,Z907,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2683⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4042,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1034,Z2064,(R u57 Z2927 57)⟩,⟨Z597,Z1199,(R u101 Z2317 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z787,(R u31 Z1554 31),(R u57 Z2499 57),Z3525⟩⟩,⟨⟨⟨Z267,Z3974,Z267,Z267⟩,Z932,Z1854,(R u101 Z2736 101)⟩,⟨⟨Z460,Z4067,Z460,Z460⟩,(R Z1075 u69 69),Z2124,(R u57 Z3011 57)⟩,⟨(R Z651 u69 69),(R u57 Z1248 57),Z2346,Z3318⟩,⟨Z808,(R u31 Z1574 31),(R (R Z2562 u58 58) u178 178),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R u65 Z22 65),(R u65 Z22 65)⟩,Z868,Z1727,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z335 7),Z4000,(R u7 Z335 7),(R u7 Z335 7)⟩,Z980,(R u37 Z1906 37),Z2788⟩,⟨⟨Z531,Z4135,Z531,Z531⟩,Z1121,(R (R Z2194 u44 44) u171 171),(R u57 Z3124 57)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u31 Z1358 31),Z2414,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,Z1758,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z368 71),Z4025,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1009,(R Z1957 u110 110),Z2850⟩,⟨⟨Z577,(R (R Z4154 u56 56) u120 120),Z577,Z577⟩,(R u71 Z1165 71),Z2262,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z771,Z1434,Z2468,Z3470⟩⟩,⟨⟨⟨Z181,Z3958,Z181,Z181⟩,Z911,Z1825,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z446,Z4048,Z446,Z446⟩,Z1050,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨(R Z621 u5 5),Z1210,Z2330,(R Z3261 u95 95)⟩,⟨Z794,(R u31 Z1558 31),(R u121 Z2516 121),Z3550⟩⟩,⟨⟨⟨Z285,Z3979,Z285,Z285⟩,(R Z943 u3 3),Z1860,(R u101 Z2745 101)⟩,⟨⟨Z496,Z4073,Z496,Z496⟩,Z1088,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z667,(R u57 Z1254 57),Z2351,Z3323⟩,⟨(R u1 Z814 1),Z1606,(R (R Z2567 u58 58) u178 178),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3755,(R u1 Z36 1),(R u1 Z36 1)⟩,Z875,(R Z1734 u33 33),Z2621⟩,⟨⟨(R u7 Z340 7),Z4008,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1910 37),Z2799⟩,⟨⟨(R Z544 u67 67),Z4140,(R Z544 u67 67),(R Z544 u67 67)⟩,(R Z1127 u94 94),Z2218,(R u121 Z3138 121)⟩,⟨(R u71 Z742 71),(R (R Z1389 u89 89) u95 95),Z2424,Z3413⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z897,Z1765,(R u60 Z2656 60)⟩,⟨⟨Z387,Z4029,Z387,Z387⟩,Z1019,Z2029,(R u57 Z2919 57)⟩,⟨⟨Z582,Z4160,Z582,Z582⟩,(R Z1177 u95 95),(R Z2273 u124 124),(R (R Z3206 u94 94) u122 122)⟩,⟨Z775,(R Z1446 u124 124),(R Z2484 u110 110),Z3495⟩⟩,⟨⟨⟨Z185,Z3962,Z185,Z185⟩,Z916,(R (R Z1839 u44 44) u164 164),(R u37 Z2706 37)⟩,⟨⟨Z452,Z4056,Z452,Z452⟩,Z1056,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨Z629,Z1222,Z2336,Z3294⟩,⟨Z798,(R u31 Z1563 31),(R u121 Z2529 121),Z3610⟩⟩,⟨⟨⟨Z291,Z3983,Z291,Z291⟩,Z948,Z1868,Z2758⟩,⟨⟨Z503,Z4078,Z503,Z503⟩,(R Z1099 u150 150),Z2145,(R u121 Z3040 121)⟩,⟨(R (R Z677 u30 30) u142 142),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2383,Z3328⟩,⟨(R u1 Z823 1),Z1650,Z2579,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,Z879,Z1750,Z2639⟩,⟨⟨(R u7 Z344 7),Z4012,(R u7 Z344 7),(R u7 Z344 7)⟩,Z997,(R u37 Z1915 37),(R Z2803 u120 120)⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,(R u31 (R u7 Z1137 7) 31),Z2222,(R u121 Z3149 121)⟩,⟨Z758,Z1421,Z2439,Z3424⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,Z903,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2663⟩,⟨⟨(R u1 Z398 1),Z4034,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1023,Z2052,(R u57 Z2923 57)⟩,⟨⟨(R Z593 u74 74),Z4167,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1187,(R u37 Z2278 37),Z3211⟩,⟨Z779,(R (R (R Z1495 u89 89) u94 94) u95 95),Z2488,Z3503⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3968,(R Z190 u67 67),(R Z190 u67 67)⟩,Z921,Z1846,(R u37 Z2716 37)⟩,⟨⟨Z456,Z4060,Z456,Z456⟩,Z1067,(R u121 Z2109 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z637,(R u57 Z1239 57),Z2342,(R (R Z3312 u120 120) u124 124)⟩,⟨Z802,(R u31 Z1568 31),Z2547,Z3633⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3991,(R u7 Z304 7),(R u7 Z304 7)⟩,Z958,(R u37 Z1876 37),Z2771⟩,⟨⟨(R Z515 u3 3),Z4108,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1103,(R (R (R Z2168 u74 74) u110 110) u122 122),(R u57 Z3106 57)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2389,Z3359⟩,⟨(R u65 Z847 65),(R (R Z1654 u94 94) u95 95),(R Z2591 u122 122),Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,Z1723,Z2606⟩,⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,(R u101 Z1901 101),(R Z2777 u56 56)⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,Z1112,Z2188,(R u57 Z3117 57)⟩,⟨(R u7 Z714 7),Z1341,(R Z2408 u39 39),Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,Z884,Z1755,Z2645⟩,⟨⟨(R u71 Z365 71),Z4018,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1002,(R u101 Z1937 101),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4151,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u31 (R u7 Z1149 7) 31),Z2256,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z768,Z1428,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3445⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3953,(R Z164 u3 3),(R Z164 u3 3)⟩,Z908,Z1818,Z2689⟩,⟨⟨Z441,Z4043,Z441,Z441⟩,(R Z1046 u5 5),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨(R Z598 u74 74),(R Z1205 u56 56),(R u101 Z2320 101),Z3258⟩,⟨Z788,(R u31 Z1555 31),(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3975,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z938 u3 3),Z1857,(R u101 Z2738 101)⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,Z1076,Z2126,(R u57 Z3013 57)⟩,⟨Z652,(R u57 Z1250 57),Z2347,Z3319⟩,⟨Z809,(R u31 Z1577 31),(R (R Z2563 u58 58) u178 178),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,Z869,Z1728,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z336 7),Z4001,(R u7 Z336 7),(R u7 Z336 7)⟩,Z982,(R u37 Z1907 37),Z2796⟩,⟨⟨Z535,(R (R Z4136 u56 56) u120 120),Z535,Z535⟩,(R Z1123 u94 94),(R (R Z2195 u44 44) u171 171),(R u121 Z3132 121)⟩,⟨(R u71 Z733 71),(R (R Z1365 u28 28) u155 155),Z2415,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z892,(R Z1760 u97 97),Z2650⟩,⟨⟨(R u71 Z369 71),Z4026,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1015,Z2011,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z578,Z4156,Z578,Z578⟩,(R u71 Z1167 71),Z2264,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z772,Z1437,Z2480,Z3475⟩⟩,⟨⟨⟨Z182,Z3959,Z182,Z182⟩,Z912,Z1831,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z447,Z4049,Z447,Z447⟩,Z1051,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨(R Z625 u5 5),Z1213,Z2332,(R Z3262 u95 95)⟩,⟨Z795,(R u31 Z1559 31),(R u121 Z2519 121),Z3606⟩⟩,⟨⟨⟨Z287,Z3980,Z287,Z287⟩,Z944,Z1864,(R u101 Z2746 101)⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,Z1089,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R (R Z673 u30 30) u142 142),Z1288,Z2353,Z3324⟩,⟨(R u1 Z817 1),(R u31 Z1614 31),Z2573,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,Z876,(R Z1735 u33 33),Z2627⟩,⟨⟨(R u7 Z341 7),Z4009,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1911 37),(R Z2800 u120 120)⟩,⟨⟨(R Z545 u67 67),Z4141,(R Z545 u67 67),(R Z545 u67 67)⟩,(R Z1128 u94 94),Z2219,(R u121 Z3142 121)⟩,⟨(R u71 Z746 71),(R (R Z1390 u89 89) u95 95),(R Z2430 u103 103),Z3415⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,Z899,Z1773,Z2657⟩,⟨⟨(R u1 Z389 1),(R (R Z4030 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1020,(R (R Z2034 u39 39) u56 56),(R u57 Z2920 57)⟩,⟨⟨Z589,Z4161,Z589,Z589⟩,Z1182,(R Z2274 u124 124),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z776,Z1447,(R Z2485 u110 110),Z3498⟩⟩,⟨⟨⟨Z187,Z3963,Z187,Z187⟩,Z917,(R (R Z1842 u44 44) u164 164),(R u37 Z2710 37)⟩,⟨⟨Z453,Z4057,Z453,Z453⟩,Z1058,(R u121 Z2100 121),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨Z631,Z1225,Z2339,Z3300⟩,⟨Z799,(R u31 Z1564 31),(R u121 Z2532 121),Z3611⟩⟩,⟨⟨⟨Z292,Z3984,Z292,Z292⟩,Z950,Z1869,Z2760⟩,⟨⟨Z509,Z4105,Z509,Z509⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2164 u110 110) u122 122),(R u121 Z3041 121)⟩,⟨Z680,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3351⟩,⟨(R Z833 u145 145),Z1651,Z2586,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,Z880,Z1751,Z2641⟩,⟨⟨(R u71 Z361 71),(R (R Z4013 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,Z998,(R Z1931 u166 166),(R Z2805 u120 120)⟩,⟨⟨Z551,Z4146,Z551,Z551⟩,(R u7 Z1139 7),Z2250,(R u121 Z3150 121)⟩,⟨Z759,Z1422,Z2444,Z3425⟩⟩,⟨⟨⟨Z160,Z3945,Z160,Z160⟩,Z904,Z1799,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z401 1),Z4035,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1025,(R (R Z2058 u103 103) u120 120),(R u57 Z2924 57)⟩,⟨(R Z594 u74 74),Z1193,(R u37 Z2281 37),Z3225⟩,⟨Z780,(R (R (R Z1496 u89 89) u94 94) u95 95),(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨Z247,Z3971,Z247,Z247⟩,Z922,Z1847,(R u37 Z2719 37)⟩,⟨⟨Z457,(R (R Z4061 u56 56) u120 120),Z457,Z457⟩,(R Z1072 u69 69),(R Z2112 u97 97),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z641,(R u57 Z1242 57),Z2343,(R (R Z3315 u120 120) u124 124)⟩,⟨Z803,(R u31 Z1569 31),Z2548,Z3635⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3992,(R u7 Z305 7),(R u7 Z305 7)⟩,Z961,(R u37 Z1885 37),Z2772⟩,⟨⟨(R Z519 u3 3),Z4109,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1105,(R (R (R Z2169 u74 74) u110 110) u122 122),(R u57 Z3110 57)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2392,Z3372⟩,⟨(R u65 Z849 65),(R (R Z1655 u94 94) u95 95),(R Z2592 u122 122),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3746,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z865,Z1724,Z2613⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3998,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2784⟩,⟨⟨Z526,Z4133,Z526,Z526⟩,Z1114,(R (R Z2191 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨(R u31 (R u7 Z719 7) 31),(R u31 Z1352 31),Z2409,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,(R u65 Z65 65),(R u65 Z65 65)⟩,Z887,Z1756,Z2646⟩,⟨⟨(R u71 Z366 71),Z4019,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1004,(R u101 Z1938 101),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4152,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u71 Z1158 71),Z2258,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z769,Z1431,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3446⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,Z909,Z1819,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z443,Z4044,Z443,Z443⟩,(R Z1047 u5 5),(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z599,(R Z1206 u56 56),(R u101 Z2322 101),(R Z3259 u95 95)⟩,⟨Z790,(R u31 Z1556 31),(R u57 Z2506 57),Z3546⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3976 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z940 u3 3),Z1858,(R u101 Z2740 101)⟩,⟨⟨Z464,Z4071,Z464,Z464⟩,Z1080,Z2135,(R u57 Z3014 57)⟩,⟨Z663,(R u57 Z1251 57),Z2348,Z3321⟩,⟨Z810,(R u31 Z1578 31),(R (R Z2565 u58 58) u178 178),Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3753,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z871,Z1729,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z338 7),Z4002,(R u7 Z338 7),(R u7 Z338 7)⟩,Z989,(R u37 Z1908 37),Z2797⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,(R Z1124 u94 94),Z2205,(R u121 Z3136 121)⟩,⟨(R u71 Z736 71),Z1387,Z2418,Z3390⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3868,(R Z87 u74 74),(R Z87 u74 74)⟩,Z894,(R Z1761 u97 97),Z2651⟩,⟨⟨(R u71 Z370 71),Z4027,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1017,Z2022,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z579,Z4157,Z579,Z579⟩,(R u71 Z1171 71),Z2267,Z3186⟩,⟨Z773,(R Z1444 u124 124),(R Z2482 u110 110),Z3488⟩⟩,⟨⟨⟨Z183,Z3960,Z183,Z183⟩,Z913,Z1834,Z2700⟩,⟨⟨Z450,Z4050,Z450,Z450⟩,Z1053,(R Z2086 u33 33),(R u121 Z2939 121)⟩,⟨Z626,Z1219,Z2333,(R Z3263 u95 95)⟩,⟨Z796,(R u31 Z1560 31),(R u121 Z2523 121),Z3608⟩⟩,⟨⟨⟨Z288,Z3981,Z288,Z288⟩,Z945,Z1866,Z2748⟩,⟨⟨Z499,(R (R Z4075 u56 56) u120 120),Z499,Z499⟩,(R (R Z1097 u30 30) u150 150),(R (R Z2142 u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R (R Z675 u30 30) u142 142),Z1296,Z2354,Z3325⟩,⟨(R u1 Z819 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2574,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,Z877,(R Z1737 u33 33),Z2630⟩,⟨⟨(R u7 Z342 7),Z4010,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1913 37),(R Z2801 u120 120)⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,Z1129,Z2220,(R u121 Z3143 121)⟩,⟨(R u71 Z749 71),(R Z1391 u89 89),(R Z2432 u103 103),Z3417⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,Z901,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u60 Z2661 60)⟩,⟨⟨(R u1 Z392 1),Z4032,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1021,(R (R Z2035 u39 39) u56 56),(R u57 Z2921 57)⟩,⟨⟨Z591,(R (R Z4163 u56 56) u120 120),Z591,Z591⟩,Z1183,(R Z2275 u124 124),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨Z777,(R (R Z1472 u30 30) u157 157),Z2486,Z3500⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3964,(R Z188 u67 67),(R Z188 u67 67)⟩,Z918,(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37)⟩,⟨⟨Z454,Z4058,Z454,Z454⟩,Z1060,(R u121 Z2102 121),Z2999⟩,⟨Z632,(R Z1231 u120 120),Z2340,Z3306⟩,⟨Z800,(R u31 Z1565 31),(R Z2537 u97 97),Z3613⟩⟩,⟨⟨⟨Z293,Z3987,Z293,Z293⟩,Z952,Z1870,Z2762⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,(R (R Z1101 u30 30) u150 150),(R (R (R Z2166 u74 74) u110 110) u122 122),(R Z3050 u124 124)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2386,Z3352⟩,⟨(R u65 Z840 65),Z1652,(R Z2588 u122 122),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,Z881,Z1752,Z2642⟩,⟨⟨(R u71 Z362 71),Z4015,(R u71 Z362 71),(R u71 Z362 71)⟩,Z999,(R u101 Z1932 101),Z2806⟩,⟨⟨Z557,Z4147,Z557,Z557⟩,(R u31 (R u7 Z1143 7) 31),Z2251,Z3155⟩,⟨Z761,Z1423,Z2450,Z3427⟩⟩,⟨⟨⟨Z161,Z3948,Z161,Z161⟩,Z905,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2676⟩,⟨⟨(R u65 Z424 65),Z4038,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1028,(R (R Z2060 u103 103) u120 120),(R u57 Z2925 57)⟩,⟨(R Z595 u74 74),Z1194,(R u37 Z2285 37),(R u31 Z3226 31)⟩,⟨Z782,(R (R Z1498 u89 89) u94 94),(R u57 Z2493 57),Z3519⟩⟩,⟨⟨⟨Z261,Z3972,Z261,Z261⟩,Z924,Z1848,(R u101 Z2729 101)⟩,⟨⟨Z458,Z4063,Z458,Z458⟩,(R Z1073 u69 69),Z2117,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z644,(R u57 Z1244 57),Z2344,(R (R Z3316 u120 120) u124 124)⟩,⟨Z804,(R u31 Z1571 31),Z2554,Z3639⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3993,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z964 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2773⟩,⟨⟨Z520,(R (R Z4110 u56 56) u120 120),Z520,Z520⟩,Z1106,Z2170,(R u57 Z3111 57)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z1338 u74 74) u89 89) u122 122),Z2401,Z3373⟩,⟨(R u65 Z853 65),(R (R Z1656 u94 94) u95 95),(R Z2593 u122 122),Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,Z866,Z1726,(R Z2615 u179 179)⟩,⟨⟨Z334,Z3999,Z334,Z334⟩,Z976,Z1905,Z2786⟩,⟨⟨Z529,Z4134,Z529,Z529⟩,Z1118,(R (R Z2193 u44 44) u171 171),(R u57 Z3123 57)⟩,⟨(R u31 (R u7 Z722 7) 31),(R u31 Z1353 31),Z2411,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,Z889,Z1757,Z2647⟩,⟨⟨(R u71 Z367 71),Z4022,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1008,(R u101 Z1941 101),Z2843⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4153,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u71 Z1161 71),Z2260,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z770,Z1432,Z2467,Z3469⟩⟩,⟨⟨⟨Z179,(R (R Z3956 u56 56) u120 120),Z179,Z179⟩,Z910,Z1822,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z444,(R (R Z4046 u56 56) u120 120),Z444,Z444⟩,(R Z1049 u5 5),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨Z609,Z1209,(R Z2325 u110 110),(R Z3260 u95 95)⟩,⟨Z791,(R u31 Z1557 31),(R Z2511 u33 33),Z3547⟩⟩,⟨⟨⟨Z284,Z3978,Z284,Z284⟩,(R Z942 u3 3),Z1859,(R u101 Z2742 101)⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,Z1083,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3015 57)⟩,⟨Z665,(R u57 Z1253 57),Z2349,Z3322⟩,⟨Z811,(R u31 Z1579 31),(R (R Z2566 u58 58) u178 178),Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,Z873,Z1732,(R Z2620 u179 179)⟩,⟨⟨(R u7 Z339 7),Z4005,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1909 37),Z2798⟩,⟨⟨(R Z541 u67 67),Z4139,(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1126 u94 94),Z2217,(R u121 Z3137 121)⟩,⟨(R u71 Z740 71),(R (R Z1388 u89 89) u95 95),Z2420,Z3412⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z895,(R Z1763 u97 97),(R u60 Z2655 60)⟩,⟨⟨Z386,Z4028,Z386,Z386⟩,Z1018,Z2026,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z580,(R (R Z4158 u56 56) u120 120),Z580,Z580⟩,(R u71 Z1174 71),(R Z2270 u124 124),(R (R Z3205 u110 110) u122 122)⟩,⟨Z774,(R Z1445 u124 124),(R Z2483 u110 110),Z3489⟩⟩,⟨⟨⟨Z184,Z3961,Z184,Z184⟩,Z915,Z1837,(R u37 Z2703 37)⟩,⟨⟨Z451,Z4053,Z451,Z451⟩,Z1054,(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨Z628,Z1220,Z2335,Z3293⟩,⟨Z797,(R u31 Z1562 31),(R u121 Z2525 121),Z3609⟩⟩,⟨⟨⟨Z290,Z3982,Z290,Z290⟩,Z947,Z1867,Z2753⟩,⟨⟨Z500,Z4077,Z500,Z500⟩,(R (R Z1098 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2382,Z3327⟩,⟨(R u1 Z821 1),Z1649,Z2577,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,Z878,Z1749,Z2633⟩,⟨⟨(R u7 Z343 7),Z4011,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1914 37),(R Z2802 u120 120)⟩,⟨⟨Z547,(R (R Z4143 u56 56) u120 120),Z547,Z547⟩,(R u7 Z1135 7),Z2221,(R u121 Z3144 121)⟩,⟨(R Z754 u95 95),(R (R Z1393 u89 89) u95 95),Z2435,Z3420⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z902,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u60 Z2662 60)⟩,⟨⟨(R u1 Z396 1),Z4033,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1022,Z2048,(R u57 Z2922 57)⟩,⟨⟨Z592,(R (R Z4164 u56 56) u120 120),Z592,Z592⟩,Z1184,Z2276,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨Z778,(R (R (R Z1494 u89 89) u94 94) u95 95),(R Z2487 u110 110),Z3501⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3965,(R Z189 u67 67),(R Z189 u67 67)⟩,Z919,(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37)⟩,⟨⟨Z455,Z4059,Z455,Z455⟩,Z1064,(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z635,(R Z1233 u120 120),Z2341,(R (R Z3311 u120 120) u124 124)⟩,⟨Z801,(R u31 Z1566 31),Z2541,Z3632⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3990,(R Z296 u69 69),(R Z296 u69 69)⟩,Z954,(R u37 Z1875 37),Z2770⟩,⟨⟨(R Z514 u3 3),Z4107,(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R Z1102 u30 30) u150 150),(R (R Z2167 u74 74) u122 122),Z3105⟩,⟨(R (R Z700 u74 74) u110 110),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2388,Z3353⟩,⟨(R u65 Z843 65),(R (R Z1653 u94 94) u95 95),(R Z2589 u122 122),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,Z882,Z1753,Z2643⟩,⟨⟨(R u71 Z363 71),Z4016,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1000,(R u101 Z1934 101),Z2817⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4148,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u31 (R u7 Z1146 7) 31),Z2253,Z3158⟩,⟨Z764,Z1425,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3951,(R Z162 u3 3),(R Z162 u3 3)⟩,Z906,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2677⟩,⟨⟨(R u65 Z431 65),Z4041,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1030,(R (R Z2061 u103 103) u120 120),(R u57 Z2926 57)⟩,⟨(R Z596 u74 74),Z1196,(R Z2299 u173 173),(R u31 Z3231 31)⟩,⟨Z785,(R (R Z1499 u89 89) u95 95),(R u57 Z2497 57),Z3524⟩⟩,⟨⟨⟨Z264,Z3973,Z264,Z264⟩,Z926,Z1852,(R u101 Z2732 101)⟩,⟨⟨Z459,Z4064,Z459,Z459⟩,(R Z1074 u69 69),Z2122,(R u57 Z3010 57)⟩,⟨(R Z647 u69 69),(R u57 Z1245 57),Z2345,Z3317⟩,⟨Z807,(R u31 Z1572 31),Z2560,Z3641⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3994,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z966 u67 67),(R u101 Z1891 101),(R Z2774 u56 56)⟩,⟨⟨Z522,Z4112,Z522,Z522⟩,Z1108,Z2183,(R u57 Z3112 57)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R Z2404 u39 39),Z3376⟩,⟨(R u65 Z856 65),(R Z1657 u95 95),Z2594,Z3703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
