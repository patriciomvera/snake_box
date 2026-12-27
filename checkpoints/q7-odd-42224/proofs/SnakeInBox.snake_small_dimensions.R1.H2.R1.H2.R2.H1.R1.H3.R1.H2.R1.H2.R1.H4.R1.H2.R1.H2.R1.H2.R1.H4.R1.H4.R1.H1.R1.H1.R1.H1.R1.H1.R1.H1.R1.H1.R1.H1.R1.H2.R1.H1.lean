import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1321367 : Store4 := (node (node (node (node (node (lf 155653) (lf 450611) (lf 17181909224) (lf 131956831289446)) (node (lf 117110136283283) (lf 46734143692805) (lf 3260711) (lf 117110136283283)) (node (lf 1008911880453079192) (lf 122060287959190) (lf 3277149) (lf 1008911880453079192)) (node (lf 1044931881915957412) (lf 1612345298024710182) (lf 1966192) (lf 1044931881915957412))) (node (node (lf 40134925950981) (lf 103366241058964) (lf 17248952545) (lf 40134925950981)) (node (lf 118209782161559) (lf 1646665) (lf 3473717) (lf 118209782161559)) (node (lf 29140078338083) (lf 136904298930377) (lf 3195245) (lf 29140078338083)) (node (lf 846771849111306380) (lf 136904835915945) (lf 109962706092076) (lf 846771849111306380))) (node (node (lf 1433745) (lf 1548349) (lf 3449251) (lf 1433745)) (node (lf 972865490711134344) (lf 1613965) (lf 3440961) (lf 972865490711134344)) (node (lf 99517413499013) (lf 6510338135) (lf 3506553) (lf 99517413499013)) (node (lf 1450033) (lf 62129722712109) (lf 105565330604086) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 1441187618913386528) (lf 3375385) (lf 7674638256168252833928)) (node (lf 14966841503) (lf 1531270608053633044) (lf 3539273) (lf 14966841503)) (node (lf 127005875298467) (lf 9445746397716005191840) (lf 109961363914776) (lf 127005875298467)) (node (lf 91882494582086001678942224) (lf 1657386792661942320) (lf 123158724870216) (lf 91882494582086001678942224)))) (node (node (node (lf 1204357) (lf 417811) (lf 2105565) (lf 1204357)) (node (lf 1237015) (lf 14295834821) (lf 3424553) (lf 1237015)) (node (lf 2885984291) (lf 119311441764553) (lf 3375457) (lf 2885984291)) (node (lf 1044931881915941000) (lf 130857454854310) (lf 100066832859176) (lf 1044931881915941000))) (node (node (lf 92919001325701) (lf 1396146124410372118) (lf 141303956250817) (lf 92919001325701)) (node (lf 13745439023113) (lf 1477224663142154248) (lf 3408183) (lf 13745439023113)) (node (lf 29140078338053) (lf 8265118743802991411352) (lf 3375473) (lf 29140078338053)) (node (lf 7449485359) (lf 16175145129) (lf 126455380754476) (lf 7449485359))) (node (node (lf 2214731785) (lf 35738221977645) (lf 3383707) (lf 2214731785)) (node (lf 1269906) (lf 53331750363153) (lf 3547567) (lf 1269906)) (node (lf 1368103) (lf 12913153249393756520478) (lf 3416479) (lf 1368103)) (node (lf 62126769446959) (lf 7584211047) (lf 123157516910646) (lf 62126769446959))) (node (node (lf 1812127763) (lf 1441187618913386528) (lf 3490073) (lf 1812127763)) (node (lf 53328528793625) (lf 120960776315028) (lf 3342667) (lf 53328528793625)) (node (lf 1384489) (lf 15637979301) (lf 131951596797976) (lf 1384489)) (node (lf 132504104607919) (lf 1153054011328954544) (lf 117661971955796) (lf 132504104607919)))) (node (node (node (lf 2483200005) (lf 1387141674136125460) (lf 17181671612) (lf 2483200005)) (node (lf 47832446984211) (lf 1630279) (lf 3195179) (lf 47832446984211)) (node (lf 87650737709102135901454371) (lf 123709622509721) (lf 3162467) (lf 87650737709102135901454371)) (node (lf 7181017131) (lf 130857387475110) (lf 117659019165736) (lf 7181017131))) (node (node (lf 900812294115631236) (lf 12752183462) (lf 3219847) (lf 900812294115631236)) (node (lf 1261025489527685128) (lf 128106595147913) (lf 3522871) (lf 1261025489527685128)) (node (lf 99517413499043) (lf 53332555817045) (lf 3359091) (lf 99517413499043)) (node (lf 12819243183) (lf 136905372803273) (lf 105565196386356) (lf 12819243183))) (node (node (lf 5436088337) (lf 12685058221) (lf 3260687) (lf 5436088337)) (node (lf 2080595991) (lf 5839167571) (lf 3211591) (lf 2080595991)) (node (lf 56628540153895) (lf 53332690051153) (lf 3441023) (lf 56628540153895)) (node (lf 35737416605713) (lf 7449927727) (lf 116561118134336) (lf 35737416605713))) (node (node (lf 29138736029715) (lf 106115557105825) (lf 3277083) (lf 29138736029715)) (node (lf 53330676293657) (lf 1540282755446358086) (lf 3490133) (lf 53330676293657)) (node (lf 1333091880732508196) (lf 1605796) (lf 1474612) (lf 1333091880732508196)) (node (lf 132504104607913) (lf 203416228479026) (lf 136353669906516) (lf 132504104607913)))) (node (node (node (lf 11074084997) (lf 103366241058964) (lf 25636487262) (lf 11074084997)) (node (lf 10256777044239291965458) (lf 127008023060679) (lf 3309873) (lf 10256777044239291965458)) (node (lf 93469629776035) (lf 136904298930389) (lf 3424615) (lf 93469629776035)) (node (lf 11678343330) (lf 15638257833) (lf 136350717116456) (lf 11678343330))) (node (node (lf 385041) (lf 172627352502298) (lf 3285391) (lf 385041)) (node (lf 119307280507017) (lf 876635) (lf 3178813) (lf 119307280507017)) (node (lf 11611218085) (lf 1810645) (lf 3408249) (lf 11611218085)) (node (lf 12819226791) (lf 7449976939) (lf 123157382692916) (lf 12819226791))) (node (node (lf 11879456905) (lf 105565935550622) (lf 3211543) (lf 11879456905)) (node (lf 14966595743) (lf 1744981) (lf 3375433) (lf 14966595743)) (node (lf 10847144912193109418018) (lf 1585320401457348688) (lf 1245208) (lf 10847144912193109418018)) (node (lf 62126769446953) (lf 1974385) (lf 131954281152576) (lf 62126769446953))) (node (node (lf 46732801155093) (lf 1153027620231151776) (lf 3277089) (lf 46732801155093)) (node (lf 10625756967207516225552) (lf 122610110881991) (lf 3490135) (lf 10625756967207516225552)) (node (lf 1333091880732491784) (lf 56631493189671) (lf 1736788) (lf 1333091880732491784)) (node (lf 3691421747) (lf 3080313) (lf 136353804124246) (lf 3691421747))))) (node (node (node (node (lf 286725) (lf 3691405347) (lf 17181909208) (lf 136354877866086)) (node (lf 99516071190661) (lf 178125716103172) (lf 3309863) (lf 99516071190661)) (node (lf 1008911880453079184) (lf 118761685827734) (lf 3211615) (lf 1008911880453079184)) (node (lf 8560081976655523119240) (lf 1612349146650951718) (lf 2031736) (lf 8560081976655523119240))) (node (node (lf 22541666230281) (lf 1499191) (lf 17248952513) (lf 22541666230281)) (node (lf 118209782145171) (lf 44535120437257) (lf 3506485) (lf 118209782145171)) (node (lf 29140078370853) (lf 136904298930329) (lf 3260783) (lf 29140078370853)) (node (lf 846773498580074636) (lf 128108608430249) (lf 116559775957036) (lf 846773498580074636))) (node (node (lf 1433759) (lf 4362575925) (lf 3482023) (lf 1433759)) (node (lf 972865490711117960) (lf 120960239304844) (lf 3473729) (lf 972865490711117960)) (node (lf 12148121765) (lf 6510338079) (lf 3539321) (lf 12148121765)) (node (lf 26941189365801) (lf 200118431989804) (lf 109963377180726) (lf 26941189365801))) (node (node (lf 1204243) (lf 175926223011888) (lf 3408153) (lf 1204243)) (node (lf 8191210140627843104918) (lf 1531274456545656852) (lf 3195211) (lf 8191210140627843104918)) (node (lf 127005875364007) (lf 9445746397716005126304) (lf 116558433779736) (lf 127005875364007)) (node (lf 91882494649641645491191824) (lf 1657386792527724592) (lf 126457259802696) (lf 91882494649641645491191824)))) (node (node (node (lf 1335443) (lf 1482805) (lf 2105533) (lf 1335443)) (node (lf 30238247673875) (lf 13490495621) (lf 3457321) (lf 30238247673875)) (node (lf 6644080675) (lf 136903762043093) (lf 3440993) (lf 6644080675)) (node (lf 1400875) (lf 1071984270166769830) (lf 105564391079976) (lf 1400875))) (node (node (lf 92919001391241) (lf 170427993604118) (lf 1157561459784024256) (lf 92919001391241)) (node (lf 18143619768329) (lf 1477224663142137864) (lf 3424567) (lf 18143619768329)) (node (lf 10773096719422698307588) (lf 6376104027) (lf 3441009) (lf 10773096719422698307588)) (node (lf 7449468971) (lf 16712016073) (lf 131952938975276) (lf 7449468971))) (node (node (lf 3288473609) (lf 1423172670715232300) (lf 3162383) (lf 3288473609)) (node (lf 2214846491) (lf 62127843385361) (lf 3178821) (lf 2214846491)) (node (lf 30239321546787) (lf 15034212510) (lf 3359103) (lf 30239321546787)) (node (lf 35737416605737) (lf 7584210991) (lf 131953610063926) (lf 35737416605737))) (node (node (lf 10134659219) (lf 106115691421857) (lf 3522841) (lf 10134659219)) (node (lf 53330676293663) (lf 118761551593620) (lf 3178833) (lf 53330676293663)) (node (lf 26940786663461) (lf 1900740) (lf 136349643374616) (lf 26940786663461)) (node (lf 106114751766697) (lf 811091) (lf 123159530176596) (lf 106114751766697)))) (node (node (node (lf 4630683653) (lf 1387137825643986964) (lf 25636487262) (lf 4630683653)) (node (lf 47832447049751) (lf 56630687899719) (lf 3309867) (lf 47832447049751)) (node (lf 11208532131) (lf 136903762043081) (lf 3195235) (lf 11208532131)) (node (lf 10994736874783114616866) (lf 16175145191) (lf 123156577386536) (lf 10994736874783114616866))) (node (node (lf 11611021453) (lf 12752183446) (lf 3227907) (lf 11611021453)) (node (lf 1261025489527668744) (lf 8560262142083443769540) (lf 3359035) (lf 1261025489527668744)) (node (lf 11611185315) (lf 191321466445914) (lf 3391859) (lf 11611185315)) (node (lf 16040468655) (lf 136905372803241) (lf 109963242962996) (lf 16040468655))) (node (node (lf 5436219409) (lf 106115691372719) (lf 3293455) (lf 5436219409)) (node (lf 6375596059) (lf 6107603027) (lf 3227975) (lf 6375596059)) (node (lf 30239724199971) (lf 53332690051105) (lf 3473791) (lf 30239724199971)) (node (lf 62126769446957) (lf 13503521126143666995246) (lf 117660629778496) (lf 62126769446957))) (node (node (lf 46730922074131) (lf 141300197630113) (lf 3326235) (lf 46730922074131)) (node (lf 53330676293649) (lf 1540282755446358038) (lf 3359063) (lf 53330676293649)) (node (lf 10920688686960707141640) (lf 1892455) (lf 1490998) (lf 10920688686960707141640)) (node (lf 132503030800529) (lf 2039929) (lf 123159664394326) (lf 132503030800529)))) (node (node (node (lf 11074183301) (lf 12617949348) (lf 17249018097) (lf 11074183301)) (node (lf 100615582834835) (lf 14362935495) (lf 3375413) (lf 100615582834835)) (node (lf 1351717) (lf 136903762026697) (lf 3457383) (lf 1351717)) (node (lf 1417261) (lf 136905372803303) (lf 98967589650476) (lf 1417261))) (node (node (lf 385055) (lf 172627352436762) (lf 3293443) (lf 385055)) (node (lf 720660063086346376) (lf 22146793562) (lf 3350935) (lf 720660063086346376)) (node (lf 99517145063557) (lf 1826911) (lf 3424633) (lf 99517145063557)) (node (lf 16040452263) (lf 7449960547) (lf 126455917625396) (lf 16040452263))) (node (node (lf 14026940553) (lf 105565935485086) (lf 3227927) (lf 14026940553)) (node (lf 14966579355) (lf 51132995510293) (lf 3424585) (lf 14966579355)) (node (lf 100616656707747) (lf 1585320401457348640) (lf 94568200896536) (lf 100616656707747)) (node (lf 62125695639569) (lf 62129856716849) (lf 136352327729216) (lf 62125695639569))) (node (node (lf 46732801122309) (lf 1153027620231053472) (lf 3522851) (lf 46732801122309)) (node (lf 106113677910169) (lf 119311441649815) (lf 3178845) (lf 106113677910169)) (node (lf 128104447402149) (lf 61029808136231) (lf 1753174) (lf 128104447402149)) (node (lf 434227) (lf 3080313) (lf 126458870415456) (lf 434227))))) (node (node (node (node (lf 286739) (lf 3691405331) (lf 16712007896) (lf 136355548954736)) (node (lf 117110136316053) (lf 14295834821) (lf 3375401) (lf 117110136316053)) (node (lf 1008911880453030032) (lf 999917878962077846) (lf 3277151) (lf 1008911880453030032)) (node (lf 1044928033423917192) (lf 128108608413863) (lf 94569274638376) (lf 1044928033423917192))) (node (node (lf 40134926016521) (lf 170427993702438) (lf 17248821441) (lf 40134926016521)) (node (lf 963857191877664914) (lf 1477224663142154308) (lf 3522869) (lf 963857191877664914)) (node (lf 24741763391493) (lf 136903761928345) (lf 3285391) (lf 24741763391493)) (node (lf 3288719403) (lf 16712081641) (lf 117659287601196) (lf 3288719403))) (node (node (lf 11678236816) (lf 4362575917) (lf 3514795) (lf 11678236816)) (node (lf 1269787) (lf 1712209) (lf 3506497) (lf 1269787)) (node (lf 11611185285) (lf 6376087639) (lf 3187075) (lf 11611185285)) (node (lf 35737416622125) (lf 1957999) (lf 116560447045686) (lf 35737416622125))) (node (node (lf 1543675923) (lf 175926223011872) (lf 3424537) (lf 1543675923)) (node (lf 1318945) (lf 119311307415701) (lf 3244363) (lf 1318945)) (node (lf 819750800968704162) (lf 7181492323) (lf 117657945423896) (lf 819750800968704162)) (node (lf 106114751783085) (lf 1153054011731804368) (lf 131954818023496) (lf 106114751783085)))) (node (node (node (lf 10872832132) (lf 33538661720085) (lf 1810621) (lf 10872832132)) (node (lf 30238650343447) (lf 1745093) (lf 3506473) (lf 30238650343447)) (node (lf 2886000675) (lf 119311441764505) (lf 3490145) (lf 2886000675)) (node (lf 3154485291) (lf 127558852591782) (lf 109962437656616) (lf 3154485291))) (node (node (lf 110512261243017) (lf 105015642742935) (lf 3162371) (lf 110512261243017)) (node (lf 1261025489527685140) (lf 119310502125765) (lf 3473719) (lf 1261025489527685140)) (node (lf 99517145063587) (lf 6376087579) (lf 3457393) (lf 99517145063587)) (node (lf 7449468967) (lf 16712016041) (lf 136350985551916) (lf 7449468967))) (node (node (lf 5435957257) (lf 12953559221) (lf 3211535) (lf 5435957257)) (node (lf 2214846487) (lf 1513271052884049936) (lf 3195205) (lf 2214846487)) (node (lf 56627600613411) (lf 14967029918) (lf 3383707) (lf 56627600613411)) (node (lf 26941055115281) (lf 7449960551) (lf 136351656640566) (lf 26941055115281))) (node (node (lf 84672462880915) (lf 141300197744817) (lf 3195163) (lf 84672462880915)) (node (lf 35736342700049) (lf 120960574849172) (lf 3211601) (lf 35736342700049)) (node (lf 26940786663433) (lf 1900708) (lf 1376296) (lf 26940786663433)) (node (lf 106114751766673) (lf 811059) (lf 126458065109076) (lf 106114751766673)))) (node (node (node (lf 4630814725) (lf 11363464594523139899412) (lf 3129454) (lf 4630814725)) (node (lf 10256632915856673923090) (lf 179227241021511) (lf 3178801) (lf 10256632915856673923090)) (node (lf 11476967587) (lf 119311441666201) (lf 3260771) (lf 11476967587)) (node (lf 96218878664867) (lf 16712016103) (lf 126455112319016) (lf 96218878664867))) (node (node (lf 94567664820356) (lf 12282282134) (lf 3252619) (lf 94567664820356)) (node (lf 84122774184073) (lf 8560262138234951729288) (lf 3391803) (lf 84122774184073)) (node (lf 12148056227) (lf 15101305045) (lf 3252619) (lf 12148056227)) (node (lf 11745452199) (lf 136904835670185) (lf 116560312827956) (lf 11745452199))) (node (node (lf 10805715085) (lf 106115691372703) (lf 3326223) (lf 10805715085)) (node (lf 6375596055) (lf 5704933395) (lf 3293511) (lf 6375596055)) (node (lf 56628540203047) (lf 53332689952801) (lf 3506559) (lf 56628540203047)) (node (lf 62125695672337) (lf 16108085422) (lf 123158187999296) (lf 62125695672337))) (node (node (lf 46732801122323) (lf 869299194305052832) (lf 3178785) (lf 46732801122323)) (node (lf 10625612834976808763408) (lf 1540278906820018198) (lf 3424599) (lf 10625612834976808763408)) (node (lf 1333088032240467976) (lf 61029808365639) (lf 1572928) (lf 1333088032240467976)) (node (lf 132504104607889) (lf 3080313) (lf 126458199326806) (lf 132504104607889)))) (node (node (node (lf 13221798021) (lf 12617949332) (lf 17249018081) (lf 13221798021)) (node (lf 100615985504407) (lf 15436677319) (lf 3391797) (lf 100615985504407)) (node (lf 24741763391523) (lf 119311307448473) (lf 3506535) (lf 24741763391523)) (node (lf 59927477723173) (lf 132506789404841) (lf 100067101294636) (lf 59927477723173))) (node (node (lf 148437157003280) (lf 1414163271698956314) (lf 3326211) (lf 148437157003280)) (node (lf 972865490711134356) (lf 1712325) (lf 3375425) (lf 972865490711134356)) (node (lf 12148088997) (lf 53332690034775) (lf 3449251) (lf 12148088997)) (node (lf 16040583343) (lf 7449960491) (lf 131953475846196) (lf 16040583343))) (node (node (lf 11879587985) (lf 105015575691422) (lf 3277079) (lf 11879587985)) (node (lf 12819095703) (lf 1531274456545771588) (lf 3457353) (lf 12819095703)) (node (lf 100617059377319) (lf 1585320401457250336) (lf 100065759117336) (lf 100617059377319)) (node (lf 62126769446929) (lf 1657386792662171728) (lf 116561655005256) (lf 62126769446929))) (node (node (lf 10182981044251920580612) (lf 1153027620096835744) (lf 3260709) (lf 10182981044251920580612)) (node (lf 106113677861009) (lf 122060287959238) (lf 3195229) (lf 106113677861009)) (node (lf 128104447402121) (lf 1612349146651181126) (lf 1835104) (lf 128104447402121)) (node (lf 3557187619) (lf 3080313) (lf 131956428636256) (lf 3557187619))))) (node (node (node (node (lf 141839281831940) (lf 417827) (lf 140754200363224) (lf 141839281831940)) (node (lf 954846693886673028) (lf 1646789) (lf 3408169) (lf 954846693886673028)) (node (lf 2617548835) (lf 122060220711062) (lf 3318163) (lf 2617548835)) (node (lf 1044931881915957384) (lf 130857454854342) (lf 98967321215016) (lf 1044931881915957384))) (node (node (lf 40134926082057) (lf 170427993702422) (lf 141303956250849) (lf 40134926082057)) (node (lf 1253401) (lf 1477220814650114056) (lf 3359031) (lf 1253401)) (node (lf 29139809902597) (lf 9150593986187843240136) (lf 3309935) (lf 29139809902597)) (node (lf 3288719399) (lf 16175145161) (lf 123156845821996) (lf 3288719399))) (node (node (lf 1187857) (lf 4094074925) (lf 3547567) (lf 1187857)) (node (lf 1270064574955216914) (lf 62128917192777) (lf 3522881) (lf 1270064574955216914)) (node (lf 12148056197) (lf 6376054815) (lf 3219847) (lf 12148056197)) (node (lf 35737416622121) (lf 7584211051) (lf 117659958689846) (lf 35737416622121))) (node (node (lf 1812111379) (lf 175926222913568) (lf 3473689) (lf 1812111379)) (node (lf 35736342749209) (lf 120960776315076) (lf 3260747) (lf 35736342749209)) (node (lf 1035923583082487970) (lf 1594332549051342882) (lf 123155503644696) (lf 1035923583082487970)) (node (lf 132503030849705) (lf 1153054011731607728) (lf 136352864600136) (lf 132503030849705)))) (node (node (node (lf 2483101701) (lf 1387141674136125476) (lf 17248788669) (lf 2483101701)) (node (lf 47832447000599) (lf 1613957) (lf 3522857) (lf 47832447000599)) (node (lf 6644097059) (lf 136904298930391) (lf 3514795) (lf 6644097059)) (node (lf 3020251171) (lf 1071984270166769830) (lf 116559507521576) (lf 3020251171))) (node (node (lf 756688309946753156) (lf 104465886920854) (lf 3195139) (lf 756688309946753156)) (node (lf 1261021641035644936) (lf 128106595147973) (lf 3506487) (lf 1261021641035644936)) (node (lf 11342749859) (lf 1810525) (lf 3482023) (lf 11342749859)) (node (lf 11879702695) (lf 15638012073) (lf 100067638165556) (lf 11879702695))) (node (node (lf 3288604689) (lf 12953559213) (lf 3244303) (lf 3288604689)) (node (lf 6375612447) (lf 16175079633) (lf 3227973) (lf 6375612447)) (node (lf 30239724216359) (lf 1843297) (lf 3408255) (lf 30239724216359)) (node (lf 62125695672361) (lf 7449960495) (lf 109964048269376) (lf 62125695672361))) (node (node (lf 1220629) (lf 141300197744801) (lf 3244315) (lf 1220629)) (node (lf 53328528744465) (lf 1761367) (lf 3391829) (lf 53328528744465)) (node (lf 10920688686960707141640) (lf 15570862244) (lf 1409068) (lf 10920688686960707141640)) (node (lf 106114751733905) (lf 679987) (lf 131955623329876) (lf 106114751733905)))) (node (node (node (lf 10000343173) (lf 1387141674136010772) (lf 3129438) (lf 10000343173)) (node (lf 10256777031044749778962) (lf 179227241136199) (lf 3260721) (lf 10256777031044749778962)) (node (lf 11476983971) (lf 136903762043033) (lf 3359079) (lf 11476983971)) (node (lf 11678351531) (lf 15638257865) (lf 131952670539816) (lf 11678351531))) (node (node (lf 253969) (lf 172627352502314) (lf 3260675) (lf 253969)) (node (lf 119307280507029) (lf 8560262142083443769480) (lf 3522875) (lf 119307280507029)) (node (lf 99517413531813) (lf 1843421) (lf 3375481) (lf 99517413531813)) (node (lf 12819226795) (lf 9150666052579047833768) (lf 117659824472116) (lf 12819226795))) (node (node (lf 10805715081) (lf 105565935550638) (lf 3178773) (lf 10805715081)) (node (lf 12819112095) (lf 6107619411) (lf 3342663) (lf 12819112095)) (node (lf 10847144907794660253730) (lf 53332555735073) (lf 3539327) (lf 10847144907794660253730)) (node (lf 35737416572945) (lf 16040902830) (lf 126456722931776) (lf 35737416572945))) (node (node (lf 46730922074117) (lf 1153027620231151792) (lf 3244321) (lf 46730922074117)) (node (lf 10625756950164884619280) (lf 1540282755446259734) (lf 3473751) (lf 10625756950164884619280)) (node (lf 1333091880732508168) (lf 61029808365607) (lf 1638472) (lf 1333091880732508168)) (node (lf 8855234388183685070992) (lf 3080313) (lf 131955757547606) (lf 8855234388183685070992)))) (node (node (node (lf 22541666164741) (lf 12148048020) (lf 17249018049) (lf 22541666164741)) (node (lf 118208171548823) (lf 15436792007) (lf 3424565) (lf 118208171548823)) (node (lf 29139809902627) (lf 136903762026649) (lf 3539303) (lf 29139809902627)) (node (lf 846773498580123788) (lf 136904835915977) (lf 105564659515436) (lf 846773498580123788))) (node (node (lf 1302673) (lf 172626681348122) (lf 3350935) (lf 1302673)) (node (lf 972861642219094152) (lf 1810629) (lf 3408193) (lf 972861642219094152)) (node (lf 11342749829) (lf 6510338139) (lf 3473785) (lf 11342749829)) (node (lf 8781505959783715651750) (lf 7181459499) (lf 136351522422836) (lf 8781505959783715651750))) (node (node (lf 14027071633) (lf 1581121) (lf 3326231) (lf 14027071633)) (node (lf 14966579351) (lf 1531274456545771540) (lf 3490121) (lf 14966579351)) (node (lf 127005875314855) (lf 1585320401323032608) (lf 105563317338136) (lf 127005875314855)) (node (lf 91880723694654925561987088) (lf 1657386792662171696) (lf 117661166649416) (lf 91880723694654925561987088))) (node (node (lf 99516071190675) (lf 1613893) (lf 3211559) (lf 99516071190675)) (node (lf 123705863905425) (lf 999917878962077846) (lf 3244381) (lf 123705863905425)) (node (lf 792726454291169416) (lf 1612349146651181094) (lf 1884262) (lf 792726454291169416)) (node (lf 3557187603) (lf 140754200363224) (lf 136354475212896) (lf 3557187603))))))
set_option maxRecDepth 524288 in
private def p1321367 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22434d418d8402063411b41ff83f212ec108860f095107f60fe81ff086912ee0fc8226887b12ec21e4473897611ca22fc4bb08bd00f6283803c800f141c00344d58a0e1352229c52508a510de29284368a1f1494291447d8a4a11f222dc53508b5134e29a84d2889f151c22744e38a8e138a217c547085d13f62a38520899b151c27e44c98a8e13321b3c54506cd112e2a2844a82231324088448f8992123a26dc53d09b50fc62a483f089f3143c27c44df8a1e137a288c52f0a591376297851a88f714bc26e43f18a660fc21b3c51106cd114e28a8366889f144c1b3411188f6044201ec4530079112e225803c8877113c01e40078876001a21bc437000d10f621e80068d370c4c34d46b58402089a2a6c3b9082514c622e845188a200f2277c097096f001c35a8458885f10bc00344b5896a15242a743dd87ba0f8c1e381db0cb112ce26484b683631534259405d80ba06c2219c54d0a6108a60a4822884b3031c003843308dd095e12c804304ad125e32185368923125c292847888db151c2368491018e00140c944a58a8614e42648549094a13bc3858210868b0d1c1a2865888eb11d401e471b878a0e4238cc03d01ea11d6225854508e90976020803f04b90c1614c83048e2f05240a886cb0b51114629284508e2b07e4364471385a20b7a0aec233046202740ae406184aa094c022402b80560182388c2d105e90cf6044833b06010b5e16b833d05e1133e29a84ce89d30ecc20342bb89d20aea231c0790166118c108470f83f6090c108468d85920aa229dc235046606e43464441858e0ff4220853a8c4b0c941da802d0569098610082610c4a1a72386c08d01161862385c3ef05bd1c2619d83068e0f0c3c201469d811e089a0f2c1ed03ca01120efc1df0c1b183401e44658a7a1192235c1fb09e5111e223846a894f0c64201444d889a00f2224c4a7089212f4132448b8d3a122a221c4430915188629b83fa8017002c0358621046a06e411941b5816602b401181b48e0b05c434fc69f09151c0e11a806b0439122629e84888e030b041b846ff87260db230fc41b0c3d186e0bc82670c36122237ec2c701e20aac13386fb8c36136a233c02702f202cc245852f08cd1be62008387071a106c35f46f781420c0a37ac0f101591bce0ec82628de30eb420046ef8396098a376c31708051bae13f82e28dd30eac1ff46e7804e02ca372c32308051b8e127841f08211b8605082328dbf046c10946dd87320db236dc0a3046918be31786b68db3057c36646c783f6139e36383fc887304940bc4431848a098a184c2bb0872139a0dac20101160234003842f0862113401e814f04490666142830905cd045e0da811703311b5601383fd0daa02ba36bc3fd015a1b562a084698a1e11a2369c24703f618c22a5c3990a951b4609f836c8d9f0b1c15446cd814208d2365c299072e0e32364c15104491b1e30882108d8b05440b8462783f2092431346c382a205d2214c3a508521002279c3f90c22083a22bc079042d10b62a684f280fb001c03e842d0a8a115a360c3970cf51afe0dd83d48d7b0274022454b825e0db20fac54b0a9a126a0f3c1e7008907a60fa81e900891aee1e486b98682106235bc1fb0486083a35ac547085d041614f83a305350406080803f02091ace025804904cd1ac606d834a85e70b4417946af80f208441f782e089c7138c15d46ad848e1672355c341082d1aa61d883fe8d4f0ed433946a5830e044c0c446a383f6084a0aec15d0089061609781848263094409882208d4304c433b469f87ee1a76221853e8d370a641814699826e19da34bc41b08011a5618d84048d27107c2004691883e100a347c1f9044906c60d8868d81ae0112345c41d0ba91a260ad82348d0f04b410d4685849a086a220c35f0882142a316c2d105c1131e31684c68d071164340c54708d919fe03f821c8cfb183c25f467b85120dba33cc547092119de128821a880f106c2034673864219ca33ac13d0b6519ce20e84068ce30c9418e85f08cdf0a241b5466d849a19ae09e821a8cd30ebc1b546678b62107c2df4665864a0c542fc44818a4a1202331c39507fd198632185088cbf0dc432ec2bf0821196e311848488c3129c2a684608cb300f415d844d0a8e138a32bc3a507fd19561ca84008c4f189c1314653898a1436287850c8ca30c7c20245298c8614a2327c0810439193613386338c66152a31dc4c70c76105a28cc53d0a31192e126821c8963111c25846498272191e1d6836c8c8b103c10e46438a9a152a320c1d904cd18fe20a85190a7a154231ec53d0a7518ee22385568c731544255c53d095518de2a884f58a7a13d231ac0f104cd18ce2a684bc893b111c2524463893a152423145318a620fc222ac4d7087f00f421f84548c63048c107462f894a18b61fd84470a8518ae13f82e089e301bc10e444581e209920cfc44509e104560d1819f022a0662314c31f0805145e2a685168c4f0894312c4bd0c4715342534621801a059c03582348c3f0ecc200461d87f6099429d861b8a7a130230cc007007a10bc2a3844c886b001c219c4350865185e0fc82108c2b111c26346138a9213ba272c007057610cc29a84e4893f110424f46118a72183e2a4849c8c1b112c2a28494873b0e740af818686ff05441bf83ed0449182e14482e68c130914303c1d304c5) (q (ReplayFast.packedGroup 6 0xa1c1cb836a837b06f41ea40e981d215e20ffc4bd0c861aaa074c0e90ab2098429e82ad08ae0e3c20081ff024609a20ffc1fb03fe128c2508469088601e41d283ab0b9617940138175015e1a2e0a480890469115e2ac82ad0a7a0e3c200839508ae073c345445788020e5422b81230d1716a40fd81ff0d9e126a22bc401072a0eac0fd81ff093612843218443031a124c2f1438f8dc615d2156c68b071e0ab21e9c70d0e1d0ab629e82ac859f128401383d2855b0ab40e0841104820db408d84570c1e12fc167472987d21c9e15e836a859f09942548581059e0fa2156c079055914f603c841f083a106c29e85d90bfa1c96387824301e21c3633e82648a7b1a2c29e46f387c20d54209468b80f207641564641852a0bc2156c70f04861a2a130c2ad04c210041c7c3a50b0109a61d285aa84c30ab4074857104d209821b0c24d0ae909a62ac81d90ae609a420882410c821bcc25e84c10c86122438685b906c20c842d9829b004e05dc0a486790b7610541e28395071d0d861b0833b082d1c3637984bd0c8609a437cc6ab0b6d1bce12086f28c8309a4208824103b2098c25e84c10c861194244870d004e100420181d90cf21be419086408e1b05e40bb811b0292087c11a806f011202ba37cc329073e17d435585fa89b708c411a80dd014b01ac0524269882209040ec8403061e0c4c25482690afa19e426d86418caa178a156c41b055a1602283c233046a06e40898166855b0ab429e448d826a051c00680a309190ab62ac82ad0a0d123611982350372059a156c48d083a0e543208395080a1be4156836a8c830ca4202448d891a1c342a286408a0f076428384bd0c86124c2bf470d83b2107428384bd09b61ba632184930bf519060ec85e307921054319850689b7131428684c109b611943864507883a099c254c0f10af912361ca84a90aee1ba41ca81d9083610740138179091a110c24484df098614ac28382c70b7219040a186768e171aac2e346bf870e1afc1c646eb874a100231bc4130c6e0bc234dc1d9072a1a6c374c11b06d91a6e121869a8d9f190c24942bb86620aea34dc6b70d17183c25f82628cf3098c2a3c6330925151618983ab080914be1e384e28a1f0e5437c447b88f61444283c3e1078a0dac1c3827f05220a92254c313073e1012249c3c90829118e18986e881d303a42c143d3888605e20c9c03d08a2124c23881930737031c11f41f5882e0dc41a986ea81df008c07780b2831b009c0bc40e9831a15642a380e903ea15e410086e303fe126c31181b10c861b243478417082a05241e2839b07a61c2c2d443d38d1e053c35a808d011608043648247046e08e40c883d30a1e0cb423880c68737080437181ff0936190c20b86230d1e052c35a808d082a1a74250844303621c8c1e38411048208dc11c832d07360d2428185050cf211440c981cd0046048c0bc439b882e080411c832d0d6a0234045856f018e14bc238801f08a203bc23141ff8422090420841f581d2174403c82010822090410881ff0936022404786230ba61b242eb840108060e6c34d830f0bb2173c0fa85d481d3080420f8545083617442ec872303ea173c074869d0d921ad42e985070bad03a603c84a909561a2c30786130aa203a40778213082e113408f812706a610bc230c2d505bd07d6100872300f2009c230808d011e1b3c364868f0bae05241ca836d0712046c1e2821303ea1052367c027095a12ac345847b0aa203bc367841507921152345c4ad095e12ac23d84690a1a15443458417082a173c1a083c50792174c2eb8299073e0e1a391c14f0796089431c8414831b160c391818c8c6310c425f860f0c611c8e12181f90ab21c8c2bc821180f20842391c49b0c1e188c25f869d0d920994131857b0afe03c40ec857d0b020c3c28d472186260ffa37ec02703b21bf2293c415047e06ac1de803d0a4e0f4a38fc3bd05ff001c2498192831b0bfc0c6471d88360e6c200470d81e21a2a385c5ab07360e22345c027058e1b9c15582db06bd190621885a70b5603c43204431839610c20c6c22303191526100868b0d690bfe17f85830ab208042a4841d083615c42be858104a203c40ec8267097a130410e862308ca01bc34e86e70af61a4618985768a9315c4128841085ff160c2ac82010ae20944208841d083615f42c080f103b2099c25e84c10c46190c26d869d0d921ad420b857b0afe022419d869b05fe15242bb468b8a6a08922a4c2910a27009c367418d8ada15bc2b985130ab215e40c685470b0514d60a785348a8f14f42b882618aea0934208418d8b06072c296818d06420c4c2be857b01e209820c6c1cb0a5a15dc100802704c612f426086230362190c232869d0af60c3c2be80f1031a02c40398077011a14be10082370472105c0c7832d04b1144e289852e8a8b107c345453d883e15d229ac14b0e1914be297858288c302bc23086b48a670a04171452f8d2215d222ac455052d144e2b985130a5b09142b745138a5a15bc2c185590ada072c1008263097a188c34e86c90af6144c2bf452d8ade160c2ac856d0aee072c1008245004e098c25e84c10c461224364857f02f2149608d8523872a0db2290c18f046d063613284bd0982188c0d88465015a02cc00f8027004616840c682010e1a052c112451b88360e6c1ff4515807e07da289c6b50a0f) (ReplayFast.packedGroup 6 0x5be05880b3011201bc11a821f0292046c0b74165871a0e1c0dd8164871f0eac339437989f212ba1bac52907c10d5e0a1856e8693080435586390d390cce10086c90c72124a198c49707f10cae24b84168613033406a835a85c30b841324171835a06a40b842e1819608e213ec201011a089a13cc3eb070109a61e7841484b30e5c1b64003800615b20abc49302ad092e13e838f04f1007e00f8438847b05e40838176838f05640bb4003800615e20c9c5d101d303a42d1412583b2090c13140e9898e10c2001c559000603a41fc8543093a04942088241032615c2092c3f90a8618540928410832707ec108400f839e07642cf400380061562002c171001e05da001c0e9000600141fc85430c2a13c4092c02308620d82088c1a9082903e6198835a800b000c00280e8804709442b7400587f214dc2a185390c861854223861301f2001420b841506f2096401180ef079e04441a484e30a05044616882df0612140419940ef84b2112c22884fb0a0a0d24168833305bd008e1bc864301f2188c078823d0166007c2a4400587f2150c223800501de04441fc8543088e008c0598051009e02bc07780390a72184c29b864301f214fc288848f07c605dc1f0817907720f24083812507de080410482e102b20054217847e824b041c32186230326071c27e842f024a0f0a0e3c47f0a060cac0ac4193820e0b54045843302b2113c23f4005838e0014088c1110baa10842ec4111884a108c2fe400587f214e430985370c86150c22380f90362188c13481110dce02b4059801f0a92001420a86ab03560f3c0c9823f040e0824272419384d20476034809908b21a040634005889a0f04321843b09a6114422e842d000a0264168834105e210cc2098375052904461fc85390c2609a429b86430a86111c07c81b10222105c20a835307a20f3c16f83ef05aa149c063830908e104461fc85390c2609a429b86430a86111c07c842d089a10ec269811107de0804103820905be0b8421783530502138c0c98413079a1902088c3f90a6e190c2a1844701f2114422e844d0d02112c25c84950a72184c13481b10c46082c12583eb05a20b54063835701321b54057801f085e0eec2e785d3023a123c1ee81110292053436585d687bb063c08681e302e10eee211858086af1b24293424b84d2190c16f843306a6138c1dd8412838f0fe429c86130a6e190c2a1844701f2188c39781c706ae1b5c37380b3003e152412543c1840e0824217424b88a2117422584cb000a092c04c435787f214dc3218543088e03e4397873286571a7420b82590691071e1fc85370c861cbc29c86130a86111c07c81c70166007c373844b0996188c2a4872b04970a0c31641c787f214e430982690a86111c29b864301f21cbc2268681089612e429f85110362082c0e383ef05aa0f04063824b0471071e13482df06ae0d4c1ee854d09c5064e2258451099611741418001003e02640574037838e098a001c0e9006e000c03c857080070fe429c86130a86127422385370c8603e4001802301de02bc05980ed0326022c20b8259065616c421285b88657188c0fd8213023e049c34e842f0a060d220c9c5c1084a1722001c3f90a6e190c2a1844701f214e430986150362188c001832b0862105c20a82010d6a1b2411282590116053c0a58193089a0f1c34080c70a4d03e639a84530159000e1fc8543088e14dc321853f0a2214e4309849d0362188c07c85af0b62080435a85490846105c20a82250116000c2de8259078e053c0c983c1089903e6321862303f6084c08f81270a9203e42e084230b961cbc39886e70e5900de07483f90a86127401b81f50ae10cae1fc85430c2a0de429b8643082e111c1bb832a86f3075c076826686ef039c06a80ac86570fe429c86130a6e190c20b82590a8612740fa8415088e185411e85b9084216f439782b9878e196212cc2d306560b7a11ec64301e21aac37a86e70166099c00f81c70a5d0016002872c83eb01e4387403781d200dc2b8411d840e0474084824b047900de11183f90a82137c29c86130a861274223848f0a6e01e40fd8213023e049c0fa80f9007200dc01180af0166013c028836708660b7c12c82a902ee0de40ac847f099a113c15c833286cf0b4416a84b7013109661fc85390c26150c24785370c8610cc16f82e10506132c26784ff06660ae4195836708260ddc0bb40f98c8606c407c86e7015a114c396872f082e10541e88527065a0962229c0d5082d03e6321873501f21ccc23b8479086a105416a83d1079e114c2194735819e105a399c47501f107d61fc8543088e01e429b81fb093a084c093811f0c8614e430981b107be09a407781f50dce02b4396872f082a0f44293825980d209620fac07907f2150c29b864303f61274109811b0a72184c0fa473184d2113421782d505be0d4c27183c708251cae05680b301de007c297c44d08a2132422e872b01310f7e1a184168783073c1ef83c109c50f7e29783de8e5f0f2c20a472d889a1324217872b85aa0a0c17040e981d215b2392c3c507111c6e20a81490e3512061008265097a188c0d886430d6a089411b82390926105c20a808b011a06b4086832d018e055c24084708e1b01e41e9c24307a514f620d86ea88af01e4392438f84aa07a2074c0e90b050ab61e4841284d30b4c19882de84c3))) (q (q (ReplayFast.packedGroup 6 0x190c01c81590b9d00e60d283750baa00e42c585b105b20fe42a084df0a86123c24e85370c860fcc1b982a1064e0bbc0fd83df09ce083c03a807b023e1cfc21e80f509ae1d3421d403986ea06942ea83f90a6e190c01c85d1061a043a01cc375034a17541fc85370c8600e40acc315021f1aac2e94039834a162c01c82d906ea17541fc85410a1a137c1f983270b9e02840ac810f05921a341ae82910e1105660d285d506ea0fe429b864307bd043e0d285d506ea162c2e785b107f214e416c83f3064e0bbc01c86130a86123c29b864306e603d421d844d007a11543408499021e046c106873f06e20b54315410f87f2150c24e86d303f6150426f821300ea01ec21a810f0e0a078c163844105b60a92087c3f90a6e06c4086810f08660b4c1cd40f58e5e176420a81710dfd00e61ba85d507f214e43098537085a0dcc11180a700720a8418a85d30682142c1798295019a134426b84c908be149c04a862d00020a0a01cc2d90baa0fe42a084df0a86123c1f9837304460c9c2e782ef01ea00e402780250d1a08f40ac817681eb17542e783f905b20fcc19382ef0a82137c29b864306e60f7c07a847708f2134c22882970e5e105c2ec83550e5a0bc20d2c375034a1e062dc824307f2150c30a8593006e14dc0d880a703f61d7c3bec2e109ab098c027847482b3056414b84d50905142e1a0850a834b0dd42b883f90a6e150c0d886430c2a12740d282430efa0c343bfc6ab0af5069612181a50ad91df63be858e892f0ff424b85b68efb07ec3af86b70e1e08e413181270ee506960fd875f0d6e1c3c131812703491dee12182450b351de614082dc8d63090c2c3412d813602dc096821e8cfb00fc06b80bb003200c22a7c07f09f7020c006443f80fe020c05b86b087e30a6c398437586ea160a1dfc1250cfa1ada1bac7450a1d0d661ca86be819716442c782d10682163438e8597058e0dd40fd82430d56155c2a7855509660fc4286823704720efc1818359019603cc21f410b85a207ec12186ab0aae153c30a849d09660fc401b875f0e1e083c170810b01e601d427d477782461dda0d2c07503491dde35b867d08611ac6339800c8277028c03686b10dc904b6096813b00191dd614682f08ee7019c0d2422f82be08ba154c45505511dc61a583068edf01bc05d476d81fa03ec022476b80ce01f21cec1e7073906160ad818482070104081405d8052005c05f805d003605fa1d0c40507420ed414e4335866a1da614682e687170524148838a8713090c2e94181823607040c04105872204141c44767848615d23b2c2430ba11d8e08d86b68ec309fc155451981e21464132475b8eb60a5a36fc49d0dbd1d7e12182648ca30e843284707883a1c1a1eec3dd04cd1d761248606834b03ac0d2475b887a135a3acc3310d551b3e1fe86cf0a6d1d5e22f82ba8a571544295475583b219e21eec3dd07c11d4e0a8822a8ea30fdc29b86230e9f080411243cd849a086c1e6821c86430524382430f86420c3c14d46c58cb61b121eac6230c8612ec19e8416836706cc1ea46f380ea10ba295c4c10a561bcc133474d852e1a323a5c5bd03b2161a3a4c59303b217f23a1c5d50bb2173c27285d68b2b164c2c685910e8616523a3c5bd092616ea385c70b0b911d1618b832505351a36012868c8e8713942cb460b8636182a245c3fd0916063224bc4970d5505c608d81708e83114422e8098836f03741188119036e096a39fc127023e10d223ac47501ed1c962a88416891b0524392400b827a1232004c00900151cf61268452887f10fc15d473b810604ec10f444988921a3a39cc5b309ca16da39bc29307d310b428b83e905e91cce0af873187320e32396c27f05491cae1d686928deb0d0418144e587921392372c0a3060d1b5e16480f306bd037611a80dd04611b5607083068d970f4420a438b878a0e2a35ec41b0bdd1ae620d85fc8d5f17440e985a28d2b107c20d85d8834b03cc11b8109034a1862339c1610469197601880c0802f02f400b80c08cb30e1414e45018742057c1c4815f0a02106c0de82308c6f057c1d0838889cb0a4c1a084e507d618da195c32b07ed16262ce81230b11194e0fc84f285e30e4c1b5427984f20bc2320c1f9041d18e618582e88c6718cc222454d829e052c30c435b882e19841ad407380e601dc217416b83f2185424e84b102d6098a2a4c3ad080905ae112816b041d14be1ca8404884f109c32b4529876a1a5215cc3cb0571149e03280948a3f0a4c1544301860208d40dc80e104b50c0e163835c81bf0c0c06f81f287b70f6c20a451d8956154435545198ca60d721bac3cb03920dd420c450b85a20bc2282c1390a450fa61f5837c87af0e941b582bd07d20f940d983d68a0718cc31a45018742100227fc65304cd13ee03d861889cb0df428c85510d71133e18c83fe894f107425344cd891e0632265c3a5083a1002261c41d0dc912e61d5836a896f03c40ec80270166125623284c104cd0de6149837888a719741b5444f843a103c201443983b2063217ec30b05fa0c0c06fc0df0695104e1d4836c87db03ac13243dd8a22130a0f9c30b05f9079e0f981e6879f183c30986ae879b006c04343c180c208c411981630d790eee1018205085d0de61dd83ed07d61b241bc82f0877705441c0851f0a3a12c427c86c907de0bc21dcc4650a15) (ReplayFast.packedGroup 6 0x15f20bec3a508a502fe2ba856d007205f43a28325062e15cc2bd857706820de405f857e82fb160c1fc85430c2a05f40c482410dde008a0c4c3f90a8618540be8431025a15ba0bec1890b0505962e987590bb502fe1ca80be82b7092431840f58a82143436b8309089a10ec05a845b0002025a06bc35d0b9903463a7848d082901460288474817f05941c681130a4502d629c86130a6e188c21783bb05aa089c03282de80bf051c02ec135001900161fc8543091e14dc32185170c460544364875306fe081420b83d10686025c22c845d077611440eb800480af0214068403980ae00e402e813d043e02d411a817d06d900e601c805700ba017c09e821f010600340ad81b680bf01fc04d80be80bb00e402b85490afa015c01c805f0bb6035c02e80f481af015c07a80390dee035c14e405f80be160c01c805700ba0e720c2c3f70a6e190c35581e680bb057c05086db045e1a2402e800c80bf015c01c825b01ae0a7c01683af030a0adc15a828b001a026c060805f0a75035e01c802d0142030406b86e084b700e414e86f704b61d642c1425b86ea17e20f3c35d0bf1058e0f385a880af015c2be412d8d4219dc10e801b020701fc0064057820600e402b812d010a113c174412d820600e420283ab020600e4297829d0dee15ec355855509f203e60b185788197090412283570435015e081803900ae14bc01c8403083610141d5829d0e861bdc2e940578ada00e4081805701f214bc2b886290836032c35585570c2a04942c0410b825a15fa065c629083617d42fb83890ea9015e0818039080a015c2c3825b073e042c065425b8806106c202825b0756165212dc4050dee0eac14e40578072040c29780568217028437b86590469015e02b825b0b7617b408585f484b7100c20d840504b616f41d5873884b7090c3aa86bd021617da02bc4030836101405080570dee01bc14e82b1018203941e9874b0c9a1d1a0f3c5a50b4213942d541e3810a06f619c82e8834b0f1420c418982e20fe20bfc3970cdd05c62a1849d0ae21c3c1aa86b68207029c081810f8b2617542ff8171021e16e403f8083001a0fdc2a18615034905c62c980a7021e16e40f183f6821f0fdc29b8543036218540de41038b0600e40c380f981420c0411940b98862169202bc0a1017e02f402b853a816f0ce42bc4095867e03e201cc095020602dc01c85fb01720c5c2f983250bc20a4c1d686970bfa0f2411a81490c7e0e0a05cc3170be60c942f08293063e17ac044809b013a02e438884f709ea13742888551075a043c0e081e70bfa0f241be83e106ca0b2c36583450559040e04a80b7007215fc192828302060ecc096c57709ca1602087c6a5031204fc00641038aee139408740d781ae040c12d410f8d2e160204ac0b7012a04b404a80b7021e01fc04186890019043e05b809501a304f410f4095812a17542ff80390bf602dc2dc83f90a6e10b406880890142027405c85f3021e0c742f582f3068e17541fc85430c2a14dc32180a704861d7c36584d482770994131804f038a11d2087c5f30baa17fc2dc83f90a86127429b8517085a178414982f507d20fac1e483810bfa05240f3876302fd03462ff83f90a861274068810f0bfe0fe42a18615027600b416d413b8bfe0fe42a1849d0a6e06c419382d9014e07ec12186b704721c3c11b810902e103461fc8543093a185418a829d01a2043e037870e81a31a2409d800d00520b6a04ac095016e04b40878582812b00e404a80d106760d042e980a1062a0a7418340d1812a0cac2ed4095852e0e6c2df85f1061a0b2401c86030ce2179c14983410446029c35581fb0486155c2aa84b309f208e417b82d700d20344063868301290e6e1cd80a1073b0cac1a0837487370a5c1cd8315063a1d642f4439b86560d0419d8039053a0c1c1bac5b706bb07ec12184e709e60fe41aac011048607ec29b85430362185411c875f0ee6098a16dc0bb01ca1d7a14bc2970b060c540c3429785b200e419380a10b060a741fa85370c860a5a169c6950dd502de2ba80b70af9069635081a4816f15b401c82d3016d058e0b1850a85070c5c2bd40b7850600e42c183f90a6e190c35580b70af60fe42a18615014208d411981b902ce044c131821b0396008a05bc241043a086c05b8506850700e414182db0bb60c5c19285d30a7a1d0a16dc28300720b6c2dc85ff0bf6090c29e82f18bfa1d2433c42db850600e42c182d3862e0c942bb857b0afe139429e8580859317e418f85e8852f1c2420b429584c609940eb8474850715d43c082830142061a141c10f0f0101260248474837b07ec121875f006e1df2087c10f030f061c1fe41638afe0a4c2bb41598c2a10c2087c235007208cc0dc8315053a1b5412d40398072057c11a823101ba028405c839d037a041201cc37507ea14dc32181630baa00e40ac810e82c70dd40b1859307ee00e421f81e38a8618540f14141828200320f1c21d04a2069621885a682c70dd41fb8163030f14dc321877e82c700e40acc0a1046a058c3398315014208cc12d854f0cfa087a01cc37502b2175401c86d901e905662be83750072056436c849682b30dd401c824307f2150c30a815902be1b641f8417180221daa0acc15f005a0e8c0c381c104c500e61ba81a50baa00e42e8830d01eb1d642e9403986ea06942ea83f90a6e)) (q (ReplayFast.packedGroup 6 0x74c33c40058afa001400380130121001e00985b10026001c00280390ba6015c18f865109d20e8401d874280af004c0b28039800e0014186802d0072004c2e085db03f202e4003830d0379004e009800700ae0012009c571000e0014009831f074200b401d831f09d2194401ec10b0af500ee1428624805b0e8406f40138ece004c2c181f907f2139c29b85430c46185424e868f09760fb413282630c82019407981a7020e004430c40138072035a003c005000e152418b83250e8a15ec3bf855509f2143c07c40078af215d400381b700d2160c002803b04a20904105861d007a039404480c1030e00b40094069836e001c03e85bf0eb208042db83f70a6e188c034822680fb160c0c281b707ee14dc00383d480a703cc133805306bd001e2bc8007000a01f42d8809186c200ea042c5bf04a200ea03ec07d000a1a64003857080fb01f40c3858280fb06dc00383150026160a01dc73b0d0e00a6081821c80270bbc00280a7007a01f4009832f0076090430e83530655004e1fb85370c86188c2a0850d0a72184c1848091010a08941f78203040a0b7416f8013005102462a0850d0a86185407986d704ce07442d0408581220b7c042825a8123019404b808588ba11440d6841480fb0fdc29b85430c2a06c417780a7027a19d42cd8201048a098c11b832b0c3a07140c7835301e900f61fb85370c461ad2003c0070ba20d742f840078aea160c0c2858305de06dc0038005014e0fdc29b86230d1e12ec2a18615033607e40b48139007a041c03e84e707da01ec03a8097025611f422e407d8a82143429c86130482083401d832f02b60c241718097002a02d422c403d8a6e188c34784bb0a8214342a1849d0c2a190c0fc81690c82084c120807b00ea00ec1978309012e116422e86f302a611440798267007a0d7a01dc36d08220ea42154007836e07e405380070ba217c42d1824907ee139c29b85430c46127425d864100ca0484094807c800f06dc00280bf000e00ec19385d30bb60fe429b842d0a160ebc1a086430c461a3c20c81d706f6175a01dc5db07f214dc31181f909760bbc2ed83f90a86127429b8643014e091c273820f00f601d40908029886e11741ef8096800f001c193808507ee19941a0828b012602440758623085a190c01d868f0a1610641d1802881d7092424d84bd0c2e1904131807b024207440e2861880770d04311842d0c86075c347850b083200a61bd8602800f0bbc1248169014e00a407586050eba074c25e84bf0c4e188c321860f0976185c320807b00ea048400384370906117404b803b02ad03ae12483f701d6150c0a0810e80530bbc12480a7075200a408783f70c061bfc2a586d1001a046c03186410936127c31184c109761a3c1f68263012e07440d38530821f14dc2a186230c2a127434782630c8205240c04029849200a4320811b082500a61d482ef0492029c24d849f024e188c260802909761a3c1f6826302aa074421d836d08b6043a0a0c61507321d7430040eb849207e41fb861d09ce14dc07580f300ea188c25d868f012e055429841278492126c24f8623098212ec34783ed04c605240aa81c103a210ec0c1845b027e043e097809700c6003205fc59f06ba16b2042c2490a8618541f685370c86098c13281c503a210ec226808506a6105a042c543093a129403d86f303fa04841074005810a00142c980390b9202fc087852f066617ea087c5fd0d72195a042c005014e043a034c33d06550016002812700d202fc0a085d302b216c4297808505d6087c1448369080e1d0a0acc141024e01a401c8005017e174c2c585c102b2146c0de806f0ece1aac2ab849d042e046c11741598ba60d042eb8151052e1c542ec8695095a12bc26e84f902b21aa42e74159852609e20a0c0690b1600e405f8005024e079c2d885c1028201bc3b383d50936085c08d81308283001409383390c7104c6291836d0bae0e9419985d8824f001403480bf024e078c2d84127800a01a405f85db007217040fc81bd017301bc3b384e680d315b40b58171000a02fc01c80690ae602e42b8808504a204c410c864f028102e605c81270d56155c0ac856e824f14bc2fa40b98402054436481270c460d0425e80b8845f1b0414d835882d705c400280bf02d6079e04284030c8a18e20b5c57100d300e405f81710ae6079c2bf851b0ece16040b580690aae10520f3c1e7045e16020b8c583000a02fc1fb81e302e10a66148868c852f0f2435d85570aa612c426e837e8517147425d41d78c4610b432181d6800b00142b642838572105212dc2d105aa025a0adc07508c1001600280bf036e100c20d85810666056a117c41b0cad056e297857e824f08bc3a74069848607e40ad8125077e1c8c1e384bd023e049c31181b10d6a08e411b806905fd079e0ec8715079212ac29541d78d1e142c1c5841882fb106c0be4005800a15d201ec053007a0f6c24c81e0800b160c0c380bf036e15b42bc858307ee14dc31180a705de00142bf825b06760d0c0f3857703ae1d3a12dc32b0b0508be2558724845705443a741e78c86188c14c83050112079a0ebc54109be150c30a814f029608ac1a9835104ce075c0b682a8845714dc31185410a1a14e430986d701ea113411383bb07de1de20f3c71b045506de01c8572809b01341af418983b213fc18140bf817e) (ReplayFast.packedGroup 6 0x2642f440698132163a023c38f002900b61038520802b160c00a804700d21c1c016406980d2005401c80950c3e0a6c042808b0486024c0388097019e07ec2e4869d0c4612ac25e85510eba124c2d385050bf5025e12185f30b8e02b4078844902921cc2049c24305361ccc05680970c92024a056c5f30bea151c22240978eba12f426286430a1a1ba407883410d760c0c2f14095802a0eb4023841d099d022e2d985b901e21be433080ac80e3170c2d985df012e1782034c0150116011e04c8578802b0054023809900d2163a023c015008e01a6034830b012901a6185833480a3026406840478a7a00e400a870700a201a42f785eb03b20b1c02380f107ba0a441e483590bd901a6011858080a3177401185e4802b00e400a85910132163c028817d048203ac06b4051802a02642c784a70b2603c4038401584be014404c806901a200543ba841b07ad005604280150b66177c2f081ff024902162de85f70bfa090c06940158166090c09280150eaa12f4260864309121aac04285fa80d3014426584a701320a6c12f85b5016a0d643b280de80a314f403480b10b02014406585de80a301a402840b1816202fa075c319084d037e3aa85ec80e316442c983410b1a0a6c2cb859506060e541c385090c86069200ac1d9004e17cc07882c7008e1bf425b861b07ba0054038811f07921d6a06bc59301a718cc35540d1807616d2067c2c706821462065c1d9094e1784064c5030d55014601384a90192099c02884bd0982190c232848902de1c2c047857a819307642c040c7813217aa058c0b50132163c2f480b10bd502fe04c85dc816b02642f740b38b6e16e4058c34101e20622056c5b70dea16e204ac52f053a0bf2049c1630b4d022e1d68405027a087c172836e810b149421c4051892a02c2023c1d90a261bec31a401d803a003201cc0470b050086010803880930c8c00240478ab2097c022c4c30009008e011804503ea1c34121809303f6126c07381b10c8608dc11c872f082a105c1968053078e11b2011c571017e0fe402385430c2a01bc10e82410c0e008a023c04507f2150c30a80b50a6e190c29c8613088e001c1a780b2808b022c04c8007069e011412f85590b060fe42b685370c12190c20b856f0e5e0254120807f026e19fc34384fb043101160428007069e097c0ec825701960ccc05f83f70a6e150c2a0853f0c46190c0638615091e137c288826304ce039439a805108ea0124056804702f205dc08d81490ab20114092811b0b7609641b887610b6501fe3b38570808b09042b786b5082e022419d822100fe020c00680c90232038c0ca8044819702142b940ad80a2012405683e2818f190c39740c181a6105a042c0850117130431e809907f2160a042c0850486001c1a780c1010b15640458099010a031c2df83d907ee14dc32184150e8e0f140af86cd020902160458559000e0d3c04c826303a6021419882630392025420b4085810a16b2045c0bf098e022a060c26304ca07740e48475012a07ec20b84b505c1022e2ac80c104c6099c06386b10862001c06080bf04460d3c1fb85370a8614fc321848f0a22124c39784150e6a0f1c028804907c6022c23f84fd0785031e120812d0a5903060ec856c817f02642c1409584ca098c02780948173108c39e402d861600b2059c41706ee02ca05ac0ed03ba099a059c415082e0f2c07740ad833a05e201bc5370a86190c30a8037082d026604c8007083a1bc2029c0e700a502662b6800700d3026426580688133107402b4069883a01a42c087550afd015e120805680d301a43314095819e11d2045c23d038d01a61878358806f00dc13280cf0529015e19b841080a703b4226404d8c46190c068400784be0b642be80b500ae0014029810100d2008c12080f104ca12f426286230362190c28683df0efe105404a80070ae6080435a874f011608dc11c81ad021a0644063846f08e211cc21a8451057601dc026400784820994260848908ca008c04c861f0a021604003857e8133008c2b68003039605bc20780270d22100a034c05300ae0904078861d0b05014e02b80b500a603c41228265097a12fc26084c50362190c30984650a1a0f7c355809500d2088c10e806f015a047411c823b07de08240c882df0eae0262034c0f1048a0994262850d012a12f4321841507be06c4311857304021ad43a78237047206b40c884f10116031c238847308a20aec026405380ae02d4029832f017e0014080800280a703c403484f1009a1acc05c8052809b130426284650a1a013405940bf8d3215ba034c0f100d2032c222406986b60d0c262850d09e201a205cc3b9016501a61af8095097a12fc26086430c26119405982e3054601a405c407d822201f205cc2cd09da13ac2718269089502d601d857081230fe42a1849d0d4500ee01d857480d310540348416807700ec00280910ac617ac07880b50d7a17bc3af84bd0c8610541e283a50e4e0f9205ac0910bd600142b180f100761d943af84bd0c86124c20a85ed078a02d42c784810c6e171205ac5eb01e21d7c25e864309261a6c2f64097811e0a2a048c0910af9024e0fa849f09821d72048c45700ad01f630681e080d30d0c15c4057800a156201dc005007615ac2ff84570be100ee002835d0ace17ac1fc8543093a07d201cc0250a99004e36286c8800f)))) (q (q (ReplayFast.packedGroup 6 0xc62ba8241049e15642b78581079e048c0e78487031900b6002858280570014015872b0b0500ae00280190055005e0028019002e008c336802b8c8e176a011c6670de216fa00bc0170ae21a1400280190bb6162c09885c0802f001400c85710d0a176c10d80170816020200bc01b0436087c126800906e201141478086800b013c2b8802304be006c1f980050482015c380837106da09fc14382bf0822040400b82470b56168416383f50a6e150429f864309be143428883df0e5e0a94155802b010a0f240b4804b07c100ae0528585004e009422a87190de9005e1f981a3034207ac0f281ed04e609b40d9818b022e0214001809503f60a6c1fb809f0a6e005c0d8806901c6031411f401180560182002c6c703f60dc414782bd0e02008c00d800500de00b40158061007d00160238371051e0a1c1b68023003600442058005005b0fe43088058800b01bc15e83f30062001413582710eda0fdc29b802d0ae60324118808503760f9a018c06f057e0af41f98031007f15cc0168620806300fc04e80a101360d340068109021e030c0298031023201040cb4053816608b404281e904f500fe1198235017a095432c80e7069a043c084402d8362188c35a874f011208e411b8149018a062c08c806d00190046037804706da0dc414782bf050e008c00d83f30822015c080808507ee14dc2a186230362190c24e820f0022014c01f80770006029c064858900b601cc35a802d0d56019203bc64304de01643b680c90b1210541e280f6807f00fc00280598af208442ac403f800600fc13a825d0d5601642c886d30b49016636680b501cd014e139826d0366000c0298059018602ec087808905f61b8404a82290b11014e01881f7018602ec0d7810f05f60252021c0430a29011e1b68371051e0afc14387010046006c1f98077049e10440d181a103d607940f682730366045c04280310006025414d81fb013e1dbc27340238aea008c00d804f07ee14dc2a181b10c861274023805180fe001a023c5b50b1e07ec3b286b70e1e1ddc029402380a2104c00d804f004617bc36780de8047001c0118046809f013c00d821b0cee090412681210b1e174420980df0bde03ec33c412184360934120804f0036001c2c580518826037c36785d8809f006c10d8677049a064c120800706c1006e146837106720a3400d82ed00a2013c2b8411f839e122a00dc01b06720bb2081c6cf0b79013e146836b009e0ce4176806f0b0607ec1fa8371016f1b7c2a1404f816e0a841d2804f015902de081858305b20a3405b4103875615da027c103051a0ce4027803c82070ce40818768816f0dc408d80b707ee150c24e857905da01bc35140f581ea0872077c0ef049500062d28001029e019c38b80370b41047608384108223107c04040fd848a001a015c0fd00550016020800481f3108c07c410f869e0c9a086c34f0651042e1a7834a82130d8c2be4107866e15f2082c3230af9040e18c857c820310942be40f9884203e207fc6930802107407c40fb8d5e17ba07cc575003215d41ae857c81ef06c43118201044a08dc0a4818b037d03d600483cc81df03bc07d81e881e705443a840f184ea103c13d406180c20572077c24b04ee094c3b640ed848e194a075c2870971020e0418028805707bc01540e78dee0284188877081bf1b742bf404d809a15fa06bc7330afd00f61b9803c81a70d642bf40d186e61d1a067c6bf0afd032e1b983d681930f042bf400b86e6002a063c2610afd0306291857e817f11ec2bf400986e6002205ac3850afd02ce0b0857e8163057c2bf40ad872a15fa052c3990afd02661cb857e812f0dcc0b34095872215fa049c3730539022e1c9857e810b0dcc1db40818caa15fa017c0270d85001e003802e8097012c0ef407d850e19a203bc24f00ad019603284ee80cf11540a88740802f005c32e405380a6004411b8239082a0ef4084806705fd01ce02980110d6a1d3c11b841500ca041c38f407185a61762034c2f90535017603b853280b7030411c40578846197a01dc41d0075014e11b81ab08290146040805c809f0c2c173400581fe1db4002403985960a0a003c03900320fe42a1861500a2098c01180070a6e190c0b48265009e039c1a7807d038a14e430981b100a6015c016807280af03bc20b4051807200641fc85430c2a001c16c80a704ca039419b80028073001c01185810842015a01bc281054d00be01c8019005e0d3c01b83f88073014400c83f9004600bc1a7803880a300641fc85430c2a14dc3218265005e0d3c39a813a808f090c2de40398a6e150c3218615082a098c13281a9009e1cd40f0849101ed00be12f8005000e158a00cc583002b005400c852900e21a9c3358050803300bc00c801508c610240cc4019802a00bc0bf8039014e0054017829f06360eac00c402f802a151401c804700e2031c028802f013217a41a485c4805f01a4053821b043a136c042811302ce1c7405a809903b203242f4401985120ad4159805b005e006433d408589b6010c0dc80a5046501c600a8071010a0ed42058720810b021412f80470072029c080801500e20c4c12084050806103c00182e7055e07cc19d863b08890216023801500e20c4c120840507620e7c17885fa80e30054038831b07560ffc207860a80a3097c0284071808e031c01c824101a6) (q (ReplayFast.packedGroup 5 0xea4081401d80060dac13f82bf050e10442d984230b7a0b1c1fa85370a82190c26f82a505220344067401187f2001409f812f001a04e408d85370a86127400f8079003a0dac16082bf057a104407c81fb00420044356820e802300442ac402183f6083c123804d0d9e16aa00ec139023602941d4801d0d9e16ac07685ca803f07ec05b8004803b02940bd823501361b3c2b44001800a04f4000856c8007040408e4001803a007c2c18003049a00140a18135028e046c010800d00c619fc2ad802707ea14dc2a185410c46123c26f818d02ea0524381859d040203cc113827d0d3a022c2d581db00021532010c01d003e160c001824d000a046c014802500be018c33f8021091615742b480f30115008608f83f50aba14dc2a182010c46190c2478705082e089c0bc80d50041009600f85830542000c1268005026a051c10e8037004e0094016803107ea14dc321872f005e196401d823300d6003201dc22d082a105c1e3833b060e0d14006867f0ac900de1268583000a04d40a3811b07ea150c2478173029200be381800c8053073c017869f005100be1268005026a009c0b683fb0a6e188c3a7802f043a00b4018c0830ad100b6002813d003600b4045402f805e1572016c423049a03bc07a4029839a070c0e7824d000a00a4016402f8cfe017a016c005026a051c08d81750292003412687030ae500a608d820101e60fec0ba808b0a6e150402f862309be018c33f82270ad2023c046853500ce00da00fc003049a00140a1813d0236007c02f85990b5a179c04c83a70c0a073c009802d0b99004e1008012803f001409e801f0b1a02641d386cf0b2d007e1268005026a051c09e801b003e022c1d3800d0cfe03d407985c2803f04d40a38029028604d40a3813d0236007c02f85e5013203cc01685ca803f007c006856101320ccc016855c803f00bc00f86cf0131007e1fe8543091e111c29b86230b42170c0e7801f0402089c3a7814b02f202ac05481b4805f08743678099001a168403581cf064208d200ec003049a001409a8147027a006c2c785f1001a00742ee8099074e17bc19985c5005b002410e401d800a04f400d858f049a051c09a800d0cfe158c0a185a30236047c2f7808b01ea1714115865b005d000e1268005028604d409e811b00360dac05c801d0cfe0afc143800301ca08740378577005a16642d686050ad6073c233402d87ea150c223856d0dce156200bc079059e0852002c01b002e00b401580050cbd00ae20f803a800b006c2bc802d06da0eac2bb802b0ada005c016836d07560e941b8827f0182102c00280190062011e3768403007a041201fc0490805) (ReplayFast.packedGroup 4 0x173c00b803f0abd001e0758001800215d4008801b000a001c00c85b5003a161a00cc13d0286163c07e8584800f007c00281430032006c074852d000d007e000801b00a216d2008c0190022001200ec00702721dea008c11b0c5d000600d800502360004008801d0ab201e42bc401d8122160a008c021002200742c183f70a6e188c1158572803b00840088169000a007c0508583003a061c001401f846a08cc129801e800300042b84021800215c400e80210022006c002811b0b0615e41fc8543093a07ec369821300f215bc2ac80c9008200cc0f681148043007400880010006031c01085bf0b5e16cc1fa85370a82188c321804d09be1ad41ef86ab082e022c04485b706760cfc2de830705320a0a010c01d0022006c00285830af2000c0fd811b07f214dc2a186230c861274109807900ea01ec1ef85730e9e1ad4355814b09dd00762c18001003a15c200fc113012d00462b68001002201f42c1840b0042001409f812f001a093c120801d0b3616cc1fa85370a7e06c4321801f0b5e009406880a4803f190c068801e804b16f41008417082a016c0688239065a0ae401c81d5017d00861d481f10e51007e06b80b10db60a6a00ec241000a046c2354011800215b42c180050272046c00d80110b6a168c0fd824709e50046008801d014a))) (q (q (ReplayFast.packedGroup 3 0x6c001c41f0c960934040842908061044049824d001a000c33f806b021a0c1c08580e1008603640784011803615e4008800107e600542ba4011800e15b400880010dc6005c15f836a802f15c40008011049e05f4371841f000a0514099811b015a005c083803d0dda156200bc09303f60cbc03c82130936128c250862308d2067c221822b0e26005c00685c3020e00242ef80a30dca01b406d810a802f009c37380af02ea0b7c02e80cd029a0d9a008c5710ada15bc0038247002215dc00d800100560014003811b02221b4c25084430196011c2c081cf031a1562008c01b00020fcc00a802b03f6001408d8071001e) (ReplayFast.packedGroup 2 0xdac148827f054e1334270400980020fcc00a8005002204d400380170b9e01142af802700e2050c0078147001a046c1e480130b820024005821d0ba6102c20684e508020da400c848509b205cc28f8149058a0374161834d006a015408440198526145c39b868b0705005e0028011026a001c0a181470002)) (q (ReplayFast.packedGroup 1 0xfcc00a8005003600440a381350286001c00480030b1500260028011000e050c00083f3002a046c00b8071008a173c1ec800f0abe009c00480ad01a6) (ReplayFast.packedGroup 0 0x2800107e60054001813d075a03fc01140038002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1321367 : (runProg 5 (evenMask 217) (s1321367,get4 s1321367 0) p1321367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h28 h29 h31 h44 h50 h52 h58 h59 h64 h78 h92 h125 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3897 u14 14) u78 78)
  have u67 := (R (R Z3898 u14 14) u78 78)
  have u33 := (R (R Z3966 u14 14) u78 78)
  have u97 := (R (R Z3967 u14 14) u78 78)
  have u39 := (R (R Z3969 u14 14) u78 78)
  have u103 := (R (R Z3970 u14 14) u78 78)
  have u114 := (R (R (R Z3974 u14 14) u50 50) u78 78)
  have u63 := (R (R (R Z3979 u14 14) u78 78) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u118 := (R u126 (R u114 (R u102 Z2796 102) 114) 126)
  have good : Claims4 f s1321367 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 (R u29 Z1248 29) 57),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4158⟩,⟨Z476,Z1727,Z3503,Z476⟩,⟨(R Z807 u78 78),(R (R Z2219 u105 105) u123 123),Z3746,(R Z807 u78 78)⟩,⟨(R Z1018 u92 92),(R (R Z2618 u52 52) u59 59),(R (R Z3976 u14 14) u78 78),(R Z1018 u92 92)⟩⟩,⟨⟨Z157,(R (R Z1339 u89 89) u122 122),(R u126 Z3304 126),Z157⟩,⟨Z529,Z1818,Z3568,Z529⟩,⟨Z869,Z2266,Z3811,Z869⟩,⟨(R Z1127 u118 118),Z2682,Z4005,(R Z1127 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),Z1500,Z3333,(R u71 Z321 71)⟩,⟨(R Z597 u92 92),(R u102 (R u101 Z1938 101) 102),Z3616,(R Z597 u92 92)⟩,⟨Z907,(R u63 Z2388 63),Z3863,Z907⟩,⟨Z1182,Z2757,Z4035,Z1182⟩⟩,⟨⟨Z386,(R (R Z1627 u28 28) u31 31),Z3432,Z386⟩,⟨(R u71 Z751 71),(R (R Z2141 u44 44) u58 58),Z3660,(R u71 Z751 71)⟩,⟨Z958,Z2484,Z3948,Z958⟩,⟨Z1205,(R (R Z2884 u52 52) u64 64),Z4107,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 (R u29 Z1254 29) 57),(R u126 (R u125 Z3187 125) 126),(R u65 Z21 65)⟩,⟨Z493,(R u114 Z1752 114),Z3510,Z493⟩,⟨(R u1 Z817 1),Z2251,Z3758,(R u1 Z817 1)⟩,⟨(R Z1022 u92 92),(R (R Z2642 u113 113) u123 123),Z3982,(R Z1022 u92 92)⟩⟩,⟨⟨Z181,(R (R Z1365 u28 28) u59 59),Z3308,Z181⟩,⟨Z548,(R (R Z1843 u44 44) u52 52),Z3574,Z548⟩,⟨Z881,Z2271,Z3826,Z881⟩,⟨(R u7 Z1139 7),(R u114 Z2686 114),Z4012,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1511,Z3341,(R u7 Z339 7)⟩,⟨(R (R (R (R Z650 u69 69) u78 78) u93 93) u109 109),Z2029,Z3620,(R (R (R (R Z650 u69 69) u78 78) u93 93) u109 109)⟩,⟨Z917,(R Z2404 u39 39),Z3875,Z917⟩,⟨Z1191,(R u63 Z2811 63),Z4043,Z1191⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1632 u28 28) u64 64),Z3437,(R u1 Z398 1)⟩,⟨Z765,(R (R Z2166 u105 105) u122 122),Z3670,Z765⟩,⟨Z970,(R u114 Z2583 114),Z3956,Z970⟩,⟨Z1217,(R Z2911 u118 118),Z4132,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1311 u28 28) u58 58),(R u126 (R (R Z3210 u118 118) u122 122) 126),(R u1 Z43 1)⟩,⟨Z509,Z1765,Z3519,Z509⟩,⟨Z833,Z2256,Z3765,Z833⟩,⟨(R u29 Z1032 29),(R (R Z2646 u113 113) u123 123),Z3991,(R u29 Z1032 29)⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R Z1389 u89 89) u92 92) u123 123),Z3320,(R Z190 u67 67)⟩,⟨(R (R Z571 u28 28) u44 44),Z1854,Z3579,(R (R Z571 u28 28) u44 44)⟩,⟨Z895,Z2330,Z3833,Z895⟩,⟨(R u71 Z1163 71),Z2690,Z4019,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u126 Z1544 126),Z3386,(R u7 Z343 7)⟩,⟨(R u7 Z716 7),(R u57 Z2067 57),Z3644,(R u7 Z716 7)⟩,⟨Z926,Z2437,Z3883,Z926⟩,⟨Z1196,(R u63 Z2824 63),Z4070,Z1196⟩⟩,⟨⟨Z443,Z1646,Z3446,Z443⟩,⟨Z777,(R (R Z2191 u44 44) u59 59),Z3713,Z777⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),(R (R Z3962 u14 14) u78 78),(R (R Z992 u28 28) u52 52)⟩,⟨Z1226,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4137,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1335 u89 89) u92 92),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R u65 Z64 65)⟩,⟨(R Z519 u3 3),Z1799,Z3550,(R Z519 u3 3)⟩,⟨(R (R Z859 u89 89) u113 113),Z2261,Z3787,(R (R Z859 u89 89) u113 113)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u114 Z2677 114),Z3996,(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R u29 Z1470 29) u31 31) u61 61),Z3324,(R u7 Z305 7)⟩,⟨Z581,(R u37 Z1885 37),Z3598,Z581⟩,⟨(R u114 Z903 114),(R u126 (R u102 Z2372 102) 126),Z3859,(R u114 Z903 114)⟩,⟨(R u71 Z1172 71),(R u37 Z2703 37),Z4027,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1602 u93 93) u127 127),Z3424,(R u71 Z366 71)⟩,⟨(R u71 Z740 71),Z2117,Z3652,(R u71 Z740 71)⟩,⟨(R Z943 u3 3),(R (R Z2456 u44 44) u64 64),(R (R Z3939 u14 14) u78 78),(R Z943 u3 3)⟩,⟨Z1200,Z2859,Z4075,Z1200⟩⟩,⟨⟨Z456,(R Z1655 u92 92),Z3472,Z456⟩,⟨(R Z782 u14 14),Z2201,Z3722,(R Z782 u14 14)⟩,⟨(R (R Z996 u28 28) u52 52),Z2610,(R (R Z3971 u14 14) u78 78),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z1239 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4144,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1250 57),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4159⟩,⟨Z480,(R (R (R Z1735 u33 33) u38 38) u50 50),Z3505,Z480⟩,⟨(R Z808 u78 78),(R (R Z2220 u105 105) u123 123),Z3752,(R Z808 u78 78)⟩,⟨Z1019,(R (R Z2619 u52 52) u59 59),(R (R Z3977 u14 14) u78 78),Z1019⟩⟩,⟨⟨Z158,Z1341,(R u126 Z3305 126),Z158⟩,⟨Z535,Z1831,Z3569,Z535⟩,⟨Z875,Z2268,Z3822,Z875⟩,⟨(R Z1128 u118 118),Z2683,Z4008,(R Z1128 u118 118)⟩⟩,⟨⟨(R u71 Z330 71),(R u29 Z1501 29),Z3335,(R u71 Z330 71)⟩,⟨(R Z598 u92 92),(R (R u102 Z1957 102) u118 118),Z3617,(R Z598 u92 92)⟩,⟨(R u114 Z908 114),(R u63 Z2392 63),Z3864,(R u114 Z908 114)⟩,⟨Z1183,(R (R (R Z2778 u38 38) u50 50) u62 62),Z4038,Z1183⟩⟩,⟨⟨Z387,(R (R (R Z1628 u28 28) u31 31) u64 64),Z3433,Z387⟩,⟨Z754,(R (R Z2143 u44 44) u58 58),Z3663,Z754⟩,⟨Z961,Z2485,Z3951,Z961⟩,⟨Z1206,(R (R Z2885 u52 52) u64 64),Z4109,Z1206⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R u126 (R u125 Z3188 125) 126),(R u65 Z31 65)⟩,⟨Z496,(R u114 Z1754 114),Z3512,Z496⟩,⟨(R u1 Z821 1),Z2252,Z3760,(R u1 Z821 1)⟩,⟨Z1023,(R Z2643 u113 113),Z3984,Z1023⟩⟩,⟨⟨Z184,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z3315 u127 127),Z184⟩,⟨Z551,(R (R Z1844 u44 44) u52 52),Z3575,Z551⟩,⟨(R Z887 u50 50),(R u37 Z2278 37),Z3828,(R Z887 u50 50)⟩,⟨(R u7 Z1145 7),(R u114 Z2687 114),Z4013,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1526 u14 14) u62 62),Z3382,(R u7 Z340 7)⟩,⟨(R u7 Z707 7),Z2030,Z3632,(R u7 Z707 7)⟩,⟨Z919,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3880,Z919⟩,⟨Z1193,(R u63 Z2815 63),Z4046,Z1193⟩⟩,⟨⟨(R u65 Z415 65),Z1635,Z3439,(R u65 Z415 65)⟩,⟨Z768,(R (R Z2167 u105 105) u122 122),Z3689,Z768⟩,⟨Z971,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3957,Z971⟩,⟨Z1219,(R u57 Z2926 57),Z4133,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1312 u28 28) u58 58),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u1 Z44 1)⟩,⟨Z512,Z1773,Z3524,Z512⟩,⟨(R u65 Z840 65),Z2257,Z3767,(R u65 Z840 65)⟩,⟨(R Z1046 u5 5),(R u114 Z2674 114),Z3992,(R Z1046 u5 5)⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R Z1390 u89 89) u92 92) u123 123),Z3321,(R u102 Z289 102)⟩,⟨(R (R Z572 u28 28) u44 44),Z1865,Z3589,(R (R Z572 u28 28) u44 44)⟩,⟨(R u114 Z897 114),(R (R (R Z2353 u14 14) u38 38) u62 62),Z3835,(R u114 Z897 114)⟩,⟨(R u71 Z1165 71),Z2691,Z4022,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1584,Z3388,(R u7 Z344 7)⟩,⟨(R u7 Z720 7),(R u57 Z2070 57),Z3645,(R u7 Z720 7)⟩,⟨Z928,Z2439,Z3884,Z928⟩,⟨Z1197,(R Z2829 u39 39),Z4071,Z1197⟩⟩,⟨⟨Z444,Z1652,Z3449,Z444⟩,⟨Z778,(R (R Z2193 u44 44) u59 59),Z3716,Z778⟩,⟨(R Z993 u52 52),Z2594,(R (R Z3963 u14 14) u78 78),(R Z993 u52 52)⟩,⟨Z1227,Z3052,Z4140,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u126 Z3301 126),(R u65 Z69 65)⟩,⟨Z522,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3563,Z522⟩,⟨Z864,Z2263,Z3789,Z864⟩,⟨Z1076,Z2678,Z3999,Z1076⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R u29 Z1471 29) u31 31) u61 61),Z3325,(R u7 Z314 7)⟩,⟨(R Z593 u92 92),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3613,(R Z593 u92 92)⟩,⟨Z904,Z2382,Z3860,Z904⟩,⟨(R u71 Z1174 71),(R u37 Z2712 37),Z4029,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1603 u93 93) u127 127),Z3425,(R u71 Z367 71)⟩,⟨(R u71 Z746 71),Z2135,Z3654,(R u71 Z746 71)⟩,⟨Z945,(R (R Z2458 u44 44) u64 64),Z3941,Z945⟩,⟨Z1201,Z2869,Z4076,Z1201⟩⟩,⟨⟨Z460,(R Z1657 u92 92),Z3486,Z460⟩,⟨Z790,Z2205,Z3742,Z790⟩,⟨Z1000,Z2613,(R (R Z3972 u14 14) u78 78),Z1000⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4148,(R u57 (R u29 Z1242 29) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1251 57),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4162⟩,⟨Z482,(R u102 Z1749 102),Z3508,Z482⟩,⟨(R Z810 u78 78),(R Z2221 u123 123),Z3754,(R Z810 u78 78)⟩,⟨(R Z1020 u92 92),Z2630,Z3980,(R Z1020 u92 92)⟩⟩,⟨⟨Z160,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u126 Z3306 126),Z160⟩,⟨(R Z541 u67 67),(R (R Z1839 u44 44) u52 52),Z3570,(R Z541 u67 67)⟩,⟨Z876,Z2269,Z3823,Z876⟩,⟨(R u7 Z1132 7),(R u114 Z2684 114),Z4009,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u29 Z1502 29),Z3337,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z599,Z2011,Z3618,Z599⟩,⟨(R u114 Z909 114),(R u63 Z2394 63),Z3866,(R u114 Z909 114)⟩,⟨Z1184,Z2806,Z4041,Z1184⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1629 u28 28) u31 31) u64 64),Z3434,(R u1 Z389 1)⟩,⟨Z758,Z2158,Z3665,Z758⟩,⟨(R Z964 u67 67),(R u57 Z2499 57),Z3952,(R Z964 u67 67)⟩,⟨Z1210,(R Z2906 u118 118),Z4110,Z1210⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1305,(R u126 (R u125 Z3194 125) 126),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z499,(R u114 (R u102 Z1755 102) 114),Z3514,Z499⟩,⟨(R u1 Z823 1),Z2253,Z3762,(R u1 Z823 1)⟩,⟨(R u29 Z1025 29),(R (R Z2644 u113 113) u123 123),Z3987,(R u29 Z1025 29)⟩⟩,⟨⟨Z187,Z1384,Z3317,Z187⟩,⟨(R (R Z569 u28 28) u44 44),Z1846,Z3577,(R (R Z569 u28 28) u44 44)⟩,⟨Z892,(R u37 Z2291 37),Z3829,Z892⟩,⟨(R u7 Z1148 7),(R u114 Z2688 114),Z4014,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u126 Z1539 126),Z3384,(R u7 Z341 7)⟩,⟨(R u7 Z710 7),(R (R Z2034 u38 38) u39 39),Z3633,(R u7 Z710 7)⟩,⟨Z921,(R (R (R Z2434 u103 103) u109 109) u127 127),Z3881,Z921⟩,⟨Z1194,(R u63 Z2817 63),Z4047,Z1194⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1641,Z3443,(R (R Z436 u89 89) u105 105)⟩,⟨Z775,(R (R Z2168 u105 105) u122 122),Z3690,Z775⟩,⟨Z976,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),(R (R Z3960 u14 14) u78 78),Z976⟩,⟨Z1222,(R u57 Z2927 57),Z4135,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1313 u58 58),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R u1 Z45 1)⟩,⟨(R Z514 u3 3),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3545,(R Z514 u3 3)⟩,⟨(R u65 Z843 65),Z2258,Z3771,(R u65 Z843 65)⟩,⟨Z1050,(R u114 Z2675 114),Z3994,Z1050⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R (R Z1391 u89 89) u92 92) u123 123),Z3322,(R (R Z294 u69 69) u78 78)⟩,⟨Z574,Z1868,Z3591,Z574⟩,⟨(R u114 Z899 114),(R u126 Z2367 126),Z3854,(R u114 Z899 114)⟩,⟨(R u71 Z1167 71),Z2693,Z4025,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1585,Z3390,(R u71 Z362 71)⟩,⟨(R u7 Z723 7),(R u57 Z2074 57),Z3649,(R u7 Z723 7)⟩,⟨Z935,Z2444,Z3885,Z935⟩,⟨Z1198,(R (R (R Z2856 u103 103) u117 117) u127 127),Z4072,Z1198⟩⟩,⟨⟨Z450,(R Z1653 u92 92),Z3469,Z450⟩,⟨(R Z779 u14 14),(R (R Z2194 u44 44) u59 59),Z3719,(R Z779 u14 14)⟩,⟨(R (R Z994 u28 28) u52 52),Z2606,(R (R Z3965 u14 14) u78 78),(R (R Z994 u28 28) u52 52)⟩,⟨Z1228,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4142,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u126 Z3302 126),(R u65 Z71 65)⟩,⟨Z525,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3564,Z525⟩,⟨Z865,Z2264,Z3791,Z865⟩,⟨Z1094,Z2680,Z4000,Z1094⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u29 Z1472 29) u61 61),Z3327,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z595 u92 92),(R u102 (R u101 Z1932 101) 102),Z3614,(R Z595 u92 92)⟩,⟨(R u114 Z905 114),Z2383,Z3861,(R u114 Z905 114)⟩,⟨(R u71 Z1175 71),(R u37 Z2716 37),Z4030,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1605 u93 93) u127 127),Z3427,(R u71 Z368 71)⟩,⟨(R u71 Z748 71),(R (R Z2138 u44 44) u58 58),Z3656,(R u71 Z748 71)⟩,⟨Z948,(R (R Z2460 u44 44) u64 64),Z3943,Z948⟩,⟨Z1202,(R (R Z2880 u52 52) u64 64),Z4105,Z1202⟩⟩,⟨⟨(R Z462 u14 14),(R Z1658 u92 92),Z3493,(R Z462 u14 14)⟩,⟨Z801,(R (R Z2217 u105 105) u123 123),Z3743,Z801⟩,⟨Z1006,(R (R Z2615 u52 52) u59 59),(R (R Z3973 u14 14) u78 78),Z1006⟩,⟨(R u57 Z1244 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4149,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 (R u29 Z1253 29) 57),(R (R Z3104 u92 92) u122 122),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z488 u78 78),(R u114 (R u102 Z1750 102) 114),Z3509,(R Z488 u78 78)⟩,⟨(R u1 Z814 1),(R (R Z2222 u105 105) u123 123),Z3756,(R u1 Z814 1)⟩,⟨(R Z1021 u92 92),(R (R Z2641 u113 113) u123 123),Z3981,(R Z1021 u92 92)⟩⟩,⟨⟨Z161,(R (R (R Z1364 u28 28) u31 31) u59 59),Z3307,Z161⟩,⟨Z546,(R (R Z1842 u44 44) u52 52),Z3572,Z546⟩,⟨Z878,Z2270,Z3824,Z878⟩,⟨(R u7 Z1135 7),(R u114 Z2685 114),Z4010,(R u7 Z1135 7)⟩⟩,⟨⟨Z334,(R u29 Z1505 29),Z3339,Z334⟩,⟨(R (R Z621 u5 5) u14 14),Z2028,Z3619,(R (R Z621 u5 5) u14 14)⟩,⟨(R u114 Z910 114),(R u63 Z2401 63),Z3868,(R u114 Z910 114)⟩,⟨Z1187,(R u63 Z2808 63),Z4042,Z1187⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z1631 u28 28) u31 31) u64 64),Z3436,(R u1 Z392 1)⟩,⟨Z764,(R (R Z2164 u105 105) u122 122),Z3666,Z764⟩,⟨(R Z966 u67 67),(R (R Z2511 u33 33) u50 50),Z3953,(R Z966 u67 67)⟩,⟨Z1215,(R Z2909 u118 118),Z4111,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1310 u28 28) u58 58),(R u126 Z3200 126),(R u1 Z38 1)⟩,⟨Z503,(R u114 (R u102 Z1757 102) 114),Z3515,Z503⟩,⟨(R u1 Z827 1),Z2255,Z3763,(R u1 Z827 1)⟩,⟨(R u29 Z1028 29),(R Z2645 u123 123),Z3990,(R u29 Z1028 29)⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1388 u89 89) u92 92),Z3319,(R Z188 u67 67)⟩,⟨(R (R Z570 u28 28) u44 44),Z1847,Z3578,(R (R Z570 u28 28) u44 44)⟩,⟨(R u114 Z894 114),Z2329,Z3830,(R u114 Z894 114)⟩,⟨(R u71 Z1161 71),(R u114 Z2689 114),Z4017,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u126 Z1541 126),Z3385,(R u7 Z342 7)⟩,⟨(R u7 Z714 7),(R u102 Z2051 102),Z3635,(R u7 Z714 7)⟩,⟨Z922,Z2435,Z3882,Z922⟩,⟨Z1195,(R u63 Z2821 63),Z4067,Z1195⟩⟩,⟨⟨Z440,Z1642,Z3445,Z440⟩,⟨Z776,Z2170,Z3708,Z776⟩,⟨(R Z991 u28 28),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R (R Z3961 u14 14) u78 78),(R Z991 u28 28)⟩,⟨Z1225,(R u57 Z2928 57),Z4136,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1314 u28 28) u58 58),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R u65 Z63 65)⟩,⟨(R Z515 u3 3),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3548,(R Z515 u3 3)⟩,⟨(R u65 Z849 65),Z2259,Z3784,(R u65 Z849 65)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u114 Z2676 114),Z3995,(R (R (R Z1073 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R u29 Z1469 29) u31 31) u61 61),Z3323,(R u7 Z304 7)⟩,⟨Z576,Z1869,Z3596,Z576⟩,⟨Z901,(R u126 (R u102 Z2369 102) 126),Z3858,Z901⟩,⟨(R u71 Z1169 71),Z2698,Z4026,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1601 u93 93) u127 127),Z3412,(R u71 Z365 71)⟩,⟨(R u71 Z739 71),(R u57 Z2076 57),Z3651,(R u71 Z739 71)⟩,⟨(R Z940 u3 3),Z2450,Z3886,(R Z940 u3 3)⟩,⟨Z1199,(R (R (R Z2858 u103 103) u117 117) u127 127),Z4074,Z1199⟩⟩,⟨⟨Z455,(R Z1654 u92 92),Z3471,Z455⟩,⟨(R Z780 u14 14),(R (R Z2195 u44 44) u59 59),Z3721,(R Z780 u14 14)⟩,⟨(R (R Z995 u28 28) u52 52),Z2607,(R (R Z3968 u14 14) u78 78),(R (R Z995 u28 28) u52 52)⟩,⟨Z1231,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4143,Z1231⟩⟩⟩,⟨⟨⟨Z155,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u126 Z3303 126),Z155⟩,⟨Z526,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3566,Z526⟩,⟨Z866,Z2265,Z3792,Z866⟩,⟨(R Z1126 u118 118),Z2681,Z4002,(R Z1126 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R u29 Z1473 29) u31 31) u61 61),Z3328,(R u71 Z320 71)⟩,⟨(R Z596 u92 92),(R u102 (R u101 Z1936 101) 102),Z3615,(R Z596 u92 92)⟩,⟨(R u114 Z906 114),(R u63 Z2385 63),Z3862,(R u114 Z906 114)⟩,⟨Z1177,(R u37 Z2719 37),Z4031,Z1177⟩⟩,⟨⟨(R u71 Z369 71),Z1606,Z3430,(R u71 Z369 71)⟩,⟨(R u71 Z749 71),(R (R Z2140 u44 44) u58 58),Z3658,(R u71 Z749 71)⟩,⟨Z952,(R (R Z2461 u44 44) u64 64),Z3945,Z952⟩,⟨Z1203,(R (R Z2881 u52 52) u64 64),Z4106,Z1203⟩⟩,⟨⟨Z469,Z1712,Z3500,Z469⟩,⟨Z802,(R Z2218 u105 105),Z3745,Z802⟩,⟨(R Z1017 u92 92),(R (R Z2616 u52 52) u59 59),(R (R Z3975 u14 14) u78 78),(R Z1017 u92 92)⟩,⟨(R u57 Z1245 57),(R (R Z3099 u122 122) u123 123),Z4150,(R u57 Z1245 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1321367 ok1321367)
