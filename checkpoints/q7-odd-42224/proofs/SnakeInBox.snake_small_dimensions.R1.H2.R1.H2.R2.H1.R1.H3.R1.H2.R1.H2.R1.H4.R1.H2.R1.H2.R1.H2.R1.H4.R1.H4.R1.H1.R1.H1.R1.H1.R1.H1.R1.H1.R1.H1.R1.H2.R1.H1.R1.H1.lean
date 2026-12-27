import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2294978 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12819226795) (lf 132507057856689) (lf 141839281831940)) (node (lf 86321931657363) (lf 104465886920854) (lf 3391773) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 22146793562) (lf 3359067) (lf 8117414157133615939724)) (node (lf 99517413531813) (lf 6376087639) (lf 100066027552796) (lf 99517413531813))) (node (node (lf 92919001325701) (lf 62125695639569) (lf 17248788669) (lf 92919001325701)) (node (lf 7822122132367603810436) (lf 106115557138605) (lf 3457325) (lf 7822122132367603810436)) (node (lf 35736342749209) (lf 5839151123) (lf 3506533) (lf 35736342749209)) (node (lf 10847144907794660253730) (lf 6913024035) (lf 126455112319016) (lf 10847144907794660253730))) (node (node (lf 5435957261) (lf 8855234388183685070992) (lf 3252619) (lf 5435957261)) (node (lf 118209782145171) (lf 4362592287) (lf 3522871) (lf 118209782145171)) (node (lf 123708011454621) (lf 999917878962077846) (lf 3457393) (lf 123708011454621)) (node (lf 97318121824393) (lf 16175145191) (lf 123157382692916) (lf 97318121824393))) (node (node (lf 10134659219) (lf 103366241058964) (lf 3326223) (lf 10134659219)) (node (lf 972865490711134356) (lf 1441187619047702560) (lf 3260743) (lf 972865490711134356)) (node (lf 1351717) (lf 1810525) (lf 3441023) (lf 1351717)) (node (lf 6936768500368374268044) (lf 62129856929895) (lf 1835104) (lf 6936768500368374268044)))) (node (node (node (lf 10872832132) (lf 1450033) (lf 811059) (lf 10872832132)) (node (lf 117108525670547) (lf 1414164371210584090) (lf 3260711) (lf 117108525670547)) (node (lf 2080595991) (lf 1941725) (lf 3318163) (lf 2080595991)) (node (lf 810742502202319010) (lf 14967029918) (lf 117658213859356) (lf 810742502202319010))) (node (node (lf 24740957921293) (lf 97318524526761) (lf 25636356158) (lf 24740957921293)) (node (lf 47830433718291) (lf 12953559197) (lf 3309873) (lf 47830433718291)) (node (lf 53328528777233) (lf 1531270608053633044) (lf 3424615) (lf 53328528777233)) (node (lf 127005875314855) (lf 195719646969892) (lf 105564659515436) (lf 127005875314855))) (node (node (lf 5436088337) (lf 450611) (lf 3350935) (lf 5436088337)) (node (lf 963870386419851410) (lf 516143) (lf 3522875) (lf 963870386419851410)) (node (lf 123708011454609) (lf 14564384981) (lf 3359091) (lf 123708011454609)) (node (lf 1044931881915941000) (lf 131957033582760) (lf 1490998) (lf 1044931881915941000))) (node (node (lf 1220629) (lf 103366241058964) (lf 3227927) (lf 1220629)) (node (lf 1269787) (lf 106115691421873) (lf 3342667) (lf 1269787)) (node (lf 3557072931) (lf 1567305453124927516) (lf 85772107743256) (lf 3557072931)) (node (lf 3288719399) (lf 7449960551) (lf 123159530176596) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 62126769446959) (lf 17181769944) (lf 10000343173)) (node (lf 117108525703317) (lf 4362575901) (lf 3457321) (lf 117108525703317)) (node (lf 12819112095) (lf 62128917192721) (lf 3440993) (lf 12819112095)) (node (lf 30239321546787) (lf 1585320401457250336) (lf 94569274638376) (lf 30239321546787))) (node (node (lf 253969) (lf 132504104607919) (lf 2105537) (lf 253969)) (node (lf 47832446984211) (lf 12684992669) (lf 3473717) (lf 47832446984211)) (node (lf 53330676293657) (lf 118761551593620) (lf 3211631) (lf 53330676293657)) (node (lf 1384489) (lf 1612349146651181094) (lf 123156845821996) (lf 1384489))) (node (node (lf 10805715081) (lf 417811) (lf 3547567) (lf 10805715081)) (node (lf 1261025489527685128) (lf 106115691372719) (lf 3440961) (lf 1261025489527685128)) (node (lf 8265006124671490523280) (lf 14564384921) (lf 3252619) (lf 8265006124671490523280)) (node (lf 7181000739) (lf 1941613) (lf 131953610063926) (lf 7181000739))) (node (node (lf 15944596496389) (lf 1396149973036711958) (lf 3408153) (lf 15944596496389)) (node (lf 10404368998033204142098) (lf 1153027620096835744) (lf 3391829) (lf 10404368998033204142098)) (node (lf 29139809902597) (lf 1810645) (lf 1245208) (lf 29139809902597)) (node (lf 7449468971) (lf 16108085422) (lf 126458199326806) (lf 7449468971)))) (node (node (node (lf 22541666164741) (lf 62126769446957) (lf 17181769944) (lf 22541666164741)) (node (lf 99516339626117) (lf 35738221977645) (lf 3260715) (lf 99516339626117)) (node (lf 12819095703) (lf 5839167571) (lf 3375461) (lf 12819095703)) (node (lf 56628540153895) (lf 843875) (lf 1376296) (lf 56628540153895))) (node (node (lf 1302673) (lf 132504104607917) (lf 17248952513) (lf 1302673)) (node (lf 10256777044239291965458) (lf 532543) (lf 3408183) (lf 10256777044239291965458)) (node (lf 123708011454623) (lf 1540282755446358038) (lf 3342703) (lf 123708011454623)) (node (lf 1333091880732508168) (lf 1071984270166769830) (lf 105565196386356) (lf 1333091880732508168))) (node (node (lf 1543675923) (lf 1387141674136125460) (lf 3211535) (lf 1543675923)) (node (lf 88520954929289) (lf 1581121) (lf 3547567) (lf 88520954929289)) (node (lf 87650737709102135901454371) (lf 1008925627905638552) (lf 3416479) (lf 87650737709102135901454371)) (node (lf 1417261) (lf 1974509) (lf 123158187999296) (lf 1417261))) (node (node (lf 46730922074117) (lf 104465886920854) (lf 3195163) (lf 46730922074117)) (node (lf 85837127663781805736280084) (lf 21878194247) (lf 3359063) (lf 85837127663781805736280084)) (node (lf 3557072901) (lf 53332690034775) (lf 131951596797976) (lf 3557072901)) (node (lf 91277957943850287122169894) (lf 1657386792662171728) (lf 131956831289446) (lf 91277957943850287122169894))))) (node (node (node (node (lf 1204357) (lf 16040452267) (lf 132506789224625) (lf 1204357)) (node (lf 99516071190675) (lf 1414164371881738282) (lf 3490077) (lf 99516071190675)) (node (lf 8117414157133615890572) (lf 1810641) (lf 3342685) (lf 8117414157133615890572)) (node (lf 95119098552453) (lf 6376054815) (lf 105563585773596) (lf 95119098552453))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 140753327849660) (lf 92919001391241)) (node (lf 1237015) (lf 106115557138589) (lf 3522861) (lf 1237015)) (node (lf 53330676293663) (lf 1744981) (lf 3539301) (lf 53330676293663)) (node (lf 10847144912193109418018) (lf 7181459491) (lf 131952670539816) (lf 10847144912193109418018))) (node (node (lf 2214731785) (lf 3691421747) (lf 3260675) (lf 2214731785)) (node (lf 118209782210711) (lf 4228309039) (lf 3359035) (lf 118209782210711)) (node (lf 106113677861009) (lf 122060287959190) (lf 3482023) (lf 106113677861009)) (node (lf 128104447402121) (lf 132506789404841) (lf 126455917625396) (lf 128104447402121))) (node (node (lf 10403094675) (lf 12617949348) (lf 3457297) (lf 10403094675)) (node (lf 972861642219094152) (lf 11806208975238779502624) (lf 3342663) (lf 972861642219094152)) (node (lf 24741763391523) (lf 53332555817045) (lf 3473791) (lf 24741763391523)) (node (lf 8707709976289488486540) (lf 7584211051) (lf 1884262) (lf 8707709976289488486540)))) (node (node (node (lf 1089541) (lf 26941189365801) (lf 679987) (lf 1089541)) (node (lf 117110136283283) (lf 1548349) (lf 3375401) (lf 117110136283283)) (node (lf 6375596059) (lf 1810573) (lf 3342687) (lf 6375596059)) (node (lf 774711505958748292) (lf 1843297) (lf 123155772080156) (lf 774711505958748292))) (node (node (lf 24740957888517) (lf 106114751783085) (lf 210014103650366) (lf 24740957888517)) (node (lf 30238650343447) (lf 103915996946589) (lf 3375413) (lf 30238650343447)) (node (lf 53330676293661) (lf 1531274456545656852) (lf 3457383) (lf 53330676293661)) (node (lf 127005875298467) (lf 195720318058532) (lf 1409068) (lf 127005875298467))) (node (node (lf 5436219409) (lf 3691405347) (lf 3449251) (lf 5436219409)) (node (lf 1253401) (lf 516127) (lf 3350935) (lf 1253401)) (node (lf 8264866511433774596240) (lf 119311441764505) (lf 3391859) (lf 8264866511433774596240)) (node (lf 3154485291) (lf 7449960547) (lf 116560447045686) (lf 3154485291))) (node (node (lf 29138736029715) (lf 1499191) (lf 3277079) (lf 29138736029715)) (node (lf 2080612379) (lf 1153027620231151792) (lf 3178833) (lf 2080612379)) (node (lf 29140078370853) (lf 15101305045) (lf 94568200896536) (lf 29140078370853)) (node (lf 4228259887) (lf 7449960495) (lf 126458065109076) (lf 4228259887)))) (node (node (node (lf 13221568645) (lf 35737416605737) (lf 2097384) (lf 13221568645)) (node (lf 99516071190661) (lf 4094074925) (lf 3506473) (lf 99516071190661)) (node (lf 14966595743) (lf 184725470322704) (lf 3490145) (lf 14966595743)) (node (lf 56627600613411) (lf 1585320401323032608) (lf 98967321215016) (lf 56627600613411))) (node (node (lf 385041) (lf 106114751766697) (lf 17248952513) (lf 385041)) (node (lf 47832447049751) (lf 1564735) (lf 3506485) (lf 47832447049751)) (node (lf 53330676293649) (lf 120960574849172) (lf 3260783) (lf 53330676293649)) (node (lf 26940786663461) (lf 1612345298024710182) (lf 126455380754476) (lf 26940786663461))) (node (node (lf 11879456905) (lf 1482805) (lf 3383707) (lf 11879456905)) (node (lf 1261025489527668744) (lf 106115691372703) (lf 3473729) (lf 1261025489527668744)) (node (lf 1335331) (lf 15101272277) (lf 3449251) (lf 1335331)) (node (lf 10994736874783114616866) (lf 7584194667) (lf 1572928) (lf 10994736874783114616866))) (node (node (lf 29139004497941) (lf 1396146124410372118) (lf 3424537) (lf 29139004497941)) (node (lf 87421711769747) (lf 1613893) (lf 3424597) (lf 87421711769747)) (node (lf 3557105701) (lf 14832803997) (lf 116558433779736) (lf 3557105701)) (node (lf 4228243495) (lf 1974385) (lf 131955757547606) (lf 4228243495)))) (node (node (node (lf 22541666230281) (lf 62125695672337) (lf 17181769944) (lf 22541666230281)) (node (lf 117108525670533) (lf 35738221977629) (lf 3309867) (lf 117108525670533)) (node (lf 14966579351) (lf 6107603027) (lf 3391845) (lf 14966579351)) (node (lf 30239724199971) (lf 876643) (lf 116559507521576) (lf 30239724199971))) (node (node (lf 1433745) (lf 106114751733905) (lf 141303419248833) (lf 1433745)) (node (lf 100615582834835) (lf 35738356211743) (lf 3424567) (lf 100615582834835)) (node (lf 88521223381137) (lf 1540278906820018198) (lf 3375473) (lf 88521223381137)) (node (lf 1333091880732491784) (lf 127558852591782) (lf 1474612) (lf 1333091880732491784))) (node (node (lf 1812111379) (lf 1387137825643986964) (lf 3244303) (lf 1812111379)) (node (lf 119307817394327) (lf 35738356162593) (lf 3227973) (lf 119307817394327)) (node (lf 11208532131) (lf 6376104027) (lf 3359103) (lf 11208532131)) (node (lf 59926672416811) (lf 16175177901) (lf 131954281152576) (lf 59926672416811))) (node (node (lf 46732801155093) (lf 12752183462) (lf 3244315) (lf 46732801155093)) (node (lf 85837127663781805736230924) (lf 21878325319) (lf 3424599) (lf 85837127663781805736230924)) (node (lf 95119098552483) (lf 6510338139) (lf 92369446043676) (lf 95119098552483)) (node (lf 11879702699) (lf 1657386792662171696) (lf 11879702699) (lf 11879702699))))) (node (node (node (node (lf 1335429) (lf 12819226791) (lf 9445818464107209818288) (lf 1335429)) (node (lf 117108257235091) (lf 1414164371881738266) (lf 3391779) (lf 117108257235091)) (node (lf 1302559) (lf 1941713) (lf 3211615) (lf 1302559)) (node (lf 99517145063557) (lf 12913153249393756520478) (lf 1277980) (lf 99517145063557))) (node (node (lf 92368641532036) (lf 91880723694654925561987088) (lf 25636487262) (lf 92368641532036)) (node (lf 17044108140563) (lf 12953559221) (lf 3359023) (lf 17044108140563)) (node (lf 35736342732825) (lf 51132995510293) (lf 3359079) (lf 35736342732825)) (node (lf 100616656707747) (lf 195720318304324) (lf 98967589650476) (lf 100616656707747))) (node (node (lf 3288473609) (lf 434227) (lf 3293443) (lf 3288473609)) (node (lf 819742003801809042) (lf 4228309023) (lf 3391803) (lf 819742003801809042)) (node (lf 123705863905425) (lf 118761685827734) (lf 3506545) (lf 123705863905425)) (node (lf 792726454291169416) (lf 15638257833) (lf 131953475846196) (lf 792726454291169416))) (node (node (lf 10403111059) (lf 12617949332) (lf 3490067) (lf 10403111059)) (node (lf 972865490711134344) (lf 1441187619047604256) (lf 3195211) (lf 972865490711134344)) (node (lf 29139809902627) (lf 51133398294557) (lf 3506559) (lf 29139809902627)) (node (lf 8707709976289488437388) (lf 7584211047) (lf 1966192) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 35737416622121) (lf 203416228479026) (lf 4630585349)) (node (lf 86321931657349) (lf 4362575925) (lf 3408169) (lf 86321931657349)) (node (lf 6375596055) (lf 1941645) (lf 3375457) (lf 6375596055)) (node (lf 810742502202318980) (lf 1585320401457348688) (lf 126454307012636) (lf 810742502202318980))) (node (node (lf 95118293049477) (lf 106114751783081) (lf 2105585) (lf 95118293049477)) (node (lf 47830836387863) (lf 12685058221) (lf 3391797) (lf 47830836387863)) (node (lf 35736342700049) (lf 120960776315076) (lf 3391851) (lf 35736342700049)) (node (lf 127005875364007) (lf 1892455) (lf 116559775957036) (lf 127005875364007))) (node (node (lf 82209907429036952849055752) (lf 3691405331) (lf 3482023) (lf 82209907429036952849055752)) (node (lf 1261025489527685140) (lf 4228309039) (lf 3375425) (lf 1261025489527685140)) (node (lf 8265006124671624773784) (lf 15101272279) (lf 3424627) (lf 8265006124671624773784)) (node (lf 3020251171) (lf 7449960491) (lf 117659958689846) (lf 3020251171))) (node (node (lf 46730922074131) (lf 34638307680279) (lf 3326231) (lf 46730922074131)) (node (lf 1946378259) (lf 1153027620231151776) (lf 3211601) (lf 1946378259)) (node (lf 24741763391493) (lf 1843421) (lf 98966247473176) (lf 24741763391493)) (node (lf 7449485359) (lf 7449927727) (lf 131955623329876) (lf 7449485359)))) (node (node (node (lf 11074183301) (lf 26941055115281) (lf 2097368) (lf 11074183301)) (node (lf 117108257235077) (lf 4094074909) (lf 3522857) (lf 117108257235077)) (node (lf 10671579287) (lf 16175079633) (lf 3514795) (lf 10671579287)) (node (lf 30239724216359) (lf 9445746397716005126304) (lf 100066832859176) (lf 30239724216359))) (node (node (lf 385055) (lf 97318390276241) (lf 17248821441) (lf 385055)) (node (lf 10256632915856673923090) (lf 4362592311) (lf 3522869) (lf 10256632915856673923090)) (node (lf 106113677910173) (lf 1761367) (lf 3285391) (lf 106113677910173)) (node (lf 1333091880732508196) (lf 128108608413863) (lf 131952938975276) (lf 1333091880732508196))) (node (node (lf 11879587985) (lf 11363464594523139899412) (lf 3211529) (lf 11879587985)) (node (lf 84122774184073) (lf 105565935485086) (lf 3506497) (lf 84122774184073)) (node (lf 2885984291) (lf 14564368537) (lf 3187075) (lf 2885984291)) (node (lf 11678351531) (lf 62129722712109) (lf 116561118134336) (lf 11678351531))) (node (node (lf 46731190542357) (lf 1396149973036613654) (lf 3490073) (lf 46731190542357)) (node (lf 10604470418) (lf 5704818693) (lf 3490133) (lf 10604470418)) (node (lf 2751766533) (lf 1810589) (lf 123155503644696) (lf 2751766533)) (node (lf 7449468967) (lf 62129856716849) (lf 126458870415456) (lf 7449468967)))) (node (node (node (lf 1188963496839159812) (lf 35737416572945) (lf 2105565) (lf 1188963496839159812)) (node (lf 117110136348821) (lf 35738221912093) (lf 3326251) (lf 117110136348821)) (node (lf 14966841503) (lf 5704933395) (lf 3424613) (lf 14966841503)) (node (lf 56628540137507) (lf 811043) (lf 117659019165736) (lf 56628540137507))) (node (node (lf 1433759) (lf 132503030800529) (lf 3195139) (lf 1433759)) (node (lf 100615985504407) (lf 4362592311) (lf 3473719) (lf 100615985504407)) (node (lf 106113677893785) (lf 119311441649815) (lf 3408241) (lf 106113677893785)) (node (lf 92919941079177) (lf 1071984270166769830) (lf 116560312827956) (lf 92919941079177))) (node (node (lf 1812127763) (lf 11363464594523139899412) (lf 3260687) (lf 1812127763)) (node (lf 720660063086346376) (lf 11806208975238779502624) (lf 3211591) (lf 720660063086346376)) (node (lf 11476967587) (lf 6376087579) (lf 3383707) (lf 11476967587)) (node (lf 90673421238059478307651620) (lf 1941677) (lf 1736788) (lf 90673421238059478307651620))) (node (node (lf 46732801187861) (lf 12752183446) (lf 3277083) (lf 46732801187861)) (node (lf 6936696433977169445004) (lf 1753287) (lf 3490135) (lf 6936696433977169445004)) (node (lf 99517145063587) (lf 6510338135) (lf 94568469331996) (lf 99517145063587)) (node (lf 11879702695) (lf 1657386792661942320) (lf 11879702695) (lf 11879702695))))) (node (node (node (node (lf 1335443) (lf 16040583343) (lf 811091) (lf 1335443)) (node (lf 99516339626131) (lf 1414164371881672730) (lf 3211559) (lf 99516339626131)) (node (lf 2214846491) (lf 1941701) (lf 3277151) (lf 2214846491)) (node (lf 99517413499013) (lf 15034212510) (lf 116558702215196) (lf 99517413499013))) (node (node (lf 1155085) (lf 91882494582086001678942224) (lf 25636487230) (lf 1155085)) (node (lf 30238247673875) (lf 12953559213) (lf 3178801) (lf 30238247673875)) (node (lf 53328528777241) (lf 1531274456545771540) (lf 3408231) (lf 53328528777241)) (node (lf 100617059377319) (lf 195720318304292) (lf 100067101294636) (lf 100617059377319))) (node (node (lf 5435957257) (lf 3557187603) (lf 3326211) (lf 5435957257)) (node (lf 963857191877664914) (lf 516151) (lf 3440955) (lf 963857191877664914)) (node (lf 123708011454617) (lf 122060220711062) (lf 3539313) (lf 123708011454617)) (node (lf 1044931881915957384) (lf 16175145129) (lf 105565330604086) (lf 1044931881915957384))) (node (node (lf 84672462880915) (lf 12148048020) (lf 3211543) (lf 84672462880915)) (node (lf 972865490711117960) (lf 1441187618913386528) (lf 3244363) (lf 972865490711117960)) (node (lf 2751766563) (lf 53332555767837) (lf 3539327) (lf 2751766563)) (node (lf 3288719403) (lf 7584210991) (lf 117661971955796) (lf 3288719403)))) (node (node (node (lf 4630618117) (lf 62125695688745) (lf 17248887001) (lf 4630618117)) (node (lf 99516339658901) (lf 4362575917) (lf 3424553) (lf 99516339658901)) (node (lf 10805829783) (lf 1712209) (lf 3408225) (lf 10805829783)) (node (lf 1368103) (lf 1585320401457348640) (lf 131951865233436) (lf 1368103))) (node (node (lf 11611119757) (lf 132503030849705) (lf 2105569) (lf 11611119757)) (node (lf 47832447000599) (lf 12685058205) (lf 3424565) (lf 47832447000599)) (node (lf 53328528744465) (lf 120960776315028) (lf 3441003) (lf 53328528744465)) (node (lf 1035923583082487970) (lf 1612349146651181126) (lf 117659287601196) (lf 1035923583082487970))) (node (node (lf 10805715085) (lf 417827) (lf 3514795) (lf 10805715085)) (node (lf 1261021641035644936) (lf 4228309023) (lf 3408193) (lf 1261021641035644936)) (node (lf 8265006124671624773776) (lf 123709622509721) (lf 3539315) (lf 8265006124671624773776)) (node (lf 7181017131) (lf 13355938164705535475754) (lf 123157516910646) (lf 7181017131))) (node (node (lf 46732801122323) (lf 1396149973036711974) (lf 3375385) (lf 46732801122323)) (node (lf 6107144219) (lf 1153027620231053472) (lf 3375445) (lf 6107144219)) (node (lf 3020234789) (lf 15101304989) (lf 105563317338136) (lf 3020234789)) (node (lf 3154468903) (lf 13503521126143666995246) (lf 123159664394326) (lf 3154468903)))) (node (node (node (lf 13221666949) (lf 62125695672361) (lf 1900760) (lf 13221666949)) (node (lf 117110136316053) (lf 4094009373) (lf 3195179) (lf 117110136316053)) (node (lf 14966579355) (lf 132506252353681) (lf 3539297) (lf 14966579355)) (node (lf 56628003282983) (lf 9445746397715736690848) (lf 105564391079976) (lf 56628003282983))) (node (node (lf 148437157003280) (lf 106114751766673) (lf 17248952545) (lf 148437157003280)) (node (lf 10256777031044749778962) (lf 4362592287) (lf 3359031) (lf 10256777031044749778962)) (node (lf 106113677910169) (lf 1540282755446358086) (lf 3309935) (lf 106113677910169)) (node (lf 1333088032240467976) (lf 130857454854310) (lf 100067638165556) (lf 1333088032240467976))) (node (node (lf 1204243) (lf 1387141674136125476) (lf 3162383) (lf 1204243)) (node (lf 119307280507029) (lf 105015575691422) (lf 3522881) (lf 119307280507029)) (node (lf 2886000675) (lf 15101272217) (lf 3219847) (lf 2886000675)) (node (lf 11678343330) (lf 7584194605) (lf 117660629778496) (lf 11678343330))) (node (node (lf 29138736029701) (lf 105015642742935) (lf 3522841) (lf 29138736029701)) (node (lf 1286173) (lf 178126521409540) (lf 3539285) (lf 1286173)) (node (lf 3557138469) (lf 1826911) (lf 126454038577176) (lf 3557138469)) (node (lf 7449600047) (lf 62129722499121) (lf 131956428636256) (lf 7449600047)))) (node (node (node (lf 92918464454789) (lf 62126769446953) (lf 1941725) (lf 92918464454789)) (node (lf 117110136283269) (lf 33538661785629) (lf 3391789) (lf 117110136283269)) (node (lf 1318945) (lf 6107619411) (lf 3457381) (lf 1318945)) (node (lf 10846928735012546469922) (lf 7181492323) (lf 123156577386536) (lf 10846928735012546469922))) (node (node (lf 11678236816) (lf 132504104607889) (lf 3227907) (lf 11678236816)) (node (lf 118209782161559) (lf 4362592303) (lf 3506487) (lf 118209782161559)) (node (lf 106113677893777) (lf 122060287959238) (lf 3441009) (lf 106113677893777)) (node (lf 128104447402149) (lf 130857387475110) (lf 117659824472116) (lf 128104447402149))) (node (node (lf 82814444134824463330082835) (lf 1387141674136010772) (lf 3293455) (lf 82814444134824463330082835)) (node (lf 7969714099905612644488) (lf 1441187619047702576) (lf 3227975) (lf 7969714099905612644488)) (node (lf 93469629776035) (lf 12765570287955625000986) (lf 3408255) (lf 93469629776035)) (node (lf 90673421238059478307602444) (lf 1957999) (lf 1753174) (lf 90673421238059478307602444))) (node (node (lf 46732801122309) (lf 12282282134) (lf 3326235) (lf 46732801122309)) (node (lf 8117414157133615939732) (lf 1884359) (lf 3539287) (lf 8117414157133615939732)) (node (lf 99517413499043) (lf 6510338079) (lf 98966515908636) (lf 99517413499043)) (node (lf 12819243183) (lf 1657386792527724592) (lf 12819243183) (lf 12819243183))))))
set_option maxRecDepth 524288 in
private def p2294978 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x34c00c801b0b5614ac12486e7032209ba29ac42d0a670f04208452f854a10c4200c4230d0a0bb4178840103fe0b5c296c039048114ae12481cb05051456121850104b20cce2fe84b886130c2418383328a1305cc2bd4501848609c2265c2490c2d111e265844688ff132c23f446d899611b201bc509006d00062848000888714d422144fd8a6a14ca234c55108d1137e2a884de89b3155c347443d8aae10f222bc55508ad125626c84948947136425144638aa6118a22fc55908bd116e2ac845a82b315640ac44c58ab2131202fc51500bd129628a84fc809b150c02644858a861502232c5430a550d7e2ae835e83f315740fc440d8a9e1032231c54d0819117e2a5840c879f14bc1e7445b8a5a0f3a1afc50106bd07e625281f882b312140ac405f88ca017a026c463009900de22f803688af115c01b444588b600da000c4450001110e2218000888f111c0004617851e185a34fc2490d3d1bfe1f286a28d5311ac22ec45d006d18a605b846780021aa4233443d887a000200fc01f038914c603480fe8993136426444c38aba130a272c409074d12762ae862888f701bc304443f81e2000421f847a86030c041f784e50aae14c2224c1d30602112424e46fd86ee0cfa339c67304b11bee184830b03c510160c181c4868302fc1a0430386060c2420246f9807600e416b445d8a6a117237bc2430d71124612d849103691bd618c83268d2709f413d80bd0d251bce16982d1007d13ee11d867086770c6419d437981460ddc1a1431f863e0de419b44db8aa2136a225c44b09f51bc611982ea8c570964315832688370f1c20d46ef854a0982274c4e9060112b603d84ac8ddb05cc0dd44ad81a612b412c46eb848a0a3412c467784fe09f410286768dd30ad412482dd0c2a1b72373c0ab014e1822372c1730d051b8e12d867388160c9a248c67309211b861a684148dbf10e430646dd815e09c211bc237045600fa112c225094f129c01b4477824e0e4a239c55308e5114622884768db70d4c20a445988b200da25bc4ad01a5114e25b8453099a0b8236cc399075d1136157809d04c9045e08b80f483f7113424841d583f6075236bc1a904f5184600380610c2209fc102827c8d97101c36546d5860a0c0c211448f8aa6123a369c42d0c191b4614886d089cf139c18046d1824a0b82367c0bf0689045609880cc80cb019408a46cd87321b2e1eb83a683b7076c14146678cce0ea2364c35108291b1e1ab84148d8b0a9c21884228d8702fc13e40c1818209fa360c07b0651036606c81c48d7f0f7421141a5834a09ea35ec28f05bd0b0e0ca82c304dd045608a80f488eb145423a460b84fe09ec05182b3019a0b7430584728d7702fc13f46b9833209ba35bc199036913e603d825e831b157427c4189831200140c646b5828608ec17746b380aa00fa358c0bd007d156e15e82de847f156c2ae84aa845f08bc01f4231847e08c401f46af87ca0df421546ad848a0a3412b46ab87320e9a354c5570879054618883fe829b053401c81508d4f011402182e48d4b0c6419c46a387320ec2350c60704ad13ce2a984f28d3f0b1c138469d87ca0fe2347c4e50601120e04e868e889f113c241469b811e0abc1324699899a114c261828488931124274469786fa10a234ac08f04c9194e04382648a4b194c2924693834e00fa348c62b06510246048868f86e60cba346c62b04b9147e1d4851f089a12c412f4269855a05fc134468b82fe1972240c55909011a26331825e8d0f0f6c21144e18a6a138230ec61d075506060c0865c8d0b10c420946838486096a340c5dd0cff0d5433ec431082919ee121826e8cf3069c13c4677822200fa33ac1a504fd09e616882788ce7113425844a18a861282338c22d007d19be29e851b8ab2146a336c17d04c519ae15282628897112c288466988ce11e62ab8478893f156424f4667880e0ca2332c08304c9187630e851a8cc30a6c33082550cc717f4267466185360b7224bc557092d197e2d5865d855a098a20dc42d0835152618c8399081a152422984ef065114762a9851c893311f429a8498891314d4244465b8c5a0b8a30bc2b50c2d196631d850c8caf184c245465586921052329c55d0a75194616384288c9f12dc2ae846e8c9b00dc18084590aae1392325c27b04fe046406345138a2a144a324c355082d191e31d853a8c6f022c132462d8c5a156a26bc4d70c6e10a2294c5530a51191615282648983114426046438536190609582e08c7f0d9c095838e8c7b1084132463b8aba156a31cc21f05c9031608a8065018918de22885668c6b0edc2f146338ac212ee2a984ba8c630ce42b0862f8aa613ea316c55d099912d622884b4895b12b42ac84708c57075c25946298a921032313c4e308c300dc22484608c4b05ac12b462382ee095a310c06904c9187e0b9825689eb0d442ef41e582620b820ebc44f09e905760f281e302ba075a30ec559099d186e1aa84148c33157429246178426066416e826f0c2b1334309c55d096d184600481af00c209fa307c003000e062a306c3c70825182e2a984d08c13000401b843d0aae1162220c001087f110421f4607896218162a1851e8c07090c12c460188a2135a278c55909e117fe0008301087e154427344af889612ba2fec5590959129e22b8555094d17ee0be818500110f0e1e181a9038d) (q (ReplayFast.packedGroup 6 0x123c28981b50a9e063c2c2827f055e028c132806902290ee6216842f0a960b7c17286d1051604c42e0858b02a6026413240c3843e178409882b9082e0b94268848f036a063c13f827b01860cf416a82070771150634b85cc8a630a3410f85308a6f0d8c27445318d5a141e2fe84cf09fb0ae416f44bf8c5a126a23dc13302ca05c423d44ad882a0d661c58358893f0f8c26c449b87ca109a24cc087001110fe22284df05f50c3e18783fe876f0a9c34343338666096a12ac37b06fe1932026c01b025e034a005c00b0ae201341638254851300640db42558a9a09542e94029842a00a40ef42558bba092403b8259095612cc30984c30c7611d435c867b0852109c0c783df04aa0a241db85b2851319ec0ca869f0156029c12486b90dba0a4c1418285039e0fbc27e835d0a0e11f41c2828901e110061ec85b484ab092403b8259095618ec21486130cf6064434f80ab084e1b7425881fb096611d4261803307c6095414582a905060a141ae8401070a1414283849708ba074c10a801b02d606ea200c42904920a141ae869f0156029c144857d01e210fc23e801908ba04bc2564255849209642558613096218140fd842307a216ac0b582548513049c2a9425980f605cc12d425587560bd4020801b044206ea0b6c31d064d0136026826b080103a61ec8422809b01342dc807787ba1b12026c54d0aad00ce0ca83e704de18cc213400b8016090c14682b5006603a40b6817f0b5a11240b584cd04aa184c261863b00e601dc026416d856a12ac2fe8613099e1b7435c844905c20b7c2d785b30262087c2d8810d0b6903a6146856b018b112426785fd0c4900ce146824303b20314074816d02fe161c039825502e200ca0bfc07b04b105b615a84ab0bfa184c26786dd0d721b4417082df0b121634098821f0b16163c086c34d0a6903a606281d9056a0a3412180f705621afc217842d01d204342668613098618ec34f867b05060a142148427014e02ac0ca8191079a0d7407fc0f10932074a074c2b5051a090c03d82590bfa133c17081310bc1031615a828d048615cc062856900fa096425585fd0c26133c35c82e105be15dc095821f0aea15e42178304818b0ad4146824305621afc2168579043e156c26684cf098617f4142825901d214c2026c69f014e10fc0188040805b109c14481f1079a00dc29b83ee801f05fc131400b809a003c158800b0ada031401680990205031615880fe80170ad415886bf085e10b4062800b005a040c03480990b821714098821f05ca1334268861308e6010400d80d2818b10b421782b5018a103c0a981310902087c17284cd0c26054c09882b50902087c17282490d7209bc0c7816c89030ac407f85c482db133431d842707be18d20a9c2b10b8203fe34580fb8ca60022062c42d085e0ac40ec80fb097212f425f8613097613140fd8475099a158415a824901ee09ac213842906ee05b4098837d06fe0dec172821d041a087c2e285f3006e117424d847d09020a241e681d302a6002404380ff018a0d0a240c0f100b6029c066416d856a17dc10f83e707c60b94090812d006e118424d84e904920d7414481d3032205540da410d8bd215042f640fb856a092436e842d085e1a7c05180fb0bc204c4172821f0bc903ee266863b08520ddc1a185de801f013412482b501f615b42b482ad001e0a4400586bf085e10b42ba8579043e156c2668613098618ec34f826f050a10a4086805d03220df431440fb809a0764007800b0aaa00ce15a82490b0e0a4436884cd0c26130c31d869f008209bc1418427014e00cc0c883cd0003000424d81d2809b03ec07b8249056a01342b5856d08920abc26686130c7605b4217855882db0ad422484cd0c76130c309828f049203dc21183d109021a7c24f805d021205b421f404d809a0abc2dd452b885a0c161e08412809b0ad4182842f085a152c26684d30c26130c31d85ab056a0a3c29582490d721b7434f84270852029c055804c860b0ad4211855d0c2612ec266856108520ddc1ec8305072a152a2aec2b504921b7435c869f04de029c05581950aba16aa1dbc5b507820eda2aec449099a134c261863b084e013421445598aea1a7c2148481021a0df41bd805d08f303c433480b6809b03dc109828f09020a0c074835d039e0404078802708fa11e427e845d0a0a0fbc00d812d009a0c441c2454b889216c42da8541826218e224fc213051e120416f80e9099e040424f802703bd1206109828f0d320b7a224c2130d7903ee135854080830b1c124854b0d3d003e224856d0ae615a412482b5055a0a4435f842f085a1a2c2ba857900120d9c095821f0ab6015c26684cf09aa099430984c3090213c4289806904de0a1407d832b072606540c880eb0082003c3044449889215562aa85848aaf0ab435f444983b2161c12482b505221b442668613098618ec141826f050a109c0f883cd032203bc2244555824a0ad436884d108e6092426686130aa701d406980cd0032006c2a5c54b04dd153e09280750bbe17841b3811506f20e3a2a0c5990b9215c42ee85410801152e0ca854e880315342e985bb054a10022a0c54b0a82161221fc24905060a1421481cd06ba10fa2a8c1cb0c11153e0c886e68a9b10c42e9454b85220a3c2be4543839a0a0a2a0c075024a0ad417084cd09a2184c2618473019a) (ReplayFast.packedGroup 6 0x18e60b986aa87fb0f1420943af875e0ff231ac3d707f5187e121861e8a4b13c419343af8a4a0eba314c5290ac216ca279c62909e61bcc09a867105d518a609f823b05e1189621786da80bf01ec02f4617893a12aa273c0af00f6139a308c42f0d8d104621784108c17049c066442184ca108420a45db86920cfc1a2811b070d0aee15d851582460b8212dc319063a0ecc21e84dd05f108f60bc825a845f08f411744e7857a1452138c243057a09c2204c0150141017e0b9805f0812101c348825a89bf0be426f84e680bf05cc02f4071803201c4069424d8de609ec13e81ad0d6102a605680a90c11092e125824d0879144623985108b670df421245b185460992208c34d082116a630880a081f703ec2be42b581321602155c2ab0569141e16382490d2e18cc36e44f38de60bb2194c4f30a3a0eac1d28161080e09840348328856f03bc2834107856e041c170439d849e0e7422f458b83ea07b40da4107820e0a12161c24905850b1612480ab058915e6273839d088115de26c82cf09fa19322bac20d057e0b7a2b6c51b09e20bd40ba866687d70fac2134167873a059a2b5c3e1075d1006178840105d9058e0b18191036915a617c83b28abb00640ba81ba858b0b1413845598572087c14682de8aaf08540dd45558d7e16a20bfc24502fd0b3e16782cd08b1154e1bf842882cf059c1d3412982520e4a24fc3ff093e0c4422c454b82b609ea297c2910c81026604c80088a470d8c1c743658d7200b21afc15b04fd0d6e18d80ef06ca0d6c1af4505887a14141c2435b86360d6c193450786360d8c1bd835e88cf119c05c41dd86fe077224fc49f07f50b2616484fd87ce109a24cc3c109b10016002859889131a7c3278114856b1a2c1318265030e12620d0c2b504920b842668613098618ec34f826f05060a142508429084e029c05581f502ae0d7407881a1091211f2173c07b051a0b9a0a9c28b051e0a4413182650b2215ec00a815289430ae424d4449854e1202200c2d304610f061e9839b074d096618d8363064d081e1f183d307f50776165842883b70f9424d81b98c8e0fea015c20707e1001600285dc80170ae4224400785721b42002c00b0ae2001400381b9080213f420985d302e600aa02fc3a90a46148425a81d704b6102c360402b848a096425584c3096218140158209048a17942d583c10526178c17783990566076c1d3402b848a0964258860503f612ac26184b5096601ec0dd84910032006c0c785e50b5617241e082930bc60e641d383d108460aa42c2827b05661034141831b00bd00a60b584f909621284259802903be0774015805e89fb174c1db82a70ba2120617882ed05a608da200c5710372100424082170b5512062b8807b000e06e42008173090212c42428605094207ec259841302e606ec00d8019036a063c2e984fd05160aa40eb807b0b5616141eb83a703ba101c02f8365064d13f61f9842307a20fec1ef83c90b920efc17e8415067a09fa240c24504b50296159849a80bf01ec12281cd0396073c27384e90882118418e80ed014a017a200c0070d7e0a9c2e941b9800e06e427e828d02e610020dcc1b9024a0f7421182b10b09100615c84f90cc60b7a0dcc1b9053601ec173c6eb0bfa133c15c82e083730f74211828b0562142415c81b909f1001e03d8431085e10b400385db0bee0ae4375828d026206e633182e0800f153403d821f000d030e23284b0810f0afc1608444800f1bac1468506800b002c00280c30b76001c2b885c9010e0a2c15682af09fa0b9c0928584810f06e4211826304ca058400a82b90902021c109830f87ba1002043c2df09a2123c0da818f061e021c3254481851e0a4420083db090106e620a834d03720a2c15682af0a960b9c27ec2130b550b9e17384d1091e0c3a0dcc42307b21792061c005001616ec06180078372155c00382a50ba5001e211826304ca00540c5830d000e056c050827f00ca04020dcc5b70b8e155c29740c38ae2172406185ba818f0ae434b40c38186031c145821f055e13f4268848f0371103e0b783a68373087c18740cf837606e40b0818f04ce09fc03480a3019d0c3e2c2840f024a01d42a740c7843e108c1e882b9018e16fc35f85a508921334269863b090a1a5c21485c106ee0c3c1ca40c7843e098c1328161002a154c268848f036a063c13d827f02320184063455384ca0ae422486d10b5616140a9c68b0931030e0a985bb0516087c15682af082a0d342a582e70bc2133c28d84f10b0a16ac061840f0d95152e09881250b15054e10f83f3057216ec131841504ca05841a68069002a054c2688473091e06d40c785e104fe028c08a415385ca1b442a5813102a6162a002c42d000a17922a7c1b5031e182a240c4810b1d001600580050a990ee633783fa818701d41b38326800b15c42e48005043e10bc2ef85e105720df426b83b8800b087c21780c30aaa15640b0854f04c6099c098828b055e01a42a9860b09a211cc08a80a304fa08140d78007000a02822acc2b90aaa087c21783b9099a134431d8473091e06d40c7827f0146126c2fa811500d201d413282af0b19155610f85c307ca0ae4213862d0771030e20780c28aa70ae41dc454f82c217040b7865d0b61103e0b085bb02de197a061c335043e10bc21880c3081e16ec2f0813105720b9426884d508e6))) (q (ReplayFast.packedGroup 6 0xf941cc81070572091434b85670abe158c264851b08be119414184f306421a8c0f78157033e121c24b843d03a605e41e042c18b76008402c82790c3610b415c873b0d2e159c30084b50ab2173c35640598b32008420b8415085a09ac06582c100b216ea160c021017e1b3c1da827e857f02fc0288707056b020c0498008808708540214279817e19c413e4051817e038c07080510ced099e14680c70ace180425a87270aea0b0423d86ac846b0dec29140678cc61c9a02dc17b038a08a411a803e8043178402d8067004106f621585e480cf019c041809301ae19d4004406784ce17ec05d827d04fe06f406e83e905a9008602d802101ae19d42e9835506a21ce403340218042174a033c0f30b750086010835509ea17741be80a3056900862e9805b0042019c31685ba81e709e42ee406784fe069c15f803f01e6019a010c05b0cea0024010858701ba09f416ac1110e5e0b522c3c05b0cea0fa401080088adb1c642f943e98c8e037215fc0230276037215ac56d0d4902d621382bf07d2095202dc5d30bc2166402d835106aa167c39e80b50d360ab42c385ad0256084c15a459f8d360ae427a837d0b0a0b6e09582da816b099413180830126035c1af800880b7174c05a805b0b820d542f483510bde0c642cf85f5048a05cc1cc86738c2e1ab21edc42d07b61b3202dc05b0b7518b6339873f02560d4439e80c70c5a1c9a39fc3550b0d19ce1a88278837717f4278867280b70a341a881bb0e7a031c2b38601096a13241aa805a8e7b0d542f341bb86a202d42f185df048a031c18c855f0732117a021c043037519760c380088a2b0d9c03e86f485830b0428a462f86fa19722cdc0c70b11021e2228087041a0b9202dc59b048a0ae439386ad0dd60a1416f817100b511ee23d86ea8bb3055416f43bb82460e3a083c28d0b2502d61dd81070a56174c34d85e106aa0d442ef85dd0b3216142f2837d063204ac10f80b500d20ad413241078776041a2b6c62f0ac2031a1ddc1a90ada0eea083c351020d09e62ef858506fa09e2083c73d0b82167c2ec852b020e17da331c6630d591cf62dd85d30b320d5413580cb0a56016602c873b8be6041e2ac84cf0bfa05cc3564059851a09141be80c70ace159430084b5099212942ba87270ab2041c09985ed08ba1a9423580590dd51ce60408737811a002239ac2b90e6714bc31680c684f30c6413c471182d61ab4331800a8883091414682b9050a131c26184c5095e13342af82570aea0b840ee84410e21191e09d8676869702fc1a58647001109e603e80b480b7016c0aa41ad8e6206b413c423b835208ea398c143026e00fa397c03b029d0d1605f8345082e0f1417f4533886e14ca396c2fd077d160e14685828bab0a342ea4583852a160a19fc2ff067d005e1968017065d1cae1e285988cd30174078866901711ca629a85e48e4f0ae414682e08e4b0f143244723885e1b820aac12302a904a61888128888f111c2714721830a1c82236c46d0a6d0b9e09882e68e43024c130471f82d6097a0d2c2d503491c76099846084eb066413a416d849205b2204c2a504c6102413245b1811e16c20dbc173036d09be12182bd04dd1ba609286e88e3705cc35086388e330f942dd8719077216aa38cc2190b550ee61eb83b909e51c5e1a682fc8d6f1c5c35546578cc6180a1d3c6570d6d0de6309863b04e2078e1bc842883c3078c0f083d102c20e9a2e7c5a302e617122a0c5410b9d15b61a882fc82db0b1c137407980f215b2036c06d02d9068e24381a28e2f0f941dc4715885207dc21240d1825e006c06846e389e21b8a220c17102ca11021d9c5610851030e1cc81990dca030c1d9471380460372014c29f0051096e203825a803f08d400f43b788660eda388c133088915ae18d831d088e138c27482f90ad50cce121807b066609ca387c4c108190c7e0c6831e8e1b0f1c20c445388a619ea385c4d105c9007e0c1801e89bf0df41bd84de8de30aa4366c375084513ce0bb86cc87db10c415484f287c30a9c37843cf87c2073c1e742bf857e0fb421340b582560d9c05a4709858e1a5a25fc4bf05c50ad614580c70572196a0bec581055e1604329826304ca05f415a442b86320df40f383e5031e10aa314c32f0117022c0044553859e154c22c40b5816a0e3a16dc3670d79079e1f286290d45055609982db050605540f386088e0f06ac13f4705804a0392008c0e1002203921dac3b505fd1c0e03e80730ae51c06015827a87770f141dd46e7878a105a102c201040a057a2bcc29705090e6e1cd8578847708ec11686f3007e0a0605e82808a3f0374034825c87ff0cbc196806905e6147a1d5c1ed03d20ec21c8c173075504d609f8135007d0116022804707fd010e023804307211b6e12182568db30d2419746cb86921b1620b83c50bb70bfc2ed46c18c5a079235ec4290cb20e3a358c0a3068506e60dc8426874b157c28d83a48367090c30084b5098206cc16f46998c7616ca0d9c26f0366095a25bc4b704bd1a3e27282568d0f091c21e43e787ce14961f1864c877b0f141de40b58a4a143a02cc059016919c61a1827f040a047416a466f87ca1b62333c3f5084d18c625d85610d2d10ae13d827f0566028c318842a8cbf06a413f465d86320cda294c5290ac2126a327c371065d191e04a83310026038a320c3110c99) (q (ReplayFast.packedGroup 6 0x89a02cc37f07cd01460058570806b17f43714031848e02da00fc3a70d71002e2f085d30062002c1aa81570b75002e018800b003e0d5439286c50b920af401a85850c86133431d8697057a190c266863b083601442f8403586aa0242018c5dd0ba600d41458059057a002c018812b029e031420d86e7022601fc16d82ad06fa16bc2f985f1043212fa03fc5bf0b8a01fc2e14113857a0bfc37e82da81e708641eb81da818b0af41a880c48063016401a80cb006216ec02ec2af0b0900c615e8030806b002c01a8059057a0174095814f0b7501fe3578659031d01762dd8059057a032c018c2430062025406380b10ace180425a84c90dd601fc0794031851a0af4121805d0956133437586ad0e4e0aec16f807f00de04cc0aa84c7098a12ec2af8271006209ba01bc037084d01761468243057a184c261863b04e20a140ee842900ba0d7423c40df80fe0bd434880de81ff0dfc1dd40f3851a1c9c2ec86ac806f0b941c981ed006d02de03781a4806300c405b819b0d51038609982e500960e4a06fc07f047900d633686650e420022018c443087a11ac05b80350062154a04bc6ad047e031a02dc3e50771016600f85c8802704ac14e82e08017178402d800b00b2004c0ab85b88027004c005801f0b8e016c02c82c70122175c2cb85c70b061a5c2b384b50c3d004e005801f0b8e0b1c0058597003e016402d80df0b7202442e38583002612ac30f40138c2618ec0f185008017007c0058595057a016c02c80130b3a1ccc048857a80270af404880df0af603842c9400b8026016c02c80f30572024400580ff0e66025c2bf40ff8b7e025e04b82ad04d2098431b865c8017177c06387330ace15f4300800a81e7004c02d805901e6024414682bd0366159c063859b084e04ac0b884530be6066429a85f081e7004c02d8059003e0ae407f80f30c8503fe048858081e7133431d85408027016c02c801301bf025c20a863d0db1004e02d80590122007c00985b7057a037c26686130c7603ca06fc52f0afd004e00f805900b6172415e809101fe004c2c685350b06163c0d981710ace109a009c2bd02560a6c17084cd099e184c2fe82710c06028c034834306620e1c01c811301be004c01240ff857a1bdc25c86130bfa133429785090d59038e320830081c30a3409582e106f2133204ac6310a01016e2e9859900b2016c07085dd01fe025407181230e5217e2091c36702560af410f82e509aa144c2698485099a18ec103837f06f60e4c188857681c70af40cc80e30a5d03fe15e84d70a5d038602d8059003e172c070837b06fe0d9c0958415085a174410f829105720b8c26684d50c76144c21382c907c619041c940e185720b6a04ac42d0829016e02d8584811b048c0b6405b837a0af402c805b011a159c21480c706ee179c34d85bd012a17b429a81c30bd5025609d8558811b092415e860109821ae42f585350bda156434d85bc80b7016c34d85ba80b703841be837f06f606f415e80cb048602342b3842702e2016c34f82c30d720254206831d08f2110204ac3cb07de14e404a817300cd016e14682bd0486016c25c86130bfa131426686eb0db60a14141857500de05941e680fe82e30a3415e824300b61564298803307c613340b281710c26130c34f82850506017400041c386ee0eb419f40e1837a0af402c82490852159c30084c100161ae4070808d03861a542e185350b89070e15782b10b49038615e84290ace130434f80a30c02087c2ac82e5023e16ec04780e0837b007c2c0801f0d3616dc38885a7056205cc29883db0ba1069618e862a833f06640b64037809600dc33384a9044d063e1be863e829f0a6c03e865705c104ee26686130d621a7a091c4bb076503ce0f1869e808f011c1c9405986aa01642f040e38c2a05b206ac213053a0b7a02cc5d300b20d442c282b9018a1ccc2f340c58a5e1354289863f06fa177a04ac1230e3901661aa85e10b32007c2e9805906a21a6c15e85df0b761a5c2b3808d851a06ca02cc3510b9a1a6c02c85ca810b111c17d405b8532031202cc2670b6d014624d85f2804305dc12f401f8042016400f81570dce105c17f86cf0bc20f1c2ef85e3037a177200fc5d30042016437385e10b760164010801f01e619240e1827f01aa193a00fc08d00b20084079864900a20f1c04280bb017a177c00f85e30bca079c38c8009031e016a00fc649078e021405e85df012a039c0a785e30bca079c38c818f003d02160718675010a025400440f380b20084046834501e5023602c8021011a008c048802100b2074c09d80a3045e177a09dc6750e7219dc070408d80420244010805903a607bc05e80a3033e071c01f813b01ce02340d28008838f069c0e38229045f0df40638565094a08ba114c5f10ada016c11484050011071e1e381c6845f1a942ee41ef81c619d439c4051817e014433a80850695074e028808103a5071e11781c683a702fc02886750e6d067e05d808101c5041e122867280b31784010805902ae041c2e94157812e108419741078042016415c8415085a1a6c08382bf0bbe0df434b85650a26055c34d8584820f0ae417f86cf0b32041c1be86970aca144c2c281578c7e1772083c2b90be217cc2c484a1043e04ac148865a80b3174c02c864905821cac02c861b085a0b042d1802104f216742c9826b0b42) (ReplayFast.packedGroup 6 0xdcc184842281c305ac0da40cf8442083c326405d8596017414240c7848a05dc1498256800310bc000400b885e002a062c25d0a3a1392059c349065902a619c8337016610fa043c363064a021a04bc3dd0b5502560e581f8811b0d9c07c408787360ea2033c24f0a85005e00b80cf00ce1c8c365406780ce005c15c8087011a025417e86d3015216ec14685e103ca133431d84a1018e109c2f883df03520ef204ac5c90b76177c04a85e0811b18940674067819e005c31286cb01c1005e2cc80c5002e025c06783490a6a176a00bc087012e0ae406280170b7617840b98066802f033c2f283490906161432a841d065a005c179868b011a16aa062c723012d02a62e285f30bee0a34074409781c200142cc85bb0bbe17741468173012e14c42f085e506a60dac06280a90bc503a636080c680cf04c403340e1819e177c31285e10e6a03562268584819f00142ee40cd80e612da00bc0170c5103161a98532816f02fc32f82fe816b0d5c00540a987320ffa053c3990e1e1ae2046c16f07ae187406a408b88460c1c19640878ae20b6403fc611001501c604f808a80db18ec27e405d821610a202cc3190ad5011e1ea83ce80670b340194037858e0232016c1430e25004e152866c801b126c1cc83a4800b0014009800d085e1832006c04700260014016800d006e104402bc3c50bc500de002801300ae15c4146803680af0d5c37385e2801b00342f1402d808e0e64002828d085e1b1c37085df0ae20c640164047800a004c023842f00a30ff42f1404780261b4c00985bb0bca060415c80f30b5500de2e484e70bbd00b6122861702fd004e2cc8005005a00dc21780510b0a004c2d582b1008d004e002828d02e613e425584c3057209141418285095e13442ac85e5096a01ec1c580c503960484096846108ba142c281847d016e041c1cc85e3087e14d4009834d0bbd0146016828d006e05cc27c84ab09860ae41228283050a12cc23a807b024a03b407780eb0cc2083410e845900e210f40e8864c805b00dc002842f005a16ec15c8051064610bc02c80570b0a0dbc0744057885e011c06580f700ae01742e44057824a084c26586e900ad0176295826504c600542d44059855e0ab42c285ab024a01d4109816f05ba13342688613091e153c2e482490dd21ae402bc5df021a178a016c005085e16ec016805185160a3c023c0470b5500b62f2821f006e00141c5802d0b920af42ad84cd09a2184c261863b091e157412482c502da1a7c21486dd050a0644053835d0a0900b62f2821f006e0014217841307921b841d685df05720c6401682df0032006c26684cf031a18ec164839d085202a41c1843f0675011e1b686be805b087c01682de806f001421786c70ae100b601684d0802713fc27b8319066e0e04009402d88e6123c067401386d21bd41c2400d83521b9c38b87010779001616c8323000a1782003c6fb06160c0c101815c800b044c028800500ba0d9c03a82b90262001c368400580a2044c00282b90262003403a83670026001e0168006801b04c414782e1099a133c26884d5098618ec27884730a26077434b8235001a09ac1328069019a19a41428287081609440e7832708da02e2006c131051e0b8426a8513046a133431d842703ba130c309800d006e092434f816d05060a140fa81cf0c42029c078847d08fe117429b802c806f17441ec814e801b04c414782e109aa144c11a84cd0c76109c0ee82c90c42149402381a102fa1652003c4d50a2604c409580fe800b0ae402881130016001c1b38005006e09940348047001a060436985b4808f04c4026821d08e61c2a01bc3670262088c17284d108e6188402680370b31001600580510226001c1b1836706c2011c01b800b000a002c0a6830f0169011e02384cd0c760162023c13103ca0b9410f803702a5001e09880070c4200b4353813301c100b626884d508e6144c02380d2801b15ec2c883db0b45001e0988155000e0b9435e837d06fe0dec310802d0a1a145c28786130c761144278842701a6033419581ed001a1114234805707ce01fc020830f029d015e135806d017100b60988155000e00b401bc2650cda098c0c0801501f500b609883930c42055417286bd06fe015c01b802d0b2a01fc0f681e9084e18cc0b6402d8262055400382e50d7a0dfc1bd820d08ba11f4187814f0492122405380f1010e04c401686bc810f0064069846f0c26130c31d8364806f04c4172821f0b2a00dc24485670abe029c22884f102ae034c006832a80af04c40aa82e503ca1af41be837f06f609ac0a9821f010e11a4187805701720454237863b0245015e1328263002a015c05080b5855604ec2da402d84920dfc02084b9097613142b080b50059055e1c982e50d7a0dfc1bd8211043e0fd41fb84610c1200dc27483a30abe074422d41558d7a0dfc26a851301fd053e2c085d102770dd421684228267144406940ff872608d4266863b01fd04ae1bf86bc81ff0164091403781fe00da091c31309da13ac26c83eb08ad044e00085ba81230304050406b83e60ec2000c0010ba5016621380590851000600580910ae617a409885d50572091439384cd099e130c31d85fd0506109c0f883cd0dd61ab40b4817900d605dc0004095815e0252062c21302d61a2416e40b786360c7407840918bc20b9c028407f894e)))) (q (q (ReplayFast.packedGroup 6 0x51c118840301a206da002c00501ea17240168598800b10b402785bb000a186c2ee4005848a172400281730d92174c2ef816505160aa401f8584809f005c2e981490b9100ee0b980aa801f03c407a8123001e0ad401d8570809b1aac35b8519041218ec05282ea807705c404f810b0bba03d4091800f01e201a4209815b0bca02642c283670076049c176815505e20acc2e482090272054412481150b32041435e837b0066013c1e9804c807703d4091800f00760024095817a809f06e424f83e301c6151428980f88077047c0b8815b013e03d409180f1001e026408585dd0b0a0d9c2f2806900c2055c2cc803b00720414088867705d617241048249058e1af4019837b009a0f8c1e981b8809b1934320804d0a2203e201dc0f501e205c4091800f0132032c03b8151029600ec027841f0265056e00380f48133056c04c410b802e153207fc2f500b103c60858264813f042c07f80f1013e04ac130417b8246098a0b8c171035601da0b8c17d002e042c0d585548237046c0204007800e16aa02ac1d900a900f60ec803c82db07640b8400f801e16aa0b5c1d90c1d057e0f085aa82bb0f842d54157830216aa0aac4810b55054611b85aa828b08ac2d54139846616aa09bc1d9031504d60ec8240826705742d5402f805e16aa095c1870b55048e15085aa823b13c428d8327080e103a08dc01b0aad025630c858b0416065c035809480e3004c152863700e217ec37741178a521bfa073c1f503ee19ea011c5c70046165a072c0e500c2039a003c3dd054e10cc11c8007076d042e15685aa820f085c31a407780ee16aa07fc68b0b5502c62778326810b18bc058808481e701fc2b740f18c6e0022023c39f008d02e605c846708d60e840c984e10ad103b622485aa81a300e409b811b002102be1be80af033209cc13a81cf09fe114424a80d10106092c16740eb854e16aa074c18f0cf901661cc8058813b0dec212406b83ee01aa033c2970af2019c076409b8436054202ac09d0bba174c12983730b560aa4218805508460f441498245011203fc36f85e481131c6c2cc405588620aa4074809b01120154004409d8bba174c154809c81870a4c07f409d886203a404e85ba80ab0dcc218842307b20c3402881890186075401e815f03fa0152061c2f105d6081409a40bf8262108a05dc1a505da02ec17540bd81860baa05dc1390461012e1fd83f903d6012c11240918122152a05bc17f0829020612480ea807f145403e868c8047020405b80bb010202fc1a3811d037a02ec04080bf03661aec0d38117004600fc08e810b0681008e011814501c902ee3618081805a005c2eb402d82461a0401680bf06a219e40b5402d8bbe0c6401685bb017a041c1cc812b010200240bd85ab0dbe05542f24081820e0e6418c802d0b7602ec33c80f30e62020407280f10b0a066c27785148257041c2ef802d0b7602f40c185ab0dbe1794279852107da19f40eb85850a2a066a016c0bd005a17ea087c0d901e212aa079c6790e62037206cc245021d02f606c80bd0256039427a812b01b202f407280f3033504ae09980d90862008c0e0815681e704ac21880d901e605b437982e9004607241e385e482db09f405ec133034e10c405e41338862036407981ad09f60ba414040bd817a09dc35a803e825710c4083861b0856177206cc1d101b1048e011816c820f045c35d8123007604cc08383f1025506b60e280d90046055a07dc1ad01f606d2058c32101620ce20e8c22d0e610126024838e839f102c1368338809301241c64175834a051c17740ef826203cc077813909f60baa0a6c4390299020e0ba8288805b020c05d802c82930a940b240ef8de6052407940ed81da03bc2ff41cb85d60bb409c84fa822704440e5409185a21bcc1318265082a04d40a48015022602441ac41cb840200fa0adc2a30ca5044e0ad8112803f0924163801e800310c400040b5816a105201ec03d0a5905960b28400838f066c20a41c3852e03aa0a5c38b029506f61c58386836f0e5c2f041b5872a17820a2c1450bc105260a485e0827304e42f04147828e17820d9c34f0bc106be18b85e0835b0c542f041ab86da17820d4c36f0bc1069621d85e0834310dc2f0419b86ae17820c7c34d0bc105fe1a985e0828305042f0417d885e1782098c4350bc1015e02b868501eb005c2e9405581ea00fc02a810081b31cc40d380d90cf1041e0988106805b00b4379827c82e30a941318645002a10c4307818b0812056c32a864a82cb059409b823081d7019c075416d8de61a4a0b5c73101c9059620082eb05a21cc2098c13100461bca0abc6f305dd008614f802081c3085c070415581e21464279410f852a0972061c2ed03fa043c35940ab83320e64121807b06661a0c0618491015e02ac25584b105f218640fd84e3075606dc00d846081d70a5c0754153853e1c7a0a7c0730c15053618285e2828714ac2f1413b8e0e178a099c23b0bc504c636b85e2825b06b42f1412b8e5a178a092c72b0bc5048e12685e2824306ac2f141178352178a08ac3ad0791044e1d681ae821b0efc2f1410b875a0bfa083c3c30bc503fe311860709e5018e031811681f704741c4406d859a01b207cc36708ed03ce17882ed05a613ea005c4310015033609380cc81e3091424e40eb850a0a0c07580ed0aa10046008870481d3) (q (ReplayFast.packedGroup 6 0x42a685710caa141c2ef400b802e174c00585bb0012177433e800d0ae2001c10b83d704920b1c01981b907c6004c04d82550ca2159c2af84c100f20102009c16f0a76151c29e8613092a01e408d400d800e002400b85d307ae00dc27a83670c8a01a4022400b80160c8c1218009000e05bc1eb801106e2018403982f30ac202cc38485de80170024003821700b6005c2a685dd003615c4364801d0bbd002600b85d3001204c405b80190bba002c00b85d3001204c40288399000215c407480070bbe007c152831900fe01d407782b30b92092401a8549098e011c0184009802e174c00c800b00e2006400580170ba6153400682a50026104c2e48263005a10540c281bf00120d62006c0190016005c2a685dd001a014200cc0170ba610c42dd80070b320064028401f802e174c098801f0096018c36a8020801b0b1c006402b800e0fcc01540458e1204742af4043895e031201fc07d048a036425584b1098618ec15b848500ba0b2424f403185ea019a006c007073209241eb849b022e00342af8563033a117c23280fe80430c34010401b80f605dc00383d70d0612ac25984b10c2618ec23a81d70c0a121400d4027804e01ac27c402782ee0f5c25984b103ae07ec302848504b203840b38107093207d40d1401b84b200c400d84990aa5008e025804d01ba016405180270d4a008c0ef401d86320df4003821702ee090c06f803f00de01143768163087a137422a82fb003a18bc2258042808b0c641be848b091a124c0c6806d0a36144c0548087009100fe12181770dca124425584b3096206540c6851303f6010c05440098182002201bc045007e0992010c1ab006e008402a406581b604b2031c1ab00c5016602680dd00ca016203fc00f054a10c403f80010396017a03fc37102fe022a039c4af0a3a1a3a035c2930b75017e131864502d6005402f403d809600f421140638096108a030c1730d420e4202fc0f70141016607e858480ab04042c2404f827e1612026c13d0b09012e1548584808b0a8c2c2403f811e1612017c02f0b0900f61ba8584800b001413d403b80e6054a01bc1030b0900d61248462804b01d41ad4023894613fa005c00b086200941318161001e00d400185e5009a008a01ac00307ae1792012c2a50017005c2cb400780061792000c0030bca002c01a8001004a005c06580070b76014400780f3054a105436483d70076172401b85de80770a94132866b0126035c1af8136806f0df418c87090abe15942b0839d094a0ca417a8084800f00d40008025016a1b242ef8023000e00ec1ef817305fa01440018293048a00fc2c2813d05520bb417882b303fe00f40868697026a0b5c2b3805304ee12d428f400786fa0c6400382450b921c2401b80df0aca064425280848047049434240018002009200cc2450185000601a8017019600042dd800f01e60a941eb843100320132000c399004615840008319048a118a000c32300021b242ef402387ca109c1598425013a16cc00b8323000201141e983d7058e0b24011837f07ca0e6426f80cf0c820eba011c0230d9205742ce404587ca10941bf84270b66012c31c804480970e6428c851d0c3214fc337806b0d3a0be41888626808b0f9427986ab02f205a4022853b009501161cc86190cde016417c849d0d0e137201dc1070d3214ea01ac0350bb900e609c80eb05e100d633f807e806304bc02280d280230a6414f8010804b05f40e3402180c606d200fc1410b09006e07383fb03d207ac33d400781d603b439882d1028a0baa001c0170ba619f4003801b0b92000c0a180170ba605fc2ee86df0ae2166401d85bb003e003a00dc00702860e6400b85d30872105430680b7031e16642ee85df0632006c0108585007216ec0b9810e8043050415481a901f602ea00dc0170ba6001c21c80b70bba18342cc80030ae201d403d8020803305840bb866b0b75001e00386d30b31001e00185710362005c2e9843900320cd432a8143003616140108007048a0a4c04483d10de1008600b85d30872161415481430bba06c400185bb001e007c2e4866b0c8a10040488098803f05bc1cc8199033e0b1c12484b9097a029c03c846504b607340ac401b8286005c2e985dd0362000c07b801b0b76003c0b6816f0b92067c00f8297058e12e410a84c500f2020200dc07506ce049c0b9803b000e017c01a8021053e0bd42938471096600c40a7844f017204240464019802e174c0a680250b7610e400180070032161402a83230959006603985df073205cc010829f095612cc25880cd08ea075c0fd86050032006c0a78515075202b417b809509b61112012c1b1002e174c001800f029a009407b85df009e05b42e4404f82de066405782c7003e092425c84bd042a13140fd8083038500e607b800f000605b2012c0170ba610e400180d50959004602a8584800b02f413e40038da610b430d80f50bba1b240a18003000a00442dd82430b32177c18c82c7014d00462ee814307321b242ef83190b6219142c2806904920d9c24e80b0800703d40cd800504d6106402781750df2066c20c804f02ea051c01c800504d6004400186c90191000e001802501c9001600281a1033603d43868419009e05d403080050336068407a81470e1a10640278175007206bc0db86c90711018637985c8807300e408c8010809f) (ReplayFast.packedGroup 3 0x174c0028131016e00140038009042e0f5c2ee801f000215c401d84ab0966075c01280288017000420a817f003e0a9402f4005801a005c2e9800b000e002410b816f03620f5c35b854d0b920a9433e866b0c8a001400a802b026e048409d810d067a0bf2006c017001a0c8c0038009042e16ec02d816f07ae1534008865500e6177c29f856106fa16cc34b809b0e2a0b2c06383e7087e0c7c255400d800e002410b85bb00b6002c0b780170a9a17742e4800d0ae201ec013400d882a13d41be80170ba610540038009042e016c032816f07ae0a4c01f804b05da0bc415986f300a61a5c011856100d2010a005c0170016))) (q (ReplayFast.packedGroup 2 0x1a004c1ab002e174c00280eb012e02fa000c0010b31001e04b803c8003015c00380010bba005c2e9800508620574159800f0b76002438183670b760a5424d81bb0abd002600284310072057415980eb073204e402781130936157c28d802f02bd001600280170ba604c400481b1001a002c2dd400d802e) (q (ReplayFast.packedGroup 1 0x179400483230002001400785bb02e6001c03e80d9096218141e084ab0c760b241228295098601742598513056e0d9c094864c800f001400b85d30862) (ReplayFast.packedGroup 0 0x42ee80f5000a0dc403b40018006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294978 : (runProg 5 (evenMask 217) (s2294978,get4 s2294978 0) p2294978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h36 h44 h50 h52 h58 h59 h60 h64 h92 h100 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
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
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u29 := (R (R (R Z4053 u36 36) u93 93) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u63 := (R (R (R Z4113 u36 36) u100 100) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2294978 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1169 71),Z2898,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z467,(R (R Z1392 u92 92) u123 123),Z3452,Z467⟩,⟨Z702,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3733,Z702⟩,⟨Z901,(R u63 Z2394 63),Z3963,Z901⟩⟩,⟨⟨Z181,Z1201,(R u126 Z3200 126),Z181⟩,⟨Z488,Z1537,Z3531,Z488⟩,⟨Z764,(R u57 Z2080 57),Z3782,Z764⟩,⟨(R Z940 u3 3),(R u57 Z2503 57),Z3994,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z338 7),Z1231,Z3322,(R u7 Z338 7)⟩,⟨Z535,(R u63 Z1563 63),Z3579,Z535⟩,⟨Z800,(R Z2218 u105 105),Z3829,Z800⟩,⟨Z1002,(R u124 Z2678 124),Z4027,Z1002⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z1335 u89 89) u92 92),Z3390,(R u65 Z415 65)⟩,⟨(R Z595 u92 92),(R (R Z1629 u28 28) u64 64),Z3647,(R Z595 u92 92)⟩,⟨Z864,Z2329,Z3883,Z864⟩,⟨Z1123,Z2807,(R (R Z4107 u36 36) u100 100),Z1123⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1182,(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z473,(R (R u29 Z1473 29) u61 61),Z3503,Z473⟩,⟨(R u7 Z716 7),(R u102 (R u101 Z1939 101) 102),Z3756,(R u7 Z716 7)⟩,⟨(R Z912 u114 114),(R (R (R Z2434 u103 103) u109 109) u127 127),Z3972,(R Z912 u114 114)⟩⟩,⟨⟨Z261,Z1209,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z261⟩,⟨Z497,(R u126 Z1542 126),Z3550,Z497⟩,⟨Z773,(R (R Z2141 u44 44) u58 58),Z3787,Z773⟩,⟨Z952,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4002,Z952⟩⟩,⟨⟨(R u7 Z343 7),(R u57 (R u29 Z1248 29) 57),Z3328,(R u7 Z343 7)⟩,⟨(R Z545 u67 67),(R u63 (R u29 Z1568 29) 63),Z3596,(R Z545 u67 67)⟩,⟨Z804,(R u124 Z2252 124),Z3833,Z804⟩,⟨(R Z1022 u92 92),(R (R Z2696 u100 100) u114 114),(R (R Z4038 u36 36) u100 100),(R Z1022 u92 92)⟩⟩,⟨⟨Z440,(R (R Z1339 u89 89) u122 122),Z3425,Z440⟩,⟨Z599,Z1634,Z3670,Z599⟩,⟨(R u50 Z873 50),(R (R Z2353 u38 38) u62 62),Z3939,(R u50 Z873 50)⟩,⟨(R u7 Z1135 7),(R u63 Z2817 63),Z4133,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1191,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u65 Z63 65)⟩,⟨Z479,(R u29 Z1503 29),Z3512,Z479⟩,⟨(R u71 Z739 71),Z2031,Z3760,(R u71 Z739 71)⟩,⟨Z919,(R (R Z2460 u44 44) u64 64),Z3980,Z919⟩⟩,⟨⟨(R u7 Z304 7),Z1217,(R u126 (R u124 Z3303 124) 126),(R u7 Z304 7)⟩,⟨Z509,(R u126 Z1546 126),Z3568,Z509⟩,⟨Z777,(R (R Z2167 u105 105) u122 122),Z3820,Z777⟩,⟨Z970,(R (R Z2616 u52 52) u59 59),Z4010,Z970⟩⟩,⟨⟨(R u71 Z365 71),(R u57 (R u29 Z1254 29) 57),Z3339,(R u71 Z365 71)⟩,⟨(R (R Z571 u28 28) u44 44),Z1584,Z3616,(R (R Z571 u28 28) u44 44)⟩,⟨Z810,(R u124 Z2259 124),Z3854,Z810⟩,⟨(R u29 Z1041 29),Z2753,Z4046,(R u29 Z1041 29)⟩⟩,⟨⟨Z451,(R (R Z1364 u28 28) u59 59),Z3433,Z451⟩,⟨(R Z621 u5 5),(R Z1658 u92 92),Z3708,(R Z621 u5 5)⟩,⟨Z878,(R u126 (R u102 Z2372 102) 126),(R (R Z3948 u36 36) u100 100),Z878⟩,⟨(R u7 Z1145 7),(R (R (R Z2856 u103 103) u117 117) u127 127),Z4142,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨Z155,Z1197,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z155⟩,⟨Z483,Z1511,Z3522,Z483⟩,⟨(R u71 Z748 71),(R u57 Z2067 57),Z3775,(R u71 Z748 71)⟩,⟨Z926,(R u57 (R u50 Z2490 50) 57),(R (R Z3987 u36 36) u100 100),Z926⟩⟩,⟨⟨(R u71 Z320 71),Z1223,(R u124 Z3308 124),(R u71 Z320 71)⟩,⟨(R Z519 u3 3),(R u63 (R u29 Z1557 29) 63),Z3574,(R Z519 u3 3)⟩,⟨Z794,(R (R Z2193 u44 44) u59 59),Z3825,Z794⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2643 u113 113),Z4019,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1311 u28 28) u58 58),Z3384,(R u1 Z389 1)⟩,⟨Z577,Z1606,Z3620,Z577⟩,⟨Z833,(R Z2271 u100 100),Z3875,Z833⟩,⟨Z1076,(R u126 (R u102 Z2793 102) 126),Z4072,Z1076⟩⟩,⟨⟨Z455,(R (R Z1388 u89 89) u92 92),Z3443,Z455⟩,⟨Z675,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3716,Z675⟩,⟨(R u50 Z884 50),Z2383,Z3956,(R u50 Z884 50)⟩,⟨Z1151,(R (R Z2880 u52 52) u64 64),Z4158,Z1151⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1171 71),Z2904,(R u65 Z21 65)⟩,⟨Z469,(R (R u29 Z1469 29) u61 61),Z3456,Z469⟩,⟨Z704,(R u102 (R u101 Z1933 101) 102),Z3749,Z704⟩,⟨Z902,(R u63 Z2401 63),Z3965,Z902⟩⟩,⟨⟨Z184,Z1202,(R u126 (R Z3210 u122 122) 126),Z184⟩,⟨Z493,Z1538,Z3534,Z493⟩,⟨Z768,Z2117,Z3783,Z768⟩,⟨(R Z943 u3 3),(R u57 Z2506 57),Z3995,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1239 57),Z3323,(R u7 Z339 7)⟩,⟨Z538,(R u29 Z1564 29),Z3589,Z538⟩,⟨Z801,(R (R Z2219 u105 105) u123 123),Z3830,Z801⟩,⟨Z1006,Z2680,Z4029,Z1006⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1336 u89 89) u92 92) u122 122),Z3395,(R u65 Z418 65)⟩,⟨(R Z596 u92 92),(R Z1630 u64 64),Z3651,(R Z596 u92 92)⟩,⟨Z865,Z2330,Z3884,Z865⟩,⟨Z1126,(R u63 Z2808 63),(R (R Z4109 u36 36) u100 100),Z1126⟩⟩⟩,⟨⟨⟨Z35,Z1183,(R u57 Z2928 57),Z35⟩,⟨Z476,Z1500,Z3508,Z476⟩,⟨(R u7 Z720 7),(R u102 (R u101 Z1940 101) 102),Z3757,(R u7 Z720 7)⟩,⟨(R Z913 u114 114),Z2435,Z3973,(R Z913 u114 114)⟩⟩,⟨⟨Z264,Z1210,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z264⟩,⟨Z499,Z1543,Z3563,Z499⟩,⟨Z774,(R (R Z2143 u44 44) u58 58),Z3789,Z774⟩,⟨Z958,(R (R (R u50 Z2567 50) u52 52) u58 58),(R (R Z4005 u36 36) u100 100),Z958⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1250 57),Z3333,(R u7 Z344 7)⟩,⟨Z546,(R u63 (R u29 Z1569 29) 63),Z3613,Z546⟩,⟨Z806,Z2253,Z3835,Z806⟩,⟨(R u29 Z1025 29),(R u37 Z2712 37),Z4041,(R u29 Z1025 29)⟩⟩,⟨⟨Z443,Z1341,Z3427,Z443⟩,⟨(R u29 Z602 29),(R Z1654 u92 92),Z3689,(R u29 Z602 29)⟩,⟨Z875,(R u126 Z2367 126),Z3941,Z875⟩,⟨(R u7 Z1137 7),(R u63 Z2821 63),Z4135,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1193,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u65 Z65 65)⟩,⟨Z480,(R u29 Z1505 29),Z3514,Z480⟩,⟨(R u71 Z740 71),(R (R (R Z2034 u36 36) u38 38) u39 39),Z3762,(R u71 Z740 71)⟩,⟨Z921,(R (R Z2461 u44 44) u64 64),Z3981,Z921⟩⟩,⟨⟨(R u7 Z305 7),Z1219,(R u126 Z3305 126),(R u7 Z305 7)⟩,⟨Z512,Z1553,Z3569,Z512⟩,⟨Z778,(R (R Z2168 u105 105) u122 122),Z3822,Z778⟩,⟨Z971,(R (R Z2618 u52 52) u59 59),Z4012,Z971⟩⟩,⟨⟨(R u71 Z366 71),Z1288,Z3341,(R u71 Z366 71)⟩,⟨(R (R Z572 u28 28) u44 44),Z1585,Z3617,(R (R Z572 u28 28) u44 44)⟩,⟨Z811,(R u124 Z2261 124),Z3861,Z811⟩,⟨(R Z1046 u5 5),(R u50 Z2754 50),(R (R Z4067 u36 36) u100 100),(R Z1046 u5 5)⟩⟩,⟨⟨Z452,(R (R Z1365 u28 28) u59 59),Z3434,Z452⟩,⟨Z626,Z1712,Z3710,Z626⟩,⟨(R u50 Z879 50),(R u126 Z2374 126),Z3951,(R u50 Z879 50)⟩,⟨(R u7 Z1146 7),Z2859,Z4143,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨Z158,Z1198,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z158⟩,⟨Z484,Z1512,Z3524,Z484⟩,⟨(R u71 Z749 71),(R u57 Z2070 57),Z3776,(R u71 Z749 71)⟩,⟨Z928,(R u57 (R u50 Z2493 50) 57),Z3990,Z928⟩⟩,⟨⟨(R u71 Z321 71),Z1225,Z3310,(R u71 Z321 71)⟩,⟨Z522,Z1559,Z3575,Z522⟩,⟨Z795,(R (R Z2194 u44 44) u59 59),Z3826,Z795⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2644 u113 113) u123 123),(R (R Z4022 u36 36) u100 100),(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1312 u28 28) u58 58),Z3385,(R u1 Z392 1)⟩,⟨Z579,Z1614,Z3635,Z579⟩,⟨(R u65 Z840 65),(R u37 Z2278 37),Z3880,(R u65 Z840 65)⟩,⟨Z1080,(R u126 Z2794 126),Z4075,Z1080⟩⟩,⟨⟨Z456,(R (R (R Z1389 u89 89) u92 92) u123 123),Z3445,Z456⟩,⟨Z678,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3719,Z678⟩,⟨Z891,(R u63 Z2385 63),Z3960,Z891⟩,⟨(R u71 Z1158 71),(R (R Z2881 u52 52) u64 64),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1172 71),Z2909,(R u65 Z22 65)⟩,⟨Z470,(R (R u29 Z1470 29) u61 61),Z3479,Z470⟩,⟨Z705,(R u102 (R u101 Z1934 101) 102),Z3752,Z705⟩,⟨Z904,(R Z2404 u39 39),(R (R Z3968 u36 36) u100 100),Z904⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1203,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z190 u67 67) u100 100)⟩,⟨Z494,(R u126 Z1539 126),Z3536,Z494⟩,⟨Z770,Z2135,Z3784,Z770⟩,⟨Z945,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3999,Z945⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u29 Z1242 29) 57),Z3325,(R u7 Z340 7)⟩,⟨(R Z540 u67 67),(R u29 Z1565 29),Z3591,(R Z540 u67 67)⟩,⟨Z802,(R (R Z2220 u105 105) u123 123),Z3831,Z802⟩,⟨(R Z1017 u92 92),(R u124 Z2682 124),Z4030,(R Z1017 u92 92)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z3408,(R u65 Z424 65)⟩,⟨(R Z597 u92 92),(R (R Z1631 u28 28) u64 64),Z3663,(R Z597 u92 92)⟩,⟨Z866,Z2336,Z3885,Z866⟩,⟨Z1128,(R u63 Z2811 63),(R (R Z4110 u36 36) u100 100),Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1187,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z39 1)⟩,⟨Z477,(R u29 Z1501 29),Z3509,Z477⟩,⟨(R u7 Z723 7),(R u102 (R u101 Z1941 101) 102),Z3758,(R u7 Z723 7)⟩,⟨(R Z916 u114 114),(R (R Z2456 u44 44) u64 64),Z3975,(R Z916 u114 114)⟩⟩,⟨⟨Z290,Z1213,(R u126 (R u124 Z3301 124) 126),Z290⟩,⟨Z500,(R u126 Z1544 126),Z3564,Z500⟩,⟨Z775,(R (R Z2164 u105 105) u122 122),Z3803,Z775⟩,⟨Z961,Z2594,Z4008,Z961⟩⟩,⟨⟨Z360,(R u57 Z1251 57),Z3335,Z360⟩,⟨(R (R Z569 u28 28) u44 44),(R u63 Z1571 63),Z3614,(R (R Z569 u28 28) u44 44)⟩,⟨Z807,(R u124 Z2255 124),Z3837,Z807⟩,⟨(R u29 Z1028 29),(R u37 Z2716 37),Z4042,(R u29 Z1028 29)⟩⟩,⟨⟨Z444,Z1353,Z3430,Z444⟩,⟨(R u29 Z605 29),(R Z1655 u92 92),Z3690,(R u29 Z605 29)⟩,⟨Z876,(R u126 (R u102 Z2369 102) 126),Z3942,Z876⟩,⟨(R u7 Z1139 7),(R u63 Z2824 63),Z4136,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1194,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u65 Z69 65)⟩,⟨Z481,(R u29 Z1506 29),Z3515,Z481⟩,⟨(R u71 Z742 71),(R u102 Z2051 102),Z3763,(R u71 Z742 71)⟩,⟨Z922,Z2485,Z3982,Z922⟩⟩,⟨⟨(R u7 Z314 7),Z1220,(R u126 Z3306 126),(R u7 Z314 7)⟩,⟨(R Z514 u3 3),(R u29 Z1554 29),Z3570,(R Z514 u3 3)⟩,⟨Z787,Z2170,Z3823,Z787⟩,⟨(R (R Z992 u28 28) u52 52),Z2630,Z4013,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1309 u28 28),Z3352,(R u71 Z368 71)⟩,⟨Z574,(R (R Z1603 u93 93) u127 127),Z3618,Z574⟩,⟨(R u1 Z817 1),(R u124 Z2265 124),Z3866,(R u1 Z817 1)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z2757,Z4070,(R (R (R Z1073 u69 69) u93 93) u117 117)⟩⟩,⟨⟨Z453,(R (R Z1366 u28 28) u59 59),Z3437,Z453⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u50 Z1732 50),Z3713,(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u50 Z880 50),(R u126 (R u102 Z2375 102) 126),Z3953,(R u50 Z880 50)⟩,⟨(R u7 Z1148 7),Z2869,Z4148,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z1199,(R u126 (R u125 Z3187 125) 126),(R (R Z163 u3 3) u36 36)⟩,⟨Z485,Z1514,Z3525,Z485⟩,⟨(R u71 Z751 71),(R u57 Z2074 57),Z3778,(R u71 Z751 71)⟩,⟨Z932,(R u57 (R u50 Z2497 50) 57),Z3991,Z932⟩⟩,⟨⟨(R u71 Z330 71),Z1227,Z3319,(R u71 Z330 71)⟩,⟨Z525,(R u63 Z1560 63),Z3577,Z525⟩,⟨Z796,Z2205,Z3827,Z796⟩,⟨Z999,(R Z2645 u123 123),Z4025,Z999⟩⟩,⟨⟨(R u1 Z398 1),(R Z1313 u58 58),Z3386,(R u1 Z398 1)⟩,⟨(R Z593 u92 92),(R Z1627 u28 28),Z3644,(R Z593 u92 92)⟩,⟨(R u65 Z843 65),(R u37 Z2291 37),Z3881,(R u65 Z843 65)⟩,⟨Z1098,(R u126 (R u102 Z2799 102) 126),(R (R Z4105 u36 36) u100 100),Z1098⟩⟩,⟨⟨Z459,(R (R (R Z1390 u89 89) u92 92) u123 123),Z3446,Z459⟩,⟨Z699,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3722,Z699⟩,⟨Z892,(R u63 Z2388 63),Z3961,Z892⟩,⟨(R u71 Z1161 71),(R (R Z2884 u52 52) u64 64),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1175 71),(R u57 Z2926 57),(R u65 Z31 65)⟩,⟨Z472,(R (R u29 Z1471 29) u61 61),Z3500,Z472⟩,⟨(R u7 Z707 7),(R u102 (R u101 Z1937 101) 102),Z3754,(R u7 Z707 7)⟩,⟨Z907,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3971,Z907⟩⟩,⟨⟨Z247,Z1205,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z247⟩,⟨Z496,(R u126 Z1541 126),Z3545,Z496⟩,⟨Z771,(R (R Z2140 u44 44) u58 58),Z3786,Z771⟩,⟨Z948,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4000,Z948⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1245 57),Z3327,(R u7 Z341 7)⟩,⟨(R Z541 u67 67),(R u63 (R u29 Z1566 29) 63),Z3593,(R Z541 u67 67)⟩,⟨Z803,(R (R Z2222 u105 105) u123 123),Z3832,Z803⟩,⟨(R Z1021 u92 92),(R u124 Z2691 124),Z4035,(R Z1021 u92 92)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1338 u89 89) u92 92) u122 122),Z3424,(R (R Z436 u89 89) u105 105)⟩,⟨(R Z598 u92 92),(R (R Z1632 u28 28) u64 64),Z3665,(R Z598 u92 92)⟩,⟨(R u50 Z868 50),Z2342,Z3886,(R u50 Z868 50)⟩,⟨(R u7 Z1132 7),(R u63 Z2815 63),Z4132,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1189,(R u124 Z3095 124),(R u1 Z42 1)⟩,⟨Z478,(R u29 Z1502 29),Z3510,Z478⟩,⟨(R u71 Z736 71),Z2011,Z3759,(R u71 Z736 71)⟩,⟨Z917,(R (R Z2458 u44 44) u64 64),Z3976,Z917⟩⟩,⟨⟨(R u102 Z293 102),Z1215,(R u126 (R u124 Z3302 124) 126),(R u102 Z293 102)⟩,⟨Z503,(R u126 Z1545 126),Z3566,Z503⟩,⟨Z776,(R (R Z2166 u105 105) u122 122),Z3805,Z776⟩,⟨(R Z966 u67 67),(R (R Z2615 u52 52) u59 59),Z4009,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z362 71),(R u57 (R u29 Z1253 29) 57),Z3337,(R u71 Z362 71)⟩,⟨(R (R Z570 u28 28) u44 44),(R u63 Z1572 63),Z3615,(R (R Z570 u28 28) u44 44)⟩,⟨Z808,Z2256,Z3841,Z808⟩,⟨(R u29 Z1032 29),(R Z2722 u61 61),Z4043,(R u29 Z1032 29)⟩⟩,⟨⟨Z450,(R (R Z1363 u28 28) u59 59),Z3432,Z450⟩,⟨(R u29 Z609 29),(R Z1657 u92 92),Z3707,(R u29 Z609 29)⟩,⟨(R u50 Z877 50),(R u126 Z2371 126),Z3945,(R u50 Z877 50)⟩,⟨(R u7 Z1141 7),(R Z2829 u39 39),Z4140,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1195,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u65 Z70 65)⟩,⟨Z482,(R u29 Z1508 29),Z3519,Z482⟩,⟨(R u71 Z746 71),Z2057,Z3764,(R u71 Z746 71)⟩,⟨Z924,Z2486,Z3984,Z924⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1222,(R u124 Z3307 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z515 u3 3),(R u29 Z1556 29),Z3572,(R Z515 u3 3)⟩,⟨Z790,(R (R Z2191 u44 44) u59 59),Z3824,Z790⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2642 u113 113) u123 123),Z4017,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z387,(R (R Z1310 u28 28) u58 58),Z3382,Z387⟩,⟨Z576,(R (R Z1605 u93 93) u127 127),Z3619,Z576⟩,⟨(R u1 Z823 1),(R u124 Z2268 124),Z3868,(R u1 Z823 1)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u50 Z2766 50),Z4071,(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨Z454,Z1384,Z3439,Z454⟩,⟨Z652,(R (R (R Z1734 u33 33) u36 36) u38 38),Z3715,Z652⟩,⟨(R u50 Z882 50),Z2382,Z3955,(R u50 Z882 50)⟩,⟨(R u7 Z1149 7),Z2875,Z4149,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨Z179,Z1200,(R u126 (R u125 Z3192 125) 126),Z179⟩,⟨Z486,Z1517,Z3528,Z486⟩,⟨Z758,(R u57 Z2076 57),Z3780,Z758⟩,⟨(R Z938 u3 3),(R u57 Z2499 57),Z3992,(R Z938 u3 3)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1228,Z3321,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z529,(R u63 Z1562 63),Z3578,Z529⟩,⟨Z798,(R (R Z2217 u105 105) u123 123),Z3828,Z798⟩,⟨Z1000,(R (R Z2646 u113 113) u123 123),Z4026,Z1000⟩⟩,⟨⟨Z410,(R (R Z1314 u28 28) u58 58),Z3388,Z410⟩,⟨Z594,(R (R Z1628 u28 28) u64 64),Z3645,Z594⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2299 u61 61),Z3882,(R (R Z859 u89 89) u113 113)⟩,⟨Z1102,Z2806,(R (R Z4106 u36 36) u100 100),Z1102⟩⟩,⟨⟨Z460,(R (R (R Z1391 u89 89) u92 92) u123 123),Z3449,Z460⟩,⟨Z701,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3724,Z701⟩,⟨Z895,(R u63 Z2392 63),Z3962,Z895⟩,⟨(R u71 Z1163 71),(R (R Z2885 u52 52) u64 64),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2294978 ok2294978)
