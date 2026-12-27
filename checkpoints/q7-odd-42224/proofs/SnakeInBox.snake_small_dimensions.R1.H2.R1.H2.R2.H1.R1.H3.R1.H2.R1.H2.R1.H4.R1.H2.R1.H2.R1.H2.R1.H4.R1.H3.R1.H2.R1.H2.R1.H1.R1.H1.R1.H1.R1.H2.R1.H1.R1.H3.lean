import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (lf 286725) (lf 136901614280857) (lf 7449976937) (lf 12215189558)) (node (lf 29139004465171) (lf 8560262138234951729288) (lf 17249050845) (lf 1695811)) (node (lf 1946378261) (lf 136903762026649) (lf 3424585) (lf 1946378261)) (node (lf 1044928033423917192) (lf 1876069) (lf 10469212167) (lf 1044928033423917192))) (node (node (lf 10000343173) (lf 16980025501) (lf 2023651) (lf 1409091)) (node (lf 99516339626131) (lf 7315628109) (lf 3326211) (lf 123158724870216)) (node (lf 237593) (lf 68725718605853) (lf 3490135) (lf 237593)) (node (lf 1466419) (lf 1062975421309026468) (lf 1695879) (lf 1466419))) (node (node (lf 40133852209157) (lf 1859779) (lf 25233924200) (lf 12080242740)) (node (lf 3691192343) (lf 5436448841) (lf 3326231) (lf 16913129596)) (node (lf 1315079680977813508) (lf 139103322218709) (lf 3457393) (lf 1315079680977813508)) (node (lf 12282388627) (lf 136904835915977) (lf 98966247473176) (lf 12282388627))) (node (node (lf 927837191354318982) (lf 125908377247941) (lf 1007707) (lf 125356540198966)) (node (lf 828746454143238280) (lf 119311307415701) (lf 3506485) (lf 828746454143238280)) (node (lf 125905692565637) (lf 9445746397716005191888) (lf 3375485) (lf 125905692565637)) (node (lf 1396146124410372118) (lf 8389501035) (lf 98966515908636) (lf 1396146124410372118)))) (node (node (node (lf 1597573) (lf 1414197357163462698) (lf 909393) (lf 13423149128)) (node (lf 46731190542357) (lf 12175328519692063703106) (lf 25636585566) (lf 15033983072)) (node (lf 10537361557) (lf 1117015867454554312) (lf 3244363) (lf 10537361557)) (node (lf 163834346430498) (lf 59930162520101) (lf 1409031) (lf 163834346430498))) (node (node (lf 11074183301) (lf 138550948757660) (lf 2056403) (lf 1695916)) (node (lf 99516339658901) (lf 15906480325) (lf 3547567) (lf 138551887888456)) (node (lf 2617548835) (lf 68725987057693) (lf 3318163) (lf 2617548835)) (node (lf 3557187603) (lf 8781695141208057757862) (lf 15033491552) (lf 3557187603))) (node (node (lf 110512261111941) (lf 42336097181701) (lf 141303956054201) (lf 125356405981236)) (node (lf 87421443301523) (lf 1008921229322190992) (lf 3178785) (lf 136353669906516)) (node (lf 125905424130211) (lf 139103053717709) (lf 3424627) (lf 125905424130211)) (node (lf 169328347856932) (lf 136904835899561) (lf 13087473688) (lf 169328347856932))) (node (node (lf 1543675923) (lf 8412670172895966150788) (lf 16980598971) (lf 12482797626)) (node (lf 972878684850667656) (lf 972894631594852500) (lf 3424567) (lf 972878684850667656)) (node (lf 127004935774371) (lf 1153045214564909264) (lf 3473789) (lf 127004935774371)) (node (lf 9076653869361651925142) (lf 8389501005) (lf 13087506460) (lf 9076653869361651925142)))) (node (node (node (lf 1597587) (lf 12550840493) (lf 1007715) (lf 15033761888)) (node (lf 29139004465157) (lf 1925325) (lf 17249042656) (lf 1884355)) (node (lf 253975) (lf 6241869907) (lf 3490125) (lf 253975)) (node (lf 129205167022243) (lf 13134568226422340206628) (lf 12214255623) (lf 129205167022243))) (node (node (lf 73735) (lf 105015844126878) (lf 1126035161941164210) (lf 1884332)) (node (lf 117110136316053) (lf 647239) (lf 3227913) (lf 15034081376)) (node (lf 6644097059) (lf 68725718491165) (lf 3490145) (lf 6644097059)) (node (lf 3959840803) (lf 1908841) (lf 1884295) (lf 3959840803))) (node (node (lf 918828891648401540) (lf 55531042086981) (lf 1153058410315055288) (lf 102266795671606)) (node (lf 819742003734659206) (lf 5704933395) (lf 3227943) (lf 136354475212896)) (node (lf 99517413531813) (lf 6510338139) (lf 3375481) (lf 99517413531813)) (node (lf 12148170917) (lf 7449976939) (lf 116558433779736) (lf 12148170917))) (node (node (lf 10134659219) (lf 8486430125394151096454) (lf 2072701) (lf 13893058618)) (node (lf 50031738724379) (lf 188022797254678) (lf 3391803) (lf 50031738724379)) (node (lf 8486322024707295297670) (lf 6778806307) (lf 3383707) (lf 8486322024707295297670)) (node (lf 101717107974313) (lf 139104127639725) (lf 116558702215196) (lf 101717107974313)))) (node (node (node (lf 2483101701) (lf 16980074669) (lf 811059) (lf 16912810108)) (node (lf 83418980732527781374738436) (lf 1053962173398220994) (lf 3227907) (lf 16913031292)) (node (lf 12819095703) (lf 1810525) (lf 3490133) (lf 12819095703)) (node (lf 11745452199) (lf 1062977070778040516) (lf 1105987) (lf 11745452199))) (node (node (lf 1122439) (lf 811075) (lf 2039929) (lf 102266661453876)) (node (lf 117110136283269) (lf 1695943) (lf 3260687) (lf 1884367)) (node (lf 8338730055520019054755) (lf 139103322218715) (lf 3391845) (lf 8338730055520019054755)) (node (lf 12148170915) (lf 8121032777) (lf 16912539772) (lf 12148170915))) (node (node (lf 1433745) (lf 117111747322053) (lf 8389615723) (lf 12214460470)) (node (lf 1261021641035644936) (lf 1531274456545771588) (lf 3375413) (lf 138553766936676)) (node (lf 125906229469349) (lf 778271) (lf 3506553) (lf 125906229469349)) (node (lf 170427993702438) (lf 16040960235) (lf 136349643374616) (lf 170427993702438))) (node (node (lf 7748434236364146507923) (lf 12101532530700077023240) (lf 1711436586065690716) (lf 15436562490)) (node (lf 102815008792731) (lf 136904298930389) (lf 3178821) (lf 102815008792731)) (node (lf 101716168319113) (lf 15369789603) (lf 3506559) (lf 101716168319113)) (node (lf 136901614297257) (lf 1067481769849749676) (lf 136349911810076) (lf 136901614297257))))) (node (node (node (node (lf 286739) (lf 136901614182553) (lf 7449976913) (lf 12483625018)) (node (lf 46731190509587) (lf 8560262142083443769480) (lf 1153060609606910172) (lf 14227767363)) (node (lf 1946378253) (lf 136904298930377) (lf 3490121) (lf 1946378253)) (node (lf 8560118005452542083208) (lf 59930430972003) (lf 10470088732) (lf 8560118005452542083208))) (node (node (lf 11074084997) (lf 16979959965) (lf 2023635) (lf 1597612)) (node (lf 117108525670547) (lf 100344827939109294114897932) (lf 3416479) (lf 125357748158536)) (node (lf 794653) (lf 53332555767885) (lf 3359067) (lf 794653)) (node (lf 3691421747) (lf 1062977070777794724) (lf 14227767303) (lf 3691421747))) (node (node (lf 1188963496369373188) (lf 1613893) (lf 25233924200) (lf 13893009460)) (node (lf 3691175955) (lf 6510223437) (lf 3522841) (lf 123159530176596)) (node (lf 1315106069256880132) (lf 123709890928797) (lf 3482023) (lf 1315106069256880132)) (node (lf 12550824099) (lf 136904835915945) (lf 100065759117336) (lf 12550824099))) (node (node (lf 9731940489) (lf 125908377182341) (lf 1007675) (lf 15436529718)) (node (lf 972861642219094152) (lf 121510330671253) (lf 3522869) (lf 972861642219094152)) (node (lf 1368103) (lf 1013431976714764496) (lf 3391869) (lf 1368103)) (node (lf 105015642742935) (lf 68726792478821) (lf 100066027552796) (lf 105015642742935)))) (node (node (node (lf 1204359) (lf 1414197357163462682) (lf 893033) (lf 1376335)) (node (lf 29138736029701) (lf 1695949) (lf 25636487262) (lf 15301640259)) (node (lf 990878240020267148) (lf 1008925627771322520) (lf 3260747) (lf 990878240020267148)) (node (lf 96218878664867) (lf 55531981545509) (lf 1409159) (lf 96218878664867))) (node (node (lf 13221666949) (lf 138550546104476) (lf 1859795) (lf 14228488276)) (node (lf 117108525703317) (lf 13758931085) (lf 3383707) (lf 14227767375)) (node (lf 2885984291) (lf 68725718556749) (lf 3375457) (lf 2885984291)) (node (lf 3959873587) (lf 9076843046387410583718) (lf 15301640199) (lf 3959873587))) (node (node (lf 92919001391241) (lf 55531042054213) (lf 136904835801273) (lf 15436513332)) (node (lf 100615582834835) (lf 1728595) (lf 3178789) (lf 138552693194836)) (node (lf 99517413499043) (lf 121510330736797) (lf 3506547) (lf 99517413499043)) (node (lf 169328347856916) (lf 128108474212521) (lf 109961363914776) (lf 169328347856916))) (node (node (lf 1812111379) (lf 1630279) (lf 16846250171) (lf 13087752250)) (node (lf 972878684850651272) (lf 990909030104334484) (lf 3506487) (lf 972878684850651272)) (node (lf 100617059377319) (lf 1153045214430691536) (lf 3506557) (lf 100617059377319)) (node (lf 9076626847213796245654) (lf 68726792429645) (lf 109961632350236) (lf 9076626847213796245654)))) (node (node (node (lf 1597603) (lf 12550840477) (lf 1007699) (lf 15302197348)) (node (lf 46731190509573) (lf 1794243) (lf 3162371) (lf 16643981379)) (node (lf 778271) (lf 6241869851) (lf 3391829) (lf 778271)) (node (lf 1053937981860438178) (lf 13134550210374361710628) (lf 12214919222) (lf 1053937981860438178))) (node (node (lf 188423) (lf 565315) (lf 16712130791) (lf 16644407416)) (node (lf 99516339626117) (lf 778319) (lf 3162383) (lf 15301640271)) (node (lf 11208532131) (lf 105180088500219139439820828) (lf 3514795) (lf 11208532131)) (node (lf 3959840787) (lf 8121032805) (lf 16643981319) (lf 3959840787))) (node (node (lf 148439304486918) (lf 55531042021381) (lf 1121531562716496056) (lf 12214362166)) (node (lf 1253401) (lf 14698586323) (lf 3309863) (lf 138553498501216)) (node (lf 95119098552453) (lf 794719) (lf 3408249) (lf 95119098552453)) (node (lf 12148056213) (lf 7449960547) (lf 123155503644696) (lf 12148056213))) (node (node (lf 12013707411) (lf 1035941177349128326) (lf 1711436586065690716) (lf 116560715481146)) (node (lf 10404224882845128286226) (lf 188021991850006) (lf 3522875) (lf 10404224882845128286226)) (node (lf 101716168335525) (lf 13060772240729089523746) (lf 3408255) (lf 101716168335525)) (node (lf 101717107974297) (lf 139104127590605) (lf 123155772080156) (lf 101717107974297)))) (node (node (node (lf 2483200005) (lf 16980074653) (lf 679987) (lf 12081004596)) (node (lf 86321931657363) (lf 5436448837) (lf 3252619) (lf 13422420040)) (node (lf 253981) (lf 53332555817045) (lf 3539285) (lf 253981)) (node (lf 12819226795) (lf 1062977070778040484) (lf 1597575) (lf 12819226795))) (node (node (lf 1237127) (lf 1614019) (lf 25233924200) (lf 12080144436)) (node (lf 1237015) (lf 1827023) (lf 3293455) (lf 16643981391)) (node (lf 1351717) (lf 139103053766869) (lf 3424613) (lf 1351717)) (node (lf 12148170899) (lf 136904835916005) (lf 85772107743256) (lf 12148170899))) (node (node (lf 1302663) (lf 125908377215173) (lf 8389615707) (lf 13893025846)) (node (lf 84122774184073) (lf 1531274456545771540) (lf 3391797) (lf 16644882552)) (node (lf 125905424130181) (lf 1843297) (lf 3539321) (lf 125905424130181)) (node (lf 170427993702422) (lf 16846282987) (lf 138548666662936) (lf 170427993702422))) (node (node (lf 1220629) (lf 12101532530700077006856) (lf 208915598770268) (lf 136351925076026)) (node (lf 102814874558611) (lf 123709622493337) (lf 3227973) (lf 102814874558611)) (node (lf 128104447385737) (lf 15772475619) (lf 3539327) (lf 128104447385737)) (node (lf 136901614297241) (lf 1957999) (lf 138548935098396) (lf 136901614297241))))) (node (node (node (node (lf 9518817198302440767492) (lf 833265998702641304) (lf 909421) (lf 1376323)) (node (lf 46732801122323) (lf 8560262142083443753096) (lf 210014909087838) (lf 14228676692)) (node (lf 6241361947) (lf 136904298930329) (lf 3162443) (lf 6241361947)) (node (lf 1044936279962468488) (lf 57731139264549) (lf 1376263) (lf 1044936279962468488))) (node (node (lf 13221568645) (lf 138550948823212) (lf 2023603) (lf 13423181896)) (node (lf 117110136283283) (lf 14027432133) (lf 3449251) (lf 15436677192)) (node (lf 794649) (lf 68725987057749) (lf 3178845) (lf 794649)) (node (lf 3959857203) (lf 9076870068535266394310) (lf 14228185172) (lf 3959857203))) (node (node (lf 92918464454789) (lf 46734412161093) (lf 141303956185305) (lf 116560312827956)) (node (lf 3691241495) (lf 6510223433) (lf 3195163) (lf 125358553464916)) (node (lf 95119098552483) (lf 139103322218701) (lf 3359091) (lf 95119098552483)) (node (lf 12550824083) (lf 128108608430249) (lf 102264782405656) (lf 12550824083))) (node (node (lf 14026940553) (lf 7822338331541218279556) (lf 16980599019) (lf 136351656640566)) (node (lf 972878684850667668) (lf 990910679573217476) (lf 3359031) (lf 972878684850667668)) (node (lf 161630826807302) (lf 1153045214564942040) (lf 3416479) (lf 161630826807302)) (node (lf 7010591510958326464662) (lf 8389501029) (lf 102265050841116) (lf 7010591510958326464662)))) (node (node (node (lf 1335431) (lf 12819325099) (lf 893009) (lf 1695912)) (node (lf 46730922074117) (lf 1679555) (lf 141304224751841) (lf 15302418532)) (node (lf 1302559) (lf 1794139) (lf 3342667) (lf 1302559)) (node (lf 102815948431523) (lf 59930430971941) (lf 12080021511) (lf 102815948431523))) (node (node (lf 13221798021) (lf 105015911309487) (lf 1859763) (lf 15033794656)) (node (lf 99516071190661) (lf 1695823) (lf 3178761) (lf 14228774996)) (node (lf 6644080675) (lf 51132995575837) (lf 3408225) (lf 6644080675)) (node (lf 3691405347) (lf 9076870068535266164902) (lf 15301927012) (lf 3691405347))) (node (node (lf 110512261243017) (lf 46734143692805) (lf 1153058410315186392) (lf 136351522422836)) (node (lf 100615985504407) (lf 696403) (lf 3309861) (lf 125359358771296)) (node (lf 125905692565667) (lf 139103053717661) (lf 3539315) (lf 125905692565667)) (node (lf 1387137825643986964) (lf 136904835670185) (lf 10201194520) (lf 1387137825643986964))) (node (node (lf 1812127763) (lf 12027628456416746422278) (lf 16846119099) (lf 109963645616186)) (node (lf 1269787) (lf 990910679573102740) (lf 3522871) (lf 1269787)) (node (lf 127005875314855) (lf 1859683) (lf 3539325) (lf 127005875314855)) (node (lf 9076653869361651826838) (lf 139104127639781) (lf 10469629980) (lf 9076653869361651826838)))) (node (node (node (lf 873787397950718084) (lf 16980074677) (lf 1007667) (lf 1884328)) (node (lf 46732801187861) (lf 1925315) (lf 3187075) (lf 16644595832)) (node (lf 6375596055) (lf 6376087579) (lf 3424597) (lf 6375596055)) (node (lf 15906218149) (lf 13134568226422339960868) (lf 12482723847) (lf 15906218149))) (node (node (lf 319495) (lf 581699) (lf 16712130743) (lf 16912842876)) (node (lf 117108525670533) (lf 909391) (lf 3211535) (lf 15302516836)) (node (lf 11476967587) (lf 105181121531399715726917660) (lf 3195235) (lf 11476967587)) (node (lf 12282405043) (lf 7047258185) (lf 16644104312) (lf 12282405043))) (node (node (lf 1187975) (lf 97926090784102505085681668) (lf 1153058409375531192) (lf 13087719478)) (node (lf 1677910037) (lf 14295916691) (lf 3195179) (lf 15436906596)) (node (lf 125905692598437) (lf 6510338079) (lf 3424633) (lf 125905692598437)) (node (lf 828761849185206420) (lf 7449960491) (lf 125354526933016) (lf 828761849185206420))) (node (node (lf 10403111059) (lf 1646665) (lf 208915598884972) (lf 123157785346106)) (node (lf 10404368998033204142098) (lf 188022797156374) (lf 3350935) (lf 10404368998033204142098)) (node (lf 101716168335497) (lf 15504023779) (lf 3441023) (lf 101716168335497)) (node (lf 136901614297269) (lf 139104127590573) (lf 125354795368476) (lf 136901614297269)))) (node (node (node (lf 4630683653) (lf 12148121757) (lf 1666398938913718322) (lf 12215222326)) (node (lf 99516071190675) (lf 6241755205) (lf 3285391) (lf 13893173320)) (node (lf 253977) (lf 68725987057755) (lf 3359063) (lf 253977)) (node (lf 16040452263) (lf 8707908163813707907236) (lf 1695751) (lf 16040452263))) (node (node (lf 1368199) (lf 1630403) (lf 25233924200) (lf 13087703092)) (node (lf 30238247673875) (lf 1958095) (lf 3178773) (lf 16644694136)) (node (lf 55528894275619) (lf 121510733455517) (lf 3457381) (lf 55528894275619)) (node (lf 12550856883) (lf 128108608659657) (lf 11275534360) (lf 12550856883))) (node (node (lf 1433735) (lf 117111478853765) (lf 8389615675) (lf 116560447045686)) (node (lf 119307280507029) (lf 1531270608053633044) (lf 3424565) (lf 16913318012)) (node (lf 99517413499013) (lf 6510338141) (lf 3187075) (lf 99517413499013)) (node (lf 1396146124410372118) (lf 1941613) (lf 11275567132) (lf 1396146124410372118))) (node (node (lf 29138736029715) (lf 110514274869385) (lf 16980599021) (lf 138550948364346)) (node (lf 102815008776339) (lf 136903762026697) (lf 3211591) (lf 102815008776339)) (node (lf 828755251310133384) (lf 15504007331) (lf 10200743943) (lf 828755251310133384)) (node (lf 101716973658265) (lf 909419) (lf 1409192) (lf 101716973658265))))) (node (node (node (node (lf 1106053) (lf 1531963) (lf 909417) (lf 1597608)) (node (lf 29139004497941) (lf 745539) (lf 25636585582) (lf 15033172035)) (node (lf 51129237069845) (lf 136903761928345) (lf 3195211) (lf 51129237069845)) (node (lf 1044936279962452104) (lf 59930162520133) (lf 1376391) (lf 1044936279962452104))) (node (node (lf 13221601413) (lf 138550948823196) (lf 2056419) (lf 1409103)) (node (lf 86321931657349) (lf 14832738501) (lf 3514795) (lf 136352864600136)) (node (lf 1297089471254331416) (lf 53332555767837) (lf 3277149) (lf 1297089471254331416)) (node (lf 3557187619) (lf 9076870068535266394278) (lf 15033171975) (lf 3557187619))) (node (node (lf 92919001325701) (lf 55530505183301) (lf 141303956185273) (lf 123157382692916)) (node (lf 84022336846697872777953286) (lf 941365585509941392) (lf 3326235) (lf 15436775508)) (node (lf 99517145063587) (lf 139103322218653) (lf 3391859) (lf 99517145063587)) (node (lf 1482805) (lf 136904835899593) (lf 10201096216) (lf 1482805))) (node (node (lf 1204243) (lf 8412634141899923931268) (lf 16980599003) (lf 138550679928886)) (node (lf 7969822186296669536392) (lf 990910679573217428) (lf 3408183) (lf 7969822186296669536392)) (node (lf 100616656707747) (lf 1153045214564942032) (lf 3441021) (lf 100616656707747)) (node (lf 9076653869361651925158) (lf 7315693645) (lf 10469531676) (lf 9076653869361651925158)))) (node (node (node (lf 1335443) (lf 9224227823600260169882) (lf 1657385143260479568) (lf 14228455508)) (node (lf 46732801155093) (lf 1794253) (lf 17249042680) (lf 1884227)) (node (lf 253979) (lf 6376104027) (lf 3457357) (lf 253979)) (node (lf 129204227498147) (lf 13134568226422340206660) (lf 12080701492) (lf 129204227498147))) (node (node (lf 1105927) (lf 105015911309471) (lf 1728691) (lf 15302230116)) (node (lf 117108257235077) (lf 663631) (lf 3211529) (lf 15033172047)) (node (lf 2886000675) (lf 68725718556701) (lf 3440993) (lf 2886000675)) (node (lf 3691405331) (lf 9076870067985174806694) (lf 1884167) (lf 3691405331))) (node (node (lf 7379382255801213173892) (lf 55530236715013) (lf 1153058410315186360) (lf 138550545711156)) (node (lf 711652314142883974) (lf 6107603027) (lf 3211559) (lf 15436873824)) (node (lf 125906229436579) (lf 1826911) (lf 3252619) (lf 125906229436579)) (node (lf 169328347742228) (lf 1049465172316979368) (lf 13892780056) (lf 169328347742228))) (node (node (lf 3422740499) (lf 927851487757353094) (lf 1135045110511911098) (lf 12482895930)) (node (lf 32437539397651) (lf 188022797254726) (lf 3359035) (lf 32437539397651)) (node (lf 127005875298467) (lf 7181475939) (lf 3359103) (lf 127005875298467)) (node (lf 9076653868811560468630) (lf 130307900350637) (lf 13892812828) (lf 9076653868811560468630)))) (node (node (node (lf 1409359877) (lf 12550774941) (lf 811091) (lf 16644374648)) (node (lf 46732801122309) (lf 1925339) (lf 3195139) (lf 16912449603)) (node (lf 10671579287) (lf 104576584825608357357961242) (lf 3473749) (lf 10671579287)) (node (lf 1062944631225090188) (lf 130307497435301) (lf 12483354682) (lf 1062944631225090188))) (node (node (lf 581639) (lf 680003) (lf 16577781943) (lf 100067638165556)) (node (lf 117110136348821) (lf 1712335) (lf 3244303) (lf 1884239)) (node (lf 11476983971) (lf 123709890978005) (lf 3375461) (lf 11476983971)) (node (lf 12550840499) (lf 66527500738633) (lf 16912449543) (lf 12550840499))) (node (node (lf 1302673) (lf 97926681079912863791333380) (lf 1024123) (lf 109963377180726)) (node (lf 1677893641) (lf 1744981) (lf 3309867) (lf 136354743648356)) (node (lf 99517145063557) (lf 778331) (lf 3449251) (lf 99517145063557)) (node (lf 1499191) (lf 7181459499) (lf 15436283928) (lf 1499191))) (node (node (lf 14161207443) (lf 44535120453701) (lf 208915598884956) (lf 125356808634426)) (node (lf 87421711769747) (lf 123709622493385) (lf 3547567) (lf 87421711769747)) (node (lf 128104447402121) (lf 15772459235) (lf 3473791) (lf 128104447402121)) (node (lf 101717107875993) (lf 130307497500845) (lf 15436316700) (lf 101717107875993)))) (node (node (node (lf 4630814725) (lf 16980025517) (lf 2056439) (lf 12483657786)) (node (lf 117108257235091) (lf 7315497029) (lf 3293443) (lf 116561655005256)) (node (lf 794655) (lf 68725718605909) (lf 3424599) (lf 794655)) (node (lf 16040583343) (lf 1044961022799544484) (lf 1105999) (lf 16040583343))) (node (node (lf 1630343) (lf 1728707) (lf 3080313) (lf 109963242962996)) (node (lf 30238650343447) (lf 1712209) (lf 3277079) (lf 16912449615)) (node (lf 55528894275589) (lf 123709890928845) (lf 3285391) (lf 55528894275589)) (node (lf 12282388643) (lf 128108608659625) (lf 11543969816) (lf 12282388643))) (node (node (lf 1695919) (lf 125907571875973) (lf 1007723) (lf 123157516910646)) (node (lf 119307280507017) (lf 12544200348022960848916) (lf 3473717) (lf 138555109113976)) (node (lf 125906229502117) (lf 1585320401457348688) (lf 3219847) (lf 125906229502117)) (node (lf 170427993604118) (lf 7315742821) (lf 11544002588) (lf 170427993604118))) (node (node (lf 46730922074131) (lf 119310502125705) (lf 141304224653533) (lf 13422362691)) (node (lf 1286173) (lf 119311307448473) (lf 3227975) (lf 1286173)) (node (lf 1044936279962468516) (lf 15772442787) (lf 10201653272) (lf 1044936279962468516)) (node (lf 136901614280873) (lf 131407344681134) (lf 12080971828) (lf 136901614280873))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9061208014894313d425044c789ea131a260c4f50981014e2948052800b14a400244d18a9e134227fc54f09fd0dce2af83728a0f157c28344978abe125a259c55d0965143e2ab850e8a03155c28044bb8aca12ea278c56509e112de29984b68a4314cc29045038a66140a151c5430545148e2a18540862f15c418b441d8a961072288c54d0839143e2a4841c8977151c20e43738a6a0dca18bc523062d0a8e28782a2896f144415140538976014a259c4b300a5127e25b8052800b127c00244a1894200123d2c3d907fd1c4e0f887128ed307dc3b440bd806602f239ac0090f4914f6120873484d314f4134433984820ce23a8c23d0ea10e761df839c8f1308f43c44771837a1dc23fbc1ab03b5031e01980c682cb00d40b2437384720dca12bc23304ad09561198254808700c4021426d806e09b23a7c23d0e9d099611d8264809f00e402742c7856e0b1a164c2b70591033e01d80ce81a300ec0684171807a05c2133c23b04cd0ffe15e83fe84e708f4139426f847a09ba138c23d04e113de15d82b709ed1fd616680c105e112e625c80528fb70cbc3ed4497892e0012022c04502f91fce27885650ae513de1b186b089e713dc27947f184161364277c57109dd1dce20c8390892700140a184930aba132a383c34f0ee513562b88706831f063c09c44c58e361542001c55f098a135407a800303111efe3df81ca8f7b1ef423b47878ce21e1a3f7c3b708811326264805284ef0d7c13b82ee8fdb01ec07144c98966157426447eb82aa0e8a3edc0950fb514fe22b8476897314fc25c47e986a619d239ec2cd0e7a10fa1cec15506ea0e723b4c1e903ce03343b444dd88ae13723f3c3b90d491f961fd84868fc702ec17847e1807a00fc1d647df8a3a15423eec2cd05e512f61ba83a48093012425e47db89ba072a3ecc4570947128c23b47878b2e018226ec4dd0f0e11da3ebc18d02711f5622b84888fa71574249800489f7153c27d47d1876610ea3e7c16d009a0612258c54f09611cf639e82d88e1b072c289c70d05b5143621f85530aca144c04a87bf0dd10a2628682888f9b07fc22947cb892211423e4c1a303b91f1e1a682e68ac70d0c17b82ec8947128c2b147c583aa10bc1744517859a092c16e8517071d1f0e18383cd009a0a023e0c41305b502fe0d181c8817b02fc05e849a8f7f106c16d47bd8efa0b6a3ddc1670e4d1e6e06081da89870f9423a44a98952130a25ac4b500a51bfe10186fe8dd71e6c22044ab8956030437547b9878211323dbc16d03cd142628482888f6b0c1c22947b384961d0a3d8c15507351ebe0fd830508a11eb604782dc8dd31ba421f47ab82ce079a3d4c6e908851e9e13083a08a17149c24ec289093a142a19cc42706ee0ce424147a58f1e056c0c1839b073e0aa401282648f4718c41e185fc8dd31ba40e547a1877e05fa3cfc033006a0772106c20d04511e761c8841108e91e6e37481c88f330d0417c82ec8f2f023c0e7451d8ae214723cac3b307ca1bc23c9c6ed08e912f60ad81828133001404c84930aba12f23c8c37504b60ef41cf478f82b6098c1cf478d85a60b922b7c56f0ae213621edc3db0861141605782e8892b125428282888f1706940e4478984e60f1413747878aae159a3c2c2cd05e11e0e04781cb08360b723c0c46304111dfe20a84888efb159c28ac5570a291dee20a84768e67096c1cc40fb81f61cca283c50705111de60d5820a8eef115c23a477586a612223b9c4ab0ade12223b8c16b045a07923b1c203079a1d8a3b7c42b05cd1db638d85608ed7061409981868ed305ac03047678e1a0b723b2c43508a51d8e18384548ec305240c14751807e1d423afc37507311d760af875b87ea0e6a251c4a30aa610fa3acc2a9054e120a3abc16d03051d5618287388ea7117423b475188a61d3e21982728e9b096c1cf474b82ce06fc0f54749802a14f611d823d0501145e29e85430a2d07b621281ec8e8f059c0df81e48e8b0adc15c82828a73159429c42a585a60b9a134c28305020a94134473588560de439a82e88e870b3416e47418abe1312296c52d0a251cfe2af84d48e7b0d142a9473b82a218ba342c68500291ce624684548e6f169435680608e6b027c00a473385aa01e229dc5570a7519ae335859700291cc610081fd0c2d1cbe21983bb08991cb60ff83c908a91cae1a982f08e53014c14484b50abe141a393c1e703d60464067472586860b9a391c2f906820b9a390c4330776113a298c5330a611c7e18084528a5b159429644ed895213b238ec3c907351c6e2b8856e8e3311a421845558aae155238bc375077e0e9a38ac57509d3155c2744713836a05b40f383ab075a0dec0cf83fe8e230bc4387c5750a3f155c28f44e38952138a2a2c41d08ee15142b885608e1b129c270470b813e0b541734709865e11da383c545083914662528566894f129c28c4705834a072a381c5650ac51c060fd86ff86021142272c57109c9126e0028053092e157c25a4499800a126c24c46fd8722137c37dc5430a791be60d181ca868b1594289433986720d1414c46f7800a0a2424c854f0a111bd61a08482894b129426e46f388ba11d2378c4750ddf10f4376c5630aca154a375c4e503b51ba62a984db8aca136a14ac29500291b9e06082f286ab03141aa86e585e2106c0ed46e384b60b92370c3b30da9) (ReplayFast.packedGroup 6 0x180c30f806d87ea207a00bc88b1136111444186750b2a19a4337888f023e049409185c5060e0c043368673058a0b34122849f096a12c43a0801700da141a122c323048a0b0c079c52d05b101b6230831b06be14ac28e83170f0a01b40794017859a0b1422f83fd090a15cc2bc8577068a140c291840f04f60b7400b8042912f117c44b489f859a0bba44ec16302da19443bf81d8881f180c121824b0cee103c1ee87eb0c3d207e0aa881287bf0f7c40f489b90e622664408452912f1184394489586760b9a282c25d0a09224e28e871b11230bc42098774911b00b4132488b8c062234445488f91061fa2446c6030406171444181250ce9222e33c888988660f0c22747b988660bf43dc4887878619e2441c881091a220c2e2830510e61132441c883110b04842f248838446187a440c67910ff0f0c301487d811e172243dc1ff02b20f240ea8425089d21e60ab8294909705340b082948f8b07543e281bb0372212a43bc375075521d62298873886619e2438c42f05cd21be17f82e89097098c11d47cd8a1e159a0ccc3cd0f9904de0cc8136839b04fc0e647f58f36212c3fa4193812a172209bc137032521b6231867c8f07136c1a2878290d70d3c1b244ff89fe1422434c2fb085e219e1a180ab05cd2196015826690c710542434861836a07cc0f54191832204e20d7c1bf038208ea0d6c1ad035e125a42fc25b073e217621582e88ad31bec2b48474890b0d4c242485b871e105c16c484b8a4213aa059c5f70166212a408c435102121660fa81b503a9215e0d5878910ab1c543cd48538c7e0f043254851865e1f623c9c793087d213e2b3851505b1213619284a290831abc420484b8bee02842a042d185a20b72424c4c50911211e05980a10abd06c60d883710975043e087820a908b16042f3872890870f4439448418b4e1a1c394483f8be620f610e862c8a1704b426a43338a160cca41dc32b07d211ca415c79f0b211d761ba83bd0735112e301844b0b7a183c30c882b0eba180c2ff81a5011e1ba23aec3b10766184c30a83750eba17f2415c60f0b7a1864221855b09c60d442ff821f0bf91de628e82f283130f540c443e788c61de21b7c36f10560f9c28348398d82004c00480110a99160e3568582906f169428442cf859e0b6c19ac49d0669149e41681ab0ca5125610f82210bbd095e11f8241086107161448495094213e40d881c504ad0b0e161832306bd127616d829d05b90cd624e85270669149616784b30a4a0b343a182db053a0cd241ac497099d20ce11b823305b90b3e167830f05b50d460478704862f0b3c18d8351062d20c60898488905f0ad41598484905b08dc11c84d490570dbc1ca82510a0d112e30786190c2e112c2de8823105514a63068528905718042de85ff1053023c413c0c10b91209628785748897180c22585ff0b7a208e11088218242177240fc3e70a11201611085dc8897183c22585bc8a53002400980110a51112e047881f0e0a13640d2843510462084092861108960d941a7808f0e0a136438d868c8897161c225826f059a1c6c23184d5090e18541b688049043207c21a8821089a0f0430a4823811e207c38284e1094e11444108609059a0b7412586130e421852410c08f0e0a136438d83030f12184240fc48d103b0494308480b8606202a1b7c3df06de0e4240dc4370db5160e00485828d2b002434a40d9806600c406c480587f60e92067c643100901c603880ce9033049440bc1210be5205638d878890270dd41dd839a8fcb1f941d2481183ea114a407c21f0c5906761d283ab033a0ffa406c31b06460a22405c3c108a5202624f84ff04d91a660048698900f0f041d3469180121a423d2c0090f49201600980110012150a401c715090d200610f864c8fff023c0e547fd86b612423fdc2c30e511fe600284d703111fb621987b88f4b004400984f48f13118c3ba475183561e6a3a7c21f0b811c4e38d87748d33004c008866a8d2b004c00885348b07004c2c14691802600442a4468d88c61222344c39f07361a161548264822f182c302849a80eb045c03a80d08cab10a4173463d8d9a04f4311c6870d5e169c24d41dd87c21ca20bac16303ba02ec071817501c9181e0d185510ab61394271859b039602ec3f6418d837a06340a28167027210840f581e7019a08b403085e9809605f2064c09f019603240708771009601822e4c1a30b36072c2d6c4db09cd16960d381a9093107161b884d481fb0f9430940c9838a0b5406480fd00f1168623d847506420cc422c85088b37068c0ed458b834607621d4c3a908420eb22c1c0110abd132e11d82ea82871f4c24c84cb0a120fac0a14571886e1c4a2b2c2b90ea100562d480148a9b16e42a6454b8afe152a2a4c5b50a91151e2c985468a87163c2a1455f8b4a1a122a0c5b10a8114d62c185348a6716b429945298b0e14a227ac58b09e9157615c87888533168414c423d807e08f22abc19f0f49153e15c874e84e70ae4139426f857209ba138c2b904e109b6158823504d90a662cd82988027004c14c400980120a62008c0110531005634480148a9b1a6400a454b8b9200522a4c6950029151e32a80148a8718f400a45418d22005229ac5e9002914ce34680148a53181c00a44f58c460052149c293002908f611e8014847f08fc00a428d851a005211dc23b0029)) (q (ReplayFast.packedGroup 6 0x14be0df87aa890b1e3c05a842b05d50f6e0b683a707b6079a239c3030e71100e192835308ae159c297857508e60d7c20184848113022419787bc8fc3090c3a147d388c61e240d588248eaf1dac0b841e1835607823a4c3cd009a061a376c2090256126a34cc0ab05fe0bb234ac1bf02de07aa303c0e5004203a2286c1bf04790f6e0f581190f6909fe0b683c308a60f6c28681e703ca10b401d827f0755165e04a80870ba114361e184530a1a05b40cf837b075600fc13f450d82da0f0c1d683a70fc209bc21683070e4d0f6e1e1845302da002c1ed83ad04ff09fc0c243db82da01de0e081e7033e07ac03b837b07b60ffa0adc37502b6052411e83aa84ff09fc13744f98bde1a52079c0f306bd12be016823e83db10cc1e1845283cb07b40f24447909210fa1f1c45907c611d21c3c2dd082e0e3a1c2c32111310e0e3e984f904a904b63768776810319e43018383010201341e2812d0ce602541c3838503950e26193850c825b04b400b867b0276180c33c8081078a04842e2804d0716194417f83890c0e10f21c5c1f70ead04b60968385870a0e2600b83b30cf50e1e0d1865103ee05b40c2412d810209d409680170cf6165433481c9039e069c0d480910fa613e41d982d7002e19ec21e85530a720e4c1c8829f04a90e1626d8553088d020604080170cf619b41db812d088e156c2a984e30a7207240e7839300f6025404382430ce6171422385530e060e1c17d82ed06320d043bd867c857f134424f4081827e04f400b867b0cda0edc2ca86690cde0afc0408497023612d215fc4470ab6138c2ca86690396169415f43838242171215fc5950cde0a1608d849e825b005c33d85950cd210641b8812d050a19b41db843d0ab61564271850303960724040808701220e2c24b84af008609ea142c679050a0f1430142858cf2106400b867b0b2a19a433783b3087a15442ad84e50e36138c43981cb0392021c09d85c50c06013424f818106b22272096c0170cf60ecc15f83830cfa19e420c836d002e19ec21e855b09c6072c0e4807b012a021c09d86730b8a180c30f812d0cda0bfc1e2804d050a096412e838505ce0d041c3c1230ce90e161e286710b2e10bc16a82d30e921a640b4818e825b0e0c33e80170cf6106421e855b09c6072c04a8673010e171403d82c50cea0d0417d812d05d90e0e20880170cf60e1423a8383070e0e221c2c4190ada159c271855503920e1421e43898832111c2ad855309c614e438181c90712148a43ec13d027e169424b8081039521ce20c8371039602040488498825b005c33d85950cd219bc08d812c903f072420c8392825b090c1db84b5081a110c2a98539071e0e5420c812d027e1ea404084968edb02543d94523903e11d2223c017087a19ea0bac76d090d005e00b8175088e1944060861f10fa18e410e8884802f21cc339867511420be444084530846111c32881750ce619d445080c1002e19f422b82f90c0619a433788750c72148c27281df02c6221c0bf81510c3d148e0ba80170cfa158423b81210632148c2f248a1888e19443018175002e19f4334866f03fe18e443ac1a308ae03043cd85c909ce13a404387030aea1ddc23b87d5090e0c3c15083d1066521ce092817483bb0fa40ee47bf83961efc23b42f388360bca046c0b70e4901fe03f808d092d200e18f872882eb05d4301456b87560e940b183fb1006162a295c0ab05d905d62b5866d0b8a0c1c0ba856b0cda17141e688730a5515ae2e28603040615ac43a41758c72080c2238651002e19f42ca86690cde221c0d18457114211dc3bb82a1114a13640e481cb027601ec0bf817509d215d445148a58542115c38d88a38faa121c418830f108522860d185610ada1394271858b0392058c09d817e91370f24229456b802e15ac33e4875910e21d244cc45b08ed224622b84e709d21c0c2ba888f88ee22361ae87d48ad70c14180856b0ce5222e1f28394910710cc1dd8452903f10441c74701886a1c023dfc07b06320b9a3b9c1cf0392022c2d2475d896a127c24b85a500fa072a388c773039115de21a81f9089f0f242274447888e180c33c851383f22222275c08f09d615b42b384e30a2a1efa275c08f0ef611dc3ff84130a25111e2bb867509d619b43ae84470e211d762bb867509d619b41818435103e114a296c3750eba0e6409d82430ece073a275c0170cfa180c4418673059a14b42e285950cd2222c31c84eb0eee15b42b384e30a2a1e5c3ff87ad034e06a4125824d092513ae00b867d07ba0f9430f867702aa13aa445c603110e165c13a826f0ce215c433c4883903e15dc33a82f9086a226240fc1f90c050f861f0881e90ff0774394881f88b211d23fec3fd0e510dee1bd83fe8307009401681828fd30f240aa817e875b0f0c1d647b5833e08c2222c4450c3d14b633c852d03f610d4182887f08a51d0603480c68ad70b3433a83250fd2115c23b85610ace15ac28e851504ef14c413b82d88e2310d440586788aef005c3fe452d802e1242295c2010f69148e05b82e689d7204c33c44b1865214fa222c14d02c219aa00bc8830fd2005c22282030c05111633a85c50c0607fc0fc86390ca2068c060879b081f13ac27485210aea224218bc1eb01761c4424542c3902622341cc40179136220c33a80170cda0c1c09285c4802f005c1da86770cf2) (ReplayFast.packedGroup 6 0x98c13082990c1b0044009823a8bdf1e740e445cf82de0b0a2cec25d05d915c60df885a8a4700ec01e81e487e30fc429444f986820b1227bc42b07ba0e6a26ec25b108a228a02fc05f117d121602f84848013017c004401180be0042064c05f0191063602f818c8027017c00944bd80be1da219cc05f0671116602f857080c3017c03043eb8dfa07221e0c37507350d861f5833280570b9401582e6858b0b94173875910c90af62488888838701940c2407380e6070c2a342bb87860eec30942b987860f0430442b789ba0722148c3bb0521078636485f9069a1b7a0c1c6cb0bf60d2c19e883882e30d3419d834909f103ce0de81ea80bf017c35e8171087d017e02f86c1056e0aec07986b1091a060c35682f906c1060e02f86c101e61ac4246860d030603cc35881e10b9e18340fc81ff0cb620a432141e180be1b04246860d0406060e44486b881e7017c360860d05720af41a986b9097a060c21983c3074a1ad432d836d03c2173c22c84490d3a1ab4162824b059a03cc3e983270ce2086c2f741e18d72060c32d80c103c111261e1843304061c7a0f0c6b90306196c30682b9057a0eb40b1840f08920784338440f86a6103a266c1f90ec9116630683cd060e1d12224c65b00be1b042c582150c850e8e1828265891a11420b8c62902e2190c02f821f0d8105c60b8805f0d8209942f782230c510d9e127828b827a1d72132c05f0d82048409185cf0d620bec1a084f682e3156c271805f0d821ab43148219044619c42f78141812a1c1202fc62900be183414586bd02e2196c13286b507ca0ae415e82110ce2117423a856109ca0d9a002c005099a0502145c2650d6a0f941d986f1082a116422d828a84cb18a446686bd089219c4132840b07451126108805e8747233435e82ad88ba1e4a132c1710cb610f42a987030aa213bc340859d055a11740d5810f0de2099423b4369887a1bc42a8855307d20c4e27787030416043c23b831310fd0d9e35c83ad02c6230a145c3e502e2196c340859d055a0ecc3e885510aa6139429c870303b6148c23d8111053a1ca2132c20b0626077202fc05f0c85060e306816d07861ff202fc05f0cb605c6306817107ca1ad435c816d077e1ff20b8c60d05720af435c816d0ffa0eb41d8812d0d79017e22b860d00be0a2c0eb888f0d62224435e836706d211d423b83dd07ca0c6435a862909ee05541e484bd0e3a112418182f9074605c40c1826486d315842b684e509c602fc46b86f886cf0adc15d836906ce0c1417c831911a6173a448c471056e0aec21c848f06ce0c643ec488f88ae22442c5816311b21af446385510aa61c6c381888e91b3183415c82bd075a1ae246bc01b0d021674156859b0b1601a4088849b8252126a463c43d0762231a46ac3e9066211ea048c091039d234e27586ac91a30c6429f48cf85aa08fa466c6b9097b0eec25e48cb836a07cc0ea48c9819607aa463c7fd0d71231619487d8918706ac0ec436186820d823a2c04d0e8912f615c82bd086612f245dc21b11751c761bc871c918305240a283f8917722ec36e471d82921c7245dc21b117522fe08c86f700c122f6181826e917722d431a479d89be129437d85670f39201e21988069173159c20c853b072122de1d383af078209ba373c2cd0dcd22d60b487d6825b04b421e48b38dae0f9436f45578782155c1d348b18e3622ba3d3c14d07ee1e9a457c4570ee922b60d1879a91571dd432f48a9860e09ba453c1ff1111229626d87030ef6072a048c0910b49228e17e86e289930694374420d865e0b343de41d383ea10d40e980ad015202740da87ab041a0844237816f06fa066e08c81e70272066c118446f84ae0a54149846e841b13d40b7837d03ce083409c41278992049a3ebc1c306fa05143eb484588560e62167c833059d0a4621982908193002c064418d801a0632170c1ff05c109fe21b827e83230dfc0c847fd85720af41d44713864a115c23b87130ac1071611981c48a5b0ef4296452585661492167c2b3059d091e119824680ef10dc03b47fb856a1ff2157c2af0ff503260fb80c8870708cc1c147358bda21120c6c1f70319045e2c281168093012439a415b877e056a059c00d0165219e0fc81ec84ff07e413f474984061d221d6c433075906460e18190901710cc405484785f6219a3d2c0b7108d1a4631487a48abb1af4348403f807e15722a7c03f0a9d09ce01f827284e300fc138467b802e19ea450c79b09da1442344c4210d1109a6134889d815a22660ab81d4910f0c040578047040603aa442c421078e1d32440c42503fe075243dc25b05d121de02680ea87270f7423d424f849e04fc1c948678846219a439c4210735216e0e085488e731b6c0a9c16d086e1c9a022c153008901261e580488e4f0efc43b42c38f561c9a148c375074a067414883d9058509be01f826e8def06f40b5822d03cd1a161be8240889f0f9433083dd1026055430e42e187921cb4227815910f61084010839f07360b8434240218042061a059c00f0e71022642c80890165091e123824f0ded21261a9877508260bba08cc1eb0232079a23cc4790ace145429d885a904b0b543dd842f03a91eee0a38157047d12163c78263090a0ddc1a5833d00110a9e17482e7054e099a3d5c03b007a07aa050c1bb01420752011c17f0046061239cc1bf0f75))) (q (q (ReplayFast.packedGroup 6 0x1f2a377c4710af21e4a262c2190c3513060868610897f085c33a410d821a185a14fc6c9118e21920f4c4c50d8d03de09180f683af156c21e410d86a610fc2a8871b021a1f5430c410d91b6086c3c940df8ab6138c06f406f897e01ba07bc55b09c617842f285e70b0217b406fc7050ec21e2a06ec2110c69031e14f8382815b1bbc23b4067828a05f2022c0450d9e037c446804500ce0c04056885902a2031c3eb40ad83ee10d404e80a9015a03743a588f2818f088443c862a80cf037c21a888d03ee011403380dd0e96048c47685f680f3026c2a04067808a1f5c03380bb01be0c0421c80450d8e0b3443c835305e2147c2ba87890ff9019e06f888d008a1dc43eb81f7086a07040f481eb02d6019c0058301060e075c06988f100c2043411780f7002e01e423182cb0c961a3c35b86c70d4a069442d83530f12031c2bd857304ee130427984bb101a0f5c1044771911a07dc06f84350e96011446546a3828e055c00a40df81be226207dc0a701f5196e094862283cb006c04c40fb8136005206fc0fb036a22340fb80450cb602ec06580dd11a606d40fb80df05fe1f7c0ea814702ae157a06fc1b503ee07540a3815102ae05640f280df11e5196e07d888d008a196c02687d703ee02a4070465b81f606d444681f7008a0c2405881d502a218c206fc21301be10ea0f2c6a5076e1b5207dc0fb008a1b6a07dc8e9008a23d407d8137817623e207dc88d008a0c2407cc35311b21f5c0fb80ab11e21dc407d80f9045e018400686a281f306f40fb88f10e8e148c0f2865b03d203e420f80e1041e085c0238295026d23e61a9843f11ef154428e871b0912104c17848f585fe1b1a3b0c01b034a118c2a884ef0ec2082a479c1230a69132e11f84ca91e3012c07048e991d222fc474804509891f7e1a987850fbe10fa474c0450db60114474804511df0d4c10d88d88cb7148c32d81e491db026c475c0a70a8123a632583890bed236636d867908c6111a465c541008e038244cc0450d9d223602286148ed30cbc3b448798e261b72422c5f9060217c23ebc1230bed08d611a823706a60bba262c84d0db90bd6019803705e90ffe262843e808b10dc02281b503e61eac446816d10c2079c06580dd0e820e9c0cf83ff0fae051c43c47d7886e05b443080dd11951d061be8899048119b621b816d10c2032c0da81f30232079c3d581d5042a051c0ab82310b2b09041bdc19f074d037e2a8871b11b10116446816d06f610dc2ca86470d5e1a1c2d3843f0aa2156c27784e3008a17cc06f86750203069423187050202082a06fc1f701e6037c0be828502760242022c37b0b2a191c21f855109de169c357888d0872034c07f88390612011433a81a508c61d02022c0ab0b5207dc0b68437037a03ec02f862d0fae011400a4595911a19b42ca87bc8fc7154421d459586f6048c2ca466d86f622340fb816d086e19b41a987e303ee05b421c88448fc70bfc31f826f0e4e19241db843b0aa2147438d87890eea18e420987e301e5227e2a8843e8cdb03fc1bd888d0b2b10fc2ad84e31072154c29c85510e3614740b68439086e034c184826f05ae1c9c44f83530f12165433b866d0cd20edc3ba84150822104c37481c9049e0bc409e80690131227e21b816d0e3607dc07980df02fa04ec0e484150ee920e60fb816d1071223644686108e83043c093406f8e82031c03786e890930d4c44f4809856220223eec71b0a3a08d442444ff806600dc3ee429b8ab214c42a8871b0a3a0d4c3ba88490e7a0d7c22f846104da0a6c27f488d86f622344748619118a1772474c88d06f6239c46fc43f0aa21c6c09188de91cf08642fe40918122072246fc7890bc922361bd88df111a239610b85fc911b10fc2a8871b11c622343ec48e38f1219f2470c64f116310fc458855091bf0dec46ec21b11b710fc46bc5510e36235a46cc7890c3d205622188150aa1235e3c48602899313243354695886e1a52426c4571099234e3b281d4919b02740568548918f088445fc7130dbd2246389879c90b70d4c3c4870f0f091e3630787130c310dee21b878d02da0dec368885b05fe09bc39388650dae1b4444883e50eee22c42b048918dbe223e111863290cb048c2fc485b86f607dc0b68845861220e602683c503091ff610d867a86f707dc0b6843711520f0c1bd478d8f1a185a3dec1230bc11e363c687930c211e7609185fa8f27048c2ee478d860218442bc87130c1d15e630c8521844617f213bc2cd0ae615e41a2852104ed03ee0de80cb01f51da604a84570fb6106c3de4765828e055c2a446b983aa055c15345cf83e205b40da837d028e066a216c37d0d71003e00785ce8307029405c8256809310b40b6804903051ac635881c88ec301ac358475b8ae215240b781e68e8b098c0b083a08e3b05543ad46fd87ee0fbc2ae46ed83ee07ac30385708a570d3429546c1867e157235ec3a107ee0fbc2ae83370f191ae60b783aa8d6b059c3b046b1823e1bb2356c1f702da14340f54049877e0122138c3c3079a09c21bdc3ab075210b40f3819f06f50e9e1d7803f074d128609e84a08d47002c00385408a1b10b40b683ab0046143234ec3dd073605543194681869218a2338c3b907661a8a0c1c16d0a1a1c9a0b8c2d702e2060a32dc16b00c1190e09d878a8a1b0704286462980220024009801484c3) (ReplayFast.packedGroup 6 0x25c389827d0c9e0b341a986a90d7e1a5c168801711c6118c0d5885b0fa615ec13b80c3018a13cc193831b0f02082c1eb80f5098e2032168c2131121025e07b80a704fa025c389879d002e085c31a427d807e09f2122c4910ec5029e07b803f014e091445f40f781ee0b44111862a859307b4363427184e215920e1c4e309e60d5202cc2c900b21d5c0e140f78246114407b835d092a0e2c2f0435d812e005c158c21b0805025e0d1829b06a60b34258878905621f4c061857b0472138c2798705012e0d52191c3b5071d03de07b852f01ee1b2435586830b46191421f80df024619cc10d85f081ef03dc07cc2210982219207bc45101f2088c10c80f710c903e607c863306360c8c193843f0aa2047c1ae84e50e36111c18b82b308c6117c44b8735043619a207cc63301f208cc39e4541812e094c3b3854086ab118c3584245887e15443ee80f9887e154438d82b309ca0c5c28e835301f20d541224541812e0732297c22105a3048c2f84085810a0b4215ac78b0ade1e22159c2b50566122a228c03f0c3a00fc22843ab82d20eaa28fc15510e51146091851e86f7087c31b41778a5e1b3a031c0630c210436211842b09ca1c6c2c5848b02c60fec45b40638f2600fc30080630c32043422882d702ee034c07f88af0af6138c27685410426005c3fb80bb06f515062c286050bfe068c0f2c1c90b36162c37c812901860792297c4330f9513f634b84571059018e01f8451021a05dc27e87930c02068c055852b069a086c00b84630f1215ec27684f30b36082c05d80ed01c6042c01280630a43088c028c2ab00a1147e11185e289fb17fc11087928983085411088de8963103c2cd4451824611443c6446f8ff6225c24344518a421772122c4890826091444b44038432177a1f5c20108a10e5623188c30e2a12221c5c2210ddd0dee054820101c90ac615882b510921c3c245432590da111a16cc33b0d01041e08382d882ef18440bb8792862f00cc01a81de82ef05dc308429f843a191a0bbc17706020a7c30b88b10c310a7e0bb830111ba185a0bdc26105d5009e013826682ef18440bb83070c12183c0bd8578853700cc207879e84fb1c4c333426d84a21cf412fc2a1072905ee1a9832504ee22ba0bbc60f0c2e03e413a830881f70fec0b183a881f310fc2a8851d0e361f744248775056209b422f8461053613f41918506814f199432e884d0ccd00b6153802d05d1026600d8129013101160d381a9013100fe02283eb03ee00fc053843510ce1144248822101f501e60da81f7026e01e407440a7807e06d41f581f7008a029c01c8047009604dc07c843702da12f4430811900be032c03085cf0b2904de0268047007202c40ea814702b2233c15340f987d6029c01f81f7008a03e402386cf03ee06d43638541028e075431880a9043e224207dc7d70d9d03e604e80cb01c9029e01f81b507d607dc022807901d2029c07c83c508b20e2c0a38157047903e60fb816d00f203e4351817c81f307dc0da843702da09bc22c83b110c202ec03c80e9053e147c3f140e98162039c0ea889d0076051c3dd823b05d1029e074804507d600fc367827303ee01e436d825f0d8e029c3e840e9807e1b3c36d86c70d4a0ee421d80a78aaa100c09185f704421b7203cc09d0196039a01fc04507d600fc43380790d9d026e05780ea80f31f5c01f83eb008a026c023804b00f20134025804703ee10d4237889b0e3e02ac33582a702ee05ec065842b085e08fc02f819a80f301141f581f7007e10d423780790176033407c806080f310d40fb874b00f2039204dc04507d607dc04d80ab01d5026e02283eb007e07dc21a80e9019a02ec04d80fb01d6029c2a086c70a5e1c4c45d823081f710d407cc6f7002e216c36340e983ee026c21a80e70e9623aa01fc3eb03ee011401f86d10c8e04dc13e80f9087a03a4065815b07661b3207cc27d02da10dc0fb8553068a03ec2f988390d4209bc39386cd0eda1b0c07480cb01d602bc07c801481f705b40fb81e901f203ea13ec16d086e16a40fb8047009609f406580cd002a01841bd852e84fb10dc34a81eb038200520f4c1f701d504de01f86ce81f3019c316403f862e0fac0fb804501f21b7c22b86db086e05b438987750d9215cc38187770a7e12c418c85f901560bb409b803f04de09f40c241378e4e22ca07cc31707d6011407c84c10d0a04dc0b6843703ee1a540f586070382157c389854c81f30fac0f4813701f107a618b81e88d0b04dc335c0ab03ee039218bc3170982219228fc3531125056e0b68437077e056c1c5437b86fa0dea260c7bd06a601141f581f7087e154428e871b0eea105420986e905e201ec05d80e4862f01141f584c103ee10dc237816d08e203fc33586ed0176032c06683170d920784055877104361dbc21783a70f6a079a18bc35302da10dc0fb82cd05e2147c2ba87890cf606f402f831700960fec07583a7014e1a12335c16d086e07dc21f85510a3a1c6c1a987750f12104c17880bb0e9607ac0798607038219aa35ac04d04b60f2c140425f8daa0f2c14086b504be15023b8c0ab0f8d1d8610c8632898323bc3eb40f781ee10fa237c03b007a016c02e852301e608c204dc0cb0136039a1f5c4c10c21057620a841107d5052e108815d02960a9c16a846e8ddf088c30d44c1808a130437781fb086a)) (q (ReplayFast.packedGroup 6 0x4ec42c41d383a606ec30b8435060a099430c41d383a6185c0dd83cf860a08364418614815301ec054820d0bed074e0e98616857701ec054820d0bf1074e0dd827508e20c1440883cf03a604ec1d8845707b60aea1f3c32f109e1c221edc24b07ca15a444541d383a621621ebc1470a990f4e10e85f8858705b41e1843510ce22f41d680770a1a0b0a1d5c3c310ce22f422c43898d12226a1b9c523097a0d7602580ea86ab10dc3db40dd842a0372193c3b30c5d0c261108818837706ec01f85d305ae0214323862d043a206216ec21d0c6906ee16b8125037600fc16e41bb864e0c240dd8221102d0cd62928488865b0cd43e04327824a06ea192c1210bf10c260dd8085060f049432341bb810a00fc2e0821f0b7d01261ba804907b5021604281ba8507136c45281cb063e20da042c283010a00fc1838125007e0c1c04784910da6115c30883090cbe1be426c84a50e36159c18dc487080a1dda184c5130d9d0c1e2e982dd8e26176a16dc6f900a202fa0ddc6c3007e06ea168c0c10961095627d8254850700fc14185d30c5a088c40c429b879a1332141c125050600fc1118289824616ea0e1c1a503850a0e01f85be84fb0ddc1cd4085807e02142e88097824a1b0a042c085007e09f42e986af0d0e169c36886d3011e1ba422b84eb087e106c18f832b0aa2156c2a9871b09c60d1438181cf0f5a1ddc00f85a5012e142213ec1250bb221342ed4277886e05b438b4085810a09c601f85d904db0494368425f843617e2042c03f010a174c361843f0ab6138c1a8867502f7086c40c41778826117c1674085807e10fc2a98345010a05dc0dd803f071204942dd843f007e17340bd41bb824a17420bdc0df043617120bbc23704661a0c3d685c6814f0a7412f409787a2121a042c1250af901a6214846d08d605ea028c01b0b3601a4028406f815e14f2031c3c306fa0eaa028c49b0b1500fe03180510b5201bc369803f010a191c05881fd104a025c36883010376029a04bc45707fe1f54243835906ae10fc3ec85530e061ddc15083d11081021604b803f80a201bc369803f00c609b43688203010a191c0bb865f0d8622a422b827109ca1c6c24386cf07f60eb40b188c30cea084431642718ac214fc197883e810b018c028803f0cbe01bc13686d104061b4c36181770346115c2d386870d5e0c1c45486a1059a1b3c1e184330ad60db41ba85450a22107428786cd063e0cac27184a70ace0f8c1258541051202fc04284a084db1b0c36984570b4e1abc069843f10a209162a881e58e360786418812680df014403780f8837707f405881bb0372005402380ea80df01bc04bc05100c6025c22486ce826f046c07a411f828a05a40c0409780a21b4401f865f034610fc2a8855b09ca138c2cd858b0186031437480bf0036196a037c05100c6025c037820303da1b3a085c413093a225a037c0510d8600fc32f80630da201bc32381fd042a19d408f810b009a10fc2a884e51186058c0c2411f8cbe085433a81ab08c6169c34386af087e15442a984e50e360d1429c88c30fee111c24382cd0186058c1ab83fb04de12ec09883d30d9e05941d484cf0762141c24b8373093a006c136410b878a1b3a037c0510da200fc028865f03461b0c2d386af01a610fc2a884e500dd025e028809701f3203c3234099837602740ea4097807e014404c80970ce9026632f81a30d860b3423180990be6025438681cb020a1fc204cc2230c59025e01f80510cbe068c3618097059a0c1c35085a70d0e1abc10d85f3012a064c38681cb0186031419684d909c21394253858b05ba093431188970262135204bc0510d8600fc32f80630da210fc2a8855309ca13bc1a282cd0612025c323809900f602a416d85f3042a19d408283e6813307f402682150cea1fdc05d80e0812f014401f865f087e154427285a70d5e034c0d1806f8b361ba40888095024d0166169889480a3025c031805100b202c40fe806f060202642128423014f21dc068409989221bfa03ac1590f8901be0378123116217e410e863280df1b7c1a981230bf6084c1924059812e01bc031844900a209cc01f812300b2080c2248301092217dc37f84550156108c44383c9054d01be0288097007e01d416b80d300de026434985b3014e1b7a04cc2d701a6026203ac8e10c9901be037866480a3025c031803f00a201d41808203089209c402c864b016203a4212842f0dfe120417340e9816204dc07482d501a101d607c807481db07f409b80e881a307540ac86b880eb01443de86ef00a3025c031803f00a201d409184490bed01d6101830101561dc4295834d01da0b5403a80d100ae03ac08580470a4103b610183010156039202cc203060201341e687c30506096402c405183ca047c0d1809705ae018c0698099096202ec091847105ae17e40f080ab0a56088c10d867b08c61e242bd84f3041603b4071810b008e012c02841e581a6025c16b811f0132048c44788448133068c14d843f0dd215442ad84e50fba138c2c5859b024602fc0348098823f00fc33280d300dd03d625a849f10fa0242037c43f023e154438d851d06a619642c888ab08260bc425c806e812f025c07a8645024603de2f8821d0c5503d604b803f0cba03dc36586830b46034c053c1a3024622bc2bd84e309da079204bc063014e03dc12280a701ee) (ReplayFast.packedGroup 6 0x1ecc28d84e30ffe105420c8487080a145a237c1bb022e11bc23982030eaa088c3d14473844616fa237c473060a080c0f686b70b5e1a3c2fb809508dd11ce16b857d0b8e17342dd859708df06cc28d87b2802f005c0024425891a109431f864b08a30c0c3f64425891a07fc45384030d49005e0dd8117084a034c246846f0c9610cc1e182b9089a18dc45e80c1059a131400b846308a111be0dd848d022e229c225c21f0c61109604183eb043e035a201c3cd08e50fae10181ff0b810d1e414865685bf139438d81df090e058c1fd83ac859f115c1f287770ac21c6c417856d0afa171c0bb42c388ae0f943bb85610e3620bc2b685af0d1e05de0d9841c810717043258305040607b2002c005022e06ec04186d90b561a2c359864902ee034c04786d5057219840c9c6f9094a159c1c34177822e06ec2ea8305040605d60f686d48107045c0dd817501a6020c32786dd0572199c0d18177034621540d1808f03760d6c243848907fa0b34060879b0326139c1a282ce857307e416141778fea06ec1ad81a3011e03043cd819309ce0d140bb428b86060a6a041c175022e0a2c0fc80828547047425a408387ca115c3bb85610ada159c38d84e30a0214ec4178487080e102408e823301060a8c04787970df204fc09e85910eb90a8e28e858d0c6e2024373428b82ea0f9422b80d3022e06ec3bb85610ada159c38d84e30a0220bc24387d5080e102408980830516202c161863f0cae068c3ff428b8b5e1a3c3258797027e0a2a0bac11703760d6c0ba820303f2176c2be85cd0b82170c22b83e503461ddc3ed841c82eb045c0dd81750bb60c14134c1ed0db906ce271813682eb0f9422b811703760d6c3bb85610a3a1c6c417817503da0c1427f85c10ed210720bac45707ca1ddc2b0871b105e159c28a811703760d6c2eb85af0c960c1420e832f0fb6025420d81a305be198c125829b0d49035e31882690b7d024e0ba8776800b001408b81bb0126035c09084030be9035e00b8463022e07fc0dd80d70dba10cc1e183ab03da199c45e81ab059a10943cd40d7802e118c08b81ff03760f9409084c30ac2159c272871b0a0214ec24387d5080e102411981b302a2020c06b83cd0606202c0bf829b02c6230c33140d7843a17aa041c24b0106035c13d41b3880e18c42c4880b05721892049c2110c5e08440ff8093101618c2049c2110c6a06dc10881ff08ae024c3124005822e06ec0d98017022e07fc0dd80050baa1b54134c30503d90016231811703fe071c0dd835b05ae0a8c182826903da1a9436e86b70b5e1a3c1f28777000a1072151c463022e07fc0e381bb06b6176c2be85c70b9a0a8c2eb841d101600142e542a38986176a0d9c1ff05ae06cc18182691016175a0d9c1b7042207fc0d981ed0c6106ce18285db0b96175422b8093836604ec049411785ae06ec08b82a3091a0d1c18187ed0c290d1e24681e70c290a8e0dd81170546034c23882d711ce04842ee834708950a8e0dd8117091a16f42298601060a184c30586050b0a239c00b83eb0bfe18543f68609049617f415182230bb90a8e0d58463012a046c38284d909be13bc38d820b090e03c4081810508de101420482a287d706ec08b848d060a0fac21986148903214c3258433089911e61f9869083cf079c3974459843616ea229c4350f5d11460d587f7084b2284274836d0aea1f9208bc1170c310f9e08e849e822f115c30a81170b0a181430584470bfe023c22983bb06ea0f9c195831f08a20f843bb850907ba204c09d84250ee5114e30586050b0a03f430987770ada138c3ff8797023a069c09f875c88a30dd41dd808f0ada159c27185150f2e04ec3f0839e888f048415dc2bb0bb90a46104812f825e0592119c23304720e3a129c4331106094c0f3c8bd0521045e30584570c2a06ec1ad85850b7a079c08b841d0eee0f7407e881304ae04ec0fd8601017e109626c871b080a121a20ec5610e361f5420bc113024d045e22b8095065e1f6c384841b034e06a42b685670236138c28a81cf05be007c08b41e78376115c21984390bfe08040f382570c2617fc3028585057600142ee4403843a18ba1f3c4770ada159c2718515039e072c09d841b073e090c16f43db868a1d0a1c4c01f0b490e1e22b883b08ee0f8408e880286e302fc2cd86f90222014215dc21d0bf90a0e10e85f6849b13ac195808f0f06093438183e10505094e18183c708a507160b3817e83670ed40ea807b0105024e1da83da81070f9412584750ace145429d8386800b0ed41f2824b0e120cbc2b383db0a2a14ec1c7841706e20b7c0498083000903be23182cd0fa215442a984ef0e360d1429c84870912041c1fe835704a2094c0e281b301de082a083c38f070e106420b810704150ae6125845707ca0d5c1ac847906561fea134c3cd03320134212854f04d1008618281590e9205641e4889b0572008444042b982b20f241c441eb836a0ae421b816d03d6032c1d586a70eca0f140bf42b98db61a94182829a84af0c1444141e78c2e0ae4182845283a7109c1be889d04ad02a613a81bb03a609bc0548739023310d4182889a815306d405486db0dae10dc0b6824b03ce07ac08c80cb05761b7c33682150b9e233215dc2cd0b6a115c1f382bb0bf21d0410987b5074d02a621a8305099a219c13283b10daa1b7422b80a907b6)))) (q (q (q (ReplayFast.packedGroup 6 0x79c05440ef822601240dd835b01de182c2c2860301eb049c20b8463034a1224078c7f3021d03be02480a9100a17fa024c091028207dc07a80f101de0ec41dc832b063e05540c38049020701343f340ef83ee10f42ad84e301de025438280810cee012433c40ef887a154438d82b30aa614e41a284ef0152027410f863908c6121c32583fb080a10dc0b687170c9203bc125810681df1634077409d8c3606d43188347078219b404e84f481e302a407a811b0282001433d85b30d2618cc231821f0c9a069404a81cb0db61364270843702da13bc38d820b090e0414078810307f6101420487fb0e2e12dc12886d6828303d412180a90282180c26c84db08c61c6c2a98487080e10f20a0c6030bfa087c0a085fe8487001430b409183760d6c00285d9073a024421f85c508c617342be8244812302a404882430b79024604880a8873b02a407a84588297057c0a541d383fa074a024c4370091074621b839c80bf06f402f400f886e003a0a5c1d102950f6e4148874833706fc0cd41d38842074a1b9c1f706e501261df804881d307f407443c1886e173a1d3c4370eb50e761df86ac80bf1eac02f43898866155a007c1bf001d0e1e01b880886e30bfc282434783fa227219ac3c709b90b661bc87a680c710cc03142ab86820b620d6c437085901ce0de8072804f0aac013411381ea044c05440f581ea02a400281ad04861d841dc83b104320c7a195c1f707621b843e78670863f07dc31887cf0c490b761ba871c84870ec400285d90766175c2ea83750e3a16fa0d6c1bd08d2001430b83b3077218543098609086e0dd421882cb042a17fc04a85fd07ea14b207ac0a9035a00143b0843d0aa2156c38d84e30566046c0f380950396105424383fb04321624310863101ea05b421b87170c5d079e10a84c4835b239c0544091800a17642e6857d023616fc24f80910e9d044e10d85dc81bb06a40e540918afa171c04a843d0ab6154c27183450e8602441c481ca815300140dd835b015216dc34b86bf0dbe037421f85510aa61c6c1a28113011e04840c9c1e7023a0cd2089c0a90226193a08cc1ad03b5044e05480dd02420b742fd40dd8152046406e864f000a1b7c35f86970b6e044c333843f022f15442ad84e509c60dc2089c5b70d7e001436f86dd0bb61a5c0dd835b087e15442ad851d107209bc0a986d90366049c08981110f09037608c80a9022e199c00286df0d7e16dc21f85510aa6139431a821d0bf60a1426880dd0cfa118c46181ab059a059409884ba822f176c00286df087e154438d8117090e118c06e867c822f06d40fe85b907f61b740b6843710c20e9c06581d28153115c08b80a9000a1a4c2d986bb0656023c12181930cc9090e00280a906561b6c047863308ae04640b68437063e1ddc1ee88b3073a1c5c12183fb07b6121a18fc0050ac21c6c3ea8113063d0cae00286bb0b6602a422b811903760d6c1a3866503461f6c20e877711660cac36d4347800a176431980a9023206ec1ad81f704ee1ddc45981550db605b43d042778d7616cc34984570ac215b420e871b0366121c36b86db07f609da196c3bf07810cae1df83750d390c7e04786bb0b661a4c2b6856709c614543ff8797063e007c3a1431f834e1d72054c0a9063710fc2a9870308ae154438d8487049a10043bb40a98152048400281ea8153115c08c80050152045c0f542e18ac21c6c2038486849b115c21e85510e36121c20286f083d718cc2fc821d0c9902a622b8005065e1c242b085670236139438d8555105e121c203843d0b6619342ec8633093e13440548665042219ec46181ab059a05940988544815307f40dd80a903d5079e22f846108260cb208cc61908ae001430b8117887e02262a885530e361c0c18d402187661bc2002c117000a0f240dd82d7004212342298577023202241a3827503ce126a044c2e1091a1094044864a8233123422885d7011309d40f34021823206ec08b802101a61b7415c86671052022208cc0210112023c002811708ae046412681a30df2172426c84a500661c6c27e8567105e0e1a126c3c90cc60dd422787770ada138c3ff8797083604ec23741198112115c01080d3022e06ec14582b90d4a1adc2d7868f049a13ac2b9832b063e121c08e87fa8113045c0dd80050042125c0ff864f0c960dd421982d7011204641e482cd0182186c0aa881307ba0fbc3bb819d0ac209ac3bc449785ae094c32583eb82420a0e14186308233198c31b81ff04a50226069843503f20ae436e864b0166115c0ac82cd01110086002811703760b5c01085db093a1b72010c2d70376045c00281190042068c1e4835b08ae1f6c1f5825306ea080c2be85cd083a1ddc2df83dd0f610fae1e4835b0d6e16bc2eb841d060a080c3bb889b0c620f7428f402181060fac01084968233046433185c3093b080c129411983f2046424bc2530bad11be1cd839f07ba090c3bb877d0f590ce61fa83390e39114e101875485c312340ff840305c10f6e1ed8572802f0f240ff815902fd001600b86d5002e06ec002848d022e229c4448649040607e42ea88290cc1005e00b8005022e06ec2378453068f06ec08b849708a212341a383030fda126e4148662892f123418282030ec607b43524451891a175c22885ca88a71234145845305721a92237c46f04961e0c2b9808f076a) (ReplayFast.packedGroup 6 0x1b7c012864d01aa176401f835b01ae078c12d83cb04ee1ddc31983dd0fd5078e03a81e4822b009403a864d01aa176401f835b0d7616cc06b81150bf2078c33280bf09b6020a0f1c03f06860bec055876f10d2211c0fb866b06e603ac06581e3008e012c2a4805f03360514112411580ea1b7c22b80250c9a1aec2d9869303f619940d180bf056e136425283210662139438d85670b361f542438777022a210a0fdc1fb01ae01d4100c26f0e7107ee03a86df004a193435d85b30d261b5c0fd8665034602fc15b84d9094a0c8419884e50e36159c2cd87d507c6045439441fb80ea035c0f2c6df004a19342ec803f06b622cc13b8776826302bc17640f585f60dcc21182e681af01d430b40d580ea02a600186c88107139c2b980f480eb009403a80a90262020c06a820308920f24266803f0eaa192c33186dd02ae13942c580d702c61fa206ac0830262009403a80a90bfe00fc0f286010c2a10cc39783bb06ea123430c845702ae15ac272871b04de162c06a848683d70f6440941e5807e07ec1e741c3885211ac23681b184c20b92041c1b100ea04c401f80a90106080c22486dd032712341a0840303260992041c02500ea04c404181b1007e02a40e186190c0212341a085fd043219ec231805900f61be41b2870709b101661a0848d00b21e6432a875907e21bd20e1c03f0e02123430c41b180ea04c40d884490daa009403a8131010600fc0d8844906b60b0a0d8c613004a01d4041803f06b6182c2c2860501fa05de3bb81770ad9020e041803e8327108c20f82c48107020c2ff413180ea0014054860f04060b22086c0050d8d03be001864481530c1401f4075804a16f409885db032600942e085bd01de04c42ea85db0bae0f0c00285d10866113424685d306a602a42e185cd0b8e15f403a81b105ce043426c813708e616ea0d8c34d051101d600285d100f61be426c871b0f12048c2e285bb117601d2098c0ef0b7a170400285d108ae04c42ea83c9099a170c0ab84e50e36162c24385d702c60fec219871682af068c22b84d90ac202fc3df8777027613da098c5c101de055c09882ce82af02a42de40ef8b7a170407785db02ae17540c9c5d7013a16fa0abc57d0b8e173400285d105f2174c0ab85c30962030c0c985c50f120ad42bd813f0385064e00285d105f2174c091845882af0bf4137843503f202cc2eb83c302da0eb403b80230a9503be00285d105f2174c2de80ef026317042e685c70afa170c25888af018a15ec27184ed05b503be23880050ba20be40fc82bd0bad01d605180b50a95009601280750e62176206ac3fb02c6201a03ac20103fe16f2012c0d500060094364803f05f602c42da861700ea00fc17d80b10b6a06c430b402581aa04c4012803f060202c40ab85b90c3220940f28192804b00fc058847106020094077861503cb226c0ac8880804b009418080b1089216c40d8c825032703ac0a5c04d008e0a9a012c0b108e20c042c386150866202c2fe80250295055e1d184230e45009621782e9004a0a9a0a5c14b03a9009601280ea8263000c06a803f060a0b2430740d5800617442ec85bd01aa07b42eb40d585f2174c09185bb043a16fa054c8670bad023e05c80a50a9501fe21a881a8093055c1eb4003809201fc04780030242064a001c07f000a02a4024867b0b661aec1a88463034a1364090811d09de1c6c3c0820b090e122418a82a307fa000a03fc0a903ca012431d86410b1a18e42318131087e15442a9864b09ca1c6c243812107f6064c2ff80d505461fdc03f8637086e05b438b8649059a06c2098c1e503d502a60f280a9009204c41218193011e086c2f04243800a02a4098825e83d7001432641e5815204c424a41e18cd2118c2934193809210fc2a983450ab612a406c8833009210fc2a8871b0566154c1a281bb06b602a4238819283b70f9c27284ef021504c609080488223139438d88630f35041e0548005043e18ca081c38705dd03be3908257092102461d58491114d01260778091009206ec1ad80a9000a03c207ac095024d03c607a82230c4e187c2c4861d0356118c09380f103c103d62f685f90b0210fc2f2855108c60792077c0a901220ac204ac111106210540ed409181de025405481030c0619bc30f8107012203d431c4103820603bc44f812989ca13bc38d831705660a14085c4d10209041e10f861e820b06ac23182911185040e0778095009202a432c843f0ca21544231871b090e101c30e80f506f503be00280a90c6603bc4004095820a03bc1ff8095056603d42038487082a1ba207ac095009202a421e855b09c61be430e86530b22180433181b3013a1982077c11b012a012405480050cca16cc34986bb0c66068c37c8285096a136427084df09c61344272871b094e1bec166858b01de101c085848681df185c35d86930db6059404e812902621b5c1b784610a2102761df82dc812319ec1d883b30cf20b7433b4049813a041c04880ef03ee01240dd835b0152001407a81eb07620ee4195831f02aa1c740c38375020507ae00281bb06b60124083809d01ea02a421e85510e3607841118141856616040a085e483c30acc30f8589028103d633d85b30d7603d204ec10701de012404881bb06b602a400281eb07fe0acc04e821f0c7216340a0c46303c1044e1ae8060820f02a402482b0820b)) (q (ReplayFast.packedGroup 6 0x6ac3cd845709ce13a427887030aea082c1f187770a7e04843ea831506c100c600786df0dae1a9c012804f00621932027c00f00c600dc00186c9004a034c0f88633036a05440ea80b9014a15240598167084205f409c804f0316015c11880710e8d028600b83db0c99005e00b802480c7003c36b8025001e018c32686df00621a9a031c00f042218ca01bc00f0c2d005e319812107a5003e012800f006e028403186d301ea199c16880c10c9e103c00b816303bd028601b800f00c6000c365826f0dba02461e482f908660dd40f68727033a0e940b981ea80c7186401bc00f004a00dc03181750122055c09283c90d0e197c1ed864702b207fc09085f3090a02dc05081d5037200520bac063103a0092031c037001e00940ba817703b604841e483750f1e10cc17c84cd06b6115c13781e300c61c9c2b583430a8e00f416a802a83b7003c01b82f902ee0f2426681db02e9078e2f185e70bda0f6a0edc35b004a198c35b868f07b505de0ba81c7006e0be4007802501a605dc09086150b0e17f42ee826f06ea0eec17c8435035a067406a83ef05aa212c4094177840a08320bac037001e00940bb83c902ea19ec0ed864b08660dd430d815510260fbc137819c83b70be41e484cd01a6005c0ac81ff02c600f43e2889b110602e40528421073e0b8c11d876b009e01941b1834f033f0e54331417582ea066a07dc0c101f5066e09081978c36085c2f0417585f207fc0ba4177806e0be4007802501a6065c2238176832f00dc17c85ff001e07d41064177840a05da07dc4e50a3a03ea0c6c46b08da070c19f80ce82ef220c3254175910604a61088630812312442bb4037806e00940018096806f003c012835b01a600dc00286ab0d0604a404880d68253001430740378106000c32281ff006d024615c810c806f094c363400f804a003c01b861901221b4c07a82d10ccd03d624885130db9024601b8619001e1b6404880bd804a04a409f813d0c3203d433386970d7e04740ba84d909ca02f42cd41758b6e1a5c35f875c826f048410b85fa8253009407a8667034602fc25584d881eb0be443386dc805700ac1734037801e009401b868b0d6604a4012861301ea009406982b90da900de0078025006e05d422b8157022b04dc08a417586b600c434d867f07b6195a09bc2370472194c0d188a0806f003c0128137006e04943504157824a1aba09bc00f01220be401b860910ce1a9201bc025006304dc09f813d08ae0f941da87770ac215b42b3871b09c6140429d82b3090e1224119840906b21d7401b803104f104de1f283b50eee22e42f741298cc204941ed4115824a0f6c32f4113814602d400a400f801e193c04880250c3207fc08981250da5044e17c8268801f003c32480250122184c07a81ff05f205d207dc2f30f3503d609286cc81ab0d0c392802b85ca00ac051823a801f003c048802504de035440e8307004a124445381250d9d035622b80d501ea18dc32580c105be158426140f585f207fc0f683ea81ab111c2ff400f8122009400780d501ea1244289881c81eb0a0c32540f1843a18c206ac0d504fe048c30840d582461b3a007c0d305f2048406a82b90bfe161c2ee81f5001d035617c86150c9616c42fb81f9016e2094046400f801e02dc1a1872510b20bb416a84ae812300940698091010a00141ad86ab0d061b2c30786c701aa035e1ed865c81ab0ae404240918122020a061c0030d8d024601280050c8a168c35586cb0d8a115c048865d0c56084433d84c303b61582048c00501221b1a04dc0c109ca044407d81de8107000c307407f866e1b02013c02704ce0aa40cb402580ea176401f80d505f601fc01283410e1604c42a48617009a18cc36d83c5023d009603f8083027601d42ec80250c9a00fc06a82fb06b616d435d85b30d261b7c30b806f01ea1b5a037c25b07961d34037885e80ff01d4061807f0c2e026c03a863280ff03540618083027601d42ec803f01ae0454078867b01ae009403a864d0dbe035406185d9007e0bec1ad86bb0b66044c1bc807f0cca1b6c1df81570d3a1ddc094841c80ff01d4041813b0bb207dc0b3807f033503c606b807501aa030c041813b0bb200fc0788115866e0cfc2ae83770db60efc1cd86fd0c6503c606180d700ea176401f80d505f6044c07886328227045438585488187020c09d80750bb20094326803f01aa0bec35d85b30d261b5c09f813d0c2e18cc0bb83410e16088c2fc82190cf6044c332813709ca13bc3fb8105018620d209bc4d9026d044e0fb826f0db601fc0b686ed019a044c023817c82ef01d4012864d0dae176401f835b0d7616cc34986df01eb22cc0bb40f1916a1b6a04dc09d0db5020e01280750c9a026c33280830bb200fc1ad80f50cf61e2c26c812901e103d604180750ec1026e06b809b00ea176441c86da8137020c06b80750bb2035401f82fb04de07dc1a0870b01ea1b6c03f816d0dda033408980470135044e2a483a706fa08c40cf83ae81eb01d42ec80d703ee035401f808306820bec2da81bd031a03d4117822d0225063603a808301ae176406a803f05f60d0438580af0a9206343194131815e167208ac2630261020e01280750c9a176401f835b0d7616cc34986df08ae045433281a3017e0adc26c84a509b61c6c2b38083090e1ddc08d83850662210a08ac11500ea) (ReplayFast.packedGroup 6 0x1436d811502370c6c36e411584421f5a086c6b70b5e042e21f845d0ab604260d584ed09e60764104810f057e04ba028c1ab0aa2156c27284ef09c6043c05f80510395041e12d834d0d3103f60d2845d06d103761f2832280fb01f406e40f7834a1ea2035c01b0f02082c24383d5025601ac3fc40f184ba0964306406f80de0f2c35a878f029208f206bc29900260024008823b047e0b92044c457011103561ba87910dc61e3c0a488ce800b10e400240bd870a046c43f40b587ca0ecc0ae86f081530bc417780c5070d028e19480ac80cf059c03340a187c618ba04bc45d087a1544189855280830104124827a81230fbc13e408d87ca1b12042c34b067a18a203bc1a3034a1942012c0030c56003c03b85f1004a1b142d186ab06b60ecc21e85510e36105c2448463042e19ca03bc00300ee1b1434185a30d5618ac10f8645001e01fe1d981b303ad01de36286cb00db005c00740318016001c2a54025807e06ec2e8401788ae1e52007c005006217e40078005111d003e0028271001e0014031801700da096c17b85b5004a18cc35e8161029a152409082d501aa17e2036c2f708560ddc03f86e280af096c1e58159073e217c210842700ad005e00280250dae1b7c00b864d0c6604842fc82170cf6009400286bb0b660a8c39f808c802f001400b4063800a02a202cc0870df1015e1bc8182800b0164002802500ae018c18381250cbe030403685ad0b3501b637c808700cb18b411185f280c70094002830900b1015e007802500c6001414d82fd024a015a031c063000a1842031c12500490166002800f0006124402c83c700ca01b403182fd0f72096c22a844d04e60a040bc888480db003c002849100b2019401280030e5a0bf404b4065801e01641e38005092200940698065038e021417e8455089a10d41024059800a1244007802500da0f3403b808505fa1ee426686dd08ae016408a4077801e009403683cd000a124403b82fd08aa07fc18340778006191445386c680db0014248800f01061ee403280770db901960028491001e009404187b905fa09d440c80f1090100160078303000a12343f6802500ca01b404883cd05161134211872300f6209c3314091801e0c0c002848d0fda00943188223104101b6007830300da001603281c7001e001404880bd01420f34112822702aa0d0c3a6842b11450286050800f000a01940e38091017a16e401280a3026e08aa051c25b079a0d0c24285631176228c051823e8143019422b800f000a02f405a85610e3620bc2b684e301220a2c1e6802506060d6c06b81550142217c331807b0df102f607b86d900ca001405e809081ef115c007809105160094032835b00b203dc33d81a5023a03f4261808d0ac2135c272882b00a503f6330868b07b502360d2845707ca130c2b082e109de1c6c04685ee81ef03dc02cc457105e1acc02c857281ef035c10b812103c5035e30e862107b50246002800f01220f1c2fe80a10c2902d63bb853f07ba0c6419a409180ca186403bc02508ae01dc33d81a50c16161430980fd098604742b082e1096a13bc38d85ef0e7e02363c08487027a062203bc12111ca1772002c0050d96019400286830d5600941ad800f0c1e0a2c06b406580ca003c03b848d0f72192c032800f00ee12343dc844a80ef003c0328077011a0f1c05a83430122228c19a8225085606543a640b5801e08ac32580a184b61e440ca875e81230c0c0c6825b078e0d0c2b188a3066a02d408480a3085610bc2a1874d026a04cc10783890c950236327864908ae1634320800f004a130c2b084e509de17fc145863703360f9c085867a80ef003c181802500ee07fc0cc880b08460234086407780620aea036c48d00061fb4363406581de0094090800301ed016638184c2809f000c3154037832e008e10982110bbd003e011800f004a18cc111832480630484012402380b2003c012802300620494316806d0d9d00c602c80230792041c137804f001e009424682f9068202442bb844d0142108c37a82e507e60e5c018867b06ca0dac1a782c700ca06040b1819e80630be424683c9089a108c391807b04de1314413848d0aee00da011c10700b2003c012803102f619ec011826f060e0494231865f0182172436782df023a01f404584d90c7a02fa011c0d3086a07e4059812503f209bc36783c302da0eb40118077002900c60278059001e009424682f9032607e40b9803102ae19ea0b9c433078611320abc34105f2198c246875108c613a42ba886b091100c617c848d08d200c410c8423089a0f0c318410d824217da083c00f004a03d60908494809f03d40278059001e09bc0028063091a041c1e483390c55041e00280630c8a009436281210be2086c33d84630d061aac2d180d3076a1b1c21982b90786197404d856b09b214dc1b6811d06ce1e2a07ac0f500b207fc01280d3061607b408386c681eb0164007848d114e0432050c42908ca119c0d84071843218c202cc00f004a239c02c867a80c702143224059903a208c0028463091a17fc30782f906820d941a784890af6138c38285fd00f6016202bc0050d85013e002869e806f02443314031891a13e2007c00f0062199401286df0d761a4c09280a08063003c0188201006d00c6007802504da003c36b86df0d761a4c012835b00c619ec00180310cca))) (q (q (ReplayFast.packedGroup 6 0x10fc17781630ab209ac2818531001a0abc1d8835f031a014c054819d095a134c14e827b008600040b240a382b2096c005839e805b09d41db802d0146044a00ec01f003a073a04cc1fd0131020e07e848280430084041401b834a15442ad84ef09c608243c5870500fa04ac0d6801b0931020e3398645034a168c341808308c6014432e81170d8a0ecc3e880f7025315442ad84ef0e36138c0944117829e0fec1ff848680a3014421f408d822e032c0ad406381be10fa010c62b00c600841ee808d02be05bc30740218042018e10f86ca80430084031865d026e183c0af81f1007205fa09bc0310c1d018e03186c9042219cc22e813707621bc209bc0630d920844339845d026e1a7c1dc86f0826f084433981ab00c61b2401081370ba2183c0af804d03fa061a031c43900c5008636282110ce61174010800e818704bc061414f825e053a0bdc2d302f21b8a07bc0f70c89030e06588608053030c01480030c1e0554315410b82f6042a035c17b00d5035e0bd80d681f305ec07c410982f60422028c17b00a1049e0bd8126836305ec1ef40bd82f602f204bc17b012d06be0bd81b2835b05ec1f3419f82f6105a0cec17b112d037e0bd80de833705ec142419982f6091a0cbc17b0eb906560bd8332832705ec25a405382f6014a0c6c17b096506260bd849e82bb05ec0ee415384de054a0a7c03902b904d61dc86088187030c0148082818700a423384650006160c1f9816e8053119c232842704c206340c983b103121194233826108d210a409d802901860d241758135001e180c2ff81a50dd504d60a780a50269030e232846704c200a400880130185064e232846704c2109c23e83988053119c2328429005200241a482ea831311942338261084e00c41cc839f0f1e0fcc4608188831b0e841f980110026002406141898022030a0c1c1590e7502660ac809883030054005873282f7003c1ff82b281f30f9407c413185fe04c201fc365007d05e619b803e827f0d0c01f411385f600fa07ec341007d037617b803e80e300bc03840d582aa05ba03ac25b05fe035201fc03f0c21019621c8074807f019401f408583822322032c0850d9a206403280050da21abc34385a701ba09d406b883d0c8d035e1d983e500061f4405a86f10ab6154c09f813d0822138c29c8703071e01f406b829d0705037600286d1010a1b341d9881900ca1abc2d386a10886156c2a984e30a721c0c41e8647016a01f41f08795027a104422d824701b9021640c80030d860014316808501fa0a7a042c62d02aa096c1e5839f012210ac1bc808502260baa07ec6d10c5a12fc03286a107721abc34385a701f905a60da81f103a903e61d9843d0de2154c20885390e060e3c1c8847b11aa168400f832f04a901fe005843080cb1b4c03280f880df0bfc037403b807604bc0df843080cb184400286d300ca1b4403f809d0c5901fe2d386870d5e01fc366407185fe01c201fc03f0ba504360fb8168800f001c0864071800e01c2078c00701e101be003806e80af001c02b402b800e00aa0b6c00702d905de003882482eb001c0c14173800e1eea0b8c007035d055e003823a8287001c11f4135800e0a3206ac0070a79018600380608187001c039854b051a0a4c14a803f01aa030a039c00f00e610fa06bc3e300fa1dec23b847b0392055c22d813d028501ce00380d70006157c0398295026a132c09282aa826b000c09a40d78a9a001c06b85430006157c3ec8319099604d63d2813481af001c22b85530e06156c27180030abe090411d877707ba1f6418c84cb00f6073c09d83a10f2a14ca06ac35b05f60aac06b40738a8611c4001855f01aa13242a18121000e11c4001855f047e090414a8171099610fc2a884e5115a151c039812f0e310356003829500f6021c0b884ca80830b04020407181aa01c20b7c32d00e1026e04d807082db074c038416986aa01c20a9c15300e1027604e8070823f047c038415b82b601c20b3c69500e1057638b8070823706b4038411783a201c2071c8b500e101763c8807080b71e84038405582d201c201ec16f00e100ee1be8070807305b40384031877e01c2017c3c500e100561de8070801b0ea4038400b86ea01c2003c00f007a001c2c7843f0b32167c0178116800f015402e805b00621cdc003857f0162005417d80390076038a003c03d087e1544272805500ba016c006800700161d443c38213026900c616b811a802b00fc0068031000e002c092801482af022c0e6413383461ea2035c117087900f62c9812f0266081c2c9805d00b600f401d823103de06840da858f001e118c2cc802f0dd210fc2a8855b09de1c6c271806b0f1504ce2c9805d00b601543c38133001a002c0038157006204d40a4821b0b71055e01d803d01e607dc2c341498636003a09ac1210a6904ce2c9812f886e01c208dc00d000e002c061c0030abd01c600286db0236030c325868f0b5e04bc2a8855b09de1c6c27180710cf2069438281298f160456231806a821b01ec05781cf0a7a12941cc85670725030e094800f0cf204cc36780c3022a198c0d5810d01620522086c1150cc6043436e81ab026a05262eb81378f36139444f413586820bec38582e7085e03b430a41338cf20454331835b007e215c2eb41158186045436783eb0bae0bec03c8614825f001421f86da822b) (ReplayFast.packedGroup 6 0x10fc2f38581014a02e403985e4808304bc02040b9815e17ea052c005002e17e2051c0050bf2035404e83dd025a17ea047c5dd004e00142fc85e1087e179c2c0807301961792039c0830037118c00d4027800a17e4013843f0aa213942ee81fd03e216ec2f180ad0ea21792013c0270bb9016e05880a5017201cc0474027800a17e402d85f5004e0f9405682ad0bc9016e0138159014600142fc85e70b0202b42f2805b00a200e42f140418082178a051c0030be200142fc83b107660ee42fa80a30bd5010600280410bf1035e00186ca8013004c004401180061b12004c011001201cc2a5402b8e8a00aa06ac0d50055033608f802a8197038c0154085810a00aa048c0910055027604e802a818f0b6401540c587de00aa061c223005502d61fb802a81670fd401540af843200aa056c2110055029e0b0802a814305440154097842e00aa043c21d005502161bf818e803b156c2a984e30a72007203ac42b06e201d2038c00f00e20c6c2ed408381820312038c00f00fe170421f802b0432088c038407f843e00aa038c5bb0182171202cc4570de2003a02bc14d0055014e0aa802a809f19241db863e8057003c015807e808f03740bd402b800618ac027861f00a6079c023802b0c3a003c310858900ae04842df806b07620ee400586250bfa1ccc23f807080af013c158861e80a7003c31787d10ab6013c30f86210b12086c2ef81af042a186a023c04f0c3e11a402380830436048c2ef4047809e187c10d85df0056187400786210b12014c31283b90886156c271808500b206bc2df862f00ae0cec0234085809e079c30f4053809e187c10d85df001e18842c48053008e18bc3e8855b035e079a029c04f0c3e086c2ef802b0c3a003c147829706760b4c1fc805303ce16fc0d180870dd1014622e81ab0de20fa404b400d816207f4006404f80561874007804f0c6a1624085404f8056187400786210b12014409185df009e0d341c5806b024a16fc02b8625020e0c9a028c05101fa013a028c0030c56118c007802b0c3a18842c4808500a2186a042c5fd092a04842df80b10152044c43880ec80030004007407f863618d202bc00f077209d4015861d0002044c015861d001e18842c4805700d60b9c30d85fd085e03a202bc02b0c3a003c03d80b10266186a016c02900fd00ae007802b0b1202142df80a10c5e00b431283b70fde156c2a984e30a721c0c02b863507c601f426180b507ca104422d813d03320e3a016c02d0c6a015e04280570b7e086c09085de805b09d4050862f010a16fc007802d0055028604285bf00ae00ac09085df0436003c21f85530e06156c27185fd0c42162431a877707ba06b43b980310276010a042c5fd010a023431740858bfa07dc0428625009a00e40178184803b072440f8711034e06a400e80c6810b00ac00785fd076e11042a985390ab6138c2a8851d03ee015c31085890142106420d81a70352093c24c812f00720214079813b01761c44178835703610286015800f076e11042ad84e3039204ec042c5fd03ee015c09780390bd2017a033c43f0ab6138c3c5813d087e156c08e84e3034a1ba4045819680af00ac30f81a5001e18842c4843f02521ba2016c6210b12035a015c00f0c42000c02b8635005616fc22b843f0aa2154c38d87030fb21ddc15081210faa121c092830f07a20652015c0570c6a00ac31280030c56186c0da81f30162075401681830bf900de0918112805b115c007862b0c3606d40f980b103aa04ec3108381076e1fbc05685510aa61c6c29c8703014e028401680370c3e1e243ea8357032900b61c0800f03e606d405881d508ae00b4214806680af00ac31280030c56186c0078057005211a4317861f076e17f424a81210b7e026c03c40578c36000c315805700cf17f4030c2d5084606d40f8817303aa02c4059817480af04bc30d81b50862018402b85be80c303d430d4057836a17f40b68039018500ae001862b00c2186c01580f50b7d00ae00780030c5609d430d81b50c4218d42fe802b006e231406e805700cd00ae30d80030c5617f40f880610b7e08a405b816902ee051c092813f01ba00aa033c0f90c5d018630d82ff00f217f2023c3ed08f1009e24a85fa804b02340698025008e07dc01380af013e150c033861a808f009c057809f0a8607dc06d8166804f021408981f70196012c0138061019a0392013c0cb008e01340428113011a186c013854305aa052a013c16b037e05140c58139004e2172065c085022607a2042c085019a07dc06580610096037c01c818481bf0d4c002864d010a02ec1d888f70875032e002864d010a032c06f83b10876154438d87890c7206f4116810c81bf037c026804704de046c2a140df82d607dc0c2408d811a054a042c03903ee037c04281670a8502160fb812f0109037e0fb804701de02bc07040c588c6154438d80df033e1222060c55b09c61544277810081372054089408d809a0232044c2d50285010604485bb018210fc2a884e50ab2140c28e85810bce03ec08886e504d60d641ab809b0762064c3fd838700820462054c11301fa1c2a044c43f015202242fd40a9887e154438d80d30002177c10c814080a70bfc371404380160e6a006c04d05fe03aa000c89f024a0d4c272851d0e360c5c11a86e50eea122c3bf80c50826118422f83fb03b2)) (q (ReplayFast.packedGroup 6 0x1641ee843d0056156c2a984e30e0600344688013086200fc03780158182180a000c0030002012c0238025005e14a2003c00f0012001c02781350499001e008800300320bfc00a8045014a04ec02a805f0112001c02840098012194c302869708ae08e411b8003002e18ec0d184fd003e13641ee80bf02760122009c2d3011200dc01e8055010a004a00dc07f0052007401b81bf007a0154042801b00750076005805d005601fc09780890a860704016400d838205c40de80230c8600c2001c03500050026008800f0012199c2db800d00d500260018011003a002401c8009001e011432b83b9025a0f7402b8600801301040d1800b004e002402180b907ba01ec03087768083003c1d8824c8007004400180708073014c30040278276044c02a805f01120adc18c870b02ae0b92004c027008200e2000c0090001017e053800080a7014c000405d8166000202dc09d0001015e06a8000805700ac000405580ae0002028c87b0001013e0a98000809b0234000402d805a0002025c181000100a60148000808f011c000404380860002024c16f0001002e0058000802b0054000404580ba0002003c007000101060488000807f070c000403984c2000201bc0c7000100c62228000805f03140004027873e0002012c0b50001008e1d080008033096c00040118022052432785db0c32005e00080b1001600c43c781fd02b202641cf801703a900460a480410c9d0006008806d0001005e0dc81568023005c324800300ca1b5c00c86d9087e154c38180110d1616ac04f40118022006436c801d9162003a008c019001e10e424780170c92006436c868b0b56000c2ea8011011e044c01f834f011619dc0d2845d0d1a15ec38d84f3021e02f200cc4710001005e01386130142004400286d7000211c42d580ad0cee005c00c8169016204842ea4017815a19dc309801100021a2c2d583b1002e00743304017814207c40b4801700b5007622e809f021215b200dc2d3019d006636c868b00a21982006c3b90d5218641d986d9001a0024010400d87721aa430c83b30db2176c06b800300ba056432740018042003400086d90c9e000c2ed800f0b6e1a5c00d806b0cce0b5c30c843d003219f4097855b0aa614e4271800303ee00e402f804b02fa04ec0d781c9008a007420c824e80370ecc00740198c9e000c34b85b7001e020c3e84001801a0004034801b003202bc007843d0aa213bc272858d0c7204840cd80710bfe134401281050c6d006e0078671087a008c057801a8047003c338843d000616ac3458083015e19da000c00d000202bc01080230b561a2c32480730ced008e00783b3087a006c01a80fd015204c42a185ff009a00bc066401b80d2030404040018002049403840018002048c1584001801e003400085ab0d16192403186768003003c21f802111ae0bfc007804d000200940fb8353087e154428e871b0d1a020402780a305ce039c16580bb0e55000600780010c6e19442c8865300c5003603f8619001a003c03e843d0aa21c6c27784e50b6e008402a81fd01620124333809503121344082867d036e006c01b8022809302c40b480790092026c064867c80ab176c020c121004d003603e800d0041005e0a381c4801b003c21e855109ca01d400680ab0bb6049406e808f00ce0b9c176801705aa03c412e866702ae01240208055032101f600783b30db101d6090800d0bb501be08980a3011e0b9a033c1790549018628c86f8804f021c013404f869a009a00dc17701a1006602780b6802f10a4030400980ea01ba001c00f087e000c0908027012616dc34b8097003619f2001c125018604840138003087e156c27185530e0601f400b80d300320f840658067039204ec004809702de180a061c1210186009a065c3e1082a1dec23a83e90329030e001843f0aa61c0c03e80ff061a0f843bb83e9032a1f62033c0db0ea5005e09080270196036406180170b6e1a5c03340d98242009c06580170126025c33e40cb8242009c06580970ced024e0698034801302d40628008806b030c013812100e100ce01980350f921642010c0030041022e04b8026808b073c02281c880430084007824d0042115c203840b012500860108673015e1b2a010c00f0872081c010407d80fa0484013407d887e154403e80970cd101f622e81a51059007e3e684748033116c251830f087e154428e801905ea022c2ad84e306220a1c08e81ad032e1dcc2d2850a80330a1c22d8795087e154c38184750ab6138c03e85590a0612a42a8851d09460c3c18886e9039e03640d384930032007c08e840b081a09ec08140db8de60a840ca40cb8b561a2c039c00f00e610fa05ec45d0ac211dc3798127063a057205cc2d3022605e4173402180421b2205bc0050c9902ae05b8026814b0c6419482ed014702ac013409f91aa02f2037c25b00de027c16a886e811f04fc01340698186009a020c5db0ea219f2013c0270bc200142fc843f0ab6138c051878b0bca02e402080a50be9010601385e1000a17e421f855b09c6028c3c585e50082023c2a98703000617c400580af0bf607240e781a1082a1dec03d8475063201a41ee843100560222051c0a3019600142fc80270bc210fc2a987030bce160403985e50eee02e2065c3b102760f741c680430be9028e2ee80270bc2028c2fa80050bf2) (q (ReplayFast.packedGroup 2 0x4bc0038571002600b2003c0030002006c02d805d009604d421e8069000e0052001c00100fe016c02e804b001e001c09a80030bfd001e0578000800701dc21e855103c21394019855b09c61c6c27786030f1604543d4400180060024000804d0c31000600180090022003c097800b000e044c000804f026a) (ReplayFast.packedGroup 0 0x1080050002002c02e802b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h51 h56 h58 h63 h94 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u24 := (R (R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u16 := (R (R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64) u160 160)
  have u8 := (R u24 (R u16 (R u7 Z342 7) 16) 24)
  have u80 := (R u16 Z758 16)
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1436,(R u56 Z2860 56),(R Z3982 u20 20)⟩,⟨Z446,Z1868,(R u94 Z3200 94),Z4082⟩,⟨(R u16 Z653 16),Z2265,Z3654,(R u16 Z653 16)⟩,⟨(R Z1019 u88 88),Z2541,Z3897,(R Z1019 u88 88)⟩⟩,⟨⟨(R u65 Z63 65),(R u94 Z1545 94),(R u121 Z2936 121),(R Z4003 u22 22)⟩,⟨Z472,(R u37 Z1913 37),Z3327,Z4107⟩,⟨(R u32 (R u16 Z770 16) 32),Z2339,Z3722,(R u32 (R u16 Z770 16) 32)⟩,⟨Z1235,(R Z2592 u122 122),Z3920,Z1235⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4023⟩,⟨(R u43 Z503 43),(R u56 Z2023 56),Z3430,Z4129⟩,⟨(R (R Z885 u20 20) u22 22),Z2367,Z3829,(R (R Z885 u20 20) u22 22)⟩,⟨(R u121 Z1277 121),Z2681,Z3942,(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1755,(R u63 (R u57 Z3117 57) 63),Z4044⟩,⟨(R Z593 u80 80),Z2158,Z3569,(R Z593 u80 80)⟩,⟨Z909,Z2482,Z3873,Z909⟩,⟨(R (R Z1367 u31 31) u59 59),(R u56 Z2755 56),Z3962,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1469 u30 30) u31 31),(R u56 (R u24 Z2869 24) 56),(R Z3987 u20 20)⟩,⟨Z453,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4090⟩,⟨(R u94 Z684 94),(R Z2270 u107 107),Z3665,(R u94 Z684 94)⟩,⟨(R (R (R Z1046 u5 5) u22 22) u23 23),Z2548,(R Z3901 u22 22),(R (R (R Z1046 u5 5) u22 22) u23 23)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u94 Z1550 94) u96 96),(R u121 Z2940 121),(R Z4007 u22 22)⟩,⟨Z478,(R u101 Z1937 101),Z3339,Z4112⟩,⟨(R u1 Z814 1),Z2345,Z3756,(R u1 Z814 1)⟩,⟨(R u57 Z1245 57),Z2643,Z3926,(R u57 Z1245 57)⟩⟩,⟨⟨Z183,Z1725,Z3097,Z4028⟩,⟨Z520,(R Z2061 u120 120),Z3469,Z4137⟩,⟨Z894,Z2372,Z3837,Z894⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2688,Z3947,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z1763,(R u121 Z3138 121),Z4051⟩,⟨(R Z597 u80 80),(R Z2167 u122 122),Z3575,(R Z597 u80 80)⟩,⟨Z947,(R Z2486 u80 80),Z3877,Z947⟩,⟨Z1390,(R u56 Z2767 56),Z3967,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z1531 94),(R u57 Z2923 57),(R Z3992 u20 20)⟩,⟨Z457,(R u101 Z1892 101),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4094 u51 51)⟩,⟨(R u16 (R u7 Z710 7) 16),(R u37 Z2281 37),Z3677,(R u16 (R u7 Z710 7) 16)⟩,⟨Z1067,(R Z2563 u58 58),Z3905,Z1067⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1603 u96 96) u127 127),(R (R u121 Z2945 121) u122 122),(R (R Z4012 u22 22) u51 51)⟩,⟨Z482,(R u37 (R u7 Z1971 7) 37),Z3353,Z4119⟩,⟨(R u1 Z827 1),Z2349,Z3762,(R u1 Z827 1)⟩,⟨(R u57 Z1253 57),Z2647,(R Z3930 u51 51),(R u57 Z1253 57)⟩⟩,⟨⟨(R Z296 u69 69),Z1729,(R Z3101 u122 122),Z4034⟩,⟨(R Z545 u107 107),(R u57 Z2074 57),Z3501,Z4150⟩,⟨Z901,(R u63 Z2385 63),Z3858,Z901⟩,⟨(R u94 Z1319 94),(R u37 Z2703 37),Z3951,(R u94 Z1319 94)⟩⟩,⟨⟨(R u65 Z415 65),Z1814,Z3158,Z4055⟩,⟨Z609,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3591,Z609⟩,⟨Z969,(R u57 Z2497 57),Z3881,Z969⟩,⟨Z1422,Z2788,Z3971,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u94 Z1535 94),(R u57 Z2927 57),(R Z3997 u20 20)⟩,⟨Z462,(R u101 (R Z1904 u69 69) 101),Z3321,Z4100⟩,⟨(R u71 Z748 71),Z2329,Z3713,(R u71 Z748 71)⟩,⟨(R u71 Z1167 71),(R Z2588 u122 122),Z3913,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1678 1) 37),Z3052,Z4018⟩,⟨Z486,(R u101 (R u71 Z1997 71) 101),Z3386,(R Z4123 u51 51)⟩,⟨Z859,Z2358,Z3776,Z859⟩,⟨(R u121 Z1270 121),(R u56 Z2664 56),Z3936,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1749,(R u57 Z3110 57),Z4039⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z2138 u44 44) u58 58),Z3563,Z4156⟩,⟨Z905,(R u63 (R u43 Z2401 43) 63),Z3863,Z905⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R u101 Z2729 101),Z3957,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z436,(R Z1843 u44 44),(R (R Z3183 u30 30) u58 58),(R Z4060 u51 51)⟩,⟨Z628,Z2261,Z3632,Z628⟩,⟨Z1010,(R u121 Z2523 121),Z3885,Z1010⟩,⟨Z1429,(R Z2802 u120 120),Z3977,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1440,(R u56 Z2862 56),(R Z3983 u20 20)⟩,⟨Z447,Z1869,(R Z3205 u122 122),Z4085⟩,⟨(R u16 Z654 16),Z2266,Z3658,(R u16 Z654 16)⟩,⟨Z1020,Z2542,Z3898,Z1020⟩⟩,⟨⟨(R u65 Z64 65),(R u94 Z1546 94),(R u121 Z2937 121),(R Z4004 u22 22)⟩,⟨Z473,Z1931,Z3331,Z4108⟩,⟨(R u32 (R u16 Z774 16) 32),Z2340,Z3733,(R u32 (R u16 Z774 16) 32)⟩,⟨(R u57 Z1239 57),(R Z2593 u122 122),Z3921,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z1712,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4024⟩,⟨(R u43 Z509 43),(R u56 Z2025 56),Z3439,Z4133⟩,⟨(R (R Z887 u20 20) u22 22),Z2368,Z3830,(R (R Z887 u20 20) u22 22)⟩,⟨(R u121 Z1279 121),Z2682,Z3943,(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z361 71),Z1758,(R u63 (R u57 Z3118 57) 63),(R Z4045 u51 51)⟩,⟨(R Z594 u80 80),Z2161,Z3570,(R Z594 u80 80)⟩,⟨Z917,(R Z2483 u80 80),Z3874,Z917⟩,⟨Z1384,Z2758,Z3963,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1470 u30 30) u31 31),(R u56 (R u24 Z2872 24) 56),(R Z3988 u20 20)⟩,⟨Z454,(R u101 Z1889 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4091⟩,⟨(R Z700 u80 80),(R Z2271 u107 107),Z3666,(R Z700 u80 80)⟩,⟨Z1050,Z2551,(R Z3902 u22 22),Z1050⟩⟩,⟨⟨(R u65 Z70 65),(R (R u94 Z1552 94) u96 96),(R u121 Z2942 121),(R Z4008 u22 22)⟩,⟨Z479,(R u101 Z1938 101),Z3341,Z4114⟩,⟨(R u1 Z817 1),Z2346,Z3758,(R u1 Z817 1)⟩,⟨(R u57 Z1248 57),Z2644,Z3927,(R u57 Z1248 57)⟩⟩,⟨⟨Z184,Z1726,Z3098,(R Z4029 u51 51)⟩,⟨Z522,Z2064,Z3488,Z4138⟩,⟨Z895,Z2373,Z3840,Z895⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2689,Z3948,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z1765,(R u121 Z3149 121),Z4052⟩,⟨(R Z598 u80 80),(R Z2168 u122 122),Z3578,(R Z598 u80 80)⟩,⟨Z948,(R Z2487 u80 80),Z3878,Z948⟩,⟨Z1391,Z2770,Z3968,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z1532 94),(R u57 Z2924 57),(R Z3993 u20 20)⟩,⟨Z458,(R u101 Z1898 101),Z3317,Z4097⟩,⟨(R u16 (R u7 Z714 7) 16),(R u37 Z2285 37),Z3708,(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1072 u69 69),(R Z2565 u58 58),Z3906,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 (R u1 Z1666 1) 37),(R u121 Z3027 121),(R Z4014 u22 22)⟩,⟨Z483,(R u37 (R u7 Z1973 7) 37),Z3382,Z4120⟩,⟨(R u65 Z840 65),Z2351,Z3763,(R u65 Z840 65)⟩,⟨(R u57 Z1254 57),(R u56 Z2658 56),Z3933,(R u57 Z1254 57)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u8 8) u23 23),Z1732,(R Z3102 u122 122),Z4036⟩,⟨Z546,(R u121 Z2096 121),Z3505,Z4151⟩,⟨Z902,(R u63 (R u43 Z2388 43) 63),Z3859,Z902⟩,⟨(R u94 Z1331 94),(R u37 Z2712 37),Z3953,(R u94 Z1331 94)⟩⟩,⟨⟨(R u65 Z421 65),(R Z1817 u107 107),(R (R Z3179 u58 58) u64 64),Z4056⟩,⟨(R Z620 u5 5),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3596,(R Z620 u5 5)⟩,⟨Z998,(R Z2511 u51 51),Z3882,Z998⟩,⟨Z1423,Z2796,Z3973,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u94 Z1536 94),(R u57 Z2928 57),(R Z3999 u22 22)⟩,⟨Z467,(R u37 Z1906 37),Z3322,Z4103⟩,⟨(R u32 (R u16 Z761 16) 32),Z2330,Z3715,(R u32 (R u16 Z761 16) 32)⟩,⟨(R u71 Z1169 71),(R Z2589 u122 122),Z3914,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4020⟩,⟨Z493,(R u101 (R u71 Z1999 71) 101),Z3388,Z4126⟩,⟨Z864,Z2361,Z3778,Z864⟩,⟨(R u121 Z1271 121),Z2675,Z3939,(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z327 71),Z1752,(R u57 Z3111 57),Z4040⟩,⟨Z574,(R (R Z2140 u44 44) u58 58),Z3564,(R Z4159 u51 51)⟩,⟨Z906,Z2435,Z3864,Z906⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R u101 Z2740 101),Z3958,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z440,(R Z1844 u44 44),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4062⟩,⟨Z631,Z2262,Z3635,Z631⟩,⟨Z1012,(R u121 Z2525 121),Z3886,Z1012⟩,⟨Z1430,Z2806,Z3978,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1441 u96 96),(R u56 (R u24 Z2863 24) 56),(R Z3985 u20 20)⟩,⟨Z450,Z1870,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4086⟩,⟨(R u16 Z656 16),Z2268,Z3661,(R u16 Z656 16)⟩,⟨(R Z1021 u88 88),Z2545,(R Z3899 u20 20),(R Z1021 u88 88)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u94 Z1548 94) u96 96),(R u121 Z2938 121),(R Z4005 u22 22)⟩,⟨Z476,(R u101 Z1932 101),Z3333,(R Z4109 u51 51)⟩,⟨(R u32 (R u16 Z777 16) 32),Z2341,Z3742,(R u32 (R u16 Z777 16) 32)⟩,⟨(R u57 Z1242 57),Z2641,Z3922,(R u57 Z1242 57)⟩⟩,⟨⟨Z179,Z1723,Z3095,Z4025⟩,⟨(R u43 Z512 43),(R u56 Z2028 56),Z3443,Z4134⟩,⟨Z891,Z2369,Z3833,Z891⟩,⟨(R u121 Z1280 121),Z2683,Z3944,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z367 71),Z1760,(R u121 Z3136 121),Z4047⟩,⟨(R Z595 u80 80),(R Z2164 u122 122),Z3572,(R Z595 u80 80)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),(R Z2484 u80 80),Z3875,(R (R (R Z940 u20 20) u23 23) u51 51)⟩,⟨Z1388,(R u56 Z2764 56),Z3964,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u94 Z1475 94),(R u56 (R u24 Z2875 24) 56),(R Z3989 u20 20)⟩,⟨Z455,(R u101 Z1890 101),Z3302,Z4092⟩,⟨Z705,Z2276,Z3670,Z705⟩,⟨Z1054,Z2554,Z3903,Z1054⟩⟩,⟨⟨(R u65 Z71 65),Z1590,(R u121 Z2943 121),(R Z4010 u22 22)⟩,⟨Z480,Z1958,Z3351,Z4115⟩,⟨(R u1 Z821 1),Z2347,Z3759,(R u1 Z821 1)⟩,⟨(R u57 Z1250 57),Z2645,Z3928,(R u57 Z1250 57)⟩⟩,⟨⟨Z187,Z1727,(R Z3099 u122 122),Z4031⟩,⟨Z525,(R u57 (R u43 Z2067 43) 57),Z3495,Z4147⟩,⟨Z897,Z2374,Z3841,Z897⟩,⟨(R (R Z1312 u28 28) u58 58),Z2693,Z3949,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1788 u51 51),(R u121 Z3150 121),Z4053⟩,⟨Z599,(R Z2169 u122 122),Z3579,Z599⟩,⟨Z952,Z2488,Z3879,Z952⟩,⟨Z1392,Z2784,Z3969,Z1392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u94 Z1533 94),(R u57 Z2925 57),(R (R Z3994 u20 20) u51 51)⟩,⟨Z459,(R u101 Z1899 101),Z3318,Z4098⟩,⟨(R u7 Z723 7),(R u37 Z2291 37),Z3710,(R u7 Z723 7)⟩,⟨(R u94 Z1120 94),(R Z2567 u58 58),Z3907,(R u94 Z1120 94)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u1 Z1672 1) 37),(R u121 Z3029 121),(R Z4015 u22 22)⟩,⟨Z484,(R u37 (R u7 Z1974 7) 37),Z3384,Z4121⟩,⟨(R u65 Z843 65),Z2353,Z3767,(R u65 Z843 65)⟩,⟨(R u121 Z1265 121),(R u56 Z2659 56),Z3934,(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z319 71),Z1734,(R Z3104 u122 122),Z4037⟩,⟨(R u16 Z547 16),(R u121 Z2100 121),Z3519,(R Z4153 u51 51)⟩,⟨Z903,(R u43 Z2389 43),Z3860,Z903⟩,⟨(R Z1338 u122 122),(R u37 Z2716 37),Z3954,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z1818,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4058⟩,⟨(R Z621 u5 5),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3613,(R Z621 u5 5)⟩,⟨Z1004,(R u121 Z2516 121),Z3883,Z1004⟩,⟨Z1424,Z2797,Z3974,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u94 Z1543 94),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4000 u22 22)⟩,⟨Z469,(R u37 Z1910 37),Z3324,Z4104⟩,⟨(R u32 (R u16 Z764 16) 32),Z2332,Z3716,(R u32 (R u16 Z764 16) 32)⟩,⟨(R u71 Z1174 71),Z2590,Z3918,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4021⟩,⟨Z496,(R u101 (R u71 Z2000 71) 101),Z3412,Z4127⟩,⟨Z873,Z2362,Z3780,Z873⟩,⟨(R u121 Z1274 121),Z2676,(R Z3940 u20 20),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z328 71),Z1753,(R u57 Z3112 57),Z4041⟩,⟨Z576,(R (R Z2141 u44 44) u58 58),Z3566,(R Z4160 u51 51)⟩,⟨Z907,(R u16 Z2439 16),Z3866,Z907⟩,⟨(R (R Z1365 u28 28) u59 59),Z2753,(R Z3960 u20 20),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z443,Z1848,(R u94 Z3193 94),Z4063⟩,⟨Z637,Z2263,Z3644,Z637⟩,⟨(R Z1017 u88 88),(R u121 Z2529 121),Z3895,(R Z1017 u88 88)⟩,⟨Z1434,(R u63 (R u56 Z2808 56) 63),(R (R Z3980 u20 20) u22 22),Z1434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1447,(R u56 (R u24 Z2866 24) 56),(R Z3986 u20 20)⟩,⟨Z452,(R u37 Z1882 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4089⟩,⟨Z659,Z2269,Z3663,Z659⟩,⟨(R Z1022 u88 88),Z2547,(R Z3900 u20 20),(R Z1022 u88 88)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u94 Z1549 94) u96 96),(R u121 Z2939 121),(R Z4006 u22 22)⟩,⟨Z477,(R u101 Z1936 101),Z3337,Z4111⟩,⟨(R u16 (R Z780 u8 8) 16),Z2342,Z3746,(R u16 (R Z780 u8 8) 16)⟩,⟨(R u57 Z1244 57),Z2642,Z3925,(R u57 Z1244 57)⟩⟩,⟨⟨Z181,Z1724,Z3096,Z4027⟩,⟨Z514,(R Z2060 u120 120),Z3449,(R Z4135 u51 51)⟩,⟨Z892,Z2371,Z3835,Z892⟩,⟨Z1288,Z2687,Z3946,Z1288⟩⟩,⟨⟨Z387,Z1761,(R u121 Z3137 121),Z4048⟩,⟨Z596,(R Z2166 u122 122),Z3574,Z596⟩,⟨Z945,(R Z2485 u80 80),Z3876,Z945⟩,⟨Z1389,(R u56 Z2765 56),Z3966,Z1389⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1499,(R (R u56 Z2880 56) u64 64),(R Z3990 u20 20)⟩,⟨Z456,(R u101 Z1891 101),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4093 u51 51)⟩,⟨(R u16 (R u7 Z707 7) 16),(R u37 Z2278 37),Z3675,(R u16 (R u7 Z707 7) 16)⟩,⟨Z1056,(R Z2562 u58 58),Z3904,Z1056⟩⟩,⟨⟨Z88,Z1591,(R u121 Z2944 121),(R Z4011 u22 22)⟩,⟨Z481,(R u37 (R u7 Z1962 7) 37),Z3352,Z4118⟩,⟨(R u1 Z823 1),Z2348,Z3760,(R u1 Z823 1)⟩,⟨(R u57 Z1251 57),Z2646,(R Z3929 u51 51),(R u57 Z1251 57)⟩⟩,⟨⟨Z189,Z1728,(R Z3100 u122 122),Z4032⟩,⟨(R Z541 u107 107),(R u57 Z2070 57),Z3500,(R Z4148 u51 51)⟩,⟨Z899,Z2382,Z3854,Z899⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2696 u120 120),Z3950,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z401 1),(R Z1813 u107 107),(R Z3155 u127 127),Z4054⟩,⟨Z605,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3589,Z605⟩,⟨Z958,(R u57 Z2493 57),Z3880,Z958⟩,⟨Z1393,Z2786,Z3970,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u94 Z1534 94),(R u57 Z2926 57),(R Z3996 u20 20)⟩,⟨Z460,(R u101 Z1901 101),Z3319,Z4099⟩,⟨(R u71 Z742 71),Z2299,Z3712,(R u71 Z742 71)⟩,⟨(R Z1125 u88 88),Z2586,Z3908,(R Z1125 u88 88)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1677 1) 37),(R u121 Z3040 121),Z4017⟩,⟨Z485,(R u101 (R u71 Z1988 71) 101),Z3385,(R Z4122 u51 51)⟩,⟨(R u65 Z849 65),Z2356,Z3775,(R u65 Z849 65)⟩,⟨(R u121 Z1268 121),Z2661,Z3935,(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z320 71),Z1735,(R u63 (R u57 Z3106 57) 63),Z4038⟩,⟨(R u16 Z557 16),Z2117,Z3524,Z4155⟩,⟨Z904,(R u63 (R u43 Z2394 43) 63),Z3861,Z904⟩,⟨Z1341,(R u37 Z2719 37),(R Z3955 u51 51),Z1341⟩⟩,⟨⟨(R u65 Z428 65),Z1819,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4059⟩,⟨Z626,Z2260,Z3620,Z626⟩,⟨Z1006,(R u121 Z2519 121),Z3884,Z1006⟩,⟨Z1428,Z2798,(R Z3975 u51 51),Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u94 Z1544 94),(R u121 Z2935 121),(R Z4001 u22 22)⟩,⟨Z470,(R u37 Z1911 37),Z3325,Z4105⟩,⟨(R u32 (R u16 Z768 16) 32),Z2335,Z3719,(R u32 (R u16 Z768 16) 32)⟩,⟨(R u71 Z1175 71),(R Z2591 u122 122),Z3919,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1703 65) 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4022⟩,⟨Z499,Z2011,Z3427,Z4128⟩,⟨Z884,Z2366,Z3823,Z884⟩,⟨(R u121 Z1276 121),Z2677,(R Z3941 u22 22),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z332 71),Z1754,(R u63 (R u57 Z3116 57) 63),Z4043⟩,⟨Z581,(R Z2142 u58 58),Z3568,Z4165⟩,⟨Z908,(R (R Z2456 u44 44) u64 64),Z3868,Z908⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R u56 Z2754 56),(R Z3961 u22 22),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z444,Z1853,Z3198,Z4079⟩,⟨Z652,Z2264,Z3645,Z652⟩,⟨(R Z1018 u88 88),(R u121 Z2532 121),Z3896,(R Z1018 u88 88)⟩,⟨Z1435,(R (R Z2856 u120 120) u127 127),(R Z3981 u20 20),Z1435⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
