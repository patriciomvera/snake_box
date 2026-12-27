import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 16912449615) (lf 2113570) (lf 2113570)) (lf 35737416622125) (lf 14295916691) (lf 679987)) (node (lf 14027202705) (lf 549473243359494186) (lf 53332690034719) (lf 3162383)) (node (lf 6509830175) (lf 106115691421857) (lf 1062975421309026468) (lf 1695879)) (node (lf 26940786663461) (lf 1486246157188972620) (lf 130307900350637) (lf 117659958689846))) (node (node (node (lf 882795696314450053) (lf 139652339056726) (lf 882795696314450053) (lf 882795696314450053)) (lf 91882494582086001678942224) (lf 423386749323591702) (lf 8389615723)) (node (lf 7896026205551422750854) (lf 138551150198956) (lf 122610245099679) (lf 3178801)) (node (lf 1335331) (lf 178125984563269) (lf 9076870068535266164902) (lf 1245263)) (node (lf 129205167038635) (lf 6241755205) (lf 9298226494919463764140) (lf 126456320278586))) (node (node (lf 5167751181) (lf 3959873587) (lf 6376104027) (lf 16980345020)) (node (lf 119859250970779) (lf 69823216705567) (lf 1013431976714698912) (lf 3260747)) (node (lf 2751766563) (lf 1468220762757857351) (lf 4501501009324950700074) (lf 647208)) (node (lf 130304007577771) (lf 778319) (lf 140203907735783) (lf 13423370312))) (node (node (lf 1695903) (lf 101717107957927) (lf 6510321741) (lf 3162371)) (node (lf 6375596059) (lf 105015911309471) (lf 15504007331) (lf 3244399)) (node (lf 30239321546787) (lf 396360752573235208) (lf 62129722662989) (lf 13892943916)) (node (lf 4228243495) (lf 101553901350691461298487312) (lf 132507192107217) (lf 126457259802696)))) (node (node (node (node (lf 1597573) (lf 14363033686) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 8043744303020015894674) (lf 2023603)) (node (lf 945853788618670227) (lf 105016045559979) (lf 69825364451415) (lf 3293455)) (node (lf 6510092321) (lf 7121298999747529801888) (lf 61029808136231) (lf 15301927012)) (node (lf 22542538801160) (lf 1925325) (lf 132507057823917) (lf 131953610063926))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 132504104607919) (lf 122609976533143) (lf 8523833435)) (node (lf 87971199107208) (lf 35738356244527) (lf 9371950412022486253726) (lf 3277119)) (node (lf 2886000675) (lf 112713432342661) (lf 132506789404873) (lf 15033630816)) (node (lf 1053937981860438178) (lf 14027432133) (lf 69826572574827) (lf 13087801408))) (node (node (lf 385041) (lf 12550824099) (lf 14967087323) (lf 69827243663423)) (node (lf 761883) (lf 96114251527134608856825886) (lf 123709823778976) (lf 3244369)) (node (lf 6778298403) (lf 7896134315035445444742) (lf 16040943843) (lf 15033172008)) (node (lf 8707709976289488486564) (lf 1827023) (lf 140203773485231) (lf 15033983072))) (node (node (lf 2214731785) (lf 7010591510958326464662) (lf 139103322218715) (lf 3227907)) (node (lf 10805829787) (lf 140200551833775) (lf 59380406698052) (lf 3252619)) (node (lf 56628540153895) (lf 128106595131529) (lf 62129722466349) (lf 125355869110316)) (node (lf 11879702695) (lf 123709085556881) (lf 132507057856689) (lf 1736783)))) (node (node (node (node (lf 1597587) (lf 16107864176) (lf 1597587) (lf 1597587)) (lf 35737416605713) (lf 14295908548) (lf 135255098540210)) (node (lf 152837887868951) (lf 855787295844155546) (lf 105785658223678075989245982) (lf 3326231)) (node (lf 123708011454623) (lf 869299194036617376) (lf 60480052314150) (lf 17046757502)) (node (lf 58827831877675) (lf 1925315) (lf 139104127590605) (lf 13087752250))) (node (node (node (lf 145140366835721) (lf 138553766936676) (lf 145140366835721) (lf 145140366835721)) (lf 132504104607889) (lf 1108003719927611542) (lf 68727664902236)) (node (lf 101165808427144) (lf 35738356211743) (lf 436900847076114464) (lf 3227973)) (node (lf 11476967587) (lf 125908377247941) (lf 131957033566408) (lf 16912679036)) (node (lf 26941055131685) (lf 14832738501) (lf 69826438324327) (lf 14228652096))) (node (node (lf 1216014783430770704) (lf 1499191) (lf 14967070875) (lf 69827176415294)) (node (lf 50579682574348) (lf 106115691405471) (lf 6778806307) (lf 3318163)) (node (lf 6778363941) (lf 44535120453701) (lf 1941613) (lf 16912449576)) (node (lf 1433647) (lf 62128917192781) (lf 1974385) (lf 16913031292))) (node (node (lf 5436088337) (lf 9076653869361651826838) (lf 139103322218701) (lf 3293443)) (node (lf 10671579287) (lf 1581121) (lf 59380406452260) (lf 1105960)) (node (lf 10847144907794660253730) (lf 1044949476249747592) (lf 68726792233005) (lf 139649520484396)) (node (lf 12819226795) (lf 132505178546321) (lf 1085498367919390896) (lf 15033172047)))) (node (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 62126769446953) (lf 52232641470487) (lf 16577781975)) (node (lf 118208171548823) (lf 139101174472891) (lf 140202833862871) (lf 3211559)) (node (lf 123708011454609) (lf 1728707) (lf 9076870068535266394310) (lf 12483493946)) (node (lf 102816082665643) (lf 5436448837) (lf 9298240007368016167116) (lf 14228602938))) (node (node (node (lf 110511187435657) (lf 139653412798566) (lf 110511187435657) (lf 110511187435657)) (lf 1466419) (lf 6510288983) (lf 8389492828)) (node (lf 120409073901723) (lf 34638576148527) (lf 123710025212065) (lf 3342663)) (node (lf 12013887651) (lf 8412634141899923931268) (lf 8255283307) (lf 12482723880)) (node (lf 216197523944275980) (lf 14832738445) (lf 110621361574202983892762670) (lf 126456722931776))) (node (node (lf 1695889) (lf 34088551858214) (lf 68725987057755) (lf 140204243271870)) (node (lf 4228128799) (lf 140200686117047) (lf 15504023779) (lf 3195245)) (node (lf 94569074278532) (lf 48933703852041) (lf 68726792478821) (lf 105564659515436)) (node (lf 7449485359) (lf 53331750363153) (lf 62129789829168) (lf 14228717640))) (node (node (lf 11879456905) (lf 12416630936) (lf 1135028616763703500) (lf 3211529)) (node (lf 14966841503) (lf 35738289045536) (lf 130307497435301) (lf 12886007872)) (node (lf 127005875298467) (lf 876621) (lf 132507057873125) (lf 109963377180726)) (node (lf 16040583343) (lf 1728595) (lf 1007699) (lf 15435874383))))) (node (node (node (node (node (lf 1106053) (lf 16913129596) (lf 1106053) (lf 1106053)) (lf 62125695688749) (lf 14698602707) (lf 67076786634802)) (node (lf 7674638256168252833928) (lf 549473243359494170) (lf 69825498701911) (lf 3211535)) (node (lf 53330676293663) (lf 106115557171361) (lf 1062977070777794724) (lf 1736839)) (node (lf 22542605918217) (lf 1695949) (lf 139104127639725) (lf 123157516910646))) (node (node (node (lf 1122439) (lf 125359358771296) (lf 1122439) (lf 1122439)) (lf 91882494649641645491191824) (lf 396364601467912214) (lf 8389615707)) (node (lf 101715631349911) (lf 138551351550124) (lf 140202699579551) (lf 3309873)) (node (lf 2617548835) (lf 178127595208773) (lf 9076870067985174806694) (lf 1695896)) (node (lf 102816082649251) (lf 7315497029) (lf 9298240007367613317292) (lf 131953878499386))) (node (node (lf 1207006484530069517) (lf 12550856883) (lf 6241869907) (lf 139104060407996)) (node (lf 119859250946194) (lf 69823216672815) (lf 123709958095008) (lf 3293515)) (node (lf 55528088969251) (lf 1468229558850879559) (lf 16040960235) (lf 1695784)) (node (lf 103915460059301) (lf 909391) (lf 132507192058031) (lf 1597519))) (node (node (lf 1695919) (lf 105015777091735) (lf 8389402717) (lf 3187075)) (node (lf 4228112407) (lf 140200551866551) (lf 15772442787) (lf 3285391)) (node (lf 56627600613411) (lf 396360752573218824) (lf 62129722662957) (lf 14228488236)) (node (lf 7449468967) (lf 132505178579145) (lf 132507192107185) (lf 131954818023496)))) (node (node (node (node (lf 1204359) (lf 15034122336) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 121510330785989) (lf 1859795)) (node (lf 1237015) (lf 103916399648939) (lf 69825364418591) (lf 3326223)) (node (lf 53330676293649) (lf 869299194305118384) (lf 60480052543558) (lf 15436144742)) (node (lf 26391030841352) (lf 1794255) (lf 139104396091597) (lf 138550679928886))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 1108007568553951430) (lf 8523833403)) (node (lf 101165808427158) (lf 35738356244511) (lf 1843297) (lf 3326271)) (node (lf 3422871587) (lf 125908377215173) (lf 132506789388489) (lf 15302066276)) (node (lf 1053944578930204834) (lf 14832771277) (lf 69826572574823) (lf 109964048269376))) (node (node (lf 647185) (lf 12550824083) (lf 14832853203) (lf 69826438225983)) (node (lf 270349) (lf 96114251522628260181950494) (lf 1859683) (lf 3342673)) (node (lf 3020234789) (lf 8486430125394151096454) (lf 16040943787) (lf 15301640232)) (node (lf 8707709976289488486540) (lf 1958095) (lf 140203773452463) (lf 15302418532))) (node (node (lf 3288473609) (lf 9076653869361651925158) (lf 139103053766869) (lf 3252619)) (node (lf 10805829783) (lf 140200551833759) (lf 59380406698020) (lf 3187075)) (node (lf 56628540137507) (lf 1044949476249747652) (lf 68726792429645) (lf 126455380754476)) (node (lf 12819243183) (lf 132505178579089) (lf 1085498367919587536) (lf 1736911)))) (node (node (node (node (lf 1597603) (lf 16913170556) (lf 1597603) (lf 1597603)) (lf 62126769446957) (lf 120960574963908) (lf 17114783975)) (node (lf 100615582834835) (lf 846779546229620890) (lf 123710025195735) (lf 3244315)) (node (lf 106113677861009) (lf 869298094524989600) (lf 135805726957799) (lf 1245224)) (node (lf 10994736874783114616866) (lf 1925339) (lf 139104127590573) (lf 109963645616186))) (node (node (node (lf 84122371432581) (lf 139653278580836) (lf 84122371432581) (lf 84122371432581)) (lf 864788446912544912) (lf 1108007568553853078) (lf 8389607532)) (node (lf 1269787) (lf 69823350956087) (lf 436900846807679008) (lf 3342661)) (node (lf 12013838499) (lf 117111747289221) (lf 1925227) (lf 17046896766)) (node (lf 59926403964965) (lf 15906480325) (lf 69826438291503) (lf 117660629778496))) (node (node (lf 1187975) (lf 34638307680279) (lf 14698569883) (lf 69826371108926)) (node (lf 1302559) (lf 140200686117051) (lf 7181492323) (lf 3342687)) (node (lf 10773348923201055662114) (lf 40136939708425) (lf 62129722712165) (lf 17046683688)) (node (lf 3288719403) (lf 53331750395921) (lf 62129856946225) (lf 17047249022))) (node (node (lf 5436219409) (lf 9076653868811560468630) (lf 139103053717709) (lf 3326211)) (node (lf 12819095707) (lf 35738356162593) (lf 130307497681093) (lf 11543830572)) (node (lf 10847144912193109418018) (lf 1044949476249731208) (lf 110016382146554406048989228) (lf 102266795671606)) (node (lf 16040452267) (lf 132506252353681) (lf 1085498367650955440) (lf 15034081376)))) (node (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 62125695639569) (lf 47834326425623) (lf 16577781943)) (node (lf 118209782161559) (lf 139100906021037) (lf 123710025162911) (lf 3227943)) (node (lf 864779649745617040) (lf 1859779) (lf 9076870068535266394278) (lf 12886147136)) (node (lf 129204361732267) (lf 6241787981) (lf 9298240007368016167084) (lf 117660227125306))) (node (node (node (lf 900799099506311300) (lf 138554572243056) (lf 900799099506311300) (lf 900799099506311300)) (lf 450611) (lf 5973401673) (lf 139104127525053)) (node (lf 120409073868947) (lf 34638576148511) (lf 123710025113761) (lf 3162443)) (node (lf 15235113123) (lf 8412670172895966150788) (lf 7315742763) (lf 12885426216)) (node (lf 486415151055323172) (lf 1695823) (lf 132507192090855) (lf 131954281152576))) (node (node (lf 1302663) (lf 34088551858198) (lf 6510321755) (lf 140204243140798)) (node (lf 6375612447) (lf 140200686117039) (lf 15772459235) (lf 3244397)) (node (lf 125355869642914) (lf 396360752573235268) (lf 59930565189677) (lf 13087637548)) (node (lf 3154468903) (lf 62128917192721) (lf 62129789599792) (lf 117661166649416))) (node (node (lf 14026940553) (lf 12886417560) (lf 1826911) (lf 3227913)) (node (lf 8191210140627843104918) (lf 4362469408) (lf 1062977070778040516) (lf 1597575)) (node (lf 127005875364007) (lf 745551) (lf 139104396091627) (lf 12214460470)) (node (lf 8781505959783715651750) (lf 6107619411) (lf 1007667) (lf 15436734566))))) (node (node (node (node (node (lf 1204357) (lf 17046683727) (lf 1204357) (lf 1204357)) (lf 35737416622121) (lf 14430134419) (lf 2023651)) (node (lf 10403111059) (lf 549473243359428634) (lf 53332690001951) (lf 3244303)) (node (lf 4362346513) (lf 106115557105825) (lf 1892455) (lf 14362402902)) (node (lf 26940786647049) (lf 1679555) (lf 139104396091621) (lf 125356540198966))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 106114751783085) (lf 423386749323493398) (lf 8389615675)) (node (lf 101715094462601) (lf 1564735) (lf 8265145767599913156766) (lf 3326257)) (node (lf 2885984291) (lf 117111747322053) (lf 132506789404901) (lf 1736856)) (node (lf 129205167022243) (lf 7315628109) (lf 1957999) (lf 138550948364346))) (node (node (lf 95117487743109) (lf 12282388643) (lf 8255152219) (lf 139104060407996)) (node (lf 270363) (lf 69823216672799) (lf 1013431976714698912) (lf 3342667)) (node (lf 3020202019) (lf 1468229559387799623) (lf 15906726115) (lf 1736744)) (node (lf 130303739125925) (lf 1712335) (lf 140203907735727) (lf 1736899))) (node (node (lf 927837191354318982) (lf 135802505339063) (lf 8389369933) (lf 3195139)) (node (lf 6375596055) (lf 140200551866543) (lf 1876069) (lf 3309935)) (node (lf 30239724216359) (lf 114912455614661) (lf 68727060930637) (lf 117659287601196)) (node (lf 7449600047) (lf 114912724066449) (lf 132507192074449) (lf 138551887888456)))) (node (node (node (node (lf 1335431) (lf 15302557796) (lf 1335431) (lf 1335431)) (lf 26941055115281) (lf 120960574963908) (lf 1859763)) (node (lf 47832447049751) (lf 855787295844221098) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 106113677910169) (lf 869299194305118368) (lf 60480052543526) (lf 16107233392)) (node (lf 26391030824968) (lf 1925327) (lf 139104396091565) (lf 139650191573046))) (node (node (node (lf 40134926016521) (lf 126459138850916) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607917) (lf 999917328870719638) (lf 8255266875)) (node (lf 101165338640520) (lf 69823350956091) (lf 436900847076180048) (lf 3350935)) (node (lf 3615787041520735256611) (lf 117111478853765) (lf 128108541542600) (lf 15436284006)) (node (lf 1053944579064422562) (lf 15906513101) (lf 62129856897071) (lf 12885549120))) (node (node (lf 647199) (lf 837769598262853778) (lf 14832853147) (lf 69827176546398)) (node (lf 761889) (lf 106115691405495) (lf 6913040483) (lf 3244383)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 15772442795) (lf 15435874344)) (node (lf 8707709974640019669132) (lf 1712209) (lf 8855513644349823500462) (lf 15436636262))) (node (node (lf 5435957257) (lf 9076653869361651925142) (lf 123709890928845) (lf 3260675)) (node (lf 12819112095) (lf 7084410014100092207262) (lf 55531914428452) (lf 3219847)) (node (lf 56628540203047) (lf 936859236700815496) (lf 68726792429613) (lf 131952938975276)) (node (lf 16040468655) (lf 132506252353737) (lf 1085498367919587504) (lf 14362001487)))) (node (node (node (node (lf 873787397950718084) (lf 17047388286) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695672337) (lf 14765695172) (lf 17114783959)) (node (lf 118207768879251) (lf 855786745484361882) (lf 140202833862875) (lf 3277083)) (node (lf 123705863905425) (lf 1614019) (lf 128108608413863) (lf 11543969836)) (node (lf 10994736881380318601250) (lf 1053962173398220994) (lf 130307497500845) (lf 12482895930))) (node (node (node (lf 110510650499205) (lf 131956831289446) (lf 110510650499205) (lf 110510650499205)) (lf 1080961229026328720) (lf 9076798001593970114710) (lf 8389607516)) (node (lf 3959676955) (lf 69823350956079) (lf 436899747296051232) (lf 3211591)) (node (lf 11476983971) (lf 125908377182341) (lf 7449976939) (lf 11543085096)) (node (lf 26941055082509) (lf 13758931085) (lf 110620845065368920025317422) (lf 123158187999296))) (node (node (lf 1302673) (lf 30239992635415) (lf 999920078253867162) (lf 140203773386943)) (node (lf 2214846491) (lf 106115691372719) (lf 6913024035) (lf 3342691)) (node (lf 125905692565667) (lf 44535120453641) (lf 68727060930667) (lf 100067101294636)) (node (lf 3288719399) (lf 62127843418129) (lf 62129722499121) (lf 13422420040))) (node (node (lf 14026940557) (lf 106115288719513) (lf 1008927827197329612) (lf 3350935)) (node (lf 14966579355) (lf 4362584112) (lf 130307766132933) (lf 12214919222)) (node (lf 100617059360931) (lf 647245) (lf 110016824881924623630434348) (lf 105565330604086)) (node (lf 12819226791) (lf 8265082710607389065360) (lf 1085497268139327664) (lf 15301640271)))) (node (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 52232641372183) (lf 16577650871)) (node (lf 118209782145171) (lf 139101174472877) (lf 140202833862815) (lf 3244331)) (node (lf 1008894837821472912) (lf 1613893) (lf 8781695141208057757862) (lf 1597592)) (node (lf 102815948431523) (lf 7315529805) (lf 8855504637150434525356) (lf 123157785346106))) (node (node (node (lf 1155085) (lf 139654083887216) (lf 1155085) (lf 1155085)) (lf 483379) (lf 6510288969) (lf 16980476124)) (node (lf 102265185853586) (lf 69823216705591) (lf 123709890896033) (lf 3195211)) (node (lf 8338730055520019054755) (lf 1630279) (lf 7449960547) (lf 1597480)) (node (lf 486415151055273996) (lf 663631) (lf 140203907735787) (lf 138551351017536))) (node (node (lf 1433735) (lf 30239925518358) (lf 8389369947) (lf 140203706269886)) (node (lf 2080595991) (lf 140200686117023) (lf 15369789603) (lf 3309933)) (node (lf 125355869642884) (lf 360328107062231048) (lf 68726792478765) (lf 109962706092076)) (node (lf 4228243499) (lf 101553310987325458780586000) (lf 62129655382064) (lf 123158724870216))) (node (node (lf 11879587985) (lf 1531963) (lf 53332690034775) (lf 3326217)) (node (lf 1318945) (lf 106115691421881) (lf 1062977070778040484) (lf 13422878792)) (node (lf 819750800901554310) (lf 876623) (lf 132507057873069) (lf 13893025846)) (node (lf 1450033) (lf 14430150867) (lf 811091) (lf 16107044943))))) (node (node (node (node (node (lf 1335429) (lf 17047347326) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 14698569875) (lf 2023635)) (node (lf 14161240211) (lf 549471593488007194) (lf 69825498701855) (lf 3260687)) (node (lf 6509830161) (lf 106115288670369) (lf 61029808365639) (lf 15033491552)) (node (lf 26391030841380) (lf 1794253) (lf 132507057823949) (lf 126456051843126))) (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (lf 132503030849709) (lf 122609976631495) (lf 8523833451)) (node (lf 828750302635278472) (lf 35738356244535) (lf 9371954918371161129118) (lf 3244351)) (node (lf 6644080675) (lf 125907840344261) (lf 128108608659657) (lf 14362542166)) (node (lf 837765199746654370) (lf 7315496973) (lf 62129856929895) (lf 139650460008506))) (node (node (lf 112161729912964) (lf 12282388627) (lf 6241869851) (lf 2089087)) (node (lf 6241394715) (lf 96111964126363120197550110) (lf 123709957996704) (lf 3178833)) (node (lf 55528357404707) (lf 127008023060679) (lf 15906726059) (lf 14362001448)) (node (lf 130303739125901) (lf 1695943) (lf 140203773485287) (lf 14362894422))) (node (node (lf 1187857) (lf 135802102669463) (lf 123709890978005) (lf 3219847)) (node (lf 6375858207) (lf 140200551866527) (lf 59930162520101) (lf 3342703)) (node (lf 56628003282983) (lf 110514274869385) (lf 68727060930605) (lf 123156845821996)) (node (lf 11879702699) (lf 132506252353741) (lf 132507192074417) (lf 139651399532616)))) (node (node (node (node (lf 1335443) (lf 15436775526) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 14765695186) (lf 1728691)) (node (lf 152835740385303) (lf 855787295844221082) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 123705863954585) (lf 869299194305052832) (lf 56631426072614) (lf 16912539772)) (node (lf 1400875) (lf 1794243) (lf 132507057627309) (lf 105565599039546))) (node (node (node (lf 145138219352073) (lf 131956697071716) (lf 145138219352073) (lf 145138219352073)) (lf 132503030833297) (lf 1108007568553951382) (lf 2072701)) (node (lf 828750302635278472) (lf 35738356211759) (lf 436900847076180000) (lf 3178821)) (node (lf 11208532131) (lf 125907571875973) (lf 131957033582792) (lf 16107372656)) (node (lf 1417261) (lf 14027432077) (lf 69826572574767) (lf 13893107776))) (node (node (lf 647215) (lf 409636) (lf 14967070931) (lf 69827176546366)) (node (lf 761869) (lf 106115691405487) (lf 7181475939) (lf 3277151)) (node (lf 6778331173) (lf 1646665) (lf 1071986469458690218) (lf 16107044904)) (node (lf 8707709976289488437388) (lf 53331750395977) (lf 9372026984762365821102) (lf 16107724912))) (node (node (lf 3288604689) (lf 9076626847213796245654) (lf 139103322218709) (lf 3285391)) (node (lf 14966595743) (lf 9371806279240076607646) (lf 486444291670442020) (lf 1245319)) (node (lf 10846928735012546469922) (lf 1044945627757707400) (lf 59930162339885) (lf 138550008840236)) (node (lf 11745452199) (lf 123709085524113) (lf 8892402629997261095088) (lf 14362992726)))) (node (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 35737416572945) (lf 1761367) (lf 17114783927)) (node (lf 100615985504407) (lf 106115557187757) (lf 123710025195679) (lf 3178789)) (node (lf 123708011454617) (lf 1630403) (lf 127008828350631) (lf 12215058486)) (node (lf 96218878664867) (lf 1679437) (lf 139104127393965) (lf 13893058618))) (node (node (node (lf 110511187370117) (lf 138553901154406) (lf 110511187370117) (lf 110511187370117)) (lf 1080969475564880016) (lf 53332287348809) (lf 68727664902236)) (node (lf 1270064576834289691) (lf 69823350956063) (lf 123710025212113) (lf 3227975)) (node (lf 12013854883) (lf 7822338331541218279556) (lf 7315742819) (lf 12214255656)) (node (lf 59926672416805) (lf 15906611405) (lf 110621361578709332567638062) (lf 125357211287616))) (node (node (lf 1433745) (lf 34638307581975) (lf 1810525) (lf 140204243271902)) (node (lf 2214846487) (lf 106115691372703) (lf 13060772241828668530722) (lf 3178861)) (node (lf 125905692565637) (lf 44535120437257) (lf 62129722712109) (lf 102266124582956)) (node (lf 4228259887) (lf 62128917192777) (lf 62129789829200) (lf 13893173320))) (node (node (lf 10805715081) (lf 12886417590) (lf 1135030266232520908) (lf 3178761)) (node (lf 14966579351) (lf 4362584096) (lf 128108474179749) (lf 12483354682)) (node (lf 127005338427555) (lf 745549) (lf 110016824868412175078228012) (lf 13087719478)) (node (lf 16040452263) (lf 8855378520966094717072) (lf 1007715) (lf 15302516836)))) (node (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 91880723694654925561987088) (lf 423386749323591750) (lf 8523849851)) (node (lf 7895918115861830975622) (lf 105565801365676) (lf 140202699612375) (lf 3309867)) (node (lf 1008911880453079184) (lf 55530505183301) (lf 9076843046387410583718) (lf 13423018056)) (node (lf 129204227498147) (lf 5436448781) (lf 9298240007368015970476) (lf 125356808634426))) (node (node (node (lf 3020038157) (lf 139654889193596) (lf 3020038157) (lf 3020038157)) (lf 417827) (lf 1794139) (lf 16980476092)) (node (lf 119857371898002) (lf 69823216705583) (lf 123709958095056) (lf 3244363)) (node (lf 1351717) (lf 56630687899719) (lf 7449960491) (lf 13422362664)) (node (lf 103915728511147) (lf 647239) (lf 132507192090799) (lf 139650862661696))) (node (node (lf 1433759) (lf 34088551759894) (lf 68725987057741) (lf 1148553160883421374)) (node (lf 4228112411) (lf 105015911309487) (lf 15772475619) (lf 3211631)) (node (lf 1368103) (lf 396356904081195016) (lf 68727060930661) (lf 11543371820)) (node (lf 7449468971) (lf 101553901283135817486237712) (lf 132507192107241) (lf 125357748158536))) (node (node (lf 14027071633) (lf 279255615845777434) (lf 69825498701915) (lf 3178765)) (node (lf 4362346527) (lf 106115691421873) (lf 1044961022799544484) (lf 1105999)) (node (lf 1035923583015338118) (lf 876635) (lf 139104127639781) (lf 14228570166)) (node (lf 26941189365801) (lf 14698586323) (lf 811059) (lf 16107823216))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28601280a082ff009c0bf45cd879617320bec02702f9129e1e484a688130c642044339862a0ce22e7c3cb0b9d12a61e484a8894b0f24252434d862e0d321a4c31706910d2e18b834a930b07cc4c248fb879223ea4fec4cd0a1927ee21a87ee93f30b6418849f78c320d1c28c46878d0e0142332c0010cca1a324fac6170cbd27ce32785d9040e19342ec80e704361aa635482c691771814280407d80fa22ea09ec4dd027927c62ff84ea93df187c31b49ed813a09b2330c00102a61984375869693d708bc113806493d3067414649e7833e04f235ec3810b6a1af437686de91c7185c47149e58892196a0e5c3b70772072a4f1c09b08591bde3cb86f693c3182c2a749df848627760d0828c93b716f432c49d98e26053c39549d787560edc2f849d5829e20ba4e9c5890a0527462a1854713a2196209bc1370c212746304828c939f02fc14749cd85a619724e5c48b091222724e4c47b0959271e2568351083d27162e3865888670f241e284c6885b10b43038432938718641a38432938300ac05449bf85921aa635480508d0f1b8c34349bd84ae108a4ddc41d0a1d26e61ed821b0bb526de0cc8290936b053c3b449b3847621ea226c44d051d26962c785f0932b26544d2433b862a0cea4d8c2a5061d26be14b82d3061d26b62de857d0be126ae11d887690cf0a9443349a9833e153a4d3c095085d26962f985f5076e150c1ca49a38896112421549a1811610824cfc3b107560daa4cec2d705aa01924cdc3cb07921df43a187fb0cba0a9443d499982a2052c3a54997847621fa4cac315062e0daa4c9c2e905d601924c8c09b015d263e1e583c50be52636477887e931714ac27d49898c3e18d24c3c4d912e51bde37b8064930b152c0d4498387f611f420f49818c3e19424bfc32112fb1abc4bdc6eb0cc200024bcc5fd083d1ac637486b092ef07542ec497581fa12d233dc6e90cf525ce30985c10a3125c630984e10c2125be2c5863c92db10c42198403094d25ae312896988c618d2362c6c50701259e1fe841092cb053c0c649638aa2190a4b0c23b04b9257e1fe840e8cd31ba44368669028200024aec46b08a9256e1ec8360917309bc13681f511712566305852292af183c20849558bf618da4a9c33f0a1d2546115822500c9216610f885900a1253e2d285f08d071a0c028494d867e252e266850a9293082c17d4947829e21b24a2c10905f5250e29284fc92830f5c25a46bf8d7e0e0249fc09b086124f610c82fa9277026c13646c186621402337c3810cde1b0249cc1650572096249bc5f709d5073614d81a1039924d611e887e9113043c4444933813609ba498c4d90c320d1c293851e925f159c42e492d89d617dc319492b81e202fa488c16903110576235891082b7090c166828e800f056c003815c9253113405f42cb80a20b2c354c6870dc61aa2493c55f0c652496077892380fa0192490c3310819247e26c832b0a4e13fa48ec5bd123715ec2f549198b76137c28c4917812e019248ac1170991244e07e82f692230ffc206490f8af2136c27d490d806e0cb41b7490b803a02a4214836c921308c41148064920f0fcc26346bb80fa07b403246638cc61aec1c0490581360d1c21849038b56120c32946658dda1992480c3db0bb923fe14784510cbd23f630f863291f703d422884a691f30d7c036835a91ef18ac14048f58bf61942479c2bd04b523c62d8864c91df17ec31a42df83320b7a476c457082523ae19584fa91d316ac2eb48e7868e10d2472c6bd07010b7e16f828c91c7127432d48e18c2e09b246fc2e505ce019246ec7b70b0a1eea45ec2bd0f7d0b3e16788bc91b7120c32848d985c609b20cac1b9037a14ec0ca48d78c16103a46ac2db05ba0192469c2cd04d9234626c84fa919f0ecc1d8863c919b170432c48cb868e186421848c98c3e15b431948c7854a0a52462c6250c69230e26684ec91830b6445fc6170cb122f61688064916f22dc16a82718c1209c245dc1eb117303b403248b785aa09a245ac2d3051d22ce1ff840e9163045c05448af8c161042456c5930c7d22ae24b84548f8b1f1400a48a98c161032453c3ed0991229620080888f231e4437b801491471edc08b8822914303d405f489f857a194244ec05107021a0c37686bc913711bc207489985660bd244bc3fd086100f601e81ce912b0424257489387fa10ba448c1690a19223e1fe842a911b1544319488b8802103a444c11500c9221e0fe85e70bc6061c09f84fc910b14342ff825c8d171ae433ac0510cea1a2a441c463095d220609f824e8daf17dc26984d50dad21fe0a5824e8daf18cc127863502960e9400085730cc21bac36b487d82a2093a43dc16904b121e611d825890ef053c1274875839e072c09881ac818f0a0c31a80c705ed101e203861090e71334438c14d09d519ae000866b0cd121be26684ea90db08f4127486b8476093a434c4030869219e045825a90cb0b64171829e90c7042417b486188de18f242fc3810d8a19ce00086750ce52176312863290b7014411088598d021bac350485780a21a0c333c6670cca00021c8c391002921560b4850d10a717fc12c485182da16b4286484f8842180412d484d87a2118425a484b88b611f42574849909210e421e87da9093205c21d87dc908f10e43934845901210e4405484386561032420c21305e9) (q (ReplayFast.packedGroup 6 0x5540ab879096030f5c2594aff945e17dc2854af982960632571cae309f529263138af88aa7154c5244afd87fa103257dc5ab145e194c3138a2095f318a444e4af787fa1e6257ac08b08592bce26f861095e3104400d80ac95df129c576c46b081d2bae314864c95d30cb42084a1587b62852573c5fd0a152b960a7886e95c7007c19b4ae1821212c256fc33f0a152b761eb85da95b711ac3204ad9890612b256bc63f0af62b243204ad58bf22a92569c1f90b992b4610c889895931e5c2358ac8959f161431f4acd82aa055c1c84acb811611ec3e54ac988e62832563c7730c4a1e2a562c0bf05292b0e1588ac182060bda336c25d04b219b4071868f01212afe35a8340957b07bc55e49e9849227a255ec1350351234e12188d295770d0435b86be8d17143428581670d160d0255cc60f081d2ade23683e709912ad62fd864e922f09d44ce826b04da05ec48b4a9b8ab62a6a559c3fb10bd2ac630e809b112d2abe12282470629269611783eb13492ab619588af09fd2aae24c888e95530b8c30b89da954f172432c4aa58906193251cc41f14721932551c56d10e12a860fb817c953f027420288ca953b14f430142b985760ae43384a9b899e21c254cc0d701ca12ba06ac2ab01aa0bda54bc3cd09912a560f181d9030d035606a8282952716e42ed4a9183b21af249cc24112712a3e2fe850e951b16f432b44d18d7e13443354a8b89b61402544c205056a0bd2543c529150b186c27081790a351b760a086668d47090443d42238d46088a1c0c57307021b72541c1270c05238616c88e095030ef41e084ac94ff0ef41e185d6828713440a14a7d89b2149c27e4a7b8fea2272473c61911cd29e626e850094ef0634091818a94eb0e8c2ee4a738576096a538c80300260024008870094df11ec3284a6d84320bd239ec7eb0e7929ae2c2863c9437299450d4a699432162c3dd4a678b1a165c5314a658b0a1644531c7ff002600240088014943720bc3fb858b0026002450d4a578b1a295a530c76d0b0a1da252fc20f04321d6252ec2c505861a0a0a1c14309d5296e08384b494b30ef41e185da94af164c4174a5586320c6c3084a53877a0f042594a51840a0aa417a4a4f8b26190a06dc0d901b61942526c3c3078219324c5c62b090e262a525c62b057e16bc3274a478e86291a524c5610d7d291e004801300221b5251dc29d14750f7e1ef84b2948b16ac3264a438aa6133c275498b85821942193c32713152906193852709f528fe2bf86428e7b002439e4a3d854a169432c4a3b86260c3416b895094331ebc50c49b5829626d251cc33d0b4a146251bc2b5056e19c2331c3df0cc61b1a51ac77d0026002400886fa946718ac51741ed83da1732518c31d067a0d6a517c5ab0c9d28b633886b7068528ae0b48a29899a143a506c0091419289e14e8640944b03cc07c845494470a742c68644944311fc243889c92b3256421a4a1f841a00fc0de4a1d8ec21db42c58a118012284250dc0110dc52866009801100121bb250bc02d10ad28561e8889c942714fc000c0010d3e064a508c01100261b42507c20b05e9283600980110f211cf6009873c8d9f1b3c2464a0b841e1772504c2130bb9281e02a8234940b184c2e3851894071fc442b4a0187e613224eec2090aaa22724e3c5c709be153a4cac08b01510c26166829704ea0c241128951012e2396121826904da186c146819d02fd22ae12589dd00211f3e3e787f28fa71f5c21e87f28fa320ac21c88208f9f10e43f747cd8e3e10ec39347cb885a10bc30c834a8f93136c30847c784860b8c14a41c7849609241c7408380720fc404141c5838e071401047c5847e19aa3e1c3ff0172119c45547c18c120a3a3d4c6390c66117423286210d7d1dde12482928eb7183c20945218476096a28ec51d0c0a148205dc0bb071d1cf600886f28e3b0c54209470d887a250200ac70d00291c0e38387768e031c3c3ad46fd8dde1c7237dc6f50e791bb637c86ec8de71c0c3e246eb8e0a1baa374c70b0dd11b8e38486e28db31c4436c46d58de21b52368c6f30da11b0e37e86c2872b1c041ca46ad8dfe1ab218bc029062d0d361e3834c86930f1c1a4434b878e0d2a1a2c3bf06890d0e1df834286830efc1a043958df60e52009c013072900260048394802300441ca40158f9e00523bbc7c900291d6e3e880148e3b1c7400a473d8eee0052376c7a900291bae3e380148dd31f3400a46e38f96005236cc7d300291b5639e80148da31d6c00a46c38f820052356c7c300290e3e1c78014862f0c5c00a4319863200521c2c38500290c5618a801486370c6c00a46ab8d5a1aaa352c6ad0d491a4635686908cfb1ab433e43818da20e02028c6d100a1000636880008cdb1b8c336469b8dd21a6a35bc6e90d6d1a2637688e48d0b1bb436c46818dd61a0226bc6d509ad0e06361838080a31a2402846818d020142338c68500a1000633880008cdb19b4000498f886e271a485c98f1329005e00b890a8d7b0f0c35e48e385d6238a4aec3ff12b907362c181cc85bf090c16f48f3848223ca2dbc3c30b6d0f7e1de83de8b6b0f0c2da45b9878616e2248c3c1092112361e0848c891f0f0424743dd877a0f721f0c3bd07c127fe17189f48d770f2c35d49258792249219bc315066d00ee011803a87ef0f141fb43f5878a0fd204fc025013d) (ReplayFast.packedGroup 6 0x31162a888fc984f15443ff838b00c601642c48a611006309c47e8807139a21743cb4433822e10ca621c23f10ad310657287fa987f18cc61ec61f185a201a61dc2d90cb930e630e888e986f1b140a48672986b21bc3fd4c3384222272618c2a50cbd30be1e483cb05ea23f4152865d100d30b630b8b98985721ac3be4c2980c60164613c3c5079608cc2f94c2596d221c2611c2a505e927361e483cb139930863098b9892b318644ac4c1f898a307623187f2981709046054c1b82be2efa60cc14f1059305e018897b0ced1996332808e93ab27543a746c182aa16543604c158e9208644134c138c3e236a607c581181d30462cb85830025303e2ca8012981b18fc1db864092b700b44ad4c0b857a0962604c46b08e628d2588c2fb05ee093c10b8b10980f00ec0544c058436081c5104c0385a60a32600c3a908291dde19a875a836708f4143824f036618ca0d2c1a50eed2ffe33585710d7d2ff62bd864497f716f432e4bf98ca207943264bf780a21b925fac13f15292fce2bc84fc97e3151c1464bef8af628d25f6c57b0c7d269e20289a697d705043354be98b0e15e45384be784ea09b25f2c5950a012f8e47a887a97c317142f64bdf8b1e15f45384bdd834215f42dd854e97b7151c14a4bd98c1613ea5ebc8af09f52f564758ba5865622ba5bbc46b0c79241630e89048b470f1c1e5851c8b37166c1c485a293e729344f94b1b843a2c6a23ec3fb08f92d6e5298b76962f0f0c58b4a15877a2852594c3c11651272e1e089ca94430f045104abb87822aea45ccba511712c3e1038b0e927f187449f494389b2250a520c4d914810c9e2c38326943b299450e4a678b0a2d6a532c58314cd29862bf8a6494af295c5304a0589be2812508c761142128363cb8a0c8a2b009c28a434d80520d321a5c02906952f16403800917892f4e09a817e97a3112425440eb81d602825e7c33508212f3603b803a9797160c31f4bc9867e10dc1eb835a874f0e9c06846dd8dba093a5e3c32b08212f16403801300221b62562c29501e22b125e1c33f15cf2b9c2114bc185320a3c4948642977f0b34121826a960715445814abb890611fc55d4bbd866a140432184db08d611cc0044bbb8afe18fa1a4c02906912ee6307842a976f05445dac56310dd2e3e2d58b8e97670f6408584b497630f642594baf899a254a5d6c31f10bd2eae30f864c8a830b8c32c41918b4e06442a04ba98cb2195c07c84a4974f115c31c4ba5804a009c1374ba38a921842547ca8f08452e862b388fc813f021404f4b9f856a16cc3274b9d859a0c2a5cdc2db0b8a19625ccc3cb0792195a179c10b05e60a0409281d310ad027e078809e972f125432d4b9589be16ec2914b93848a05e413745158a2a0d2a5c8c01b067509c6122831684d309c41344b8f867e120c28585f70c99226e1fe889a924703a44914b8b80262e2a5c6c14b0e6d2e2e0088009072a093452a4b89847621f25c3c45b08fe12ba5c2c3d70959134626784d0970716ac2864b3b812e02aa22ec45d16752c8612785fb047e23bc335863308ba11945904b8182a22dee2b68b75849e2dc62fd863296c7115c322498f8e72053c3cc898f0f4a2dec5b48b7095ef116c23f84ac931f2da45ba87930f32053c5b1878f0f2a2e043ce824f09d613b4300823f0aa20c7418f866b0c7e0a743ab8a9b0d7e116c57b847d88fa263a5c0cb69029e21842a884ea922f186c48b4b7f8b7a23025bec31d08292dd60a7834f16d22dd25bdc46316e52de62af88fc96e723bc1274b6580f202c25b1cb6316c903ae05880eb01592d965b9834f16ca2dd6127823f12f61abc27684eb07460c825b9cb650f262d8c5ba843d16e52dc63ce824f09da0c745b84b7596ea2d8c5b2824f09da13ac11f831d0cd61e642a8879516e21e7408482f716ee115c231863d0f492dde0eb84b5095e01cc073867096eb2d8c5b2894516e71e7412784ed063a1e645b8c41508ae11bc47787a496df1a6c3384b6d855e19c257bc79b15ee10425b5c61508550d7620a831d09d2154431e434586c60d7421d8344919b184c4664b698bfe21da5b3c29f0c812d962ff824f16c7053c39c4b618292199a5afc24f0bfe13b25aec1490cd52d6e29288d096b316ec26f851a96af01ac03685dc930f14944c34b55868e2ac25a9c5c10c26195c07c865893bb01b403484b28d432a3c20f4221855e0ac433a86810d42277422c845f16361b141108b518c42157431949dd8d021a8431a86390c42188c4ee889d0ae208825a7c0fd06212d3610e89dd8aca27725a5c33f08492d260b2816110ad2c965928634968f08b42c484fb09fa17d40ab83a9066d2d160b482b310f12cd611d8b3505e92d0e0af88789683187c4b44b3f8c0e104259ec4591677188c31a4b3988be159431c4b378c6a18cc1d284590d7d2cd612c8b338302093a4e0c0fd13812cc617a82fb15860abc085889c965f085c596c10b05f52cae303840e9653121423e889c964f2a542db4b2588ae103a591c9f1049d18c62fb86309643156435f4b1f8656105258ec2b5056e227258cc55516312c6e10489dd113a2c663108632962f16bc2d4889c962b0f5c4744b1382be1442588c7c5146d1e463c88756961f16b42ed4b0d867e0d82585c14f030d252e2d5894a9613053c2784b078b562532582c4570c692c0e18e84e88f23))) (q (ReplayFast.packedGroup 6 0x18c3b081d903520eec14b8797047a0be42b285551842093a17cc6330351018e0ec82f903510166060843300c6092c02c82a5051d01660d481d90866018c02c87af0182092c45a88071312187c1c1856516320eec328844107171afc11bcbeb035b1f141274063835207641c1856516320eec3cb86250c6a08f42d0824f088e307202cc1a903b20e0c2b387610aa210cc00785d100c601641c682f1046e0e2c3cb81ad03921fae09f886c8717076410c82f5054a10cc060824b051d0e0e0d481d9086603041c5838d070618cc47e8625100e2834125828f116a0a9453687ae886707640d4838b071a0e0c58c87eb141a10cc3b082970f5e117410c8a6d05f6036408287f70fff159423286388fef0eec35f889d17d607840c347eb83b206a458c83bb0c4a08f42d088c50c661ffc12743cb871a0e2c1c18a0d07920f2c169865e818301841c580bf010e0e0c1c680c1141a07640d483bb07920f2c58c845d0fd6201c4ff877d0476093c5f587a90aca1afa3f5c1a91312115c20787ea8fe700ac0c54433835207642b3843281830e2c030827d018116860d4862503b208f40d9828705062c64127812503ba0002219c1a907920f2c0a588fd100e27fc61542f98ace18ca0d4c1a90efa200c11d82f90c7e26ac3fb859310fe1d8217cc2f90f5e200c14c829d0b421e5a0d4c2f90f5e200c0d4879708660a742d0c9350ec110ce21987230c2e201c30d87fb0c3a1fbc0d4879705f21ebc13a81d90b5618ac5198aa5054a1fcc08b830c88671c8c5cc880703521e5c21987f30b4207641e383bb047a093c3f581411562199c3f78a4b13161a0c241899b87b6239608384b288670be421987ae83530be43d788030716018c030838d059a0a64121828f051a23940d4800f017d239617c87af10060b341218299051e0e2c03080bf05f21ebc4018243059a0a641478063010a239413a872285f3266c3be82f9054a27d440381d904320bec08282b7056a0eec51b86830f8a1b72260cb6f02e50be64018c2f03b208641e283c90fd611bc26080fd05f130be0ec87f3185b08644a249f587920f2c4fa4ad1848209624cdc25104762b444cd880695a32b440ec4c238bf22912610c45d183b2fac35f4b6388ae2622596c3c700c60f2c306824902fa148a54dc13502f924ee06486368fff05042b2844710bd1f5e04584248fa7118c4c641ff87920f2c61841d983b207fc3ff83c5079617aa3e7c1670315168e30e893a83b3076440185a303fe2a6a2d1c7d303b2200c3eb85a30efa1fcc3e7829b0f2e0a9c43147cf83b2200c0ff863e8b47200c1e387cf0b461c8a3e7c38d07160e0c3f98c2d100e2cb450687cf053607fc5b147cf8fe61fbc24187cf11292cb61dd82f3847a262c43682ad0c560bd417982f68faf1f4c3b087d70fe5285e1088b2c8faf0eec3a1814b10fe082c4a482f5030e042c08181e1188507663e981d90fae1d822d0c5a10e451f5e3ff83bb18462e0440387f70a561d0c3eb8a89029621fc105823f05ea063415b8a1683b31f4c6108c1d0fd6308c40388fd03b21df425581af08ba0e9430f87ff077630dc12787c50d9a1afc29a8c2f0c9e193415b848c986f0e943ff83c707761c8c55887ef185e30d661b8380983b1f4c60e8c2198462624403499b9842266a0ecc3bb1846201c30f82b31132194432788fd13120bdc29a81d9074a110406d806f113930be29b85350ab21fdc29585250fae2b7c3fd4c2383fe1ffc1e283c9079617c432e81fd1845097e0b4825e8fa71f4c3a14a9b90c21faa3e9c7d30efa1ebc0ff87ff078a0f2c2f88a9b02d21fec29289ab0fed30a620d850e984f053c5904a9b845a1d840fe89cd8296061a4acc3c707920f2c43d825904b61fec0af808b12b11f4e3d78723086627343e98802939b1ffc1e281ff079617c4116876107160e341c18935141a25ce14c863e8fa725cc4038b410fe5168e55887ea8b430f1c61f420d859a0c320ffc7ff071615443a185a303fe162453085250ec2200c10687af11fa18cc4038c3d139908361058c2e83ff168c3a187ff0fee07fc3d785a10ec2053410645a18e861fdc3ff8551071629945ef8435829e24b2106c7f70aa20f1c1c68383079606bc10585a110de1fec0c3887102be132c29186130c3630d20ffc7f70ffe168c3a1855107160e341e283c9184e287421a8973100e21cc3fd85290fd630a40a687d70fd6186c1e383cb0fe61f4c54d887109e2132c2fe831f0a46057c0c3818903fe08341a98a210e46107c55887ee886b1fdc3be8c41100e30d421a8c3b0fd510d60a683c707920f2c3f9886f0ff614a443884f10fae1f4c26585ff0bee17f42918c470fd6057c3f7825d07fa022c21a4c35900e1df40a68c350a5218643eb87ef087621c427885f70bfa1fac61d8c470fe530ee2378c3a988f120c46d8421083e095c1a98188986b053461a4c419732184c4e64c278aa21d0c4018c27188a30844034c3b878a0f2425f4c2798821fda4e6c77d139a266c120879692e70f241e58c3a8b471d0c3ff8c2712e61fdc2a883c5079617cc0fe822d0ec205342d18c470ff5168e3fb8761029a168c0af8186988f21bc3fb4c3f8fd62ac43e74c2988de12fa4b9c743184e1fdc2a887ff078e0e2c0318c2914ca2f7c623880715ca1fec4b985a309c230fc0be4c478ffe0e2c6148a6517be) (q (ReplayFast.packedGroup 6 0x2942828c9304ce0d9e08483c50f2a0adc3cd42678c3a225c1fe834b085e103c208844906ce129c07780a8814b02943a287410a0a0adc3a3809b0486099a15bc109090610e417d8c8305ee12cc1e3884b11e1099e30e83e5112e0ff4014834b081e10bc3088411064a0cb4224831b09c6291a085c61f090610e44c4845f08b22e7c5d58c830b62227408582fb04c701cc25940a5856e026c0498097014a098c1338761004a090c4898439108a212464e87ed053627a416f810916222954032813f008a0cb401049138116327c241842508420efc2fc83fb154a16c411b8109112b0f1c35f42b7856e1d8608482f705f6085c5a08801046e28da15bc9c104a21d8415b88950872211442487ed02122c4417d813f029e086440c881d0a562ab244ac29b193e120c44a8640856f3274431875f090610e408482b7191a085c17d47618a0a187465d829b05be32dc15282e10ec20d2c6238913015132ee3b1875f0212225c1fe8b110696104419589089383082c0a589491382063265cc2170ce132de14d8c918486324265ac3cd096924fe3078271127d32ce36f85b69963048c2874caf8cce1a640b74993883e17e42fe86511326143a478c2b500e62924478889c995b023c210489588ae225238ec3190e3932ae2c48797039d32a6121828d04d607bc5e94ca796821ef2652cb411025328e4ee818c992f082c49a8a0f029625240c381030216059c1654c91992e3242650c3c70d89327e3f68109128a0bdc11b8c88993b32043b24c478046311a64dc5850a5613f264cc59314f1325e1398135051932560a78b109927218c1568798992309cc14681ef02fd323e1e280c50505323611b8c8b17f219c25d8c1071761322e2fd85f90dba1084346808e97eb18ac52582bf0f76193c5fa89429913085c51b4c8781fe04143384c858536293a641c2b7158128b61df8a2c990304244a443b187620cda5c9c61b172531fe0af81fd030d0cde5338585066e007c4a14c7d97f21af432643e5848e101404e83e50111313e2708c4e98f719ec0174c7986be23e401741bd837a196a63bc09b15622bc418b4c7595621d12639c473188131c6582841298bb0a744564c418012004c62e4a9f9882093a502c31d11f1270e616872e8947115c257403581360d1c4828a9f0a4e24c44e18a050806009c0bd817909460c6403280350011317e2c28c5e98df00b41b048b784ea31940bd88b698db026c05541bd89460192020c569008206f2635c2310be931a619a8c6782ae1402632c113021a0192631c09b11a5318624f865698bf13642928a6713ee17ac2f688cf01020fd262ec0110df9316e157820905e91b8e004801100261b8a62cc1a1138d315e09a854e98ab17ac629c0810bd931464c3858514ce0d241b28b2c989f05e428f4c4d8f922f724bec97d0645312e40484370fb1312601980b0988f00e40324c4384322b72548c535152131060a7880c987f127c32d4c3d8b8e137c2914c3b8afe140261bc473182130c622b870c985f0b8c121827298572f7427f4c2188e6307e2358bc484e3091c1384c019802132260ec0090022004c3754c1180220024009870291db23b44624c0f801205625eec33506620e545dec01100260c525ccc011002600243744b8b88e6164431e4b7d8b8e23025b7c4dd0c21236612188d894d329a44074b2d8b8214a42f54a69901220441a3898694b70cb420a46c380261b0a51dc2430c2128ce3dd857b14d128362c583e30bd527ee1fe8bc693eb1fcc32d8659094627ae2e28064933b009401382689327057c4b6c2a504d121a624f886892b304bc0be49518b82146a491c4731431245e22b8414921326644da873491bf182c205850091ab092c381405980b2304245cc059181d22d602c8922915701645de489980b22e2a444c059122d201e02c8a3a80130164004401180b20042401c05911551fee02c895080270164009430980b20c223fbc059133901f602c807c8fe701644c947ef80b2237a3d7c05911a91e5e02c89ea8efb016445c476180b225b23a1c05912111c8e02c8888859f0164167406580b201922d0c4d90b1223aa277c24912e10f9647d842e806b00d419483e506e50cce199841489af0164226801100120e5452a443396fa13ba20cca570ede162441d43d5906e1dbc41d83cb89be2f721e4c8190b261d921e3c4af073612ca1e2c2ad05ed0eee14d8642871b0a6c31f403d807a03421c1c29b0c810be603685da83ff042c10e82fa83b30f6c52d41a987fa187c59240c1827e21aa031c33f083d016602c874280c3048c42b405983b2018402c80630efa03043d7821904ee29b417d889901fa201c0ff87230c2618543fd80a102d21fcc05340c183520764031877d0476030458c824f10fe05043b082970f2e0be423288c4818306a406087970c4a0e0a060c0630efa08ec0d481d901820a94169887b04b2256429088070fde023430f86510c9e122420c85a90c06018c3be8161035207641dd866b0ce62d2435f821b09ae15ac1ea85dc818309f40d481d900c61df406083c707920a3c3e0860f165a0f2c3fd880702d216ac30f825d0c9a1444045841d13f5018e0ec80630f5e08640d48c3d078a0f2417d863501fa115c60f4063835230f4060806302b61e5c1c1c23d03b206a431985650aaa093c0a082f983520eec22e885e80c7) (ReplayFast.packedGroup 6 0x240098a549933311c1b64ab581ae036c2fd825a82cb16bc0b28ab4836718940d941918aae064263bc1551931318e30e8c628087075c02140a594a602921e9c3c307a527d61fe8c768c5b185c4fa41918c5a0642644c003191130062368c0098c709d46314c618c2e28ea2d0c5250b411b0626e86c09877187461d4bd388de2f4a627c61518c130be30b8c2e91b3185c46c49c58c26271261ec61318792fa630d8c4e8833139420c4bdf8b1a2f7a5cfc58517d10ed61da8b9e953707bc54d4cad8bb2176c1ce83dc99570874653c10505f5328630d826a926718744994c9f8b1a0e3233fc2f505ee0874104867e993b164450846c3802200243614c9788e22bfa19dc8cf06753256238863c992718142a749cf8726273a644c157195530ee202809d085d21d665a85f08397072c1dc89d703e621d2619c1e10a192e1e2cb8a188d9719f43654b61829e052c1c043b194d60ec45334b1189b613f257fc5970c852bb65f5886a942f2b0c5a88c3316611a860168b4883ab05143338a170d05018617a82f710f201bc0ea806080ef097c3df882b00ee1d4c3c6880502122cd415882af0d2b0bec11b8cb88cff03fc06845178b562bfa1cfc4db187506d61ff8aec81a31a0c3388b610359010e25a8b5b00e606b434386810d2a19fc05b80d1073e06d402143678ac60f5c5044171824605c212fc25f06cd10de21b833f0d410a4e24184371709097e6448ca719120a4c3d98439090601dc39d87750f5a308c11d827704be0a9415e878f0a2e2c4430783f907fe1004210808b051e02fc07480aa8a2f0a6c5c3425f8872120c46d884f04be21e432985170bf2189c314808d02ca107c1e988e514592b2e56586508527308c1fe807719121cec3ba8293054a0af43c78b11881e11ac2398b11179e21ac0a58759053627a440186ec852701dc3ba83fd082e103c208845705261eac1958b1193561eda149c43d10d6050433385210d1a2c42079c28d01e60a4a373c4e10d7b092430843d3942a16d435e86e707a619d2646c46b17b9322603b8c8919261cda644c07719123232649c2b310c532363bd810a932716ac4c940f381e602fa645c70114e2101e125840699130acc59a4c378af61cf2611c7610f612bd60b48511110a0cf457a49fd82d227f25fac16918151d863b08744956b2ad412c4be383c609625dcc60917712f4e2358c368a2f120c5d8884f11b623d43298517011a09640f184611491145e3288be311ea194c2568b850c4e18a412c83cf0a2d2e7e00e8338970f21fc3ac4b11953202424ddc51f0a321f460978aa084bf05a45f1825f10a626ea131c06f04c5145e0b286bc87bf180c324850c80ef01dc3a987bf16220f7c41588050212145c3e882fb127a2cbc102820b107a1dc417b823716b619c422b8463055620fc3d3858d0775145e0848805128a2cbc10282f7046e0a9433882ab0a2e1e9a1efc0770f7e1d4c5888b9f0fa2208403b87bf105620145c3834f02120bec17b893d046e2cbc1028b5b0d9219c4230848507bd2e7e12887531056201441c8c970ee2187404d83fd085e23ec08482fb05ee08dc10b8205054a19c415587a704860a54139819917a52e1e03b87bf105620e458888050fce0d2c21e8ab110420cfc4ad810905f60bdc11b82050ce212140718424962301dc40a49c184260bea4c9c50d0bee2912491cc230841116619f8458908b008c05647d789b6153a22cc7d713250b861fc841e80ef01dc1b342c788d6248a03bc84500ee1ee439d89c105c20b1c653878f126a1d644c5823d0f5a08dc127813f029e1edc26c891f0b2614043d58943063a1eec5fa83d70ce200b41b142c78f720b1c65342e1887210f43d98b550f550b1e13e87ad04a20b843d98483087211643ac8aef0f6e053c11b82c7049d2bbe14d88ac88b310e4241823710fe0b1e22c86a70c0223d45fc82c71513038c21042e18c36026c1fe8517085e0b8457749c1908a1ec2478c9dd031522562298408908b211444a87470872120c3a0825111e2042425984af19060bdc17d807308ae0ad4343840f0d1e0fe465648f1908a1d1244ac84500ee1d343a082f30e72042417b8745054a145a422c8450212218c17d8c8315120ab410b8795046e19c2422c0770212211421c8a530215211608482f7054a0f1c3b085170fda042a28bc61b0486026c139889707fa145c30847618fd2042a1e3c7f9021501de03b83678f6a099e3a487f1021708dc5448c8705ee322417d407782161cec03b88f10f6102961e3884b113901de085873b014a090c03b87b304fa1eb412888448217042c44a850504ce0d9a15bc32b0a560daa085c0a5048601dc15b87610e8e1d443a0810a856f0294121807713821d0415b8746938302941218077138210e43f68c9d053622b40848c9510312706052824300ee327c0848a53056d225664980a5048601dc40487e9056d01de30e809b015a02ac03b877c814b029439d87b1112a23c2489c483084123c63c7898b047a18ac3d6850504a2099c3d9848308722a942d8824f191a05040838673170e328244ac27d014a1cec3d887ad0a0a094413387b3108b10e424182370d4e11645fc88db154a0b1c2d88101170e225222cc439090617e431386291916108435f84611531099e04d826687cb14ac5ea43c5847e0e8c4bf40a5814a0f1404d8366878b)))) (q (q (ReplayFast.packedGroup 6 0x13460218835128210e44168be5106e1fe420a81b5063a330c3dc810916be21344258b5d09a2154c2744cc3998613c40a8876b053a190c2c185971731330e2a885630c860a743b54be5808620d42af896388c618e24a0c963106e25044b587a09283258c41b8941101e103c305860f07fe1004661876b052e03cc0ce81a10dd22e645ee815717c9330e2318043173b343441a494192c620dc4078043106a1ee45ce832b0fc210f40848940973b105440749638e9a010c41a8c2d0f72258c3b58a1f853a293a4b1c043106a24d4107814b10fe1e840c6823f053225ec4b186770bba287c1eb803085a30c4c186822b059d075614c8640808707543a6814f008621b43d0404380861ee41688299052e20dc3b581d50ada118c3a6895592aa21fa168cd371986010c3dc870b0e860b441148b9d061934de02187b90e16330c697872c99871cb40ea874d00861ee413a89ab0f0d30fe2358a1c973b319439641bd8c2a1ebc0de497585322e72251c23d050d0756416880f03aa1f8429584a30b0a2f52251c1d50fc20cac25583e5082210542c383ff08ed07563a680430f721fe421e823703aa21fc3b5822d044220dc5a0846312d225ac31c845d107218843d086bf135e0e744ba4221853a2b3a0eac0430f7217ec11e89690f4220dc2c2897280870bc425581d51072088402187870c2e0bc42e887f9128a042443182a503ae30fc3d0896b055620dc34a84a30cb60a7c23d81af198530fe4a28863054a042411080430f0e185c3a6823704162d6c3b58463106e0a6c25142218872206c02187870e5a1d34640876b0136185c3fc89450212218c10282a50d2a0aac3d08cb7187e20dc69d8d368087010c17884ab03ab191c6a140439072010c4078ac3047617443fc8863055e0a9c3d08a650ed60754127404395861fe441b89450212218c021894904220882021c7f9106e031c08480430872206c152876b187e20dc69d8d370e99010e231845d0085354e0af813c9aa314ac47541658586059244fc62b113d353e1f682b688f3112423c4d4d88d22e626a5c3d90969352630a86589a8f1d3441a8c2d104930fe30a857d0b1e30fc5cc40c78c4a0a9c12080c69a8b157c4964d4380ee1cb26a0c5790b0e002269fc8b914f134f641c80770c3e11bc41b4d3b887a203c1f287e09a7305345bd4d37905a1fe460c8b209a6b110c30148578abe13a2429c5290b7617b221bc169067e10dc4a98511090a135442981e510ad2dd60a5856716e934ce103821b0d0d10162028095086134c62318d0c90af256c42b4d2f86260c2c08982ce9a5b044c1894ab38aa22b9244ac03b01610fee1fd8ab3175a225247bc29d0c7d024612e825901c60242092c2bf11ee193c29f81250001344615f82bd181623dc327812314252e8e5d18658994f316c3ff8b1b0562344258dcb1908ba1ffc44e8b1b194d34ae676824e977b183c6714325865a0c945de4d2991420a425c3cb870eb1349e0da8395872a004c00480110e3934960da840f0c0e338a0b8c18302e1348e2d681670a213486016821b03152b2e15e8aca9a3f16542c08a1883e307c42a74d1d8b8215025c3c583170d346e10d8207113934362b3863895231ac4364498187e217ca219c24f0bfe10ca2e9c61f1302193c17a88fd0ba62a42674c72102161c4a663cc730c8132861218ca08ca3185c67442c18c6618d41d28cc707010386160828301c21942569cd0d15a62e5a68cc713053a24d438a4d17836e176a639c46b18e534560a587129a272d4431c845f0d7d33162d38cc49a23117417a82f701fe2c6a687c23d10f9343624a86569a1722a42804d0990da1c62683c28903e2069a15fc2bf0502077c32749518c262542682c5950b020042681c421083e02345164ccf8c9a194c0eb8a4894df0fcc53784c681d703ac0564845804a2112351c2a70d4504ce1058cce825f04bc099826a9a0303942904cff822a319403b4bf787862fdc2db413b801e04ec450829499fb1f9448f883699bb0abc10082f48f8f185c66e87c699f711ac5234a6585360e34320846b14c92c462c08b109283118c4a049ed848e27b267cc08b08f61092664cbdd199133de30684db19c533d624f8bdc99e71afc3118b36943b299450e857b0ed933c630b80650fe6172c32c49eb8c2e1fcc4f54cef8af6271a64ac58b192933b611d823d0ee53046608857b104d29865308a1b0af620ba076c0ed05d92476295891c99d7115c4774ce985c609aa673c8cf0b222342672c79d054e1e0a251c6410946196a4f2c6590c822794606863f0a86338a2a5c54b03e61732671c39500222952670c54b0a921f1c0438c6099bf1fb444e49eb8cb6196424e89ea914311444504cdd930a196266dc54b157933662b8863899af293430f880095c72b8c27e4cd58cd61f140a2824e87ab0f545384cd38016000c37e44ed829e2da42764cd197a61902667c2130e9d128e23d84a2999b1b9c3088ccb84960c5a548c8fd13120e942208a908d8f15c42ae86c487c31a0436383e09993161c27d4cc78a6a3316269850a9987098c42d4acb8c562b2c4794cc1888232fe1fd841e97e7136c5f94cbd814202a265dc3350829085e10b8ca6997316ac2854be989b214944a184fb17d2007e00f8314996b0ffc5ee841497df162c5f7405980b2190a44ac56b09d1021e043889494ab) (q (ReplayFast.packedGroup 6 0x147402143038a36010a156c51f0085068e28c8042823f170402140b78a26010a053c4df0085016e26c804280a714141a6403d8a0a0d2a014c5250085009e282852e804b0ecc1db8414804715e42f54003804e000c377825105e2068a001c6f90006008c01288b10ddd003606b82f68017061c035818880070034669800d0006002c3798023004a02a407e8845004e029c11d80290e0a0034001800b0e06016c02986ff049e04fc08f884b06060c1c37889ab10fe08dc38486d10d263174387888312d6118c3d48485016e154401e402980b600a401282ac814f016c014800d0006009400586e9014e1c0c21c8705055b225c2168615094e11244af40a7801a334c053802704a2068e13b8844814f008c01288b080bb0ab4315823d191d009e37a800d0006002c0d184d100ba18ac0d186f5001a1ba43858025004e09a401480230dde2ac438280a7054a1daa0d1c00d0006002c379800d0006002c0d187110e0e017443086f1047a251c43f87090b261b42388c6f1001a000c00586ed00ba1bfc528886302120aac34a44d18db20b64385899c83471c3c26886f903461bd401380250e9a09a415282d90e221c1401180250e5a029c00680030016045c60987028ed7236c08b87068e9b1bd4006870b84ea334a268c00d19a61c3c02e86f10c4a134237bc457163d134611e80230dfe009405480fd01aa294434a41a3801a000c00581a30de5099624c89e28347134437a405d8dea017402d80530dee09940d144d1805200345588cd2834700940138c2f0e2200340058003048609cc16686ed0dfe068a132c6f509a20994385472d801a334a385c00d108a334a374c00d0006002c37944d18dea016c029805d0dee26740128027185e1c4437f800d0006002c37782750dda068e08586f08087203c021882503461ee4374872d022e11bc268876b036a30045cc863d0c8215fc14c8be10f411ba63a68a97106a1cb4021882503461ee408b86e9114e130c23d87e1122a0fcc4078415063a13b44168cbb12be103c01d881b07f202a421d89a08dd31d3402188250e5a068c3dc8117152e20d422b883711de2624462887f10721e843b5822d135d083613a820c8347250441b81a30f4223144a088370e9a068c3d08625047a1fe452880d5019a1a521e3c56d12a9068e4a088370dd20a940d1878705c6325a0d1c1a30dd20bc44a082a30e1624a441a874d1a9a0f1c07c88390fde010c412872d022a1c2c3cb83f3120e28044d68655092a275c5cc46e98dd21e1c3fc874d10d62fac59a821705622db2374c74d0dd21cb402188250e16203c1e388390c2e090c4f58aa9172e045455b8ce28dd3250441b8a0910690e2e22e8b190ffe0e2a0d1c1a3101d12f632c865b097a261414682910496228225ec00f0492228414741a3897a1dac4db878703462e2441641a3897a1dac40186e90e5a010c412870b0f86222c124828d03460a3a4dbc4bd0ed6200c374872d008620943858243136e1f0c146828f1116068e0d188a10e46130a4dbc941106e2e044164803928220dc021882508ae11b42338b9910061e1c5ce8941106e2aa44c488389253250468688369007265c3a646e9854a283c3a644bd928220dc3968043104a1c2c25e86e9054a203c2368c970fde04541f484c88dd3203c021882508da27a419986e88f8732ec374c88b0dd112f63968043104a203c64a8835097a24a44db88030f86119c08a84c8936f1cb4021882505e21c2c15280f90f2e351c08a84c908ce2e644d688391a7a29ba494c4bd101e010c4128c95106a250441b870b07e6350c3e1c043104a1c2c40187c308a226dc03248039732200c0d08d28897b203c3968043104a325441a8941106e0bc43858d4d125212f4261845708ce18d45cc8bfb1a7912f63968043104a1c2c39184bd03322ae41464929898e12fc391810f08ce066440189290521353602188250e5a241c6a3c941106e1c2c6a1c2a50fde325e2e98838920f04544834c9592822a5e41b8a098ff22c643ff845d0d7e08dc3a64941901e2504504876b0086209423783bb0b06165c54b4b678cd6321a504c80f0086209423788610aa22d9c504883496cf010c412886108de32542bd8a9791662e62504c043104a270407e8a97141125061788043104a1e844a081af101e11bc5b34be19a1e20b2569c29f0c7d25064a08839008620943b587f9192e20d45f085930b06165c4168b9915a6185c3c382a70cfd2f860218be11049325e02188250ed616345f0c861101d089e1138be092830ab4092c62b047a049443644d18086209414e8bcb192e35343204043808620d43a684d1185a1ee2268c043106a1d3426884570ff2250441b8639163218d42b28623071525064a0882d0e9a350c3c3823b10fe31743b54d118c5634426a1c941105a010c41a874d0e5a09d462e876b041e21fc49a814b030e08e430087a102be0b3463182690ca2206c0458839122710e44894d3b853a0c2416f8c649283010c41a874d0e5a1c2c4a0814f135627c441b824f0f0e1dac11e87a105360b7c69d8c65061134ee02184ab1a8e1ee24f8c87d02a2158c4f84d3788ae2312686c7f9194d330e22b8c198aa218e25f2c2cd04860a325e5c29d1795250641a855f09ca1d3460c892c89a3203c4af84d110350a4e1eb8af70526120c23084b31762040458b8ccf0bb5) (ReplayFast.packedGroup 6 0xa4300823f0aba15c42e6848910bd04be39489cd0f06099c3b3812f11b206cc3a4814b16ea209c1b983490c26271a1b9c2670e92052c1b989c796f6208a1b9c09304ce025c3a48b75104e047c2e08703006e10b44e3832f02f601941f88372836727343c1872903661d9a097c729139a1e0c3b3812f11b3026c0d9c2670fe2280446c879d036623144368b5110ba111c0a28bfe825f1d9c1338b81104604bc486c74916ea209a097c053101627544e687830c2e1ca43b3852b056e243455683f102b21ebc500812e93ab1ca44e687830ece2754500c7f104ea1ed43a4820b0296283c11b8949042e061c0f080ff0ce127564e687830e521d9c01e89d513ef2ac440549d58fba205c19f89d502961d224eac24f10da08e42ff879d13aa143a4f5cb7110fd27560af865093a307942db496792ce014a4e6c767132e1d224e3c02900b620e24e2c61f0c9d26ee02d8610928325044dbc10d0a9526861a38404930f16143744971823e195a414c8070c211dae5e9840e84cf1dac3b382670f6a20a4405874912e224d443f879d04720a6416689730c822fc45e94977812602fa4b8c76b0ece25c43a44951814e146c2a748cd82a2230a3b5c2671052202c3da876b17a6289a45bc2c30b5e25dc43c483589c2136412286108ed72f2c3da462d92a22c22133c80b10521d241338827182a18b43b387f114da0bec15280d90ed6093c09f814f1046164c41a839f16220cac013810b116e20ac528874d0f3920d62c987f117a60eec3ce8a51116d1dae11d823d0f061e7414d89df19a118b60a58841129221fc48a818d03c2036411f80691405099e2e882670af6162c6088bd31165099e3a482f10c5a1dac133882b0d2618f431f8bd3053e0a2441a476b8e9218b4466879d047a099c4158519023e2ddc5d4876b10ee208a466c3bb07962f4a316c7f10216261c415863d16ee2f4c2de88cd0c2e2ea4316822f0be20fc44cec03d15621ca2466c987071a23324c3c2f10ece099c415863d0c7e2f4c14f85bd0a8225c64cb87828a83185c2a0496d90d61e0a4aac5630867054421941dd855603fc17b41b983ba06e24a8c31d02b9250e32c86570bda315407c879703d61ebc17648a183ce22824a0c92906160b5445a493784ea27e2498c55112e524a613a830d062608c43f749258afe18f248ac20f1399241e04b826890a716ac19f8b1310a5235612488d480c30a945a1400d801a0182466c78319ca26ca45bc695046e321a2ccc2d1119a04343f94025804a166448a40f3801e0674079459b835e166a2ccc0250f46166448388b7107a15441c9854517e20a9448a8a61143a24640a8886f123e207449b88da923f0ff42898610922b20ec622883c916f092412580148b331eec45b89150b312466413846f0c8124565f287890476245419a89d5049d2456002839312ae03ca2ccc9070b3122de45b8547120f1904482c47308d6298a45bc5470b3322dc531859907fe2f3a45bc3b7066500963d188b70049000e0018d3a85a3000c16841bd800606f2473c00319fd0c96001832491a3000c565401f8006007a466c0031a5d20de00188369197000c52a480f8006203a38ec0030e3922d60018c648e5b000c396462d800618b2450c0031169201e0018aae8ff7000c56645cb8006172a3fbc003100d02ee00180ba838f000c0e347f380061fea18ac00306290c6e001831a871f000c1c7439180060e4218cc00306311f2e00187ca8613000c18447ef80061fda03ec00300f91ebe00187f28f2f000c3f7474380061eba391c0030f2d1aee00186ba8a97000c3a143b380062492167c0030e450a4600182ce80cb000c03241c183d205f2012c7bb05a6009460182910c12092c45040258f760b4c012865d0cb6152c28c40258f760b4c40881c113a211440128a6283e70ecc20a41c180060b4c3e0828f0cb209240f9898503820c3c632872e916f1eec3d1829910760a5c3b685510ffa22c666a87a89143228432d48a7813609d405546fd88de2bf206dc48701b612ba1c2c0030dfa0bc41c2838f0722191c03b86f3095622265e9839490c3083c2ec4853867e16ac5e1808b12da145a282c5c505b619720f6c50503d9152e282854a80873284021484b90a6010a422cd1d008520e64a88042906f33c4021483599de010a416cce700852096666804290372464021480f97d2010a373c6e700850ec61d880429007141465b47f98a0a32a23f0c50519211f0e4dd8042866f0cdc02147b996aa010a3d0cb9300851e1e5798042806b00d4021476b98be010a3a6cc5900851cb645b80428e232714021470f96fa010a385cb2d00851c2661e80428e0f314402144ef89de010a2d0c5a100850f2e1e580428e0b239c02146ff920a010a37ccb9500851bd64fb80428de3234402146ef96b2010a374c94300851a4e46680428c37299c021461996a6010a309c9870085173651c80428b97222402145c79482010a2e1ca7d0085170654380428b772a14021452f938e010a296c971008514a648f80428a4f24c402145259196010a0bbc177008505ee0bd804282f305e40214347868e010a291c5c30085147e2e580428a3b171c021451b8b76010a270c4e10085146630980428a27186402144df8a0a14b226cc61b008513462938042885b14a4021417f8a0a05fa1a6c5050b990d2e2918042860f))) (q (q (ReplayFast.packedGroup 6 0x46608c8074821f043c03a4111822201d2249c49300e911a6234807488cf119c03a4117822e01d21f4c3e900e90fce1f98074893312ec03a43ef87de01d21f6c3ed00e9125e25c8074892b12dc03a448f893601d2238c49d00e911be24b807488db125403a43e7893201d21f0c3e700e90efe2368074877b11c403a439b88de01d21bbc51b1235097e3f4822f0faa060c12f87f500b61344202837684bf1fa41cd87ad0e820f0c1de89470f2a097c532875f04161d041cd87ad07320efc4a28bd2877f08bc3ea8183077a0f0c3a0839b0f5a097c3fe842d014e15ec1f0863c87371d0411787d503060f0c1de83bf085a13443fe87f50bb60e6c107847308d61d7c5e5826e877f08bc3ea8183077e029c20287f507c20e6a202c57f11d50f86237807508ae1d0411787d50306053c4368a810f2a10e439087ed0a261ee413386f507fa1b9c55043bf86ee1fd41cd847308d609ba1cdc7410733053c31e855107172da42754377845e1f540c182e10656057413742e18b22171a137c0130022002435642678a260d1c156422f845e1d02132c89b00e908be1a783bf077a1c84133835b0fd20c741ba83c1077e08bc402826500ea09bc20f8601049e053c0a0897c845f0f041de8cd705c208bc03a42e187820efc37e846f0fda0b8420642678e420d3c21e843b00ea1fb43f4826f04ce2012137c1830fda0ff428984990f96022c04d877b0476148412e82a504de1ff45998a5884df12642e642679136335a132c3c1077a08be25680cd14a5060e1ba83bf077a08bc26684d5030601d413287d5087a25f41ad42658fd2099c402822f099a1fd42fb84cb07860efc1de832b04ca1ff428885db0bae15442808741027e083c0b4875f0ef6055c0aa86ad10da1004630879484cb35442a885850c6620020c1c22f099a1fd40c187fd04de09943f4426f845e099c40285fd078200f43ea82cf0fda185455587e8830708bc26687f509aa17fc1e183bd04de1eb40c185db04261984127426f8e4209bc3bd83c3077e1d040b4851084df045c1338805045e17fc13a89f90e82238c3f9887f0ebd099e11785f71499099619589671a9d060e117872104ce1ff42ff887f0ebe16241df83c30a2205a43bd85f70782193440285fd030601d4137803d0faa0b3c13287ec859f10ec031426f8b120fb429585f5044e1c8c167849d098d060e26581830faa14ac47587e8830717fc1df83bd087a0d840c1824e84cf0f0c1de825f8432176a117c3bf0786142a0e7c3cf08be12d2097cc0d0c82160c60f40758fe2099c3a48075184e208a072c365082101de14b859880eb01dc1c58827025e01d42c486e9027e055c46a886d0f3901de405812f0716209c03a85890dd2055401486f1003e100409f805b0c2213644b6407580ea202c40b83fd0822232403a874900ee05a440b878310160cac4ce4077919204bc1c588270b12202c03b83e50fb901de1a78729007a202c03a881707fa23241c58827025e2ac43c18bcf00ee1c0c07284dd02aa162453c8615039e223c2de8cf4839f055453c8c4f13522f72072c12f0e9220ac12f8c0b13661e7415288d5033a0a5c146407787fa101404a86090c2a229447d87ca80eb2324272812f12221f7419f872900ea04fc0ab81550e0621b43ce807712a617fc12740778e92099c1c5812f035e1fc40af81690f06024c617882b0c3e117416040759192105c48887dd067e21241178075063a0d6c47c80e480eb0e643a4822f02d21e0c39488c912221f7419f812f0716209c2c489d30a0222ec03b84cb0c1a142c2d285f100ea073c1378601049d09be3a481690f06057c39488c9082e24443ee833f1092018c211847b0116195c139826f10560bf412f40e58e9205a43c181670e52232420b89110fba2124097838b104e162413387f1079a03942d285eb00ee17c2072c33f0a162b9c2fe806301ca0f8433a8377073a0e6c36989ef091d01de1c58827025e08b439185e700ee0bac45f4399845e1d240c18398845f1ca4464841712221f7419f8849025e0e2c413858912a6144426585fd0b4a1404031831d08f60d6c1e685f1045a08bc39187b500ee197417387af0ecd0e6646484170e9224443ee833f109204bc1c588270b1213941b0835f07320c74280832309961abc4a9816312f52446405812f0716209c2c483e491932324411490d92220d4c51548d9882a33ac12748c98e92099c3f88c26875f157c21a438b8e92099c3f8838a80eb01d41d741bd973606f21d7c3af07e9003611d886b001a096a3b3c79d0f06339456846c780b635422e6c42b0cba00f408f448b87320c8454883dc86e716941a541e983d225620d9c1130b9504be3b38267025e20ac0d988c9104506ce3b389cd0e5204bc0d9882b04ce187c1b941b389ca1e0c41580770366122c13a872d0155122e3c1882b00ee00f44fb87dd0f0609d413387f1102e212422c848916a223f42b886bf0d621b1c348848b011e0cfc57385b30b9a272a0d9c27504ce187c3f8808b0136205c0d988c910460dcc3ee8849067e11642448ae70b6216cc47e85710d7e272c35885cd864623e21b9c37304ce14ac486437384ce18cc2a88bd5101506ce0d9882304ce34e43a441b3813606cc268805b04ce23f42a888eb101506ce26c881704ce187c3f888491192208c02d874902962dd4413824f0c66) (ReplayFast.packedGroup 6 0x26ac3bf42f38e8a0bcc408861990da086417a82ab14a232ac24ccbeb0ce10bce30c849905e6205224cc745093224d43b1449985e208f424c8589128e203224cc519093200a454f461992ce204c3b08815023e031c3bf874511d611b408f86190d2620dc15283f3141e238c3b180dd0be1259e11e89670ec220524b3c519023e195c3a283e70e0e2a7a4a1c2a70019074e3cc81dd12ce0bd417b806f018a08f44a181d304fd259e0ee823d0552250c10b874492871a0c36e87448ffb1ff417a49418b5629142eb847b079a127249dc1870bb204fc2a885c2925313ec1d485ea92370a44146491188da22a247dc469077a1cf2247c111091e01d20f5c1eb03ce324c55343ab896e0eac03a469f877a18f22d8c43b09061162245c169175d0d5e2b1814d041e063427885dd16ae0d5c2454499823e250a175c2ab15810a0e17584710cb50a0628983471345096e21c8808844f1c8c2f841db8222046403241438b1630da094c47517f900060b48001101a137c09489fd0b4a050c2f681fd045a061c0a68762828715442c688730ec504a64098001101a133426f87d913fa2a8c2d28763045a17b42a880dd028613a421f8c4f102a16c43da40018002265c3b14001845a076c40a861518ba204c39282270f3225ac0948000844f08b44d78b9b1169076e4d982a504a22fd43cc829715de0c2c187881304f22d0408b419380ae0fd2059c46d0e7900063a1822d01660c3c14e8001102503762c7857d0e7902ce116811100ca1714282846d093226b42f8858f0e7900063a1822d035e26bc3cc86250e8a08f412782370e4a053c0a08937101a1dfc2c480dd057200040328505044e0f9c29588090fb210ec0c94001927208f4238865d0b4a047c0b4825d0a1a022c26980fb000202cc25141938b12171411385f10a5600a41e687d9067e31ba094c0c70f62037403382b9046e1d1206ec1af0c4a090412d825905060a0406e818f03b604a447d806700a21a7c0c9853b127523ee0af822d0e861d140b4811f0cba07ec238806491f30fcc03a48eb8c2e195a473c61507ce196a471c7230ec6283c3a242d1852e0b441858119052123561d28535070122c602d851b17e6243c2bc854f07960f04098801e8ddf045c453402380460fcc1fe8bcf0052144c25b888b15fa124c24786d917ba01940bb86ee804700a424d80231161166608c81110b3123265f98c2a917f0ffc233884291630efc2338bc48047146c01148a98a3225c2394c51307fa1ca2190c321113b1ac435f47fd85f603642b385d903ca1ff244dc3bf08ce28d242fc66b0ce1216e2d281a2806b00d46794859806a30d2424c035184d003601a800c852700d4149482b806a329a413c03516cd208e01a88b0886f00d421b43fb806a0fea260c0350981205e01a8d12901700d46994553806a154a402c0351a350b0601a82c0900300d46674663806a198a3fec03516351fd601a885e8cff00d433f47f1806a2c72350c0350d41034601a80d08fdb00d442d47e9806a2d823eec035142d1a5601a86948fab00d4524410b806a042a354c0350d510bce01a82f28fa300d464347c7806a21623dac03517591eb601a8b208f5300d457d4795806a2cda3b3c03516911d7e01a8b308e8300d44df468b806a1a2a15cc03505711c8601a8a368e1700d452e46e7806a22721c0c035070119be01a866e8d1300d434446c5806a1b1233ac0350ce91a1e01a86868d0700d43414051806a0142340c0350d011afe01a86be8ce300d433846ad806a2d3225fc0350f510b2e01a82ca88a721b43cd43c387c2126a1bec37d049d0f06002800f02b10df611e879886f70374332437580be281a196ca190022004c004838484bf004c6074255897e24a2117c5ff04aa143a0c1c44f0c2101f62298610809f16b410185da806b00d43f4404d87de046403a404b87da0daa01ac6e7009a0cb403e804b0fda10e401a818309c21ab403e888b08ae2a02026c8af0069012e01a860b082200d43028183014e0d1c1e188d6806b00d43fa825f1002012c11787fc80970df4025804f009a0dd41bd807d0e1610e466f843d07821f521e1c9a306490f060c1842d0dea1e5408f8804845f157c53f403584be20041e083c3006a2eac4024035845e1f540c1852909a2016c03e837d06f60dd4027804d00961c2c21c8cdf0e42099c37a80350fa11c2e12f880100fa118c540807d80fa1fd43af87fd0e8208bc3ea83ed0306097c400814f0f2a20143858551125909be08b80aa80fb1d9c03e86e7065614ac487879d04de0efc45483268f3b1124227840c8f2b097c66b407d8306097c3b387830dce10b41f6849d00ea119c137890b0a3601f432e8cd710091e0e1f083bf09391dee1f987428ecf1ff43afca7f045e1f540c1825f10020df41bd8375009e013402585510abe29ec3a4c4d100b623aa394c347085501fe25b807f09391c0e30a83e715191bf61cd849d0bc2103c30386568dcf08bc3ea46d387ce195a2f3c39b0c811666032854b0a4617ca264c11709350afe31582be81c318ac07044c78c4a249a262c0d91569130e1c38cc8897f09d44a044bb85c61f1a255c05711cd0476255811c88ef12ac23b4475895611d21fac4ab07e9129e25584a6894b12ac2524075898e01d225cc4c500e912de2618074893b12fc03a449b899201d208ac11500e9)) (q (ReplayFast.packedGroup 6 0x12f624c84bb8ede212439a44a38ec6185c04782d90cb611b424c876f08a20ffc251896b0ead128e30b82d90cb6090c630813b0975126604785d105b21a4c46085bd14a61da424c8b770aa22b9439a4499943a2844064c4730c79023e3b1808f0eda15d43b487350eb203243b7841914d623ac22b847308d6042450884db1aa21d7421e8423928a239417b4359867e0e8a151c52b0656210c48788af07fe130c50840c98c5e1cd42ba808f01921d6408582a30ee2185c17184bc81931da43ab83590c4a231442e845d08ca0e0429d80c909450d663b7841915a5023e39a875914be023c536818b03c229dc413893c811f1d6439a810b0eb21cd452f8a6d127a01a406c825109320b2c0f081870282305c39a875914be29b449e806901b2094424c82cb03c2061c0a081e50bb61d5c2ba87710ed20d641aa85110cce1a34047876300b6090c630891f07f2108c3b244998eb21cd449e806914da0364528849910d9259611b86708aeb1cd43ac8251029e251c2ba8a5f12ca2c2c49e824f14da036403487c503c21c8416545758e6a053c1e28735029e1d8c2768b23049e0c7418f85510f8a1b6c424876f0aea18f40ae8533149105be285850f03c605ba529c58517162ddc50843c5849e2d7c1e28b22949b0aa40684a4988e62842520c641187e18fa51cc2e30fc128de23d8483073628b61f6849c945709d445a817f126e241c2a54a27868e149444780f7094d24ce0b489608a5b15fc64e44ab8ee216ac1388aa50ec9109e31d83930a321c4428e852f0cae03e46838139001e14b409a8709084e10cc1cd840884e3026c558861d07fa00f4578842f04e2168c49984ab03ea03e46234a1789c6184250ac0f108a92826053854e940f038433848399072047c21683490695280e2da839b003e1052500c415063a230a142c2a505ed09fe13f85fb050927e6698881e92ff254c5d784d50cc125c643e823f02a22c8c2b7897f12e127de4368792933b12a4224899b8fde0fcc24d490785ae241a491c117139a23e43f74919951e267457348f1822e02c246cc5f70a19217e24189928e170cfc547443388921292175c299123106e640888d9107606e447588d91076204417581b514c10bae2a888d910760bac40881b9073610ca175c81111b220ec0dc81b5143a23aa0dcc8d9107620440dc885f0eda1c2c3c48109128a218c15281d70e9e1a5417587a3053632144ef890490bf1d3c0998b2f129221fc507814b030e040c11f81e110bd06e60dc881111b220ec3b688f114ca1e8a478c82f128e1d3a472c23716b52366397881111e223943a7870b0f1206e43b6810b046e117441e84bf0c2e248c02d88d9066a201c308840108160c6465a815502f2279a46cc237097e154446c850092471f8c408803d1562207421d89bf067e1afc1d1c3a3073a0d6a47ac45d0fe9043e08a810f00c923c6408874f11ca0cac11b84bf0aa22364457850091b3204409f88d891cb1d3c424882e8f5f100418c41b98e9e04cc5078949029608dc06581b90fa11e5e22b8b5a853f06bc14f40ed8cae196c3d7879703f203b2400c3bd08d2298a1f7c11507de01d2385c74f0dcb08dc00682af05621ad63e886948d4318e425f84570cd60484207888b19760c62314c4b7021e02f22e9c3ed093516d61cd888a88430acc2e943df87da17aa129cb41025a0f4c11d843904a6093c09f83df0ea2053c418829319f90f7e09f883b0ea2053c0a5883108321ba2129c12d04a50f4e0968ca484a7094c3a842c38d6e1afa129c3d3090610e41ef41618906107c0388b85145904b61e982bd0566120c21c812d04a6058439d87390e9e16d41274161887210841e982c3058a120c0b045b585322b3c64f89088a7f1eec3db88dd0dd101c603884ae8837016c27e412d887210841e982c3058a120c09681619336120c1498a2d1a06260c56a85a9162e285423084ac825b04b421c848308420f4c20d88f104ae058421286670d6a2ec41a1441b85860b1424c412d8872120c1e9825308420b0c16286a10e161a0433b862904ba06240c380310906014437286670836107c2fc85fd154a04b429f85b48837120c20d8355095a2bdc23087d50d122a74400462987a60b0c162843909061a842108257084a18a451646a1890610e41318ca28c530f4c16284390d42063413187668a0f00a43a7442187a6120c21c862907bf05a428383df04a71804129842087bf0f7c12e4507890617f4283841e87bf30a41ef45078bee141c552462987a60af41598483087218a44918257132518a639c87450e761d3c14c89730c8230342bd8cfa8a130a64392872f12e619042bd8c7287a7120c21c884f11b6194c47a808d0bf218a43138259083e078c28483d3095a23943408d030faa19dc1d083630d4200ba472c4830872236c31486530c4e213c04688f504b2078c2fc841f0a120f4c472407180e212b2478c48304c623c24e6c1170621098e24182628d9f0acc006466f8cde1b3a097c12f0c7d24b64e6892d13ab052431985f70c42188c274863907421ed44bf49cd9702157c2ac856b0f5a117442c49cb9842287a4e3c6210c6626fe29b853515bd26be2b68638935303f417d44ab9322026c255877c933b078c5fb497d8d1232ca4b8c15116bd25b61cd881492cf2054475c39b0c79238e5618b2f0ce2081415782f4906f) (ReplayFast.packedGroup 6 0x14e628182a3077e28440b9876f00321d542bc870885471d8c151875d07de00643aa81730ede115c56186390c6a1b4c29c86230eda1ab42b2875e8da7174422b81730ede140c27286390c6a14e43118381072e11da151c1730ede1d8c28184e506560a8c22b86d30eda14ac4878a11072e11744b486390c420e02151c1730ede00643aa82a30e1320ac3b642a385461d8a281c1730ede1c243b185030e1f15444b145038e121b4c21f84e502e61dbc281875d03a20fbc22b86350c72188408481cf0701140e369876d00321d54295832b0182140a384c76308ce22fc377c3ef0eb91b4e0b9876f003220ac3aa46c7855e2f8a2cfc031031505ce3b1859f11d605cc084893d0e69167e0b980190eaa167c3ae86a10ed21af607c846b0a59167e0b980190eaa167c29687690d4319fc6558c5b056203422cfc1730ba20e1c1c9846b07fe210c2ce41738eda00643aa859f0c7a23ac22b810902e61d740e88945001a075c158869517661fb20b9c0190eaa05cc334c90910d5167e5208a570c760e6439a45758b7a153c14486588a5f0cd436844f385a61d5a26ec4dd0d790fde02d84ff0a0200a42cf43ef86621c521aec31d06b60cfc384851906ba2a6c297433189e600643aa81d107de1db407c834f12be0d243b28cbb11ae1054445840f11660c7419886d10c0e2f741fb825307ae1dc41ad833f0a3a1c241ae8c5687ef00643aa876f0eda0fdc08b857487ef006424d83f700aa01ec65e457590561d62279c3ef0eda03e43b78769082a0c7442b85f7124d03e607c870f0ed10d762a884f509e6216c2eb40f981f213341ae40f987de1db4334877109ca0d3c4af83490a3210542ba863d119e0f5c2ce83930aa2175c2d286570cb203e4252466989ca0fbc3b6834f12be0d243b280190eaa04b45838575882a23ac20786070c1606d44678a110a8614c40d14555943a19121f7c3ef00321d54535855487df00643aa83ef0aab1da44d587348a7711ec16743ef8ede257c1a783490ba20fbc014840f082a22cc3038331103628421f7c4e512be1d940e8833f0d4211744e3827387460e020e8c1d10876257c3b241d183a21dc421e8457073626243b741d18ec610ec3b28715087a0d3c1f38615111e00f41f381d10a3e147408784b7077e119c50841d18c2a1b4a093c0190eaa048c0938879147a14320c0cd1110d904ee31086230d7d0386346821b03021a0c048808d04b9027e45a8c471321020608b86ef061a0c4c16c82d70fde02041f78bd10935023e0ad88a117c9006609d8019011e0b343ab82a5024a1dc200cc76300321db404f876f02761dc40708173011e242438a8255053214ea0b9ca6b0a560cac239846b121e2842070c08f04e61d743b6808f01c2152c38a808f021a2cea070c735011e25d4188875701fa08f438a8117116a10f40e8824f12122fac0708a6b0ce2115c6a5409f813e04ec3b880190ec61cd40b988490ed112ae1fe8a2682e71db42a8861f0c5e05cc25585550a560cac5ec8c708aab13943ae803d0aaa1d9455887148aab10ec19f89bf07460e042448cbe8957016c36386e90782203c48f8348813f04ec47e8770803304ec3b8809f0ede00645bc8768803304ec3b8809f0ede187c3b181730032181c3b78b250ec505ce3b7860f048e091412186d10eae0cd447640198ee200642d5808f05e2094439a81730aca128a0b9c61f10ba27ca00cc771011e09cc02d891f0eca184420083f9011e09ac136817901161b4419a8913188a140400c88f10e29027e3b1813b0ee2027c2ba813f0e2205cc30583ff07fa14b43b2850108720cac149875c82e71dc438886690aea12ac12181730ead12ae04786111376132c2d5850d02be155215fc24516dd05ce3b8862b047a04fc04782510e2a09d439a86dd02821a6415f80e109561a0c29481731a421d72388c39b0e1f18f4459852c8cd3136430e85ab0eca19a43158aa5073618f42a889408aeb15d426c861d10da19a63b2808f05e209443ab82990c82115c1cd84390906217c48184af00e2078406c86a88aeb023c436875704860a641468575147e2af42aac26b04e709d438a409f8ec61da44848555011e21b43ab82430532056c14685750c8615445f8886f09d62af4265826b04e6247c13a809e8aeb090c0478299051a056c239846b142215343088401139e03c45f387148aab04ec3b884d90c3a16ac266876515be0f1229dc86d0ead131e19f8764827715d409d876d0c2e023c16c87630e6a131c3ab82430a761dbc2a4c7ff094514ee14c89e4898f1db439a808f0aaa15243b78625098e18cc3b4855109b614ec436832b027e13f4013870e8a9308f404782d911821c442a48543049e04fc484839f09fa0cac01345558eda185c50883ff0aaa11ac5bb859d082613cc19a88288aab10fc3b786250c6615942aa86690d7d15d604785750eae209c3b7813b0eda0e5c2518734904f0a6460645758ec60e241c387350aea1dbc2398b8b07321da22bac86d12122f7429dc6250c66154429d44a388ba08dc58c86be82771d8c251813a897b14140ed84b88933152c2f8413b811e2dfc50884990ede12f43b48bdd0b0e04ec29d87568277185c04782d90cb611ec349858702763544630875d07f20ff416787648277023c121861717360b64349865b027628ac38a453b90da231409f84571a15))))) (q (q (q (ReplayFast.packedGroup 6 0xa6468c871881d31b1407480b90e5e18f449285830e5600644aa872481d31a6c074863c81db077452640e98d361c6c674873301721cbc074846d1882165c1d680190936084c4d440e98e3633a439984b7093a01fc1d68c4101da181c22a80e9023502e605c8602869b0bec0fe86268173162c2bd8c41036a1c92022c28f11fe02e405d834d00ca011464446d3825625c234dc4690d351b4663987248d8b0e6c39246bd8052161c49446ad8e56251c389469b877a310234bc9a500311a2e1f388a88cfb15ec2c5832c8ceb179c3924669949e0062329cb190dcd19263208bbb18e5189e22b88748c0723ac39245cd867e256a2d4c5f50b33162400c456b842625122acc8190f0226ac3a3450b8736190a251c3ed09450f462d583d707b60f440b785591326194c32681670bee17e431387d50a161a2425d8abe8ab316ac1eb83db07a2120c243868b09a6288455d8d228a7f0c8c1ad45398a8618fa14bc22d052e0c3a297c61b14d632341d844c987da1322296c5990bea12e4237854a8a07055400c44f3978e2c7c307840107fe0edc46544ef80260024008831689cf138418d44c787fe347c46f419189a6064225dc485151112ce19f843b0bee17e44de89528947043c03a445f967a33743ee845f19b112062fe82ce88ef2fe4038868282c713540b18b8288c3274c00c444598ce0062220c7f70031109e4028adc883f022c15143fb87d617d21fac22d00310f66239896e87a70a5c00c438d88c62b821bfc5510ac60d9e1c68018868721cc00c42c38d8a048433941618c9616a42d785ab083e05841a1846108b60b0a1aec985034e07bc1814359853a00621a8c297053a1e92159c89d06450236335808d0ce108063a38c750e2504ae0958862828f2ac43a3412b928a0804084843d1292233418f8367099a04ac1ae8c831586039c25983511452142c0a3886f0ab61a2436f89d0828f051c657412b887a1334159812b06b10d76466894504020844338831f0dce156c43781470cd50d661a8850a85670d7425a416f88fe2baa095c43d07a60dfc26683d90d360d645fb864b0c920acc25784b308860d443018a29025605ba1acc43d099a12041ac84af0966111422183510c0604ac51443d98dc21c842db43d397660f641aec44109650d6607382b109660d440b7433183ca30ca0e8ccd5102d05ce087849a81830cc41ac835d07a607440d7829b01821e3c11e82c709b61eac1cd843d08ae140418e886b02e6105c1fa83d71a220d6c25687bf067a11ec5b543f589ca14fc39d816907df1b74346809082e71eac21e825109ca1ecc1a482530f7e05cc29f84370e7505ce21e817287a70cc431e435f857221e21aec3310c7a100419882c711be1fec0e8435986620cac5e3860b01821402198c63b0afe16444598a18857f314c1fa42a381562f3405641d1803208ec43f873a82e70f5c1ae4153842a2402093c5ab06821ae435b812711d2176403983d10cea0b143d441278aae15a455d8aeb0d7d048e40483d30efd041e30e82be803300643b140f988020ff405040f585020a8a05fc45101ea129200cc0bf00321d5411d80f90ede0d641958b8b02ba093c2968a11027e2a2a07cc0190eaa08ec19880190eaa08ec44080bf0dee02fc1958b1f0822306446f40bf8eba0fbc05f877101f21dbc08381230eda2c140b987590c4a13cc3494123817e1dc4083851901f21dbc00c87550476093c09f86ef08ae231431c87570aa2157c3b4805b11be184428084ef049614ba083c0f90ede1d740e88123163202fc3b881730eb21bbc22b8635118a18e431187570abe159436286bf05a619f43588323020e128c47384c718f1048e3ae83ef02e61d6405f87710eda00643aa823b0eba074412780f90ede048c1df8467142214cc38185bd0e2a1d9408b833f02a60c7459f812682a70d6c1af83cd005601d467c80a8824f00643aa81270cae19644bd847b054a1a5c16789b302a617f41fd412388ae05cc3ac80bf0ee21db400c875504761d740e8824f01f21dbc46286350c721d5c310862305a6216409183970eca11dc30a83fd093e173207cc75d03a202fc3b880190eaa08ec07c845708d60e6c2398a11084e00f4083876d0b7a048c3b28615112e219c6a4412380321d5421b8734820f00643aa823b049e05cc1eb870d095a041c080847b097618543b2843712fe048c0b680d10cc112ee32d8657054a169443c89b30bb605b43e3442788d611cc508839b08ae074428c84270a3a290432b83d713910a8e28984aa817f0a8c3b780190eaa08ec05f84bb0736094c3b283fd08220cac19844bb817e2c7c1acc0190cd21d52198c909049d02fe00c87550476093c05f8908834b041c08087c6817f00643aa813f0eba0a8c3b7823b0e2234443ab86bd02e61d6414c8acf0eda00643aa82530eca0ff43ae81d10c8622ac22b846b08e62e14508871508f61f2c04c8095017e0692151c0190eaa08ec151876911fa15441278989027e115c685832b0ddd0a8e00c87550476187c47e85590ad6093c4c48b5d09ce34d435f41a5834a1b420b9c2a30ed205cc25d42a38e2a1d8c151850309ca05cc3b780190eaa14e43ae81d10662115c1df86351312284431086230ee220ac31c876d07021c0c3b2834906b2184a29cc32b082a0a8c28181730ede00643aa83bf1422136c29c8d510e11) (q (ReplayFast.packedGroup 6 0x1442d2886d029e02a43d887bd04f61eda054c935003221b40a782a5048205a408b83dd0cba11c43f9830f037a204c4188237057202a4033802b0316086c41d841907ca15da1eec83f102a06f409742f980a205a460589390a92189422e86330c6a14d4232897c854f0a9c45e42eb84760fba028c051082e0baa13dc0c10bcd050e5d280e18656093c09f8501167e1604279405180a205a40a1805101c205a413d851105f2176c1aa859f0d9632b213dc9fd07ba01440708219041e061400c827b0f7a1edc2c983fb0a161ec21fdc0c10f6109ee028820f00320f7413d886d06a109ee13d80e1022e07f44d888548793006440f87b3079223da1eec05101c205a442a88910a2222142ff80e307f60f74405868f0aca0cfc048456590aa05a444280e305f2144407083dd040e1a0433b803087bb0be42ec85db0aca0d541ee86cb0b3d0be610d82f887f705a402881438316081c42a888501c6086c3388beb031101460a1805300a20bae0b4889109aa08ec336422d87da14ac2fa405180a2265c00c405185d60fec11680508aef00ec00d88af18d1014613d80e102d215dc2d487ab022e0fec4fe87df0b1206bc4b089b31122022c07182a5099601445f5829718d21e4c15c8067180d16a60b48855056223642d4422d81c205a41f682b712c226cc44889fd01c60a942fb822d0b530abc31a80cd0d2908b6070827b0f6e228c116829710662fd43cf422d87da1edc264822d08ce0efc4d686e285d70fec44884cd05d50fee40881690aee27f441780e10fc60cac45f83fa82ab0db42808c6902aa14163d7841087f722444cb886b0996006409f850106db16042ca8a6285d720340b4857701c21f641f6852b06e200ac0c4818b029607f42d4414380a603840b48143103e20ec2bb87e507da27f441882b71025050e0a180e104f606e43dd811705d61e8c5fa883d10220e6c47584b708da26ac53042eb85d620421a1cbbb1001050e070816906862d140a18c0b06da0fec3d989730f350db62bb87ab0f260a642f387d8828703840a181690d4a27f43db414381c209ec264839b08d2050c4b98bf50f310d0e1b680e112ce15442c2858d068620ca1b6c36d0a0a163400c85850aa203840b4857710e61f7c530846908da28b2282c0e102d223ac4fe850514d623ec2bb87d907da24722bbc33f0a21141607088eb10190db6070836d10110fee2a885850b1a0d0c40c436d91d61bf42bd858b08da3072111c4e50f561ef43dd88dd1aa1088669f801881c305a40708439112217fc21e851106821ae43488090825b062c33589dd0ce10386070889109aa19ac4714051830e002c0eb805081c304b444884d309aa17dc2ff84cb02d221544fe824f17d6199c3468091086e1e54127813f10fe00640708419044220ec62e87ba844308843f28d51102508861108c9b0f55038611181d701c104b644885f713fa04b44b48830825b224426985ff10aa05a44fe862f025a1edc153887f0f3e00641b68c9f105d0db610c8222825b04b44fe862f10aa0a940b48511067a224426985ff110a038c045827b037a00e448a8223053b075c10d896484472b740c585d90bb601b41ce859f0aee1a1433c403982d220bc1118039053a0c3c0fe822d136a061a14ec8b5021a14142198640837b0a7443f8018807318546a48869037a16f444b83f100721b8c1b6833b86520cea111c82f0fbe137c21b88190c2a352443481bd0b7a298411883fb0dc504b64fe88910bee20cc096864d103211ec57a405180a2088a352c58514d614ac1f685eb077a11a42fa88870c0a33da34dc3bf14e109ee13d89ab0e5509ee13d87310a9209ec272873104761b5c448427b81d208ec4fe872b0d361c6413d887f0032327c4e1427b93fa1cac34d87190e360a6413d469b926a1a8c00c8c5d0e35189e30b8160843f13640b04127899a16ac4a5885102de0d0409386b90d6e1a942a985d70bb20f6c10f41cb8b2e0a7411681cb14450dce605864f02be0dca255c29d1796331a1c5cce90e3509ee324872482c31c9434d81610e560cac13d872f0a56189a13dc27b07160064389871b041e1b1449a871917ca063c255814b0aa206ea255c27b0e360e2c00c86c502c21cac38989350e32056c12182cd0d360cac3a484ab18e60e7c1e08bc101e21f82362c7130532151e49a871889570eb4321416182c20e64389416187160064389814d04f61a6c1a7871b01d231cc23586c50c7e15442bd85430a8e1cbc4608be50e661c645da862b09561c9c42384830c9a236c4c5816110e11b1614c8d0882c317f40b0438b8d3609ec38d86c507161caa362c32b0b26287c63b8c7309b60e7c63487fb0d5b1ebc1238610871709ec38d829d09ca27641c5855110da1c6416689df18e60eea1c5c4e50e2627641c5469b8e2609ec38d80e90e3e0eb434d872b0d5a1c64166824302b614241eb86c50032277c63983bb15fe1544620807d0996276427546c58ac6282a356c6ad0d3709ec38d83ad0c9119d650f80188ca3120c3158a448c4f29ac4878c7284f709ec39780e90c07042417d82190e2509ee67487330c061c6417186590b7a09ec39586d114d509ee674873305c619642d2884504860bc4266850d02be09ec328460381d2042438982fb05ee08141558694892707841654455892612da1f4c3e9093503a633a80e9075b) (ReplayFast.packedGroup 6 0x12c439e432188ba2d442b689af0c6611942fb832109d10dc604982a286770cac45f822084e30dac1b8833b172108562a589cc8407119c52341c39222008a0ddcc0d148d06c61298746833b05dc2628b00832f1cfc5c7874681af035c29040e18dc219c42dc89b880471d4c07088331356008a070c7530046265c070883f0ea6065c3df802304760f720cbc02312861a143d340e1902a1d4c01189ab1066265c11d81970fce2e9407041978ea6008c4d588330476093c09f8997032e20f429e8764832f15243a940b5840608540d882b90d0602d413f402380461d4a0bac175032e04f2097c31d1791008e3c68023107e067441e81bb1066070c40a8795025d070e011883f0ee20a6c3ca881483771e34011883f033a20f4535896d0f1a008c41f819d107a161431f823714d6115c3998815184214cc26d8d510fce10f43aa81bb007a2ac4410833f1306256c35f83cf095a121433289188377136c2c284d90052261c28d8951116216ec0d781c2833b1e34011883f033a20cc0a7877106fe2c8a0cec237004620fc0dd87bf14da24f40ce82a50fa229440f087a7122a0a6c2be41bb804620fc1388935041e052c43f89150f4e08e40af8299059a2f94399818f04ea06ec13489070aa2024c5e042718046006441f419d804620fc11b8c2d14da24f415287d114a207843d3891504861a3414d844d0f522f12020c20f02960102011c549125a20cc41e8733033a1efc13a83a708ae118c08b88150e2a09c401143a7833a1efc3998b73118a052c3d381dd86120f4c16f88b4833b20f44968833033a081417a82fb019a2dcc31a813f029617dc1988764833b085c11b84bf08ba24b441987d10ce2252417b81dd01be1e9c07c874d0d7e115c46a85330a6e20541218cbb11161b6465a819d106a140c6a9850c81f311941d3403b8076015407c47a9877a1bba3cac7951a7220fa3cac39918420e6c3b8857b12e632043df4771928e263a3b7c8b70f8e17723b6c1db052d1da608c88f8839304e4360408587a60674124891b04560722022c57d0486185c16f8597051e28e4022808512550d8e1eb843d06c5084e10987fc8ecb1664374476387fa14923afc4e703451d7608b83088eb3000c13a8c1b12291d5e10287ce8eab050411f824e8507185c141453d97d601440b489b30dc20bac4e8853d12a5110613a8359088222d416a8225061506ce184824303651d3631a88ef0c7218843f4824e8327064c2f742218a0608820e8c1d116a233541b487948e6b06640e447238b322f5a390c00511291c5608b8b3b0a9627344ce89228e232bb43384709877e103a37dc495081d138e271819f0a9d1bde2c8869e8b3b090454c8a7289fb15dc16344c78b3a13f200ccc5d00310f761ee801881c3038400c415582aa00621b6c36d0031072e0e58018895712ac00c4045808a006214bc29700310d762638018835f06bc1ae435186a200621fbc1af07ed089e113801881bb037400c46ef95fe0062168c2d100311b5e6348018825f04bc00c46d1993e00621bac1af06e903ce079801884bf06bc12f43c1835e0f02365cbcb00310e0e1c180188007000c00c46c78e9a00621e5c3cb003116862d080188d8306bc68346a59a0a006202cc05900310a9e15380188d472c4400c4691835e336a346cc8500311a16577801887770eec00c468190060062336cc77003116a65ef80188b3b22e400c459793d200622cac6c10031164e5a380188b1f1fec00c458d835e26d20e2c1c5003116263f980188b07288c00c4309861200622c0c723003115f64ef8018839b073400c42df85be00620cdc19b0031065e0cb8018837f06fc00c4225844a0062023c1af008d06860d08018833f067c00c45778b0600622b2c581003114d60d7859c833b067400c4159835e0562119c1af046508d60d78234834f06bc0d344b18b2a006221bc5970031001e0d78006835706bc0d541c983920062204c1af10c90a860d782a087f715f400c43ef8b1e00621edc58d00310eb62c9801885370a6c00c415782ae00620e1c1c3003108ae11580188753014443d86c705622fda1b7c2cd0ff101de03b801886d315c466a813a85f3102450b42a789c6279a14ec3a90de106e60dc87ba843722b400c4199833200620f1c1e303ca21e20bbc0e71a0103d639b84390f021dfc21e877901ea0ff4208831d06561e140a788c281eb1dfc21c878107fa10f43bc8717068e144c29289a101322ba437d84e70436311c0bb826706960da428f80f50829086e21e87790e6e086c268878504f7053c1e2421b88721e043bf843d0ef21cdc1a3836f063a0cac276878482871d143a3873f07fa026c3dc8af104e224fc470412d8c3a0582037c3db0bb601bc25840a98b56014201cc0a912d609ec10d8169048221ec15d89390d4621b40a5813f0282053c00c82eb082e10e421b80530072204c41881430fc900e601c87b10f6e1eac0608a4f0656131c208403982d20974045887b054a01442d28c5d037a00e414e865d08f604b213dc1690152090443d8c0b054e0be441f881510da052c0a7801905d620cc21c843713961f9c26d80e084371a8c38d80a912d61cc410d80a9048221ec15280510b4a352432e8251075a190413c843301de0c3210dc16918161cca054c2f90152062e074873081530be40b4824104ba022c43d8c0b0d46))) (q (q (ReplayFast.packedGroup 6 0xb8e1718022899f146401144c78c2a008a23bc61700450d361a6800081b7036c23b44598876116204ec2470139050e13a8142898710ec4294371800a0dc2226c60b089912f601488b0810b140c042438980b61af21a1c503098d027e13a809e810309d404042638872098a182c001068505d6281817483970e240e540f3849203ca047c305011d101626d840488db136c26743a789ca12f21b6c59906d90dfe13a8906864f144c4d042f38af62542165c61d13d90ac602287b0855f181c37d429d8afe1f5a141c6410bce18fc2bb88fa83d3077c50941d388da008a082c1b5020a33a40114105820a1c6431389430e2d041614d80f9188215dc1b340f988e61bba06fc23711c502e61c484c2816700a426d851b0605018626a850c808b01143bf80b300c204243a289b305620abc34a4045816601840828761004609443a280b903a609f417180450536204c59e8b2f185a118c084894510c61d3431c820501f2037c16540b98e8a082c4a280b38e8a02cc3bf8061136621ac15882af17d61ad2059c7450ec2008c0e98105016602e440940b385c6185c37b854111ce196c67080b281731d8401181d305c6185c030810505e215240dc88e71012276c32d846d0e7a0e5c2c3845d046e12fc35f855d137e0a0c3ec406984161ff2030c2f101720bc403081b9020a0a74268805b0ec2008c28c80690b321d940f486f10a06101c00f406985e21d8401181050a4e01840dc8707053a016c193851900d21cf4454846d0306090c1d34069820a0bc403081b9053a13444584061853a04143b080230e8a0864179879900c207a40a5887f122a21044a48997031a08fc06c81e100d213020f4c1e902ae140c37986a50b8e1b1c39e41e989a2170c351837e80c31d14082829d09a2016c0308239038e21fc19781e880c31d840118519020a016c203874504320a74268818300fa01842d285d90aa2170c378801f0a0604c4463884080c314644ff83030cbe01843bf4527820a0a74268805b0ec2008c20b85270dea29a40af85a50e8a086449d429d853a0bc43b08023020a16e40dc87450aea15244094575820a074c34280ff8432052c17d8a0f030e32ac07f82370ae916e6309868b06910a763a287d9020a016c2dc829d0b7e00a45718c810b3116fe1788c2d037116e63b0802305e2169408f8c4303710a764a2810505e207f410c820b03721664014829d0bdd041608282f10b7206e43a285bf0ec2008c34981d3132e0b8c3bf45bf901a041436982f10b7206e4082880d00022e0440945b9820a27c440641058e8a0bc42dc81b9101a02e410c876104fa053c43582fb020a03fc33f82cb03c22c2a2dcc745101a053c3d688130ee208dc1e2800107b60a6c21e89450212218c3cb86448b1b0004409457383422822141c22d05061602221c3810ae6188c36d86350cd6110c541437d917e0cac1f6852b056e243c27784c30c160df22bac1e10ce10f9e1f380228ad325ac3cf455b926a1d2a2a6c5690bb90afe15f85ea8a7b08a418585378a4607d418345318fde0bfc1f985f487e30fc4635452d88d629aa267c5650dad07a60ab84fe813b02741fe81e888df1bc4291851b03b62f74233852d07e6019423784b683d301f4044419383d2064c4ac44c59536153a25eca61173e20ea1b2c88d0dd1025604a82a286870a641a181d483df08a40f785ef06ca0c1a242c61f1549117e00087e4889b0cac19383ff121e3072222c8eb0b2215fc44443738c0e182c31583728813136400d88b5022605ec2e5860d0c1e0d2c1568bcf0a4614c200dc275189202c42e5801b12ad0ef611d818086fb0efc490433789aa32c218dc32f0889066e0cd854e83f7119c45941eb8a4617b20d5c1ab03f501e6436898e800300042348641000211a453580790b060df40da800080f300040da80791846008a000c0790046000418d832d0b1607aa18dc079004615ec0f5c8eb1845000607481eb00020c6c1c4857b11d60cdc5f6835906fb0a644cc837c802f26641274001822e07ac5f683590af623ac1c483bd00020fb424780750a9617c42df80650106005c0234001914e1dfc0008744877b07ac03c83bd04ea1c521dec57b11d62fb41ac83bd0af623ac3a243bd932e1dfa1d9c57b12a22a6c37c41f18b7e07c218dc3ed085a0dda18cc4cf0ab613aa17cc1fd169d0bb62c68d2a83d70c641de83c3022e03a203cc5d100f20bb417c83db03d611c4236854b143603a408b893717122fba0f5c31b05da12f43bd81ea863701e41cd88fa85f301e447588fb0c790bb617683bd12dd0bb617c82ed11d601e439e42f985da11a431e42ed85f20f6c0a882ec8633004c004801106321dac39e42ed85da154443782f98b16161403c86e308da1bf440642ed87b6162c03c85d10a3222a4345846d1466286c009800900220c6c41c815f148e082c144c14d030d07ae32e85e10c7901e62de80790cba07ac3b4874283d715ec2de80790cae197431f86050a9e0a2447580b983a61ec203cc57b0b7a11c422682270172153c4f086050c1a2e8c31f840900f102e6176861700f311c42de857b089a17c42a581eb00ca01e413b83b301710bb62a684710b7a15ec22685f10a9607ac11388eb0e060e4c32c863f0aea1b04176800f048a0be205cc0b1017111362bd84950c790f7657c8750874f1dfc22f881286ff) (ReplayFast.packedGroup 6 0x17bc2de815f08f6062443884f106a625e20e5c3e7098e16f20e0c00119861d420d5c3e7098e223a0bec4770801028e24b80a303b504a6233881281ef133c2ba40f180a2291a072c75100a21e2a057c2dd05b60192003c1c3099e001a051c5190a81022623b85bc80bf045c16c87ef05ae0fcc03a8449114e12a2007c47705b216e2003c4ef034500160028007023e133c2de800f08921902007c007023e133c2ba82dd0a960b6c032800f05b2017c00484ef0022004c273817d0695017e0008007099e047c2ba82dd05a60b642a582db00ca003c002812915b618fc2bd8898800b001c08f84cf0aea0b742a582db00ca003c16c82d30b7a00041ac82fd06020014252805f07fa2264179827f0f0d017e007873d0af60ecc2f8842900f602bc392400f8b160fac2f84005800e133c08f857506020bf41ac82dd0a960b6c0328233057e16f423d82d905a60a94000838708a2113c24f834900be0014007833902fa0d2c306815d189615643bf884f0116022202fc0a10156005e2a38712800f072c216800705320d6400b80a3141a017c072842d09b21704078800909de00443af40f1814e06bc17940e58c7a00042bd8bef11320024008801304a6144c375405f8146005c535800706b20a640e5839300be152c1198065038205ec2e082d50355017e00b800100be03dc078811d12ba181c2018123012e039202fc055000207ac1ff840300be1fbc09141eb802e072c51281eb081e017a0e0c9991a55017e05181cb085a000402f81c083d7128438241c1824613640d1860d0381017e02f80a3039610b40008347024613640f5860d0606098407288b5015507ae000812317ce03920e0cbe70e49047607b8a1481470474051858b0a36005c693411d802e29ac40683990e8903960b08122814718f400bc0070532072c21680010c76005c239846b043e039405183770bd62b2460e85a50c5628dc32640e5845207aa051c3cd0002072c00b846b043e11cc003845706b20a6405181a705e6307451b84390959028e05181cb002e11ac239842d09c2004c28d82f3026a2cfc18140a3802e11ac003863b06b20a640e5842d064a102c28d82f306ee07bc07281a7026a0c1a00bc1cb085a001c31d83f10002005c170861b08ea0cbc39280a30502048a051c8070b95005e0e58017000210b428983471346267c23a4017800e072c216863b07e2028c26c8161000e0d642e58239002d001e00081cb06ae001c0e083df0396001c1a3811c83830d1c26c8122800f001c26c8513023b0d5c051c1230001001e003864108ae112c138813707be072c1ab842d000205f40e0805700be14f429b8523061e17cc07e811d079a028c292825b096904de270813684e318fc1ab81cb159e10b418385e104e10086185830f116a09e2003c021000e2fb4008858b0c7d00865f68c0d0025001e1d88bed0012072c1f1842d0b1617d41fa864507720ca45678357000e1c9401b802087bf09540b043b18de60d5e0e5800115b61904239863f0af6087c60e825318120954639421f8ec6185439441cb86ae087c368858306b21b2c0e5846b15ae08f462082550302302210fc2bf0ba2087c0a58935132e0ec43cf87850532095428443b1964615444b9898e843f087c3a582bf800214bc2c28029105a146c15f421f82a22e2410f829900f1087e39b8255043d0d5e3a283b106ae20344b9877086af0f6c4068b890efe087c12a874505321dc213fc139034d08ce2168980840f1eec00087bc83eb131c1f3889283bf11ec0458704837f10b41ef40c5818a06fc3de87bb03be21243db8029040e07d430f805b046e117431a845708ca1afc1588b510dae1d94281888b0dd907d6267811f0b7a15d40e1847107ce07d42f5420780b61eec01482b1017204f45a0811e83eb0fb41f983e10692019450c81f50df1079e42487bc83bf154406281bf0f7a1eec0ef87b70b0e15e450c89630f7606fc3de88fd0385077e0df84350f7906fe3dd81bf14d60e643db41bf85621eec000845708e611ac1638a330a660bcc28d80a70c7e04f43db814f037e10b43d58755049e08e448f8b5f0f6611f43da41bf98aa17b40df81e7046504f60148d51057d0316158813d033e08dc06287b7029e13b44d589f10c2e1dc459183c5063a1dd412183bb0aa622bc48f845708fa1eca062c13d046e067c02d835708ae0b1c2bf87490f5610f438681d902020314338820715ba169454a81e503be153c0a5827f03421e3a1abc1b5082a24945ee413d827a067e2a487bc827b06d42da839b081e2ae409e819f0f6e0d5c1cd8b87077621b43c7419f836a111209ec13f029e052c3db8669196a32ec06086ed0eea05e40cf813c88030b8c2ba435d8802163c1ae462785c6008a311c0bf0045185e2a8862d170d13f632084fd0c7d10c6218861581ee129a309c5a50ae9021e3088087051d17be053851d0b7a0d2c1f383488b9f0fec11345c98a3215d22e3c5a5129a047a177c64705dd129e32384a68b8b191c2e744a98c8e12a2011c65f004516f632b80228b73196c01145758cb2008a2a0c65d004511c623880228a3b147401145278b92008a172c2e500450b9e173802285bb0b7401142db85b6008a174c2e90045127e24f80228a3f147c01142d385a6008a16cc2d9004514662e280228a1b16f4011411f823e008a26ac6550045)) (q (ReplayFast.packedGroup 6 0x20c43c2880d02521524417826107da082c39583ed011e132403a846705160efc0c486e28417023c41883f50be2330c1fd83ef06721272094c7850e9608ec395887f0f0a1d2c0478831101a031c17888a30a9220bc13083f504fe115c23389d70252231437184df0641031e3a5808f10621edc0e180c71332035610582fb019a2dca063c26b011e20c42a4882f0e56031c10b8237101a09cc02983250f3e08f431280d514a219c2192c3ed08ee0b8c0be85b90a32143423881d3064a3262139c09b03e909ae04788310a9220bc3ef8237097e117440680c7007a06ac40c843b137e0cfc13940c7811e20c408f80c683871edc3a586e50f09057e23b824305c6070c135808b02be1c2a041c0830e9509fe24d84b707860fcc15781d30dc602bc13f40ff85c615f206fc5b9061e11c42c4408f811e1edc07f80df021225243a540ff8e96023c3db80df000203fc41740df8c5e023c3db805906a620bc196804514ae2ddc31e84730dc61434084874b01be1e1423b82850ae90d4e04787b7065a30b43a5432d811e1edc19680448673074c371432d91d615dc21b81fb0dc508362a285430de903261698574811f1cac064874b011e0a64196408f8e9603244cb878504ea083408987ef061624d4047879e841b0834196c9350f3d032606483590aee0cb2199c469022e1152197c2d30b710cb621b832f0dc5032606489730d96156c3cf40c9901a0cb406486e2865f2b6c406432d8c7a11ac406432983a6003a173c54b1a59061e0c3849a84db12e466185f084c31694028811e817f15042ba84c7017d070e23b82e304d9063e348826a82570b9409540c7831e1e1421080c7099e1e7c1e5857503860b9c1728328831f098426c818f0b7a070c023847106531b8c34b8064864f2cf40e8418f814e146c29985d107960fec3cf854f118a08f442e8625031e0e94143844707010c861e5879e80eb045c03a430788722b62179c2d905df11dc2ba42e988160cd44038c4c85ab136c28186d70d5a163a15ac4cf015e07e2145c01d0b350a261f385b88503119c34d427f8a1a15d213dc4cf0a3a13141a5426384ea07bc089822b0331096e1188310846b24d43a841ef8b960914123870103de006c409421f83f215d4188851f046907e608f857483df172c12282470e02183c396809b10262ba41a4840883330b64188412b83320a32068c86b028a1fd4335845b03b219c202cc14903f2098402c804505e207bc0dc821f05e201140e6810901a2096c31f863d08e611ac196812b0fb61b4c1fe851305e60a2c3c3412b887a04ac28d834c84b706d433e41ef85e227c410f81cd853607ba02cc2f1008a00041cd81b904c227c40e68059043d073602285b507360e1419984151572280c69283b5039a087a0fcc04505e207e4000839b0372096c2da8a5b070a01644f8826080b30a6c0da805884b7096c10fc05d131d07e6674804503f2098c13041c787fa2ba410f8729064e144c0e384e70305098e084826304f60ff437f861d01361b4c17b82a50d0109ee367827182161cda131c0d102161d1a068c10905f6320c4318263056a0342130c10b0e9507e60fc825b80ba1e7a0fcc34f00ba09ec39c41ef81f20d9c56d8577065902ae140821e8143028410a81ef03f20fcc00082910f4a02bc08b878b0156022c47941f9842a152c08b8001003a01d42fa85f107ce16940fc82ef05a2039406e8029106107be08b8c6c8143045c2a583110002061c050805f0f15061e00e80750be2112425484d48143094408b83f301561c8405040dd83de045c00084e5003a03740c384df102607c412a82750a622cec10a41f189ca137c00087e50ea200743c580e50916169440f85eb0bda0ff424a854b01321f2a0c3c34f030d07be0008730837f14c418841898a1a11c424c418780021d4409ac14d0789037600080dd102500ae01588f081bb007400083bf08ce29c428d80a701ba133c0df85750bde153c0f88a9b026a05f40d340dd80021d44000801d077e119c538851b03121ef40df80dd03fa17c41f98731132e1e2c13a87ef139903760a68001030e057c39881ef0df203741a441ef89b207ae4cb878a838309d41bf8214831300040a4c10b0ea104a62f6801d8002154400e85d119860e9c41885a9184a1d4206ec9ab0ee2318c3c540a381a21d2a025c0c50e75007600e855111fa119c2c6401d803a146406e804b0892128c2338724809700742f185df01ba0fb4485401d8396007423382b101ba007422483ed014601d200ec129009600741fd80010aa207040a48cc310e620c20a4c0dd07da17cc0fe8545099e0c0c0af83fb0002330c1448830803b00042a88457003a18e4398401d81ba10b402985e900960fec000812907da0d3c1db8551031205240448047092e11c400e41898ea20c843a5414990e6020e4cb8784808f11dc1748574803b01940418c99003a011a051c1db05b6028a025c12901ba0edc371804b085a2acc523404b80260044004831509de012a094c0dd07da0edc2bc852b1a8213bc0098011062a0daa06ec0dd000217446618129074d03760c4880d03121f6400081891026154422b81eb063e07bc27581510292037421f86370c421fd20f7c55108ae18c20f5c55108ae18c4274418980020edc2a884670382330c3f28a710b5220c42a1814d0396207c21d8873099e) (ReplayFast.packedGroup 6 0xa3417981c50b4a1f8c4088adf15622072146c077006621cc49882ec845308a4188428585ba0b9c057413580ee2edc09a820884ff11dc0bf8255011e0a8212dc51902fd04d61a7813500ed0826019874f038a01dc5c48736838b0dac0bfc27505b211dc45a825b02fe019208ec56d12c504665c0873081db2e241418716818b15dc0f940bb81ce1fb2019c0c50e7603a403b803313e21d3c08486d3050a0a22019c0c50e7603a408e80330e9e0f6c0228b770da218f439c84730212291c286894305ee1cdc15282ee8067031439d8713023a00cc15840a38e1a1cfa019c0e9021201dc35082f705f61cdc1528209043a11dc05180ed01a61ce414d857d04860b7c13f80f9148e0a3c146806509ae0ffc05d80330c86046458181c484e710dc139429581f218fc56d827283b718fc56d8a32818b076c0624289899e07e2141c47702c1031608e807705060ac45c48775018a15442b187bb0c7e18f414f82c70a1a05f2062c87301890a0e08e8077056213f414d877083e714742b9411d823a079e1408750823b04740edc2b101d201dc0a783c5087a21dc5af87c5063a04244a28863122e2d6a08ec07703ce1cea08cc4cb099a133c3084111833e1cea074c07703b604740748299131e343c1ac40f78a3e03da074c1f303b60474074830d0222150424b864081d30474057811903e60c4c0ed80e9023a04640f98b648483214437341f383b604740f9827501d107ce0ed828300ee07cc2678001052a2edc4758ab30e9d07ce14481db050615d40f982410efd07ce00088eb073607cc2a18534848301dc0ed811d051215d41ab829904810d5e08e81db00020a0c03b85e7048214e44b98c0d0a690a0e0ed811d06b20a0a120c241131d0a560008bb710210a2608e81db05fa179c1698077131e1dfc2f38241848221dc3a2422b898e0a22112c03d0f9a06ac3924111861a0c2c08886ba84070fcc0e984d50d2e173c51a41db823a080c0ed82250316046c3c5422583b601dc1128d390e2508960ed8203023a089408d8736844b076c69c807683b7080c08e829503b6062c3c5811708ee0b6413a83110456162411281ef02ff025c1bf817f048a2f9a14ac7370e2609d408b820a83b7080c08e807706ae1c5c14a872f06ce076c1b5c51905e50d9e03b811d05b20a5439782970ee10d5e08e807706ae0ebc08b814f06ce0dac2a084b7001e0dde3c4850d11350dae08b84710b120c3c18883d304ea34aa1b3c77f10220fd40c4435785a60b64563892706721e22101c203171201da1a9cb8100ed0ce616e854b0229080e03b820313561d42190c4cf0a3a15d2101c11d00ee0c840fa8713052a045c3a783f5022a0cb419c8541096e14341014339865a074c523828b0a1a2cac2ba432d877e0f0a08ac11705ba0454057432183ea1d1208ac3f3022a0f9c0c3411b822e09d416c8311061a11dc13582a106ea090c469811b065225da10fc4cf015e087a07dc47101f5082e0cc820b0b11074647584370aee0744190432585021cc2190c88903a60c844ae40238b4a008a08ac11511f10c861cd85b50c510a562af89d51a89047603b811d052a0a043a8800105c727c43a7429580ee047439d82810ea200043a7867f0d420a94158873711d611dc2bb84370b72074c5234281925a01da139c577148d047603b811d03c321240c5411d80ee04740c782b103c206e4000814f03ea1e2c139881f052a000428685190b8e043c3f282810ba50a560be807883eb26ac03b41e1843219fc11b8b0b05f607843e841d18536179a0c7c84900ed04760e88076823711dc0be82e3031e0a5203fc3e703ea0ff43c182e51882119c08e84b700fe046a172c50d03950a2e2868471092a173a13fc2e30b2d07460e887bd029e0ac4475855116450746025871b056215243dd81d1029e28020e8c4570f62119c1df83c7143214340e589ab0eea11dc02380890aea043c23884950b02061a023c527008d04961a4827a81fb133c2f740bf854a184a047c2e50b91020e0848463087a1c3459e8635096a17ec31083cf049e0744221863880ef023c418808316821d2c04788310106118c4c68125011e20c4041872b017e1e1413a80770ad102fe07e8125011e20c43a58549105e020c130899707ea09fc4d98039054a1e7c05f83d30f8215d213fc233056903f6092808f10621d2c2a4882f0106118c3ef843d12d6263459e86350eaa1e7c1fa86210fea0b4c1e9830f01fa073a0e1c10109210496041808f10622d04047883101061d2c3db8c2d024a0d3c10a8819008a1cac23181c308ee026c449847b0c7208dc31a838d073a04ea10ac10908c6258c21c8b2f167a18d425a8621073a198a092c08f1062020c08484630fbe10f44b48b3d0eaa12d431083cf0fe9031e66a86be81071cac092808f1062031c3a5810b0f6e020c13a88a30a9220bc12a82a116760b3410a41258e56023c41880c70e96042c3db808304ea1d743cf8549105e0fd44e682a50249020e041874b018e1e1413f82f1011e20c430f86330a9220bc39588a3077a262422e879f11aa0a5c15289c484ff1b3c3db420b88e2003a021c2e3008504a62408ade818f023c418874b018e04a423b82d90a9220bc105872b04d709d412a82150542025c469420b811e20c43a58549105e031c09482d907ea1cac0c4c275139904a6063874b011e)))) (q (q (ReplayFast.packedGroup 6 0x8b6116803287731b5c0194389871200ca1b6c36d006505560aa8032876f1a140194343868600ca1dac50300650ece27980328763210c01943af8cea00ca1d3cbc700650e7e32480328447088c019439d89ba00ca1ccc3f700650e4e4dd8032871b1d2401942b380b20aca1c3cbbb006503060608032870b141c0194381917e00ca1bfc05911a90dd6464803286e70164330436b897a00ca1b3c40500650d866a8803286b72b3c01942e185c200ca02dc05b00650d662e1803286af134401943538a5200ca1a5cb1f00650cf62d08032805300a40194221844200ca19ac6e900650cae4078032864b1a9401942c180b20b02191ca7900650c7e351803286332b8c0194313997600ca187ccb500650ade15b8032861b0f94019430b873e00ca180c66d00650bfe5e7803285df237c01942ed97ba00ca173c41900650b8e2ca803285bf1e4401942db8b2600ca15ec61b00650ad651f8032855f016446e42a194d600ca14ac05907010a4e2308032852322ec019428f8f9200ca146c57900650a162b28032850315fc019427389fe00ca137c4f5006509ae295803284cf01641914261896200ca119c591006507f627c803283eb13dc01941e7866a00ca0eec4fb006507362808032838f136c01941a58b3200ca0c9c585006506061958032829b00cc014832b0e92243c27941359676162203ec2a70b8a0d2a008c03309b2016c01480b90b42166427d83490dae203c403881b0126229403e8010824f0ffc51d40fd8066016c280827b17b9036e01984cf00b600a42cc811f0eca02e40c98302816f00cc02d850108362f7413d851501f902c6019805b0dae02142b987af016e1842050c03300b61d2426885a1029901de01984cf00b600a405c811f1036001a02fc033005216641fa846f0bd9015e019805b0052133c08f82b50606068c2de8057046208cc4ac8349093e232202cc4e5006701dc02f80331682016203bc0db00ee02c405082b1026a1dfc3a281270ee2000c4094135847601dc43b80a10e89049e050807710921d12050c12700ee028409a87710e750286019805f16820282093c1270162036c220807700be00cc06d8b410ea207743b8414f84ea1ee404d83710f4227d2093c1270eea0a043de813503021e3a09ac0db039a00ca093c0b100be00cc03b80db024e053c3b887ad026a03d43c586d10f12290c0e3878107fa069420785ab10de0f4422b85db0ac2301425641c78066017c03b814f05260f120d2c0db0da21e2403b805f00660ff428981c7081e077c3bc845718120cf45c283d70aee15cc1ad847f090e169418f8426826b07d4093c73703ce017c019807701b6094c09a84cd0302263c368874f0b56214409383d7162a176c2a881a518620eea09ac03300be094c06d80b103ce01dc002874f0e8e0ff4289813512be077c39f8457067a10f41eb819d03b20d8457b876f18f6154a0c0c0330476036c0c0413580be00cc03b81c7026a263a058c0b10e4907c65a08730816300cc1c580db09560c92050c03300b21ef202fc07700be036c05081f11092204c058872483e3017c3a241e18b4a089a050c2b100bf02840fe805f006601643de839b00ee036c3b886170775063e148829680bf017c050c18f03f9017e13381e1022e036c130800107ea0cb405084c907da119c00e8a710be2212c2d280e504ea017a050c0db04ce09841fa81e1022e07c413a8b3b031202844cd41f184ce07f403b877101b609840f08117065a000403b829705220fcc24d846703e20f52133c1e103fa01dc06d83af0ee21d741e985e713561e2a130c83b06b20e6c56d855483c307f40f08076841b08fc3fa420788be1f8a0fec03300ee07f4103873b16f20162104c09304dd081e03b80db040e24b43a8420786b20e6c56d82730c89017e02f89cc83fb0a040f5c74f00021d420efc9a3036b10c4215415186ea0c4206dc07713e2036a0a6c6f5041a099c0fb85c4826b0d1c15e889f11e60dcc0ef40dd868e1f0a06dc35301ba036c0c540dd86a6036c0198059040e045c06e883b025609d4408839b036a2cec25b895f095104ae3a789970f11037608b807700020374409849b096e0fcc157812b0fde09aa095c001023b07ac3a840db806601dc0a8887d06322c8c2fd823f0ade047406d87f4823b10f41e240db8cce11fc22d80da81a7136412a826b059a0a8203cc4c7093e16e2011c5d70892008a037c3d305a60fd413080210aea18240954033850201e4019807701a601bc08e87310ee20f4c4d5878b08ee09d41b781b2823b034c0378750814f133c053851d060503a615282dd05b61484623899480df01e401984ab00f200cc365835915b618fc50e85510c82115c07480770882302414a814f0ee221bc16984cf01ee22d403740d390261c9403b8745006601e4058c441106d01be2ba85b9061e169423d81fd0b1201bc58580d30ecd01ee09a80af06020bfc058807b0be103b613a811c80f301dc07684cf006605440a68b8113e220ec08f80c900f105360768033000a01dc0a8814d164615444b98935131d05361718076823b047c09a817d0541046625286910c4d03b608e8077023201dc08e80ec826b0a1418589b70619047609a803301d201dc1048bb7023a053469c87e5118624343c5827f1075047608e8750841301dc5db820900ee00cc09a803d099a) (q (ReplayFast.packedGroup 6 0xdd444c81fd0a9d01f602b8d310371015e267805b022203ca011c007023a001c008802319da015c095887f00ef24bc39c40498e1e0e32011c0070022133c16981f9004604ac5ba80488047133c02d838d06ae0d4c3e18347074e0ecc30782a6800f004402f805b000e1e2c011807700fa1e944a187bd022e05cc01683b9016e029c1da81f50a0901f6267805b02220564016c261050a29c2011c0070022008c3d2808510761e2c03b87e50ea210f43aa823b049e24e411b86dd0ce61a64359802d06c6099c1bc83a10b3a0382016c939005a05c41af4023800e0044042883b0f16133c3a880770fca008c3de800d017e310a011c085107601dc3f283d70f160f4c11d84cf00b6093c09f80a107a60b4c2cb83ff080e18441c783b907be154401140078022016c03e80db00ee001c0dc817b1a5604fc0fd8273016234dc0c1c5490e7105ee267805b022205642a88261050a2e9c1ca415980b6133c08883b903e60bb40e68221027e1ebc4358709146904461ff8407073a0bfc1c740078052001a06dc01100ce036a06fc85d0f1e0b0c3b940db80fa02140dc8111185a0126024873e810b0cf406d407d899e017c02b807700fa045c042815902e615241b680de82e7074c23384b681bf1e8c03b80de82b31ce431286330aa2037e0fd886d027e02da042c2d307a6037a03ec07d00ae2cf40428d2b028203f458c8b390fe903f64b587a2810b01dc02d82d307a6165c042870f06920ee4665891e810b133c02d82d307a6165c38783b9010a1ebc09f86110472093a042c4cf00b60ee407e8407071d01f602b80770e7e01243a7406b80b60ab455081a280930f5c59e8b1916721a2415986790dbe0d8c017804900d62a4a03bc35706a6029c1ff83a6802302140088077009601f40a440f380b600a405c831480fb0564079805f09b2016c014837d01660d2415681a300fa05ec2f08cc302e50566079818701660d24622807c816700a402d80b909b2017c558809b07fa10bc17f893f03060dd4277815902f202ca0c3c38d08c615444f74077802201dc0a487bc80ef021402d88fd0aa20ee41928b630026103a033c353076a055c00fc7af074d005602a80668023017c042827509b200540f787510226004400f820918921c040bc8bbf00d324d43d2406787e608c40c3401f80be1d440a7881f04ea136411a87a511a6022c489860110fd0046042805f002a1d440f78067029e06cc00887a51076292c00dc23d046e281a00ac08500d201dc622805f022e006c13a820909b2007c47e85670e9e005449a8179177e1e8a03bcc450c3e017c0a784d9071a0d2403b8b7500fa207447e84830aba15c459e8c7c80fb0cd41e0832a80ef016c3a384850b4a2e841c281a280d33114042805f029e00441c6834900b60ee40d98275064a2d0410482df00f9017e03b805f050601a2171c2330502338a153c51d0c462f6a09ec05b023e06941c4813c80d3017c03b8731054e0b8c38d871300d21cbc0148c8106bb0df400342e389b20b643898b7503f21cba153c73100ee136402d82a70aa209841428c41024e217438c42a78e2601dc26c805b07720c941ae836a82c3097c1cc401387fe1ebc1718179076a0a9c009405f80ee13640b0805e803f016c01483e3003e0cd202fc07703e21cc41c5861f0e26017c5ba872f0c6615441b2405f87161c4c02f836b8a921cba04ec4d900b60e340ee809d06910d9602d802907c60d9400fc1dd0b760f0400f435d80b60ee41ed83b50f5e184218ac36b04be0dd203ec4d900b6073418a817502f201f204ec09d05d90c9612388070486073416fc7eb05bd01de03b871704761c4c43f8019020a1c6a03bc0770e610b961cd838d07020b840efc28107290306060877480ef0fec0ef400780b602e408f8077000e0b941a441df8e2e077c4cb871285d3159c41142c398b62b0c0ff8b3d1672194a053c157076a133c02d87c3062e0c940ee82ed0a3a13140534271839a10441428bbc83bf0f6c39781258a921c4a058c05b082a103c176826f07fa0492042c08501621e2c36787bc8163021405840f3974206e2058c0b104e21dd2058c42100950216161811d0f1608ec440808500b607ec1de83510f4a02860508a7105da0ba2050c05b04e60fbc0798701050a092c058408581420212055c0ab12bd028611d887f0ea10216129881f07fa0bfc28980a10fca10f446887a5010a20ec1eb83fd12be104451881de810b016c01480b9034a0f2c0428c8a85870d7416187890817152439b42c384762d0444082c288030c5420642c38c3e016c1fb81e703f6262422e8b2505da11943d78533058509ce139831f05d90d761ae8401027e101647e820d8ae215741064401988a0cd21fdc13f10d61c5a106c24f08ba08321fbcc4503990d765a0805e85d309840e6403385d200ca16ac35d00650afe15f803281070b54019405980b2020a09ec13d00650d961b28032817302e401943f1888a00ca1f7c46d00650fae296803286fb0df401943e5889a00ca083c10700650f8e2378032860b0c14019431b863600ca14ec29d00650f7e3bb8032816702cc0194085810a00ca1edc76500650f563918032879327ec019433b867600ca0bac1750065055e0ab8032878f01641e443c5974a00ca1e1c58f00650eb61d680328437086c0194019803200ca1ddc0590a7d) (ReplayFast.packedGroup 6 0x24e0718740811718140144087931a1c4a035c477048603fc67140298c1a071c67140138826181c209875b0c160ffc3d783b907de098467140118a860c62003c5890186025c07d4005800e0ac40028011000e004c014805b0031019e39f8b850e9d016e3a28055926a1e62014c4d9000e016c1218c63059a0a640434013800e0ac40088007000a004c4098007005203b40354029800e015402f40138022001400380131026001c01480d300d500a6003805f022e09d401481a507ea06fc12a404b848e0f0c0e6404584661a7a002c005008a001c0044045800e00641584005800e00144098007008a016c025805f00ce00a400482da80cf001c02f8357008a012c004806680bf017c3a2406b8e8a2dd4408400980121dfa033c3ed07ea06942fa4015831e005414b4005800e0ac4003877f000a0064003800984760022002c0070efe001c002881280bb05dc15d80d71601001600280070e8a017402fc549102101764cb8055823e00a40d283f50bd9001600382b10026001c3bf823b000a0eb4004c87f0e890016003877f04760014408812300121f6421e819d0e8a05940de864308ae07644b2402f8efe0ef43cc4013800e3292008c0070e490026289805b06ae0d1c3e18358800f001c004801107e20024009802f00ce0154050804a80ab001c008801300be09d40a7800f094a03bc02a821e805f001c004801109b200bc01982bd00ba06e422b809d009630b408480a280bb0024009805d0472183c122824705fe21fc36a405d813a017c004814f069209d4003801109b200bc239839305c6338c1b8840907f20bbc1c8813f054605e40458bbf1226114a017c009005e183c122824707be1002017c0070012136400882e30c79009649a879a802313641ff846b106a0e4c12383df071d0026003802f00ba004426780250026001c04e82bf069206e4049806b08e6025444c80090132338a04ac05b050209ea035c093013a004400382bf004a133c009806b0c1e025406080a18266251204ac643056a08cc671406b81260274008805d0692133c035841300b60bb4137827a812702740088007057e00940dc805d0692133c00983ff08d60e4c1ef809900d60a7c321826f02b901ae02d806a80bb017c003805b0022133c049805d057e0ff417f891f004a004c0dc8099053e02842398899050214742a7827b027209dc04a831681432bf415a82ec81330924125856b0dd9024e1fe846b093e0444445809312b90046003801105ca009404c805f0b6a0e6c13b803b8626103c075803b054502661328006812710bc04c80bc8023004401280070046027402582bf0b7d004602d891f04720044012801310fe01da021c17307e100960038013004a133c021807900b602741a4809304660a0444c83ff08d6104c137806b855a04dc0354093899e001c02d863d16ee024c13d847319c50276009800703020d5c1a982e106ce057412f4079853203240ea853915b630346048997148d010e0038025099e016c48f8043012608cc140889908d6127c03c888b12ba0b7405e4093899e004c003805b0c7a2ddc31f84731132147419081c90a9d017602d835701ba0d4a021c0250026001c02d891f0472133c14c8111019214e4606887f148d00960038025005f07ec1f84025804a004c017802319da21fa017c0ab004a004c02d83fd123e08e443f873711a21ce2012c007000a0bc4009827d0532179c0088023005e1544012887f0bf6180411f823b0f0203d44f9891502a6236c25d85af098100be4b98006804706c439b401180b6144c1fe811105fe0042009c0070126008c02583ad071a0afc02f81b91956010c0e88013021230b443187390e7e0aa4155843d07ae19c442686b10d6e19ec133802f0689010e011804b0086017408587388127001c1d6838d00be008c04982bf013a07440dc80a1185a012a050c7370e76250c39c409d800e0eb41c68093057e008c14d80c5070603e428582c7120a115c23581090e1a1b0a049c0230086001c049821b00ba0302049c7730d9e1e3a03bc73b00ba1ce2021c3b7000d008e00c80068023016c28988250369001e00880070046010c0258067026609440dc807704fa0bec42080d904261d4410b8493122901de0dc80770109019e267805b023e00a40d180b3029a0d22021c023000e00440098043009606e403387510c321e92033c18300ce086417d80cd1189019e312823d00b618cc2a88635049e0dcc1dc84570242222c38e4043899e016c08f8029034a0f6c2dd81a30772020c04e83168027133c02d8243024e184400983ef077209840044023800e004402f827505b2008c08b83110236017c13a81348047004400380230086021400880070046010c16c828900ee015e3a78049926a1e8a021c2d900be053c13a84cf00b6090c093804311a6024c04b81191589008e003801100be098c003801100ce04f402f814f036603f41a4840903061894592860f0025001e00880230092001c02b808580d21d4202bc057025601de5ba807680fb04fc695405780520d72024c023000e004402b8049009606e4109811c8093016c02f84cf0222045c16983210b7203dc176847102c201941df83e88047001c0088023023a01f402480850372159c06f4085899e017c02d811f005202e40d1830306920ff448f8137035e09344d38411093e))) (q (q (ReplayFast.packedGroup 6 0x84002402b800e1f942a4873e804305a401c893313663484049400b800a002c0018019000e0084015827505b20714179874f0fc6169443f82390bfe168c56f881c8057002c00c812b001600840018019032625cc676802b10fe1cda015c005032625cc676863f000e0064012843d10fe093c3a2813f028a2ddc1ec8a470a1a0c2c333831d0cf231e419f8747098e15d417e807a804b265c39f40218016000c141800b00321cbc0c9897319da3454127400b8006002c0108275004a20ec3a78463131a25ac05087a2804b071400240218006009401083270239009600282f10e9e1e240288933136600e43aa80e303ca19ac35382c8804300140018007034a0fd401087e50f161d4421e823b02d201bc3d2887b046e0bac2e682b88043000c231896b0c6a23bc310824f027e00843b98739004700145f580510dc2078c2db402185a60f4c39a80208017002c19387308017000c00584770e261cc4231896b0c6a08dc38c813b07a6056c197839708a201aa005c0030e5e1c4c398871712d601bc38c4003800a001c005802300061f6401582750e8a16c44048c6300aa0062001c0230016000c015401b800a018c2fe8ade80070014003803d156209d4012819700820ebc0018457005a10f42d883d703b21e6c587801a805b00143ed86510f2500960028007007a2ac413a802d0b62051c40e8193088225cc012402d800e1f8c39f8193088225cc0a589f680570014011800b005600b45c78052805700ac3974053825a1c9a016c0070e3d008e652800b03e200140038275007a2ac45a087e50b62207a00fc243051d002e002800b003e1dfc3a2802d007220443cc819312e5007e0058023000e006400f80f500a61cda00fc0050b56014400f873e8047002c00380190256064c150897319da34ac43f813f171a008c39c82ef11a1007e00285ab003d00ae0c9801912e6005a00fc86b07ae345c58a400b800a001c5a087e50f1603943a8843d0b6626cc32582c517621c42003c00b010e01d40038019003e020414c805a803f002c0438079000d002e03a8007003e09d400585d10056006416c82f3001e169403e8057011610cc31e855110c21d12045c2750136027c0fb826880af06043ce8057094901f6086815080af09d41fe8099020e27d2015c00b00ea007c02b802b00821d1202bc007069e060404a805700fa010600285ab02de058c02088610aae1fd203ec0050286194439c4057800a09d403e404d878a0604045400b80ea007c00580070032001c408874500aa0a64026400b84ea001c0c083c5001605740aa80050016001c0c0805700fb0a6459f836e803f001c00f807980120062029c0050b56014a015c019000d007e00f8007003206040ae8b3f082a01e4239889900fa0c2a00fc005000e002c01585ab02de025400285ab03020f2420a8023003e058c02085330fe902561e28181000e022e1d68301012900ae1e4802a810f001c02283810736077c47540758e4a001c00c86c5073d014e1e8820f0bb501361ad8006805b00143a280a90efd00ae40e82530f11007e002847308d603c4604400b8302001c135819307b207745bb808a800f00ac0268007001600dc3c5881304761d4443f83c507020cec01683b9003d00ae0038813000a001c026800b06fa1d4441d85ab01ca09d4104834b077e014c107802b07b9014e1c08a710302021a026c0070e6100de08b82750236082a003c03700ea001c0518005009a014a003c00b0702029c08b827505b2082408d81990612001a053c00b03020e041be83c5014e045c2a4800503021cdc3ff8b1908ba1fd459f80e902d6184c03040a782aa046c095407580ea00da04ac31b0a0901d603a80950147174402f4095878a060403a800b17420cec1fb898902ae115c3d783b080eb0014051809500a7014c408800b09920fb4135899f08f201d204ac00b102213241f6809481472d8c1a54095891e007404a404d80160f9c02680af045500de01b8724812b152c116403780160df41c081810e260d2c22b83bf006e1cba043cb3f038e025201bcb7516e604fc4578b3f04e1002e0058813000a002c01b881f00a6021c3a8834b08ae028c053827508ee02ac41d80ad126a245460d87a4815b09d41e2818101421e94436813f082207341ff802c8157001413f8070814f10e400287510f1626cc49980e301ca078c1a58457132e08dc038867103b220ea051c00508720c1c1e683d1056e20ea050c00505b211dc1e987f880e30604051400b810e002c038800508c626244b5805f0f32096c0be4071878a060423186390aa2073409f8b72801700dc1a780a700161dfc1788123000a05a4028896b08c623bc31a80a110f609742fb85f90872079425d850f0e821074038400b92d6118c1788181078a18e40058551061a15243c4400b800a05a40288639131223bc2a8887b04ba07340f280e3027e002c3a040a78e8a06041e287370476258c2a88881039900de01b83c91025028e13583d4806f021c1e480a304ea229c30e809b02261df449f80370159028e20b834f05e21d145a080a192d6118c31a88ef0bee1dfc002816910f60974287833101c60d0416486ab0d7102761da8322810f1cc4392818108c61c4c043854916e61cbc09f826b052502661658c3b05ae0b643ce84a6812f001416c8275045205fa04ac3c304e1) (ReplayFast.packedGroup 6 0x4242318422805b000400287ab08c62d044b482370c722cf409d86cd079e0e8c0e784ad067e070a011c023005710e421e873f07921d1a014c74f00e210f439f4025800210f43d540238042008c4b489450bf6093c0db896280470084231810910c60bec25a807303ae02ec441402180021cea00cc1e7115e0ee200ac33f09660b02003c0010562001c00a845d16a2005c23280c6802f18d41b48638802b062c0038015021225243894007802e001c39883ad11d5001e0928001000a005c00381b906fa008438f807f0e4e0cfc22e8713058208dc09d83a3097d005e00a8017020a1cc200bc0150c06005402c871f0e2608541e48726802b000438d40118a1a0222007c0010f76064c0ed82a116ee0304163847700661434023830b02fa0a74005c131034d002600081a500060a845bb8477058e00cc0e382d500960a3a003c0010715000e00085d10182076a000c0050006001c005800f022e000404b8027006e001408b82750332025c1948477000e011402182f3005200440f64001800a000c00781170016001c01e8017000217440138015001206ac1f384c708562ee41d5860b0806338c18c854303950056001800b001e045c00b878b00861dfa004c117000e005400c80430011005600287e501ca1d4440f85a502d20052000c007040e07ac00d878b00021e2200dc00502d201442d280150396207c000881c802f0014001800f0016001c00b85d1004e0ba420585d1022e08ec02f824f02e604fc18f827305da22ba00bc117000e005c00d87790e6e2e3401280230f0100960028007007a06ac3bf4023800a1e243bf887f065a05cc2ff8237146a2b7c3708533164d006e00b89970e9e0ce40028007132e1cfc08b803d0e8a06ac19681730e8e291c19f843b051a14344358541002a15d409f814508f605b41488425140a023200bc117002e0b74057858900361e2410183f3004a09b200dc005002e0b742c482a5136604543a74017800a001c08b801700461de43c483f500361694012847b07ce04a43c040258efe0ddc25b401b834a15042f881d308e20fcc1f08a3500360192011c00502d201442d2854103a60f9c238836d00461f8c00a881c8047089c1f983e100ca008c00a801b1839008e361801b838e066a00bc1170e9e06943a28173065a291c28683ef09c6150436a828b11150056002833f08762a3c117825912a60a942fe853b0a81003e001818b024a001c001800b0e26008c00a800f0e5d0056002803d10fe1c7c00b87250bfe05f40d585a515be1c9a007c005000e00843aa8251007a005438f87250e3206ac11e86250e4e0cfc007847b003610940f4837b050d005623b82d90029008e001800b0e2609e401189970e2d008e0028007007a1cbc1fa82d11a561c9438f8717004606ac0b484d312a61c9a010c22500090056047876c8017001400182f10016005401080250b5602a4015820f029624d448a818d0bb617640b3806d0aa200b41aa851719721aa42fb80e7148900b600387e512e61e4a015c005004a16ac003803d05e200643f280e504ea1d743d2862b098619341e3847b13c50096012802b10760c14024402b8002052c04289970f160b340c48c7f0381009600c883b07ea006408b802b0f161d740c487a50c560092015c005007226cc1a889b08043005400580030a9200840a584048043001430f800711fa11744c4846500421f8c11b837f05821b344e2864d067e039c246402191fa154430f811707ea008414a8533005600940c4402b9312115c017830f081d00861fa8297031e0a941f9894f13890056001818b00161524005802b000a001c00a861f11fa18d422e83a5052a26fc38f40158006008400580150057052c10689ea802b005400280070c3e00f422e872711fa26241bf87250c9a11ec61c4025834a0a9416b87ef0c9e0fcc0f04015800609e438b872f077a0fd41688718801700140018007004a1c4c00585ab0e7e10ec19f8bc30056145a005c74f00021d440028015022e001c39f843b067e262422b8cc100161cdc13a845908f612da00ac019002a1d4400285ab000e187c39f843b067e28bc5e1802b8a22095c39b827510a5005600c8751000a001c3a7873f067e10ec08b84170c3e005439c88c519820b02005c8fd0ae22d44005886a804b000c015802d0e8e00943a28ba10ea20ccc1f8402580320092010c0050c3e16ac4e28a4508ba2c643ff8020805b1c9c0158003005a2e840c5402d8e4a00640d487308057000c3a3874f000200963a881a90e890086073866e801705143fa40038016000c01082d908ee009400c85b905e611ec2d2802b04ea00b421e83d716020be42ed402d800e1cfc49a87590f2500ae01080030506009600280210016000c003803d004a09d4015843d005a318c050815f13f100b6002843d07ae00b43a887a510da0504409897b15621abc40f833f17922c341dd818514e900b64b58182804b002c38985490e6100860058003000e00b400c8009004a0f5c0108737171a083c69589310bb90086002801907ae013c21e82f1004221ac0a2866b0cce014c14c80410e71014e56d8387037500960128778808301740c880b5000a013c2a680d0805b002c001800705e200ac21e802d000a1744231854916722c6459e896900ce076439b85f702ee0902016c0050f1603943a885ad0043)) (q (ReplayFast.packedGroup 5 0x4fc31082ef0752104417681c70a1a0a2c2a7801103421dca003c001000a000c0dc837d001207ec005888b0626257c20a840f1572235c38e82ed07f20034003800f040e207c167847b02920042007c14b01a9001e003828d000605d41a184e3021e179424d400d800209dc0074009800607ec1f8800303f6002c00485d10ea2084c4158737001a0efc69b8b63174e291c39c84770aa2007c04182ee801b001400181fb0696222c18988d7004e0d0c38e40098002001400181b906fa00f43a8873f00121cdc1008013001a115c00b400d86260032009c001000a0cfc21d81b9034a00640068457174e23bc22e89bf07462164127400d9116008c090871c80130004002800b000606e41be873f007a1b3c00681ab0e8e002422e80148017000c0fd83f1000200843de8549000a001c00080030f7a07ec01081b906fa00f43d580130eea2ac43d987550046115c00e83bf1312286423b850d0022071c0be80470066153c145800b0399008e002800303f6105420782ed07f214cc167847b0022262424484650fe9004e000800306fa1ef4010825104ee003c00e8005000e00244998019083d003e003888b12be00ea004c8230aba15c447a814510d5000e014800300120014107814b10fe24d40d68915031a08fc34e816712f6065433b803f0196033c38680308013000c0148c2d000a00040018029005a0eb402680250f560f5c587800908ae1c340ec810112c90026000800512be002409787b2800700a40018c810002000c0dc802900e2042417d82f7040a00bc00782a108ae12bc0738694801f001c0028109007a008c3f286951586039c071878b15622d2c40f4009813a004a001c007000200140dc802900461ef415082af0006115c16381c70a66088c1b0843d007a2ac43d98237067e260c35f83cf060e003c00440298052008408489c1000a00ac0108029009a00f439f843d000a042417d821d05ee075c42680350e6e0804580833f198a2ca201ac00502120bec10e82f703ae08ec4358ac306e61a1c0b583370d1e01844b080910b4e10740524029800206e40148021021200ac0c982a107d6115c2398a47038e14cc1b0873f05f60bdc21e8211096a0d341e785a50a1a05bc3f84029800206e401182e70042042401582a10da20fac2398029069a01dc2868a4680571d44011c0230c5e00ac0168005127a040c0ff8b3d16722c6410c80350dce19ec2d681671886167a016c001033d00ae01580230042118c0848963128a175425a4023800200b401181b9087200bc1d383c904d60f92017c007000a10f421c803d0fb62ac407a816905d500b601187d3004600040dc8071005a) (ReplayFast.packedGroup 2 0xc00082b08007000c0fd83f1000a00240058003000e086465582fb05ea036411b86c90ce216b45878d230eae0d5465640078002002400181fb001606e41be8007077e0034103810b14e2143400d878b002205f4034828a801b000400280030372007422b800903f6002c5b1800f042e2dcc69b88ef0c6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h10 h14 h26 h28 h30 h33 h52 h58 h59 h60 h64 h84 h108 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4128,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,Z1184,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨(R u71 Z370 71),(R (R Z1469 u30 30) u157 157),Z2386,Z3382⟩,⟨(R u14 Z762 14),Z1635,(R Z2592 u122 122),Z3920⟩,⟨Z971,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2786,Z4042⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4146,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1205,(R (R Z2193 u59 59) u171 171),(R u57 Z3110 57)⟩,⟨Z545,(R (R Z1551 u78 78) u90 90),Z2421,Z3545⟩,⟨Z811,(R (R (R Z1734 u2 2) u33 33) u42 42),Z2645,(R Z3949 u12 12)⟩,⟨Z1058,(R u37 Z1910 37),Z2804,Z4060⟩⟩,⟨⟨(R u14 Z267 14),(R u57 Z1248 57),(R u37 Z2278 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R (R Z649 u69 69) u78 78),Z1569,(R Z2483 u108 108),Z3666⟩,⟨(R u26 Z866 26),(R (R Z1787 u3 3) u33 33),(R Z2722 u181 181),(R Z3988 u84 84)⟩,⟨Z1106,(R u37 (R u7 Z1973 7) 37),Z2837,Z4080⟩⟩,⟨⟨(R u71 Z331 71),Z1369,(R u14 Z2344 14),Z3317⟩,⟨(R u7 Z720 7),Z1591,(R u121 Z2529 121),Z3821⟩,⟨Z919,(R (R Z1843 u52 52) u164 164),Z2765,Z4007⟩,⟨(R u7 Z1146 7),Z2035,Z2888,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1191,Z2112,(R u121 Z2938 121)⟩,⟨(R Z436 u74 74),Z1475,Z2394,Z3388⟩,⟨(R u14 Z774 14),Z1653,Z2613,Z3928⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1892 101),Z2792,Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4151,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1217,Z2214,(R u57 Z3117 57)⟩,⟨(R (R Z594 u74 74) u108 108),Z1555,Z2434,Z3610⟩,⟨(R u1 Z823 1),Z1751,Z2679,(R Z3953 u12 12)⟩,⟨(R Z1072 u69 69),(R u101 Z1932 101),Z2808,Z4066⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1279 121),(R u101 Z2304 101),Z3226⟩,⟨(R u14 (R u10 Z659 10) 14),Z1577,(R (R Z2487 u108 108) u128 128),Z3691⟩,⟨(R u26 Z873 26),Z1813,(R u101 Z2738 101),(R Z3992 u84 84)⟩,⟨Z1124,(R u101 (R u71 Z1999 71) 101),Z2847,Z4090⟩⟩,⟨⟨(R u7 Z339 7),Z1388,Z2358,Z3321⟩,⟨(R u71 Z733 71),Z1597,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3854⟩,⟨Z926,Z1860,Z2769,Z4011⟩,⟨(R u71 Z1161 71),Z2052,Z2898,(R Z4114 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4136 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1196,(R (R (R Z2167 u74 74) u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),(R Z1497 u125 125),Z2408,Z3430⟩,⟨Z794,(R Z1657 u128 128),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3938⟩,⟨Z1032,(R u101 Z1899 101),Z2796,Z4052⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z4156,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,Z1228,(R Z2220 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z598 u74 74) u108 108),Z1559,(R (R Z2459 u64 64) u176 176),Z3635⟩,⟨(R u65 Z843 65),Z1755,(R (R Z2699 u84 84) u124 124),(R Z3958 u12 12)⟩,⟨Z1077,(R u101 Z1936 101),Z2817,(R Z4070 u42 42)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1341,(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1582,(R u57 Z2497 57),Z3756⟩,⟨(R u26 Z882 26),Z1819,Z2753,(R Z3997 u84 84)⟩,⟨Z1129,Z2025,Z2859,Z4100⟩⟩,⟨⟨(R u7 Z343 7),Z1392,Z2369,Z3325⟩,⟨(R u71 Z742 71),Z1606,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3900 u84 84)⟩,⟨(R Z940 u3 3),(R Z1869 u108 108),Z2773,Z4016⟩,⟨(R u71 Z1169 71),Z2056,(R Z2909 u128 128),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1200,Z2183,(R u121 Z3039 121)⟩,⟨Z526,Z1530,Z2414,Z3500⟩,⟨Z804,(R u101 (R u65 Z1703 65) 101),Z2641,(R Z3944 u12 12)⟩,⟨Z1051,(R u37 Z1906 37),Z2800,(R Z4056 u42 42)⟩⟩,⟨⟨⟨Z185,Z4161,Z185,Z185⟩,Z1235,(R u60 Z2229 60),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z641,Z1564,Z2465,Z3651⟩,⟨(R u65 Z854 65),Z1761,(R u37 Z2708 37),(R Z3983 u84 84)⟩,⟨(R (R Z1097 u30 30) u150 150),(R u101 Z1940 101),Z2832,Z4074⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2332,(R (R Z3259 u125 125) u128 128)⟩,⟨(R u7 Z713 7),Z1586,(R u121 Z2516 121),Z3811⟩,⟨(R (R Z911 u84 84) u90 90),Z1836,Z2758,Z4002⟩,⟨(R u7 Z1139 7),Z2029,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4105 u42 42)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z2380 u78 78),Z3352⟩,⟨(R u71 Z751 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2586,Z3910⟩,⟨Z958,(R u37 Z1876 37),Z2780,Z4038⟩,⟨(R u71 Z1175 71),Z2064,(R u57 Z2924 57),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4129,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1186,(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z386,(R (R Z1470 u30 30) u157 157),Z2388,Z3384⟩,⟨Z768,Z1644,(R Z2593 u122 122),(R Z3922 u42 42)⟩,⟨Z973,(R u101 Z1889 101),Z2788,Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4147,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1206,(R (R Z2194 u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z578,(R (R Z1552 u78 78) u90 90),Z2427,Z3550⟩,⟨(R u1 Z814 1),(R (R (R Z1737 u2 2) u33 33) u42 42),Z2646,(R Z3950 u12 12)⟩,⟨Z1060,(R u37 Z1911 37),Z2805,Z4061⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u121 Z1274 121),(R u37 Z2281 37),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z650 u69 69) u78 78),Z1571,(R (R Z2484 u108 108) u128 128),Z3668⟩,⟨Z868,(R (R Z1788 u3 3) u33 33),(R u101 Z2729 101),(R Z3989 u84 84)⟩,⟨Z1107,(R u37 (R u7 Z1974 7) 37),Z2839,Z4083⟩⟩,⟨⟨(R u71 Z332 71),Z1373,(R u14 Z2345 14),Z3318⟩,⟨(R u7 Z722 7),Z1592,(R u121 Z2532 121),Z3823⟩,⟨Z921,(R (R Z1844 u52 52) u164 164),Z2766,(R Z4008 u42 42)⟩,⟨(R u7 Z1148 7),Z2049,Z2889,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4133 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,Z2148,(R u121 Z2942 121)⟩,⟨Z493,Z1478,Z2401,Z3390⟩,⟨Z778,(R Z1654 u128 128),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3930⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2793,Z4048⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1222,(R Z2217 u108 108),(R u57 Z3118 57)⟩,⟨(R (R Z595 u74 74) u108 108),Z1556,Z2435,Z3612⟩,⟨(R u1 Z825 1),Z1752,Z2685,(R Z3954 u12 12)⟩,⟨(R Z1074 u69 69),(R u101 Z1933 101),Z2811,Z4067⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1280 121),(R u101 Z2307 101),Z3231⟩,⟨(R u14 (R u10 Z663 10) 14),Z1579,Z2488,Z3696⟩,⟨(R u26 Z875 26),Z1814,(R u101 Z2742 101),(R Z3993 u84 84)⟩,⟨Z1126,(R u101 (R u71 Z2000 71) 101),Z2850,Z4092⟩⟩,⟨⟨(R u7 Z340 7),Z1389,Z2361,Z3322⟩,⟨(R u71 Z736 71),Z1598,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3866⟩,⟨Z932,(R Z1865 u108 108),Z2770,Z4012⟩,⟨(R u71 Z1163 71),Z2053,(R Z2906 u128 128),(R Z4115 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4138 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1197,(R (R Z2168 u74 74) u122 122),(R u121 Z3036 121)⟩,⟨Z522,(R Z1498 u125 125),Z2409,Z3445⟩,⟨Z801,(R Z1658 u128 128),Z2625,(R (R Z3940 u12 12) u84 84)⟩,⟨(R Z1046 u5 5),(R u101 Z1901 101),Z2797,Z4053⟩⟩,⟨⟨⟨Z178,Z4157,Z178,Z178⟩,(R Z1229 u84 84),(R Z2221 u108 108),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z599,Z1560,(R (R Z2460 u64 64) u176 176),Z3641⟩,⟨(R u65 Z845 65),Z1756,Z2700,(R Z3959 u12 12)⟩,⟨Z1083,(R u101 Z1937 101),Z2824,Z4071⟩⟩,⟨⟨(R u71 Z319 71),Z1353,(R u101 Z2320 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z705,Z1583,(R u57 Z2499 57),Z3757⟩,⟨(R Z887 u2 2),Z1822,Z2754,(R Z3998 u84 84)⟩,⟨(R u7 Z1132 7),Z2026,Z2863,Z4102⟩⟩,⟨⟨(R u7 Z344 7),Z1393,Z2372,Z3327⟩,⟨(R u71 Z745 71),Z1614,Z2573,Z3902⟩,⟨(R Z943 u3 3),(R Z1870 u108 108),Z2776,Z4034⟩,⟨(R u71 Z1171 71),Z2057,(R Z2910 u128 128),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1201,Z2185,(R u121 Z3040 121)⟩,⟨Z529,Z1535,Z2415,Z3501⟩,⟨(R Z805 u78 78),(R u101 (R u65 Z1704 65) 101),Z2642,(R Z3945 u12 12)⟩,⟨Z1053,(R u37 Z1907 37),Z2801,Z4057⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4163,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u57 (R u26 Z1239 26) 57),(R u60 Z2231 60),Z3204⟩,⟨Z644,Z1565,Z2470,Z3661⟩,⟨(R u65 Z856 65),Z1763,(R u37 Z2710 37),(R Z3984 u84 84)⟩,⟨(R (R Z1098 u30 30) u150 150),Z1958,Z2833,Z4075⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u14 Z2333 14),(R (R Z3260 u125 125) u128 128)⟩,⟨(R u7 Z714 7),Z1588,(R u121 Z2519 121),Z3813⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z1839 u52 52) u164 164),Z2760,Z4004⟩,⟨(R u7 Z1141 7),Z2031,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4106⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1446 u84 84) u90 90) u124 124),Z2382,Z3353⟩,⟨Z754,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2588 u122 122),Z3914⟩,⟨Z961,(R u37 Z1879 37),Z2781,Z4039⟩,⟨Z1177,(R u57 Z2076 57),(R u57 Z2925 57),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1187,(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨(R u65 Z424 65),(R (R Z1471 u30 30) u157 157),Z2389,Z3385⟩,⟨(R u14 Z772 14),Z1646,Z2594,Z3924⟩,⟨Z982,(R u101 Z1890 101),Z2790,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1210,(R (R Z2195 u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z580,Z1553,Z2430,Z3551⟩,⟨(R u1 Z817 1),Z1749,Z2674,(R (R Z3951 u12 12) u42 42)⟩,⟨Z1067,(R u37 Z1913 37),Z2806,Z4063⟩⟩,⟨⟨Z285,(R u121 Z1276 121),(R u37 Z2284 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R u14 (R u10 Z653 10) 14),Z1572,(R Z2485 u128 128),Z3670⟩,⟨(R u26 Z869 26),(R (R Z1791 u3 3) u33 33),(R u101 Z2732 101),(R (R Z3990 u42 42) u84 84)⟩,⟨Z1109,(R u101 (R u71 Z1988 71) 101),Z2841,(R Z4086 u42 42)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1374,(R u14 Z2349 14),Z3319⟩,⟨(R u7 Z723 7),Z1594,Z2541,Z3824⟩,⟨Z922,Z1845,Z2767,Z4009⟩,⟨(R u7 Z1149 7),Z2050,Z2891,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4134 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1194,(R (R Z2164 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨Z512,(R Z1495 u125 125),Z2404,Z3424⟩,⟨Z790,(R Z1655 u128 128),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3932⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1896 101),Z2794,Z4049⟩⟩,⟨⟨⟨Z160,Z4153,Z160,Z160⟩,Z1223,(R Z2218 u108 108),(R u57 Z3123 57)⟩,⟨(R (R Z596 u74 74) u108 108),Z1557,(R (R Z2456 u64 64) u176 176),Z3613⟩,⟨(R Z833 u145 145),Z1753,(R (R Z2697 u84 84) u124 124),(R Z3955 u12 12)⟩,⟨(R Z1075 u69 69),(R u101 Z1934 101),Z2813,Z4068⟩⟩,⟨⟨(R u7 Z315 7),(R Z1282 u90 90),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u10 Z665 10) 14),Z1580,(R u57 Z2490 57),Z3753⟩,⟨Z877,Z1817,(R u101 Z2745 101),(R Z3994 u84 84)⟩,⟨Z1127,Z2011,Z2855,Z4094⟩⟩,⟨⟨(R u7 Z341 7),Z1390,Z2366,Z3323⟩,⟨(R u71 Z739 71),Z1600,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868⟩,⟨Z935,(R Z1866 u108 108),Z2771,Z4013⟩,⟨(R u71 Z1165 71),Z2054,(R Z2907 u128 128),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4139 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1198,(R (R (R Z2169 u74 74) u108 108) u122 122),(R u121 Z3037 121)⟩,⟨Z523,(R Z1499 u125 125),Z2411,Z3446⟩,⟨Z802,(R u101 (R u65 Z1692 65) 101),Z2630,(R Z3941 u12 12)⟩,⟨(R Z1049 u5 5),(R u101 (R Z1904 u69 69) 101),Z2798,Z4054⟩⟩,⟨⟨⟨Z180,Z4158,Z180,Z180⟩,(R Z1231 u84 84),Z2222,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z602 14),Z1562,(R (R Z2461 u64 64) u176 176),Z3644⟩,⟨(R u65 Z849 65),Z1758,(R u37 Z2703 37),(R Z3980 u84 84)⟩,⟨Z1088,(R u101 Z1938 101),Z2829,Z4072⟩⟩,⟨⟨(R u71 Z320 71),Z1355,(R Z2325 u125 125),Z3257⟩,⟨(R u7 Z707 7),Z1584,(R u57 Z2503 57),Z3774⟩,⟨Z897,Z1825,Z2755,Z4000⟩,⟨(R u7 Z1135 7),Z2027,Z2875,Z4103⟩⟩,⟨⟨(R u71 Z364 71),Z1426,(R Z2377 u78 78),Z3328⟩,⟨(R u71 Z746 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2579,Z3906⟩,⟨Z954,(R u37 Z1873 37),Z2777,Z4035⟩,⟨(R u71 Z1172 71),Z2059,(R Z2911 u128 128),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4143,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,Z2188,(R u121 Z3041 121)⟩,⟨Z535,Z1541,Z2418,Z3521⟩,⟨(R Z806 u78 78),Z1712,Z2643,(R Z3947 u12 12)⟩,⟨Z1054,(R u37 Z1908 37),Z2802,Z4058⟩⟩,⟨⟨⟨Z247,Z4164,Z247,Z247⟩,(R u57 (R u26 Z1242 26) 57),(R u60 Z2240 60),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R Z646 u69 69) u78 78),Z1566,Z2476,Z3663⟩,⟨Z859,Z1765,(R u37 Z2712 37),(R Z3986 u84 84)⟩,⟨(R (R Z1102 u30 30) u150 150),(R u37 (R u7 Z1962 7) 37),Z2834,Z4077⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u14 Z2339 14),(R (R Z3261 u125 125) u128 128)⟩,⟨(R u7 Z716 7),Z1589,(R u121 Z2523 121),Z3816⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z1841 u52 52) u164 164),Z2762,Z4005⟩,⟨(R u7 Z1143 7),Z2033,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4107⟩⟩,⟨⟨(R u71 Z368 71),Z1447,Z2383,Z3359⟩,⟨Z758,Z1633,(R Z2589 u122 122),Z3916⟩,⟨(R Z964 u84 84),(R u37 Z1880 37),Z2783,Z4040⟩,⟨Z1182,(R u121 Z2093 121),(R u57 Z2926 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1189,(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨(R u65 Z431 65),(R (R Z1472 u30 30) u157 157),Z2392,Z3386⟩,⟨(R u14 Z773 14),Z1649,Z2606,Z3926⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2791,Z4045⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4149,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1212,Z2207,(R u57 Z3116 57)⟩,⟨(R Z593 u74 74),Z1554,Z2432,Z3609⟩,⟨(R u1 Z821 1),Z1750,Z2676,(R Z3952 u12 12)⟩,⟨(R Z1070 u69 69),(R u37 Z1915 37),Z2807,Z4064⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z1277 121),(R u37 Z2285 37),Z3211⟩,⟨(R u14 Z656 14),Z1574,(R (R Z2486 u108 108) u128 128),Z3689⟩,⟨Z871,Z1799,(R u101 Z2736 101),(R Z3991 u84 84)⟩,⟨Z1112,(R u101 (R u71 Z1997 71) 101),Z2843,Z4088⟩⟩,⟨⟨Z334,Z1377,Z2356,Z3320⟩,⟨(R u7 Z725 7),Z1595,Z2548,Z3825⟩,⟨Z924,Z1848,Z2768,Z4010⟩,⟨(R u71 Z1158 71),Z2051,Z2892,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4135 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1195,(R (R (R Z2166 u74 74) u108 108) u122 122),(R u121 Z2944 121)⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),(R Z1496 u125 125),Z2406,Z3427⟩,⟨Z791,(R Z1656 u128 128),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨Z1023,(R u101 Z1898 101),Z2795,Z4050⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z4154,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,Z1224,(R Z2219 u108 108),Z3158⟩,⟨(R Z597 u108 108),Z1558,(R (R Z2458 u64 64) u176 176),Z3632⟩,⟨(R u65 Z840 65),Z1754,(R (R Z2698 u84 84) u124 124),(R Z3956 u12 12)⟩,⟨Z1076,(R u101 Z1935 101),Z2815,Z4069⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2313 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 (R u10 Z670 10) 14),Z1581,(R u57 Z2493 57),Z3754⟩,⟨(R u26 Z879 26),Z1818,(R Z2748 u125 125),(R Z3995 u84 84)⟩,⟨Z1128,Z2022,Z2856,Z4096⟩⟩,⟨⟨(R u7 Z342 7),Z1391,Z2367,Z3324⟩,⟨(R u71 Z740 71),Z1605,(R (R Z2566 u58 58) u178 178),(R Z3896 u12 12)⟩,⟨(R Z938 u3 3),(R Z1868 u108 108),Z2772,Z4015⟩,⟨(R u71 Z1167 71),Z2055,Z2908,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4140,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1199,Z2170,(R u121 Z3038 121)⟩,⟨Z525,Z1528,Z2412,Z3488⟩,⟨Z803,(R u101 (R u65 Z1698 65) 101),Z2636,(R Z3943 u12 12)⟩,⟨Z1050,Z1905,Z2799,Z4055⟩⟩,⟨⟨⟨Z182,Z4160,Z182,Z182⟩,(R Z1233 u84 84),Z2228,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R Z625 u5 5) u9 9),Z1563,Z2463,Z3645⟩,⟨(R u65 Z851 65),Z1760,(R u37 Z2706 37),(R Z3982 u84 84)⟩,⟨Z1089,(R u101 Z1939 101),Z2830,Z4073⟩⟩,⟨⟨(R u71 Z321 71),Z1358,Z2329,(R (R Z3258 u125 125) u128 128)⟩,⟨(R u7 Z710 7),Z1585,(R Z2511 u33 33),Z3810⟩,⟨Z909,Z1831,Z2757,Z4001⟩,⟨(R u7 Z1137 7),Z2028,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4104⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z2379 u78 78),Z3351⟩,⟨(R u71 Z749 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2583,Z3908⟩,⟨Z956,(R u37 Z1875 37),Z2778,Z4037⟩,⟨(R u71 Z1174 71),Z2060,(R u57 Z2923 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4145,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1203,(R (R Z2191 u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z541,(R (R Z1547 u78 78) u90 90),Z2420,Z3524⟩,⟨(R Z808 u78 78),Z1724,Z2644,(R Z3948 u12 12)⟩,⟨Z1056,(R u37 Z1909 37),Z2803,Z4059⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4167,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u57 (R u26 Z1244 26) 57),Z2276,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R Z647 u69 69) u78 78),Z1568,(R (R Z2482 u108 108) u128 128),Z3665⟩,⟨Z864,Z1773,(R u37 Z2716 37),(R Z3987 u84 84)⟩,⟨Z1104,(R u37 (R u7 Z1971 7) 37),Z2836,Z4078⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2343,(R Z3263 u125 125)⟩,⟨(R u7 Z719 7),Z1590,(R u121 Z2525 121),Z3820⟩,⟨Z917,(R (R Z1842 u52 52) u164 164),Z2764,Z4006⟩,⟨(R u7 Z1145 7),Z2034,Z2886,Z4108⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1468 u30 30) u157 157),Z2385,Z3372⟩,⟨(R u14 Z761 14),Z1634,(R Z2591 u122 122),Z3919⟩,⟨(R Z966 u84 84),(R u37 Z1885 37),Z2784,(R Z4041 u42 42)⟩,⟨Z1183,(R u121 Z2096 121),(R u57 Z2927 57),Z4125⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
