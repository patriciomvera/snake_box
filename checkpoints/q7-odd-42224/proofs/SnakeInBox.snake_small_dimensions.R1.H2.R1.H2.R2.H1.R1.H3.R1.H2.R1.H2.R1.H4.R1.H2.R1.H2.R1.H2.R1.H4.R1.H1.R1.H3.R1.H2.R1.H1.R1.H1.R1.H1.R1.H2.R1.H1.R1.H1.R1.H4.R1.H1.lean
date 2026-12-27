import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2295253 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 16912924796) (lf 548899) (lf 548899)) (lf 8855301943827363070096) (lf 6376087579) (lf 3195149)) (node (node (lf 1677893637) (lf 138552693194836) (lf 1677893637) (lf 1677893637)) (lf 69823216705567) (lf 123710025212121) (lf 3408201)) (node (lf 14966579355) (lf 114912455614661) (lf 139104396091627) (lf 3424633)) (node (lf 1333091880732508196) (lf 132506252353741) (lf 2039929) (lf 126454038577176))) (node (node (node (lf 1122439) (lf 109964048269376) (lf 1122439) (lf 1122439)) (lf 12953510041) (lf 6510321749) (lf 3473689)) (node (node (lf 819742003801809030) (lf 139653412798566) (lf 819742003801809030) (lf 819742003801809030)) (lf 140200551866527) (lf 15705358498) (lf 3391829)) (node (lf 35736342700049) (lf 1695949) (lf 69826572574767) (lf 3408255)) (node (lf 129205167038635) (lf 1531270608053633044) (lf 2072701) (lf 123156577386536))) (node (node (node (lf 112711552868493) (lf 16643981379) (lf 112711552868493) (lf 112711552868493)) (lf 1116998272785121432) (lf 1135030266232520916) (lf 3375401)) (node (lf 3959676955) (lf 12953460897) (lf 136905372803303) (lf 3408225)) (node (lf 3422871587) (lf 6241755149) (lf 62129856946257) (lf 12886007872)) (node (lf 4228243495) (lf 12618104422856248573974) (lf 69826975096895) (lf 15436447846))) (node (node (node (lf 5435957257) (lf 15034081376) (lf 5435957257) (lf 5435957257)) (lf 139100906021045) (lf 140202833862871) (lf 3408193)) (node (lf 1302559) (lf 56630687899719) (lf 13355992209000642732074) (lf 3391851)) (node (lf 56627600613411) (lf 909391) (lf 1085498367919390896) (lf 16912539772)) (node (lf 62125695639569) (lf 136903762043033) (lf 3195139) (lf 16107602032)))) (node (node (node (node (lf 872488965) (lf 109963645616186) (lf 872488965) (lf 872488965)) (lf 12685058213) (lf 14832853147) (lf 3211535)) (node (node (lf 117110136316053) (lf 131955757547606) (lf 117110136316053) (lf 117110136316053)) (lf 106115691405487) (lf 123710025113761) (lf 3539273)) (node (lf 1318945) (lf 128107132035271) (lf 139104396091565) (lf 3539321)) (node (lf 11879653543) (lf 132506252353681) (lf 25233924214) (lf 139648178307096))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 16711606425) (lf 68725718556749) (lf 3277083)) (node (node (lf 18143619768329) (lf 138555109113976) (lf 18143619768329) (lf 18143619768329)) (lf 9371810785588483047582) (lf 23891312676) (lf 3359063)) (node (lf 123705863954585) (lf 1925327) (lf 110620845065368920025317422) (lf 10200743943)) (node (lf 130303739125925) (lf 990910679573102740) (lf 208915598884956) (lf 138549740404776))) (node (node (node (lf 9961593105864873607174) (lf 116561655005256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11585104751532957843482) (lf 53332690034775) (lf 3195179)) (node (lf 12483543195) (lf 680003) (lf 136904835915945) (lf 3514795)) (node (lf 11476983971) (lf 15906513101) (lf 1657386792662171696) (lf 14227767303)) (node (lf 11745452199) (lf 118761685827734) (lf 14093884496544902398014) (lf 17047060606))) (node (node (node (lf 10805715085) (lf 16107823216) (lf 10805715085) (lf 10805715085)) (lf 139101174472877) (lf 140202699579551) (lf 3522881)) (node (lf 6375612447) (lf 127008023060679) (lf 1958123) (lf 3309935)) (node (lf 127004935774371) (lf 1958095) (lf 974931) (lf 11543969816)) (node (lf 106114751783085) (lf 136903762026697) (lf 3293443) (lf 12483739706)))) (node (node (node (node (lf 1409392645) (lf 117660227125306) (lf 1409392645) (lf 1409392645)) (lf 12819292327) (lf 53332555817045) (lf 3326223)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 106115691372703) (lf 8302034753247350751392) (lf 3260747)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 1135039063399415980) (lf 3391869)) (node (lf 58827831894059) (lf 5704933395) (lf 8389615723) (lf 102265856147496))) (node (node (node (lf 40134926082057) (lf 138551351017536) (lf 40134926082057) (lf 40134926082057)) (lf 12148088985) (lf 123709890978005) (lf 3522845)) (node (lf 1261021641035644936) (lf 1441187619047604256) (lf 1612353545167495238) (lf 3359067)) (node (lf 123708011454609) (lf 5436448837) (lf 132507192090799) (lf 1409159)) (node (lf 8707709976289488486540) (lf 990910679573102740) (lf 16980476092) (lf 12483657786))) (node (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (lf 104466222637226) (lf 69825498701855) (lf 3309873)) (node (lf 6241345557) (lf 4899512325) (lf 136904835670185) (lf 3457381)) (node (lf 2751766563) (lf 15906611405) (lf 132507192107241) (lf 15033491552)) (node (lf 16040583343) (lf 119311441764553) (lf 17114710238) (lf 1474627))) (node (node (node (lf 7674638256168252833928) (lf 16913129596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1135012671898681516) (lf 53332690051153) (lf 3227973)) (node (lf 6375596055) (lf 1646665) (lf 7584194667) (lf 3457393)) (node (lf 127005875364007) (lf 62128917192781) (lf 679987) (lf 105563317338136)) (node (lf 132503030833321) (lf 123709622395033) (lf 3449251) (lf 1491023)))) (node (node (node (node (lf 73735) (lf 136351925076026) (lf 73735) (lf 73735)) (lf 12282405033) (lf 6241869909) (lf 3326231)) (node (node (lf 10256524826167014998022) (lf 139653010145376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105015911309487) (lf 1013430876934635680) (lf 3211601)) (node (lf 6509830169) (lf 8560262142083443753096) (lf 62129856929895) (lf 3506557)) (node (lf 96218878664867) (lf 46734814781461) (lf 8523833435) (lf 11274936360))) (node (node (node (lf 110512261243017) (lf 14362001475) (lf 110512261243017) (lf 110512261243017)) (lf 16711491737) (lf 139103322218709) (lf 3227941)) (node (lf 10268893333) (lf 1441187619047604256) (lf 13208400242012120989734) (lf 3277151)) (node (lf 1335331) (lf 6241755205) (lf 140203773485287) (lf 1491079)) (node (lf 3288719399) (lf 52232641372183) (lf 139104060407996) (lf 1695916))) (node (node (node (lf 1140957193) (lf 14228774996) (lf 1140957193) (lf 1140957193)) (lf 104466155389082) (lf 105785658228184424664121374) (lf 3440955)) (node (lf 1279072873855795220) (lf 117111747322053) (lf 1117024664621220008) (lf 3457383)) (node (lf 99517145063587) (lf 1695823) (lf 132507057856721) (lf 16107233392)) (node (lf 62125695688745) (lf 136904298930391) (lf 140203706269886) (lf 14228553812))) (node (node (node (lf 1220629) (lf 123159530176596) (lf 1220629) (lf 1220629)) (lf 69823350956091) (lf 1585320401457348640) (lf 3227975)) (node (lf 12819112095) (lf 1477224663142154308) (lf 7584194637) (lf 3391859)) (node (lf 26940786663461) (lf 62128917192721) (lf 8121147479) (lf 13892780056)) (node (lf 132504104607913) (lf 9150593986187843141784) (lf 3211529) (lf 15033876576))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047142526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959840803) (lf 6107586587) (lf 3244301)) (node (node (lf 5704458261) (lf 139652204838996) (lf 5704458261) (lf 5704458261)) (lf 11732417495893935505438) (lf 123710025212113) (lf 3424585)) (node (lf 12819095703) (lf 119310502125765) (lf 132507057873069) (lf 3449251)) (node (lf 1333088032240467976) (lf 132505178579089) (lf 25233924214) (lf 131951596797976))) (node (node (node (lf 1237127) (lf 13893107776) (lf 1237127) (lf 1237127)) (lf 16711688375) (lf 68725987057741) (lf 3490073)) (node (node (lf 963857191877664902) (lf 136355548954736) (lf 963857191877664902) (lf 963857191877664902)) (lf 140200551833775) (lf 7315431461) (lf 3424597)) (node (lf 53328528744465) (lf 1794253) (lf 69826438324327) (lf 3441023)) (node (lf 102816082649251) (lf 1531274456545656852) (lf 68727732019293) (lf 126455112319016))) (node (node (node (lf 13691388045) (lf 16912449603) (lf 13691388045) (lf 13691388045)) (lf 1531963) (lf 1135030266232520908) (lf 3408169)) (node (lf 3959644179) (lf 869299194305052832) (lf 132506789404873) (lf 3440993)) (node (lf 10699336765825203077155) (lf 7315496973) (lf 62129856946225) (lf 548871)) (node (lf 7449468967) (lf 122610110881991) (lf 69826438225983) (lf 16107536496))) (node (node (node (lf 3288604689) (lf 15435874383) (lf 3288604689) (lf 3288604689)) (lf 139100906021037) (lf 123710025162911) (lf 3440961)) (node (lf 2214846491) (lf 98530627489893313900199942) (lf 16040960235) (lf 3309933)) (node (lf 56628003282983) (lf 1712335) (lf 1085498367650955440) (lf 17046683655)) (node (lf 62126769446929) (lf 123709622493385) (lf 3227907) (lf 16644472952)))) (node (node (node (node (lf 1409359877) (lf 12482895930) (lf 1409359877) (lf 1409359877)) (lf 12685058197) (lf 14967070875) (lf 3244303)) (node (node (lf 12080840853) (lf 136353804124246) (lf 12080840853) (lf 12080840853)) (lf 106115691405471) (lf 123709890961617) (lf 3162443)) (node (lf 2214846489) (lf 114912455614601) (lf 132507057627309) (lf 3187075)) (node (lf 15637749927) (lf 8855378520966094717072) (lf 3080313) (lf 11544100904))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 12953493673) (lf 6241820749) (lf 3391773)) (node (node (lf 18143619751945) (lf 139654620758136) (lf 18143619751945) (lf 18143619751945)) (lf 9371806279240076607646) (lf 195720318058532) (lf 3408215)) (node (lf 123708011454623) (lf 1925339) (lf 110621361578709332567638062) (lf 10201653272)) (node (lf 6936768500368374268044) (lf 120960776315028) (lf 1711436586065690716) (lf 139649252048936))) (node (node (node (lf 1302673) (lf 117661166649416) (lf 1302673) (lf 1302673)) (lf 11585104749883086422042) (lf 69825498701915) (lf 3309867)) (node (lf 14631026843) (lf 1613893) (lf 136905372803273) (lf 3539297)) (node (lf 1368227) (lf 14832738501) (lf 13577312605488510795824) (lf 14228185172)) (node (lf 16040452267) (lf 999917878962077846) (lf 14093884496544365527102) (lf 1491124))) (node (node (node (lf 10805715081) (lf 16643981391) (lf 10805715081) (lf 10805715081)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3547567)) (node (lf 2080595991) (lf 963883583378350214) (lf 16040943787) (lf 3375473)) (node (lf 127005875314855) (lf 1712209) (lf 974899) (lf 12080840728)) (node (lf 132503030849709) (lf 119311307448473) (lf 3326211) (lf 12886392896)))) (node (node (node (node (lf 4630618117) (lf 123157785346106) (lf 4630618117) (lf 4630618117)) (lf 12819292311) (lf 68725987057755) (lf 3211543)) (node (node (lf 17044108140563) (lf 131956428636256) (lf 17044108140563) (lf 17044108140563)) (lf 140200686117047) (lf 1013431976714764448) (lf 3293515)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 1080994218401956012) (lf 3416479)) (node (lf 1342104577880973346) (lf 6107619411) (lf 8389615707) (lf 105564391079976))) (node (node (node (lf 79791760533807327459983364) (lf 139650862661696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16711590057) (lf 139103322218715) (lf 3359011)) (node (lf 1261025489527685128) (lf 175926223028272) (lf 1612353545167495206) (lf 3440987)) (node (lf 864779649745617040) (lf 6241787981) (lf 140203907735783) (lf 1474567)) (node (lf 8707709974640019669132) (lf 1761367) (lf 16980345020) (lf 12886310976))) (node (node (node (lf 1695903) (lf 138551887888456) (lf 1695903) (lf 1695903)) (lf 104466222637210) (lf 69825364451415) (lf 3326257)) (node (lf 6241394709) (lf 5704884293) (lf 1117024664621465768) (lf 3539301)) (node (lf 2751766533) (lf 14832738445) (lf 132507192107217) (lf 15435874311)) (node (lf 8781505959783715651750) (lf 136903762043093) (lf 17114710206) (lf 13423247432))) (node (node (node (lf 1543675923) (lf 17046683727) (lf 1543675923) (lf 1543675923)) (lf 1564735) (lf 53332690051105) (lf 3342661)) (node (lf 6375858207) (lf 44535120453701) (lf 68727060930667) (lf 3482023)) (node (lf 6715398561535624495238) (lf 62128917192777) (lf 1666398940255895602) (lf 10201096216)) (node (lf 106114751766673) (lf 136903761928345) (lf 3514795) (lf 1695926)))) (node (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (lf 12282405017) (lf 8389369947) (lf 3375385)) (node (node (lf 10256777031044682629126) (lf 131956831289446) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105015911309471) (lf 1925351) (lf 3244369)) (node (lf 4362346513) (lf 745549) (lf 69826572574827) (lf 3539325)) (node (lf 102816082665643) (lf 51132995510293) (lf 8523833403) (lf 13892911144))) (node (node (node (lf 756688309946753158) (lf 15033172035) (lf 756688309946753158) (lf 756688309946753158)) (lf 864791196094234776) (lf 139103322218701) (lf 3211559)) (node (lf 10805780617) (lf 175926222913568) (lf 15638257863) (lf 3318163)) (node (lf 2617548835) (lf 7315497029) (lf 140203773485231) (lf 12482723847)) (node (lf 4228259887) (lf 12618104422856248672326) (lf 2089087) (lf 14228488276))) (node (node (node (lf 5435957261) (lf 14362001487) (lf 5435957261) (lf 5435957261)) (lf 106115557187757) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 1279072873855795212) (lf 13691846853) (lf 1925227) (lf 3506535)) (node (lf 99517413499043) (lf 663631) (lf 1085498367919587536) (lf 16643981319)) (node (lf 62126769446959) (lf 123709622509721) (lf 140203706269886) (lf 14362771542))) (node (node (node (lf 1677893651) (lf 126458065109076) (lf 1677893651) (lf 1677893651)) (lf 69823350956079) (lf 12986944728738600452128) (lf 3260743)) (node (lf 14966595743) (lf 1477220814650114056) (lf 68727060930637) (lf 3252619)) (node (lf 22542605918217) (lf 101553310987325458780586000) (lf 8523800679) (lf 116558433779736)) (node (lf 132503030800529) (lf 9150593986187708924056) (lf 3227913) (lf 15436529766))))) (node (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (lf 3959840787) (lf 104576584825608357357961242) (lf 3326221)) (node (node (lf 46730922074117) (lf 123159664394326) (lf 46730922074117) (lf 46730922074117)) (lf 11732696719070832476190) (lf 123710025212065) (lf 3457353)) (node (lf 14966579351) (lf 128106595147973) (lf 139104127639725) (lf 3473785)) (node (lf 1333091880732508168) (lf 132506252353737) (lf 25233924214) (lf 136349643374616))) (node (node (node (lf 1368199) (lf 116561118134336) (lf 1368199) (lf 1368199)) (lf 12282306713) (lf 6510321741) (lf 3522841)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 140200551833759) (lf 23891640388) (lf 3473749)) (node (lf 53330676293657) (lf 1925325) (lf 69826438324271) (lf 3506559)) (node (lf 1053937981860438178) (lf 121510599237781) (lf 1711436586065690716) (lf 131952670539816))) (node (node (node (lf 253969) (lf 17046683715) (lf 253969) (lf 253969)) (lf 11585104751532957909034) (lf 1135030266232471756) (lf 3424553)) (node (lf 6107389979) (lf 565315) (lf 132506789404841) (lf 3473761)) (node (lf 11476967587) (lf 14027432133) (lf 62129856716849) (lf 1695751)) (node (lf 7449600047) (lf 122060287959238) (lf 14093884496544902529118) (lf 16644407416))) (node (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 106115557138605) (lf 140202833862815) (lf 3473729)) (node (lf 2214846487) (lf 98531217785703672605851654) (lf 1941739) (lf 3211631)) (node (lf 10846892702916925472774) (lf 1695943) (lf 1085497268139327664) (lf 17046757502)) (node (lf 11215908654132681310224) (lf 136904298930389) (lf 3252619) (lf 16912908412)))) (node (node (node (node (lf 2483101701) (lf 13893058618) (lf 2483101701) (lf 2483101701)) (lf 12148056213) (lf 122060556427418) (lf 3260687)) (node (node (lf 14228324501) (lf 138552827412566) (lf 14228324501) (lf 14228324501)) (lf 140200686117051) (lf 123709890896033) (lf 3195211)) (node (lf 4362346527) (lf 128107668906183) (lf 139104127393965) (lf 3219847)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 16712007896) (lf 12080971816))) (node (node (node (lf 22541666230281) (lf 131954281152576) (lf 22541666230281) (lf 22541666230281)) (lf 12953493657) (lf 8389369941) (lf 3440925)) (node (node (lf 10330320810210796666888) (lf 139654889193596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1581121) (lf 195720318058532) (lf 3473751)) (node (lf 123705863905425) (lf 128657491869900) (lf 110621361574202983892762670) (lf 11274616839)) (node (lf 8707709976289488486564) (lf 118761551593620) (lf 208915598770268) (lf 1474732))) (node (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 94905178124557991190806554) (lf 69825498701911) (lf 3326251)) (node (lf 119859250970779) (lf 5167980613) (lf 136905372803241) (lf 3391845)) (node (lf 1400995) (lf 15906480325) (lf 1657386792661942320) (lf 14362001415)) (node (lf 12819226791) (lf 122060220711062) (lf 14093884494345342271550) (lf 12483723322))) (node (node (node (lf 11879456905) (lf 16644694136) (lf 11879456905) (lf 11879456905)) (lf 864795044787683500) (lf 9371954918371161129118) (lf 3178821)) (node (lf 4228112411) (lf 1035941177416278150) (lf 1925291) (lf 3408241)) (node (lf 100617059360931) (lf 53331750395977) (lf 1007699) (lf 12215058456)) (node (lf 132503030849705) (lf 136903762026649) (lf 3350935) (lf 1491011)))) (node (node (node (node (lf 4630683653) (lf 126456320278586) (lf 4630683653) (lf 4630683653)) (lf 104465886920854) (lf 6510321755) (lf 3227927)) (node (node (lf 47830433718291) (lf 136354475212896) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117039) (lf 1013431976714698912) (lf 3342667)) (node (lf 2214797329) (lf 8560226109437932765320) (lf 1135039063399170220) (lf 3441021)) (node (lf 1342130966160039970) (lf 5839151123) (lf 8389615675) (lf 11274838056))) (node (node (node (lf 79791760605864921497911300) (lf 1695811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16711590041) (lf 139103053766869) (lf 3424547)) (node (lf 1261025489527668744) (lf 175926223028256) (lf 1612353544697462822) (lf 3211615)) (node (lf 1008911880453079192) (lf 7315529805) (lf 132507192058031) (lf 1474695)) (node (lf 1433647) (lf 52232641470487) (lf 139104060407996) (lf 1409091))) (node (node (node (lf 927837191354318982) (lf 139651399532616) (lf 927837191354318982) (lf 927837191354318982)) (lf 855787295844155546) (lf 69825364418591) (lf 3195187)) (node (lf 1279039888104259596) (lf 5704818693) (lf 1080992019110232232) (lf 3359079)) (node (lf 1315073083908046852) (lf 15906480269) (lf 132507192107185) (lf 15436144742)) (node (lf 1450033) (lf 119311441764505) (lf 17114579134) (lf 1474639))) (node (node (node (lf 1812127763) (lf 17047347326) (lf 1812127763) (lf 1812127763)) (lf 35738356244527) (lf 1585320401457348688) (lf 3162439)) (node (lf 10805829787) (lf 40136939708425) (lf 8389501035) (lf 3539313)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 8523817079) (lf 109961363914776)) (node (lf 132504104607917) (lf 8265118743802991411352) (lf 3547567) (lf 14228570196)))) (node (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (lf 16711606453) (lf 53332555767885) (lf 3408153)) (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (lf 140200551866551) (lf 1892515) (lf 3342673)) (node (lf 6509830161) (lf 876621) (lf 62129856929839) (lf 3359103)) (node (lf 102815948431523) (lf 1531274456545771588) (lf 8255266875) (lf 116559507521576))) (node (node (node (lf 1155085) (lf 15435874371) (lf 1155085) (lf 1155085)) (lf 1116992775226982552) (lf 139103053717709) (lf 3227943)) (node (lf 7969714099905612644488) (lf 12953575601) (lf 16040911015) (lf 3342687)) (node (lf 3422855203) (lf 5167947789) (lf 8855513644349823500462) (lf 12483354682)) (node (lf 7449485359) (lf 12618104422856248672278) (lf 69827243663455) (lf 14362706006))) (node (node (node (lf 2214731785) (lf 14362992726) (lf 2214731785) (lf 2214731785)) (lf 139101174472891) (lf 123710025195735) (lf 3350935)) (node (lf 1279072873453092876) (lf 14228750533) (lf 7449976939) (lf 3539303)) (node (lf 99517413531813) (lf 647239) (lf 1085498367919587504) (lf 16644104312)) (node (lf 35737416572945) (lf 136903762043081) (lf 3162371) (lf 15033860192))) (node (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956063) (lf 1585320401457250336) (lf 3342663)) (node (lf 10671579287) (lf 1477224663142154248) (lf 8389501005) (lf 3375481)) (node (lf 26940786663433) (lf 101553901283135817486237712) (lf 8523800663) (lf 117657945423896)) (node (lf 132504104607889) (lf 1794139) (lf 3326217) (lf 16107618416))))) (node (node (node (node (node (lf 1327238) (lf 12482797626) (lf 1327238) (lf 1327238)) (lf 1378133375235407890) (lf 14967087323) (lf 3162383)) (node (node (lf 5704425477) (lf 126458199326806) (lf 5704425477) (lf 5704425477)) (lf 106115691405495) (lf 123710025179345) (lf 3490121)) (node (lf 14966841503) (lf 110514274869385) (lf 139104396091597) (lf 3506553)) (node (lf 1333091880732491784) (lf 132505178546321) (lf 25233924214) (lf 138548666662936))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (lf 16711606441) (lf 8389402717) (lf 3244315)) (node (node (lf 18143619768341) (lf 139654083887216) (lf 18143619768341) (lf 18143619768341)) (lf 7084410014100092207262) (lf 23891640356) (lf 3539285)) (node (lf 53330676293649) (lf 1794255) (lf 69826438291503) (lf 3539327)) (node (lf 1053944579064422562) (lf 120960776315076) (lf 208915598884972) (lf 136350717116456))) (node (node (node (lf 385041) (lf 13893173320) (lf 385041) (lf 385041)) (lf 11585104751532957909018) (lf 1826911) (lf 3522857)) (node (lf 10404369013426501148690) (lf 581699) (lf 136904835915977) (lf 3490145)) (node (lf 1351843) (lf 14832771277) (lf 1657386792662171728) (lf 1695879)) (node (lf 12819243183) (lf 122060287959190) (lf 14093884496544902529086) (lf 16912842876))) (node (node (node (lf 5436219409) (lf 16107044943) (lf 5436219409) (lf 5436219409)) (lf 139101174472885) (lf 140202699612375) (lf 3506497)) (node (lf 4228128799) (lf 98531217821735768159698950) (lf 15906726059) (lf 3285391)) (node (lf 10847144907794593103878) (lf 1827023) (lf 1007735) (lf 92369177608216)) (node (lf 11216124826914795094032) (lf 123709622493337) (lf 3285391) (lf 17047126142)))) (node (node (node (node (lf 4630585349) (lf 116560715481146) (lf 4630585349) (lf 4630585349)) (lf 103366241058964) (lf 1810525) (lf 3293455)) (node (node (lf 14228553877) (lf 139652339056726) (lf 14228553877) (lf 14228553877)) (lf 106115691372719) (lf 1013431976714764496) (lf 3244363)) (node (lf 35736342749209) (lf 128106595147913) (lf 1135039063399416012) (lf 3375485)) (node (lf 1400875) (lf 6107603027) (lf 8523849851) (lf 12215189544))) (node (node (node (lf 40133852274697) (lf 136352327729216) (lf 40133852274697) (lf 40133852274697)) (lf 16711688373) (lf 8389369933) (lf 3490077)) (node (lf 1261025489527685140) (lf 35738356162593) (lf 1892455) (lf 3490135)) (node (lf 123708011454617) (lf 1679437) (lf 140203907735787) (lf 1409031)) (node (lf 8707655931444491223180) (lf 120960574849172) (lf 16980476124) (lf 1491116))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 105016045559963) (lf 53332690001951) (lf 3178801)) (node (lf 2214813717) (lf 5704851525) (lf 132506789159081) (lf 3424613)) (node (lf 1351717) (lf 13758931085) (lf 1657386792527724592) (lf 15033171975)) (node (lf 16040452263) (lf 123709622509781) (lf 140203773386943) (lf 12886376512))) (node (node (node (lf 14027071633) (lf 16912449615) (lf 14027071633) (lf 14027071633)) (lf 1135012671898730668) (lf 1843297) (lf 3195205)) (node (lf 4228112407) (lf 1035945575865442438) (lf 1941613) (lf 3441009)) (node (lf 127005875298467) (lf 62127843418185) (lf 1007667) (lf 102264782405656)) (node (lf 132504104607919) (lf 136904298930377) (lf 3416479) (lf 13423263816)))) (node (node (node (node (lf 4630814725) (lf 131953878499386) (lf 4630814725) (lf 4630814725)) (lf 12953510069) (lf 68725718605909) (lf 3277079)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 140200686117023) (lf 1013431976446263456) (lf 3178833)) (node (lf 4362346521) (lf 8560262142083443769480) (lf 1957999) (lf 3473789)) (node (lf 1342130966965370923) (lf 1744981) (lf 8523833451) (lf 109962437656616))) (node (node (node (lf 110511187435657) (lf 14227767363) (lf 110511187435657) (lf 110511187435657)) (lf 12953395353) (lf 123709890928845) (lf 3457315)) (node (lf 88520954929301) (lf 1441187619047604256) (lf 13208400242012120989734) (lf 3244383)) (node (lf 1008911880453030032) (lf 5436448781) (lf 140203907735727) (lf 1490951)) (node (lf 3288719403) (lf 47834326425623) (lf 139104060407996) (lf 13423181896))) (node (node (node (lf 1187857) (lf 14227767375) (lf 1187857) (lf 1187857)) (lf 103366643761306) (lf 105784551419033653416149022) (lf 3359035)) (node (lf 10478164982626674442252) (lf 97926090784102505085681668) (lf 1117020816129196200) (lf 3424615)) (node (lf 95119098552483) (lf 8707854109071898083468) (lf 132507192074417) (lf 16107044871)) (node (lf 35737416622121) (lf 123709622509769) (lf 140203706269886) (lf 1695924))) (node (node (node (lf 3422740499) (lf 117661971955796) (lf 3422740499) (lf 3422740499)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3211591)) (node (lf 10805829783) (lf 44535120437257) (lf 8389533805) (lf 3359091)) (node (lf 1384489) (lf 62127843385361) (lf 8121147495) (lf 10201194520)) (node (lf 132503030833297) (lf 9150562459341049888920) (lf 3178761) (lf 14362787926)))) (node (node (node (node (lf 581639) (lf 12885450816) (lf 581639) (lf 581639)) (lf 12953510057) (lf 68725987057749) (lf 3424537)) (node (node (lf 118209782210711) (lf 138553901154406) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866543) (lf 1925283) (lf 3375445)) (node (lf 6510092321) (lf 12175328519692063703106) (lf 69826572574823) (lf 3383707)) (node (lf 129204227498147) (lf 1531274456545771540) (lf 8255135803) (lf 117659019165736))) (node (node (node (lf 1207006482650996740) (lf 16107044931) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1116998272919339160) (lf 1008927827197329612) (lf 3326247)) (node (lf 1269787) (lf 106115557105825) (lf 1071984270166769830) (lf 3375457)) (node (lf 2886000675) (lf 7315628109) (lf 1974385) (lf 12885426183)) (node (lf 4228243499) (lf 12618104419007622332438) (lf 69827243663423) (lf 15033794656))) (node (node (node (lf 3288473609) (lf 15033172047) (lf 3288473609) (lf 3288473609)) (lf 103916399665325) (lf 140202833862875) (lf 3375425)) (node (lf 1279072873855746060) (lf 1630279) (lf 7449960491) (lf 3359083)) (node (lf 1368103) (lf 778319) (lf 8892402629997261095088) (lf 16912449543)) (node (lf 62126769446953) (lf 119311441666201) (lf 3187075) (lf 15436513382))) (node (node (node (lf 5704425491) (lf 136353669906516) (lf 5704425491) (lf 5704425491)) (lf 69823216705583) (lf 1585320401323032608) (lf 3375433)) (node (lf 12819095707) (lf 1477224663142137864) (lf 13429788193594314408012) (lf 3408249)) (node (lf 26940786647049) (lf 101553901350691461298487312) (lf 7986798679) (lf 123155503644696)) (node (lf 8855301943827497320616) (lf 6376104027) (lf 3178765) (lf 16644489336))))))
set_option maxRecDepth 524288 in
private def p2295253 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa461a5834706210a3e148828f00a92986165831094bf11841e249bf87b626fa52ec2a3054a01524dfc461137d296e35486fc917722ec2d64a5986d20d8c2b146a18e021bfc38187130e2a1a8452bc5a90ada0e72388c7110e261bfc2c54a55871a0efa222c023000d110622283230881294e2c78a518aea293e45d85a8949b02441e34a4b8122292622383c6948f0e4c22483ba948b1c542d24a438b1e17222eec70b0bba000a338c6fb0ce1290638087030ddd17ee37d85fa947f25041ce4a3d8a0e16ba4adc95b0e2128ee1ec83c69473235c3204a3791920ad251ac5951467109c2d446958d2a0c7a518c25f041d28be2658a2d87de1632515c0b313b60aea311c6230d921c1c2c34a29886a1032513c4f7139e162a512c0790169288e1b9858b12b325643804a218da2129a50fc41f073d28762b6839e94370b3c2524a198b5626ce4d9839e942f169c327c9190a9d07a60f981e900a907960f2864f009125ae25286d192d61b424b0c9610c45189627b85a68c3f1c0c30f45f58bea1892304c6090091285617084b094270b2c17d4a11898e1632507c0490d2e1c2c3034a0d823e25d2505c583116f22dc2534a098af20e342c48941073d281e46781868c8b1c0c322497592ea162a502c08313d9280e48f847e9403061c15c88cf919e19124ffc373024a0bfc15c88cf0d051b361b9847e8bdf1b342f786ff0b1215a4254896507411a3e347831e8d9b1b3425448ff91fe1a824fec95d0c8527ee04e83c893f30b3c25649f7824a02ba4fac42113dd27ce0ef82ba93e30b3c4ab49ef859e0e8a4f6c11913d700c405a49e98aee2282348c5770b11179e18f85e70d21279e0af84b4834f07240a481a693c700c42c589e3016127962c580af13c71c1c4f0c6c90c45277e05789dd8562276e467861e93b30dcc17e49d7824a248c2d343b188720f941d846a98e3e1aa24eac049050a274e30686e70cb5274627b88bc939f22e42d349cd8a5e14042ad49cb82120ad20f6c1ed00a9272624e8006938f14cc2e841ef83fa07bc02a49c58a0227024e1c38700a92706283832c937f02741e3468b8aea16122efc5df0d160c7a4dec51f089a172a4ddc70d0bc126e60f183790a9d04de2c785a6826b04d40258136936f017c02e82b8936b137425241018202102c23645cd871a0ef22e5c5cd0ace172a4d9c7150d471c0c35148dd91ba083a4d8c19d04a126960cd89a4935f147c2a349ad85d20f324d5c15d011a083a4d4c68d063d269e12f8252934b0a64128462f89de16ba2f9c5f30c5d0a8614f82a100a9268e2b48586934311842ea499f85d21f7a4b3c3ab0fb1175e2eb887485130a244b3499d889a172247dc8fb04a11b3e14f82508be317c436784a89337132c2c6499992fe0b724cbc38507e212624cac295052e0152496c92d0da9264e0ce81ac92a314244a8499184d216ca4c7c34b05b92636135898b82b6083a4c4c5770af21e8c174879e91d323a406f462b8e2618aa4c3c26b0b7314242dc498589de103c2d749838af2161a4c0c48f093203ec099497f869a0d2c2d7497d8a6e01524bdc5330ba525e628485ae8cf71b9c33d497785d20f224a1c587071a250a4bac7010be2198c15d49738cd20aea4b8c42d12df16542d4496d8ada16a2316c6a30e0618b24b5c6f30e2d25a61a7804292cf0a2c02a49658da21bcc3524963804a001a4b0c6c90e3118c62fa863091f315dc47c48b7916e1b324afc6ed12bb1c4c366495b8bde1b0423f495988fe17c4361408f872e023a4abc38d0741255628485b091a3234415c49538be21c042c248f5857219a647a866892a309a42d847598eb2001a4a7c75d000d25364a08588929716144a083a29293103c1d549478e6a001a47cc4a911f21b32398c731000d251621083a28c931c3432449438742250646386fe91d323a4315493f870a12623a0c741000d24f638186ce8e7b1cf4003493b84ce16ca49cc22d04621e4a255c5f10d9e12aa49bc1f90ac524d648986be9267051c10749318202032a497c34b05b524b638f86ea9257012418f86090e1a1a32494c8c90575249e22385d4924b10e41d5492391ca0aea490c479123f199c363c6c90d8d247623c891b8e221c4c360491991c61bb2480c9130dd51c76480871c8daf1c0c36b49178842245608f847892271c7c38e49118dae1c0c391490f8e061c02486c6d50965242e46b86fc921303f40504907889a11e2482c1170575240e27785b092031c7c32f48ff8e26187247ec42d0b511bde37b85728bef012401a86070e1617da47dc19d000d184633e85ed809217b430848f98bde1bfc2c248f7884e11e247ac5890bea1c22479c66111e3047c15a48ef824a0ad2476c431086e0cb2475c8e5056923a6389866091cf049415a85a911cb1984471c7130e2123861c4849491bf045c15a48dd82b6001a46dc11f11a92366064840c91af1c7c36a48d58b12234e15a88d18e02233e38186628c07000c02485e10e1a18222f2c0df01b200fc06186030bc7000c2f285e2919b1bcc36848cb8d4e0ac4464c5f50cd1231e38986a0918b01e410748c380060c7c2f186fb0d1d230613385b0917f16542d345eb800617b42f548bd8b4e22ee2c288b98e2222de38986fe916b01240f3864f8c0e1c2c32748b3859e0e720a2c145000d22c61b8842508fd22be20a844908f1) (q (ReplayFast.packedGroup 6 0x2cee28f857b0b892ce623e85450b952cde27884a6966b02440574b33871e10441cf4b318a3613c42a4428185021722597c5b3165b09ac3e24b2b8afa222a594c0830842036423c80bf088e1032593c9010a912c9624e894e8ab31564590cb210fb12c8e13c88de9643299c3dd4b1f82be024410a4b1d90460cb258dc01b003202c258cc0950bc52bfe57f83c895832b040574b178cbe244c2e54b0b84f609f42f445598ab22c2c57c4b0d82f20aea57ccb0d0fc1177e1be85df0d2d190e57c8642961b25e43d64afb95f60bea585c21d1615281650280830842187456ac8c713dd15662ac8b0d15aa1eb2586c559160b299c2d982670f6515662ac862f8fd208743e645599406077c5868559043a1f6c1c689050cc219944638685160a1f7431783ef0fa60b3c04183a08c5f12641b5862f0a9d2c1648285590fb60e345824b158b3609e44ce490583be2412589c7d706592c3e271853c8ab3077c1d9821d161e198c33286830d0a2c4c3f385af09de2c543ee83d90ab12c5633386c70cca1a140ef81250a92145c2e88447084211e2589c1df04f22bbc3ef8acf0fa600c41cd87dd07b212641b58b11859e0bfa587c2bb0566049413982790fba26843f344d5895e1352586c7cb161716cc584c26b0f5d2c1e3f9832c8737077c092839b05712c163308b03918e2bf2580c6a90c352bfe04f846d07892bf60418421073d2bee3408af992ba12a257bc59b15d50e6e33386c70cc61a0c30f839a95eb26743fb4af3859612a2578c411083a1a52577c59b04f20acc38e8aea94071dac5338768856f280c15b4aed8a3619d24cec57d13392bae2bd851f0b8d2ba62f4867905c92b9e2658acc95cb1a0c3774ae382be060a570c2cf09512b7e13485b895bb112c228892a95b700b409180b495b300c40c345598ab216324e0c7b913821f0a56bc391073d2b564c887ce95a71304568c3d90b192b3e2638acd87ba16324ffc03103be27fa565c65f122629242e44ac98f0212743644ac78c4218dc17d4ac586e224aa001c0030c9606522acc4ef0932124c1b585590a9e229c230888887370494018837313d60bfc1cd847e95870bb424e86ae918b053c4624ac1949611e2533c26b0b65276601889d8935309cc2ea474b905a08bc3f0474786ba1844173471f89821632389c427023e0362386c1db09e624aa385c3890ac91c0e2c786fd0e121bfc48988c911c6290c15a82b30b5203a41ff845700c61bee2f686bc8df300dc1c380708de70d441a683ae8de30a7412846e18b5a169c20d842f0b221a3a36fc40904ad1ace0ce86b28db31d4400346c98e56001a35dc739000d1ace3a580068d631d1c19646af804e001a177c36505dd0bae1b282ea85db0d94176465d8e8e001a173c35d05cd0b961ae82e485c70d7417142e7858e0b9a172c2c705c90b8e16382e28ca71974329464d8cba193231fc65d0c7d186632e86188c0b197430245fd8cba17f218fc6bb063d012635d804880071aec001463d8df618f231cc6fb0c71185637d86148cf31bec33c42078e1a081a33ac70d1351178638685e08cdf1c3433746018e1a1802303c70b0c0d19ae38586748c8f19ac323460f8e06183a341c7030d0515ce38985728c6b1c4c31a46938d921aba343c6c90d0d182e379860a8d0b1bcc37846558de61b6231bc6f30d09138638f84e08c671c7c31941438e3e050a2b9c6f90ae5138636f84e08c6b1b8427044058d661012319c6b108090c7e349831e840f195410341438c66050a307c6350285182e31b81428093183c02446078c0e01222f4c60b0091000e2f4800294b32964533468d86c21a322fbc0190bed059e00e816682cb00740b2409980360262295c3610a550df61ad837c8a530d84294452d86c214b222dc35f08b5115e1af845688b30d7c22c42d7858a0b5a01ac019006900ce00c803285cf007c17342e5803e0b92171c01f05c50dee1ad837a86ff0d6c1bf409b8036026a55fc29d0bb500ee010803a87170d8c1c540a38046028a050c023014105d601281748a7b0da429e4173804a05ca236c36708d911ae1b3846a82030d9c08049098046242255eca1d0b512aee23084928c1b183402449bb800626ec30947018b0e1c0438187150dcf107c2d442838dce0a0a2f0c5e10005067e0cf81ac957316544e74ab78a2e12ca55ac4470bb52ace20f8a9895631c1446684ac8caf1c7c32b4aaf88be1752542c42d15092ab6230838507ae123a0f5c1f703d6015237bc71f0ded1a3618f85290d1a1c343724aab92261bf2554c44707892a9e20385d4954b008c0128214954726cc2d446d58e3e1b542584aa18b2a289a54fc52f0ba52a5e2c78a970d152a7638885a49537138c2e94a998b122a5e45c85aa952b02441e64a93851a094222ac45508a624aa548c39907390bce23a82f307752a3e29c85d2951b145c2a64a8b917216a2544c51f0965274e2c785a887970ba41e546e793a60122306c6e70c192a1e3f48a858e2225ba541c15f0a2e12fa540c575100529fe204825294fb15e43fb4a7b8a16158253cc4c30a66158a53bc1090585243638f890c947f0e3451f8586834306841284a7589ee22ea1ccc399095129ce20788ba94e30e341cf4a6f881e294a536c755000d29ae2c38a69859e1a82533c5630aca0d44271832c94cb101c1e249e98aea27a2531c0910779) (ReplayFast.packedGroup 6 0x10b40314b95972a12a25ebc09105be0f325eac92b021e09f415a4bd383ae09ec159473d8e7a17aa5e8c95d179f0b540a984a8979b107c5294baf975e09125e4c4f50b4d2f1e18f86e295732ae42c54bc5871e0e72292c5250b8d2eee3b1884512552e1e3a7883b12552e060ee8b7d82420aea5a7c8e30c492c4628d85c68d3710a427d85a48bdf0b24162839c8ab32c6c5ba892a80c7018c5a7451991a61a2a126c519096103860f1897280c7018c07087e5176e20c2070c06311020384041878682e32eec05940e18ab2018c4408bc90f0e162c384881b0bea232437e8657174e09340708b6904ee043c5e28bc713d6279405a81d5115a214c04b80eb02fe05f40b8888d0b161c242fa89eb0e0e1b1c34386fd11ae17bc169869b08fa225c588846109291a6e429853f06d60df453c869b113e19e45bdc2e3096905c63b088710aee227c53c838702e20152126c55900c61e1c2c5881b049a2d5638488c9164509362ac806311021e1c5e4875f10de206c2c5853f170e2df444b88ad0e1217d45d387070d0e1bfc46388c916221254230888d12ae0b545b6824c96230dac1c2885300622c42126c6ff12ba231c37e86a910de210c3af85ed0bd218241268b5515c2214c1c28495088e1184446838d16f617325bec7090bea2e9c38386c70dfe231c46486fd024a27dc4f580b500562df40eb8b80970f1bfc46387090bea1d8443885690aea15e42bb8339115a2234400889f0a662e1c4f58125112e2f2e23088e114ba17625c3c8ad0a66223438485f5174e14fc37f88c710de1d7c2e88461112e04945998b8697931e1c5c788a48ad700ac0a98186849b15b42ce859f06721a520e9c187027606120b8c76110e215ac2b385750aee09344568801113e063c52e853702e2074a5e3c7090bea1bf4489857505012f1613b810f05712f0e09282ba978323140c34b81824a2e025dfc02d177b059c0c24b558dfa05445d78b5497772c7c0c24bb980fa024c4f24bb7842e20025d9c4f909e2128c34a85eb072201f41d04baf840a178a507ca0f06f52c86438832c80c7018c5904b8b84d61eea5bcc1df05652dce5c586629407216419640639406156403185b30f9a099e13587b080c7099c0314b65963a141c41642678aea161c38488c904ce16cc5918bb684cf15d42c38709119216cc133826b16461eca08ac02d022a02d2582c5090a1a2be6434832c80c7018c5828af896af15e42e64b29870a1252581c6610ad22c0a582c5af0b6609ac133858b0e12232458287b304d6237c13987c90f861efc28085d508be2702582c58b0e0e1b1c384863104ce2ca441688230a02141c08c8b049653162c38386c70e1218c413581250f861ee42808507160b2ca4196406396e6020c2ba858b0dfa244c2cd8b6116b21c1434286ff118e1c242fa806316360a0430485ed0d7a2c145ab8b6504e609e45db85b509de1f3c5d781d505852c162ba858b0dfa244c2cd8b610e1217d41408b1b16b2018c2f686bd0c121bfc4638b5716ca09e45824b6596ea2d842e485c716ca115c28d838d16f12ebe58d860916ea166c2a785491722146c319867496af162c37e89130aea2d6438485f50502166c5b080630dfe231c5ba8b5696e7162c3828685175e16cc5b987e70b5e2ecc5db4b7396e62ede3e78bb584d21eb25d9c4ef03be153c3ee836b092a117c5d8c7ad0a1a14145894baf8b66099c1358b8f0f652eb622385d09757045c4ba4ba982a2129a088c11101de279239ec1390e792e9e01681210169047608e847e87f70f341e382e907f52bb62a78aed06f218225d2c1df0b0a2e8e3848ba191920aca5cfc181001a061228ec5e10bc6182428e868e973b00c40c14b9b882211e25ccc27911dd2e5e00d801901652e560a7820e97270d6c1b0854c97230ccc19883a2971f045c5b848d183be23442c54b8d8d862e2e487858a97132784383858a970f1c2438388c90d8e2e0c303860d0d2e1ae41be845b08f92e160ec81c1038a060425185489707075c5c0c27505712dfe1ad835f08f92df60928b3316ea181c304860d0bd21a5c35c861716fe0ce45be859d0ce92dfe1c6839101352df65998b7506720df423e845b16f71bdc04a82030bc52de633a8339873e0ce41d040638aea161c38485f5005a02d40328063008e1bfc4638b750dfa2c6c38286850c8e06142a681870a3e04ec5bc8571040a0e840b380170bc218ea5bcc13b16ea166c5aa863b02cd18ce1c780c508322d943194b7796ca115a5abc95d16ad2dd616482c507412d5e58d86090b3615d45ab4b73824a2dc60ef897496df043c13b82b496db075c13a82b296d71ad422b42818b3603a414080ae96d3043c5b3c0f1015d2d961c783ff073d2d5e5998b5696c70e3c208844b0c6526ee4dd809a8503166c078828081d3039c07485c896c30d841af85c496bf0b2437b4b5d8b3611441404b5b82a20e6437b4aed8a9e15241b88aec96b3166c13f85210b8d2d5e5ab8571040608141d082d50bc12d5e5aa8b53966e2d4c2544b5582a2054c2f083910ded2d4e16986748ab315645a7cb4f0f512d463cd832c969f1e342d9826b0f152d3613c85c8969709e457b4b49859e0e822acc55910022d044544b47962a2d1638e82b4968720045a0c21d0fc92cfe4ae8ae0965f18f40b345598ab22cbc3f1497992f21f1259ec5090f89))) (q (ReplayFast.packedGroup 6 0x103c642492f925e0eb266fc4e90a79337646b89e6925b24b42a44cdb81ee028a66cc57b04f6149c2e34c37823e108461b4cd7871a33525f7c4f717dd257e4af84a682b305643984cd581062a8e2168aa299a709841294cd189561c52368c4f70da23342329c6530d29298e2238a6299a313dc2534c37986e11e2667c57b151133364638a7099970b741884cc9824a27aa663c0fd0145064634781910bd124961e78924998b10b45384cc3884e2472660c58f14651a4e170857d089a1a4a65fc3cf08722fe24e2c86d138924fe1f1893e833f140c0cf4cbd943a16925e4c591179132ee27784a498bf317c1d34c7980f231e2640c09d07aa0f22336c41b190117762ee866d05ad32e627b88b98d1622e409b4cb7837611fc23c806701e617a265ac63d0bd132ce0de8cb1837212ca657c533195119ae3358696995b0f441e249c394f2329c4e14cab80be01842a74ca988c21742653c5330ba2041c2e94ca5810628224adc95b0b59328e0f8855c99430f4c1d54a1f8d72116a368c6d1026d25b647188c7083e25b450f4c9f814a028264ec4f717e1326e27b84a4993304940e6c41f08f100ee1f78385062e00ec035806d17da125c2038a5882e714cc4bd84bf093a07340b94ac7958e02ca64bc5c9126a11e264ac3d30141324e27a815111852c9e59385c6992325742524c8f80fa02142f04ae58a9e2b9417f4c8d815a01ec2f14c8b84e60aca644c0790159291e20985ac8d57164c52386ab0b51321e27b82cf083e32164b585ac98c7238c6314c83882632062c985a898ff13ec2d64c5383ba314a355c8e30d5511262278449125531f61f4899a8c9f193c2d64c7b84f609f44954c7985960eba63bc2e10afe12d263ac4f318e91c360ed870d125631d62c885a698e713dc2a44c718a42146c495491d923a16a2637c2b513b602ca48dc91b0b5131b608c88f697cb2f9417f4c37986e1b02635c079158112de28f827b02c62bac48884b6813301cc04c4c6985c20bf2562c57b158928562be851f1429319e191840717f1319609289f298c713dc09b4c618bea02ba62fc2cb094905be0b78214980b0e3c6024c5d86e611f2050c3c901420f12576c50d0b6d028608280a0958b147c25845458a8a2b142cb85c68ddf198c36186ef0e460ae42e5899d0226049c290851b0b3224ac5768ac5067e11d262dc089075531660f182ba989f165c6274c57871a0eea62ac27b03b60ae2494c9290d9501de03b809898a7049c15d41939752064a628c51f15d6172c2cb8adc989f16644954ba197421c9a626c4350755312e2cc85c4958b0de45624c498a12311e13585b0988b15fc50a4c438ba2174c223827308fa310648f82b8987f10d42d94c3d87d2284261dc3510b6530e64ae8a1a986f231c1cf4c35824a0ae2619c40f0b651ab635586ad12ba18dc32a84a905f605ec25a469389621b6c36b86930e460eec2b68be698630e341cf83bb118e1aaa4b2c4a512ca0e72617c505065923fe08b839f11fe02ba616c7090bea27b2580c3bd160202ba615cb01077d30a621c85b2984f13a42e946c58c6e1b12612c1df15b1308e60a82ba925f24bc1d54c2192fe0b6a60fc8cf0309281e50382ba983b23244774c1b802200fa60cc7e90b2a200260bc1130569305634286649367020c21689b312e1304e47285a698230f4c1e24c0f839a073c2e94c0d8ad20e341c884b50bc207ee33b82e2834b07240a481a483db07ec0f64c0b8b1a130426582ec94bf0f6452f4c0997d6187c3318904980f04140514c0597661292601c0d901be03b401f86010c11300610e880097ff0b8c5fec6790d1d184625984b102c61842560c9e10d8e2b02308c61105c52fee07b80a097f30b6c1d34bf78862117c249466f8056020405a439587260e544614603812e025430145f985ae19bc2fc4a7b83ee0e0c53d4bf5811228c25f9c29d153d2fc649185ac8a7714ec2e94bef826e246648c854897cf15f422685c4970f169c48c854696b713dc5c34399883e16a438a893d0d461c3c16789ef14362f9c1ce84fd09ea15c42b4839107321a545ad81530bd52fb61c283ef09312fae0418be9822e27aa5f3c38f082e1cf639e85a897cb18dc35240c18182042c06c4bdf8d061c525ecc57b0a9205e42594bcb8fa6131c3ef48e7883e239a5c3c59513af077c4eb497d885a294a39ec7150d460e72395c85f170d017602e873b101e018c3b7858b0dfe231c395856d12fa168c1cf86a1002a202c40385930b220cec34a807d0e7925f602e8063101e215e2c586ff11c610b42d6472b80ba203c2c586ff11c623f403145318a62158202ec05d17b21f62326c4f512550176031885700ba092610b876c81c70394078847880bb1dec3b885950b161bfc47185a90852105c20f85a70e12191c46486fd0d52195c550878309ea2db43bb87730d2a193402e827717be0ad4101819501c6092202ec7770ee619d435a877f16da1ca4495805703ba0aec159805d04e609e40c2878908b2057c3b687790e5608540488b570efa2f2c04f897c97bf09dc5ef82b490af2f6442b8be3842e1fd242bcbd900c620942c5870911922dbc5c08b6d0b2a1bfc47185a70b521d2442b833f106e13d420d892a97c3070c0de81808ae7080c2b94bdf81c6091a5eec1bd0d192f662c586ff11c6018c2ca8bd90b512f6e29785d097b3) (q (ReplayFast.packedGroup 6 0x28ca029c053185d23b602988ec9387014c4e141ed80a607b20f4c05303d10cb6029832c851f014c1474a5d80a62972150c05305412656029899483d7014c0f541ef80a607ba144c05305110156029805498432a940034c1f886a10f46814c1598420e9a5a2c49d0d75272e2bd8cf2925331e417f490385d200ea43ac49d0db121c624d8d0282030404129433388f20ccc23e486d8c2a026a430c8a90f8a16e44514445893a0f44222897690bb234c2c54823824a2d144de47038e060ae2406c2630b6d1fce27c8adc8faf003c2fb40538fae014c10c87f28f73098c2d8479b84c616ca3bcc63d1615175e0938c58823b0de408e4491920615221b4c90907990d9e2ca89d086cb13dc559405380a61e6a1acc2e107750ca613989ca864f13dc69540538fe60d643bc882303be354c436836706d2014c2ba88750bb609cc1598663121e0ca2029c7d706b21de441181df00a6354c436836706d2161438488c90f720acc13989a7101a09e42eb432189f610bc2d640cd8b0a318c37f4053864e014c066836510c20c821b2cd5310da0c841b383691172351c43a43299aa6162c43643218fe60c843bc8822864321c44948329064e0c84139885d10ea09e4682849106520c9c190827906ca341255fccb502cd24a66a9886d06b221a60ef8ba30b15124624887b890cb04940ef892918b9218627b835890bb0d9c1b485da90b3103c4e94847871a113461b41a98352083a41ac61d118e27c23bcc2170fad1d1628f81df17dd1c0e60a854c86b3354c1ac465d81220f021b1c15f183d0d661ac8d4d10d20d8c1b4855a8c9b047c4b9436584c21f5a1acc35906ca1ee2248c9b10cb90d963eb887104d635342d843598fae1fcc43683651ab2350c1ac82190f350d666a785850e121bfc46488e30b52211c43a8359085a21621acc5850e1223245e98d4f117a1bfc47185a9067e103c43088350e8a0d6424881dd0e0609f4336864c8e071bfc47185a9067e1bf448988350e8a0d642e485c70e06137422a44918b0a1c24464836306ce0aec084849107ce35243bc48479a9a21a41b1836706d215842ec81d519150d964368d5910d20d9c1b48d5d10ea2afc3cd87f31a9e176c139836511b50e6638488c911e10d9641a874506b215dc2bc886510ba130c423858b07321c2442c88c906ca0ad40928778957f21a443a84c510ca15dc2c486ff11c61fcc1b38369157e28d44064d5d9ab23534434836306d2158443685750b0a1bfc4718709119207543dc81f10f3615d441a874506b225cc5e98127022627f26adc42714a50d961b2836707aa0f12545ca8b0b153566411886906c635341b4856103ea1ee26a6c7b91aa621b443484ef064e2c146748d4d1a8715d46a14ab1859e2ac42c44d578aee282a6aac14b02e9354e3eb821d0fe5354613c82b49a9f0c9c194836706420da42ca858f1a0a2afc43a4d4d917a163c6a14d4b8e2a243c3454d49822e25ca6a3cabf0fe5273e4e786909a8b05341284d4386d20d9c2e888749a830fbc1ec82ea9a7f03bc05740a981520612256c15305aa12b269ec8c9186934ee05c816e9a7315f43ed4aa991ae244c5628b3b05be2aa2597cb2f161534de28f8bee9a6b228c27b88a89a670c6418984c705dd34c63f081df0f1934be3d081df112530be2868c2e9a5b1f8457587de95eb2bd43fc44ad89ee12b261dcc3b0b6134ae2b385a69a5310d421e8b0695af01f456b4d2783c2076456e4d178b16345c37f48b7916e162a692c3450751145628a84b09a47158c1a4855c9a4314bc2ec4d1f880e174268ec5c9038a171268dc0310fdd34261e98c9518fa342268cc40f149d345e46388e31979345627382509a2701cc0594d1180e6026a687c60d0c2e026a686c4fd084616b24fec58f179204dc2d484fd082624aa4fcc9fd13f1342e2c684cb09820bb43f28235043a0282369c6a70da60e8446284a89a131c7c1764ce98a16140c5904c0d886a16ba5ffc5090f9115161ad8544947f0b2460648ff810623fa28ac2c717fd14462bc8a3e85e7107c2c785a90e1e244c5f386a9071a15f422683bb0e2a1a8c1ce87190d8e0bcc4ce81c50b9a03bc1b0801b08f211d403285e90cf20b9419886070d2e147c1be42018a220c9428a41ff83fe013410046ef889a1bba386c1e30e1914761b0851c996f2dfc65b44b78af612da673c2c519d131c62be8ce68c670d84638444986be1122301c01b0c0511561af84548b3f167c3194add86be2b725ffc35f17fd177616285dc872b0b241ca4bbb90e62eea01dc4cb0075302e0138c0a96c716645b14747803e1d1a4e0c9c1160b14145824d078f720cb2682c80d0659340e436832c85df009c17742ed804e0bb240cc62f10313406171824c99ff077c0c048ff885a23fa67ec5050b6133ee13085b299f321d41964cf7868a0e2a67ac2e10da933ce592889c99e309440ce894e99df0684250430d879a0c341e34bff889a112c5ff4bb589ee2ed43f24ced8046009c1e442eb804e0baa5f2cbe50739319e2268c5c95ff30446338afe99d70dd4093847e99d30b3416888c299cf11344ce856d077533962c785c492d70b3c4b54ce3853a174a670c5d50ba2074429e83250656138c21f85ae975b1aa446b84b10782145c5d6496b92d616aa1e1c3c30ba1256e213811f12b5295e46388e314ad32161d683ab0596) (ReplayFast.packedGroup 6 0x1c044004acb84f21fa2013c21b0fce08940134a498c6e1c124fdc5b3086a0cb24a4c94914a5279e6d687e492cf1ee42828d60922b09cc46a490b9216160a346c089125d009e11480268cfb077c57740278436009c3ee43bd886a351a03bc0ef0779009e03b80271b0501de03b802719e501de10d858500ee009c38488c90fbe251c08f8d531a7518660ee812712e501de10d8076861f097c3e340778d16047c03b87070d8e0c3c2268479122e103c4b3430f8e0e1b1c08f87db013a0c3c6d187d8861f1c1c363830e804f009c185c21b0fb90c1e5e98619056a19f415d416d91d6330205cc44d122d009e10d87cf004e023e10d87e2804f086c03b8027011e02e43e6859b04f237043ed8acb11e1023e013808f043612bc03b87d90f9a37043ed809d07920bb41e383ab075a101c183846d01f602f2013c21b004e02e44f38946804f023c013809d0b161c1c363821b0fb611343ec8077122a0eaa013c21b0faa1f443998077004e1f9434886fd11ae244c0b6868d0fb505b61e482df078e111c1858a42804f086c3c6808f0fb201dc013858b02da1eb2013c3c9004e0f1c1d58407087a001c24f8b1293cf047c0a5821511a71a4413988d28d1b163c226898314a61bf438487070846104c48988c90d8e33646728dbf0a4624ac09382bb00ce11f2185c273061505b637e86a9043612bc3ed844d1b863734139868c811f086c047816d0973086c3e7416d82da086c3f1844d065312e42c3416d82da086c3ed430f9492245a0b6c077043602743f185870dfa235c0b689fb05be372c185416d80ee12bc6a7821b013a1f8c2c386fd0e12232446b83c905be1b543f0816d06520c2e4f3821482db02f418780210616251c0b68215038e07442b14b9b88962e6a6e6c2630291372e08383c68dab147c36a4dc9827612d203bc22500ed371e23c895392a61b0a6e2c6c70e0d12e638386c7122d06e60dc84b88ca319440f34db9877a204248ac40f12292d5e17082fa94b7296c2c34add8b8e33642918adc969b166c5a646e7871a0b845ab83ba87e7163c3734077843601dc3ee43c1912634bc5774077878201dc3f187e70fbe1e341f083f307da1f6c3e987d9089a0e3417083bb1aa31f645abc2cf0d592a466d8888a8ddf1c746a843c18fba0f046dc42c9858e0b2441c844d07750f061e087ce87d70bb41e643c18fba1f9c377809d012201dc3ef87db089a162c37e86a907822d5c17087d907d61f4a377c7dd15221f9a0a4c14903911a3622686fd12261aa44878dbb133a31c42e585970b320d74377811f0d19370e00d801f07811a361ae87070d8e1c2446482b9066600dc0eb82e10d19370658a8aab0d1500de15c833308fa07742ef4021804200da377c1df0ddd36ce2838b129523162c38488c9128e2a446d98dbd84c61eb26d9c14904e623c20a4c21502920942548ca9111e1072610a8251039205d2661c26b0f912ba608f8cc280ef086c112807693eb2d5c35486fd130501de3e780770fb919f60ee8b0a8c33043408d85e880ef36cc25780a513ea0bc41ef83eb0e661f443ea87e70f1a1f6c3ec844d071a161c37e87090e0e1aa446486c71b7a2d5c17286770cfa186403b8dc10226049c5e98ae89b8311e419984110ce901de4898597133a09f403b86f69b7f09f460b4dbd889a315a574c35d15d136ee48986a9058e31c441c49f59b6627d46dcc7e71ab61f924facdb313ea1f9c08f8db78b161c2446487ad056a098c548c2790f9927d66d9878d13ea2a443ec49f58fa6162c38386c70e12232437f811f0fce1f543e88733084233ac23c845113df369c21088c713ea27bc03f808702a2178a6d3c5e91616075c15c4a918b6610d46d349ef859e25744638a9113dd36d608984788e03163c38048b3885a16a438a86a3116536ce1148b249b6311346d6c11f1b59233e3468bd3119e2f8268ecd1d0d1a17126d7c27911e21c7458a4dad8b1e330a6d5c1250ace107c47385c1123915f6441857d10ed36a642a857d10952cae59588aa9a7334e43f349bf937e1fea6d3c43d1b4b126c1964da3878e111c1d5840f08f12afe00e8abe94f30e1c53c4da184421ffa6cfc36b05fd3676453857d1111366e44c857d11093666456857d1119328e2628ca29b2f1f1428585031a05365623385d09247047c4918c2e9b2736343df4d918ace1b9a6c7c5af181a35ca6c6c505065926164c284a4945b131c5164037806e015248cc9190b4d362e2b488b29b13200c2bd87fa9b0f200c2be87f68993132426882ec9b0b13745ee4d83905612743a04d4f85da27ea443cd4f0af615f44434d81955e340a6bfc9e9115535f643a88909af7289c43e4d7981e627526bbcd770aee15e44434d77911615fc44e4d758f5e1414694430387560c0c1d74d73887a0cb26b8c29d042935be1888d6d85b20cb2690c4471a4135ae2db843d086a33e26b4c9a11115349669284989acf0f5c24b4d658272001a6b1c52f065935862d98c3b086a340a6afc49d19da001a5b2c82d0a022d92234ca5d0baa174c2348d5d8a6e015268fc53f0b6216cc2a885011a3e27026acc0ef0165353e6a788a09aa709cc15a4d4f8afe223a6a6c2130791351e21e8b1c9a87318c3fd4cb5886a305251dc2131475322e21c8c1498f309cc46f421192f614cc10884be98c715fc3fb4c5988fe0ffc22d4c2f8ace)))) (q (q (ReplayFast.packedGroup 6 0x334c2d98409187610fa0cbc1250b0e1c1c363847f032e019c4b94197824a161c38386c708f2113423f8b7f0dfe231c56b85ef0e1217d4382827b04fa09e458580490c121854325809b13ee02cc4b98c8f07f622d4154817d063a0cc40cb839d0ae2182a1fdc12516e2002a154c5ed0d3a22d4018837c83730bdc3808524817337ac2108037010621ac09280b9114606e439387210e4a23242fa88c70d8e0ae462a80b5074636d46ea86cd03be1f5a0dccdeb0172228c3e28421006e020c3ad8841024a063c01381b90cc2198c33388c70c3e1b1c50e80b5173636d423f8b390b8e018431941b98b66020c3ad884110d6049415c8b2318aa077c0f188190f4e30ec10c843f108e1fcc2038a7f0812222c44e825703360aa408183fa817337ac210803701061d6c43581250a7e02e439387210e4a23242fa88c70d8e0ae405a83a31b6a11fc6ea800f17220bdc1be85fd0d2e075c30340b98a7e37ac210803701061d6c420886b024a02e433086630cce231c30f86c7074602d45cd8db508fe01845c88dec817337ac2108037010604940c782b901721b2c36085f5118e257405a83a3136e287464b82d30896171c29f875b10822b745ee84dd094d02e6591812505721084041875b10d62e6c48b80b91b6a11fc6ea8447111637c41b683371722214434f86a711ae17d431880af01ae024403a80c7135a189c314889d0cf2183417181bd037137c6092842108fe37546da8b9b0a7e1d6c420886b0a4a28143d38def84321ffa6f6c2f70a4937ae01b8db7824a1462255c331066a12aa292c37d0d321a5c33a86070b2e149259fc75b0c462e5a1cdca610f19063e1cd878d031e298611387ca831f00dc3ee81250fc636dc0c746359b7a1f320c7c7dd006e04943f1868b0e0e1b1c5cd87050d0a1c2446486fd12261bfc1cd87d50fa21ccc53087e118aa2ce4518827304f209f43e68251031e002c20785b709de26e431a400b84fa049434587091192315438386c70dfe231c2fa847908fe2b5c511844d06f22c2c30a809b016602bc00585f694630ae40f18a3094c31f7401b87e30d161c1c36386ff118e1c242fa839b024a14fc0418421128a02d400785fc873700dc3ee81250faa1ccc0bb8b3f14c234c415d86610cc6199c315861f0d8e020c2108115017227dc1cd80d91b6a2c2c03a886c9bd3020c30e861f0c56231c33180df07460ad45e98b810026370e19e8c0287370e6c3ee4a618106211c50287db15ce1f4a1cdc7e102ee34c409287d50fa21ccc61a839b0cbe198433387d31226231c3638b9b08fe11e41b5837106f211346e187010fb61f7c5e5856d07ba0ba4530839c967f00dc3ee87e30b0e1c1c36386ff118e1c242fa88c9024a1f5439980830842045442380af15ae36d44368da6806f009c3b58de7004e1dac01b876704321db201bc0270ed6379401b477784c21456128814d0d9100de013877f0f0a161c37f87290ee61ddc2d08b3f1592161c38386c70dfe231c38488c90dfa244c28a80369bcf08743b64de584e609e43b78de384c2334c2d885b31876102468a832c89a313445664de18a1a2c722fec3a308fe02d40308b9105ee0df401a85fd0d391c062e387010b9123ae08b842d11d500ae01580b48cab19543104ddf92aa1eea4afc2270fe91fce28f8aeb18a20dc42cb85cb0fe6257c2a34ddd8ce20b5a6edc5b3187629fc21f4dcd85a60e8a59cc41d06e211fa518cc55057237342288b388e0311443194635989e24ac31986348a8b36d42a2847e8ca31e14380878681ff19442e34027804e03fc4014169829e28c20abc15702d2063207fc0ff004e37026ecc337007d375e3f287010fc536d62288db48ca30ae423f81bd0ca1375609382b91ba7019c23f4dd1923e245a6e7c36106be172a6e0c2310f9503fe01380ff0ff12e56280832c96bf373c3d940ff9b8203fa4a4c8430b1e2d7a065c2510196095a1efc44d15d103fe5ca80ff07be009c4a487fe82db047c0b6494990021f2c0448948972b009c3ff802701fe0f7c3e58089075a0b2c2c286ff12ba1ebc1358b9488eb0cd423a4dcf93621d02486c51f121937363198c4f0b8d28de51b86ca9b971b1c6b0c6cd0fa503fe6e08d60819703fc0654dc38a3e077c226845105721c0c32f837306f2235c3084dc1804e27ba58bc1df0a3e2c5c15c4dbf92aa1f826d6c7df0e3e1f826d1c501138135ce4aa87fc9ac3009c6b087ea8ca3019c02485450ca1264e0ad89929ac3009c3ff87f50f9625f440083991a9f09cc505cacb0b7b09845e3439987321a2a28ac44b0b0e1bfc4ae86fd1226235c25482cf05a614542e38aeb0a46282a28ac5970b7a14525cfc185173e00ca67dc06108fd2f1e3d789b10d75282e50584a905a611d65e384fe806f17242e5856d0b2e1664293851f006e044c23a43df804e0f7c3fc43ed886a35ca1efc0270fd6009c1ef83d507da33ea620c1df1882317267dc11f0ffe1fdc226858b1b821c1c3f486c708f223dc3e5840f19f620021efc3df1a9d33ae0ee811b05710f7e01387eb004e1e3c01383df13df08d43e548eb91d6274a1efc0270ffe1cdc3f687f10fea1a2c08f84210e121bfc38388c90d8e245c228844d0fee0f7c3f78ceb13dd2bc62c7869b0c6511d609385ed189e2bc423a83310739353e01387f89a8f1f1469dc20f02b6253a672c7ff0fea) (q (ReplayFast.packedGroup 6 0x6121f9c2c509490dbe2c781df164e148428d8031059e1924572815106de0ddc37685a5082e1a3c49585e3021e0fca376c70f0e361c5448988c90d06290c15c82fb08aa043c3a3464993f23092270c4f703be163c2d3871b11920aec5c08715127a1a8c323827d04f62ea450b80ab030a007459740ab803202ac5c8874e832709ec13e86090c9209e40ef8c7b0c662cc437586ed09c225740c947798ef227bc3b64779843a08a43b547018e022d0a3bbc03103091c063808725861e1e32380c7010fc208743fe47018e4a1f2c1148700830f077c67f818702c61d3e0168031141d1c06380876a8e7b2d844808b928e4b08d410e858f0ca21db2390c961015d1c062c78651920a18d647288fc8c4f1de40b24525938a340c255c43b0b5d100e21d843310e10c762c7831c87370e3418ec42d0e790bce5758aab0d210b1e2d985b108662712133c2c7096105761c6835882b3105c2d440d788060e4406340858302099c40d400d82ba0562005c5bb055a002c3ee80270efe003404280d70f7d06e6090860881af09ac4758896801b002c3ee827910260034042c2ad0b76009c00587dd0ff2087444a877f12fa0c7444b400d84be1efa005c5bb055a009c042800d0fca1dac17987e31b6e09e431a800d0b760ab40dc80270ed60bcc3f185870e0e1b1c37f88c70e1218c42fa87d50e6609cc13c87cd04a602fc09280830842035c4a2801300150bce006839b03730ab42dd8027001a02143f282f303721daa1f9c07d0126277a0dcc08303710bce13c87cd1b7a09cc13c87cd01ff1eb44d88946801b0bcc15685bb004e03fc3c2800d07310c3e10e878e81ff03fc179c00d0a4906e631388ef084206e201bc93518b9003601b85bb055a009c13c800d0ede2064565821909561e42006c5bb006e02141798273029e0fcc0928b3f061e182c130820f00f2194410c87f10ffe161c38486ff0e0e17d446386c7016a0034210800a8ca3049459f80370f4e1e642c387090dfe1c1c2fa88c70d8e02d40068c330017049400585fc8c17200426ec2190f510c3e2dd8037010a09cc17983f3029e1374130820f00f20c3c2f5c7c504c233c226ec8a90957020c187c1250b0e1c242fa830f01690fce15680270eee1e1a187c17f12e50bce13c862f043a200413082730e410606130830e810b02142dd82ad0b1e009c3b588e7010a107c17980850b760ab43e5827d04f61f54013876b006e089c0c0878c85e7294c3f140858b1e02144738085006e09f413d82f3083e16841cb8a5319ca21ac10c81810f4d0bce2c78233043a239c13d827d0fe21e3c0c0c125083e0bcc4e9871b0e2a23242fa86a317022f0c56b817f017202ca042c41f0b760ab4013808501ff0ab42dd84dc810b294c3c240378b760ab41cb8037010902e600d8d0e806f16ec15683970bd616ec1568397017203fc01b84ab03021b0447183f28303107c2c781810b5223945e14181824a08743f887ed0e6e08cc3c7827d04f607740ef818081ff16ec156839701fe17aa042c0b9006e3004255402b810a00aa2f5c0b9006e12ac26ec0271bcd12ae25587cb004e1dac11387e5083e163c48d878d0fca107c4e9871b0e2a17d43518ad709ba23245c044dd9932113413d827d0faa1f4439987351616182430a809b13ee359464744ab804e1f942c788e70ed502e601b8dd70172086467241978432200205cc027006e02e432881970f5225f43d342b790da02ca0cbc125167e09ec13e80830842065c4be896d10d6210433086c118a624140c04197824a2cfc0cb88a8830317b434e841f0b1e2e6c23f818112560df427a82cf19a216920c0c4fd0956291205cc027006e02e432840ff8b1e239a05cc125167e03fc3d487a70f2a1e642c7841f0b0e325c37e87090e0e112c48988c90d8e02e207fc0ff024a2cfc477865f0cc2198c3338913118e238c322890f0d8e373c3458b9b108222a4451858f083e171c2d28ad708fe145c26e84ef06d60cd42b0831f0d2a0754374856b17c2060429481610bd5063e19a847e81ff049459f80ff0f521e9c3ca87990b1e107c2c38ab3192e1bf4384870709f6112c48988c90d8e28c207fc125167e23440ef8841115230d42c7841f0cbe198464b82b71226238c225869b0e0102e66da80fe806f063c05c80370a3308743fc40378172063c01b88950d161c24464851904c22c8c4094519817200dc0c7831d912a1a2c38488c90bea020c37f88c70dfa244c3a7885f0b66103c56b839f143a29c41c7831d0f42115e10c87f8863b045c0578115063a09f44368b0a863b0ae42e481d716d21bec22b40b9831e00dc05c82610a3218bc210808304f20c7228cc18f017200dc210826b0a3114962108083063b049418e4519824a2cfc3e281970a310c76478860b0373199c36381250a4a06e205cc0b9031e0c7413982790c5e1c8610e8bc68c4f049456d81dd13b90c7601b818f017230cc18e460b8cc6199c30f86c719f602d215bc1e306f20ada292c4511b6a325c36083fb918e287218ec3fb063906e623f8b9b0cbe19843318913118e187c0dc43fb843a08cc3c781df05510c7609282b90cbe198433186671226231c30f86c71b6a11fc18e8379043a0aa218ec47f1736020c0dccb971b9e02d41d18a1d17220b140dc42a99ae61eba05ccc33006e049459f80b904f209cc0c781971032) (ReplayFast.packedGroup 6 0x277c58b865f07721b5228dc061043a17aa1b7c651043a2c941b7808e8743020c1678beb0a3618740a88153118e257460283a082df331c0b789630429194613c8a451032194440a4a4580c209840bb82730292024410e808f148a161c38485f507e5291613087c5130b26c46774651930a023a030c53f00c215d452287e30f961944544c2270f191946522853f00c2023c2b386510fc9291629f80610aea29143ff8a89157f08cc3c74ab38cc2238c1934a898a7e01845228801011e159c3284a458a7e018450bc5750af60874679408f811e15d450b8a450fc6295611487ca948b285c0478575148a08d43ff4a458436285e047876d0ed615d410e878481330084189408f942e023c29f80990eda161438488c90566077c6e0878e946301e469d4a17811e283e04687fe93f3067406543cb8fb61f7c3e9809d07951cc63e0849d0e61023e29f808e8d57104c35544758af235221adc35b08e924362bd890c8dab15ec36a405d82ee01724fbc4371a4905762bf815c9327097c4c949d187b2342a4b0c50919d118f66a08c0a8b7b0d3c16d408f813216f4112808d011e161438488c90566086c69845bd8b7a1b443b345bd811a2e943c2409980c20264202c2790fd209cc2de87ca81bb006400e872d03be061204cc099044a1b4205ec5490a9a0cd41bd4013871a255c19c80d5002600fa04cc27901321dbc10d87cc813327dc03080dd043634c42c2870911921cf413980dd04361f54399827d04f62c2c31e86150bf6086c3c685850e0a1a1437f88c70e12191c46486fd0d521ccc3e8800b057604243d68263017a02641c687d50e661f44504833908322cc449540bd84a602fc3c685850dfe231c38486470c621bf4489890f0faa1ccc3e8846f0fb60f6c04e8149095e148401480bd00f2033204cc08700fe034c04c85e30a2229540e982f5006503766f2876a819b183435c80cd16ee17142028633085603741d14405871e1064202474583c61cf608d82ba81bb0cf406e40cd8ada1cf2030c0cd00c21f9239ec339189d018603080cd032d1a6e2c3870909c3232446f43f3822e020c05740cd811a258403080cd011a064e6f787e280c301843d488a503260234454836f8e8a16120c9c061030f1f943c3816784362002030c08d12c201842c7808d13a21e9a030c167030e0182055cb1f016501860ef858f0156161438486ff0e0a1cf4323895d11c61a145d2858f0d36077c03040ab83be163c046800b08de21043ad886b1a6a064c1b780aa832721ac2704167819a27da030cb3104f6077c2c784f7152e0fcc5d4854f082e1a5431f8167030a0064030819293ef02344f7c7e313bb1e144dbc21b0ffd261634887458e120bce46489048373289410741878e8a2614046800b08de1ea43af884310de22a445281df0b0a147c37e87090dfe1c1446b89130c8e231c5e8868515122cc42a6854902c6058419a82f30b321a3c33a8bb30bc606e45dc818685e70cd41798b3b04fa061c2518bb3071e0ffc1ce4985811a163c31387a50eae219c41f88a30b0a1bf438486ff122623244718cd9130907260e48cc7134d26162c789cf14a62e045e484fd082e2f523a2c7451002189c3fe47458e8a1e1c10d87e48e8b02343a246278a3e2fbc0ef86268e8b163c4b0874509ee273a3a2c7450f4d25864be88a2928f14243dc491184662982423c4e509411b4610c876a873708cc3e5408d8736298404641b9821e06e2313c51f09ee163c09b86d11a6e2e1c38781e303b60d6c46b89131512171c00e813b0c4d1a6631e8164873708cc046c08d07361e3205dc0bb0f150e6e046830e83532bac4888a148177098c3dc87f30a0a16cc2198b50811b0e6c0058847017602943768397011a18bc00583ef14220bc448d821d0ffa19f43fd408d926a16cc2d88c3b08661a644a380cb011a06a205dc00b108e0fbc1cb896101761bb24b0c39b0016211c4b0862f07de2844178891b136e19f44c249b7846a1e0248dc7e10cfa246a4c2c2350f05258649a85b30b6230ec2198d8d128f144c27380ca926b09846de491b97961632423c779108e24063e988e5843a1fba423c39b059e020c5f5861d118e25744c283a2906b08743d7405380a61eda3f9c43b15d91f5e5f589db16451c9e393821d18121ff23a7c50d160d10261398acb19a609442d985b1187610242738b068e4f30243f04725906a2faa390c2610b6216cc61d85010e0310cc19646998f5a1ee428685050b661a262198b128c9308743b5439b87362d0a05dcc0b070a0fbc2658311062e02ec16e829117d917c62d485f10e290e6e392800b0e0228bc38087790d320e6c32441418d121c9c17d83b9148504f6464864717022f4c3048207027a05040c1439b8982002c10e8a2f15a20e6a38bc1530bc51a663bc80a500161c0434c86ed87de302c01d46998ef21a641cd800b07b20bb464f439b8b1e0e6a34cc779043a192639987d5095a1f4a321c11701061c8447e439b8fee1fbc167839a8a43074c5de451b859e190c61244ad822e10b46f48bea81572c9c15c8521021e04840558af1082e16921b7c1df0cca1a142a7866112ba2ea425686630c8a163c59385210156169420b869b0a36002c237836f0d2a19d431f8699177e0dea055c1df001611bc38d87150e2e232432386a3127a1a1415c8ba90a9e043c09080ab157e))) (q (q (ReplayFast.packedGroup 6 0x1242e08117056a1c7444585bb1656290c229858f0b8e17040188841056a31bc2e1866111920ee4471814107262f2409b84a3119d0126435875b10821704024865f0e1e2e045e48723026d012609e85c30b82222c2dd8b2b00621aa4024836c827b045c2e04049922617042c788410092198433188e30c3e2f2409b80b309fa0ee43368d1c80931704121886b0eb621045c085f104f609f402486e91226163c04a83b9076e171437b8529027a1c6c5e445c38dae17021b6c5c1111616ec595846f10d61d6c420811704f609f413980310b1e0e4c1b686610cc6238c30f86450d0604dc0b882fd09ee23321b6c58f00620e4c5c082bb03be0db21c9c2cd09fa0bec5ef85a686db09ec13e837f05fa1a044718bc913a60e4c63d410f863a21442e0888b006211bc454886b0eb621041b682e10b86197430d865f0cfe0bec17e82cd1202043c0908bd306fd240605982b9012e075c466c1dd06fd197618e888b10a222a423785c30b762cac4898a4308a60b8446b84b10a4631dc0b0886b0eb6170408b864180620ad463788c9012a339c0a045c391161d6c420836d0b8216ec595886b04f609f413982e10062170c30d86410cfe0bec17e82cd06fe0774090817086ff181c34b837e8b8709cc17086a911ae31dc258815f0b86197410a484b8b76004c04688a513a23662362c013043a1f82356c0130ff918f63ec8d39011912de5618c9488ab142c2b2431d863a200418e8b40877f056c0ce81b286ef11f436282fc86db0b842c781df096e0ddc562431d86da0c741cd878e86db0c7410e8a88863b24041b685c1063a029422a83bf07a6325431e80310b1e1fc43f687370ff21ab4574463d8c7a1b5c3fe43bf8dae1ff43fd83bf10771fdc6d887f888ab0db418e845507a608746af87de8d5b292c2f8445586da0c742e086d715a608743f087df077e0f7e3ee844d13cd0efe1f2871e86db170418e80a5095e0bb41ef8c950fde17043f887ed06da15ec2c787f70e6e0efa1b6c7f10fda1cdc1b687f687bf0f7c10e87d287bf170418e83df02a2054c25782ed006211541e983c90122087439987d10faa163c05286ad0e36283c2d446ad822e23242fa8c8d060d17c608b858f18de28ac05981dd0c3a238c46685a688ab170418e83df0af6163c10e87330fa21f543ed83bf85c205440a9811708aa169c5e4866d094613f434783950d5a178c04a83be88ab1c3c38d88d711922c3463b43df895e0bb42c785bb08aa19542f8884d07be212a32ac3d315fd17c656e858f0caa0b1441d84270be12b761b0885b0d26217a32ac1170af62b7400f8655172d2b761b68ad3843a1f6a22ac4af05da0f9410e87d3006211541e48091014a045c5038a0f881e022c6504a078b1e17c44e982cb0e360eb42fa8c88919b2f24391c66d0d4b13f463d44558faa1f44399836d0fb50e4e1ff839307750db61708031022e281c0eb81dd06da106c21784550c36190433780b30306058430144558af6235c48984b10a46115463d8a4286db045c018858f0be2274c168870f0e36235c46485f518ee0c1c059816116310c7618e8a6104660c7639185c1141e15a418e87d90e661f443ea87e50fa61e343ee8031059e107c0928d8b17ca1a9c35286a306da17d446686c3199200ac57084a5173601f4649431d9166300418e85c092bf36ac3fc431d863a36ac426431d8ad20b3c18e47238b761c8c569895f011a285c5304ad38e4608cc3ec8a4580261f82391c5c10e4616ec507857b142e34e456987de942f08746c48ad31b0d283e04687d9116708743fa47238dd6004c04688a5109e159c2b488b28dd722043ce887d0daf163c2bec4f71826241227dc5bb0afa004c6ce44f383ba1cf21bbc51f0b1e235c36b86eb0e4615242a68b3b09e613ec1bb845493df1dac4eec0bb13b9007e00f801d09691de64be87868b831de44f740eb94aa1daa05dc2351bcd023e27e84a48027004c05d808f0f9a17042ba8b550b0d03360b582148027023c08b85c10aea161c38488c900260ad2030c0eb00ea02e2009c0bb0faa09f4139808f0b82045c2ba85870e1217d45cb88c918aa1bfc4638631010601844b981e30c1224d43008253017e004c06645c18b8202ec4efca610fc517064ef80bb011e16ec3308663118e187c507808d0ad215ec69c8afd0f1a1f745f585c0941f023c05d80a5055a09024efc08f017626ae08b853f1a620aea2e0cbcb15a102f6482878a817702ec2e08575011e161c38488c9017a258e591866b8f2208643f440bb80c209842e08575011e002c05e80a5072e02ec10c89ab0f5d194612885eb89da053425040cd84fa15d404785870dfe231c0418b750e1217d408b8b971192315431886fd1226002c237890f03c603322e0c5c10ffe02f455f45c1843a02f428dc2190f4d0cf61eb82ec817b023c05282ad02ee02f419e8581047d0dbe08b82b8867b02f419e800b0ff2023c2b481df01062bf461b86a70b8234f219ec0bd011e14fc2dd833d1b12361c3ff8ad1098e1c9c3f7433d941e02f650b80bd06de2e9214cc3a3067a037a05ec0bd043a2c9205ec21d03be227405e8aef103102f610e889d0eba0dbc00585eb0766146c14d829900aa015c43588410eb611bc28f808f03be045c1d082b90cbe199436a868505c619ac05e45eb843a22741b7888b011e077c08b80830572) (ReplayFast.packedGroup 6 0xdc0c08c3d0b820294119821d04c209ac1b688190ffa1f0433e878a830301240c0831d806e1704052831d0fc22984376431d8fca29842c786250e3623244d585c083031704052803706da060440c831d114a2c8c33088e313a6103c1f7820b0755065666c866f05ae12a40a88195175d0c760c08819063a30021b7c36f05650c762cd85c106de2c8a0c0c25f0b82029401b836d03021f0c36b878b044e1eba024c0370b820294138836d0092087413586ad0f7501260248271806e170405285bb04e101260248819006e1704052836d0b3609e418e8b23110221f41b7cb4f0cc10db611986ec863b23ac4254049806e0fbc0248261058f05c43ec4049806e170405285bb00921f644ef8013011a1f842bd8d39133e00ea024c25f009109c63ec87cb002602343f0857b1a721f7c1138902809300dc2e082ad04e208cc51786eb0d8a1ab201bc0370fc600dc6f780488353293405740498b82012401b81a906da0b1c44a81250f4e21443e2896710322c8c331861f146227aa163c03706da06a442885c110fe002c2b487a7112a049416786d30bea27ac03c8d46835300dc1b68049058e228c009887f03520f3c21c83a7063a32fa1b6c037165a012214dc27907e906a601b87e3035200dc6f741a9806e1f8c01b81a9112a222c14d8daf10310a6e01b81a9112a01242e0812511162cb42dd8b2b06da11341b788a30b421f144308509183e126c22688510f4e00c43ae889d09ae0b8434987ff06ee145c1b5855f03420a6c0f5436f8b8200dc3d3886510a106a602485bb006e2cac1b6843912f20e2c40c859b04f216ec01b8b2b10a21e9c2e0803105d6222c45184d903be06a444e836f0cbe198c48986450b8e2a0c0c2438b806e1f8c02485bb006e2cac1b6843910a21e9c4458261058e16dc45184ef03be0e2c67942db875e1bcc16d438b942a147c496436d806e012443f80130016228c3f1830f965a0b1a154c02f05f900de01b8a61046600da0b8c01306da023201bc0370f1a0c3c01bc0370b8202942dd82ad02e20aa41c583b107a61c7c11d82ed0ca90ec61c580490b821f4c1da88190fae1f621c5c171006e1704052838b07a61c7c10e8362871705c402485c10716206447287d71716377a1c5c26112aa20d2154c04902e214fc01b83d905520db40468c8b0fb10db62bd8dac8553012401b817107b216ec50b836d097505c62e0803702e201241c580a50b760ab420483b705520ec43f04409814a10241e98ced043a12da204c2a9076221f410e86ac876300c400981df0e9220dc43c8c35024a0dcc4ff86651402310438182cd09461a14228844b137218ca1c5c037009217041ec838b19161f6439382a887170f6410e82b906db249465f8439074e082c18ec34d0b690ae635687f485532124009884e806f05c402485c10552206401b87d30b7600dc69c808d05721e7c3ce84ad08de0db215cc03705721f6c6d787dc857300c415c85bb006e34e404687d9022e166c1d882b4857300dc20480370f1a16ec01b8d3900620ae43f0843907ca166c0ef838b0212124c2238ba10b910ae62dd863c806f239418e82b9006d12b63d083f5824a2d1a15cc21d057236bc3fc42b998921ef201bc31d05721e7c3d287a1089a2c54092803685730c742cd811707ea0ae432f8913043a2bd21fac1df1a5e36bc444431d863a0fd21d8c43907ca197c33189130c3e172405a844700f2123c1d8838105b50e2e21c83e50572197c33189130c3e172405a844700f2124c24783b1068a01bc1c543f5814a17c42b983f50b7612b438f8887097512b627d85bd011a1e7443b84ad10f117c62dd8da9011a21222dec4fb011a21f22b9c5bb0ae6285c25d457389f612ee04688b285530efc15484bb126a14a661d85b10b66140421a8b1289770efc154831d0fa610263f084090f1912b62268125188110260ef81170572199c36387db18ce1f72154c261077e30a410e878f0fde1fdc3fc8125089a310415443bf8b7618f42dd821d1b0e02343fa41718092170413c817110310d8e1768c9482e324441b18171076a0ab42dd80a5076f0f4c645858d0476195425d82ec876b1f6400987ad126a36fa1b6c31d0f410d8e13981710fa602943e5878d0f5a24d4018895504a61f846988cc7120a0d8c10a431d87ca322a0b8c21d04c210220a0c909081904f609b89d3067e0ffc6c2410f84be33c2024c31d0ffe04f418e87ff063a22a4024889510a2043c0b683b30b821e9c435875b108209ec13e8273006204940a086610cc6238c30f864513fa07740b8414184f609f4018812518a6369c4fe86150e3617d46648d110165043e18e88a900922a4444a4049863a1ffc18e810f063a1e9c18e8049103209e445485c110a200c43ae814110fe045c15a86610cc6238c30f89d3081e0db41e783ab000e01e4056809107921274176436d90d61d6c2e085bb11162cac01882790b1e0ad4637865f0cc2244c4718a431792274c1ff83b50ae619020a0c31d009220642e087d710a1012618e87ff009204f618e810f84321f8a024c31d0fc60c743d388a90b82043c3e2804910a21d7409e887f079e045c12f82b50cc2238c09b89d309de103c1d380070b7a0efa087c31d0b820294156824104e6043a09ec86b0eb612b42e0410f863a1d743e2825f11f5012618e87a70ffe0c7442888a9021e)) (q (ReplayFast.packedGroup 6 0x17d4464801312aa1d5c43387a517022f4c08b8083056a00ac139827d19a6182405f860101aa03641a0803e858f255440b416f82de12a464984a4853704244f54271893e0cb2024c0490535094e19884a482f31f7c17487da8093012412980130ffa1ebc62487ca82df105c5e24049858e012401b857502de09c42c3830302f2086c112878c82f31c2446486fd1226004c10d830f0e12232401b87330dfa244c6e787070d0e1bfc4ae88c711ae11bc2ba87d3174605e40eb82cf006e33ac0098575056a0c1c0868679063a0b9c17c82fb06fe05fc19a8ab0863b0b3c4f880d30a2105e60bb8581095e135c0bc430f870a0fc415982b503aa04244cb84970866111c2e585171b4615820bcc1d514362b842778179156e1572181c013058e086c3f042c780921dac009878318921da2024c049006e086c4be87e482df05bc14dc7f50ef6086c3ec416f82de101413c829b04361f34138816f053609cc10d80130fc21eb449a82c70fe6068434442c78f5a24d42dc429b802605bc13c82710ede1e0c390876a84e300dc2ba85bb055a009c005877a84a705c4400416f82de1f640b781710fc906565b0867516d634720b8c97d006d05be01b816f0fea25f4400416f82de086c3bd416f84360122056c2190f2101263bc803780921f8c0248037015a1d743e2826b0b660ec460f416d8b6633f460f414983be146a056c049015a1f8a087c06101b102b6024887f015a012401b887f00260c3c45140ad9396002a046c083186d00de02487e3009222a401b889502da012405687c4806f01243f180490ffe012428d8049115202343e2810f0292206401b83970b1e21ac3ad884105e2170408b8b230cbe1984331865712262574471861f13a619b45e4842f0d1e0c7c338864b032a33ca0a4c08d00921f1408788a9006e0f8c2e080a5055a045c10c82b50f4e198436b88e31146274c09b8385081e13bc4a7899303ee2602087c049015b09cc13c810f1031023602487e3009221fc454808d015a01240a4887e815b0ecc024887f04f61ffc592889d0a3615ec024858f10d61d6c01b82f10b82045c47e8083085a1c3c38d88d7119217d43188b8105760c1c06c867900c20b8c056817d09690236024808d1151052647585c0811b0124445838d0b82163c66a4049811a01243e5410187da16ca024c23300910236113804980921e3c2e0810102e200dc0a48ae70092029464a82e90ff20b7c13887fd03be30d432f86d50ff501260b88149006e023457383e9020201242e0844505361e843d187a5024a08742e080a502de094c40c86ef15ed0a6e2e08101006e02340a48ae702e20fa402480a502de08743ee82531032166c3f081df186a197c4898d2c84a7094c250814d011631340654253865613b4065416f84e609e432888188293170405282ad053608ec14d878d006e05c463e829b0fc205bc01b82530b82077c61a865f1226373c33386c70cca1a143548125029212bc1788b3106061134638899d1b760ccc16382e486070a6c3ed42538292040443a416f8b820524052827304f22064024816f04a50526080803702e231f42e0829b0092052418187a10f3e1e8c41187a486071f743f085c103be30d432f89130fb626f43ef41498b82029413982791032094c6638148853708743c78b4505350b1e2cc8bfc853705c401b8c7d0b82087408081170ff209c43fb87fd0ff6113458b427180920c0a0b8c037077e0f740b8821d058d05c601b838b077d04060468049006e170405286ed18520ae410e8270811b02343f28c01011b00dc0b8808d05360c7422281008763127c003410185361e342e0808d022e0ab4052829b02e208ec18e803707ba01242e085bb0fba05b413982791032040416f87dd1982109c387871b11ae23245e187df0af612d40af817902fa08540488a0682030404608431d876e170214dc03702e21704052808d043a0a6c64a82e900920c0c0b687f8860709cc56589850f5d0a6e2e0808d043a0fd2046c08d063905c60b8829b07be1f6a14dc31d02e3023410e883b1001023610e878f10021704052803706da170c3fe4049806e0a6c2688037011a0a6c02483dd02e21f6463e83030b8224d440c82790fc223bc32f8913169611143ef43038606012601b829b011a170405285bb04c2206413c859b00920874477865f12260ec464a82e91b12171c3fd851f076b31f43fe43b1843a0a6c01b838b95ce0ae2024c049011a098440c803705362b3426584c70782224214dc29b0f96023402485c104c220641da87f88537087418185c1011a1f6c14d838a860701243ee418189fa1caa046cb43006e01240c0808d0fba1f845738db10fb50236024821d0812170401b8049011a029464a820b0606103c3fc858f076216a45658c1d0e3510262e087f9076220641dac29b0fed0ec612f87ae811b012401b85c10b760edc1d8821d142236241fa808d11010ec601b83dd07620ed21fac7f512be02321dbc7d90fba1f946d5808c876b16ec4408d9901190ec602485c1076221e46d88876876316ec0468dab1b3506064888049006e17040c08c3d076208742dd8d891002189c3fd43b18a7e1f743f28d310fbe248c31341818026220443c879d0b1e13dc4eb4049806e01240c08a2f0fc1060601b818100920fbc530853f006e0bc43c6891b071724d440c40498092) (ReplayFast.packedGroup 6 0x1f942ea8467126a30ec2d88a9b162501160228273018e204440c89a1102604945b8866a818f0114063830302e222140928219043a1e7c5b8888a82e3031c1398171060d0c3e44a8b710f410c1e01d8897024a08744548b7109b90c0e3fb82af04e605c217cc9a315f90abe01d8800818f00ec13989a1111a098461d85b10b6609442738700808b09cc01d8045055e031c45287e11112205c0b8c26102e10b1e21080d882e309442ea85d31876119c275832c818f00ec13982f902e2031c10e8ae7044e1f74142c7d3140a1e320b8c813103225ec2ea8815088e04462bb8328818f020c1398013154a031c3ea87330fc61f744bd812508d21f7c02b85770b0e25cc38481bb0bea05c2063c03b04e60e5c0638285002600ec454860b10de1d7c09282c7022227540dd8974855f1ff4139803b055e0be644687db102209842d98c3b0b6229fc5ca42af84e600ec02287e9007609cc1cb88010f960a1613085d50b6630ec233843e818f225c13085d50ba630ec2338d62808b268444687db11121c84408403b802600ec02287e68077011401d87dd018e0e3413985d5088e02320b8c0a713a9035e1c181f708a9031e022803b0fba107c09287d500260edc0798307057619844718171018e287a06ac17d0965029e0738d3e80b70b842bf8d50807700ec02287d10e661f54237801300b61f8406b857913061bfc38288c711c61a140638c7501aa19d435a828507be1c3422c897313ea029c538831d0b46289a142c0ef01e627d206bc04500b61f8401d82730fb611842ed851701ae162c382868518e5035e02287d5055e0c0a02dc03b008a1cd413983c1134217543ed84470af227d42c380ef0dfe238c23a80570376016a01dc117008a00ec3f082730fc626843ed80d70baa111c3e887330faa004c17c856f0ace16442c9859510320c1c15d865f0cc2198c35488e30c3e173406a809101de02542f38d710cb6057c11382850f1a06fc01588c302a2183a183c0450faa0c0e0dd830685f30114139830e8077045c02282730fc626843ed80d70ba614cc3ef82ef0e6a0f0402b85d5088e1ccc3ea8013014a0c3c2ca830301de275411381bb00760aec3e982f90cbd0c3e4d08cd70fb5079e07380ef1601035e02287ca815b216c198405d83da13342b2405b8faa1ccc3e881e6808b035c009805b008a207413a82771006162c00980a50e121bfc46488e3103a16542d4840f072e02b415d810900ba073610c87aa815b21144398763043202b43d5404580b62a1402240ad83ba079a022c05b01ae1cec40580ad1026049400983f503760e2c02280f3061e07346c8895287eb04945e189730cc2238c6c8438b883e049400989d5050a196c0b886610d82374c5e140ad80b60e2c05681bb17550e2e02d80d704e603bc07989f513422042056c0d710161cec1c5827300262a9402d89d500ae04841e0881716e202b21e0c5d50ba611946ae438b84e60fd41c583c087eb016c1fa8a7d0b0e1bfc471897107810fd613989a087bf1c2437f88c911c6031c63a80d512561c345be43c181ae1fa202dc05b00260efe401835f843a22aa199c3330429016e06b881904ee09d4139805b06be087402d435f84e60d7c1c5c5950ff2049420f892712390d7e4d0821d0fee0e344d942f98d52057202dc81900261d6c4358117010625c4216871b0e2a1c6431886a30d8e037c06c8a71018a35a444a82f908fe116c02d86fa81af09cc06b835f0716217c1dbc12501060be21c5c01310e60d7c1ae89a110b60e34041842d1546159c61842598af2296c62b41a5912a228c1c58d69017e0e3412c88ff01221ffc6b88bf303490ec6205893087172254041842d1ad203643168a70868326c436c40d7822e035a19dc9b118421aea199c2191aa90cc641c874d12550c760e28548861f1c6c38c85f50d8e2e5c6bc81cc81af09cc06b8661060e06ec15d40d7885a020c00988c712da29c4216862b01b202fc4d380d6860f10b404183070576198446388e315790c1e181801b085a020c183871b0e2a17d431886a3016a037c1d1805f0012370a183c303003610b404188fd0b5a287435385f50c6202d406f805f00120d0c60143038c8615b447f42f992da1b040e641e7818e2f240f3892a858f2e9c4ed8b8083cf10a427e85ac82e3238c06388c70b5216b452b85ef0b220cec2f3415988520b4c52b40d78f921efc4d087bc81ab10a463f40c78b260562009c0370aea161c38488c90026237a03ac8b503ce1d0c3294013802601d413c8171103501d601b807512fa004c3f240758486004c01b897d1002137401b85750b0e1c2431886ff118e045c04188c9056a09f42fa8b97002625f4437827b057602d402f860d0c52031c1f9802b00e9031e215833901ae036203ac6070bfe18343148c03007e106406a8075018d004e00982f9058e00dc2ba85870e12232408b82b504322b2a17cc30300270b1c0bb80370aea161c38485f51192004c08b8083056a0aec5cb80b504fa09ec02f87d511690b1e01b85750b0e1c24464801305f20c1c16380370aea161c38488c916461f32183cb230f610b1e1358b23058d0be618382f90f590c1e13182f912aa291217cc0370aea002c00982f90e421f0a181c261006e15d42c387090c62232408b8083056a09cc66980bf1866036217cc261006e15d42c387090c62))))) (q (q (q (ReplayFast.packedGroup 6 0x6941e080a90316035a0c8c75d058e11a41c489a1053a32bc23088a9032215c447f8091067a0f320c8c8a91032165402b83b3085a2104435875b022e00ec0c882b1061a13bc2d5870f0e3606de32b8061036e0912186c1d50aca084c18641918b2a10b404181170cc2064431588e301be0d0c2d543c388c223621c7c57104060e7c35385f50c6202d406f80090bc90c361e6830d05d906462ca842d010600ec060c65f0cc2198c32b862b0c3e091406083f3118e0e7c56b838f10da0642163c117058d0cce29785010ac20a9e0ea88f4849f126c22f832c8207268423085d103a232bc12780f9054e0ccc08183ea849f01742308bdb13420cb4219840d049e16ca19ec33d078d0ede01d88d4871718d415a408d853a02321c1c41d1b990df62c587e286db134411d435f89ca0cb207cc0f9054d052e0a587e300761f7409288e7056a1654333862f0d8e0a744938c988297052c3ee40a98baa298c0544333870a11846b343318eba0c1e52e83c086071c7c2608533078612fa163c03b10ba1ffa157c1510bc1079e38f84c10a660f0c0b941cf946e1b320a5c03b02950736550879082bb2ca41fb84928297049447382b50ace19a2022c8a912da225201dc013008a1f9c00980450076043e10e88028077004c02287e7008a004c01d88ad1986020c02280131156004c01d8045115a043c2d98111881e2822087c013008a1f9c0098045021e0d7c00980450222226401d88ad024a043c0a581cd16e22ffc453414b802601141cb8273007622b408882af103a09d444c812510e616bc20780610d4e1c2417c4061810617d403080b48223043c0228013043a22ac0228013007622b408b810f0222330c10c85b318761eac2198cf916e214044534111808a004c01d88ad198616c2030c083022e17d431883f301b2037c02c8060821f004c0228802811b175460385d31ae2089c04640e1887614342d740bf8a0e0cb205ec59d0ded023625e80a880c7020c2108a0880b70de423f4045808a0e34031808d00b61f8c05e810f0fb902f60228063011a016c3f187d504e62abc2ea85d3088e02fc05e87e0817f15e41c6808303ce045c4c180e10e121bfc12c84750bea231c0dd80b512ae0bd40078b710bed02f6297805d1625016e0228063011a1f2c1c682730baa111c02d87dd024a089c04180bf12f602f43ef80910afe2c0205fcd311ba22f0a05ec04500c602343e5822704e625ec054405b808a018c04682730baa111c1c68aaf022e020c02d83f3160218742bf88c70fbe29c4547840f162616bc28687ac80b70114031808d04e61f2c2ea844700b6089c3c687e10fa21ccc3ea80bd074228b43e940bd808a018c04682730f96024411380a9817e085202dc39712f628bc11387df0fa61e3402d815c811b09cc0548111011a260c38488c902ea09ac10c80bc811b09cc0a585d50ba6111c046897b0a6e0ccc04889f4811b0e34046889282eb174c2d98aa7058d052e13985d5088e27d41398aaf0ba60b1c1358091042a08640e7814b02ea25ec3e142c7987616c4271832c855f09846ed42858f5e103c53340a981520444139821d02920a1444a8171843a05c2142cbc3123e0c720b8c5d3155e2cb4090cc3b0b62138c6814111871a09cc2ea8447022202343fc411184e6174c5578302815309cc05481210122044410e88a282230e341d9897b043a17546bb81108243087410a88a3043225ec05fcc0f1aa902a60548273076602fc1c685d50223111c08b8083160102fe6a1897b0ff902a61d98273003603bc3f887ff157e1ff44bd85d50ff6350c22380a90ff210840418125071a09cc57e8c310d4e1a8c17085f50c621b0c56d82c701be11dc05f833706fa334c34b881904ea181a054c0a506da1b9c3f74063808a00ec13987e500c60abc08889830e1217d432380a907e5038609080e08153024410a860b02be077c0548b70822300ec45282af0af21d841c68273022e020c0638897021f260c4a08afc818f0f0402685d50ba6111c2998b0101220cca031c03b0fca0abc01d821d1151011613980c7008a1f6c3fb806311120874445811716e208643cf40638baa174c223852f043a222c0318885171a245a031caaf065a017628384aa808b09cc06389a1008a018c3ee805d024a1f5413a85d5088e020c21089170d9623242fa86310bae043a02ec27313421f743e587350fc225ec23485d50ba61f7c22384670a5e2c4c02e81110fc501761c1850700961cd4573805d0509018e139827502e2018c08b830686530e3c1cf430784e60ca42c089a116e208643cc8307061d0ca64d087f90fe20c1e0418125141a162c4f281e30e12018431882c680c7045c031410f821e0fca031c27304ea05c418382191342090c01d8397055a029409a8063081e0ca413585d5088e2e3423c87be86530e5c4d08c3b154e10fa183c9a10ffa1fe44bd81250baa10843fd84470aee371a0b8c9a102e20c1c10e8149112a21ac5e181250cc2198c315861f04321e9c041842107e6036408a8060863b17542238916860f174c2ea846706071ebc1358c3b0b62138c583417182e2087445185d508ce271459685b082e31ff42e985d50a5e119c5838b091875031e01d87e5008a090c063846f007620041cb82ad014a086409a844100c5031e01d888d04e6268444b4045808a1f6c3e682730076) (q (ReplayFast.packedGroup 6 0x1840158045022e00ec15680a5009e0db404687f908421ff415a8dcb0ccd023626083030a66079c0c48d951a463692027c061008a023402780d5159e1fbc21081170076073c50287a481ab08cc022408d80561fe2030c08d0056045c01d839700c2338422387f90842030649082b4811b1f2c0308c490f5d01c64658afc80c3020c08b803b00e1013e030804515ce00ac0278c490fde1fe4502878a809f0184015804515ce020c08b803b0fde1fe40278a050f5101c6027880080c30e6c022402b818201c402285810106045c01d80a501ae0ecc1c6812101aa0184046881902061f843c681df0562197c33086630cca231c4ae861f0d0a2dd453889570672167c58d83f3016a2e9c01587d3081e0b2c04b809500520fbc2d78d3309de0dac5d4851d0a95048606b80c100e201141138a2f02231f4c081c0830e4a1e32070c0831989035e06087db008a01c42308a3b13410356038822700890306038821d008901c63e58071008a03041198a2d0fda1cdc3f887ef0f1e0e843fe40c180e201840228083022e00ec15680c104661fdc3c787fd03be0ac433088c7050a29c2060c46107b2297c56889a10ba20bb40e88b0f061216c424b826101f101c603080450f960ab40818a2f01061fdc55f87250fdd01860228b430076045c041804f885a0ad41c583fb0cc1011608b803b009e011403082b500e20c3c054c4570fb90186027804500c2017433180710c3e1d4416380a912f6329c15187dd04321e845f5884d138607ac3df4061822e00ec0308892815301743318071121e1a4444840718cc6243c33088c705f1018615a8b03076d011615680a5009e04d4041811700761d7444a8421008a1ffc030853f056a198433186650cce18ac30f86850d8e037c3f180b5122e11fc01e8149063a00a4223836b14ba17440388517043207fc135849080c3013c02288a3167a013c02285b1165a1f8a02ec11700760ad2022c895010600ec02288f2809f045c01d885d00ba0b1c027806108060b1c027806100ba14fc2d985af0152174429c80c10fc609ac28940a980ba117c060887080bb0b1c0278083022e00ec02e888b0152103c3f18149067902a616380a90546013c030853f0b5e030406a8b0f0ba1035622f80c789ca340a060c2c7009e018407087c481530174445838d1aee0b1c02780610106045c2e985d5088e2c0404884e90ba62abc090853f055a14f46818c0f01c205c46b8826c80bb0b1c027853f00b9018601d806110d2062c3d482190fc901860418117007622a421682b5071619842ca88c7103229c414e8d68809f0b1c0548061009e031c06080d50866126c57c40d5809e018406085b30b5e03542e884e30a2609ac3f040c180c2013c06040c7818e222404180d7022216ba06bc0d50baa17441518b0e81ab117c58287c2818f11844d085d1054a0a7402e853901822be421988d8818303843e1405d93420a8c2308cdf0ba1013e030805d009e14cc12785d0809f0b1c03080c100ba02a408b803b072e02946bb82ef009e0e24199832d0866117c2d7848f11c217442a883f700d60642027c0c100ba0ab4183804f0266031c5ed815d08661ac2063c05d08be1ac42808333090616ba060c05d08c22f6c19689a1053a0a9406b40618152062c3b088a5058e020c08b803b00c222342bc8307054e030453c8853129a27c2060c2c70152062c4528061111a1d841838083113e0bbc0608a090106062c446803b022e15e415380c7081e03541c4888d0af20e5c05285d102ba123c2a8806b07ee0c54165894281ab117c4b087c6818f0e240c5888d0af2020c08b803b072e029438585610a2e173c2c48a090dfa1c2420788d7119217d424782b1016a0fdc26780d50f5103060c588a50ec201844468579071a020c08b80c70fc901860c5884310de1d843af83b308c226846548caf08d22f6c152829d0a2e227c40d81a516420f0c20785770106045c01d81b70182018450e41b78aee020c08b803b0ae20e7c030c69f0d4e235c464806119660ac2060c083022e00ec06081b70562198431588c705310696197818b113e15dc02b83b3108621bc3af8083022e00ec0d2840f0662030450e869f0d4e235c464806119620ac2198c18b10861d7c0418117071d030602b8083022e00ec0db80c1056106de08b803b0b121bf40db8708834b227c2308aad05da1a4438485f5152a0fca0c5c11700760edc2b3838a81530b1c45180a90316117c4e381a483170b1c0c5888b0106045c01d89c50a4a0cc42d7852f0712103c2b081d5067b0ac4186cccd0cc106960c582ef0eba0e5c052843308be2abc2d7815d0ba229742a8855300d6123c1fb819193320c520c5c05d031611844d08bdb054a149406bc433078502a601d8117115210b404188a30322222c53886a711920ac40ea838d0eba0b1c05485330ba60a7452e8819071216542b084ef143102a608b88a9085a020c4518191111629c4353863101be17d405a800900762324158805f071a1a7c420875b058e35dc054818b1032165450c834301ad062e5f9829d1b0102a645181911aee045c454842d0106222c53886a70c62037c2fa80b5001200ec46482b100be0e3434f88410eb60cbc05488190b2a035e37b82030bc902a645181911aee22a42168083111629c434f86a9071a23fc048875d058e11bc08b829d1ae2) (ReplayFast.packedGroup 6 0xf7e0ef84f7120a2fc43308663085e25744718645094a1b842b58ddc874305dc088430b8ff20c2c41482170fb90c2e18587dd112e1efc13585b3087a10d46c985b0861721e4009877f06161fe21aac147000d0cf618e85d0865f0cf4197434987a20d3a160cd1507d90af613b810d0569097602b8054820309a40c4810084ab0254058405d81120172100c25d102e0e844168759114e22942c784e509de1f843a588a307be0834100819d0a1e0d441aa83490d1606ac37f82bd0582238c12a85a50762109c24a889287bf262c10043a189ca16cc21e843515f10976416881704ba0f7c5494005800a0e820f6c00503d907a600281e8851f001414743ef800a2972150c00505410fae002899483d700140f541ef800a07ba144c005051101560028054828b00140a243df829a1d6212ec82d102e097412d820087bb231c5e8814b15ae230a1eac4f710f9006e00d89ba81d311440748478879b0fa41d64007800a001a1e1c537052a17621e0c575006d093e25785ea8017093c00540cd819a002a1dbc4af108d055e0ab800a87432724005439b895e35da1cccca300150e3e2578d7e87172a3c00542118422002a1c3c9ad001505ce0b9800a86db30f400543638e3e002a1a7c97700150ba6174800a869b14d400543478a72002a1a1c49d001505ae0b5800a867b13140054339895e135a199c4c300150cc6257853c865f12fc005431d8a66002a18ac4af09410c3e24d800a85df12bc177430d895e134a176c4af05d90c1e260800a86070d341a883a685f314042d7414b882e0ca2012c0d30165008e20f86a0800b0c1c39c82f9029600143a0858b0e12232439c802500460c0c364414b800a1ce40a58734860f1cd410b8738860731e410a42f984361cd2163c14f15e5079e1bc81e10a9d06261348cfc82eb109c45d400b80161f7a022c435008901761ea83aa80171fec10b800b10f620ac009821b0f01002e415821d113a002c44f805d04321e8a005c00b112210e40f385b2804f004c024400b9056087444e846f02ea16ec2ba80270f02002c0b8889e8017087444e81750aea20ac23785bb001621ec01387810b0a1c244648b230f822054135879b086a27e453641759056062410d88a10f020864009887b024a087444e87a303ce16c42d98c3b02ea10d4139832d11a2140444d41899056087444e889f04361e040b8c18902e223c20f3c26b0f81035608f8b7080bb1c443e0805d022e079a02ec66d1792218c41e875300ba21ec21688fd0b5a159c27e85850d2a1c2437f8605119218c44ae84f305760ad45e781bb007e24ac07680da80bb035402e8891185e161438488c9056a06240f3c7df0f02086c3fd40d583be0c9c4b9405d8fbe017406a8089081e16a42ca83031029017644d87df0b021f0406a840f00ba1c5448785850aea35fc6bb81e711d901763e081770b52274c2ca88a1102a097c02e87fa81ab0ab42c082c70aea35fc6bb82f901a90b1e44d87df02ee0ab42c08863107a1d4c2c287090dfe232447184f3179219b4163881504be0c0c044878114da045c0ce82b502ba08fc37888a08607097c3aa88dc858f161437f88e317921c244648863107a1d4c2ca8b6d117a13f44958b6f04ee1e040bb83e70b2a0be43ef8089058d0be62c085751afe26fc6bb42c78b0220f42c288bd0e121bfc09e84ef1192238c45082b5056616a408481d5081e27dc49f8bf7065a135c297855c854f0d3c16e429998ea19b4190892b0e1a1cf205bc0b717f50a162bc87da84e307fc3d9426d874e0b641384263839e1f3a127c53319c5089e63b8a39030507fe2828de083cf11845ed41d38b7e1bda0e7c21d0fd507262c884f50b490236092808c836f09e409ec58f006e15d437e87090dfe244c46488e31486171c15981370a8604f2030c22700c106961cc803683270f4c17541918b8a172c0dd8c4e8317109c5274189824a109c0b88a53178606ec2c587090dfe1c1c2fa88e30d8e2e5c51a8c6d08fe2dfc079806713a9061603d80b482e3198433188e3121e30bc2c3415d8aea161437f88e30e1223242c784f30cda1a9445e414b843a253a0a4c0e71ab1040e2bb890b18ed03561e78461078e040c24780f701a9050613187b90b6610d45824135853a1fd2088c11101af1e3409a821d01ad04d6088878e824313dc642402b88ce0504015411181ae089c1cd80d682070f3c55d40d783261e9a06ac06f026502361b98a8d188501c61e9871f06c501861e9858d0992325202ec29d136226842e985330391013e27485d0808b2c144e085010f8500ae23383c68027004c01580450eca045c1db89c913d10116009802b115600ac0098045043a1f9a022c0130056200a01dc1d3030a058c301402b808a045c01d802b009e01740468061044e1f743ed8d31071a01c2046c02b009e011410e87dd008a0234265802b009e017410e814b022e00ec3ed87e5071a01c439a81d50f5a14242d7855d0aca14bc1a3838716262974553408d809e011402e821d044e04443ed405d808a023403080d501ae0f742108083022e0174560866681af108408b803b056a199c3638d610fc10356030802b0fb90236027802b008a089c03087dd08422b9c041808d118e0e8c16787d2811b2b9c3e9861d17d61e32030c045043a013e015804f0106045c01d87f908421fdc18682b4809f))) (q (ReplayFast.packedGroup 6 0x4dc4e985c70b9212dc1ff833f0a4612fa005c00b0f7a00140c9811702e21ed439785770d22235438486ff04e6232447182570a961f22005c243032605c41f181170f1616043da872f076615e423a858716e2075c0ee87090dfe1f0c46485f512ba238c1c288df04ae1f242558149001600a40bf82ef0a760c5a24ac21b0f590c1e3d6821b0929064e30687ac82e70c1c0c981728c1b20d43e2460b886a0e9a304c3cf078903f607e840c8ae7133c2b9460789fa131a29dc4a9061a0b2c29d46038c7e12f22b9c03907e215ca2ffc40708c517e61fd85b68abb0f3c2ae42a1825a04a402a40f98ba217541f782a103a203e22fbc3e708bd17c61f1855b870a1162172c3850ab5074e48981d305ca2f9c33b8597097d17b649c877104561d9a2f5c1df1845170e1f285c28bd3086440145e79066179610b88028bbf0e1452c45db879e0eaa2ebc5951a3117364ae8c9a8633133c1c283188b870fec60a45bf87f616ba1ecc41707b20f122ccc5d307120fba2a2c52f17b610a42d1453b870a0c4a299c1350fb10cf620e833c826b04d43dd41c7838e14ea1eac4090b5d0e2e51c8c76826b15142778135188e220209ac7f5042e20942a283d50b321fd409a880f0b2a22cc43f854509de14cc18e85d1088e2ba420e84290b460e241c08a0307de0e2a299c837110606dc29945bd8cda15622dcc277182d16ae33685a909760cfc5e484bc8b33151409a880f116621fc2ca85770b0a1bfc47185a9067e19b438488c9057a1fd43a4883704321e745b684f30ab32f2426345458fea15142ac8881026a2ae44074559988e0ec61d888810a1221f42ac87f504321e7410d877b0b161c244648217120a20921d8c135101e16541d88d7b0ab315143fa43b18fea0ec42a2c21d10fd0ec609a880f0ab222e44418595139e22f418e85791b2a21da09ac13517c6209209ac1351106097c3a48837006e0f041d888810b3216cc4a383fd14fe103c219887d04e6161408f88f50dfa1c1c0ed89130d8e15121d8c135110600dc3a4883700921a2c38486ff1192238c12b879d04321fd212bc0370a7a237a09ac257026a175212bc3b104be1acc12b45a383d615822cfc12b026201522ccc25f0b31167655585c48907120c2c54599910216c461d8505140515ce1c283168abb105c1e245598a16140c5014481899e12022a5c4170ba914f65e4815c8a7311641c08bf885bb0e1419983d705d211ac248845905220b72235c131025611aa29ac40b086233e2299c68b1105068e1748cad0666068a292c0c300f6036228ec8a7002620cc4a887c883fb04c40fe82c28a371f2c115878e8a330b5c33884b4806b17e401a45139502122453e450f8a0a1d3a27dc40b08622c1a004c0091bb113b620e832c87bb178c257430b86160f72126c30b04990fce18583f287bf0c2c1ef419186160642274c30b0bbd0a66185829882bb0c2c0ae403b861600ea0b7c30b02dd139e18588c280eb0c2c03a437f86160dfa26ec30b18f5136618588b481730c2c05c44d78616313a141c30b0505079618581e489a70c2c67344d1861631421cac30b07291336185860289970c2c30844c986162eca263c30b125513161858b5289870c2c2ac431f86160c7a260c30b0bcd12fe1858674897b0c2c34a44bb861617b225bc30b0c1112d6185868e895f0c2c2f444ad86161b82255c30b13a9128618585f6893b0e0422c449b810630b42c144999746260a24bc0130ed912563b480130f65124e22d830b0d6e1ad433c8d010ce9120e6e284788617120c185886a89230ba41eb831083470e141f1845705d20c3c6b740f58862117c00383ab00de1034044820b01ea0324099805503462a4a247c431065912361c0840b08b90fae1c483ea89170ba4656406f88be01bc22e4489882e2f6a243c40908dd121620485b4861700142bb830a89071f5410e87f089030e142b244778b6630ec237c433065911b61fd85b288d701540f7834d0ac50fce27b83f288d315fc1ac438f8af60e3a221c46f088510fe237843e87f311bc1fc446588de11b2231c46f08d502a624b80a888c31254054445f892602a222ec48f0151116624c80a8825b04b40544131826202a2094c129015104ae09580a888af11740544433886602a2218c431015104be09780a8879f0f3c05443db87b602a21ebc3d701510fc61f880a888ab121c0544449891a02a2222c48b01510e261c480a8888312240544385870a02a221dc485015110e624180a8886f118c054442988ca02a220ec45f0151105e23080a887030e04054440b886e02a2204c43b0151101624080a887cf0f9c05443fb887202a21ecc3d901510f961f280a887c70f8c054436183be15321aec28904a10d0601882fd14921622185c90b06ba0d84258419386da064c2c6421188fe11e4033844882e708440b940a9815235f20c0c58919ea1bf2054c0a9080a2252054c7dd07f61dfc3fc8217105215dc05487a10b0a1c2446487bf022e0aec15a81d704e60604409825f06810606185857701521e842c286ff11c62f243368709119213cc2ca82bd0302273a202c5190fb90f76463814b0746238c0e482cf07ba19d4201c1610cee2dea1fdc21b0ff10fde534858a849b093425a84b10d1e070c34c43f591c6231c2168cbc87e7161437f895d11c6129425385ad06421b8400b842d1bb9) (q (ReplayFast.packedGroup 6 0xb3c463895d17a201c2045c031059e2f9417f8681118e25745e8808e80e3023c1ce4041808203aa027c1e9001501061e180410b021f3c00983a10fb2013c1f283e9011a1f4a027c04f0b021f3c1d08041011a010402785810f9e0e843f080a5047634c4270808b09ee0aca020c581074205cc52a80710082013c3b5878d0b020f0c11d82270f9e04942dd873306ea206414e85d5088e31b406086cb119217d40658bc286eb04942ca891d0b52111c38d85d5119209cc477422794aa01c4213804080e7131c092803109ea2f2438d87150bea24f466480b3094a129c5d4807305a20e2c00d407194aa01c43b5417381d60f0c3e783e10fb60294488801304761f641f283e90fa61f3c2c081111222004c3ec81730fa200c417081250e660dd41bb838b044e2bec0b0816305a213321c5c03102a2054c266803b02c60e2a1bbc57f01662eb430d403b812a178c01d437580ae0dd41f7892706ed00ee04b84af03ae00ea1f0c3d307c21f64209c0130ed501063b5804107ca1422020c58102221dac209804085e707d40054041809e00c417887d90b1a0d8c17683d90fb60b842bf87cb001614ec29e85451626102c1c0848d05e610a42e985170a6e12c402a86db00821a1c50983568a8b1074218806f07de175229ec52f0b3208a229dc5510ba210742858503162501c63f2807108261f641f28c7d0b7e32d42808db280e301c43e9804f07d214263ec84138026104a038c7e512221e3403887d900261f3c4a8800a80e305dc0b982f105da02943f2853b00e23034083c509001501c6589852f020e174c1e98d4d00e102363c681250fc234c42f5808c8a7710f42d7850d8a1a002a270c7e505e213843e78a550ed6004c2e187d889c31f94270843308122c4c0c4c189001513863f284959322002a209c3c30f9d0dbe12d800a85e7117411484290b9e1074589850b0b4508a62818544809f0f0c3e985810f9e00dc3f3899b0fc2244469887cb009e1f9404584f704521dac159c78d0ba6145c2a482f30de9022e3e78581006e1f9c139829d0f9a16541b7404f87861f3c2c080370fce022c027808b09b60f0c3e78581006e1f2c114876b0b1a1f9c209827307de0a74152821300ae1f3415985af08f7141400542b3888e0f0c3e780130fb21f4c488899b1a621f843c687d1081e0fec09285ff05660f2433086630cce0c1431586450d8e0eb42b5847b00f20dc406c80df018a124601f84638c0a12f2209c08b0b020f0c3e78037184e1f9a045c3c30f9e1f2c114876b00261f642098b1301163132209c97f087a0e9a1ffc4ef07bb1ee400543c384461f2a1aac38506661242134c26900150c5e12d82691035019638386870e1217d401782fd00ca02ca183c77b079e1df2093c44b1895044e0898127096d05960e08164820f14bc0838bda85d32ccc2734025804a278a137c5930826293a0c9c1930b09093e08684c680b7049c02d401585ae005400780b4836f161438486ff1192238c27985ad179219b430341078ba6041c231416f8b22164c25a408f8722023c0b7400b80161eba0c9c5cd0dfd051e1c283f10151002e3d68217001501161e1859f08c100a61e783a680171ecc18387bb00161edc01487c7092a1da402281470326294c207868b0e0e1a1c37f88e30e1217d446485750f6a1cbc46f827d04f6045c14c897309b200bc03389290169051e24a876900521f1c3d9804503261a2c38488c911be1bfc47187b50e5e14f2022c00b0f6e064c24a87690f6600a43d6872f022e0114137824304321e2c2c587090bea25d427080cb837600c40ee81490955011624a87690f661eb408b800b0f6e064c10c878b0b1600c438488c90bea191c46f89eb016609cc03c8091041e08540a78ae280531eb40db87ad060e1eec3d98193001600a43e487b70e62162c38485f5019601e408b80448197064c3d9858b0e1223243d680cb028e083c59182610f61032e12781930f66162c38488c9062a0cac59187b1126a032a16dc95d197500a601481b784361da2014c7b7032600a42c080a5036e0fe42c587090bea0864497878b00f227b20dbc3fb08da16fc10582da80531edc39882ed19021da4014855c808b27ac10c878a80530ecc0c9858b0e1217d4464811704321e2c4f6803109e6283415a807b016605240eb80b88017064c00585770e61002e1aa80070f660c1c3dd84950ed21eb4005811704321e2c0c981b707a22dc43e185890e121c1c46486c7008a098410587b10756313401440458b6601142d841b782721ef43d687b3092a08643c581930ed206dc31182e8836f002c3d683070f761ecc24a82190f16064c3b487b5036e188c18b41b7822e064c3da872f04c2082c3d881b7141a162c0eb81dd0e12133446489e516de01ec1ee41b787f606da18bc117041e01e40578115099a075c4ba42e9822e19ba014c117081e0fec21e88f11a0e2c8c23c82731a421f22005c7ad04321ecc0c987c7060e1eec24a87690f6a1cbc3c58171022e002c3d880290b2a0ba43de857908ea161c34d8a4f03ae077437f8277083610bc471855885d316541f187b303261ed43978417078a0ba42bb8691139e1bfc46a897311c609dc13a81dd0b55002e005878a836f0f8c1d5402983261f1c2c586ff11c61c2446486fd12261f242c785750f661ed439787b104f206dc5b68b6f1702) (ReplayFast.packedGroup 6 0xe4c355807280c319844718801183228ca02cc581103208d404b4047846a018465083d3043a0eb42c68d0906961354221830514c900f60158933000d00ae2c08235000a000c003815b043a08cc1058047007a00ac64a876d03a60bb40c88818807b001c1058233043a053424f815b027200f2023c307016e16ca01ec00518c6160411a811100f20e5c00187ed0fee1db409280470b1a00f41788c7d0ffa0f7c40083071aea16ca01ec0030fee13543f78d1f100200f42238058808f04943f6873700f2160401b83e9074a1fbc0b985b313da0b84400861d06ee109c06c88e3012a1aac02381c909a500f600185d50ba209cc0e883310aae15440d7803d1002047c21388e911e100ae1e98c9505da00ac13640979002165404b811081eb077c64e40b788f60fb2001c00301760f9410580b706da24ba061c40b065902de00183ef043a20042c085ab017608cc11a822f0006097c40c820b039e04442dd83e5043a165405b876d0e6e1fb404b81170a7e31f43f78173008e0b2c1d484fb17b610e4114404785c215fc17d8ac715f619fc340809502a2054c1c588d712ba178402384b10dca26d429540bb845e073c11a81350026379a001c22f046a000c236837d03d207fa001cc010b5602ec09a83e50186160400188190ad6001a061c41d01e9000e2c082350b52044405d813507ca08742ca800306c6025e3b6857d0ff9000e2d485950b0208d4088821d0eda15f42d48235043a16ac11980bb026a0f9414d876d022e1fb439b85950b0204443fe8c7d0fde05cc170800304e6025c1078079016a309c31084fb0c6e284c1d34097841a24ba001c2e1022e15fc04b8c77000605840b18571018609140ee82b10cc6187c3228bc10169091617084cd07160b4457d40c3985602ca04bc6dd0db623242fa8687056202cc17d82fd03ba075c01dc097059a0dfa001c2e10afe31dc258816102c600ec122824701860314001403b822e196432b861f0c8a197c33780b30562077401d400389be134c001815315f50a6e2d580bb026a001405bc21d05360f942c687f707b2105c184830501520f1c05b83cc85370bb42ae87f68177087411780bb00261faa045c08b00e20dac30e829b015116ae2c0821d0b5200dc40145a9845e073a2d2c3ef08d9168e0188a248b33056c00344cb872e14ea005c4cb001507fe0ff800a866f0cdc00541f583ea002a0e9c1d300150c5e18b800a8a1f143c00545978b46002a2b7caed001508a6114800a87630ec4005456b93f2002a0abc15700150e661cc800a82db05b400541418282002a2acc80d0015152e4b0800a833f067c005454597ea002a0f5c1eb001506860d0800a8a872694005453d931a002a0ccc199001507de0fb800a833b067400541b38366002a0d7c1af001506c60d8800a835b06b400545038a06002a285c50b0015056e0ad800a83e307c400541f383e6002a132c265001514ee29d878304361ff229dc87d002620b410b87fc84bf097c00545099326002a282c3cf078d13863f082190ff9066e0cd800a835706ac005444b8fd608943c940cf889615d42c186fd0dfe1c1c5b188c70d8e2ccc067847889af165c58844cb81122634003426b889e1e1a0ffc26b188e16cc21981fe82d312a40b4800a88d7316423e446986f6118e25d869c889f10043b641018202002a20dc0df0ee110061e186490f090fbe135800a87870f0c3b883e1842e1daa1e1c76b06fa04f410c876707821e0c0ef864c86770cec00543c19892002a1ddc45708bd0ed60c48486873b117c03780f886fb1dac1bcc00b188e09ac2d98505090d0dd61c2833308d50cfe24385ae866f097c19d4307988e002a160cadf00150ace19684091479069653d800a827b15dc56440df827a1dbc13c81a501bd04f609e878701be00dc02485bb0d161c2446488f104e60acc2d982c10b6104f601b858f01be0f040c540df806e0c1c3c3868b0ee6037c37e89130b1e336413d813c81bf0c1c3c380370d161bfc47181370e12232419b82bb056a075413c876f09de037c0054337860e1e1c01b858f0782293c20d868b0dfe238c09b833f0e521dcc086811b09ea131a183cac9006e01241cb83c10b061bf437f88d7122625741ba878316961dbc0058935066e0f8c1838a150ee90dd60248371820e16fa1a9c3fb130e002a19bc3fb0bf22bb42778505065a1294165860a85671e2401b811f0d161c2446482b504f224d43b740df8ed6264c36440d986e613dc4ad4059884e047c57484790ada1afc3548468801304644f085f30d8e02d406f80d908f211fc02c8009066e100423141bd8a9e06f42a3425b8aee12c2073c38501cd08ee020837c844f08943e541fb8b3a160a03bc51f06e60de41b886a911ae244c0938227121a172c2e281630ada165c26b84b1097e01dc0fd42278a3e0dcc1bc844d08a2132a0fac1f504b60b0a111c77d002621da0f4c0130269074e12f8007033a1b7c221835106a606ca087c581006e043a0c8c78f10022d6c1da41739a361e3a075c40f0bb501de227807681cf0a8405440c1889a244c3548be7024e172c2b7856d03a60eea047c4f909e2162c38386c70d0e1c2432386fd122615d41b9803105fe128c56c85431a4e078462e85cb01ce064200dc09b0036185c0b0867b16f5023620f85a480831f2c2c080410fce00dc11187ce80e3)))) (q (q (ReplayFast.packedGroup 6 0xf62e8803c877f175401e43b78ba600f21d8c5d900790e96214803c868f0d1c01e429f853e00f214bc29700790a5614a803c85470a8c01e42a5854a00f21cec46700790a36146803c85270a4c01e43938a6e00f21c7c52f00790c7618e803c8717173c01e429d853a00f20aec15d006d0dfe001823e83f715d40fd406d80da00da0c0c57f0301039e1628518806b0fc4073400f801e00d21bbc58f0b8d0d662bc8358860f0c1c01b437189de0ec21b6c43312750d8e0e98d9686b7000c4db4027804e14ca1aac04504a50d4e1698468869711ec1f7850d16250cfe0e9875a867b145c55a803c8663107401e409f813e10dc1e3431b83a62102185c43d0add0c262cd857517c209fc2e343078aea2d32024c53304761c1c36387091192004c48b8447009200f44d488f0833700f40cd86ce860b19b45e48d0d092106e64828ab312e500760a7817f0371006600c801d03050be620b803c819f104406742b986d60d020f6c3e703d90ace01e88a3067a365a14dc8a3009600f41c485970aca0ce418e425587ae115c05442538a761f82123c431018508260a9883083f31fd43fb80e10ed907b621883aa839f0a240fa419183a615942b08339069903360668240808b0114219819080db15d44b9404580da0acc28085bf0a66011401e85010b7e009c0e3c3c10f9d03e62cf84490a6102fe0fc848080db0624159404580da03e428384ed038e02fc02283eb0ba9071e07c850700da11ba07cc06d067d02fe07c83d5017d04b63c980130f3903e628380bf817e01b4196841d08660e7205fc06d01f2107405f80f9080a16ba07cc0f9088a17442a985ae81f3175403680f903da071c230812d039e0dc441241cf872e073c03681c7009614fc2d788d916c907b607c806d03da004c1be812d090e11820f6c06d020e363c29940f980da121c07c8460838f10cc2048b1c80db14bc2e885010b7e14bc24481d3085208244e68561038e07b402a806d05f2101418782ef0672263c18942098a0210e42d741af80821f8a0d3c2b90fd5019601b882e80af094c12a824707de015c5b988df0535015e3d48309060a1e7413c803d0f1e015c330866311c6187c487896f0b0e103c2bc879f04360f3c20b85db0ece0f1c03c81171669015e3c7805704361d9a02bc279007a1cb43ca87a904ee09d4032879f0af2161c37f88e3053202ec139878f153e22fc27787090bea1654527840f04860c143ce811708ea075426c805700be02cc05a809100f2085410481a7035e25a41d740658f1e09e401e827504ee1ea42ca8309060a1e7410d855d082e14143b38091022e0aec0328587060e1c2403c8c6080cb0b7c39689890f2e289c26c80650b150c261f787a902e20a6a183c3050f3a175c2ed430584aa004c14dc76704db086c3c7425584ca1e4a129c0030f4d091e12f8790848b0cf401e415782ae001a11ac269031211da119c21f1001048e0918cab016900f601e87e6845f01e45f4405987fe286a01ec5e7077e01643c4803d114e17a45c787aa841715140a78af3041508a649c878c82c7167c0fa41278a12001a03bc91311ae15dc28f8ccf00ee049c0b1854d135e07840be84f109f213440a484c6843b0744150420b841a0eb20dbc50b065900f63f3803d022e179a065c07b04a902e61e7802908b20b2c6cf403d908a074c455853f0172162c37f870712ba1b1c065803d063606dc212847f06b6094a0dbc0cb007a074c45580b90b161c1c36386ff12ba108c23f833504a5032e3f380cb1106082c0db88ac8417136c1f781071ad506de0e988ab0172162c37f88e3084e0722065c53f03a622ac05c858b0dfe238c28e88ad083e072201ec1d311561f9c05c803d100605c410b8832812703c422d403d908a14fc0e988ab0fce02e42c587090bea00f418f86e309821ae438386c70dfe25742f487ab0ec613fc3378ba909ce01ec04a8adb13d602bc274809308d500f60e988ab017200f4456858b0dfe238c641403d83a622ac05c87e70bd21eac29f851d110610542c587070d8e22bc44780cb00f200f2065c9eb15820f4442a4095812a01ec05740b98fce082c05c8353115902e63f385e510661f9c2f487ab03a622ac2c5870911920aec0eb8b810dfe238c33688df04e617d410580cb111e2f2405c885503460e3c0db8b6f014e207403c825f0bb6068429a40b9806227ac059814900f602e2065c5e90f56075c0e988ab0b161c244648b810dfe238c33688df108a1d8c2bc80cb095612ec2ca8a4f0b4e10bc27a84bc819709cc38485f5119217a43d5876316de029c40e80cb00f2097c42a81a107c614d41d541b7908a1d8c0db842f1775082e44187e70bd21eac0e988ab0a7e1474456858b0dfe231c38485f50dfa235c4228763010610b466289eb073e0e8c44788550ad20b2c1aa82d3061507a60f8848081430bb405041d3800601020e7c29d00e5064608385ae82a71e1c0098880829b1dd40098848821f0e0419640d9843e1cb205dc4e10f4902de1c8807f073d025e12f82651009000e00180ba80e71fac030c4970fe9016610d8802808f11ec1de40038b52000c087403d8a7a001a015c47b0659000e002802b00060c1c29e83b6800708740028003005600f4023825f0b02206411a805918fa08cc088806118c6200427985b916da165439b87ed0fee1db43f7817305c2) (q (ReplayFast.packedGroup 6 0x117c10e83be87630fc42ad439f88da1ea21afc37d0f0d0c1e22c845f07120e941834351800606ba1a4c2f901520d8c1b5851706c10cd6131882e813b0a1404e87ca8657069419643258af20a1417c83ca862b34ac0c9430780aa0a7e14f83d882eb047c21381750c3209bc52784050b220cd427442e389de02fa16dc04d08b90b261d28034813b02741e341a1853a0682094c3bf05860e9402740c987f60f9c23685bf126a11ec286832d0662103422f812901910afe00d8386855711840268560852b0e141f185f108ba0afc22385610a2e07ea148c3b7071e0c52147c273077d098609385a681d715d41e3809113ca2a2c03c80ea804b01143f281af0a2e1f340128261081e352c4b74261808a1f940d7858f0aea1184223859d0d1606ba012c3850fa60dac02281af0fca145c13085750b1e1a2c37e87090dfe244c2fa88e30b8a274c22387cb081e117c110821f079e1dac3c687db068200c41dc80248363010c0d84261835e0bc428b831d05da11240c087da84b706bc2ba82731486111c2308389051e1f2a128c32b064a110c0c487cf023e0cac19284430b4200ac1c7830f11a60eda119c119090508be08c84110b1505ee5c4866e808301043e983f906e60ecc235415385c6096a0a3c293076d037e0158233106100ae06f87e501be00ac01340cd806e16041568273019a1f2a015c0370aea161438488c90dfa244c156802b0f9a09e41838b2311aa23c4223841b02120fec2fb402b926a00aa0a2c0910691037e0a28153028e009c01b817b04a2162c38488c90bea098411788f1006e01141fd83ab07ce037c08b8b2311a2205a130c8f1008a21a44274251806e15d446d83ef004e0944130830b0659098623d85f884a3009c1fd803706462fe41f3858b01be1c24464896282f7051c013826100570c2c1ee8c3f005505160a98147004e00dc2ba827302f60a443f7878f1596098412885850e1217d41178144852309cc6f18279004e00dc2ba88090f22161438485f50c8e08bc1f78290845f022411780de852309cc107821b029e037c08b8255806202ac5ce4145828a083a0bdc273028e0864505415382a608640a38153000a05ec01b86910e1223246a782ad11de08c420d417b804e00dc2ba817b0b09054e0a380370aea054c2c2802702f70fbc2fc84ef07f60f8c37f895d18bd054e01b814707de054c06f868b024a1c1c363817b1866241a0bdc15301be00dc345870911922e6400283ef02a6009c0bd80df006e049434587090bea2e5c38286850dfa1aa42ba82c90f3e204403b8889000e15ac08384350ab105ee01b868b0e0e0f44097807901be04946198ac082a7002c013414782ce051a097c20f075a053c0974147806e15d42c287091192051c46f8786824f13bc093414784f2206c13980850675005600a84a8825f0b2c47c40c7808a08ca058c291199501360268153018e13bc2078a970162054c2188027080e0114418817b025e051a0bdc153018e13bc2078a970862031c277840f008a1152058c431018e054c277840f008a02c454b8454816310c40a980c709de103c02280b1152e2202058c153018e13bc2078045085202c454b878681630e140a980c709de103c04180b1076205ec179856282f72a5c02287a90ebe0e1417885750666162420b86fd0e121bfc6ab825511ae17d44638bd102a2042405a839f02f628fa058c0c702a613bc2078a97008a02c43f24153818e011416d82ab07260d442038431006a0a542338152852b0aac1c982db06a2101c01a8431018e02c41c287cf052a07f412a87f5081e1f6c652876a86a30aac2aa85510bbe0b6a155c42300990a562cf829505550b6e281835106be0b6c05887d285b70fd406384ef081e11942c486ff05b60b3c29944658ad214cc167896488ab214c44082cf19221bfc2c4856912c9112617c860886c70be401e40c786a2074c06381d308920d8c0324449880e00f405881ae88770a341df436388d206ba155c43b0556167a1afc423065909162bb85890dfe231c0fc4105881e041429984310a9613bc54b8362820b04142bd84ef081e0114122858906be1122122c4ef081e01140e988a910a2163c4b54105848a13bc207804503a6085c082424586a20c3c122832c87eb139422a40b186a2138c24783f480e300c403882cf0c3a1a0417d8bd701610fd609a846507ea11a60e98445842e1ffa1fac46908ca08b410b84ef088a15dc3b680830b060fd437f446988ca085c022880088cb0114234821b100211a410d81d30ffe1194222c4ef081e1112234c4e306a213bc2078045065a10c409a843708520824233c31d08cb15dc2778a7288b7354c1df44298836004c214445586a2123a224c6ff1872214a222ca97063910de0e989ef002620ba214ca971061108e203803c883b0a5c14a80548763133c1c2893686bf163c54c42ab87260ec20fec293077d01361a8835e8097013402582ab03f9105e54b8a09111904163ff8a97100103f608280fc88233714483440592b2161a1ffc82d008a20c21e3c3cf05f20f1a1f6c44701220e1a172c33305c90f3614e83b686070c0c5fc40478b66011c2d843c9879204141e643eb8a2e0ec21f4c29d16bd0f9628b803c87bf140c2cb43d987260eda1e9c3e308aa15841e9856487ab145c0c0831c87a70ce418e42ab8b760aaa1e6c5bb08c9) (ReplayFast.packedGroup 6 0xc741cc403d84321faa010c021007a1d9c096878d00ae0e7c01081d30f4e1e4c01e8767025a1e3402b837f022e1cb402880bb00de022c3cf87910af211d42ca8587149e1a6c0dd87090dfe103c13b85f512ba136402f80b500f20ebc163820e80a31e3404481cc807b008401dc78f04361e32019c47b16a1008602a803300760d7c035802100ba16945c788a500de223401e838f07aa0274028403d80760084035803300ba16941af8055010e2e3c01e88a4810f00cc0434055806600ec010805d00061694454403b80d60084019803b00ba01540438099014602ac2bb831d007902ae0358021006600ec02e8055010e026408b80a312ea07740eb858500a6235437e87090dfe09cc46b85f511c619b45e483b70a2e0c7400f82670966131c0be81488147045c41f87570112205c2ca80ab03ae07740588579014502c62ca858500a6235445e86ff04ee13d4471866d098d02ae08b897308ea028e075888881331dcc3948783027a022c2c280530ede1c2437f88c911c613cc15e8b6d0b79021e1bf805c80ab015404c8087053a097c28a409983be045c0dc4087827a0d9c3b7405583be1db408b847512e61fdc2b380ea807701ac019808700d600cc4f78117067e008402e80030ffe228c037888b013200f428b838f013a214402a8c4503ae077436e86db0bea1a1c01d409d87c60e1405580a2807700c41708b57016600ec17e403d807a0eda02ac003114601bc44589ef022e027413982a505460ac402a865f0712235c01e8517071e0e2c622885107c6028e246848f08b900f615182a500aa0e2419583310079027600188a300de27bc08b83b70a2e0e3c04e86dd0bea191c0518851077e02ae19880c300d1028e01880ab0eed02761cd888b11463114259885102be0f8c1c282150146336c1d280a8813300cc02e800311460acc18e82e5076e0a9415181eb05360152045c29d079a097c18e8d450521021e043805c81130a7419b408789ee000c0ef87850ffe2414330866511c61a1445f85491032145c1e6405d835e00d62c082408067008401a8033011207b40b385bf069611b2019c03300d600d4010809d00ba03ec3f0405d83be161438286850fca11b42df84ef0696152419883e4806b00840358033006a02241f3821b02421ff40438a7d0a2613ec02e40878fda1cdc2c280530e121bfc464895d11c613cc3368bc904161fa415e8b6d098d01fe403873b098d014e21784fd117500d603580330042027401a87e1013a161438488c90dfe238c02983e70f960f3414f82a100fd014e3e682bd00a501fe1c78247060d014e5e4866d09e61f343e8873316da25bc21784c6806b161437f88e3179219b438488c909e61c14342864703262de44f980dd06421f445c2824e80670d6c0d7402180d614cc009802106be00d43c189ef006601ac2998013004200d43c189ef06be10b41fb814d070a0be41eb80a9021204f414788d4806710b41fb80130e521dcc1118579141214444c18a8b117601fc04382d309461c2437f85930b2a16440b788c90c8e231c273876f0bf613cc01981f903060f340b0831c806b004c1af808b086d008601a802106f2059a028c85307de16c42d9843300a5008601a853300d610b41ad808b04a602641f8838500a202c42bb869111761bf427788d703d6165c28b8393054212c4010805505be0c4c15386f881630e1418e833305ca158c277804d03aa2fc408483b0813310b41fb821b0fdd022e21683f703be13dc07a88bb0b5a193c08d810d0ace1c6c38a89191192191c49e8b7901ba12940e28352806b01ac04582f907b600d40d787e506aa08741b183bf081210cc0e88b1305420d1c1a48a410d2100d61ed82f90a6610b40d787d107ee1f4c04c88bb07e613bc01a8252813315dc19287ca811701ac299808b035e160404c87e50fb601141aa89831a621c24382849911921a1413983b7077e145c223836104b20dac16f89f302120fc40228459090e02c4186834681330a1429987db013203f612980fb808a1f9204cc38d0b0a1c2437f88c9118e1f4c1678b490a22034c4f9408b8a66022c21683f1035e0a1453587d2811714cc21681af050a29ac3e887db0a2222ec3e983f3059613bc1298035070a0144223859704b20e4c16f8098806b0e1402880350726165a035c7cf00d601c60ff883080d317c41c280fb02660cc4034832b071e0cb46b6850b06ad01ae1e5877100e214cc045806b00df0be41e383cf091a06a4196843101fa117c037813283530e3c1b1406b81160f2c3b880710a6606a416483e3070a17c422e80fb066204cc035832b071e0c746b682ef06250cae1ef832a85930f2c3b880710a66022c41383350352098c41082c907a60f5401e43d3874a0cc40f583d30a0606da180c3b901650b2641083350af2162438485f5075601e44f581090a7106a62058431065a0e3c01e838f074a10e41ef408b87961dc40388533105a022c20781a9104e0be422483cf00521174037830119ed06a627b83350f9e098c4c186ff11c622fc402809707d208fa045c4f7066a022c2b38a9c811729d419a4071885a020c19a8a09104e0be440f873f00e220841eb808a80e30be4038408b866a0b244168a09104e207c39f808b10420e1405481090b161c242fa81a8859313dc68b405180a20b221e5c7cf04361faa10ec2f906c6))) (q (q (ReplayFast.packedGroup 6 0x283427984bb04e60074339801480bb071c41640358016008402d858b0e122324632805b001600842c587050d0a1c1c36386870dfe257438485f50022017408c803507de0224413808d081e16dc2778271073a02ac6ab84a5029e0b2c107860b00f20f444f588208157209c245882100620dcc4ec8c5d0166153c0de80f103c21d1a046c1190b161c1c1198a23088e208424583d118d604ba044c1190b161c1c36388b102f60e5c39f86ff12ba1c242fa88af012a02242db84ef1752129c252814f0bba168c10740898e7e0e5c40f840f077a288c26d84e701ce05442544035814a00d202ec81f00b6002c010858b0e0e1b1c37f88c70e1217d437e88d70a6604644588083140a018c2108afd166602bc4108827046615a404880e3088e124c1c3405b8016004419a80130a6606bc1f7800302d9002e008805b0a660174005844e80bb004402d8533011a00840d7805d010b1f840838c0d0b5e10f41288b1280bb0354010405b811a0044010839700ba27741e0805a80bb0e5c046804900410046010801100ba1e4c3d4878d000605c43d3405d80ba004441887e500420494421875f000622a40bd858b0e1223242fa8801011202144ba82b517022dbc5b68273095e12dc338801502a205fc0c285e0802b162c38386c70dfe257438486470bea0494009801481131f9400188a90042162c38386c70dfe257438486470bea232409280130ebe02c440d88f1057a25d45c08b6d04e612bc00e8671002b22dc12a8015084a063a02ec01100ba00840b881af024a0cfc18d80ab0112206451a871b11922e0415e8b6d018612dc3008a350e3618c421384f509fa131c06280db18361c4a061c125084e28d438d86310a4a23245b68171067e2e0415e84af0e2a24f418d8ba90e2e288451a40b1853a0cea055c0030ffd017600880a50042098c19a858b0dfe1c1c47186c7146a31b44028447047e0a741df4023884e04642c587070d8e11fc37f88e30392231c38485f50106281402e815902960454274401180221d9c136878d0023061c04680210156008c3b9872913ba04f40088584804702ac10d876d0156008c01089dd0162109c54340b18b321512055c08d004206bc3e887330b16004638486ff119218c44718427023e23c433681c90576314c68681d7098e03b438980db00220c12046c3cb0ee100a60e987fe804700a4046802100461d9c10d8048804700a404685330042170402480230436082202dc0d504a5008e024805b0b161bfc463841f0bde238c01182cf185e05d2046c4b90ee100a601080290fd6000c046878f100214cc20f87ff0b161bfc38388c711c6056436385ef0392047c617847f14d609bc30c84e8811b0084014878f0fd614cc400805b83be107c64384f713ba162c38486ff0e0e1c1432388c711c60564363868501ba17bc0e4808d148e016c2a4816f097e17ec5cf81c3098e044c23c80f311a100a601080490f9d00860148235004100a60148021043e00a4010805f84561f2a014c0290042017c054c2170fc9017e0148800805f085c3c640298156017c0108029005e07f4010805f015600a401782170152167c05887e08153085c17c82850662162437f88c70fc21f6c0708533028e0e3c1ea8b130fa60f8c045402f804200bc1df80a50b020e94198804f00de167c22087fd0726165c1ef850b160d028e1ef81b680df0b0c132823c805f02942c08021052e107402781310ffa0e2401782ab0152118418e804d0146159419c83d7048900be1c48331071606941ef8b068053017c01084f700520a4c10b858b0dfe1c14471868500de22fc3e6836f0a8600ba014c05f00421f2c0148c19144d02ae01080ab07c21db2058c393028d02ae010822d0139028e3fe838f09f5027611087ca8117102c24e406f83aa013c2a483a507d501ae3ff8069842e06ba030c5dd0949017e1a881af088a0082017c59f058500a6132828d0336167c094402180d2018401085bf0b4a11ec28680c906fa0cb408b833104761c24464845a8043008401481970fc900a6034806b0116018401080a5013a00a4270806f00be086453e8117005e245419b402f822e25cc2c387091192237c0dd85f5172e1c1c34386ff11c61fb43fb87ef0fd222fc05884ef005e019c63480508053045c513858b12ea159c2b685930b2a164437e870903b6078c53a819300a6235435485f5081e0b2c16284bf04e62e5c01484b7066e03cc0778db8813b02940bb823b0e12232446f8273013a1384037805f0fb613843e983d5076d027608b823b0e12232415d88df03761bfc471866d17921c14342895d0bea1bf446b87330fa213dc1908315064e0a6425684a7063e005c04e81490c721ba417b82f502aa151c6e4852c813b064c16283f28117008404580998da21db2045c021044e08c4010406b87420082030c02100c201a4299801306fa089401080690a6601840098dc106f901860348533004201840108069044a2004035822504721ffc11283db05f214cc04584e103e2026421687ef14d615dc23284ef00a102661c282db0901022e299808789ee215a035c53300d601860308219082501ae299822500d62004118842d14fa29d427081f114d622ec3e984ef090101ae11c87fe80d3008401ec03d0f9d017e1f1838503d20134034845c80bb13dc21680831a2d01560bb844a80a3) (ReplayFast.packedGroup 6 0x1a2c38386870e1217d437e89130aea16040bb807913d6278c35d810902b601bc0cf827309f6290c05c84470fee11841dc82b880b70b2c03c80030d161bfc4ae816880ab000c28f8bd91aad0146017804580a2085c022403d86de0a1c2a18162803f000c00f803d00b601543c9405b822200f400f800300b632e43d4405b84d20fec61f80150b6900de01b8334807b007c001803d00ab00ac65c8036808b0154400403d808a00f400180df00ab09a423640518fca09a41fd8c3f176216d2022c111003e00be65c8002803f007c017826d003e1e32017c045003e035c3b3802f0f261e3408b80030aea163c345897311aa1bfc0ea827911c609843c8403984ca0bcc2f880070b3e04c40ad8199035606b42858042805f007c3c7802f003f02ec0e9800303e201540328575003e0f9c02884cf007215cc18c82df0596055c47c8585029e1bf466e818c80a3007c1f3868d044d007e022800303a6015403280bb03e2106c00f87eb000615d42c787cb0d161bfc08b88e304c22b2c46a401f8176007c26783e3070a000c02a81d300ca07c4022805104321f6c3e88005000615d42c782ef0b060c4437e86ff0596235c489895d0952129427784f509fa157c28b83770966171409d84530c060592028c21903460ecc267838505e207c411d87d10dfa1bfc46b88e3000615d409b866d1792014c27784b50abe19e4010c51702a5007e0018055008a074c03280bb03e2008402880050006106c34586ff11c6007c02d8127026d0146028800480b71a2c38488c90fd62b2c46f4021800601540e98065008a15d405d858f00420c3c0b5805b00ba0bac2c3832f0dfa145c48983770b8a09cc2238215198e1bfc471885908c21034087405d879e022c19684310775016e05d804500aa074c0018065004205ac10c841b0aea163c3e7805b0b060bac3ed86fd0dfe0cbc48988e30a2e0d341bb81fb04f6033413e845308ea014c07b8bc904ba01d202dc021000607c42c7805b06861aba010c0030836163c176805d0042086400fc0030fb61f3c3e887d305c206042918117003d008600183cf0116027c1e2844708ae07ec196851707be10e4010405d80060bb40f8858f00b6000c20d82190fb6042400187cf0fa21f4c17081810a46007e00185750b061bf446b801f0e0e1a1c37f88e311aa014c336806d09ba019c154405b80060f3c04f83c5088e110422b81fb0a2e028c2b040578b1e160c52786fd081e244c12d4055843e017a022c0bb008a000c01583ff018e1ea2028c3cf014101262ba818a8083004c088803f979a000a009c0130a6500ee53283c9078900ce00185750b061bfc46382cf0582103c1e083a301061daa009c0030222009c01982290006004c3b340338006009c0888033002609aa019c23700a900861d3834517f1005e1e7830317f212741c0812b0b3e07bc0c84013810615d42c187090dfe1c1c2fa88c70d8e251416a81190842020c2fe400d9ab6000e01080030026003400b80330b161c1c363811911ee111c37f88e3084e25bc10b843b0fd100ce00184690019005e001800d045a0922006c0030026008421381af001a162c37f870711c61b1c4b78c6d0f9a111c21d400d801a1daa009c0030026005c5db401d845a1e1a00bc00304ca00844608189127630ec00b801d13f604642078371087e020c03183fd046627942c5809301e21bfc35b88c70c2a2b5c04d401d800608b4227401788d2000a009c0130fca040400140138fca1f640d7800d0042000c21087cb080207f4223823280231f2c007c21f0f19003604e80028017108404180b705d10026041842102320cd4031823313ca0fb44134003800605dc010801d0016002427083c1020e014408f83a1009215dc34881410dfa1c242d787cd11ae232420788d512e6007c15e81bb09b2019c20240098016007400181770042047c1d085810022002410c800d07de1db4039830b0026083c2c58079000e1c2437f87070e0a127c19683430bea257436386851a5200cc05a88b10b6e0bc42778123001e1292004c3a10022047c02483970ed61ccc3e887cb04761c2437f87070e0a2324318895d0d8e1a14458803b126a25d43a282b50f9a076c1398277095e12dc25d86710c02002427884a5166e005c16b837318ba0cf42a3403b8092047c11d87070d8e22c437f895d0e1218c4464876b0fa21ccc1cb830b01621f3447882bd12ea1d140dd84af096e12ec33886010d7a002426d84f1094a2cdc19682cb002e0b5c30582f10081002625e8415018a002406d8081007d00ce01082ed00660e741b48a28806b08643e7403387f22fe200ec01d0fca065c001401d8016008400e800302e20e8200ec003013200461188226801700f4001c00b0f26008400e878d00061e9c096805700220494052872d0f2a0f041bf830b0176162c3848707119217d431886c7116200cc2db840f086a1b3408e8b5109b606843c888df16de25d4292800904ea32dc04084a104220ada019c7930f1a000c3d383c10176162c38286850dfe257438485f50dfa235c02b812500261e54277801513720ff4253814f094a083c03c8007016a04e41a1800f05ea15dc126401d801600ec3b340158a1a00ca005c00b014a016c0088021006a01740098533010a0f041f7837f002a02c440b4015824a162c38485f5172e23245c18b6f11e2)) (q (ReplayFast.packedGroup 6 0x840a884c9072201f410281e7017a0e0c261401f8c7612dc01681e10a41005e00f8011000e005c00f8003072e009c25c8221003d008615784c4803f001c00f803904d5007e001853f072e069a00bc3c30f0d00460e98010802b001c40040118ffe000c1cb802700d20cd2003c1d30022000c1cb80270002001c00a8437103e008c20d401580d600fc00040078002000c2c78397004e001c02483348023000c2c7839700020444020857506c9001e000841f0006163c5288da08003001c0d780070006000401384690669001e00080070fb2001c0008134800f001c0128011042e1db400b842d002a000c010868b0dfe25744638bcf0e1217d437e891311ae2a5c27e84f50b1e15d40418b1b01c22b5c2f78329008a007c0ca8d1d02162d9a010c087002f001c0088265042e20041b681890a1e121458340158022000c00080270bda005c1788015085a000c00385750002020c2c38a970dfa1bfc27784f709ea13f446b88c7017617bc070814b05e60e1405f879f097e158416e86770041005e0128015085a004400380030aea08ac3b387970106011200ac0070022005c1da826506da16d41158014802f1ea4008822b000d004601e8011085a000c01280070aea021c2c28017005e2a5c37e86ff05e213d427e88d7118e25745e787d10e661dac3f080b70106007c1ba403d800e00940088087017610b40018017152e0b8c3c64017885a000c345876b0fa61bfc0418ad48023000407e802506be000c2ba85830dfe231c041801107460b3c50e8a090e1217d437e80070fca1f4c3ed826907ae1f2c04f8aa9009e0d3c048821314ee02ba008c00101fa103c01e82f108561064012835f0106000c2ba80110b061bfc4638b750e1217d408a8b1b0e0a1a145e8895d0dfa244c00380431752005c31985470a920dec0ec8462807b000401e40118022001a022c2cf129500f607e800700061a2c37f895d007a286c021c4ef0fca2ed42da403d800e12544294025800e08b4012402f885a000c0038575010e1a2c54b86fd0dfe13bc48988e312e21f843e681f5039e09cc145838906ee145c2cb4025813a001a00fca090296139c25f8402800f000c00080270f9e000c0008027000e01c200bc0830aea042c0538bb909ae139a003c003000225f429940018006005c01b8003007a007c00b8007079e0f9c20d8025000615d42c186ff11c61c242fa88c90dfa1684591811711be2e045e98053179219b45cb827d015a137425b80950002081c4a44025803e000c00b800707ce106c2ba85830dfa1aa438386870e7e0f3c41383e310421c242fa80310196360c01880030302040c5ab852302c20b4426982cd072a114c1ac4007800600f400f8017000e29bc001857518b61f3c2c288b900a61c2437f84f51192238c5e984f30cda1f4439980030aea131c0ae810d11a9001e001803d0aea161437f88e310b2007c00b803d0006106c2ba85850e12232437f88e3008a009412f8bc9000e2c8c46f88070e760572003c00706860eac00f8017007a000c20d85750b0a1c2446486ff11c6011437e8913004a025c021866d00a62f2440f873f0bea01e40254025803e005c01e8003083615d42c2870911921bfc4718045000e0094591811711be22e45e480530cda2e045e9897304fa13bc0ea850900fd009600f8017007a000c20d85750b0a1c2446486ff11c6257402283ab00f2001c2fa86fd122600bc40f873f105a00944028bc900a619b41a180430097045414084c6808715d413f852706ed00961d5820d000e00940ce83a7059612942778509036607dc021404580061f3c3e8873304ad00be017803d802e000c01587cf002e000c015883107de0fec1ff801f0e821a2c37e870511ae1a142db834309de015200bc03d0442005a01ec017007308b43e54025864615aa00bc01700d200a400bc04500a2005c01280030d161bfc471821704ca00f43fe82f300720e14025840f0862102c0268561036225bc2758d04807b085c01e82f30072013428486ba807b090c13282ad0eb208040ce850903e60d72012c04500a2005c1f180030b1e1f843b587d10e660bcc1c2868b0dfe238c3e58025007a1f3445f8a6f09de0ea42f882950ac20b642cf8131039606c2012c01f00061a2c37f88e30e1217d437e89130aea01e408a803d0f9a19b41408053179229bc26385f1036a167a00bc051008a005c10b876b003e000c34586ff11c61c2432386fd0cae163c2ba87e10fa21ccc3e9802500f6020401e87cd0cda25bc0298bc909ce03440a88203049604fc5ce4025803e00c4001868b0e1217d42ba89eb13c6045408480e500ae0bcc39987d1003e000c34587070d0e1bfc47187090c8e1bf448981f511721f3401284ef09ea13f43368561098e0dac18484a305fd005e3b6801f0006011434586ff11c601442c081770f961fbc0b987fd05e6017402f8017081e13ec082896f01f21fa40378289061e0e2419c8564802f1ff400f817702e61fb43f780030d161c1c34386ff11c61c242fa86fd1226163c2ba8017075e1fdc165805b05f62d5c3f4866d12de014c5e48d1d01a60c0202fc0510ffa0bcc00f8003008a1a2c38386870e1217d437e89130aea16040bb89eb13c60424037827314860ddc223851705560dac1a082ff07720b2c3fb83cf0759017602887fd05e6099400f8003008a) (ReplayFast.packedGroup 5 0x5000600040348036800b00a4000c001000a207c01180010fda0012000c0030056356c0004005800a001c25c800704420012003c7eb007200160038533000a1f3c006883107de011a002c011000a0f8400782170002000c34587090bea046433787070d8e2e5c38286850dfe257437e82690a521f84458807700262ea40048c5d0016288a004c00102322e5c3e9800900f6025405781450fb5004e00180010d161c242fa8119172e1c1434286fd00ee1c1c36388b10aea13bc04787d300261134060854108f9004e00080030fb605e41e8803b0b6d003e0028217001d0046002800d015100163f58011089e000c2ba80010a36161438286850e1217d437e801102322e5c3e5800500ee0f043fe401190020036006800080171ccc00185750002161438485f5088e11342398011001619dc01889eb1a261782008c0030aea0004223844d08e20b9c1a0800b8fb6122c3e9400980c2001e0008003072e009c00380110aea002400985850dfa1bfc38388d7118e1b1c005881f084202dc5e887cf002a086c20d849b0232020c117882108f2279400c88268017000c0088575000e00242c286ff118e002c421883f0bde103c160400b800600442ba8001072e001c00480130b0a1c1c36386ff118e1bf446b8015084202dc5e88253002e002c00282210ed600cc08c8083045e11e44f284510035005e00180110aea00041cb80070012004c2c286ff17a2108446380b70e0e1b1c37e88d7002e126c08c8083045e214c23c89e5111a0066223845101220afa00bc007003a1f9200ac0150f96002e00483c1099500260018397004e002400c8017001600d43c940178f2a08643e8400b8032002406c8017000600442ba80010b061c1434287070d8e1bfc46386fd12260e5c01380cf084204640418afd128a047450e88b10ae20b54074801f0c66171c14181c1037606fc59885490016128c0a1401f800600442ba80010b061bf44898b5d16b2033c00487050d0a0e5c01381e51662131a00cc0030a7e0e5c0d387cb04561e3c004c017000600442ba80010b061c1434286ff12ba1c242fa86fd000e0e5c0138019103e1cfc4188077003e201402c80091041006600c80250042085c39940258032008e10b87d080430064003801f062e085c3e6828701fd00660018397004e1fac00a80170022000c2ba85830e12191c2fa826900422c6c39988c5003100863f68003002215d400085830dfe005c5e8895d118e033c21080b70232020c03182330042279422886130135007e00180110aea00042c187090bea1c1434286fd002e01dc06786ff17a22574463864712262d645ae801f098a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295253 : (runProg 6 (evenMask 217) (s2295253,get4 s2295253 0) p2295253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2295253 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4048 u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1234,(R u37 Z2291 37),Z3373⟩,⟨⟨(R u14 Z451 14),Z4138,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1569,Z2462,Z3653⟩,⟨(R u71 Z746 71),Z1845,Z2781,Z3860⟩,⟨(R (R Z992 u28 28) u52 52),Z2051,Z3052,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1426 92),(R u14 Z2342 14),Z3436⟩,⟨⟨(R Z540 u73 73),Z4161,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1595,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3708⟩,⟨Z775,(R u101 Z1889 101),Z2815,Z3882⟩,⟨Z1058,(R (R Z2141 u44 44) u58 58),Z3158,Z3992⟩⟩,⟨⟨⟨Z289,Z4097,Z289,Z289⟩,(R u92 Z1446 92),(R Z2378 u78 78),Z3508⟩,⟨(R u14 Z602 14),(R u92 Z1649 92),Z2678,Z3759⟩,⟨(R u1 Z825 1),(R u37 Z1914 37),Z2862,Z3910⟩,⟨(R u7 Z1146 7),(R Z2195 u44 44),Z3230,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4119,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1533,Z2414,Z3615⟩,⟨Z705,Z1773,(R Z2722 u49 49),Z3803⟩,⟨Z921,(R u37 (R u7 Z1974 7) 37),(R Z2909 u128 128),Z3936⟩,⟨Z1201,Z2259,Z3319,(R Z4030 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4053,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1325 92),(R u101 Z2311 101),Z3384⟩,⟨⟨Z482,Z4143,Z482,Z482⟩,Z1581,Z2470,Z3660⟩,⟨Z758,Z1850,Z2794,Z3864⟩,⟨(R u92 Z1001 92),Z2057,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3959⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R u92 Z1430 92),Z2346,Z3446⟩,⟨⟨Z551,Z4165,Z551,Z551⟩,Z1604,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3716⟩,⟨Z791,(R u101 Z1896 101),Z2829,Z3895⟩,⟨Z1109,(R Z2165 u105 105),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4105,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1471 u30 30),Z2383,Z3519⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R u37 (R u1 Z1677 1) 37),Z2682,Z3763⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R (R Z2881 u52 52) u64 64),Z3921⟩,⟨(R u71 Z1167 71),(R (R Z2220 u105 105) u123 123),(R Z3234 u64 64),(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4125,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1541,Z2427,Z3619⟩,⟨(R u7 Z714 7),Z1799,(R u113 (R u101 Z2738 101) 113),Z3824⟩,⟨Z947,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),(R Z3941 u22 22)⟩,⟨Z1210,Z2263,Z3325,(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4057,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 Z1372 92),Z2330,Z3390⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,Z1585,Z2483,Z3666⟩,⟨Z765,Z1865,(R Z2801 u114 114),Z3874⟩,⟨Z1038,(R u57 Z2074 57),(R u57 Z3110 57),Z3983⟩⟩,⟨⟨⟨Z161,Z4077,Z161,Z161⟩,(R u92 Z1434 92),Z2356,Z3458⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1627 u28 28) u30 30),(R (R Z2615 u49 49) u52 52),Z3733⟩,⟨Z804,(R u37 Z1906 37),Z2836,(R Z3902 u22 22)⟩,⟨Z1126,(R Z2169 u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4111,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1495 u89 89) u125 125),Z2392,Z3550⟩,⟨(R u14 Z659 14),(R u50 Z1728 50),Z2693,Z3780⟩,⟨(R u50 Z868 50),(R u101 Z1939 101),Z2886,Z3926⟩,⟨(R u71 Z1175 71),Z2251,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4020 u26 26)⟩⟩,⟨⟨⟨Z386,Z4129,Z386,Z386⟩,(R Z1552 u78 78),Z2437,Z3635⟩,⟨(R u7 Z723 7),Z1818,(R u50 Z2754 50),Z3829⟩,⟨Z961,Z2025,(R u57 Z2928 57),Z3945⟩,⟨Z1221,Z2267,Z3333,(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1422 92),(R u14 Z2336 14),Z3430⟩,⟨⟨(R Z514 u27 27),Z4152,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1590,(R Z2487 u128 128),Z3690⟩,⟨(R u14 Z771 14),Z1870,Z2807,Z3878⟩,⟨Z1050,Z2126,(R u57 Z3117 57),Z3988⟩⟩,⟨⟨⟨Z187,Z4087,Z187,Z187⟩,(R u92 Z1440 92),Z2367,Z3491⟩,⟨(R u92 Z575 92),(R (R Z1631 u28 28) u64 64),(R Z2620 u49 49),Z3754⟩,⟨Z811,(R u37 Z1910 37),Z2843,(R Z3906 u27 27)⟩,⟨(R u7 Z1135 7),Z2188,(R (R Z3210 u122 122) u128 128),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4115,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1499 u89 89) u125 125),Z2406,Z3593⟩,⟨(R (R u14 Z675 14) u30 30),Z1749,(R Z2699 u114 114),Z3789⟩,⟨Z892,Z1958,Z2897,Z3932⟩,⟨Z1189,Z2255,(R (R Z3262 u123 123) u128 128),(R Z4025 u26 26)⟩⟩,⟨⟨⟨Z440,Z4133,Z440,Z440⟩,Z1557,(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨(R u71 Z739 71),(R (R Z1839 u44 44) u52 52),(R u50 Z2765 50),Z3835⟩,⟨Z971,Z2031,(R u57 Z3002 57),Z3950⟩,⟨Z1226,Z2274,Z3352,(R Z4043 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4049 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1253 57),(R u37 Z2294 37),Z3375⟩,⟨⟨(R u14 Z453 14),Z4139,(R u14 Z453 14),(R u14 Z453 14)⟩,(R Z1574 u27 27),Z2463,Z3654⟩,⟨(R u71 Z748 71),Z1846,Z2783,Z3861⟩,⟨(R (R Z994 u28 28) u52 52),Z2053,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1427 92),Z2343,Z3437⟩,⟨⟨(R Z541 u73 73),Z4162,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1597,(R u50 Z2560 50),Z3710⟩,⟨Z776,(R u101 Z1891 101),Z2817,Z3883⟩,⟨Z1060,(R (R Z2143 u44 44) u58 58),Z3166,Z3994⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4099,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1447,(R Z2379 u78 78),Z3509⟩,⟨(R u14 Z605 14),(R Z1656 u128 128),Z2679,Z3760⟩,⟨(R Z833 u49 49),(R u37 Z1915 37),Z2863,Z3911⟩,⟨(R u7 Z1148 7),Z2201,Z3231,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4122,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1535,Z2415,Z3616⟩,⟨(R u7 Z707 7),Z1787,(R u101 Z2729 101),Z3816⟩,⟨Z924,(R u101 (R u71 Z1988 71) 101),(R Z2910 u128 128),Z3937⟩,⟨Z1202,Z2260,Z3321,(R Z4031 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4054,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1326 92),(R u101 Z2317 101),Z3385⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4144,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,Z1582,Z2472,Z3661⟩,⟨(R u14 Z759 14),Z1851,Z2795,Z3866⟩,⟨(R u92 Z1005 92),Z2060,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z155,Z4074,Z155,Z155⟩,(R u92 Z1431 92),(R u14 Z2347 14),Z3452⟩,⟨⟨Z557,Z4166,Z557,Z557⟩,Z1605,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3718⟩,⟨Z794,(R u101 Z1901 101),Z2830,Z3896⟩,⟨Z1123,(R (R Z2166 u105 105) u122 122),(R (R Z3183 u30 30) u58 58),Z3998⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4106,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1472 u30 30),Z2385,Z3524⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1712,Z2690,Z3764⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1936 101),(R Z2882 u52 52),Z3922⟩,⟨(R u71 Z1171 71),(R Z2221 u123 123),(R Z3235 u64 64),(R (R Z4017 u26 26) u27 27)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4126,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1544,Z2430,Z3620⟩,⟨(R u7 Z716 7),(R Z1813 u97 97),(R u101 Z2742 101),Z3826⟩,⟨Z952,Z2011,(R u57 Z2922 57),(R Z3942 u26 26)⟩,⟨Z1212,Z2264,Z3327,(R Z4035 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4058,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u92 Z1373 92),Z2332,Z3424⟩,⟨⟨Z494,Z4149,Z494,Z494⟩,Z1586,(R Z2484 u128 128),Z3668⟩,⟨Z768,Z1866,(R Z2802 u114 114),Z3875⟩,⟨(R (R Z1044 u5 5) u22 22),(R u57 Z2076 57),(R u57 Z3111 57),Z3984⟩⟩,⟨⟨⟨Z163,Z4078,Z163,Z163⟩,(R u92 Z1435 92),Z2358,Z3477⟩,⟨(R (R Z571 u28 28) u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2616 u49 49) u52 52),Z3737⟩,⟨(R Z805 u78 78),(R u37 Z1907 37),Z2837,(R Z3903 u26 26)⟩,⟨Z1127,Z2170,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4112,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1496 u89 89) u125 125),Z2394,Z3551⟩,⟨(R u14 Z665 14),(R u50 Z1729 50),(R Z2695 u114 114),Z3783⟩,⟨(R u50 Z880 50),(R u101 Z1940 101),Z2888,Z3929⟩,⟨Z1177,Z2252,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4022 u26 26)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4130,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1553,Z2439,Z3641⟩,⟨(R u7 Z725 7),Z1819,Z2755,Z3830⟩,⟨Z964,Z2028,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3946⟩,⟨Z1222,Z2269,Z3337,(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4063,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1423 92),(R u14 Z2339 14),Z3432⟩,⟨⟨(R Z519 u27 27),Z4158,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1591,(R u121 (R u113 Z2525 113) 121),Z3691⟩,⟨(R u14 Z772 14),(R u37 Z1875 37),Z2808,Z3879⟩,⟨Z1051,Z2135,(R u57 Z3118 57),Z3989⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4089,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u92 Z1441 92),Z2369,Z3500⟩,⟨(R u92 Z589 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u113 Z2623 113),Z3756⟩,⟨(R u1 Z814 1),(R u37 Z1911 37),Z2847,Z3907⟩,⟨(R u7 Z1137 7),(R Z2191 u44 44),Z3211,(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4116,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1528,Z2408,Z3610⟩,⟨(R (R u14 Z676 14) u30 30),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2700,Z3791⟩,⟨Z895,(R u37 (R u7 Z1962 7) 37),(R Z2906 u128 128),Z3933⟩,⟨Z1191,Z2256,(R (R Z3263 u123 123) u125 125),(R Z4026 u26 26)⟩⟩,⟨⟨⟨(R u14 Z441 14),Z4135,(R u14 Z441 14),(R u14 Z441 14)⟩,Z1562,(R Z2459 u64 64),Z3647⟩,⟨(R u71 Z740 71),(R (R Z1842 u44 44) u52 52),Z2767,Z3854⟩,⟨Z973,Z2033,(R u57 Z3010 57),Z3951⟩,⟨Z1227,Z2275,Z3353,(R Z4045 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1254 57),Z2299,Z3380⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R Z1579 u27 27),Z2465,Z3656⟩,⟨(R u71 Z749 71),Z1847,Z2788,Z3862⟩,⟨(R (R Z995 u28 28) u52 52),Z2054,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4070,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 Z1428 92),(R u14 Z2344 14),Z3439⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,Z1598,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨Z777,(R u101 Z1892 101),Z2821,Z3885⟩,⟨(R Z1072 u69 69),Z2156,(R (R Z3179 u58 58) u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4101,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1469 u30 30),(R Z2381 u78 78),Z3510⟩,⟨(R u14 Z609 14),(R u37 (R u1 Z1666 1) 37),Z2680,Z3761⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),Z2869,Z3918⟩,⟨(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),(R Z3232 u64 64),(R Z4014 u22 22)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1537,Z2418,Z3617⟩,⟨(R u7 Z710 7),Z1788,(R u113 (R u101 Z2732 101) 113),Z3820⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1997 71) 101),(R Z2911 u128 128),Z3938⟩,⟨(R Z1203 u22 22),Z2261,Z3322,(R Z4032 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4055,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1328 92),(R (R Z2325 u105 105) u125 125),Z3386⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z4145,(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,Z1583,Z2476,Z3663⟩,⟨(R u14 Z761 14),Z1852,Z2799,Z3868⟩,⟨Z1019,(R u57 Z2067 57),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z158,Z4075,Z158,Z158⟩,(R u92 Z1432 92),(R u14 Z2348 14),Z3454⟩,⟨⟨(R Z567 u28 28),Z4167,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1606,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3721⟩,⟨Z802,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2832,Z3899⟩,⟨Z1124,(R (R Z2167 u105 105) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z3999 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1473,Z2388,Z3525⟩,⟨(R (R Z651 u69 69) u73 73),(R u50 Z1724 50),Z2691,Z3776⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1937 101),(R (R Z2884 u52 52) u64 64),Z3923⟩,⟨(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),(R Z3236 u64 64),(R Z4018 u26 26)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4127,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1547 u78 78),Z2432,Z3632⟩,⟨(R u7 Z719 7),(R Z1814 u97 97),(R u113 (R u101 Z2745 101) 113),Z3827⟩,⟨Z954,Z2022,(R u57 Z2924 57),(R Z3943 u27 27)⟩,⟨Z1215,Z2265,Z3328,(R Z4036 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1393 u89 89) u123 123),(R u14 Z2333 14),Z3425⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,Z1588,(R Z2485 u128 128),Z3670⟩,⟨(R u14 Z769 14),Z1867,(R Z2805 u114 114),Z3876⟩,⟨(R (R Z1046 u5 5) u22 22),(R u57 Z2080 57),(R u57 Z3112 57),Z3985⟩⟩,⟨⟨⟨Z164,Z4082,Z164,Z164⟩,(R u92 Z1436 92),Z2361,Z3481⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2618 u49 49) u52 52),Z3752⟩,⟨(R Z807 u78 78),(R u37 Z1908 37),Z2839,(R Z3904 u26 26)⟩,⟨Z1129,Z2183,(R (R Z3208 u125 125) u128 128),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4113,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1497 u125 125),Z2401,Z3555⟩,⟨(R (R u14 Z673 14) u30 30),(R u50 Z1732 50),(R Z2696 u114 114),Z3784⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1941 101),Z2889,Z3930⟩,⟨Z1182,Z2253,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4023 u26 26)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4131,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1555,(R (R Z2456 u44 44) u64 64),Z3642⟩,⟨(R u71 Z733 71),Z1822,(R u50 Z2758 50),Z3832⟩,⟨Z966,Z2029,(R u57 Z3000 57),Z3948⟩,⟨Z1223,Z2271,Z3339,(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1424 92),Z2340,Z3433⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,Z1592,(R u121 (R u113 Z2529 113) 121),Z3696⟩,⟨(R u14 Z773 14),(R u37 Z1876 37),Z2810,Z3880⟩,⟨Z1054,(R (R Z2138 u44 44) u58 58),(R u57 Z3123 57),Z3990⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,(R u92 Z1444 92),Z2372,Z3501⟩,⟨Z594,(R u92 Z1637 92),(R u113 Z2633 113),Z3757⟩,⟨(R u1 Z819 1),(R u37 Z1912 37),Z2855,Z3908⟩,⟨(R u7 Z1139 7),(R Z2193 u44 44),Z3225,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4117,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1530,Z2409,Z3613⟩,⟨(R (R u14 Z677 14) u30 30),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2703 37),Z3792⟩,⟨Z901,(R u37 (R u7 Z1971 7) 37),(R Z2907 u128 128),Z3934⟩,⟨Z1199,Z2257,Z3317,(R Z4027 u26 26)⟩⟩,⟨⟨⟨Z444,Z4136,Z444,Z444⟩,Z1563,(R (R Z2460 u44 44) u64 64),Z3651⟩,⟨(R u71 Z742 71),(R (R Z1843 u44 44) u52 52),(R u50 Z2770 50),Z3858⟩,⟨Z976,Z2034,(R u57 Z3011 57),Z3952⟩,⟨Z1228,Z2276,Z3359,(R Z4046 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4051,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R Z1256 u26 26) u27 27),(R u101 Z2304 101),Z3382⟩,⟨⟨(R u14 Z458 14),Z4142,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1580,Z2466,Z3658⟩,⟨(R u71 Z751 71),Z1848,Z2793,Z3863⟩,⟨(R (R Z996 u28 28) u52 52),Z2056,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 Z1429 92),(R u14 Z2345 14),Z3445⟩,⟨⟨Z547,Z4164,Z547,Z547⟩,Z1600,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3715⟩,⟨Z778,(R u101 Z1895 101),Z2824,Z3886⟩,⟨(R Z1075 u69 69),(R (R Z2164 u105 105) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4104,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1470 u30 30),Z2382,Z3515⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1672 1) 37),Z2681,Z3762⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1933 101),(R (R Z2880 u52 52) u64 64),Z3920⟩,⟨(R u71 Z1163 71),(R (R Z2219 u105 105) u123 123),(R Z3233 u64 64),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4124,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1539,Z2420,Z3618⟩,⟨(R u7 Z713 7),Z1791,(R u101 Z2736 101),Z3823⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1999 71) 101),(R u57 Z2919 57),Z3940⟩,⟨(R Z1205 u22 22),Z2262,Z3324,(R Z4033 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1339 u89 89) u122 122),Z2329,Z3388⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z4146,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,Z1584,(R Z2482 u128 128),Z3665⟩,⟨Z764,Z1854,(R Z2800 u114 114),Z3873⟩,⟨Z1023,(R u57 Z2070 57),(R u57 Z3106 57),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z159,Z4076,Z159,Z159⟩,(R u92 Z1433 92),(R u14 Z2349 14),Z3456⟩,⟨(R (R Z569 u28 28) u44 44),Z1614,Z2594,Z3722⟩,⟨Z803,Z1905,Z2834,(R Z3901 u22 22)⟩,⟨Z1125,(R (R Z2168 u105 105) u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4110,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1476,Z2389,Z3545⟩,⟨(R u14 Z653 14),(R u50 Z1726 50),Z2692,Z3778⟩,⟨Z864,(R u101 Z1938 101),(R (R Z2885 u52 52) u64 64),Z3925⟩,⟨(R u71 Z1174 71),Z2250,Z3257,(R Z4019 u26 26)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4128,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1550 u78 78),Z2435,Z3633⟩,⟨(R u7 Z722 7),(R Z1817 u97 97),Z2753,Z3828⟩,⟨Z958,Z2023,(R u57 Z2925 57),Z3944⟩,⟨Z1217,Z2266,Z3331,(R Z4038 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4061,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1421 92),Z2335,Z3427⟩,⟨⟨Z500,Z4151,Z500,Z500⟩,Z1589,(R Z2486 u128 128),Z3689⟩,⟨(R u14 Z770 14),Z1869,Z2806,Z3877⟩,⟨(R (R Z1047 u5 5) u22 22),Z2117,(R u57 Z3116 57),Z3987⟩⟩,⟨⟨⟨Z185,Z4085,Z185,Z185⟩,(R u92 Z1437 92),Z2366,Z3483⟩,⟨Z573,(R (R Z1630 u30 30) u64 64),(R Z2619 u52 52),Z3753⟩,⟨(R Z810 u78 78),(R u37 Z1909 37),Z2841,(R Z3905 u27 27)⟩,⟨(R u7 Z1132 7),Z2185,(R (R Z3209 u122 122) u125 125),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z334,Z4114,Z334,Z334⟩,(R (R Z1498 u89 89) u125 125),Z2404,Z3589⟩,⟨(R u14 Z674 14),Z1734,(R Z2697 u114 114),Z3787⟩,⟨Z891,Z1957,Z2892,Z3931⟩,⟨Z1187,Z2254,(R (R Z3261 u125 125) u128 128),(R Z4024 u26 26)⟩⟩,⟨⟨⟨(R u1 Z401 1),Z4132,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1556,(R Z2457 u44 44),Z3644⟩,⟨(R u71 Z736 71),Z1831,(R u50 Z2764 50),Z3833⟩,⟨Z970,Z2030,(R u57 Z3001 57),Z3949⟩,⟨Z1224,Z2273,Z3351,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1425 92),Z2341,Z3434⟩,⟨⟨Z538,Z4160,Z538,Z538⟩,Z1594,(R u121 (R u113 Z2532 113) 121),Z3707⟩,⟨(R u14 Z774 14),(R u37 (R Z1888 u5 5) 37),Z2811,Z3881⟩,⟨Z1056,(R (R Z2140 u44 44) u58 58),(R u57 Z3124 57),Z3991⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4095,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u92 Z1445 92),(R Z2377 u78 78),Z3506⟩,⟨Z599,Z1646,(R Z2645 u123 123),Z3758⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),Z2859,Z3909⟩,⟨(R u7 Z1143 7),(R Z2194 u44 44),Z3226,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4118,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1531,Z2411,Z3614⟩,⟨(R (R u14 Z678 14) u30 30),Z1765,(R u37 Z2716 37),Z3801⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2908,Z3935⟩,⟨Z1200,Z2258,Z3318,(R Z4029 u26 26)⟩⟩,⟨⟨⟨(R u14 Z447 14),Z4137,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1568,(R (R Z2461 u44 44) u64 64),Z3652⟩,⟨(R u71 Z745 71),(R (R Z1844 u44 44) u52 52),(R Z2777 u22 22),Z3859⟩,⟨Z982,Z2035,(R u57 Z3013 57),Z3953⟩,⟨Z1230,(R u37 Z2278 37),Z3372,(R Z4047 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295253 ok2295253)
