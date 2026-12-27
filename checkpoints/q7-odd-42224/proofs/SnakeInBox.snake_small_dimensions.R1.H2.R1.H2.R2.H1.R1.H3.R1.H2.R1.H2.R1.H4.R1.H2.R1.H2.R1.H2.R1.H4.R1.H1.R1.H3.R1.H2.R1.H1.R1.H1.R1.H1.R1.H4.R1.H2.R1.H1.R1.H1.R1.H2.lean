import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2296214 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1695811) (lf 548869) (lf 548869)) (lf 4228259887) (lf 119311441764505) (lf 3522841)) (node (lf 11879587985) (lf 12752216218) (lf 140202833862871) (lf 3227987)) (node (lf 121506572230805) (lf 46734412161093) (lf 8389501035) (lf 3359103)) (node (lf 303139) (lf 647239) (lf 136904768684216) (lf 13892812828))) (node (node (node (lf 1368199) (lf 139651399532616) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 8265118743802991411352) (lf 3309867)) (node (lf 5704491029) (lf 4362444829) (lf 1585320401323032608) (lf 3375457)) (node (lf 12819112095) (lf 963883583378350214) (lf 1135039063399415980) (lf 12483354682)) (node (lf 6912532515) (lf 123709085556937) (lf 16980476124) (lf 116559507521576))) (node (node (node (lf 110512261243017) (lf 117661971955796) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 53332555767837) (lf 3522871)) (node (lf 86871620378758) (lf 8523341883) (lf 61029808136231) (lf 3457383)) (node (lf 53330676293661) (lf 119311039013001) (lf 140203907735727) (lf 16107044871)) (node (lf 1333091880732491784) (lf 102157552558725185994768402) (lf 3187075) (lf 123156845821996))) (node (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 4228177943) (lf 139103322218653) (lf 3195205)) (node (lf 7969822190145161576596) (lf 1581121) (lf 136905372803273) (lf 3359091)) (node (lf 106113677861009) (lf 5436448837) (lf 1657386792527724592) (lf 13892780056)) (node (lf 129205167038635) (lf 120960574849172) (lf 3227913) (lf 16644522042)))) (node (node (node (node (lf 1409359877) (lf 16107044931) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 119311441666201) (lf 3522847)) (node (lf 1543675923) (lf 532539) (lf 8265145767599913156766) (lf 3424597)) (node (lf 990879889489084556) (lf 5704884293) (lf 7584194605) (lf 3473791)) (node (lf 335909) (lf 1695943) (lf 8389615707) (lf 126454307012636))) (node (node (node (lf 40133852209157) (lf 14362992726) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672337) (lf 14967087323) (lf 3309873)) (node (lf 14228324501) (lf 1024045) (lf 1013431976446263456) (lf 3490145)) (node (lf 14966579355) (lf 44535120453701) (lf 62129856929895) (lf 13422362631)) (node (lf 127005338443943) (lf 132505178579089) (lf 69827243663423) (lf 131952670539816))) (node (node (node (lf 1155085) (lf 16644735060) (lf 1155085) (lf 1155085)) (lf 132503030833321) (lf 68725718556701) (lf 3309885)) (node (lf 13745439023113) (lf 8523341855) (lf 1612349146650951718) (lf 3391851)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 8855513644349823500462) (lf 16912449543)) (node (lf 8560118009301034123428) (lf 46734814781461) (lf 3252619) (lf 138550008840236))) (node (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 170428463366166) (lf 139103053652125) (lf 3375433)) (node (lf 32437673631771) (lf 106115691389105) (lf 1117024664621465800) (lf 3539315)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 1085498367919587536) (lf 126454038577176)) (node (lf 1053944579064422562) (lf 1540282755446358038) (lf 3244303) (lf 109964048269376)))) (node (node (node (node (lf 4630814725) (lf 13893173320) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 123709622493337) (lf 3326247)) (node (lf 1677893651) (lf 483373) (lf 1843297) (lf 3359063)) (node (lf 6375612447) (lf 13691846853) (lf 110016824881924623630434348) (lf 10201653272)) (node (lf 95119098552483) (lf 53331750395977) (lf 8523833403) (lf 139648446742556))) (node (node (node (lf 40134926016521) (lf 16107044943) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 1810525) (lf 3473717)) (node (lf 2080579607) (lf 1564735) (lf 1925283) (lf 3391845)) (node (lf 18144022470681) (lf 12101424440460528091144) (lf 69826572574767) (lf 1695879)) (node (lf 26940786663461) (lf 132506252353681) (lf 1720444884831944766) (lf 102266124582956))) (node (node (node (lf 112161729937549) (lf 126458199326806) (lf 112161729937549) (lf 112161729937549)) (lf 106114751733905) (lf 139103053766869) (lf 3375425)) (node (lf 1261025489527668744) (lf 140200686117051) (lf 128108608413863) (lf 3342703)) (node (lf 106113677910169) (lf 1695949) (lf 62129856946257) (lf 85772107743256)) (node (lf 8560118009301034107016) (lf 1531270608053633044) (lf 3350935) (lf 109963645616186))) (node (node (node (lf 3288604689) (lf 139654083887216) (lf 3288604689) (lf 3288604689)) (lf 136901614182553) (lf 53332690034775) (lf 3490121)) (node (lf 120409073885339) (lf 106115624272032) (lf 7449976939) (lf 3219847)) (node (lf 11476967587) (lf 14832738501) (lf 1085497268139327664) (lf 139648178307096)) (node (lf 130303739125925) (lf 122060287959238) (lf 3490065) (lf 117660629778496)))) (node (node (node (node (lf 319495) (lf 126457259802696) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 136904298930377) (lf 3457321)) (node (lf 1946361877) (lf 8389091357) (lf 53332555735073) (lf 3490135)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 139104396091597) (lf 11275395112)) (node (lf 2751782947) (lf 53331750363153) (lf 1711436586065690716) (lf 11274838056))) (node (node (node (lf 79791760605864921497911300) (lf 16912449615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318524526761) (lf 68725718605909) (lf 3408183)) (node (lf 5838659603) (lf 8523358271) (lf 23891312676) (lf 3539301)) (node (lf 18143888220177) (lf 128106595147973) (lf 110620845065368920025317422) (lf 14362402902)) (node (lf 1333091880732508196) (lf 6107603027) (lf 17114710206) (lf 11543371820))) (node (node (node (lf 1302673) (lf 139652339056726) (lf 1302673) (lf 1302673)) (lf 8855234388183685070992) (lf 139103322218709) (lf 3506497)) (node (lf 101715094446217) (lf 140200551866527) (lf 132506789404841) (lf 3457393)) (node (lf 106113677893785) (lf 1925327) (lf 1657386792662171696) (lf 105563317338136)) (node (lf 10994736874783114616866) (lf 120960776315076) (lf 3514795) (lf 117660227125306))) (node (node (lf 10805715085) (lf 1531963) (lf 69825498701855) (lf 3244363)) (node (lf 2214830101) (lf 565315) (lf 15906726059) (lf 3441021)) (node (lf 1351717) (lf 14832738445) (lf 16712007896) (lf 105563585773596)) (node (lf 1062946280693907596) (lf 122060220711062) (lf 3408153) (lf 16644571200))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 123709622509769) (lf 3277083)) (node (lf 14027071633) (lf 104466155389082) (lf 140202833862815) (lf 3277139)) (node (lf 121506840682637) (lf 5167980613) (lf 7315742765) (lf 3383707)) (node (lf 3020234789) (lf 778319) (lf 136904768684216) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 14227767375) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 9150593986187843141784) (lf 3178801)) (node (lf 5704425477) (lf 8389140525) (lf 123710025212113) (lf 3408225)) (node (lf 14966595743) (lf 1035941177416278150) (lf 1080994218401956012) (lf 12885426183)) (node (lf 6912598055) (lf 132505178579145) (lf 16980476124) (lf 117659019165736))) (node (node (node (lf 756688309946753158) (lf 123159530176596) (lf 756688309946753158) (lf 756688309946753158)) (lf 132504104607919) (lf 68725987057741) (lf 3359035)) (node (lf 117658348609670) (lf 69823216705583) (lf 196819964190790) (lf 3506535)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 140203773485231) (lf 16107233392)) (node (lf 128104984289417) (lf 1744981) (lf 3195139) (lf 126455380754476))) (node (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 20804255782) (lf 139103053717709) (lf 3211591)) (node (lf 7969822186296669536392) (lf 4362592305) (lf 136905372803241) (lf 3391859)) (node (lf 123705863905425) (lf 6241787981) (lf 132507192107241) (lf 116558433779736)) (node (lf 129205167055019) (lf 1761367) (lf 3326217) (lf 138550948364346)))) (node (node (node (node (lf 2483101701) (lf 2031683) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 136903762043033) (lf 3178785)) (node (lf 10109185061857406386195) (lf 4362559533) (lf 9371954918371161129118) (lf 3473749)) (node (lf 990879889489035404) (lf 5704818693) (lf 68727060930637) (lf 3506559)) (node (lf 2751766533) (lf 1827023) (lf 8389615675) (lf 131951865233436))) (node (node (node (lf 40134925950981) (lf 15033172047) (lf 40134925950981) (lf 40134925950981)) (lf 35737416572945) (lf 14832853147) (lf 3375413)) (node (lf 14228357269) (lf 1024029) (lf 1013430876934635680) (lf 3514795)) (node (lf 14966579351) (lf 40136939708425) (lf 69826572574827) (lf 13422878792)) (node (lf 783718705347707014) (lf 132506252353737) (lf 69826438225983) (lf 16644374568))) (node (node (node (lf 95118293082253) (lf 138552693194836) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 123709890978005) (lf 3326269)) (node (lf 1261025489527685140) (lf 96114251527134608856825886) (lf 1612349146650951718) (lf 3195245)) (node (lf 87045020344130017658339344) (lf 8560262142083443769480) (lf 9372026984762365821102) (lf 16912539772)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 3260675) (lf 139649520484396))) (node (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (lf 106115288604825) (lf 9298167940976811344076) (lf 3408201)) (node (lf 32437539397651) (lf 106115691389089) (lf 1117024664621465768) (lf 3252619)) (node (lf 1335331) (lf 14027432133) (lf 1085498367919587504) (lf 131951596797976)) (node (lf 1417261) (lf 1540278906820018198) (lf 3260687) (lf 12885549120)))) (node (node (node (node (lf 1105927) (lf 116561655005256) (lf 1105927) (lf 1105927)) (lf 16040452267) (lf 136903762026697) (lf 3375401)) (node (lf 46730922074131) (lf 483357) (lf 53332690051153) (lf 3408215)) (node (lf 2080595991) (lf 14228750533) (lf 139104396091627) (lf 10469212167)) (node (lf 11275640994) (lf 62128917192781) (lf 8255266875) (lf 94569274638376))) (node (node (node (lf 40134926082057) (lf 16107823216) (lf 40134926082057) (lf 40134926082057)) (lf 91880723694654925561987088) (lf 53332555817045) (lf 3506485)) (node (lf 47830836387863) (lf 4362592315) (lf 7315431461) (lf 3424613)) (node (lf 53328528793629) (lf 1477220814650114056) (lf 69826438324327) (lf 14227767303)) (node (lf 22542605918217) (lf 8265082710607389065360) (lf 1720444884026638398) (lf 105564659515436))) (node (node (node (lf 385041) (lf 131955757547606) (lf 385041) (lf 385041)) (lf 132504104607913) (lf 121510733455517) (lf 3408193)) (node (lf 88520954929301) (lf 140200686117039) (lf 1071984270166769830) (lf 3375473)) (node (lf 123705863954585) (lf 1794253) (lf 62129856946225) (lf 92369177608216)) (node (lf 58827831877675) (lf 12544200348022960848916) (lf 3416479) (lf 12482895930))) (node (node (node (lf 5436088337) (lf 16913465468) (lf 5436088337) (lf 5436088337)) (lf 105565532782744) (lf 69825498701915) (lf 3539273)) (node (lf 119857371906203) (lf 106115624206496) (lf 13355992209000642732074) (lf 3375485)) (node (lf 1351843) (lf 15906480325) (lf 1007699) (lf 92369446043676)) (node (lf 130303739125901) (lf 999917878962077846) (lf 3522835) (lf 123158187999296)))) (node (node (node (node (lf 581639) (lf 131954818023496) (lf 581639) (lf 581639)) (lf 1450033) (lf 123709622395033) (lf 3506473)) (node (lf 46731190542357) (lf 532525) (lf 1585320401457348688) (lf 3539287)) (node (lf 86441664369572614550798358) (lf 98531217785703672605851654) (lf 139104396091565) (lf 11543085063)) (node (lf 56627600613411) (lf 62128917192721) (lf 16980476124) (lf 109962437656616))) (node (node (node (lf 92919001391241) (lf 16913129596) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783085) (lf 51133398294557) (lf 3424567)) (node (lf 5838725143) (lf 69823350956079) (lf 195720318058532) (lf 3359079)) (node (lf 35736342732825) (lf 128107132035271) (lf 140203907735787) (lf 15033171975)) (node (lf 10920688686960707141640) (lf 5704933395) (lf 17114579134) (lf 13892943916))) (node (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 8855301943827497287824) (lf 123709890928797) (lf 3522881)) (node (lf 119309428007061) (lf 864796144299262110) (lf 136904835915977) (lf 3482023)) (node (lf 123705863938201) (lf 1925339) (lf 13577312605488510795824) (lf 10201096216)) (node (lf 102816082665643) (lf 990910679573102740) (lf 3547567) (lf 123157785346106))) (node (node (lf 10805715081) (lf 11585104751532957843482) (lf 105785658228184424664121374) (lf 3342667)) (node (lf 6241361941) (lf 581699) (lf 16040943787) (lf 3473789)) (node (lf 24741763391523) (lf 15906480269) (lf 16712007864) (lf 10469531676)) (node (lf 1062944631225090188) (lf 123709622509781) (lf 3424537) (lf 138551351017536))))) (node (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 136904298930391) (lf 3359007)) (node (lf 14027202705) (lf 12550750362) (lf 140202699612375) (lf 3375445)) (node (lf 720662262378037388) (lf 5704851525) (lf 8389533805) (lf 3408255)) (node (lf 3020234789) (lf 909391) (lf 8523849851) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 14228774996) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 9150593986187708924056) (lf 3211569)) (node (lf 117108525703317) (lf 8389140509) (lf 1013431976714764496) (lf 3440993)) (node (lf 10671579287) (lf 1035945575865442438) (lf 1135039063399170220) (lf 12886007872)) (node (lf 88859811084653856798556166) (lf 132506252353741) (lf 2089087) (lf 123156577386536))) (node (node (node (lf 900803498022609030) (lf 126458065109076) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751766697) (lf 53332555702301) (lf 3195197)) (node (lf 1253401) (lf 69823216705567) (lf 196819964190758) (lf 3539303)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 140203773452463) (lf 2031623)) (node (lf 128105521160329) (lf 51132995625029) (lf 3219847) (lf 131952938975276))) (node (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (lf 20804255766) (lf 121510330736797) (lf 3227975)) (node (lf 7969822190145161576584) (lf 4362477601) (lf 132506789159081) (lf 3424627)) (node (lf 123708011454617) (lf 6241755205) (lf 132507192074449) (lf 117657945423896)) (node (lf 129205167022243) (lf 47834326425623) (lf 3162383) (lf 139650460008506)))) (node (node (node (node (lf 4630585349) (lf 16912449603) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 123709622493385) (lf 3211559)) (node (lf 1220629) (lf 4362559517) (lf 9371954918370892693662) (lf 3490133)) (node (lf 2214846487) (lf 97926090784102505085681668) (lf 8389501005) (lf 3539327)) (node (lf 368677) (lf 1958095) (lf 8523833451) (lf 16644276252))) (node (node (node (lf 22541666230281) (lf 15034081376) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 14967070875) (lf 3391797)) (node (lf 1237015) (lf 8388976669) (lf 1925351) (lf 3539297)) (node (lf 14966841503) (lf 44535120453641) (lf 69826572574823) (lf 1695751)) (node (lf 1035923583015338118) (lf 123709085524113) (lf 1720444884832075870) (lf 138549740404776))) (node (node (node (lf 112711552966797) (lf 139652204838996) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607917) (lf 139103322218715) (lf 3277119)) (node (lf 1261021641035644936) (lf 106115691405487) (lf 15638257831) (lf 3211631)) (node (lf 87046201075363972919820304) (lf 8560262142083443753096) (lf 9372022478413690945710) (lf 17046683655)) (node (lf 8560118005452542083208) (lf 1531274456545771588) (lf 3293443) (lf 105565599039546))) (node (node (node (lf 3288473609) (lf 16644964464) (lf 3288473609) (lf 3288473609)) (lf 136902151184553) (lf 8265136760400524181660) (lf 3424585)) (node (lf 10404368998033204142098) (lf 869299194036617376) (lf 1080992019110232232) (lf 3449251)) (node (lf 2617548835) (lf 14832771277) (lf 1085498367919390896) (lf 16644243480)) (node (lf 7315267629) (lf 1540282755446259734) (lf 3293455) (lf 13893107776)))) (node (node (node (node (lf 73735) (lf 117661166649416) (lf 73735) (lf 73735)) (lf 12819226791) (lf 119311307448473) (lf 3408169)) (node (lf 46731190509587) (lf 1024059) (lf 53332690051105) (lf 3424599)) (node (lf 4228112407) (lf 1630279) (lf 132507057873069) (lf 10470088732)) (node (lf 11544076450) (lf 53331750395921) (lf 2072701) (lf 102265856147496))) (node (node (node (lf 79790579942186610048679940) (lf 2031695) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3522869)) (node (lf 5838675991) (lf 4362592303) (lf 23891640388) (lf 3457381)) (node (lf 53328528793625) (lf 1477224663142154248) (lf 69826438324271) (lf 14228185172)) (node (lf 26940786663433) (lf 8855446076609906966672) (lf 140203773386943) (lf 11543273516))) (node (node (node (lf 9961593105864873607174) (lf 16644751446) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030800529) (lf 139103053766813) (lf 3440961)) (node (lf 101715094462613) (lf 140200686117023) (lf 136905372803303) (lf 3408241)) (node (lf 123708011454623) (lf 1925325) (lf 62129856716849) (lf 94568200896536)) (node (lf 58827831894059) (lf 1531274456545656852) (lf 3449251) (lf 13893058618))) (node (node (node (lf 5436219409) (lf 17047683198) (lf 5436219409) (lf 5436219409)) (lf 136352328261800) (lf 69825498701911) (lf 3162443)) (node (lf 119859250970779) (lf 869299194036617376) (lf 16040960235) (lf 3391869)) (node (lf 11476983971) (lf 13758931085) (lf 24831279186) (lf 94568469331996)) (node (lf 792728653582860428) (lf 122060287959190) (lf 3277079) (lf 126456722931776)))) (node (node (node (node (lf 1122439) (lf 16644636744) (lf 1122439) (lf 1122439)) (lf 62125695688749) (lf 136904298930329) (lf 3522857)) (node (lf 1677893637) (lf 532509) (lf 1585320401457348640) (lf 3211615)) (node (lf 10805829787) (lf 98531217821735768159698950) (lf 132507057627309) (lf 11543830572)) (node (lf 3154452519) (lf 101553901283135817486237712) (lf 2072812) (lf 11274936360))) (node (node (node (lf 110511187435657) (lf 17046683727) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849709) (lf 53332555767885) (lf 3473719)) (node (lf 84023517438318590189256710) (lf 4228341807) (lf 195720318058532) (lf 3408231)) (node (lf 53328528777241) (lf 114912455598217) (lf 140203907735783) (lf 15033491552)) (node (lf 1333088032240467976) (lf 6107619411) (lf 140203706269886) (lf 116559775957036))) (node (node (node (lf 1302663) (lf 131956428636256) (lf 1302663) (lf 1302663)) (lf 303125) (lf 139103322218701) (lf 3547567)) (node (lf 6789122479188201341064) (lf 1144019871287591070) (lf 136904835915945) (lf 3506545)) (node (lf 106113677893777) (lf 128657491869900) (lf 13577312605488510795824) (lf 109961363914776)) (node (lf 102815948431523) (lf 120960776315028) (lf 3178761) (lf 126456320278586))) (node (node (lf 11879456905) (lf 104466155389082) (lf 123710025195735) (lf 3178833)) (node (lf 88521223397517) (lf 680003) (lf 1941613) (lf 3506557)) (node (lf 2751766563) (lf 1695823) (lf 16711876792) (lf 109961632350236)) (node (lf 1062946280693858444) (lf 119311441764553) (lf 3473689) (lf 139650862661696))))) (node (node (node (node (node (lf 1327238) (lf 15435874371) (lf 1327238) (lf 1327238)) (lf 7449468967) (lf 136903762043081) (lf 3440927)) (node (lf 7674638256168252833928) (lf 104466155389082) (lf 140202699579551) (lf 3391829)) (node (lf 990879889489084564) (lf 4899512325) (lf 7584194637) (lf 3441023)) (node (lf 2751766533) (lf 1712335) (lf 8389615723) (lf 123155772080156))) (node (node (node (lf 22541666164741) (lf 14362001487) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 6376104027) (lf 3244337)) (node (lf 10470228117) (lf 368669) (lf 1013431976714764448) (lf 3473761)) (node (lf 12819095707) (lf 1646665) (lf 1957999) (lf 1105987)) (node (lf 127004935774371) (lf 123709085556881) (lf 69827243663455) (lf 126455112319016))) (node (node (node (lf 900812294115631238) (lf 131955623329876) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318390276241) (lf 68725987057693) (lf 3244349)) (node (lf 18143619768341) (lf 8523341871) (lf 196819494158374) (lf 3359083)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 9372026984762366017742) (lf 2031751)) (node (lf 6789194545579406164104) (lf 51132995624981) (lf 3227907) (lf 16644407340))) (node (node (node (lf 927837191354318982) (lf 16644882534) (lf 927837191354318982) (lf 927837191354318982)) (lf 20804059158) (lf 139103053717661) (lf 3342663)) (node (lf 7969822190145161560200) (lf 1441187619047604256) (lf 136904835670185) (lf 3506547)) (node (lf 123708011454609) (lf 7315497029) (lf 132506789224625) (lf 123155503644696)) (node (lf 1053937981860438178) (lf 1540282755446358086) (lf 3211535) (lf 12885450816)))) (node (node (node (node (lf 2483200005) (lf 13422420040) (lf 2483200005) (lf 2483200005)) (lf 11745452199) (lf 136904298930389) (lf 3309863)) (node (lf 15944596496403) (lf 8389140539) (lf 9371950412022486253726) (lf 3539285)) (node (lf 4228128799) (lf 117111747322053) (lf 8389500973) (lf 10200743943)) (node (lf 303109) (lf 1712209) (lf 8523833435) (lf 138548935098396))) (node (node (node (lf 40133852274697) (lf 15436734566) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 122060556427418) (lf 3424565)) (node (lf 1677910035) (lf 11658900736126495326236) (lf 1892515) (lf 3375461)) (node (lf 1318945) (lf 1477224663142154308) (lf 62129856897071) (lf 1105999)) (node (lf 1384489) (lf 132505178546321) (lf 1720444884832075838) (lf 139649252048936))) (node (node (node (lf 112160656195725) (lf 123159664394326) (lf 112160656195725) (lf 112160656195725)) (lf 132503030833297) (lf 123709890977949) (lf 3350935)) (node (lf 1261025489527685128) (lf 106115691405471) (lf 131407277777095) (lf 3285391)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 1974385) (lf 17046757502)) (node (lf 8560118009301034123400) (lf 1531274456545771540) (lf 3326211) (lf 12482797626))) (node (node (node (lf 5435957257) (lf 138554572243056) (lf 5435957257) (lf 5435957257)) (lf 136902151184537) (lf 1826911) (lf 3457353)) (node (lf 102815008792731) (lf 106115624272048) (lf 1925227) (lf 3187075)) (node (lf 11208532131) (lf 15906513101) (lf 1085498367650955440) (lf 138548666662936)) (node (lf 97318390292621) (lf 122610110881991) (lf 3326223) (lf 116561118134336)))) (node (node (node (node (lf 188423) (lf 123158724870216) (lf 188423) (lf 188423)) (lf 16040583343) (lf 136903762026649) (lf 3424553)) (node (lf 5704425491) (lf 3959791645) (lf 53332689952801) (lf 3473751)) (node (lf 6375596055) (lf 56630687899719) (lf 139104127639725) (lf 11274616839)) (node (lf 1368103) (lf 62128917192777) (lf 8389615725) (lf 105564391079976))) (node (node (node (lf 79791760533807327459983364) (lf 2031823) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91882494649641645491191824) (lf 53332555816989) (lf 3359031)) (node (lf 47830836371475) (lf 4362592287) (lf 23891640356) (lf 3506533)) (node (lf 53330676293663) (lf 1477224663142137864) (lf 69826438291503) (lf 14362001415)) (node (lf 26940786647049) (lf 5839167571) (lf 17114710238) (lf 109962706092076))) (node (node (node (lf 1187975) (lf 138552827412566) (lf 1187975) (lf 1187975)) (lf 132504104607889) (lf 123709890928845) (lf 3473729)) (node (lf 101715094462601) (lf 140200551866543) (lf 132506789404873) (lf 3441009)) (node (lf 88521223381137) (lf 1794255) (lf 1657386792662171728) (lf 102264782405656)) (node (lf 10994520702001000833058) (lf 121510330671253) (lf 3482023) (lf 116560715481146))) (node (node (node (lf 82209907429036952849055752) (lf 139654889193596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 136351858360472) (lf 53332690001951) (lf 3195211)) (node (lf 1286173) (lf 106115221553312) (lf 1941739) (lf 3416479)) (node (lf 1400995) (lf 15906611405) (lf 136904835801273) (lf 102265050841116)) (node (lf 1062946280693907620) (lf 118761685827734) (lf 3375385) (lf 131954281152576)))) (node (node (node (node (lf 1237127) (lf 138551887888456) (lf 1237127) (lf 1237127)) (lf 62125695688745) (lf 136903761928345) (lf 3195179)) (node (lf 5704458261) (lf 1024065) (lf 1585320401457250336) (lf 3318163)) (node (lf 10805829783) (lf 127008023060679) (lf 139104127393965) (lf 12482723847)) (node (lf 6912548903) (lf 101553901350691461298487312) (lf 2072796) (lf 13892911144))) (node (node (node (lf 110512261177481) (lf 17047347326) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 68725987057749) (lf 3506487)) (node (lf 118208171548823) (lf 4228341791) (lf 1892455) (lf 3424615)) (node (lf 53328528777233) (lf 128107668971721) (lf 132507192058031) (lf 15436144742)) (node (lf 1333091880732508168) (lf 5839151123) (lf 140203706269886) (lf 117659287601196))) (node (node (node (lf 1433735) (lf 16644833376) (lf 1433735) (lf 1433735)) (lf 20669825044) (lf 123709890863261) (lf 3178821)) (node (lf 7969714099905612644488) (lf 1144019321196232862) (lf 128108608430249) (lf 3539313)) (node (lf 123708011454621) (lf 1679437) (lf 1657386792661942320) (lf 10201194520)) (node (lf 129204227498147) (lf 118761551593620) (lf 3211529) (lf 131953878499386))) (node (node (lf 14026940553) (lf 12752216234) (lf 140202833862875) (lf 3342673)) (node (lf 121506840682651) (lf 1613893) (lf 7584194667) (lf 3539325)) (node (lf 2751766563) (lf 663631) (lf 136904768684216) (lf 10469629980)) (node (lf 3288719399) (lf 136903762043093) (lf 3490073) (lf 13422362691))))))
set_option maxRecDepth 524288 in
private def p2296214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x250c25a4a4b883e139c0208348949314a44474a47887e0f3a522c4e108321602521c573079d290605880af0b9128fe0c4825e947b0c1425a493f88de0fe230cc93f0c3128ee20383f4947310142be4a37816a099213ec0ef04f928d618b84c69467092c11d80668c4708cc311805494631ad425a494f8b321ad64a786b48bf717ec3768a2f8d4a2872300c6ed0bf5176e2ed86008bcf179c02a4a2d862e130a515c26f10f928a6138887c944f09641794a2589b615e2511c04d03f51ac62e986528baf175c30c45d38ba61ac230bc6ed0c2d288604d89fa9133070417388990c2d287e1cb8147066e0b9c44c866c943b0e5c2504a1b88620f5233cc679069d247648e8a009433034450bc6190db617f250ac8c50d0d284e49b8614942312540654a0f860a12f2506c0250381282e0a380ca94130284503c4411401281628484b694070c144924a01860a0f524ffc26f13fb102c2be49fb827a27e601980d093ef013408549f5813e0f424f9c4e50ae127c6056895493df01340fe49ed833a0af413149eb833e131a2ffc6ab0bfd27a62eb86b5096d22fe0a988be93cf0e5c19a49e5833e098a4f1c0170032099a358c6b1096d27860cf81b893bf067c0de46918e061a42326c5eb0d9e19324eec1230102019a4edc53d0ade275416a84830b7911f623e83f08483090403349d98e2a275e257800693ab095c121806693a70b4c2dc49d18a26273e28c835c939b1df44e5c31f07e119d6040820d00cd17062e08675069d27261e284b4938f14b423a85b2938b08c41cd8560938713d42a58217042609fa4e0c52d110126fe036806b05cd04a6094842d091526f61db83e893770ccc037832e93731504120856e936f1be4344c6ed0d11267e122899e932f0b04132441b8836265a4dac1dd04fd26ce10a81ce936314b42ab49af89fa168a4d6c26d1357139c2bd49a98ba61ac425c49a78cee0d3a4d2c5d30c5b18b412f49a385ae0b6403349a1890216ea4cfc191038d26760778284933707741424999814a25ba4cbc15b01bd2516166894492d311d42d848b7916e09fa08ec11d05020a140908968847308e403349958862167a4c9c2d704fd2646138892c931f056406e498d814a037a4c5c4e10af12626230859e930f0e84255498585360a243d8498385e2260616982d500cd25fe0e7816f03a125f621f84a091db23b435d468d87a2176634685d912f718cc12f4973882e25ca4bcc8c307a125de209857892eb0a7c3b74973814a038a4b8c29b053e1f224b7c46707b925b6258835c92d70a7c43949698422019a4b3c29b0f8d259620f896384de15f24b0c4fd12bf10c42cd437186e60dc42cd495d883215e24adc53d0b71256628d859a92af03dc0554955863e0fda4a9c8a3098d25264a4892892a3002c004800d1231253e36d86fa929b104c2bf494b8d6a175c318825e92930d2c1a4830f0769251e0b2841d01c92516167806692871ad436d868a9283082c0908066927f175c318493d870e0e241a5493b847e019a49cc6d5126f1bdc3584935897a24ce35885d30daa1582498c2d1050124be16885ba925b107c495c4e70afd24a61a5834906d60c4a2eac5d50d49249e20f891a924b0edc1e849238a361672490c743000d247e3a38006923b128446ec8dd0d0d246e13785829233245412f4917922e091412487f6922f1ecc12987c4922b18c42eb86b50971244e38e80068c3f1bc430f4911848a071a487c68b121b175c35a84ba9217107c2c14909883e1054424490784e209ac3fc49058e6a209403349038e4a001a359c6ed0d652406390800691ff175434483d491fb094c0e74409883e102442a48fb84a615ba47cc7010d4123de13388f5913a184a479c12901e523c61b8831091df0ffc2be48ed8e061b4a475c2c10b6123a606586378c6e1c0c2fb48e780aa0d3c2f386f10ced239622d83dc91c7119c2cf48e18cb21aa635586a891bf105c2bf46f58dea237637b86a291b71c0436946bf8dda1afa320c5db0c811c06381870091b31afc376870691af09fc46ac177000d234e35d84c4885f03c421748d188ea1272467c4670b452336383863b8dda18ea465c70711931bb434a48c789fa167231ac5db0c69231637b85f8918722a431948c182f2074245fc16300cd22f6137857a8dc31b842ba4297852e207245dc0550072179437785dc917303bc14048b783ba001a45ac04b03f917be33385d180aa17442f7417582ea06b2457c24d05e50a5e14b881f0b6e14f440c85270b760ac414f87e9115e22ce3cd88b184da226a457c19f04c622b631e85d70d821312455c40b102922a62ec868c82e307f40fc817103d1229e37b86f490fb105c2be42978b6e16ec2cf853b102221f43be859d0a361edc15082970fd20b443e848a5830a067c25b84c511471abc450c7030d75227e328889d8e0618da44dc4e30af5226637686548b93000c02a85c30de2179a2e3c0030b92171a44bc4b70c62225636d86b48cb7176c32d489388a2118c1ae48918dee1a1a447c003069e171c37586788c5f175431745cf800617442e7488d8c6e0992445c6f70c59222602a82350c4717943778622910f15042dc48858fa21f5c441c305079917162f385c50b8606640014881833e131243fc0b507d521f622a846906b914be0d1852f098921ee05d82b704c921e61c984450941) (q (ReplayFast.packedGroup 6 0x16444b449af935e12da599c591164d0d261a482ff09712cc61128509126b0e5c49a4b2f886610f433d4b2d8a561aaa595c4071653136c2bf4b278a5a16ba592c5cd0cca0c6a591c4e115fd1cd605a83b70c5618cc34885ff11521cd2508c09f04be18c42eb803313be027c12f86330c6217fc33885d7163e00cc4fc81bd13ce04d40ce8adc8e6b2b5450883ce8c430624301c305097109ee39a825e83b317f4341856081db01542f586210c060764076827a964311cc23c88e6963f00b40a280d0963b00cc0e04b1b81a2032c0168a4096331abc25b4b17804e06f24e7c7bb139e1f1258ac3bb079d2c4e20387e8962318743394b0f95f60342586c43d09412c2e0ce853104c623342d74b0985121f8a583c4050af12c162848a0e9607215c434881f1603136c57fc4070af12bf643484af0dd5287e019822d143d2bee33785fc95f317f4337833295ef0e4c4734af589aa15ea579c3cb09412bc627e856095df0c8c25786c095db215c203881e95d729e424e4ae98066279a572c19d15c92b9e15885ba95cb06645204ae38a5a14244524ae1830a12da56fc59f0fc5294e3008a5282f706640bd81bc95bb0e042f7831c85172b743ba828b0eed2b7614682a10f612b6e26a857895b314242b049a7830a07022e4c79d0f321722092c12501851b2634f86c90b911cf6122826b05d91cd644586388e6308ec125827c8e2b14143d4427d928a09f4033470388560a1237bc1890ee51bc60fc851506b9047602e811c8ddb1cf400346eb8e96001a374c711000d1b9e39a80068dcb1ce400346e38e2a001a36dc74f000d1b6638c80068d9f1cac00346cb8e620d72364c72f000d1b1e00980068d83008c003469f8e4e001a0bac02102e90c961c4832486430e24190432387120c8a327c731000d0c761c0831c86370e0418d431987020c6218ec2fb06390c6e17d831a86330bec18c464b8c9e192a308c64f0c21178e32785e280ab1a7c02a40038d3e000a2e5c6cf0b950f0637583c08ccb1bac33246ab8de2269a2e1c6f10b85198637886ca8cbb1bc433046458de2191208dc65d0235022e32e808a8c3b197430e46078dda181a336c6ed0cd9181637b86048be71bdc2f940778d5601da34cc6ab0d3119c635586708d071b6c36c46818db61b02337c6db0cdd13ce38184f28bd31c0c2f445758dce15d2304c6e90ae9181e37285748c0b1b8c2ba44f38d8e13ca2f9c6c909e50f0634083c08be31a0c1e0411b8c12046a2f6c607023517a6302811a811717cc04540778be201da02ac5ed00a917362f480548007173400145cb8b96000a54bca89152d290600b8a40869f0e141a749c3871a270a08ec063023922ee00a88ba93bb101c4aa494784de251a0d2c01903490f0617e83c0873b0dfc1ce4539870a14e223dc38308f50c3617c830c8073005401c4037802a00da01ac01500690c7600d831c8637006c18d431980360c621cfc37f073d02f600b80bc8ceb0e3433a43b587162772023c01d008d010e00e8042808b007402243b3870e0eca107c3870769030e00f80c28183007c0604175841e05d22a4c38d0a9106ae01081aa835b00840d6448b8716122a2a3c38d0a8d152e1c6854a891f0e2c247448987161222246c38b091915361c6854c82530e2c0944ad7875a019a56ac3b7016a0fa2569c5f50bd717ac02a45c5833a17122e1c5c300052b461828332959f02b41fb49418aae1584295822f11cd190e3818642810302044a0440389020eac20184a4916f02a4085423d849e08f403346e18e061b82366c0970b9119de39288b6869f0d3c29c86770de21b32566c46f07e12b2e21485ba95930ddc1bc81f8958f0aac3a846bb8e061aec2614a7b8faa29ea562c4f50b6d2b0e29d85b8958306243a94abf86da0ddc2b64aad955a07da55ec1f509fa05e425b4abb8a0a1f7a55cc2d104fd2ade1dc888e8b8b171402a4ab587920f32441c31507ed16fe23785270b7d1bbe29e856a8d0f1bdc34388828c1700c40a545e58bca0152194c49b06520f9a0a5c055029617962f286ef0c152ace02d805905bd2236158870311192ac615582950eed2abe29684c48cbf0e2c1c384a88c9b170432f42cb8596193402a45eb8d9e17aa556c4fd0b312aae0cb8aa98a4e134a028c10506f20142553c7db0fca11d43ec4aa585a20bca20dc01f003a1c5420d87109547135c29e856e954306242e948d38e06234a54fc26b05ed186612f861903710f261e484b8953b0edc1e74a9b871a0e242694a998e7e001a54bc56f0ae20ddc27a835c952b0ac429385ae952710a41f841e583ca0a12548c2d105020bcc07789d4951f12041f84a8d84a224ea545c03b010d2a261c683870add2a1e0c684b6950b0edc1f54a83872e1582540c025037929fe05683f494fb007c01183f894f71c840334a79815a11bc1fa4a77832207740fa4471877a11c41f34a758b0a16c2539c1ff04c529c60ff855894df02d406645e18dd61782536c41f09ce01041a64a6b862e29a619783e70d2219a234ac0b5027a0fa424e85d58baa1a52533c5190b35299612282ee94c722843094a6191860f3a2c1c4e30b05297e14f87fc8cf719ec1a74a5d83120702462c09f01a218b6462862c94b7278452cca13096d295e136858287fb0ff41ee4a5587320cd2529c6a50941294635a84b6949f0edc18283d1149b) (ReplayFast.packedGroup 6 0xcc31986310bfe19c42eb80cd163e0cdc0de830715c92c1e2bc857b04de09b43ab8795160e1f6420383ff0fa230be61387d6960f15ec136879504de1d5c2bc80b5160e1f5c20987d1006630d4617859e986b03342fc8c33911628fa583ca4f013e2c1c3ed4c31831212e2001c003055d18de1338637019930b62208c2c985f105c233875701321dda616c3b7079e0f9c615c8910d25307e136857a983b027c583c735147d2b7e22a835c949f2c1c2bd8c1d0f622c1c51c87d915be1f5c60f84190fa2231c52787dd09ba1e540c284b70d6e167c4548431182d307e583857c983b1f542cf845d089a306c2ce4b07983a2b7c3eb826f0eae09b43ca8c2b0c62225431988a9013e1f542ce859f09fa10c422e844d153a0d743ec8517183e2c1a615c09f147d2b7e22c859515bd30a62078578984f0c1448c4c25915218fa527c3b7149e0c142188c23896a30864a183cc949f0c5c1db8305149e12d435786b70d2219c41f583e7065e0ccc237838f0192129420e8756983f1ec425a83050fa2139c5708794983b167c2ce87cd0faa1174230844d06ba145c1454c1b8a2e0d7248cc09f12313066091848e982f0edc1e18884982b103c2be4c138b3a167c28b8892982322744508bd2981f167428988930b3d30361f48b3d019522b60cf852d115a099a449c7d51125302e09e80ca98130c5c5ed4c078d321b0a602c4f50b39285e01981c1142e033a478c8f107b9300e1b88310980322845e7cbcf0b6d2ffe45084c697fb11642cf4bfb8d06195a5fcc89d04c52fde1ff83f097eb0c144878a0097e7063c12f468d801600343464bf1946e2bb65e28ad4848309541204a498af2135427083228337026c0cd8aed10de29243d684e709ba207c434855110ae28e41368bea951f0ae41324925880a2a3a2a8c305062e293c49286850d16228433784c30aa20cba524c09b17e221a426d8a4894df00cc5374bf195da21bc04d8bef833e2fb65f784c503122fb451f8553112d2fbe3628635147d2fb60c4861897d70a743fd4b618632199433c4aed8136138c27087ad1493207c1828919831224620cdc861088204f404d819b16c21eb20cdc86115da288440f84e110de136c434813d0882026c0cd8b390d121a9424e846f0d1e176c06580ad0942034434588950d0a22843a5838f004a292417f834507ea0c92524c4b9096a06cc2a884c4833720e4406874907720eec1db885715d61b0c35b819b097212d40c5817f0a0e13fc447419b86160c240cd83190cc6170c0bf8b6c8337131c261819b14912bae2ff86a915d517be2f7831895db2184220809b17d62bb25b0c4e309ce21bc5b0881e97d71a3c2ed813d01961a243528441016a215c203881f13f61eb42718a1d10dd047e08f80c095db2a745008aec97d302941ee4be7833e27942648be58d0218f25f1c31107b12b5e25384ab09062b5a5f0c44b08fe129a5efc50315c12f761de83bf111d02de473867908ee171c05b89bc8cbb0614112850914b50c36186865d0bbd2f6e0cf84c70d8a19044f24bd9872e00cc2828305096a2d1419b4bd78b5a2f5646d85568a87150c2dc4bd3833e13142938b8904c5294e1cb8a5313f12f4630086a4979f149c2614bcd88ea16b25e5c3d516b20c04473450f8a1e2b825e4c3d1142a03325e3c3ab083212aa5e2c6990c7d2f0e46d855e91ff10fc47f8598978319bc3454bbf873605144be40c7887e0edc23a8a4707d2031c24e4bbd85822cd45ddc8cd146d0afe16089e5119a2cca15ec2bf057a173247fc8ff0df116f615885bc916b092c45a4bb997062e7a5dbc10d022e12721e0c3c10dc12ed629d85b697671c4c3bd88e697630c2c0c584b8975f18a411b4bad87720f325d5cb4d0962240a5d4c1350162033a5d3c52b0b5d142e2858598974b0bf417c83cc97470dfc1c2855697432d245b888e68a5314a42614b9f84c62b941324b9d8cca0c642634027804e062c0e04b9b858216ba5ccc0b1057e09925cbc50709fe12cc33d85cf0776024c1e84b9590760d725c9c82506b92e465a685190fed2e3e016813901a12e3628d851f171720cc1ae4b89856216e25c3c46f0b6d2e16112822d0f652e0e16482c70bcd2e0627e8b7f831212da5bec17f096d2dee09f84a0965b1584596839b0bcd2de61dd860496ef10cc24e4649843e081410481b909661562001c0030c912dd61bf8383093d2dce1c9843d09350d961e7836507a12dc617e82f907a117961dc8427079d01de0a280768223043c08885b0829b17940a64b6f85fa1b8203bc02d045e0e6c03b42c58b2211e41624b2d8ac215641c98b2c8587164416185310b5d2db65ad84b906121aaa5b5c79f06b92da6303870696cf0d0c03f804296cb141c33c4b63831e12e25b0c39712392d7e29685ac940b18c444a818314092d7624f85550b652d6e27f84b696b30ee421983ce96af157c24b85b296ab14ac27f8558858b0b142d84b5391b615625a8c4af123d1936326830c969f18d412f4b4b90b62d2c4284b4d8fda0d725a5c3b716712d2600b801501992bae57580ca968f199418c825f0986286634086308cfb286452e439d873a170433e4b4393521852510c09b08822d0c5104b37966e0cca5a2c9370cd52d0e2fc889114012d060a3813b0f0d2cfe1f48b3d8d2217da59dc9390ab12ce604d8441079d2cde4d4866a966b))) (q (q (ReplayFast.packedGroup 6 0x4d423b8b3f019d11ee34e847a985f051411781d983b2033a612c6830bf91c7e38f8c6892ef06cc06647d388b6057c1ec84ab06d60c4238fc8930fc602dc0cf871f185e10643ed84130fae101c3ec80b518fa3094133471f991a02dc44987e30e3e1f4c4bb87df18e21f5c65d808d07ba10c4282888508e21abc359822f043e227437c8cb30b0a166265dc9770fbe224c63787e29973181435e4c7192ee1f7c6468c710f9932de49b888492ef30bc0cf84bf016e06bc06288930fc61c842708cb70fb20c9405a8bc704ce1f6c31c889118fa25da65bcb23185d32d644e88a104ce131c441c0ad110530be0cf84bf016e1c843e88323006632c43ec8c2f0312277c309889d159e099a617c0b7033e1f4465887d907fe30ba659c19f04ce279405882ca996302d418b826717ca131a644cc890d2d32be26a8ca8995b0d0c17f850509692f1e20c83ab0696010c03d807d178e12a42148a969777224c3f18585016e1f6c5dd89689957176c3864ca98a7a256c26984af042a06aa57ccaf9019d23e62d888f90939329e1ff8c60994b14040bf888e994702d418b8a8498d331a43ee4b5396a616ba650c1bf11ea09a264fc50514793276593852d16a502de05b8c85991a1f325a2c0a507b511c60c48a5a816f1d5c05b89650fa102de3ab8471016e1e523e7c4b5168a0cba05bc27110fa1f5c19388930fc61c7c3e787d30afa32144c2840b083a1a1434587dd0fb21f6c34888a10cde225405b4abb91262aec3f14c9b84e215f255dc4e3157532161388c849933137427187dd0a5a1f7a642cc850af9325e26e857e990b224c3f1840b083a105c3ec87db190a1f5a238c75711261f8c238826f192b0a7c3e64c938d7a324644883cc991f067c4ef832b098d11c63ab847113fa1f6260bc2b1025e0bb2238cc170fba15f444987e3083a105c3ed87d7076e11c457a87de991b224c14f87e2982f15f420e87db082e1f5c44987e3064e067c18b843f182d322e012812f01b9322634084c698eb31d424d4c17982e131c643c6810d152f3e2378bce990b10fc60b4a4d8826262a442c50516fd11c618283270a0a0f0c21f8a4d110902de1828317147a12e423889bb0986131c2868501031e060410380b694c315cc5304c8388620f3a640c1890371075e0eb84f2929b139c4a64c7f8a6214ac4734c7d876e027c5234c7b872e26c263cc4dd09a52f065e0833694b32964351492b880e24aa4bec505072e28f44be86a90d6d236646c84c898ef0c5c19a43298d520ca41e646f58b321bd424d4c758baa0f9a639c4d50afd28b62968a2c98e3224c3f1857d04da09bc3ca8757013e31be2828c6d947e062444b4c6b85fe12d2634c4af1201301e60383ec98cf0e5c24f48e991d20992630c3f718c20fc2632c51f0b45318e2d988db187d318609580c0988b14b426145558aaa2bdc2c685ae9787195435286d70e0e0b9c2d98969026e0524298852b0b1e239c5968af706d2126a579c63f0c761a643838c4491bb237424e455d85ce2fec2ae4331828e0e5c118802f05ce195432c86010cda1aa40688af306610aee15d853104422f0c2d94301887a0c045b98c5f91ba0f32629c58d18a531761db83e698b70cbc26188a10cd1316615d822105cd2d9627f8b6498af25842b04c558a5a2c9c2d9858d1641314e2c788e698a311d45908add06060cba627c21b038d31362c785ac95ef0e6c57b48c1918212e2625c6bb0d5d31262b88569041a1532623c09913f531161f4857312d1310e18a83ec95bf231c51e498589ba15ea449c8930f9a0a744c287770b3a145c56f4c418b6e16e423782b1093e238647082e692ef25dc3eb4c3f872e157a61ec5090ab1304e228859e981f104c5124adf8faa167c28f8ade960f0ddc2cf4a6b8daa24dc51e4a5991220f3a527c14705cd224e5838a6b0eae303c3ef8c3d182616743d884fd11261f7426e84db0f2a1f441128185127700cc52c81c0912730f460987b1181e1f7c449865d0f29224e49d87d9187a167427e8c0f0fbe2c1c52787db09ce1f441cb8317187e1f942cf8451112613d42db85b905aa122261fc52d136223b647684c2987b24ec5278a6b160e30f43ca84e704da10842be4c3d8fae29ac3ab893b0fb2062404f8c39987230ee4ca8a9c98731a2c44a8c38981f24ec3ec8a6b0eae2c1c27184e109aa1e543e887dd00660c5c60787d7076e0c1419986690d2221fa600c2d30a9129ae535879518021a2c44a81891873231c25b4c0192c6105c3eb841f12761f644ca8c16954f1a4c34b89370cde1a0425c83330366131a535c93b0fb2258c20b87d7076e107c3e88b07149e1f6c27184dd0fbe1f741828397062e0cbc535866908de3004553498389861b0c35f86990e0e0f9c4b7c573179924ee49d89ff0ead24ee5838a4f0fb61f54390896f0f2a138c27384dd04da1f7c3e887dd11de0e5c3eb8305123a1ddc5f6859d09fa12d435986d713621f944c18981127524761cb809b123930de4618a00923b04f4220891c9277053c49d82ee97db057412882f692df2fb40468099013e1ddc3eb83ff12dd2fb65838a4f0fb630dc3ee819f18721f442708bed0fbd30e652787db160e30dc3ee87cf0fa628fc0cf80330c6e18ac3198631113a17fc2eb89e5163e277c0df817d030e08045204c378f9e1f4c26a84db0fbe1f4451f8189072e) (ReplayFast.packedGroup 6 0xa02698c4550b3d34be4c5884691f3111c0a0847511f105f60c3817d0b8d34b626984af13a606aa67cc57909aa21a427187ad09c2207c67c80ad191f06240cf82670c7218f449b85d70d02323c25c4a0d8312175c44a8b7f097213f417f8571069a086c5064d2b8c821ae267cc98b19f128660cf8a3f1432131a67cc3f7185f2b6c1914bcb8a3a14545ca455586fe15525b0c02d185d2cc60c28b30873300bc1cc452585f62d82290c52106aa14925e1c475178525065d1894087a70f4c5e54c2f873630ba5ddcb75177531fe17c8cf88fab0d6c3ea4c7184da31c257bc38518fd2b5e1bf8af68b8b00642e2468d81461a32364c65f15ad1b1e36386c896430e0c5904949927a25225b0c38316c12f7617e8bdc97671dfc5d945c98e2e17225e3c4e1178d29260118a4895bb006c56e49cf971a273a08ec05902392e3628b8b8c9a531eec1ae4d27906e0d72268c02109a10c9601183248647008c191452987720eec2e786670cf60c642944d25845a06e213dc09f04f6099a691c6410c11321e21883cc87a30edc18b8305098e321c1e84d21862e0edc18284b90d5e1adc348867111520fac19983d1015a009404680e29a3f18740dc4c918d5e12e257dcc910cd50e661cc8145066a2bec0674d1d833e062425c86af0d722274450861d04ce098c26281b9037a02ec10482e3052a01b41654d1b8a2e167268cc0b51815345e1cb832e9a2b067c6584d1380b200ec06180e496c70c1c5b14d11907e0d72687c65505cd343623a8bf09a172d444334d09860a0f42628c27f03ba247a5eacbd50b6517be29680fb12721abc359839b11421b5c6228c510bdd341e0e48191123d2d8623a847316c13146284821d0ab119b61cb85850a0a166437a86f90df61bf423c866d0d061aa42ab84a10a5614c40a28c509a0b16142828443086a31fc5eb4d03803e008c1fb4d018d7e1c1c5994cff91a61a8264cc181193124e628480fb127226c2190c023064133f623485a0940f0bbc178823f12f9260e296898289e7026c50341d383a613ca67dc3990292128267cc303060e223a651c305194633b425c4cf788ea25a42b983e699eb16142d64cf38ad615bc1b78083076533562b88cd50add33c61f585758d3215d2677c2f705de0b4c4be4bc1860a0e5c5e08a0099db1a6435b4ceb89860fb45c3c527170d301e18b80b5180e130a674c3ef0b6d23b6476855699cf16e42db812d091123c647883de94b305042208a5899cb139c6724695876e1a52672c41914ad2cd61608b3499c724e425b4ce18df21acc25d42278fde089c3de4c2b88ea31f461589bc99bf0bb410c897c910f0b4c4434cdd8a0a12da66dcb830bce336623c85b094b3296424e4cd792fe06b2669c5050b0a334c2cc4cd589ea153234ac4410d29334e29688d30de525be23a852d098a1b0c35f86990e0e25bc1f443d385fa0be41e949f9828e27e2668c09d00520342023c04701c913462688322999f112454e4ccd984e1e92665c0a101321d8a5f5c2ab17d5332600f89d6998f1e041ae4c5f98be126a662c5730b59260e18b84751305330e1fd845917c5274641b89d09983018c03282de997f0e341c585b692ef25dc1334cbd9486166264ec1890122097a64cc4b3172e0ee41e84c85886e11cc24e4c6b8cf217c42c686e098d30e5c24d4c018b4613f425a4a8798d60f6207dc509150d03e607c80fb0941274e2a289d297770804250849d00ea04642e64b53840607fc2624b3f8302171a55dc18909792ab62348a6692fb05740a7806680a3014408348c58a2616723f0c0b70fc101be036806f0ac1224e0ac8a9e8fab10a45658c010b6d1f46037806b093d1c7e2ed80cc816f1c7c3ca88930fc62cfc05b472187fe15fa05bc8930fc61c7c3ca829f0f9a231405b80250faa1c841548ab10f622fb412282ef05ee32ec158812f029e1f6c03382151776073c3ec84e309ce23bc3ef87d112fa1f5a462c71f0f2a224c3f187d50e421f9414f87cd04da0764177898117da2ac21dac3ff07b902de64288930fc61c7c3ca80b7048a0aa43d841d984a208fc136898105e20ed42dd40b78e3e1e5413688c5016e03143908aad0fb62d4c3eb8c710fb202d42bd889b129a0bdc55d87df0fa204bc1cb81d896a72ab438f879504da231405b87d50e420bbc17b82b1025e04845a9898117da01ec3bb809b01a217dc2fc889d126e098c0cb8cbd039d2d4e158871f0f2a02dc06287e505be2eec02d82150fb22d4c2c081cf080e01125a9c8930fc6161438f879509c62aec64c8b530fbd2ab638f879504da231405b88930fc61f543908cbb05de0bdc3bb82b1025e059c4c087e5155a1f5c04d844901a217e44488937153a1f642028cbd14ad2ab644987e30b0a1c7c3ca826d081e261452b87dd09c62aec64e87de918b224c3f18c6904361c7c3ca829f0f9a09b45588cbb0fb610fc15487b1016e027c3ea872105de0bdc5f6812f029e260406888c500ce1f942fc8179042216144538aac997b1c7c3ca8abb09ce28f43e84cbb82be0bda634c71f0f2a224c3f187d718d21f6c2078b3f0af9323604e80910b8531a610d871f0f2a02dc062872118d232343e68c710fb202d444d894d130a0bdc3ef87d10fba04bc1cb80cf15f631da659c2b105dd31c61ff894d0afe13741918ca698d31c7c3ca88930fc62cfe1368c948d3b)) (q (ReplayFast.packedGroup 6 0x6ac1c688370ad2138440884d5105e35962718d150f3d357e41b8833071a0e1c0d5856909aa20bc65f883f09c22044271879f10fa357c2be4a9b853e2a6a6afc40b104a20a46a6c305076e11d418b8aa707cd351e41b883309aa019265dc82917ee209260bc38907160fc25e5c25f07970f2c25c4a9b907606ac2ce45e1806e17842e64a8987f60fc2511c1490ba103061c48063071603041fc49b58b3a20ea47dc47512d2305c24e41ab835620da16ec1650cbd08a620b84130ec2345440841ab85ba13f441988fb035613542708811105e1eec1148b7e83571eec0c281af09fa0e1c1c6856f0436019452d882e80cb019454d84af035523ee16e883306ae2e345e5871f09fa23ea4b6c1890379254e18b89531479253e21f894f147924f668a882891f72cec2c2838906ae0d641c3838b06a20e345bf86b30df20a7c3f6824d0ade138440882ab198e23ec4168599087e20945fb8a2b105234543b048fb870e0e2c65d815f0aee12a216ec8330f3e0b7441b824909c62a22398c1a70c9d1c7e41784af0c9d0b7616e879e8bdf010449e435f8572098a16ec7bb10660e1c1c6829b0fda23ec27188368453061435786b91142187411487ed033e277c2638033062e1d844ff8828845318740c2822313c1089e2a784af0e620b74113835106b21fb4136859d0b3e148c0ee8245050a03fc17b422792da00144da87f50a5a26243f987e70fd61c8c11c87b3044e0f8c2588d4706be03ec37889390d5e08a410e83970e0217bc1648c54844f00144da85a50fea08e44c4854f064a1fc46ae8d4d09ce14b43d984690b460dcc1b7834314960d1c07d86f108261d6401286b9044e027c05a871e936b09b42a342dd8e62288c6af806500c6169417082dd136a0a6c3dd4d5f960e35362588d469267283c1cb89329a8f0d740788cdf82ee0a12511cb3b0472288a4b6cb3b160e167c22a896c96770e341c585b7107d2ae614d87c294471cc42a78b070b3a12c429146f18a121bc2398c83b04721f242578869101a1d240028177096209fc14280fb056203c407786af06ba2284380835f05361fec1368ab9128a2a3443b8069197614b459385b30a5e21842c68b208de32cec07d454797da251450343c7941e1acc36b83970aad08e6257804c82df045406540d99a8e12da043c23d0a3a07e2026cd4d06aa091c0b9800503ba013411c8731157229dc0fc81f5159213f428e836f02f2151c06c82b1128a0574043810b011a02a401e83c7147e18ac318889d112a279425e8845060a206206cc1dd009a001439881f502de35340fc836f159205cc66f821904fa25f4043810b01b202a21e3c7af0f42161425b86af0d721acc37086350df216641e3825e8473353400281dd009a26d46b280810de2064411c81fb01de35c2378c2471ada288c37889b49447288c6a6824703ba01340fc851d053e1fda378ca23035e35340ee804d04361bc40fd84fd0a3a21946b58a5a8de3086c1588a2302f21bc46af4d6388de2b52511c247053e35bc5114d4d9a9a25b26afc99d10c92d3e04f843f0b322d3c37f424783ba01341238d629337351c5bf42479a9a0774026899b1836357c1234d7186ee04226afc21b03ba06242578d5f10d135be15889b4959b22843808c4516be0c545664d61857226726afc27f056226725d2c8c3147d2d5e5d280970b852af604f876c94df195436b8b5705cd26764f088f513c9266e0ee804d14dd091e3d6899d047105ce2578173136908e60028a77048e08e24bacabd03f105ce02681dd1ac6266c00281dd009a25d439886f102e607ec27e8d6f1ac1266e026800514ee091c1058d5f133535be0c487aa9ad706243d44d6790da14144394d618ff2219c3d58d5910d9355614f87f492eb25d42098d5494471fd46ab8884869b0d341a284db064925d64ba840f144525d64ba841714451bc60ee827f050a049c02680051a9a08f4378497592ea26d26adc7a5045a21724bac04d03ba25d4537c17303f527e62c2896892eb001427e8d671336049c11e820b00ce091c0ee873104360ac44fc8d5b1ad6023453789751ad129be3f98a6f0fe127e61ff8d5492eb25d432a86570c021a0c4fc8a831ac127e63d4876b13f2206a537ca6f0ed61fdc05a814711d129be6b083970ac21b7c32d85db1ade25d4537875892eb25d41734d6f8f5a35b614f87969ad700146b38081009a3534085846512d935a6430829f0fe535866b0881e92eb051c4ba4d67809a35960ee8d6382e607d26b0c29f0fd101366a6804c9abf049c0334d5d8fe61fdc3f487fd13061fd26adcd4d08ce168c60dc51f183535661168a5a809b01344b646f183f214743784d4f8f4a1e6c3d18d4f0f4d35566a68a231aaa25b26abcd2b13c9288e0ee88f114460f64080828494470774188837302e6288a6aac30f08ca0f626a9c40b083e0c82583cb070b3935460188a549a9f1ea44c187ae991b34ec0668c8d0bcd3536078899a9933027c5f98c9904bd352e04f83ce8127024c58a4d49845e087c59042cd859a0a0a6a3c52d16752cc61828b309a8b0dac1ed4d438ade0dbc2b54d41887e0f5269fc4290b6d34f62d882090b5934ee0a2802d019d078e16681e29a730bdc1788257130134de1368d34948b29141378bc6985f0ffc6538a4d185d078e0f1827e997b22444538cbc9a6b094c17b4d3381e2) (ReplayFast.packedGroup 6 0x145c5b54d7d947e27a62ce863109fa27a26bbc08d05fe35da6bdc45506b935e62318b4c9aef10c41ed4d7588a2300a6b9c459180535c60c681890f2535be2378c669adb08e436c454784721b6a031c0630a8d08e60318238809b018c026408780c6021a546c0631519306e0318c1a99df018c6774d3980c634e2123c063048d05ce0318172940f018c50341d980c607624bec06312f9090603182409467018c519427d80c609f21aec06306b9020603180809347018c4d1498180c62602548c063152108f6031823c93ab018c4ea48bf80c622fa4edc06313b52516031894480cf018c0334d6580c608e40034d5f80c608e44814d559aaa21a26a3c06304721baa683c4550a2e344266fc7cb055221da661c21f15b9330665b86d4997f25c43fd82a90f6532ee5f5878f053e1de252fca5f10ed32b62cf8b070b3a26242268cc70a2e1dd2655c2910fc13236031879104721b6a3e9c7d3014e23c2615cd070f8d305e22884631a4d300e60183d897f712bc3734b7b853e215a59dc2890fc12bce27f88e6948f0c143458895118e12d20ddc1bb148d2a6e03f8085039d29ae144879494a30a743b949b7853e1eb24dac2ab052a1e3441287e0921b0aac3bc845308ca12b45a6483b852a1f821b8c45906e20f6241bc2930fc120be2cf8868905b13842c0464f8c9e206a414c12f019520960318239123d20464c487828fdb2104613881486e30dc466147bb853a1e323c0c29d0f091d864398861080a215a398ccf910dd193e61388468bdf0a743c3438d90921e3423388728717097c486863086c712741b1849e8713212c3c7846508a62e52063c46708a2118c66340c190e61f1c4ac886c80cb0c144fa4063906e019441680630fda031c41d829d13121e02032c06507120e340608731105d0e1e26e827111bd06ae23a8af28183030403187ed167601940d58389070e260c40884e707161d840a385ef104a104c1a58025016a0ae40678cab138d17be03187ed03562cec060898310220e2c3b0847505722b5446589c687170194273841f0bdd03061c4838b1052030420583f086b30e5c1abca6b0aad0306060882886a31eec1734063936a019413681ab0a9e0d641a8806314ca148a031c0631676169466040638c9e031c03281ab06ae018c11380f319bd26d606389b4929f0c5c68b493387362dea41fc64b055d1e7e2e78666818f20dc032829f0fda09b459d80c7105a28e44148ce510221e7c0d58c15104a141451688a31479031e0d5879f00ca0e241c385850a5a20fc4148983179a204438284e7126e031c41284131959031e2c281ab0f3e14b441f8829179a1c2c35486990e0a22444c1881100ca0e1c1db843f018e0f343b082ff14d920fe1c4838b07e20e241c58bf7104a16140d58407102214144a7479f80ca0a7c3f6826d130a20ba398c73118f10196032879e808b01140e34833862e0f9a400c40b07e5019603288368e5b03dc079471f811a28fa34ac189169d197e2b98b5e8c8b29442cc46378e0e29ba1beca4f0ca20b7644e8a3684530c1428283cd037726dc2cc4065967606ec3f680650ec227fc41481ab05ba20b4137865f056220fc408890b09b620bc296819f098a1b14177861d04363202032c65f167606ec38f8065105a1064207883280cb0b2416382c10e5a0df4032802d00662e0c4088645080e104c4148825016a11d404f86950e6a30ac12f8183055d01960d781ab10021cb41be8a9b016a11d4114882f00ca136c40881891266066464685f70bf21a4449b83e916b612dc5b184b906ce2f72114c0b50452067c412809f0c6d2a6e1c4838b10522fdc203883390662092456c21b05dd1c7e59d838907160fc441488ad0e3d24f60468c349267099c47a81bc915b02d445681aa8cbf0e241c5865f07e20e241c5865f17ee20940dd87ed13fe1d842038833984e204232fc8290cbe20b4419876103761fb41378b3b035620fc408890b09b620bc4f288cd138d20fe137847503560e5c43e8825076e0c1462f8431087e167c41d48338cbe20b4414880106fa20cc4088033146e02d431c863d0c7e222c2eb85ff147e32744b68ba91a7602742e248339052197c4168b3b08ea06ac51b8bf10c7620943838c0f138e20ba32fc82903761fb41ab8359070e0e2c1a882dd0ec228dc05a86390c7e222c2ff865f10221064254815f198e026451f465f83761fb416e87610066033c066812f013e197c20788248f772fec2af41bb835608b40d7835706b20d4459d81bb105e019426d881103120a7c14e883b198e238c4c4859d104a20b427e893283770ae40d5822d06ae0d641a8852d053e279414e883b0c76331c4c4870714de20b20d5c387071a20cc0d5883703761eec3f6893d0ec209c43cf8d47031220bc2b6821b197e358441f493d906e06ac4198387071a15a427184d509c21e7c4178811127a20dc0dd8577182d1eee0dd8837035620cc1c4838707160e34136826f0ad2351c3cf876109c220bc4088d15184e32ea0ddc83715361fb40dd882d0f761d8416ec41d05b91eee4198837071a0e1c0d5856909c2204426a882f037620b451c8d65105106ee4198837071a0e1c0d58a9b0fda15a4271879f0ada09343dd818509aa20bc270881104360e241c58d5f0ec200cc6b6882917ee209418284b90d7218740cf81ba9adb357c3b08833070e)))) (q (q (ReplayFast.packedGroup 6 0x320451f8e150d1a066404b831a9c2f005c0d589e29ba70e14418822d18c52bc614d87bf102a248c429822d072e37bc2ce86d515e135b615c89e50a5a374c31e4a6b9ada1e4a172c2e50f2e29ac3cb8df99ada37e2172c2e50ff137560c483cb879628fa5dbc49d1c56126a3cfcd5f197d0b9615c87f905ca0a7c48a887286371e7c18d49159baa167a1c8c3e312290cce67d8bb715ba0ccc19781b507220b9c62984970b61245640e80c503120c146f786390d4609941318199122a1d144058a3f012e028c2e5859f0bea10c45db80bc85cb0b941938e531aaf212423a83b7106a202c3a2886713ca394431d81ab0ca21a143508707017625a44e385b30b1a163c29b836306c305242e88c53165e126c1b083cc85cb06244338d57103909d613a87f305ca102c20f884f10860edc40b87a5060a0a7c4308c218b3a167c27e843118422aea172c85f04eb03dc06282750816107c6a9857705ca1fac39187970fde1fc43f484751cba0b2416381891bde1a4c30a86a3137a385413081bd00620cb40a5849e9aa30b1c1648475033e0c5c70a86970d2219bc34086a11aa213240a58b830a66385a72ec7ef08ea1fa43cb8bc515561fd25e2c31713ca2f1470a42e585ca1e843d1829f0f5a2f2c3cd4d4f9a9e34fe2cf8b070b3a11542898b6a85cb0b9414d87bd1b622ae62ce851f1a7d0b9617282b91572397414480b70536397e72b87b69cbb11d45554e1f88ea10fc19489f8955737bc31c870504c62aac2d94bcb860a0edc2cf859d086213f46114ab9902a37bc31c86d50e0a389c131819709a6149c6e38e1f1246214a172c2b91cba11d455c88191ca2067c0c486130c561a8435781b917960b9424e4ab988ea30246aa8def0d462ae42cf8923086231a44324e5d90a2205472dc9e51bde18e272cc26304ca02e42e24e5784721b3a0dbc305065e0ccc24b849305ce06dc55a4e55860a1eda729c4091039355e42483051aae12e2728c89d13c9393e14e87910f960a242a387e49c9b02345014e4b9b8615fa710c4e31c4139262ce851f0a2e167c228835c8cbf197c1f44e218482073a071c01d01c537c614e878a97671e243c589830ef9296623a8df1076e0c1452c878b1c4208b41cb83010cd61a8c36a8c5f066e0aec24f8b5508661f4409b8bb29c8f260c4204e458f7e1edc4c187c49af312b41ee84511af1390e08a83e89c0f381c12389709c830a6c71fc7c3009b013454c4e3d904a1f1a71dc0c70f052dde2398b769c7314b435d43eb877e02241f54e3788ea0edc6f88a5913061e2a616c0a1185938d61528856927f15cc49f45a78b4e1312719c305184212e2718c5131af52a9e1828aa69b8b144c6e24e2f8f1a105c3c1493f927e16c2716cd3d093a126c0888e2b80e6052a1f3c2fb05fa201423a83e69c531644370439d88d234421b1c2e706c6127c115839c9c4f0a6c3df4e2585361ef2711c29d0dc538863c18def0ef9387e2d785b30b0a11d442b4e1d8882028454e4e1b8f821f6c70cc2390dd9385e24e836308661aaa70ac47518b92c961c08b249c2738343de4cf78e021a4417d8cf71009384600b801b150a1cda6f5c4511bd5383e14e87749c1b08e43734e0b814a1b9a1fcc48b07f12ad6182893711222ad45004e09826e1272703c29f0dd538162ce887291f3161447c4e03860a0e5c62f4a2f8d1228ba700c29d0f0537c640a8df10ef937fe14e829b0ee937f63d187a10ee637c623a8df086530edc382870b11221a641944dfb8fde0edc23a87e90e461f9c57a87f7072e0c040c4830518be10c421985a309fa0f1c50785310d5e1adc35986910d521b5c4de8c67021a25026fcc29b0f2537de14480b69beb1efc6f9c2390dc937c61db8a58806b0ccc4dd80349bc7378c2dd4a59814229626f7c9370c4137b612386ec9bd7118c6f4c4ad06b9379e12386e49bcb2b7419a4aa3875e2a8a6f1c48700cd37863f08ddf8f8e20943c64ddd82c205440334ddb852a02da6ecc4850b6d36966d2878c9baf305c2d14dd5895a369205fc0e101ce02fc01d80669ba71a0c6e34d7f8ee635fc3c94dd19b921f0206bc0d71251373e6bd859e9427284c3014b4588ce2d126e6c4b11a4d15a62b480850ad5372e22b8d269b93145c1ae45bf856216fa6e3c22d187d371622a8d109b87137427383229b8301b45904aa9832e0c545544dbf895e240a6dec29f1a8d341e3fe829d0536167c583859d0f22341c3e54dbb853a0a7c14d82890ea21d543ab8db9848e1ba267ec51f19f936de0af878c937326e40334c958a2e349a584cb09052a3252584cb090ff536ae3fc829f1b5536d614e82890eed36ae6d587f88fb3215c14a87d89b67212c14a87d69b631fbc14f884a9b5f1fbc14487d69b5b0a7c6d5c29d05360a243c687c71b531f846d3c247123d369622a84691a4d368e14a87dc9b430a9c3e14d9f88c60d721c4c3c3018e0e226cec30f06b9366e17f8c009b3313f43e74d9788a234426cac2a9136b26d43e34d459a8a12aa6c9c2d11075261e22b840d130d3646149878e9b1f0aac3c34d8d90aa2a262408a889b1710c44d74d8782e61baa5c8c7f70a262e420ddc43f037533e66c3840719f1362619183f09b0f1eb440f8d85984e212a6c1c82109ce1eba69fc59f0a2e11545c945638a9e16742cf85630a2634fc4e74d81903e248c3db4d7f88aa) (q (ReplayFast.packedGroup 6 0x2aa2366c7ef0f2e23e43f787970e461f9c1cb8def060a18e433586a30e0a0cdc1328c6916e616cc018810d0d9912f63f7879708de11d43f884bd036e2bec55587f4897b1fdc56d84bd0fe92bee3f78797036e0e5c23a84791bde0c145bd866b065e08bc6614af1835609924aac89d0d221c044aa4629872200543f78797018218a43f48af115e7262c3fb4af1802a2aa63cb8725178a27364eb87f48c5318a447cc7f715b6396c3fa462998ce37bc3514015853a0052292c31507e10cce1828afb065d049e57b8c530b5d005600a81270ee50c6e2d985b10b1e2bda172c19706bd0aee57b82bb15e62f52093c0150a4903ce04b8b14802b0a7400a40d7824e03ca00ac0c101ae1e0c1728014836f06dc4f242e588de11d43c2877b0e260c6c3c482e513990c6e15c84bc802b035c06087830ef61dfc389829f05361e3c3ba89230f1600543c286f7063500563c1829b0eea0a7c3c789230f161a343c480c507c60054664877c85cb11d423c838305720c146f786530c7219ac3518705151e098c0ce833281af035c14f829b0f920e441448d47016d035e1c88df701ae0b922d3c59f160e167422a851317250b9614d8e12836f18ec383863d0d02067c2d38b2681af035c1c88df7053611d41c880c1036e0b9442989230f7d0b9615c829b08de0b9425e89cb0f86248c43244bd8312067c4f286390c7a222c49b8681147e169c31442e5853616541728d8110350b960c4830505ca18e449b8ab507e7258425e42e5860a0ae4554847508f20e0c23782e5151e098c056819d07e60c8c56d88091bde194c33586a30e0a0cce47c8332955311bc25f8d8894df08e449041b7853611d46fa846f01822aa44e5829b1cbe18dc116847508f211bc15c8af10c7218f444e863b0cde19443838a6f05ce14c40a48add036d2bc653f8a8e9553390431bc22d05722794296863b0c6d035e1c880d71bed1b362198af68d1b0ae45e240d78722030406b82b90d1a08e4491879511961b34490495584c6385455485b291970e041c288271c2a232c2d947959c2e1cda366c2b91be6062418d82f919ee3242346c29b1ae21ed438d87b90f7e0c6c343c7c50b3e167422a8513139d0c6e1db82b9045a2bc45e186170c5e18ec6408a5d147e21ec0ce81990d1a1f4436640d7863608e4491892105722f1406283e31246005411c8e570d822a6459584db01ae255209bc88b126e375200ac2b91ba600544048741060a37bc32986390cd61a8c38289e5151e098c2d885b3033a16342c787950665005615c822d026e005c00a8019194104de6b682b911c2052409b839705762b741168c630a56374c5e5868708622cbc2d182f91b310c6e1f1829b1ae21ed438d87b917f61edc18d87c3199333244aa4bfb85720a6c3dc871b0f6a0c146f786530c7219ac351870513ca2a3c13185b10f8606742c68adb06661f14597868711c12f165e289e497970ae46e982b9045a23841cb8c6918c604dc0a482bb0d421a8c29585eb113a22442fa8a8f07a6025c05e4bc58a5a18ec38385b296f737bc18283970cd61b5419b855f065e00c4298852d15b92bc635086ad0d461c0432d89370b6216cc173858f0a6205245b681370bcd0e461c887f89557272c3f44a5993961fd2314c3c90c0915563cf8b08846b01d402a85550c5208d21c8c29d07221e324f8ce3d0fc124562c887e091f3125424982e7045606d46f243918f560e4414f8873122a215415c88671812355a3cac43d069d0e461c8896a8a6f351c5844391872214961448df90f290e4641a880b0e8a21240c48391064e0c6c48a886686370ae40cf89e50c7218f431f889d0c76224449b86810d5219443838b7f0972131c262831b09e20c24292439190920ae41c8436393e209921b0cbfb10890c6e2d885b30ae616342c785370a5a0d8c09b836081830c6c20b80c110bd10562288d9e81830c6c20b80c10ff109d60cf8a3481830c6c20b87ab04ea0c6c1e18401082e38bc15c80c11c6a23e443940c18636105c200841504ea0f0c717881d05722154604886702820ae423a88e10b2a0a846f580c091c308b44708c66863709d418d85ef0fe50c6e13a831b0ef21fe420587f114471fbc3cb83299c3a02845d2417d8142097c1e783bb02f90c6e13a831b0f56102c6fe431b84ea0c6c14e8d53083e102c1948e2e8d0f04dc51143298efa0ae43c2847518121e2452c84d515550c6e13a87ba85cb005c00c826884eb09d420b87f904ea0b9420b887305461f1c14787e1082e2092172c8e304eb09d43f982890536386a13ac2e5083e102c13a831b0f2e1e8415c83290f361e843d182b91c3e1eb41828af50f520e5c23a83b7132a317a194c79b0f46387c6a787ac86370b9420f840b04ea03dc062831b0fd61c8c3f787f10fd20edc23a8af10ff6161421f83291c5a1a1c3514af185ca107c13a831b081603143f487f10fde1c8c3f387eb01ee2bc43fa8d5117892bc66fd87f08637354c20f840b06362dec6d883b708ea0ae414f8e17101a20e440f8bc510d22aac6f784d50c721854382886f04c621ec4b4822d060229740ce803118a50c6e20f840b05720c6c3998803104621044098c09108a2bd4423822d1786062430b863b038221ec018802b1cb10c6e57883b705720a6c70b8bcb0ffe203c3db89230312206c1168bc31ac2185c31788c914ba) (ReplayFast.packedGroup 6 0x21635784b4810704a400ac015010602143fc8907129a020c04280150ff2241c47787f1070e357427188de810b02140abc29f197614dc65f414997661e12042c083002a052420b8271070e160c7258157010a105c14e899917661e02042c271082e01042738a4b06960c3c04241579c9624ac5fb83f7025635d424540c78b3e346c0634149897a020a09bc29d071a167a041c08317d604dc3bc80830aa904de14e829f010604dc3c782891c0e02da09bc08301c325ac47c40838106005419487ef1c021fbc6fb827101c2165411386e681c3226c423408381c2020c00a832904e2160c64b81370fe20c946ae804109ce292c1a5836b010b083c02d808519ae2a6a09bc083002a0ca413885830fee325c3fa852d0e461f9c49587e9072e0d5c49c84ff0a0e1ecc09b8779088202845048bc10d0a1a2c34488a10d061a94297855f1b8231a209bc01504e2160c64b87f512561fa43fb87230fce1fac18087cd12061644160816b164e1c1449b8b79026d03860418015065209c4205841f0fe2226c6df8d5c81070a7400a83290292005419482710b06325c15d808301c237da041c325057209c43c2878915e238dc056804109ce292c072834b01060dac10740e1802a0ca41388583192e0c94070804109ce292c1a5836b02ae083a070c29b04e20c842c182b90b2a1a7c31c863f11221aa431d847515e20b94056824701c21b3a34fc32105721654547835f015a065c31d82e5048e1b3c23a82710b061a7c34286a101c33934070812f18ce248234fc4750d221c0470a85b3062e149c378463b84e2160c2ca8853044e1b9215dc3291bee005419482710afe370c26e892b0b060ae415d87130efe1dec3be878b0f120e5c296835709fa141c2d1843107ee02b4132863d0c7e18ec34086a90e0e14bc67d8c54857709c42bf8dc309ba24ac2c182b907ee02b4132830105360aea180c2710afe370c1fb801f0b2a091c00342bb8c761c1c44e8e550f8a1f0c59385730e3d05266fb8d53083e102c15c82710d6a11d457880ad05360b940a489230efa38dc3c58789072e13744aa86690d0a1a841828a03093e0cdc0468c8a82930ae457880bb081611d446583b70f2a354c20f859505ca091c491879f0d421a7c3678921072e0c041438c670866052415d479f8b2a091c15c84751aa62274348870106be38542d981970a4e1304378cc7915310b9615c83b70f6e395438f889d05ca1bc238fc6850d5e0f342188c008de311d434887011c2a16cc18b852718f21f0a35ac40b0f0a389c2ca8de68d1b05b40d2467781460c2c4bc83dc8c5311e4704420385ce128410182348b53028c18583dd11860f52292c14905ce01d425043dd81462fca194c7f907ba0ca21f2cda70f190f762ca829d0f1a0a246d443b5870a0e0c2d943298f8e0a6c3fc41b78a5a1bc20abc1571a2504de3028b63156d005600a81371ad1030615c80c082e726a431c4137802a04a63f9859505361f04144829d0fb637b43c340c1836e1a3200ac0c1002a0ca409487fb02e604dc48683dc82ef14142cc86b5157505ce19487970fea067c09487fb002a03040b987f102ee04dc2924173826e0f7c17f818909721abc0b98cba82ef27e446689e482530ca46df83290182005409483b50fe21e5c3fa819f0b52023451f8a190c5622740bb83e504cd16a619487970fea067c060801502520ed43f8852587be0bfc0c484b90d5e2274450817704ce0f944f543b58f2e36fc3fa89e50c72222c49b871f07be0bfc618428788ea31a20bbc8a10dc216a44404129802a149419487970c520ac416087cd076a023448184af02ee1fd41438a1902520c545fb43b5876a11442318baa8c530ca43cb8677011a240c25787f51ca218a233bc3290f2e030400a89990ef20a9c3d989230fee1b346bc87f48c1719dc3d9452586521fe20b9c7fb0a4a0b043e68cbf02e6240a194c60b1976005430583288c6f20342c28b6e86530a7c194460b8c160054060899914a1035e13f80d70509182e06080151332182c14e899913b21e22305c6371bfe248c6f8439595ae14e41a786d1072a1742292c89d0e02099453c8a74897b238c3dd43918b3e12b4063432985361f246c38b08826f029465d4015802a04dc3fd82ab0ef212f4160879f0f9904de00a813702fb1fdc491859f0b3a1ecc5c88455054e1de209bc0150fde0e443f88475097a1e5c16382c9018a182c193832903120b2416385250e461f9c3f5817d086210cc2d184fd026e1a4c36a8e15165a08bc592417d88ea0b1c164817d176e1a4435689bd1c2a18741308b25045e06e2305c7970fde1fc439187eb0fd20e5c1828def144619ac35183370c16319a292c4750e461f9c3f5819f11a618ac3578dd502f90e4600a8391097a1e5c39280c1139a23642d589d70fea067c2378a7f0a4a132253fc46f0d8a190453f8266939b1fdc56d85790fea13843f48323159e323a46cc3e3002a1fbc25e82b105821f343cb82c705921c944e687230fce1fac0cf852d1552234c36988d90abe19dc5c248d98a5a0e6c1c985cd18a619945af831911b105f635086850c56126c5db839b02fa1732469c52d11a52aa62968397155210c42d184fd06ad2aa62968cff18d123e63fd82ab0aaa1de2366c1b7178918a63158a3e897b03041c88015097a18a436687e915e600540608391097a))) (q (q (ReplayFast.packedGroup 6 0x239c2ec8b588007000c000816d000203b400182b1031a182a0eac51f1699049e10284c481db00040be80010fde005407684310eb2027c12f8631112a26ba076c001000600543f987ef0eb21fe404f89a50d4617e40768797024e1de409e80cb094202b41cb87e9044225ea093c12702db0b043e64127854a1fe2076c7ef0eb21fcc04f89a50bf22c7c36a8615184e24643f486490bb21fe404f87230fce1fac5ac825f153a18cc31887f1112a101c5b68aeb026a179a001c001000605f2049c0af04c900462f1867e800708d400087f3002a049c3f78759000606243cb80110f9a16440c0818f01261c1444885910302063c0498705126e10cc39187e70fd62e5c4e486048127027c39187e70fd616bc2d8852b092a2cbc47480af0b9d00463f9800308820a943bc40038fe600543ac87230fce1fac0c480030f9a1644148829300221a14344889d0c861c0435282c5058616bc2d8852b08e62b5c4cb8263015e12840b6814501d900462c8809f0e461f9c3f58b5907aa024c54e824700221fc4382870b0e121a0c0c08a01172e0c242e785c70fd219ec31384070a5617cc5aa8aeb03aa05141194003802a1d643f981890f2e027c39187e70fd6000c342868f0d121c042ed86a5054a1de409e8c8501a2128443c800b07360e5c14780390b1a17042ee42a58b2a0bf2001c0150eb21fcc04f83d501262a7400887f1048e1c2c35480030ef204f42508aeb072e2c4a001c2790b2a1c8c3f380f703020634001424787aa091c18287e8846b00043fc4127800200543ac87f30fde1fe404f82350f2e0a943fb84e31a1a097c3f886330c622bfc4548895024e1fa2152c0150eb21fcc3fc809f054a18ac31986310e0222a435488951b160aea17ec22712050aee5ac87230fce1fac1e785730b6216bc23c85310a56091c56b87e9094205141e942a5802a06c43ac4235800200543ac87ef0ff2027c11a87f7184e1fa42708aff18721fc211ac001046a1fba147c5af061e16c2123c3cf153a15cc3f885b1164e101c2378a58846b06bc00a87590fe61fe439182731a1a1b343f88a110fea2cac3f441cb887a072a110c6a911522a7424e87f108de28ea0abc7d1019d00060008156834b28bc1ea40018002380400081a51b5d080e05a8af0834b06940008e0c83c3163c25c84b70a0e19320d2c0011c49049e18283f307a9014e28b81e103ed00066d6800105361f0414e8289016e38643c340018572091c0a3809f053a0a6c000877f0ef61dd4491878b00a61c3432d86350bb6190462c82e714160344118823480a7051c3ba89230f161dec3bf871300a6194c35182e716ee08c41104053828e1dd4491878b0ef61dfc389809f111622445ac88e9015e097c093805304620e6c17386510caa196444e86010d52098c0688b1f094205b44a8843d0b8e170c33c860d0349049e04f8147040500061238001028e027c15281270ca617e415d4127854a014c0a38127124620c44048741013e22444d28b59031206040c788e9015e171c2e785c30c1a0bf432881a5051d0bf60298147137e03442fb8601034a1a945978524854b051c093892310621d0414d809f054a194c31c85f905ce282c06880b104c607fc0da8888854b051c0938923106220243a0809f112226945ac8181031e23a40578a410b8e173c152828f8cf22cbc0e5c30907a900061238147013e0054000870d0e0a1c2c32d86350bb6190444886a918b20b9c50580d103962dd403682358362002c14782628363027c12f4001848e051c000823107360b9c32b86590d061aa462b84a080030ed404f81470362000411a41b1802e23a2000c147013e0bec00082f916e223a405886850d1e1a2c44e865b0c6a176c337826318b20b9c12f80d10362345c45d4235876a051c11a83b50536051c04f888b1122097c101c31b11d202bc05882030ca2195432c889d0c021aa413180d102da002c2e185cf1482177c1528039165e2872101c09f16b20ed40a38c5905fa051c62c83b5013e080c1e783d50d5a15cc00885db0b5e16c4068852b08f20f4c45d431b876a08b40c38a4f113e2e7a151c46f085d08d632986a316ee088625e843d07261282093c29b0d0e0a6c3dc87b5028e027c19488e90442222c093825f0e1a196c2ed864118b20b9c068826300da0a8a110c1470ca617e415d8234824f027c0a388e9015a34343df80b10f721c6c3da888b1122097c5ac8331086210f42d184fd024e014c118839b05ce1574328852d0a56227459782630c221a32093caf7024e088418d43318f721c6c1e78573127e2c9c2d783150f8614c4295831f0f6e0cc41e942218442124c2ae44bd98b20b9c093847916b908d63dc871b0f6a194c351870518b20b9c5bb8b5d08f2049c11a8b0c8653027c1168a4f1866194a187c47915ed0c06556859f1c621672123c2471b590bf621e8126848f00541448247016d0b9611686b105cd091e14e87510536091a101c09f16b2051c6a586290ae6080a15dc9bf01a106962c6889d0e02098c2d7853303490a962c682b90a6a16bc386865b0c8229cc1734203840616ba123c2470ea90a8e005828f82da2902123c5951b71072e17e82f9100627d43ad40838a8e1f2a00ac0150ffa020c43b828f0fca0a8c3e582a51919069e0cf8d2482d700c42e240839a0e005600a80831ad104a60c881a70395) (ReplayFast.packedGroup 6 0x5ba12dc7ed0f45089e50a8a9c8447143c0c28d1f0d7107861c08c5d104d06ae14081438b7610b44794049809212e465284b481831a04265404988722eb2013c4e50add000601380490002030460b81431a361f1a0a1c001004e012406083c30b2a0a841c6413784c609940d181a1148103062cf804880ef373448f404992d6009e09b804907ca03140138407000201dc653831f062a29346818289053a0a6c3f080c11be235943e240c18b2a340c06082270f11030615c8c450a5a1b1435f86410e0e196c5474077826e01242038d0305c20a7c14e878f161235944b84049809204dc209813b004d01262aa83e510820ae405a804903561d5a024c137004e139c4ae4027826e0f940628329044607845918ca7062a0c7c01387a50572051c3d487a70f321c5c3ce8c451c721afc32886d30e0e050c62c8c550726141c4d84027826e07841f280c50652088c653831f062a2c8c0608049004e2cea024c2b90091009e0a382b9004d01265ed8864804f0b841168a4f0ca2195432b8659113a1c0471c86170d06201c01382c300d200b403b89c5051a226402484fd0f8605e412d40c1818221720f0c1370446104c1f280c505c209cc59481370a4a088c20982e107ca0314139882d06520a9415c83c306920784144829b0fc21f1414e84bc83c304dc19383e5045a293c32886530caa195c3488701126e185c34183b506be25a41f381890b1a009c0f0435f876a20144288b270312009c5aa81e0869321746ad885b133613f414e88cf0f0d0a963d2835f0f450306060885a84470ca409b82231646101c1f284b30aaa0a944218d2f057208b45278651113a0d8a111c3e50a4a12cc19487570aaa210415c837d045a088c3dc855e8653149409b83e5018a10642a38a2517fa12cc152c55505490a8e0128937069104ee2738578826f149415183c30276165409b42a382760a8c1948848854704ec292862910920a8c1fd8370854704ec42a82a310be0f941afc2b9040506ae0d58a368547149409d881d07ca21541f9886d057202d44088d0a851b088c0c2889882770f9406280010d6a000414682b90a4a0f943858b3b07860a8c2d38781016a080c09d878685470c841518825082a12bc1af86ed028e11d463382dd0d410d7e2d288050e6e213c0a3829d0f0a119c2d184fd13860e5c63c819706be18e431e863f113a24dc34186a90ca212d42ab89c518ce3164181852b16410a8e41282a30829209640a8203102d0a8e15180b50406216c408c2650fa32f9451642a3909e21441cb829b0a5a0a743df878519fa119c2d184fd0a2e2f54151835c8e17000438585248f9b13742bc40018002149209dc13b013223a2000c2e10b4a0002152c8450182211a146c28d07ca0a9406285550d6a1e82259c5550f410a3614682a507ca031425987bb87fe2b6c38f44b3851a12cc29247b992461ef2259c59d0a26167c49185550b4e1ef41508e3a851b0f9415282b9051a12ca3cfc315194d12ce06284b30d6b0ffc68186b489671ee42af80330c5208b439988031086293c0a38397143e195c44c88e106a20c0c259868308f211cc4e28af6851b0a94292879f0fc210141b8828c8f7318a4409479f93122ff42cf8b070b3a15542268b930a2e1772152c2b90a4a0f941528b3a8f2b1e1468a87888eaf1554421455f8aaa211a146c555051a204220ac85304062172152c2a50c860a944718b070b3a167c22885dd0a2e1052152c0c50aaa1e8442088131a2a02d40198845054a10844218adb028e11d44708846854b1e844c4855f0f06211c09d822d05491c7e1918ca680031574000470b881e35ca378c6b3150d1b3617383e0844f089c00346b595de329a358c51d0ae10a9615280ce8d3f138c2bc469d87fe23c2343c40f15b519fe2258dca8187030c06f43e596761a1c33f859505360a741f287c68d0f19fc4b5416b805605aa33fc29f1b761a1c17085a5002a19fc14e855d0f1e029447240d581aa0fda343cdbb0aaa0b842d28015053e1574425467f883a005232dca790b6519366e18c6085fb0bf43ab46499a462792321c59f08c61144462835c898f006c00c84c68c77143425a462996760a742aa878d104a259a086c10d04c9044e44e811304c914a61db85288c4f028c5ab4395870a0e52059c0b30d3918461638b0a8b4f238c2d3460d86ee35fa305c4571a8917ce00d8b2486eb339452242e786ea0c42118cc510f8d050e0a1823105cd14de29b87dc8bcf220c62245e39116224464c4555865214942af85250652178c2aa80b68bc726242cf859d160e11346e485dd8a4613e406b4555851a26242aa45c198361eda2aac28b0b62167c2aa859c8b631174632455f8b3a167c5838513089a0d722aec29d053632b22aac517089a331a2a3c41914922f1a29bce3f0f1114d617f89188a4b0a7c17089710a6e32ea25eca6f0f1512ee17c84b4848f091c05b425b83fa07ec0ed825a81cf15bc2b885130a9900ee01d80e687e7167c2ce844d13a10f4e17d84c2878b0edc419433180ce085c2b743298b4a0b841e180008637140425b430f880e15f217ec2390dd10b16670859882e32b241bc8abf042605c2161c3b5173d0aee3d48d3f0ee50a963008d0e851f0f1425d424794d61dca11ac79312461ea2110cb230eb9000e494831316cd0006000800311f105b62738afe81db)) (q (ReplayFast.packedGroup 6 0xd74228884504ee2c8c1a4442d9032162421687688b13135c3fa854384de219a216c03f0f4e153c61382ab054e2114434867f0f8500fe39f849109ae1fd401f8866868309ac070433188a212ca172c2a91c7d084e699827f03c6084c216421589ca094c17782f7042a25fc17281ce842b048403d8341066100fe12984e304da160469b82ef0a8604844c0894500ce085410b8e210ade0d0401f454380b6016403d8cd71c4114e64c08de28a6f0aac43444eb92fa0b340ed80fd03f1135e1708d550536248c3e144a38b1210d42cc43958b2223aa1a7c5390da211cc23c8395069e110c25081450ba111f62f9819d04cd04c605881310195106e4fe885088071ac458243f5882615f21ebc5b10b3e16742268dc8876b247440c4349892221445a58a1510210d0e12182ee863f21a415482ab052a14da102c41f131506ce1db8c2081b70fc423e84850029035606d80d4801702d404f86850d1e227434886350bb628dc1338a8504be0334065816f040a25dc005806b1176015418b860f0365038617b82ef02c2251203bc07701c228ac18f433b89aa14f4696431f8f4209bc0e18813117a13544228323191e30240568841038b102c1fb41c389c2242a08fc9370c0a2d8c06940e19456211a03bca2900ed034e1df83bd17ba31fc31d4077908e09bc44d403f9a8633cc2b782f515660eca01ec26704c6045405e402797fa1034013808d007a00fc61484e700ee034c22d815f17c2261c18f84ab06ba047c07087430e9631bc38c411f93020b4441d874a81a72ff4013803d007e30a427380771456029a03bcc15181e09cc05288f9053a1dcc3c5878f0dee1e243bc85051ab100fe5a88bfd03862ff4013803d007e01dc06940e18b76150c25186c881a710340e184a9095612041eb83b4807f10341e1803f10aa178c24083f5067612a4069811e807f038401f816502be029a01fc03f00ef0e842068be100ed00fe1f18325081a13ac01f834507ae12ac0e1c87301c20aac6db403f8e8e01040e281c3007e1db432b87f913020bba01ec027011a2ff420683ab149a21cc3a288350806215401e8867064a0d0c27287ab033e347451f818905fe18c41a285d715010d0e52683ab081a100c42a88350e8a1d1c5fe887306860d2c17f83d71a3a12ac25287ab00f6120c4dc403d949a2d42013cbfd007a0eac5268747004e135c4ed80e0804f00f45268bfd10e6219c013845b05561e32013c40310aa20d43a2874717fa21cc1d5840d07b6129417f847f090634746ce87ab0a760904013403d97fa00f41a483df9b2a21ca1a4c40d181e222446a403d97fa00f219cc725053e1d2a01ec8d7161203841a48339018a00f4392829d083500f620682d713460b6445f803c86732a2420683df067215e407048d7881a0b4446ac7e111ca030e5588d90807b00f4061468d83aa1eca1c8c099072106ce0d9868c8cbf1a44380865e837f08bc0df48d38b222e6a467c183037123360178145019d17b604c8d1881d311dc07483ed119217b2465ca3514c606f20eac51703a90fbe1f78320918700cc45cca1313bd228e1d18c48913f312c5bf46bb80fa016c1d78cd48b7f02d434882dd0d7616fc1f6432b947e18c444a85d7031228644ef832b097105f60be8b091976357c0be8cbe87cf0f9c40845758b0a11d41db857515a9226651885988b0f08bc10f88e68a03161c2808598911309fc15285b891070ebc2b748339a2a2102412c47507d909260e681cf0492065217ec75505fa1d42166c97d03b60b32408c09b1a31201e000884d034a1dc23f1c8810aa627823abc8a314591c7e1ff83208e170d4c1ad85228d6b0ffc1ec46b19286280a34cc8a1138116ce2d685b30402314a071c01f01c5045e08b82648cb711445b5455f8abe195c724865a8cff16742cf84511719196e0d28ab91c0119665ff86688caf0b8458482e1197636f42af464d8c9a1c8232ac3ff02da1f3438f46538a3e3252328c30700522be22afc55f1bfd18a631e863f0d021a6467544038902100c5da867e8a4b16e429285ba8bc7363442440c181821a5a2afc1a512e20a6c2a3c8e30f79149623784fb8a4e301a265c18f167d0d8e556859f1b8a1672172c21503590ace45c8066834b0acc29281a50b3a13f41b1829d053615743b987751682248c3c586f705c912ce5c689cf0a261f121b1c5250b3e11542ce8b0706c5069629282b31b5a167c218809f053a0a6c2ae81a50ef61c4c3bf87750f0e2d04491878b097a1e040b6877d143a0c1425941a58aba0a6c04f859d0b3e2c1c15984551ba2051c0d2816d1b9212f43df41a5828e167c22a829b013e10c42ce8dc9034912ce25986a2834b170469485130f8a39540d244bd816a23a2259c9370bc612d221cc8691602215a216cd4306b910562938880844f026c220822687e7370c1fb4227844e34621f3c5f91122026c66743e5875e27ca1dac32506850ea622a8dd0871b333440b437d804624921b8c18d141d0d8e27b835c86bf2b6c26a853d19d2134a1a4c4190af215f42738272865300bc0148136858713842bd42b380020b0c3a782b10566235c3f2431f88320eb425542c385620b0c14f82b105661f8c13f874b11a90b0e2dc859f15962c1c2ce82b989ea0d72152c4fb04261522150c78f08be2182127c3a9049e1ac2146c3e31c222cf45a4416f821e) (ReplayFast.packedGroup 6 0x4bc309888d05e9014605a80330e8e0e8c0d7835506a6017c02e8057000a15ec2dd819305a20ba41758c3503d203d40fb808d01320144371460b85a216e226bc0050746122c3a38033018a06bc1a9805f00ba015c0118193184e2414653857d0e72122405a8c35011a026437185bb05a20ba417580f513de0142245c03300be017402b800506fa1ce405a8c27120a30d404680990c16057c37143a384461d0c1a9874700be017402b80050746191439f84db0e56135c37486b10916309c3e989048d631d1c322873f09b61cac00284d70dd215dc2458c150cff309c373448b800a135c374874f00ba1c9c39780130dda122c1cb8a7d0e7202d423a8203059216743a585050cda2d8468244d78e8e1d3c02e801d000a007c4a386ed09160e5c53e873908ea195c20b86e7060a0edc62f8431087e135a32bc9630e8d19161b6874e8bc716743a545b18e9e1d1c02e8023003a001400f89470dda122c4c188010e710e8e02f822306aa152c011802109a600fc3a7874306db067c55786bd126e1674442874a844f240c000874e84471d1c02f805d00ae088c113890506da178c395874f00021c943a38a2b0e9e000439285b10e3218ec01f436d8e8e015c02f805d044e2414111874f00021c942d88719000a0d5460784d515b62bd4515872b07fe1ba40198739016a0e8c2b8836d06d624f41f043a380be001412682e90e3a079c13f82911201089e111874f00021c942d887190e8e0014011801d044e1cfc26a8af504de1ba461389190e560bfc1d18346844f1d1c111874f00021c9425f85e30e561914046809f0e2209bc11346458b620cac38c45e386aa138445142278e9e000439285b10e32067c3a38005003a007c4a380e30dda102c39c831719123852111c747004600142a686ed04921c64657803f0c1e088c395822714561b9c3a3826f003a001400f83d70655089e002854d0dda183c111872b04921c640118747195e00fc3748d150e7230bc37380051442230c3718179030a244c12689ee8447092438c80230e8e32bc01f819f000a13842c48a4d0746178c37486e70ae2101c10d824d0e721c7411382230dc62ab43a5463b8e8e008c00286e9194e345439c460f960e0ce2124c7470042007400284e30b62240c2af871104e209222d8c74709c6008400e826d11f915363a3837d0e72153456d803f0b6215722f1c74700460074270834a8abb0014481855d067116c63a38023003a001400f894706ea1ba43958d150e32160e13685828a9b0df439c874700420074002840f083a106437386e90e560694392854d007e345438c826d04a6138c0e7454d8e8e008c4588cae86fb0df43a3431f88a20c7a232c2f305e2091413b414385a2050c498445388a6119436545438d9a042a29bc03313bd135e2cd874a82af05140ab442d813a2fca20dcae704c90f5e04680a101ba0564371431f88c61b2a07fca69170e316a01fc31f0b3e00fc42d84610f120a9c07f434384d60384178825112890ae610b854c81ff1f0c01f83d710b5021e0058c3a809b1414322403f863e021c3b48867009a1674583803f01fe1fd41ae829d08aa1e2201fc26f08360f8c2ce8b07057221ac20d8475007e2194026843110fa15f4422841f076e380c40c42b9809a00fc24887d50572339a043c08710cd03fe3fa8d550536145c3e14087809a0d0c3c480ff08ce021c43443b5873608bc2b0424b8d6e12da07fc0ff108a06943fa826d0f4e092c434809f009a10c401f8865069306242828a3f14c22d3a125c0ff108a06943fa826d0f4e027c1a1878904961f0c2ce818309fa097c318889515c10d0e07f82ab053a026443487f50b3a09b427e8c6d0f4d0b9644b8a3e81ff03fc434804d05ca1fd40d2829d108a119c3c442e585ca1e2415387c310ce03fc434804d007e21942ce8b070a2e0d74228884506920c3c1da42e581fe21a4026803f10ca1cfc2338845013e092c3e182910fba018c3d38225030626944338615163a20641878c1d10a1092e026846908aa346c1ae40ff809a1cfc2ca8d5505560a5415487890fba1f0c07e80ff0599084e2e688e709962d6a0f1caf70b661562087cc67021b043c08640fd85ee0bc41258944810f0a5417287dc809b01343ee8295105d013602687c30b3e0d0a026c04d0f12167c29b403f807e1f7404382930f11021e043830110d1021e6d1803f807e1e9c26b87f50e7e10b410988190566021c07e88af0f86219c1378769184e078a1a1c2a910d1078e42282a911c621a207ec4d70fea1cfc21682b30a86135c3fa82b10e7e10b40438a9110d60acc01f87a704262064191876904ee309c4228ca704062142043c73f09ae1fd4216803f0f4e084c40c815912fa053c3b48c27108a238c43481e305521f0c16681db01e203f4043835c8567090c0ae897d128a0d0a121c2f10b620bda109c4d70fea1cfc01f842d0bc6183c4a282b304860bbc31d84e1042518ee01f82768567135c3fa873f007e10b42f182b30c1f1cfc02d825702ba0ebc17b8a9104ee138466a45e389ae1fd42c488668567251415945b184ae25122c4c26f038510b63c4842d09ae1fd41268da0885b1e2401f87a70312135c3fa873f085a0bbc07082b10ed2026412f862b0c6622742ff8a37188e214440c8b2310cd10b62c48769085a00fc06282ab10d2167c583859d0a26))))) (q (q (q (ReplayFast.packedGroup 6 0xcc010805f00ba015c0118311184e241465386e5016a30d4046809907b6116c37140038e8e157400f801d128e001436c80210046009c36d836d069a1374001436d86da270427e8aa10d79009e0028747003e00742ae89470dd21b6402f805d00ae008c2d2837d0dca009c05a8189120a24a413d819f069909261248742857312fc15c4215897e085232bc4bf0d750a9625f82a4807f37a401f4391872200fa322c4bf11110cee19d803e86bf0d7c01f460f897e1e522f1c7cd007d039e25f80e68b6331cc01f458b8d0e00fa2a6c9cb007d152e512803e8a93325c01f4129825200fa0a4c4bf029115164eb803e8a7f2bd401f453d954600fa1c3c387007d14d64e9803e8a4312fc3ea44ed995200fa274c95b007d137e595803e89bb303c01f44db98f200fa26cc985007d1356657803e89a71bbc01f44cf95b600fa266cb01007d12be4ee803e835306a401f44ad8a7e00fa247c545007d122e257803e883712fc27643a3899e00fa1bdc4d9007d0dde26e803e86e7137c01f434d89b600fa0bac4bf02e90d1e25f8548835b12fc0d6432589a600fa191c53d007d08a6266803e844f12b401f4223897e0c920e0c4bf09d103d625f832280a3135401f4021800a008407a82490e3201442a681c1044d03d607a872b00421d1c3978013000a088c20e840f080a1ba437383a30e71014600280210e8e1074374840f0dce069439284050e720edc05a80f50e5601441bd837700660c145e4808d01361b8c0af810a839b001437381a50e4a1d1c13681cc84471d0c010805106de0ddc0028223120612ac1a382290dcd0d1e02882e986e60ddc1ec4229804200140d2871102b6388a111c0210e8e070438c80e584da088c39c853501c9088e51c8746838301741a9802100a20dbc1bb8747000a007c00e89470dd2129407a872b0916340c24740f5804201441b783730e8e008c00e841906890086028836f06e60d541a9874700be0174011801d000a1bb401080f50e560d141a3840709ce138426d873909121c643a1803f0a9202d40cf896f045103d6010805106ee07042cf80f4838300142af890281eb001437682230e861d2c010874700ae017c02e80f5120a01441bb83730d6a1ce405a84fd0a4209fc39f82e90e3200cc0e08aa10bf10ba63a3826d130909fe1cb8747000a34544c183170e321b6c136858a84471d1c02b805f00ba03d4482805106ee0dcc35a87390042031400286ed06aa008c124851d0e3218ec0f3873f195e1d3c1018bbd056209fc53d41cd984e1c6207ac051000a1bb4010834d060a13f41fc8573013e23fa010c0050dda1d1c38880210e3203d4373822308161ce40e6872b076e0ba43a1805109fa0fe43a5851f16621c721fcc305087e308a174c05109fa146428e874b0e3a10fc1828185121e0f32111c7110cae183a0e6c05106de0dcc3a38023003a107c1a240f5800a01441b983770e8e105c1ed80a50dc603d414e890281eb28ac3a3402180a20dbc1b9874714da1cac124874306aa0d4c02f8023004203d42d880f50e8e0924138835506a6017c32b83f905d103d60028747049209c41aa835300be240c194800109ba03d436d405186aa0d4c3a3805f000a088c02887190836073448180010db6157c38882710652137407ac54901ea15f2194c74704e215ea0e6c0510e321d1c194872b09ce0656010801d0e8e09b40e78245039a00140ca432988360d4c02e832909121ce402887190e8e09b400286ed04460d5402f854b07f215242db458b8a0a0fe401f8021003a16fc35786d319ba05e462785608a971d0c3a3805f004600843a7854b1306162a2d8c54b0b62162e63c873e8653014438c874704da106c11183f90b161cac19487110816195a2c5c74700ae008c00e84e7080e25221fcc9850e8d0ca611187430e8e014438c826d000a23bc3738305004200741948a3d097214240bc891112250ca6002874707f2017c1aa82230a9200fc3a180510e3209b447786e7060a106c37683970e4e1cbc35786b7113a19c419b8b8906510fe620d835300ba008c00f83f88837014438c874708360df43a780010e4a09b451c441b80a21c6411187430e8e001439c841b0a6a240c51485518abe1ba229ac747081e135e136857c88371d1c3978013000a1b9c0728419083a1cac37483a3813e002c50140e5800a1b9c3a3801d003e02ac392894719ca295c374872b09ba00fc071c09f0aa102ae00286e70e8e007400f81a50e2209c407280e302b602aa114c5b70db501463078747074601443888657083e102c114872a8743007400f80e501c6056405542298e8e007c00e894706a601742448739000a1bb451586e704461d0c2dd82d1120208a41a6cb070e9508a61db843f0b1608a2174c54901eb102c673405180a21cac3a383a30b4a088c1aa835300be017402b8023003e03d44828c0f08260fdc2a4802719cd03d6028872b0e8e007407a82e908320e8429a834c85d3014439580f50e7200140f4cc1d0dd903d63a38023003e101c1fb4051818a1d1c1d182230e86008c0028051124a329c37686e717b2178a028c0050cfe1ce426b83a304460d4c3a3805d000a103c376848900a215dc05a803301ea07042fb889d083507061aa8005019e0334097813d011a1b8c22989f681eb02d40198743035e017c02b871d04b206141128a170382) (q (ReplayFast.packedGroup 6 0xace13682710fee157c3b54115862e2a146768a3c814709b405684d7022a105c051885283db00bc52a411587fe0fcc39040a3816a1daa01ec921052a0acc3ef40379ad61ea44188741006e309c18f40378f5235ac4188741006e097c195862b0c6222742eb889517620ca201bc7a91ad620c43a08097006e067c6478305117212e401886af0d722274450861d13ca09d44f0811504022b4c01e403781461ea40cf8d6b10621d0419c85d7112a1a044f0896d06522dfc25c83c9110207b4036863909e20d9c30280370b2e177c1a0c6610a210ce605187a91ad620c43a0863d0652184c30a893716fe0f2427e86e10b2e16744374329833e099c4f2811513c225b4100806d0bc10c7e0cf809f04f6097c50c8619016a02c43158631063222842eb866716a625b401685d0862703f4070815101550b361288a8a84ff1f7c13f82cc81af077411c80d6859b21bc49082b385560aa43c582390f8909fe27b859f08c611445c5411d8042007c08e82ec8007000c1a140fd800603f213ec0030565090e00182428493000c1a0421580060852120c0030a7108f600184ea841f000c16640e1800603820f4c0031ac907660018544839b000c6ee40bf800602fa031c00300c507160018a8c832b000c6774173800634e20b5c003140d051e0018c708223000c0ec40ff800625f2072c003048102ae0018a328103000c13e40678006020202fc00313450176001898080af000c5484029800608f2013c0030ce9008e00189d48043000c4a2401f8006019a00ec2a910dd005623c81110939004e04c8c0a800f000c0034005887e0c1428283f90ae62262001c0050e8e004c00f86e90abe240c136857d00261d1c002801f00061bb4124801509ce1b3c1cb801d00be017402b8023004214b44c186e5194e24140138356804300543a380050026007c374855f1206000c37684e70d9e09241cb801d0db6008407286e5016a32c418b827f0a4a0e640d181a10b7e1bac15882d10bee19a447187e118ee1b8c014813d1a3203a404786c68043001400982490042009e27e85050b3a1baa010c0050db600840098747002a139c001805700be017448286ed0d9e0d641244021800a004c3a3801509ce1b3c02b805f00ba24141828003003e10843768249072e007401085271bb21b2c2dc82b1004e28f43e786af09822fe2013c0050026092428285090dd6346c489401f800a000c376801304921d1c00a84e70d9e0e5c00e805f00ba015c00f840b082e1b944828983062e0c141db80ff0db5007e0098c9b0e8d005600981950026001400a401d802600143a38377032a005648183290aa1004e00a8747000a004c367841301ca1b9436c80030042015c011801d003e1ba405a84dd149a067c107834505fe06240b98266803f00143a38003002a28ac48180130d9e104c36c802100ae008c00e84dd149a24841078189068a069c17f8b428027001400a86d90e8e008401183270026248400f86eb004e1b6c26a83110c7628ac20b8903168a388a013c005002a1d1c0008903004e28ac3744027800a007c375801501ca1b9436c80331a2a02d41c88c34803f001400a80e50dca1b6400186ed0042017401385a5091a007c3748d15177a089c3f086cb05561b8c229842e803f001400089030e8e007400f826f12e60aac37140278b2a00140098921002a039437286d90e8e008c36d84d51a2a1ba451583388027005400286d9064e0394372874700061bb4010839701561bac013890300261b6c51586e90066345405a8311044e14143658d93159616e41f08527011a155c61280cc8027001400186ed01561bac0138903072e005436c80e50dca1d1c393872f0026161423a8a2b0a0a1ba437a8bd7016a080c21a84430a5614c45b082c911cd02ae00280ab1206005407286e50db21d1c51586e91a2a089c18f859e8157001400186ed072e005436c8001045a02ac36d8c410a4e371c1a886dd15ce1aa46b740e58e8e008c00f83ff07ed02ae00280030dda1d1c00e801f025e05040a386e30dd2105c4c6402785c2165419c401580061d1c01080570046007400280e50dd20054367841f0626009a00ac05700be0174482800501ca1ba43a380ab04de000c00a89030db2008c0e286e502d624841b684d482d71c9c397822d1bde18e430a887b039a320452e809702d507163a38023003e0712055c00501ca1ba402b805f00ba24143a380ab0d9e07a41ba89fd0dc90dd60028903076e001436c8305053e3084375436d9bde1af413a41e9800a039437486d9000a015c02f805d120a02ac36787470742102c372801d000a007c1eb81cd974a280a055c7470042107c18980aa81cb001407286e500ae017c02e89050db2000c3a38021004600741898c270d9e101c013c02712510396002805700be017448286d9000a000c0f440ab80061d1c0108057004600742c08027868a138410740038e8e0014001841d0dd2015c02f805d081e241420c86cf080a1b941db872f0026002c03240038e8e001400180271206157c0558a290dd1009e001824901ca1d1a001c74700be017402b8023003a001400f86d90aba251c374800312420dd436780270dca329c6138904804f00142ae80230e8e000c49083750d9e007c00e89470dd21b6468a858b039a16c2001c0050e8e007c00e855d128e1ba436c80030d9e) (ReplayFast.packedGroup 6 0x34546478acf10811aee41988128a3b147428a8b928423084400f46b5883a16ea072c4590b6a03942b746b18b3a212a355c7ef1b620a6c14e87bd15721e0a343c0fd05de059c0104617881e0d7223fc16702aa11fa23ec225072e2c7430b86d715b10c3658e8b1115d100e6186803883bf077c28b81f686a30d441a1414d866a15e2035c06b02990306060847c8273030409c43f981820fe2194c0c106510c7e060831e869f03041a742138182084a069c0c101a5002e060800a8cff03045b245878182161a08fc0c1023d16ce06085b280930304024467b8182223a09bc0c1026d03b606080ec8cf30304629414b8182052a294c0c10a5119d60608c988c470304311466d818231aa330c0c118fd19160608b2e8c77030433645ef818234122f5c0c119b517860608c548b8b03042e245df81822f72165c0c1059517460608b96857b030415e414d818205322e6c0c1173d16fe0608b828b630304473459781822db22c5c0c1174115fe06086aa8ad3030433d455d818217422aac0c10bd5015606080548aa303045724545818219e229cc0c10b9914460608b1a89ef030452044f1818222ea275cabd1091137e47a8536899322dc457804b004113063aa81a50f6512ae1d68167010d12a620c845a894f0e9420c845c894b0dfc2be4489918a1222248c3810af9030606081d88913167c241cb07089a0d72240c3830b3d11fe00f8023095a15ba0f1cba303c503a609980e88497141412541ab85a206aa1b8c50906e100ee135803a859b058416640c384f2030a212c491084905a6248816888db1244236446b892211aa211c49108450ece24883b288c3124424440878952021a22fc4a7010d1176252808688b712ac043416382c6021a0b3c167010d054e0a9808682ab0554043444f889e021a226c44d010d112e225808682cb059404343fb87f6021a1d3c3a7010d0ec61d88086875b0eb404343ab8756021a22cc483010d115e23f8086883b120404343a5874a021a20cc457010d104622f8086881f1174043440d88b6021a0adc15b010d10162308086870b1044043438388b2021a1c0c41d010d0dfe2028086866b103c043415f82be021a0f0c40d010d015e02b888701fd069e12982488283106404340c18282069c41a80c1028209bc51588230afa0e0c1c0837f081610744138087087e0edc63a40c18282069c3af814107020dfc0f0879d01820cd440740c1828207843ce8835018220d41c2838109c220c4282889e81831e743af819f01822bfc41340c187060e141c080b501820fb20f0c835183e0e141c0837f09c620c428288ec834f0a7c3f54141906a20e41c183810282208c0d3879d03c226443af81a50fd609b4672830f010e209c5f88c2d056205ac3bf41e18282208c407838507020dfc1828c5a834f0e0c0d381e10d2e1a0426041a7906a0e142648b231062137c3f58189034e220226fc835070227fc3af809f1431132641a838106fe203c26489ff066a1d7a264c80f01ea20d41c283810fd615540d2883d0ebe102c06d819f17ce132415888a113421b4c043829b1b8e12cc2ce433580660cd426f8668828320d441c838507020dfc0a08087081e11642cd84fd113e23b43ce869f106105060a084df0d41050641c8b75106a238c3bf8141027a1fac515875e89bf228426044d78f8e1f143de8a4d0f6d13061c08385098512fe26e871f0af112363e5842f8b3a2c1c2cf85171b2d0f860b78cd8810f021c21787db07c2363a053c0f7014d11f60c48c9d163a170c1178bb888a70b44322442f852a021a1f9c27111350f8670c83e08357221c1f981aa8077058401d417382e60bbc0b0805c88430d342bf43f381fe015a1f0c08705521f020d3c6c50c3a069a1ebc4f70b390ea60a8802287430c8c2db438d858e14c4538826282730344066813914810b6e191837b0b7216dc2b58569025a017c10582da810f021c42f437d80ba16ea1bac21b13c10d6611288ce810f218404383590bde1f0467e859f075216721acc29b010d0d0e20f854a810f0d6442188610fe60d0c431808704de15f44fe841f109e205c1db837d0f8226541ba437d9246346c2cf8b0706ba0c142908c2106ce1e92043c86106b20d0c43187f310861d9c043859d0b3e2c1c1d0837d0f8237444918521099a0e321d0c16d0722205a1bec7a503060e3439d882b064e0fe2043c86106b21d9c421873b1056213c04f80868687210c3f9837d0ece0e4440b809f0e7620ac1d0818d07ae210c3f9837d0ece0e4440b809f0e7620ac13683430f4a18ac44e869107f2213c05a8a3704f630d454282c9033e00b423e43a190861fcc1be87670722205c04f873b10561f041d087a503120f841a183f307f30c7c26643f38c6622a44218c3b109d0f863b38843013e1cec41583d7861e021c42743a190861d9c04f826d02da0914532884f05ee0ac409784bc8723027c182859f0862291c1ea437d8b3e09bc4fe884f076e10c41ba87c1062602dc2c8837d102e107c2c489910a9621743d28cb913810df621883750f8209bc18980b713fa213c1db8305079a38a4342437584de27f442783b7031a0dd4719881686eb107c2c489910a96217432e87a486db0a4405b436784da13621acc8611c921f0447182a70f0d0d460cf89e511ea34921a2c407159a137a1a1c7f304da28fc3d2433991de))) (q (q (ReplayFast.packedGroup 6 0x1efc09680c50f8e329c1d5cc270f790d463e287c7066604b438d83510f2609b4271858109be0cd43de83b71caa002c4fa43518f8a1f1c09683510756309c0a687bc87571f141a887c7066604b438d87b702820eac23884dd08fe1ef422d809f076e002c6414471835e35c4096871b063e135a1a8c12d0f8e01442708d150f6d0cce3a58738838712043de412d8eaa1f1c39787bd06661e4c23887b30e76070c3e5874d025a1efc20585790b3e2c1c2ce856309fa1f145c2829d0eea115469484f50b7235c415883510f6e395449a412d88e21ecc39d81c30f961d341f1829d0eea167c583859d08aa34a427a85b90b6e04b437644718e5e1ef43aa87c70e7627fc3df83b712ca0ccc3c98e551841070e3a687c70e761cbc3aa833300021ecc3de899513fe1efc137879308e20d6c29f81c30e8d1c865b48b3488e327fc3df83b704de1e4c0ac82f70436167427e8c2108e21c823a7caa7078a11bc2db852718b6130c2498c928e9b1d543e383810e7615f4137874b8f66167c2028e0e8e87231c238473f8702258a22ec19f0a0a16144e08cd311421afc21886d30e0e117239dc7550f8e1cfc1c0873a8e7f1f2439f872f0f7a1d543e380050f6e107c3a1834d0e9616023a1c7c70eaa1cfc3a1874b84de1ce23a1c7c90a0a0ccc3c98471052a086c5c280e10fc11cfe3e387550e7e107c20587bf0f921cbc3de8381087e354c3e283330f261d0c3a3c3b70f6e395464982748e871d5419987c709aa1f2c00087b304de14fa39fc7c70eaa1cee4b1873992e21eca397c7550e5e1f2439c87b311c637fa39cca2b0f8d1cbe3aa87c70e5e28ac3d9472f8b2a25c234cc6990d5e2212199c3330f8d1cae3d882990ee90cce13884d913221edc51487bd1caa09c444d89fd0afa1f143df8381000a0c5c1db83970f920ccc393c9610f9d1c963e384d906ce09c43d9855f0ea9152e0a0854a8e430d0c137887d1caa1ef238fc34b05e91c7614a8872857315bc2b884f505711796705878288f70d942f2857f08f50a5e2da82968e330a7414d829f0efa1edc40f846712b11c460a487908deb1024455881c8ddf214c55788588ddb10a423044038142100a374c4cb17751b9e1c2840d17d1054e0b18153003d1b961d6801e8dc710142cf46dd83c20eac22d46db852a1dba367c83f0ad1196e0b2826b1a6902e61df80b907d108fe11f81cc80e701cc24e4261832e09846218324845716742cf8b070a26196a039c07309350336018822b14b901ae065806b01991b1e43b83270d8d1b261db831706651b1e19a85768d63165414a82ab19be32343f24187830e027412f4657816a02c45ce853884532ea42e241d181fa0914532802100f201ec0fa81c703a205d411445d9887e027c5a785d914850d2621f809f069110be43b83270d7616742cf84fd086210bc3e586b1109a0c9c3a6809f0306097c31988a9153a195a358c3270d76293426e8871044a11c2217c877064e1aec21786b110991aee3d78d83183d1ac643b859f0b3a145c1ce8791160e3444226843109fa1d340c480a117ea20844b28771183a195e1fc88588317062c58b41bf805a06fa1cec455073918fe15889e48c5f366c1ec461b87562a5a2bbc383180514ee20e837f07e100a629d8bb508b200a222ec52d16be155c1c7c46f071e1172167c16f0595053e0a782cf05e51476226840f172506e60dc8a63146914064d888db1665137e27381410b010d6e2cf859d160e148c1ad846c899307f40fb807904230484108434f889a167a014c0290ad90d2e0aa8167003d083e42480718d9e09bc13687630f4201c40cf820f0c5618c444e85d704ce02d44208b23102600cc4b6420f8d9e09b43d08071033e09bc3b1834b069e083c2038841016a099c31f85ff00261e0c26487bd0552169c42544c98d9e09b43d08071069e083c2038841033e09bc3b180b504ce18f434085771102149c31c8937049a2e042b5420f8d9e09b43d0881303121b3c1a5807104da1e8413787630d92213429b84df0c360ac416085ff0fae311c3c185a710960aa43de824d041d0d3e03886cf04da1e8413787631316204c07a86c6869701c4367826d0f4209bc3b184c9069d010e1d5834b0cae010a264c14106fe1aea1a7c0710d9e09b43d0826f0ec628fc04c878302be0d3c15882f3115e086c3de8471055213f4358434f8312279426f863d102613841d58a0c84f30dfc2bc407180e209e46d987b9052201c6038884b1246169c3de82a70f050c6e42084cd102501c63eb82a905561ef43c1824d00e2083e457823d041e03c428e40718fae1b3c03886c9109a0aa43de822704de1d8c13687a105561e0c2c280510a9e1ccc40182b100420bac025824f09922e4c218842b020a023451f862b0c6618bc44e87010d521be41318a750b5e14040ce834e80e30144367826d04de1d8c364884d0af21e84399880302820dfc4098841006602d40c48c350132024404e87830b4e212c2c286d10332170c08f86390bf2185451b80cf14ba01c42df411f926e0c6c08f46d191ee25b2367c53f0a9e1b3c03b82b105de1b3c2a780770562008c0a882f08d9f1b3c15886c9109a0b043eb827d0f060a9c3de824d05dd1b3e36788b10f411b3e161876310261b360c484df89be2792364c6c912461ef40d586cb85221f5a364c84b1b660aac02b87828d8f) (ReplayFast.packedGroup 6 0x15bc6a1807f87662a6c02d807f035b25fc0d6411185c20f0c15587510ec61d6408887710b0a10fc13684f50ed614142cc86f30dfa1c0435482a90102091447d84d70ec913d6136827d1bb5135e13688b112561dac3ae80050ec611de1ff864c854311dc20782a088ef2e542028cc680b31c7c02c85ba877b11dc721417b8886142a05cc1850bee17e42fe8691126e175c05c83e902f60ef45ef86610971130632c8ad0895710fc2cc44a185921714133449f862e1a444508bcf0789122e126808088c70edc18283170e9d0e3e2318a668257161437c86d70e0e16642ab85ad08620e3a02cc4590389011e02c81510256011a219cacd0da500a628a8028849f093c0404427816a11721bec6650a7109262e185be832b12ac1be411184da04440ca40e38f1a09b42a782950f1e0d9c21384330f2215f4071824911de16742cf8b0706b6145c2908cc684931e3413683670afa038c1cb854f0f0a11843c1859d0b3e031c3858e3b09ea0922230c317060a1c9c36440e3806a0e041bf87830ea2038c3c24433852a1e3c213836704da1644219846108e712943c24461945a1af449b860501f60edc04080c70f0510ce1b3852d0b4a0c9c136854f0e220e5c4fe88ef12721d443c18081013e0d5c1228a6509fa0bdc15884c90b5e05e44d28704884f09b44d5877c873f0c141848528806b0cd42be4011873e004401a43e787ce12821f6c47318990f9e213849e875710cc1e641278412049a186c8e307ce1fbc230808109160eac2a788130f420fb4426853501fe0c3402c88490a9613342cf8b070b3a1bb422a8ac517250fb60408509031a204c424854b068613343b18841040602d423a82c9058e2d842f983ed0ba61a4a245c3ab0cba1e82230c8e301020eac3d087ef10920204038884703061424671808100e2211c28482250b3e2a0c20243e78b4e211a1d5c8490fde09b403186ca866727f472342498b6e16e416a8460847f09742e94003849208fc001411b826a0b2408d43318696117c22d84590dc9046e058811308f2046a186c05d144d0b9601784f6801f12cc2d040098012003c0de41c38ab2070c2ab428b816a099a0aac2f105de055401141e78ab2155c10081c380ea188a0b5c59f0662167200ac4730b1e2ddc69e8073002a052a096cae90ce618d40c3861d00660c3412f81bd045e02442e2411588261082040c7c7025a031404084c1022a1e4c13681c30f920a5415587e100c61dd208ac081025a04540e187c902d61f143e3871b097e1efc591833281031ef409682e50f7e02d40f3879301021f1c0b58a4d0f89079e3e3816b0f8a04b42af88b10f65020617283210f6e045409687bf0f8e05ac3e281c30f921ed40d7803307560a2c02882270f96000415587b30eea1b4461a8bbd0406065c04e80910fc20b2419285c5095a122c03481e701010eae68a812c85cb1f1c0b587c5025a0314617416b83861f2408a812d0f8e1c6c17287b307561edc0b5826d0f26135c3df84cd1ae2067c44285050692296c35787bd043e08bc450865707cd135e0e187c9022a04b438d80b507ce1ef425fc00b18f90f9e17287b30f8e05ac136879307561edc0e187c909ba067c4428d2b04cd05ae1d587b70f8e05ac1fa87bc82d7070c3e4816b0f2604541a4812c82d70eac3db82e50f661f1c27385810826101c3de87bf07ce1dd40e187c9022a04b40b58bed00ba15d43e543e783861f2408a83e702590eae17287b30a9e070c3e481150f8e0c9c1d5879304da00143de88ef06ce39143e5811105de0654168872a87570eac117812d006606bc08a839703861f243da871b1ae211c42fc86150cd606f419b8307175211fe2e280910aa230d2238c505111624dc4538c9d16fa2aec5ad84a30cc111760cf8266875704540e187c907560fe62828a82875704b401986df0c3a2972172c55f02590a2e02884bf09d9070e0e187b3025a031426087bd11c6167c583859d08a234a428985dd0515070e3e3811503861dd4172826d06ce018c0b58bed0f620ac402e87cb07561efc495889b0f6e1f141cb88c70a010eae3e3826d02d62fb402e87cb056204540968d0d0a8d0b960e18775025a04543c982e50f7e30742a342e59ae21e4c09682e50f6e309c2a342e5825a1f1c38d832707f2151a0e1c12d0f8e045404c81c30f2635c451f862b0c6618c445085ff0bae225462385ed0f6e1efc2668b23110227845bf85530f89070e07b87c7022a09b40e187bf11de226c1ad41c38f8e09b40968099022a04f42f684bd0c020ac435282ef0b3e044421888d10f9504563e382e50f9204542a587b70e4a1e4c0968c2703850cce61387b6822b0b943e4859d09fa1f1c19983350f7a05043db837f0f7e04b405a811486671f1c2be87c7066609b43c9819f025a0eac3db80f5196211c21d5c7c7066609b43c9818905ca1f24096871b064e0c7c0e142e587560b942be87c687571f1c1bf87bf066a1ef41db81410f6e04b438d835180160192172c7c7066604b4136879305ca050419a83ab0f6d0b963e3833304da1e4c1a8847f05ca1edc1a6845d110a1f2c60886ae85cb1f1c096833304da0d443c983271ae2309c3de850509ae1dd404c82e489af057c206836b87b22f8c1b5845a88ff15e43e343518f8e1f141a887bf06fe15e43e383330f7e0dfc2c1879300a2138407a87b708e3)) (q (ReplayFast.packedGroup 6 0x67c2938815017618f43408880817709bc145875c80bb01542dc82b105aa0174011817301760ec42b7856d09c6014427e879b13ca2a8431c40bb8b72017416a802302e6015405d879b04da138c1d9853e817716e402e82d5004605cc0d780bb031614f20b9c4e1110502ee2dc860b0fc2015405d875d0e52153c18f82911b260a4c26a80c7103d02ee16a802302e5015e30186b70ce21abc3488305062e34841db83c507020cbc2498e3280ab015419381cf064208840d7833b065602ec1a887650132015c3f64351839e08841938321035e0cec02a80bb0656023464780ad031228ac03888b904830284012898f0f0902ee0cf8189181206e415888ac80ab0c9c0e78321044206bc19d818905c216942a7826f033e323c00b82410eca30240dc88cb0176080401882cb05220152120c1cf04420c9c19081af06760cac647826f0a9e309c05a809909aa015e13a88e300ae1f620e7c1cf110e090412b818a839f094c13684e30a7e221c12081ad00f634da0d6c1ad039d0886458832706420cec3d182210ea628ac0b9807109160634072c0e50c05088618b80b50a4a0ac43148a36842f0edc1a8418b93fe062c110818b185e01c42de832300a2134c329860b1bb20d743f08291042d16f619387530ce60cac3b780a106021d420c5cc2f00e2027c0c5865119f215d40c6865687df0aa43d6418b985e01c404f854f0d0e28fc33a862b06760c8c266818b113a065c267826307de16f2343cb230f3519d604f8a1900360c7e0c4831e8ca3309c32846738ea619cc3ae4407880e20b2339c32b01421d4402b883a8caf252c3014653864601446a1417384de05ca326c88704de193229ec33b0a7a0c82328c2ab052a1dcc02b80b68a1b0d342bd44c1899a214a15cc2b905e90f3e04587a8812b0eec04a83ce868b0d1442043eb86160e7a1e8c13d11a22f4468c404980921dba13ac77d0c1e1d42047c3b7060a023a024c8571a2a207a015c305033e09d418b895307a21af42608aa70a1a0fac4488937005601222f9c141105907760ee80068103195c04041d583aa0202126c24d01010c36724808083d707ac18640c7818e02020b8c171010100a601480808a731a1c04041df83be02020e8c1d101011326264808086270c4c04040d781ae0202094c1290101148e68d8080847b08f4040446588ca020207ec0fd0101147e329808080a7014c040451b83d632fa11cc2390101145e4ba80808a2b299404044f5915e02021e6c8b501010efe39e8080815702ac0404399959202021afca7701010d1e4cf80808097012c04041f383e602020f7c1ef010108ee11d80808673145c04041f183e20202159c1eb0a4507760ee8080848b0914040425983d609620fdc1fb010107e60fc808084ff147c04041f783ee02020fec1fd0101085e28a80808323146c040415183220202075c53500b103a610b83468147167c29085f2811721b4031c0630fee0a7c045408f879a127c342408b80c61fdc1af855f0ed60acc437887d09b226444fe88471036214c1db82db060a13f424f859b0d0a321a031c2e10116018c3b584f506b61e2a031c08b00c6023c0b68150811f022c03182b309be206c1828673013e05b450d859e80c71e2c03187e1011e21bc2ce8d31052212ca047c83b00c70acc031408b81161f8415980630f16135413f859d0ce5022e26a833910a6028c15988090e8219d43c58035129a28a41b3881b0ed60c5c658813d0732068c0d0865101d2171c075808f077e022c34d887e81d30af407485388ceb135414a88e310dd13d63b582e10566018c44987e10522245a1adc7f709ea21b413783c301ee0a4c3f0831306b619ce155886e89eb1cfc436429985321f82104c2d105dd05b63478635034a1fdc04c886d054e0a4c04087e1147e097c3d48179056607420a8c4f31c3a206c429816d006e133205fcd01155d0186135806102a202fa0edc1db01010726220847509e9071e0e381c900820702103c2070412098a08bc119022d07d60fa80808cc316345d3450f8a1e215a32cc751016a1e1232bc0ab05e507562ce859f089a0752004c19f1102062436286350c82187451f8009065119360e682f480ab01545d743fb87f631822f9c59f160e11b2126c51f049a05c44ac45dd918e0d5a2d3c225187913a602d806102d1120e57181d887af167c1eb8482874314ec3b2436f8b3e101424187511a360a9c04042db947a039624f86ae807f13a41d0837b01ca115c16d836f007d15d649180808ac7256404045538d761ff2211c5950846167c2ce82a70efa1d441c485130f161c441b3847d0ee5151e14d87fc89ab01c442341e983d202021afc871000205f20dfc44d081e349a0cac4570329062e40d84d506be0c820bfc0b5100a067c2a386130c5606fc0c5855309ee05fc0de80c9147d154e2a38613033e087c6404547816a22840cf854f0dde22745e9450b8f5a142c437822508fa142440f899b09b9142e3d680b9103e2c8c28040b9818a0c9c3dd885708ea02e2280c81f0826215c3d680b509ba088c0cf818515c621bc270842705471b44151863888fb061423e40b9806620343a480b5186a02e4368809d012208a669d822889eb237470e436596d22d7a0f1c09f08ea0edc10180b515aa002c39a82c9181a1a5c46483650cea2d640a286830e0e078a26bc5270767) (ReplayFast.packedGroup 6 0xa9c33a81eb04e9055602f8033062e309c59b807105fe0cd41c183d882a7133c1bf82a90a9e033426a854b00be027c047822704b60a3407282a70b3e039e22682a081cb085c40f40d59042085c42c40cd866a133a047c029002e00442a784e304da05f40a6880680ff01243d64043802e0044021405f802e0dbc3b782a9002e0dbc3b7829505560bf2021c141008500fe14786088053017c00b854f005205f401f8295016e09f4563405f8a9e00a40be853f00fe00fc154848b05de0ac4366805e810f0aac3b9405f8a9e00a40be853f00fe00fc043808f0552122c17b812f00be035403888ef11361dcc22380cc80bf153c014817d00be00fa06ac03f010e023c03f854f005205f4182843f0b0a027c1548a0111fe122c34584fd112a180c0bc82f709920bba066c7a3062e02d446885d5104902f61888353074a129c60c845a811f00fc2a7802902fa0a540aa80b70042059c12140878af6153c014817d010e23bc26a8011002e1dc403f84e3184e1eba043c0110a9e00a40be80170ee201fc42c853f116234543d7407f858600fc2a7802902fa0aac3be805f84fa20ea01fc57d00be00fc2f980170a7e153c014817d066a135444d875d0cea1e6a02fc57d007e153c014817d002e0cd41bf84d507ae01563b78749042e215a01fc055010e00fc2a7802902fa01c4115854f005205f429f80170022138c2c182530826238c1c7807f057213a4073403f8a9e00a40be808700e214fc477805f00aa00fc3d6885709c6094c4d68475103e135c603408780aa021c44d87ac811328f430184fd02f20634264408780aa017c2ba854f005205f40c6808711361e6c30182910d6e02dc454827d09e61dca043c53f0a9e00a40be882d054e085415d405f80aa005c0c54055802e01543b783010aea1d440c282c30eba017c321876280bf180c35b88a9141101562a7802902fa015402f8407103e02ec3be827d0fc201de148857480bf0b0c0148055103e20542ba82a70efa30740f540578f0a109c23a8aec80ab0c9c01f854f005205f400b8c2700e223bc29f80550aea012202ac8ef184e0c9c0d7850b03d60a9c13a403f802221dc1b18575054e1e42014c29f0022000401f8876802f0fcc00b40238d6221da00bc2050022153c011802904de015400b87e1052a207c04487ad10ee0b0403b8d4d0a7d005e014826f002e038412b802080ab00a4515854f005213544ff826f0a7e004402a8057104220541db805f016e09f418982a70ef9017e16085910c91015e0c4826f0356323c19588b9015a0234120405584de1e8c3cd8057008f063411a402b8002297a011c0230053153c0be8011000200fc52f4023870209bc0b2858105ee05940118567008e021a00bc2f107520382008c54f00aa05f401f802b0a9e01540be8011053e0222008c05f00520f8c190808f002e00442a7805502fa0a7c40f84630f59023e015853f00a209c4276408990ae102c398405f87e600aa00bc05f0052153c02a817d0e32017c047802b01aa00a420b84cf01ea03142a7805502fa323c1958017015a02241fb80e505620ad415b85b9017a149c2fa88810aaa1b1430e80cc81ab00a40158417099e03d443e8a290f460354478408f80be153c02a817d02a600ac20b84cf011e28d4362854f00aa05f40c481b90c820b8c4f24153853600ac514854f00aa05f42ba89b6811f00ac514854f00aa05f4047829b02d626da047c02b082e067c267405f80aa1aaa015c05f00561dbc2a78055053e05f202fc54f00aa157c0be403f853615d2014ca4d005200ae2ba854f00aa0a6c0be40299316107c02a854f02fa0a7c3b781a51095004602e8055005600440d7827300aa0e040148ac30b7216ec2a0845708b2054c00f83b108b60d74208840f197500a62a7805502fa0a6c2a7805502fa0e04047803f00520ec402f8b3a81cb302414d829f0aea215a047c4570b6e15040a9845f089a113c65d403f807e0e941ae403f807e0e0426780110a9e01540be808f02b6054c16b8db4811f0ac422d8087083a30243c0841106b900fe1c084cf018a00442a7805502fa1ca41448009016e149c2db85b908ae017c0b183b105360a7414f845b00520a82008c02b0a9e01540be855f00221e6c138875c802300fc015854f00aa05f42af8011011e09c41c087a10af2039456185b90b76073c2a0845702a612a45b540e581ca073c11085b7010e15040a9422188ae16d45b5841905d2116c033856c839f15941d285b708ae2daa072c4b10db1023e3b18753066a1a7a01fc54f00aa05f42af84cf070200fc3a940118056153c02a817d0abe03d400883a104e214ec3d140118a9e01540be80e50abe063c1828317011e127c16d83690cd226ec008832e805700ac2be41ab8312015a015c54f00aa05f42af853f006a0e041bf875b0e1e1d741b787650ec61dbc015818b91361d4a02ec1411315015602a848b03560db202ac05500ba22cc270818b0af5065638b87530f4612fc3d6418b949a01c4443818b0b12017402a854f04da1c5c3a986870f46002c25f8e1d05761eb20c5c4e102820cc40ca861a81770a9c2ba405d81762934038858900ba0c8c293805502e719d43878008817706bc02e83230a4e015405d818b102a067c44086c502e619043ae80b5196609a20b9c05d00aa0a5c32640bb835e062c02e832300aa)))) (q (q (q (ReplayFast.packedGroup 6 0x148a02ec01108a5016601f877300b2017413a80f500e31df43a8803f0ee6329c613878280bb00fc3b9879100b200443c5805d0d321e3a02ec32700221e2c296803f0ee616742cf84fd02e622942918e3a80b31d4401f877300b21e0c02e877d099a152c60e878480bf1d4402e877d007e1dcc008878b0692152a02ec03f184e1dca02cc7910ea200fc3b980110f1613743be86f7008e1e3c240805188fa031a023c03f0ee600cc008878b0ef61c4c2c28505008e0cd402886390c2a2c740de822f03320164218805d15761ae431a818701810176019877b05fe0c1c1ed855112790166282858502ee166418386ff0c6a0302028c88b126e229c12f8abb1aee1662023c5850c221414019839708e218ec2fc86d5086a110c5d48940807f00fc138826d0ea2157c3bc403f89b200fc3bc80470abe21f43a84047807e1de4023855f0ea21e0c028892d0ef90146008878b072e00143c789fd08c21e12023c03f0ef2157c2488750807f1364008878b01c61ddc01f8049008e137c3be80110f16142401a8783147a1abc4508a2d08e501261228538808f00443c5803f09be1df407187770f220b4402c80eb0d6a00d4305820d0f0a1e0c29c850905b500fe008878b01c61ddc4d5803f0f1e000c1b388c7008e050c3c8404781ea00443c5877d072e05242968ca706ae1e0a01fc9ab0efa00443c580050f06038c3bb803f0f2224bc51583670caa182c237875109f61e1201fc9ab0efa00443c580050f0614142c2803f0ea238bc1c38149086631ea01fc0110f16038c4d5877d000a1e0c3bb877b0e2603141548245007e11dc3c2403f8b0a14141cb83e3130611d410183210c762f5c16485270bde136c03481a9023900b62fd80d08057132c2e5866c805300444f8401785520c4c55840118022153c00b817d000200a414e87908053153c00b817d002200041b1802a802f004402e801706c6008a00bc05d00be00a400b84670ac5005e0168047007e017407b805f0312005c6178857016a01c4190881f009200cc0288227186a1b441c4808d032e0c9425680ff0a85011e02e801706021dba016c05d008e00a6154805d00be0f0c17081eb002e00a4617803f04da00b43b780b90a01017602f8077149a017c00b8c2f00be00fc016801701020174153830c8103026451f86330bfe17b44fd881480ff026405a8033186901de02f8017005230bc01f826d005a00443a887910e261bdc3c2865900e209d43be832100a2133c01986d1032e0664192852700ee1e3c211857480ef11d42c2811f0e0a33d2038c05f007e138420984dd033e117411182a280bf00fc01680170a9e135402f80710ea2309c60e86750efa13343c24071805201c403f826d01020aa4016854f005200fc26a8077013e01c403f808304be1cd42ce826d010d02062458239029e08f4040802103260f32041c17903060f342458021047a0bca03fc54f09aa00b403b803f183a13f403f8077005209b4041808799f2215a041c5190a26373a03fc2a9005a153c26a807700e2004401f80830b0a1a5203bc0710a9e135401f802d002e00443b883010ede161421f82a900ee1d74270807f09fa166437c86b316fd01fe245823d0ae213d41d7802080ef005c180876f055201dc245802d00221dc42a784d5087e1614038803f060a2ad431c8705058a13f411e807f09ea18fc028407f891608f42b58a9509e901de014801704da2b02038c0170fc201c403b83010db501de3f0807100220a5403b836310ed01de01487e105220a54016854f09aa01c413682c11a1a01dc67c87d880ef148c698824d06b901c603b80c280bf0aac2a784d5005a005c05d805d0e92017c42b800b1c39017e00b8029017601741368cf880bb0aac3b7404783d220ea01fc05d005209b400b875300221ebc016803f00e21eec3d180470f5a0aac1548bbd048d011e014826d007e08ac038403f805209b400b875300ba1e6c04f805f0f5a011c31986310c6a22a444a8a011a1210c42b98563031a168427e803e808f00a4136805f0f5a005c3a9809f0a9e011a02fc02904da01743cd8305002e1d4c04f802d00221ebc15485850556350424588ff052a1dcc34784fd016e18d411e825f09ea05e41e6802080bb2934014826d002e00b42a784d516461d4c04f87a3032a1cd4023c04704bd00b602e802c808705042bc402d805a0dfc00b84cf01ea3182016c05f0a9e054c03f84d5013e023c12d828d005a085c3cd402d8022017c02181530a9e01fc26a809f011e096c14680d5076e0b8461381890ffe15d412f80b5186a039431586330cee09ec01682ab113a17fc0ce85cd059201aa03fc017011e033402185750f7601fc19a801102aa02f42068086817b02f41ec4155802e023c06680430aea1eec03f8295055602dc0f4827482a7005c008854f02fa00044038a4d10420a7c3634043802e00442a782a9008605f400088070d8e29344104043811e054c0aa84e100862c8c111415582a6017c00b80f502aa058c0b588150cea329c038416b82c605540a9808f031a017c29b8615111624dc0b5850f0902096a0b5c0f500be005c65381b1041d058e0aa808f031a017c00b854f0f361e8c3dd84d5013e195a0aac153011e063417082a900be005c1f1807f02aa1e6c65181eb054e1dca0aac017011e054c15483e300fe0634170805f02aa) (ReplayFast.packedGroup 6 0x1af42fc86a3177e04dc1158265015a12ba115c09f087e141465e86a3177e1b542fc8639052a05bc02882ca826f04dc29782ce8447139c391899115fe1d643f8809f001630ea110c13b09ce05f43f3872313222bfc3ac81e30fe104ee0a0813a81d3008c074820883730dfc0af83f082d306e4103406f813201ba07bc0f702d1041607b846c809f03dc0274017820a005a084c109002d041e0838016842b101400b404b8096005a081c103002d0406080801682bb057400b415982b2005a107c469002d03c6078801681df03bc00b420d8b4a0b7a011c5b7004508262dd8022840f16e4011420588b2008a0ffc2d9004507ae16a802283d30b4c01141e7890a008a0e9c4870045073e2478022837b0b4401141b98a82008a0dac189065101ae5a4806a82e30d540b840838a36020a0a7c593029d022e613867480730ee41d5400d801a00e201bc08b006d044e16481128367193c1e741b184aa0f920d5c01113a106a626a86aa80c7004403141a58c2e166a0cac2710921064e40e80111035062e3a280110e8106163b680110ed5060e4058011101105ce14487e1053a005c14d81e882d708dc1a0862482c7008c0ed899282bf1074011415b971e16fa0aac0d7123d054e2248dde8217042c00b414f8a06074a0a4c01703d21f820a1c455002d00a615482ab052a00a400b413f816a210209cc165153d04ce1c1851c825b141444b4127996a184a08fc29f02fa00143f4411d879e1eb43d080050f35046600087f8822f1eac08ac011079d043e154887281ff039c0ea40eb8d1a1672073c2a701cb1b8c00b40d584de0c4a044c52d0002035438287090e0e24dc34080fb01120edc303408981ca1fc413788810f46264428a8245102a022417b40e593fe27f413888810f2d0356000852d179a035439189ff0e6d035600088c70a5a16b423c85af179a03945bf80d481cb1abc35988a10dae31140938c7b13620c641cd837c81ab14b407d84b7097612d40c7818101aa1b4c0f340e38402156206ac8a1073e1b82067cb630cf50176137805c806337bc35e89c11bde19ac1828397066e00c419786a30c72033c298852b01aa157456e8645050d035608b810e819f37bc3358305072e0cdc38286d50c7206241e38c3f07da13fc28381b50b0e0b2413140cd82b6005a063cd7b002d030e23a852d1c3a072409f86850d1204cc38086a5179a271c5b982c70cf103060928284817b249c1a6852d001102ee12282f68173215c495881e814b04640e14083961207a465d4081814a005a011c02310ea02043b8808307021ac443b857d04de341a041c6b101021dc443b80830ffa0a6c040877110ee020c72787fc810721d4008887104de25944fe882110b20e5c1db88750b3e10c418286c9184213643d7408190ea069404f87fd0102005c358887701061674410859f09fa0e7419c8305016706341c54081834a1ff404f80810c622254059404984da0122059c1a50ffa21d43588877010602cc3108820816721d456f8552810321d41538a3f04be0a4c3d781790fca09b40e8406f8262014409c806f09e1008e01180811099028e0a2806f01a1023e14d808e810f238c00b408181020b84043808f854e07ac00b40878d62123443b40838b2a10ba040c547091901de206801680e31b9c00b405f82be005a02cc1e9002d015e3b78a3710ad005e00b878c80a3081c2ac81ff0402098a023c38d0c46158201fc4f1019d005e008803f0ee6016402380170f2200043bc805100be1e0c2bd841b061e259402b875080bf004400b8051008e016447783f50e21014602c8047007e00442bd80510af9005e0238059007e00442bd857d002e01460a0841a802f005c3c780590afa011c00880510efa107c20987510f060694051877880a3004402c857b007e011c193841a808f005c3c780590af60d343be80470f060c1401f8773184e1d444fe81b30f09011e02c80170f1e00fc3b980110f1604543be803510fa01443a84017807e1dcc2ca8cbb008e00443c585050dee016400b8ab114b6086c1044017807e1bdc00b805f0efa0164286405f807e1dcc3a880110f1601643bd87130066309c3c1803511de183c32c80830da1005e2ca80171975017620f8420808f165465d8047002f016400b404780ba1e4401f86f700b21d4402f8783022a011c3be405d80221e2c3c8803f0d321dca02cc05904de1de4008878b007e1dcc116805d00e2165403b83430efa231c54186d51bde1e0c2cf8227071101de02c803f00e200443c5877304de1de4116874280e301641378cba80bb01641378cbb00b209bc3bc85950536167c2ce833901cd016601f87730ea2017403b878309ba1df401980110f1601643bd871304e61bdc04080830da219640588071062a04b2041c083193a061c01981990b9e199c04385fd175204b42e2831d016a2332043c083030e32740cc85cf0cce0e5c01985d70cde225452e89e7066e2d6c117831d060617142ef80b281070e5c01986330c6217fc33885d717520cdc4b68a5d060e08bc23f408189021e3c1548ab1125e14d422c834b01562a9203bc03f0ee600443c5805d00b216943a8877b013e1bdc6138a3f0efa18ac3198631099a227434885ff115222543c28a3715aa2d6c1db8c1d02de11ea02ec059007e1dcc008878b04e60174558878f0b3e2c1c2908cc70cba)) (q (ReplayFast.packedGroup 6 0x13ac12f40698c86153c0c2818b030600440c684eb1092097c31586330e6a2274454885503962d640b481d30046082429382b1037a06e413182650fc201a40d180b1029e16c20b4c1e902d106ae2ce859f028606aa0f8c1f300ca010c0f881af03ee082c2a780fb044a106c35986d7117a08da105c10f003b004400e41f783e206bc0f98065040a19740c982a703ed08160328011041507de0ac818d10da190c4248def03ee18541ba82f283e308142a781f300ca08cc032820503e2000c41b41f18a9e07cc0f84237903a0fe443941f180ca07c4119c7ab0417106c45e420580ca045c1e78253054e05ea0f9c2a703e507fe4b287aa83e707cc03281ff02b207dc178826f0cba1eaa0ffc06503e60c9c0c581ff12ca21b20ffc0110f560314004852703f3081c0fbc1bd1955037e0b080de83e7019415381f182b209ac17881f902f5079e4d981ac83a7079c0e981ab0362007a0f2cda50b3d04a6094891e808b07f40fb804b02ea01120eec27f046d07562ce860d0b3d059e2ce859f028612ca078c0f11a4d042e1f583d4815302a408541638e8a21540058848823f3014031c59d160e0aca021c3d70085015612280508087019408f804302c621cc13684a510ae08d440f82331096018c02a823910e609b40ff4055846a207c136824505ea059402a416390e609b42528235103e08cc42581b902ce015208fc11f02c608220b3c1670702037a0b1c0650086047c10281c50556014208fc065037a20ea06fc26b1a25014602f82f2808701440218873055a010c439811f00a1010e02882a701be1eb4032804300a228ac0af8099147e18ac450883703ca10540e8404380a2010c43982ad00a2010c439811f80ca0a640de8163069607c2021c05101be1eb4425810702be066c6c28043103d041e39f806481bf0aac02840dd898206ca040c0d5106d01ae5d881b480a30144087806500d60144515808107de00440c682a910de1424112865d09ba24ec40f408185521dba035c051021e0144008806b01021eb4425886f013e281451f408185520142035c05100ca0aa40af826f03ba32aa028c06b00ca017c06e805104ee119408f82f680a301dc032805f070a02040ea805108b6041c19e80de81bb019402f8077066a117c22d82050156082c06e41ef837a07ba035c23d00ca017c17081f30fc208ec3d688731096022c6c2809f103e28fc266862b0c66215c44e85ff016a2e644f6806a8477019402f823a847b019402f823d04761dba11ec06500be08b44398065047707cc41d4239831a100a11bc33916d50696240887282e717040d2415f87ae1dba092c0e510e5033606681d481bf117c06f815f024901966d5817300c908d613684de83cb07440f281f2846709b401a41dd80be06f417840178096042c00b80f108d607741cc422d82b209bc17b82f1023f07ac05540ef81de047a0eac077070a02040ea420b80ee0e9c1d68be283e706f40f8c20905e60814055410981e204ec084802103e60a0a0f2c1cf069507460de8206820307440f8870281c302ac17b40dd83720bca03ec1b90411001e008826f02b20384178820b04b201f406e810103ca001a115c2150b4107be0b181ef0156007c0ae82f28447057417b422185de0bc411d834a83ff017c17841f984a206e20f7c1ff03dd031e2ce859f160e0ce406341ef81de0a02027c04f03f1075e41482ec83ab0144173810a80170edc0058d4a837307ac0f4801e832b094c0088849060a0644153819502f613aa0cac191031a13f41c5417b84d6056417b413b8096042208fc10903de0a0a052c0650ff10146040807707b50036282859902f6128c14a82a90aae0e6c24c80510bee1abc66e84b504ba003406840518ab222744508051098a08cc0d086250c3e075c2bf40838a5a1bcc37d88a10e021a0c2978b5f014a2c9a032c065010503fe29688d30e1a1c2432086810bce265a06dc7010d2202d423a80db07d2149c66240eb85d22f8a06dc691113a02d423a820304c2099a059c0330312026409e8c470cfa294c2fc8601088a24dc3528b5b1a92319a032c065011e03ac0328c130d5502b632f85f680cb01943cb817d015a2dfc44280b2815b03fc05680db064e01943cb86af0d72227431a861d027503fe06d80ad06861d6206dc0ff015a1d640328797031205f439187e9023e0c146f783970ff61854335832f062a06542ce859f184213f421883b717ea12dc3f8831d0d6e102c06d866311521a34313819906b106563f4817d0022106c4a7857908161fc209dc72307ba06d207fc0ff11f102b6056817d0a0a02ce46387fa815b01943cb809f18d901960be80ad0fd20c1409d89070eb2027c059819500ca14140ea87fa80cb02b43f487230276241c3ac82170fe205f40ca837f04421abc35b88a900ca15cc13c85e31b862b340dc4221815a28f43f44195815a1fa40be80050ff604ec48383910eb104ee09d89fd015a1fa4182817d0eb2027c0ca80b38a1202ca0cac0ad0fd205f40ca80050ff6136409d801104421674346833903ce03a2110c0050ff60e5c29685dc832b129409dc0ad0fd205f439187f1042e1d640ca813b0ff5065605687e90e46085c3ac817d032a13641cb8460827700140ca4137872e1772056c99102fa088c3fd8505027610fc11087e70e461d6404f84bf052a32f42d487f10c72) (ReplayFast.packedGroup 6 0x69c0b8817b0a2a02ec0b08211009d001e00e8001014a000c003801f0f561eb43d0879b0076017200fc01d000202940348061003e018c26c881c80c7000c030801f003a0004052824500820dcc02e812880c321244c88812803f000c00e8001014a001c00f881d103e00ee04480d51229007e00e8001014a000c122800700d2010400f841f0812202c3a283b708ea030c1b281590b220bb43f081e700420cfc046401f9322007400080a500d2018c220800301420914003854f10161d140618855003e05e40c78181038e065c55786bd0d861afc44886a90e0e290c04a893304922c9a00fc01d0002029403480630006001c03284fd011e139c43982930fc2255c030803b003e00840ed82830b4610ac396408f8082007400080a500060914494897f0d81019600e852d096e036435786b311421c0436b8c4507a6131c5a983ed13620c641c9839b024d018e052800302f5001e03483cf022e064c24584e503b201040f382ee80070074001848300c9000e1548003000e018c19a8481000606340b4801d0002029403285090f5a207c13685e311de12dc3ab885680c700740328003000202940038a2b02d2063428480630f5a207c3b7826d072e24e42a4837707fe215c06d8b1880c7023c003c00302d2007400080a500ca001c03180e710961eb41b8826d0d5e2284082814f06ed04163a481050b02057c10b8760829f007400080a5000609b40328a2d0ec215f2031c3d7103d001e1538065003a053c1cb893900c6001c655406380ca00741cb893915f9001e00e8001014a000c032854f0b3a167c1b380630f4213e4003817d0ea5053e00e8001014a05a4001879b04da058c26c40038552000c439808f8786023a001c1d902d220744248065003a14242968a3d0d5e1ae435988a10c3a1b5c6228003044a156c19689a68007019400e88490a1205a440e8a3d0f56000405286b90c6a06340a78003195505a615382a9003a0004052816900ca05fc11a80e50f5a19742a5417f82d204920bec09f031a0194284889704bd00ce48c830b147e186431586330c6206740cc889d0bfe22a444a8033026a14420b4c32703b2058e0c6801d00ca142449c852d096e06dc1cd83930d5e087434888a10e02311426383d307da1784093831908ea2f342d985730779049e33186670afe15742c6847916bd048e02f80770db9047e17b82ef02ba0082032c2a700c903ee07d817c820b0e0448d40658552019206ec86d0c862122032c10f01ba019407240dd810e043a032c065018306a44244065803a00040be810f00ca06bc08f801103a232ac2ce859f00c613e40038185183a0372003c26f13fa03040034065841606ac1e7402381a2032c01780b5015e15542f8401d80460aac011801d00ca0a540f787e081f728ac07d40e9805221b2046c04b059901e614a82fc808701a43a9826d0ed900ce58f81cb16b2162c27b897716b5009e06580af09ee171c051839b07ce19fa011c02300f20074032804310e6043c515876f004e0624019809917de137440f862d188d00ce011807900ca21cc515876f00860074013810f031220343a482e100fa137440f803301d2024404e808d10ae02d436881990b8e191c11485f70bfa22742eb8a37163a0abc11782bc811b010c011807910e6043c0328a2b003a009c3b7807d09ba03a4046869c81d31dbc40f8033147e30d431980b50ce2215c3cf8ae880fb06240cf8bef00fa1174064817f12da0ffc093407d8c7218f449b85d70d021f8c25b402790e628ac3b780270f5a04f404c824504da195442b8cb3097901e600e830c8047007403281a3004601e442580430ede1104032887300fa1eb46c2881f01c31eb43b787490116002c21c407d8ede21cc0cd8c1e80f3020443940238046007403281a3008601e403e859d04fe0ce42cf8b930852058c104407d83b2010c00e807d01161db203cc1d900f2212403ec0110b3a09fc19c859f01c2041203cc0790f5600442ce833903ba03842cf4079888201e403e40e1885203a203cc54f048a332c070817902c60bcc1038209054a048c0fa807901ed058e0de883681c327a412f407d848a04541e781850322158c0b1807d03d2109407a8179152607f41bc810480fb05a40d881d300f9008e0d181d9004606bc062806500d621244b2820480d7028451f832b143218ac318801b113a175c44a806a80470074032806903721eac0ff859d040a07742cf8429004608240e781eb039a03820dcc0bb0a2a05840dc417b848a05ea0e8c037108d050e0a18b9283470074032804303460744439884b045a1dbc613808b183a2c0a0e8c01d018d068e032801d0346009e3d68873048a009a0e2c25f0c6618c439a88a9112a072c5ac8b5b168e15120d1c52303aa167c1228da5004f09b4013410f90e6004443740fb80220d6c0d4406984d609bc3d5401d803a0762013c2ef05ee05740dc401d80ca009c034810f003a03ec35986d705221f840e885270b4d01a61538065004e01a432e811f835621b2013c02707de009c3d5806500d3004408f81f8804f0194034810f04da32ac0de81d104120bc41778123004d01a6153804300ca07c4034818d03d20f3c0d1826d023e081c0f581b9038a088a0f4c54f0022190c0c98195029e13ac424895f186d01a603483cf135a0a9c0d1c0fb0d7218d40c68087029f))) (q (q (ReplayFast.packedGroup 6 0x14b429781c2801f007400f801700e2003a00bc00f14560aac0d2400f801e0a543f080170033000c02c40178556003e00181a50022003c0af8017003201f42a5401980060694008800f066a0064012400f801e21ba00cc83702be026400b818900061204439881f066a2fbc03f8a3f10ae18c40a68035194e175c1d184d1163a086c00c836b0896035c360401986960bac00c401b80060f6407582e703f5003e1c18c13001d005e00e801b002e00043cb4017802e006c00180230f5a141400e802703c21eac2a5852d055604ac03b86f0804f006c00180230f5a1eac19a82ab004b01dc02f836a80470e0c60981dd0b41006e00e801b003f0004052401b8036000c11a81a50556016441d401b803e008c00d801d070a00042bb87fa8047007c00182450271007e00e8001002e007c05284810006008c3f0801d10e6207c1368367058223bc42b87d100ad008e02481a4803f029400182ab052a1f840248dde802f045c08a801d002e046200dc2ab019900660ed8218802f0f3c32d83cf002e045400c82ab024500660c58003032600641bd82ab00ee015402f82950fc2089c010813b049e03c200cc76d01ea00641fd8854803300742c28003016a0c5c6588cf103420aac02a82b1146e0b7431e862b0d5e1a0421684c30a66034a00bc3cf022a1224439400d800600742c685910d9d001600e8005000e161400681170f321c5c3d087530a0a12ac04f86f30dfe1bec2ec88ff03761c042ed8683031e060418483b907760f84051867b0b9219841008b54801b005c08a801d0006001400080a5000e00643b188030e66141413682450b0a00341cb801f06ee18ec21a844300360244011852b0a8a132c25b86af01b60f02011c5050aae08fc36a401b8e660074401863b088610d400d83e3004614c429585690afe198c18e80250b7e157409a80b111d100960178145161e07b2011c3970a0a00742c28bd70aae125436986df0e0218d42ed85af085a097c06580d1058e0604172401f872e141400e8585000614b463d808317ae1b4c36f86d50b32128c23c88a10dc2176c49b84950a5e337412e8022801b005c08a801d0006001400080a5000e00643b1826d048a204c273800d125604fc420801b040611d406d809d05620b2416385f70d420bb40ab812f007d006e00e813f1082080c06d82b10bee075a006c813022a007400188030e6614142c280010a5a020c00686d30e022f341a240198a0a00742c281110956027c37986ff0df21bec47f81bb0e02176c359868305f20c241dc83bb16920f840518af70426038c2d74017803a006c003c005003a000c00381170f561e6438b87ad0f421d4c0ea813d039224743d1879b099a14b400c4007803a0004052800704da1364003801d022a0004052826d000a009c425876f002e04f40e4891d0171005e001876f101a1d24052826d048a00e41cb801d0a5a0d5c27e8327013e000c00f8025008a05e400b4039903e0074406874904da078c4958856804f007400080a504da000c28a80bb0a4604bc09080270b3e10c401d80f7007228743538683118e31ea01dc20f0285009e00e8001014a09b4001851501760484296802701ee04dc01cc26d000602ec03d805b0a2a0484122801d035a0834273859d0b3e04042e0402784da000c05d851505620074122811f02ba1f841088b330e0a24dc28b81030b3d001e0038d0a802f000c1e382af09fe192c3224007909200143b688730e8a202c00e80010006001c1e7852d002e0e5c48e835709fe027c00f86450c960abc012c01d0582009200fc01d0a5a0e5c1ab84ff0a0e0c141ea8bc10d0a1a3c01788a10e02046c29783ed0b61005e00e8873000e0f3c00080a5000a1db400b88488033110404d813d038a16a40c0801e802f007429687451016000c122809f038a05e40c78181002e1f8400c813d003f110400f8b3907aa2d642e883eb0d8a22842ed86410da601ba00fc6850d1e1a2c34488a10bb61a0c352852f004d005e00e852d0b22234c00b87050e1210f430286810a51006602981e4802f0074296859111a61c1438488910c0a1a040854007800615d2002c01d0002029400385950b0a001408b87ab0f321c5c3d0854f0a0a10fc255811d0de61be437d86fd00ba1c0434486b30d061aa44d8852d164e2d7c66e8559092e03cc3744005803a001c00080a500d2007c08a801706c2141400e8585087e001425586f30dfa1c043548003048a007447d86f50a91005e003801f022a007400080a5000609142ca8019055605646d983bf0042012c00b835f0bc900662828003003a161421f84ab19a60064041401f803a001c00dc001109207643a2801b00520f3a00dc01d0b0a000c28280830955001e001801d0002029400387ab0f4203544ff87e10f4616441db8720800f0764003801d00020294034801b10920ccc08a401b800e007400080a500d20c1400f8115072e14b41ab8c5b09fa141c27f801b05f6167401c844114121a1434488a10d4a14bc4998b21093500e6001824502b20bb415880250fc20084025835f0dd50096182801d0a5a0e5c62d82fb00360d5c27f85070b2202fc46981a10e0a224449b8b790072033a00fc007060a007400080a500060914193806910e6007c1e781c102f602842208a0917821a2c01288951181007e001801d0002029412281950ac6) (ReplayFast.packedGroup 6 0x21cc06e8bef138214b404c86c300121aa41cb80f88003076400e801f000e002c00187ab048a0f7c06e86430002010c3b68011103a07044c188550802247c0a88c2b03be05d460b801a802300043b6801d003e010c0ec800307be001c06e87ab008200443f082c1017e065c1a3891e8023001c4848003003a007c32181d90022037c01082308023000c193800701ba0f8c00886af002611440aa4013800e24243174011803a14b4005801f000609144508701188a2abc1f68319032e19940e3867f02f20192000c1d9003a0f7c00380dd00161d14006813d0132005c42a80190fc2000440e80110bee18ac35086d30026334412f8c8510f231ec057818109fe19ea00cc2930019005e00e800b001a11d42f680b501590006193800b001a04f4001801d003e001c06e852d0f5609143a2800107c60064315863111421c043418c4507da0c64332867f002e11e416480b1022617a200cc00d01320314001825f02f2014c60b80a707f90046005801d003e000c00380dd072e003404c813d0f5609143a28001113a004450e802d0d5a1a9c017863502361a0c12f804702f213f40298dd680231c0444e800b072e003404c813d003a10c422284370b4613f400885f90bfa180444586830d4a10b412f855718ce00942d58092802322740058397001a026409e801d0002001c00180cb01a204c466880af005e011c36f86350022097a00ac2ab001b007400f8007001a200c0c18087003a0be440686370a0a0212006c031001900460c0802a801b0044005801d002a0034439810f15fa006405b8bbd10ae0ffc07f4015800e002c00e87331096030400285850a0a06246608611076a014421a8443002a32dc0c38a3f193a18e430a8705004617342508199019225b200ac00b003a18ac3188701112a17ac5ad857e802300c4008876f000601e2008c1d9002a001c007800300210056003884b000e002c00e80c10d320012006c2950019004651589b4801f212c3b78a2b10e500360018148800f003c00e83c30002002c001800d0022001c437816701f606140d9816d1c3a214c0e884cc800f005401383c30016003c0038029031202846be4015805220dc00e83c3000202940068015000600a4050800b0882003c003818901aa231c5fa806b147e1d7426686330eca22a470e40298052009c018c003018d009e00583c3001e001c48c830b06120be404f81890e9200cc51f821f045e009a014c003018e0056006800b0786003c003801d000202943a4880d0ede005405e881e801b003c4398003001a15d4436400d80160f0c0078007001a03143a2880b031213ac0198919147e087c11783090616009e31586330c6222742ff88950b9a2d6c0b780ec801b003c00583c3000e003403581d8801b1db400e83c3000202940ac80030016003c003818910e60034436848b0ac607646d2819f05e613bc158899d13ca18e431e89370bae1a045bf84b912da2d4c184806d02d50036001801d0786002c007800703121d144058015001a377c3f082bf004e222c49b83ca804f007438280270729003600583c3001e001c4058745001a005600580310039003600583c3001e001c0c4880b003a000400a8937134a12e41e483090c0a163c00640158b52002c1e1800f000e1d14405801d000218e430a86a30e0a06d400a802716e61274039800d021a18440a54027903a1db4005801d08de11d442a86f50a99003e007802703120044005843f009a00f2007c029004e003c3b6800b069221b2007c00f004f0f0c002800a801f0314005843f003a16142ca800110161d140c482ab005221b46b3812d02ee092c25585d306120c2c35486f904be1b5438286b3012e2df400a80228017000c007800b004e212c2cf85230265009e005800f0006212400e8001014a165401387a1009236ca013c00f001621240d4801d004e000c00080a503120a543f082ab006a10c40264027801e002c08388488017007400080a500161cfc001801d000202940058165004e00e401d887301d2009c001800b003a00040528165007200ec439815300a200da01dc2150456042428f40398556000c01c40378006002c00e8001014a059403480bb0f55009e3f0871d106e0392005c01d001e0004013804f014a000c01d805f0096011401a843100160044028818b030a06cc01b803e80a30624026400b8006004400e8585022a1c543a98717001616643d186f90d66327c3cd8083099900d602f8051006a0082028c05f00aa0142026c01d0b0a013202ac0ef0155011602287e0809f00ec0018de1008b0a54013c15f0006007400080a5013e00ec02f80450096009c6138a3f011618ac34880e5103e03840a084cd0862117c6b188568097091413682f6808b00ec092403f8016130201dc2ab02be000c00e8001014a20dc01d8c27035e022c01f80450b3e16742a5844d067205ca022c09b147e18ac44e89e30c62225431985ff0116062461381af003a043c406881f01c2133421d88570b2e056c51b403f84ee14e4110806701f900ee00e8001014a000c01d803f00921eb41a781dc807f000c439834f0a3d00ee00e8001014a000c70280490b3a1eb201cc8730a4606fc2cf4035809602a2013c1d50f5900960c0801d0996170c33d867f0a5619845aa855700ea16fa011c01d0cf6170c3308b55045e16fa00bc003003a)) (q (ReplayFast.packedGroup 2 0x7a004c0070002003400e884900160014155884b0b3e10c40608733013202cc1e8831a8003076400e801f000600045158009061a0034155810f0ede02645f7400980060c3400e801f001a001c00482ab001d002608a801d003e28ac00682ab002e1eb40a388568003076400e800d000e002c3a280010556) (ReplayFast.packedGroup 1 0x180070002200c1868001002a2032000c00d000e002c00080c1000a003c3b18ccb17de0022007c0071092003400e80030102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296214 : (runProg 6 (evenMask 217) (s2296214,get4 s2296214 0) p2296214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h26 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h90 h113 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296214 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4082,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1137 7),Z2253,Z3439⟩,⟨(R u71 Z368 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2414,Z3701⟩,⟨Z685,Z1723,(R u50 Z2758 50),Z3880⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 (R u7 Z1971 7) 37),(R (R Z3103 u123 123) u128 128),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4113,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,Z2271,Z3524⟩,⟨(R u26 Z459 26),(R u30 Z1514 30),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨(R u71 Z739 71),(R Z1813 u97 97),(R Z2801 u114 114),Z3908⟩,⟨(R u27 Z932 27),Z2048,(R (R (R Z3208 u94 94) u125 125) u128 128),Z3990⟩⟩,⟨⟨⟨Z187,Z4132,Z187,Z187⟩,Z1215,Z2342,Z3579⟩,⟨(R (R Z540 u73 73) u91 91),(R u27 Z1566 27),Z2613,Z3789⟩,⟨Z774,Z1862,Z2841,Z3931⟩,⟨(R (R Z996 u28 28) u52 52),Z2086,Z3318,Z4010⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u27 Z1358 27),Z2371,Z3633⟩,⟨Z595,Z1606,Z2690,Z3833⟩,⟨Z801,(R u37 Z1906 37),(R (R Z2885 u52 52) u64 64),Z3950⟩,⟨Z1058,(R (R Z2168 u105 105) u122 122),Z3353,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4095,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1149 7),Z2258,Z3467⟩,⟨(R u1 Z389 1),(R u30 (R u26 Z1501 26) 30),Z2430,Z3710⟩,⟨(R Z702 u94 94),(R u50 Z1729 50),(R u50 Z2766 50),Z3884⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u71 Z1997 71) 101),(R u57 Z3111 57),Z3975⟩⟩,⟨⟨⟨Z156,Z4117,Z156,Z156⟩,Z1198,(R u101 Z2304 101),Z3550⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u30 (R u26 Z1518 26) 30),(R Z2486 u128 128),Z3762⟩,⟨(R u71 Z746 71),Z1819,Z2807,Z3915⟩,⟨Z950,Z2053,Z3226,Z3995⟩⟩,⟨⟨⟨Z247,(R Z4137 u60 60),Z247,Z247⟩,Z1221,Z2348,Z3603⟩,⟨Z548,(R u27 Z1572 27),(R (R Z2619 u52 52) u59 59),Z3803⟩,⟨Z778,Z1868,Z2855,Z3935⟩,⟨Z1018,Z2126,Z3322,Z4015⟩⟩,⟨⟨⟨Z334,Z4160,Z334,Z334⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2375,Z3652⟩,⟨Z602,Z1637,(R Z2694 u114 114),Z3841⟩,⟨Z806,(R u37 Z1913 37),(R Z2906 u128 128),Z3955⟩,⟨(R Z1075 u69 69),(R (R Z2193 u44 44) u59 59),Z3385,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),Z2262,Z3506⟩,⟨(R u26 Z443 26),(R u30 (R u26 Z1505 26) 30),Z2435,Z3716⟩,⟨(R u7 Z714 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2777,Z3896⟩,⟨Z891,Z2022,(R u57 Z3118 57),Z3979⟩⟩,⟨⟨⟨Z160,Z4124,Z160,Z160⟩,Z1202,Z2329,Z3568⟩,⟨(R u27 Z499 27),Z1553,(R u121 (R u113 Z2532 113) 121),Z3776⟩,⟨Z759,(R Z1840 u44 44),Z2815,Z3920⟩,⟨Z971,Z2057,(R (R Z3234 u59 59) u64 64),Z4001⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4142,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1225,Z2361,Z3614⟩,⟨(R (R Z572 u28 28) u44 44),Z1583,Z2630,Z3825⟩,⟨Z790,(R u101 Z1889 101),Z2862,Z3939⟩,⟨Z1022,(R (R Z2141 u44 44) u58 58),Z3328,Z4053⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4164,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1440,Z2383,Z3658⟩,⟨Z635,(R (R Z1655 u94 94) u128 128),(R u37 Z2703 37),Z3868⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),(R Z2911 u128 128),Z3959⟩,⟨Z1109,(R (R Z2217 u105 105) u123 123),Z3397,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4109,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1177,Z2266,Z3512⟩,⟨(R u26 Z452 26),(R u30 Z1510 30),Z2450,Z3722⟩,⟨(R u7 Z725 7),Z1787,Z2793,Z3900⟩,⟨(R u27 Z919 27),Z2029,(R (R Z3179 u58 58) u64 64),Z3985⟩⟩,⟨⟨⟨Z164,Z4128,Z164,Z164⟩,Z1209,Z2335,Z3574⟩,⟨(R u27 Z509 27),(R u27 Z1560 27),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3783⟩,⟨Z769,Z1847,Z2829,Z3924⟩,⟨(R (R Z992 u28 28) u52 52),(R u57 Z2070 57),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4006⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4146,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1231,Z2367,Z3618⟩,⟨Z586,Z1595,Z2680,Z3829⟩,⟨Z796,(R u101 Z1896 101),(R (R Z2881 u52 52) u64 64),Z3945⟩,⟨(R Z1046 u5 5),(R (R Z2164 u105 105) u122 122),Z3337,Z4057⟩⟩,⟨⟨(R u71 Z362 71),Z1447,Z2392,Z3665⟩,⟨(R u30 Z664 30),(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3876⟩,⟨Z864,(R u101 Z1940 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3965⟩,⟨(R Z1126 u94 94),(R (R Z2222 u105 105) u123 123),Z3433,(R Z4076 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),Z2254,Z3446⟩,⟨(R u71 Z369 71),(R (R Z1497 u94 94) u125 125),Z2418,Z3703⟩,⟨Z693,(R u50 Z1724 50),(R u50 Z2760 50),Z3881⟩,⟨(R u26 Z875 26),(R u37 (R u7 Z1973 7) 37),(R (R Z3104 u122 122) u128 128),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4114,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2274,Z3545⟩,⟨(R u26 Z460 26),(R u30 Z1515 30),Z2463,Z3759⟩,⟨(R u71 Z740 71),(R Z1814 u97 97),(R Z2802 u114 114),Z3909⟩,⟨(R u27 Z935 27),Z2049,(R (R (R Z3209 u94 94) u122 122) u125 125),Z3991⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4133,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1217,Z2343,Z3589⟩,⟨(R (R Z545 u73 73) u91 91),Z1568,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3791⟩,⟨Z775,Z1865,Z2847,Z3932⟩,⟨Z1015,Z2117,Z3319,Z4012⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2372,Z3644⟩,⟨Z596,(R u30 Z1608 30),Z2691,Z3835⟩,⟨Z802,(R u37 Z1907 37),Z2886,Z3951⟩,⟨Z1064,Z2170,Z3359,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4097 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),Z2259,Z3469⟩,⟨(R Z410 u25 25),(R u30 Z1502 30),Z2432,Z3712⟩,⟨(R Z704 u94 94),(R u50 Z1732 50),Z2767,Z3885⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z1999 71) 101),(R u57 Z3112 57),Z3976⟩⟩,⟨⟨⟨Z157,Z4118,Z157,Z157⟩,Z1199,(R u101 Z2311 101),Z3563⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R u30 (R u26 Z1519 26) 30),(R Z2487 u128 128),Z3763⟩,⟨(R u71 Z749 71),Z1822,Z2808,Z3916⟩,⟨(R Z964 u91 91),Z2054,Z3231,(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z287,Z4138,Z287,Z287⟩,Z1222,Z2356,Z3604⟩,⟨(R (R Z569 u28 28) u44 44),Z1577,(R (R Z2620 u49 49) u59 59),Z3811⟩,⟨Z779,Z1869,Z2856,Z3936⟩,⟨Z1019,Z2135,Z3323,Z4016⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4161,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1437,Z2376,Z3653⟩,⟨Z605,Z1638,(R Z2695 u114 114),Z3854⟩,⟨Z811,(R u101 Z1932 101),(R Z2907 u128 128),Z3956⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3386,Z4068⟩⟩⟩,⟨⟨⟨⟨Z88,Z4105,Z88,Z88⟩,(R u71 Z1171 71),Z2263,Z3508⟩,⟨Z444,(R u30 (R u26 Z1506 26) 30),Z2437,Z3718⟩,⟨(R u7 Z716 7),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2781,Z3897⟩,⟨(R (R (R Z914 u66 66) u90 90) u114 114),Z2025,(R u57 Z3123 57),Z3980⟩⟩,⟨⟨⟨Z161,Z4125,Z161,Z161⟩,Z1203,Z2330,Z3569⟩,⟨Z500,(R u27 Z1554 27),(R u50 Z2560 50),Z3778⟩,⟨Z762,(R (R Z1842 u44 44) u52 52),Z2817,Z3921⟩,⟨Z973,Z2059,(R (R Z3236 u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4143,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1226,Z2362,Z3615⟩,⟨Z573,Z1588,(R Z2645 u123 123),Z3826⟩,⟨Z791,(R u101 Z1891 101),Z2863,Z3940⟩,⟨Z1032,(R Z2142 u58 58),Z3331,Z4054⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4165 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1441 u90 90) u91 91),Z2385,Z3660⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1656 u94 94) u128 128),(R Z2722 u49 49),Z3873⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1937 101),(R u57 Z2924 57),Z3960⟩,⟨Z1112,(R Z2218 u105 105),Z3410,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4110,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,Z2267,Z3514⟩,⟨Z453,(R u30 (R u26 Z1511 26) 30),(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨Z728,Z1788,Z2794,Z3901⟩,⟨Z921,Z2031,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3987⟩⟩,⟨⟨⟨Z184,Z4129,Z184,Z184⟩,Z1210,Z2336,Z3575⟩,⟨(R u27 Z512 27),Z1562,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3784⟩,⟨Z770,Z1850,Z2834,Z3925⟩,⟨(R Z993 u52 52),(R u57 Z2074 57),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1233,Z2368,Z3619⟩,⟨Z588,(R Z1600 u91 91),Z2681,Z3830⟩,⟨Z797,(R u101 Z1901 101),(R Z2882 u52 52),Z3946⟩,⟨Z1051,(R Z2165 u105 105),Z3339,Z4058⟩⟩,⟨⟨(R u71 Z365 71),(R Z1473 u25 25),Z2406,Z3670⟩,⟨(R u30 Z671 30),(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3877⟩,⟨Z865,(R u101 Z1941 101),(R (R (R Z3100 u122 122) u123 123) u128 128),Z3966⟩,⟨(R Z1127 u94 94),Z2250,Z3434,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1146 7),Z2255,Z3460⟩,⟨(R u71 Z370 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2420,Z3707⟩,⟨(R Z699 u94 94),(R u50 Z1726 50),(R u50 Z2764 50),Z3882⟩,⟨(R u50 Z877 50),(R u37 (R u7 Z1974 7) 37),(R u57 Z3106 57),Z3972⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,Z1195,Z2275,Z3546⟩,⟨Z479,(R u30 Z1516 30),(R Z2482 u128 128),Z3760⟩,⟨(R u71 Z742 71),(R Z1817 u97 97),(R Z2805 u114 114),Z3910⟩,⟨Z940,Z2051,Z3211,Z3992⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4135,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1219,Z2344,Z3599⟩,⟨Z546,Z1569,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3792⟩,⟨Z776,Z1866,Z2850,(R Z3933 u60 60)⟩,⟨Z1016,Z2122,Z3320,Z4013⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4158,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2373,Z3645⟩,⟨Z597,(R u30 Z1620 30),Z2692,Z3837⟩,⟨Z803,(R u37 Z1910 37),Z2891,Z3952⟩,⟨Z1067,Z2185,Z3382,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),Z2260,Z3500⟩,⟨Z440,(R u30 Z1503 30),Z2433,Z3713⟩,⟨(R u7 Z710 7),Z1734,(R u50 Z2770 50),Z3886⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 (R u71 Z2000 71) 101),(R u57 Z3116 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,Z1200,(R u101 Z2317 101),Z3564⟩,⟨Z493,(R u30 Z1520 30),(R u121 (R u113 Z2525 113) 121),Z3764⟩,⟨(R u71 Z751 71),Z1825,Z2811,Z3918⟩,⟨(R Z969 u91 91),Z2055,(R (R Z3232 u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨Z293,Z4139,Z293,Z293⟩,Z1223,Z2358,Z3610⟩,⟨(R (R Z570 u28 28) u44 44),Z1581,(R u113 Z2624 113),Z3820⟩,⟨Z782,Z1870,Z2858,Z3937⟩,⟨Z1020,(R (R Z2138 u44 44) u58 58),Z3325,Z4050⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4162 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1438,Z2377,Z3654⟩,⟨(R Z621 u5 5),(R Z1653 u94 94),(R Z2696 u114 114),Z3861⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),(R Z2909 u128 128),(R Z3957 u60 60)⟩,⟨(R u30 Z1091 30),(R (R Z2195 u44 44) u59 59),Z3388,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4106,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),Z2264,Z3509⟩,⟨Z447,(R u30 (R u26 Z1507 26) 30),Z2439,Z3719⟩,⟨(R u7 Z722 7),Z1765,Z2783,Z3898⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),Z2026,Z3158,Z3983⟩⟩,⟨⟨⟨Z162,(R Z4126 u60 60),Z162,Z162⟩,Z1205,Z2332,Z3570⟩,⟨(R u27 Z503 27),(R u27 Z1558 27),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3780⟩,⟨Z765,(R (R Z1843 u44 44) u52 52),Z2821,Z3922⟩,⟨Z976,Z2061,Z3257,Z4003⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4144 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1227,Z2365,Z3616⟩,⟨Z575,Z1589,Z2678,Z3827⟩,⟨Z794,(R u101 Z1892 101),Z2869,Z3941⟩,⟨Z1038,(R (R Z2143 u44 44) u58 58),Z3333,Z4055⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4166 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1442 u90 90) u91 91),Z2388,Z3661⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1657 u128 128),(R u101 Z2729 101),Z3874⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z3961⟩,⟨(R Z1123 u94 94),(R (R Z2219 u105 105) u123 123),Z3427,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4111 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1186,Z2268,Z3515⟩,⟨(R u26 Z454 26),(R u30 (R u26 Z1512 26) 30),(R (R Z2458 u44 44) u64 64),Z3752⟩,⟨(R u71 Z733 71),Z1791,Z2795,Z3902⟩,⟨(R u27 Z922 27),Z2034,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z3988⟩⟩,⟨⟨⟨Z185,Z4130,Z185,Z185⟩,Z1212,Z2340,Z3577⟩,⟨Z515,(R u27 Z1564 27),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3786⟩,⟨Z771,Z1857,Z2837,Z3926⟩,⟨(R (R Z994 u28 28) u52 52),(R u57 Z2076 57),(R (R Z3262 u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4149,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 (R u26 Z1305 26) 30),Z2369,Z3620⟩,⟨Z593,(R Z1604 u91 91),Z2682,Z3831⟩,⟨Z798,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2883 u64 64),Z3948⟩,⟨Z1054,(R (R Z2166 u105 105) u122 122),Z3351,Z4060⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1494 u89 89) u94 94),Z2409,Z3689⟩,⟨Z680,(R u37 (R u1 Z1677 1) 37),Z2753,Z3878⟩,⟨(R u26 Z866 26),Z1958,(R (R (R Z3101 u122 122) u123 123) u128 128),Z3968⟩,⟨(R Z1128 u94 94),Z2251,Z3436,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4093,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1148 7),Z2257,Z3463⟩,⟨Z386,(R (R Z1499 u89 89) u125 125),Z2427,Z3708⟩,⟨(R Z701 u94 94),(R u50 Z1728 50),(R u50 Z2765 50),Z3883⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z1988 71) 101),(R u57 Z3110 57),Z3973⟩⟩,⟨⟨⟨Z155,Z4116,Z155,Z155⟩,Z1197,(R u37 Z2278 37),Z3547⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R u30 (R u26 Z1517 26) 30),(R Z2484 u128 128),Z3761⟩,⟨(R u71 Z745 71),Z1818,Z2806,Z3913⟩,⟨Z947,Z2052,Z3225,Z3994⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4136,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1220,Z2345,Z3601⟩,⟨Z547,(R u27 Z1571 27),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3801⟩,⟨Z777,Z1867,Z2853,(R Z3934 u60 60)⟩,⟨Z1017,Z2124,Z3321,(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4159 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2374,Z3651⟩,⟨Z598,(R (R Z1631 u28 28) u64 64),Z2693,Z3840⟩,⟨Z804,(R u37 Z1911 37),Z2904,Z3953⟩,⟨(R Z1072 u69 69),(R (R Z2191 u44 44) u59 59),Z3384,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4103,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1167 71),Z2261,Z3505⟩,⟨Z441,(R u30 Z1504 30),Z2434,Z3715⟩,⟨(R u7 Z713 7),Z1749,(R u50 Z2771 50),Z3895⟩,⟨(R u50 (R u26 Z884 26) 50),Z2011,(R u57 Z3117 57),Z3978⟩⟩,⟨⟨⟨Z159,Z4123,Z159,Z159⟩,Z1201,(R (R Z2325 u105 105) u125 125),Z3566⟩,⟨(R u27 Z496 27),(R u30 Z1524 30),(R u121 (R u113 Z2529 113) 121),Z3775⟩,⟨Z758,(R (R Z1839 u44 44) u52 52),Z2813,Z3919⟩,⟨Z970,Z2056,(R (R Z3233 u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4140,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1224,Z2359,Z3613⟩,⟨(R (R Z571 u28 28) u44 44),Z1582,Z2626,Z3823⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),Z2859,Z3938⟩,⟨Z1021,(R (R Z2140 u44 44) u58 58),Z3327,Z4051⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4163,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1439,Z2382,Z3656⟩,⟨Z628,(R (R Z1654 u94 94) u128 128),Z2700,Z3866⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),(R Z2910 u128 128),Z3958⟩,⟨Z1105,Z2201,Z3390,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4107,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2265,Z3510⟩,⟨(R u26 Z450 26),(R u30 Z1508 30),Z2444,Z3721⟩,⟨(R u7 Z723 7),Z1773,Z2788,Z3899⟩,⟨Z917,Z2028,(R u30 Z3167 30),Z3984⟩⟩,⟨⟨⟨Z163,(R Z4127 u60 60),Z163,Z163⟩,Z1206,Z2333,Z3572⟩,⟨Z506,(R u27 Z1559 27),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3782⟩,⟨Z768,(R (R Z1844 u44 44) u52 52),Z2824,Z3923⟩,⟨Z982,(R u57 Z2067 57),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4005⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4145,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1228,Z2366,Z3617⟩,⟨Z580,Z1594,Z2679,Z3828⟩,⟨Z795,(R u101 Z1895 101),(R (R Z2880 u52 52) u64 64),Z3944⟩,⟨(R Z1044 u5 5),Z2161,Z3335,Z4056⟩⟩,⟨⟨⟨Z360,Z4167,Z360,Z360⟩,(R (R Z1444 u90 90) u91 91),Z2389,Z3663⟩,⟨Z652,(R (R Z1658 u94 94) u128 128),(R u113 (R u101 Z2732 101) 113),Z3875⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1939 101),Z3098,Z3964⟩,⟨(R Z1124 u94 94),(R (R Z2220 u105 105) u123 123),Z3432,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1189,Z2269,Z3519⟩,⟨(R u26 Z456 26),(R u30 (R u26 Z1513 26) 30),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨(R u71 Z736 71),Z1799,Z2799,Z3907⟩,⟨(R u27 Z926 27),Z2035,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z3989⟩⟩,⟨⟨⟨Z186,Z4131,Z186,Z186⟩,Z1213,Z2341,Z3578⟩,⟨Z526,(R u27 Z1565 27),Z2594,Z3787⟩,⟨Z773,Z1861,Z2839,Z3930⟩,⟨(R (R Z995 u28 28) u52 52),(R u57 Z2080 57),(R (R Z3263 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4150 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2370,Z3632⟩,⟨Z594,(R Z1605 u91 91),Z2683,Z3832⟩,⟨Z800,Z1905,(R (R Z2884 u52 52) u64 64),Z3949⟩,⟨Z1056,(R (R Z2167 u105 105) u122 122),Z3352,Z4061⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2411,Z3696⟩,⟨Z682,Z1712,(R u50 Z2754 50),Z3879⟩,⟨(R u50 Z868 50),(R u37 (R u7 Z1962 7) 37),(R (R Z3102 u122 122) u123 123),Z3969⟩,⟨(R u7 Z1135 7),Z2252,Z3437,Z4079⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296214 ok2296214)
