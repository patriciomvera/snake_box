import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2419679 : Store4 := (node (node (node (node (node (lf 155653) (lf 1925325) (lf 1024123) (lf 155653)) (node (lf 117108525670547) (lf 5973385241) (lf 3195229) (lf 117108525670547)) (node (lf 8338730055520019054755) (lf 6510338135) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1450153) (lf 860201) (lf 1450153) (lf 1450153))) (node (node (lf 40133852209157) (lf 14832738445) (lf 999534) (lf 40133852209157)) (node (lf 14362534034) (lf 14967087323) (lf 1277980) (lf 14362534034)) (node (lf 95119098552483) (lf 6778806307) (lf 95119098552483) (lf 95119098552483)) (node (lf 11946770586) (lf 8389501035) (lf 11946770586) (lf 11946770586))) (node (node (lf 112711552966797) (lf 14430134419) (lf 3326217) (lf 112711552966797)) (node (lf 14698111123) (lf 68725987057741) (lf 123158724870216) (lf 14698111123)) (node (lf 468400752277356552) (lf 130307497681093) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 11953868503918762827780) (lf 139104127639725) (lf 11953868503918762827780) (lf 11953868503918762827780))) (node (node (lf 1677893651) (lf 1761367) (lf 3350935) (lf 1677893651)) (node (lf 6375596055) (lf 123709890928797) (lf 6375596055) (lf 6375596055)) (node (lf 3984766962290204639244) (lf 8781695141208057757862) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 127008023060679) (lf 60480119504944) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1335443) (lf 6241787981) (lf 1007707) (lf 1335443)) (node (lf 117108525670533) (lf 5973286937) (lf 3252619) (lf 117108525670533)) (node (lf 3020202019) (lf 15034212570) (lf 3020202019) (lf 3020202019)) (node (lf 1466531) (lf 128108608430249) (lf 1466531) (lf 1466531))) (node (node (lf 92919001325701) (lf 1513262256791060552) (lf 17249042656) (lf 92919001325701)) (node (lf 396330512580509704) (lf 14967070875) (lf 109962437656616) (lf 396330512580509704)) (node (lf 125905692598437) (lf 15772459235) (lf 125905692598437) (lf 125905692598437)) (node (lf 1423205656064000028) (lf 8389501029) (lf 1423205656064000028) (lf 1423205656064000028))) (node (node (lf 1319053) (lf 414379549934633028) (lf 3244303) (lf 1319053)) (node (lf 51131384569877) (lf 51132995575837) (lf 138553766936676) (lf 51131384569877)) (node (lf 8560118009301034123400) (lf 1062977070778040516) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125908377215173) (lf 139104127393965) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 15944596496389) (lf 8191327264458147414166) (lf 3293509) (lf 15944596496389)) (node (lf 1297089471455674396) (lf 139103053717709) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1062946280693907596) (lf 7047274597) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1646665) (lf 1007667) (lf 1646665) (lf 1646665)))) (node (node (node (lf 4630585349) (lf 7315497029) (lf 68727664771132) (lf 4630585349)) (node (lf 954848892909928580) (lf 123709622509721) (lf 92369177608216) (lf 954848892909928580)) (node (lf 55528357437477) (lf 436900847076180000) (lf 55528357437477) (lf 55528357437477)) (node (lf 4026941476) (lf 128108541313192) (lf 4026941476) (lf 4026941476))) (node (node (lf 13490135177) (lf 6107603027) (lf 3227907) (lf 13490135177)) (node (lf 7969822190145161576596) (lf 68725987057755) (lf 1409068) (lf 7969822190145161576596)) (node (lf 56627600613411) (lf 15772442787) (lf 56627600613411) (lf 56627600613411)) (node (lf 140749837828256) (lf 8389500973) (lf 140749837828256) (lf 140749837828256))) (node (node (lf 10403094675) (lf 414379549934518292) (lf 3178785) (lf 10403094675)) (node (lf 720662262378037388) (lf 105181121517887267174711324) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15772000427) (lf 1062977070777794724) (lf 15772000427) (lf 15772000427)) (node (lf 125908377182341) (lf 909415) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 46730922074117) (lf 1777753) (lf 3342663) (lf 46730922074117)) (node (lf 15100813469) (lf 9298167940976811344076) (lf 15100813469) (lf 15100813469)) (node (lf 7449485359) (lf 7047274537) (lf 7449485359) (lf 7449485359)) (node (lf 3837319128084159954952) (lf 67076786634802) (lf 3837319128084159954952) (lf 3837319128084159954952)))) (node (node (node (lf 11074183301) (lf 14832738501) (lf 17181941980) (lf 11074183301)) (node (lf 47830836387863) (lf 123709622395033) (lf 123155503644696) (lf 47830836387863)) (node (lf 3020201989) (lf 9445746397715736690848) (lf 3020201989) (lf 3020201989)) (node (lf 4026826772) (lf 15906726115) (lf 4026826772) (lf 4026826772))) (node (node (lf 1207006484530044932) (lf 14430150867) (lf 3326211) (lf 1207006484530044932)) (node (lf 1270064574955216914) (lf 68725718605853) (lf 1835104) (lf 1270064574955216914)) (node (lf 11275657378) (lf 486445941139456036) (lf 11275657378) (lf 11275657378)) (node (lf 55531042054213) (lf 68726792233005) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 12013756563) (lf 990910679573217428) (lf 3178801) (lf 12013756563)) (node (lf 990878240020267148) (lf 139103053766869) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59926672416805) (lf 495453140528185382) (lf 59926672416805) (lf 59926672416805)) (node (lf 56630687899719) (lf 7449976913) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 5704491029) (lf 6510288983) (lf 3260747) (lf 5704491029)) (node (lf 11208532131) (lf 9298154428528259072156) (lf 11208532131) (lf 11208532131)) (node (lf 1369121227842879528) (lf 7047258153) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7969930299079227113608) (lf 1859763) (lf 7969930299079227113608) (lf 7969930299079227113608))))) (node (node (node (node (lf 141839281831940) (lf 1925339) (lf 8389615723) (lf 141839281831940)) (node (lf 86321931657349) (lf 6510288969) (lf 3277149) (lf 86321931657349)) (node (lf 1351717) (lf 53332690001951) (lf 1351717) (lf 1351717)) (node (lf 1466419) (lf 7047028777) (lf 1466419) (lf 1466419))) (node (node (lf 40134926082057) (lf 15906480269) (lf 999518) (lf 40134926082057)) (node (lf 1253401) (lf 14832853203) (lf 116558702215196) (lf 1253401)) (node (lf 125905424130211) (lf 7181492323) (lf 125905424130211) (lf 125905424130211)) (node (lf 4094009373) (lf 7315742765) (lf 4094009373) (lf 4094009373))) (node (node (lf 918828892453707908) (lf 1744981) (lf 3178765) (lf 918828892453707908)) (node (lf 119857237680274) (lf 53332555702301) (lf 138551887888456) (lf 119857237680274)) (node (lf 6789194545579406164104) (lf 130307766132933) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11953940561512800755716) (lf 139104127590605) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 46730922074131) (lf 423386749323591750) (lf 3178821) (lf 46730922074131)) (node (lf 53328528793629) (lf 139103322218701) (lf 53328528793629) (lf 53328528793629)) (node (lf 95119232770189) (lf 9076843046387410583718) (lf 95119232770189) (lf 95119232770189)) (node (lf 14362935495) (lf 59380607877168) (lf 14362935495) (lf 14362935495)))) (node (node (node (lf 10872832132) (lf 7315529805) (lf 2072701) (lf 10872832132)) (node (lf 702645114753925252) (lf 123709622509781) (lf 3187075) (lf 702645114753925252)) (node (lf 6778298403) (lf 1843297) (lf 6778298403) (lf 6778298403)) (node (lf 1466515) (lf 128108474212521) (lf 1466515) (lf 1466515))) (node (node (lf 110511187370117) (lf 15101206729) (lf 3162371) (lf 110511187370117)) (node (lf 396334361072533512) (lf 999920078253867162) (lf 123156577386536) (lf 396334361072533512)) (node (lf 125905424130181) (lf 15369789603) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105529) (lf 7315693645) (lf 2105529) (lf 2105529))) (node (node (lf 1319049) (lf 414379549934632980) (lf 3326223) (lf 1319049)) (node (lf 3394345040695296950284) (lf 68725718556701) (lf 3394345040695296950284) (lf 3394345040695296950284)) (node (lf 8560118009301034107016) (lf 1062977070778040484) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111478853765) (lf 1957999) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 1946361877) (lf 9076770979996205891734) (lf 3342661) (lf 1946361877)) (node (lf 10805813401) (lf 121510330736797) (lf 10805813401) (lf 10805813401)) (node (lf 1062944631225090188) (lf 7047274597) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120437257) (lf 811091) (lf 44535120437257) (lf 44535120437257)))) (node (node (node (lf 4630683653) (lf 7315628109) (lf 68726725247036) (lf 4630683653)) (node (lf 954848893111279748) (lf 119311441666201) (lf 94568200896536) (lf 954848893111279748)) (node (lf 2751766533) (lf 436900846807679008) (lf 2751766533) (lf 2751766533)) (node (lf 4026941460) (lf 128108407095464) (lf 4026941460) (lf 4026941460))) (node (node (lf 13490266249) (lf 5704933395) (lf 3252619) (lf 13490266249)) (node (lf 7969822186296669536392) (lf 53332555816989) (lf 1638472) (lf 7969822186296669536392)) (node (lf 56628003282983) (lf 1876069) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613893) (lf 7315497005) (lf 1613893) (lf 1613893))) (node (node (lf 12013707411) (lf 121510599237829) (lf 3178789) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 123709890978005) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128654404575394) (lf 1892455) (lf 128654404575394) (lf 128654404575394)) (node (lf 954875284611965060) (lf 7449927727) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 5704458261) (lf 53332287348821) (lf 3162443) (lf 5704458261)) (node (lf 1319065) (lf 8265136760400524181660) (lf 1319065) (lf 1319065)) (node (lf 3288719405) (lf 7047274537) (lf 3288719405) (lf 3288719405)) (node (lf 128106595147973) (lf 2023651) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 13221666949) (lf 15906480325) (lf 16980476124) (lf 13221666949)) (node (lf 1252047977422446610) (lf 1008925627905540248) (lf 125354526933016) (lf 1252047977422446610)) (node (lf 6778363941) (lf 1859683) (lf 6778363941) (lf 6778363941)) (node (lf 12416524441) (lf 1071986469458690218) (lf 12416524441) (lf 12416524441))) (node (node (lf 11610988677) (lf 14698586323) (lf 3350935) (lf 11610988677)) (node (lf 10537361555) (lf 53332555767885) (lf 1867876) (lf 10537361555)) (node (lf 15436406946) (lf 468429893160960036) (lf 15436406946) (lf 15436406946)) (node (lf 55530236715013) (lf 110016824868412175078228012) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 7748434236364146507923) (lf 972894631594852500) (lf 3244349) (lf 7748434236364146507923)) (node (lf 990879889489035404) (lf 121510733455517) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59927477755949) (lf 131407277777095) (lf 59927477755949) (lf 59927477755949)) (node (lf 179226167279687) (lf 7449976881) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 5704425477) (lf 6510288981) (lf 3342667) (lf 5704425477)) (node (lf 11476967587) (lf 9298167940976408625308) (lf 11476967587) (lf 11476967587)) (node (lf 11879686313) (lf 7047258185) (lf 11879686313) (lf 11879686313)) (node (lf 8560262138234951729288) (lf 1728691) (lf 8560262138234951729288) (lf 8560262138234951729288))))) (node (node (node (node (lf 1204357) (lf 15705260236) (lf 8389615707) (lf 1204357)) (node (lf 117108525703317) (lf 53332287234073) (lf 3318163) (lf 117108525703317)) (node (lf 2751766563) (lf 6510338079) (lf 2751766563) (lf 2751766563)) (node (lf 417827) (lf 128108608659657) (lf 417827) (lf 417827))) (node (node (lf 1188989885655097348) (lf 6510223437) (lf 901214) (lf 1188989885655097348)) (node (lf 18143619751945) (lf 14832853147) (lf 125354795368476) (lf 18143619751945)) (node (lf 125905692565667) (lf 6913024035) (lf 125905692565667) (lf 125905692565667)) (node (lf 8389107757) (lf 68726792478821) (lf 8389107757) (lf 8389107757))) (node (node (lf 18119770142) (lf 46734814781461) (lf 3162383) (lf 18119770142)) (node (lf 1286173) (lf 68725987057693) (lf 123159530176596) (lf 1286173)) (node (lf 8560118009301034123428) (lf 128108474179749) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111747322053) (lf 139104127590573) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 1946329107) (lf 423386749323591702) (lf 3195205) (lf 1946329107)) (node (lf 53328528777241) (lf 123709890863261) (lf 53328528777241) (lf 53328528777241)) (node (lf 792728653582860428) (lf 9076870068535266164902) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15436677319) (lf 1007715) (lf 15436677319) (lf 15436677319)))) (node (node (node (lf 872488965) (lf 5436448781) (lf 68727664902236) (lf 872488965)) (node (lf 954848893111279762) (lf 119311441764553) (lf 3219847) (lf 954848893111279762)) (node (lf 3020234789) (lf 53332690051153) (lf 3020234789) (lf 3020234789)) (node (lf 3422855189) (lf 128108541542600) (lf 3422855189) (lf 3422855189))) (node (node (lf 110512261111941) (lf 123159329734856) (lf 3187075) (lf 110512261111941)) (node (lf 84122774184073) (lf 1810525) (lf 125355600674856) (lf 84122774184073)) (node (lf 125905692565637) (lf 15772475619) (lf 125905692565637) (lf 125905692565637)) (node (lf 2105521) (lf 7315693613) (lf 2105521) (lf 2105521))) (node (node (lf 936845490254872712) (lf 396363501956268052) (lf 3211543) (lf 936845490254872712)) (node (lf 121506572230797) (lf 68725718491165) (lf 121506572230797) (lf 121506572230797)) (node (lf 25841543503907) (lf 1044961022799544484) (lf 25841543503907) (lf 25841543503907)) (node (lf 125907571875973) (lf 909419) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 46731190542357) (lf 9076798002144061472918) (lf 3211591) (lf 46731190542357)) (node (lf 10805813401) (lf 139103053717661) (lf 10805813401) (lf 10805813401)) (node (lf 1062946280693858444) (lf 860263) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 3837319128084159971396) (lf 811059) (lf 3837319128084159971396) (lf 3837319128084159971396)))) (node (node (node (lf 4630814725) (lf 6241755149) (lf 141304224653533) (lf 4630814725)) (node (lf 1237015) (lf 123709622493385) (lf 1245208) (lf 1237015)) (node (lf 6778331173) (lf 436899747296051232) (lf 6778331173) (lf 6778331173)) (node (lf 3355738132) (lf 1925227) (lf 3355738132) (lf 3355738132))) (node (node (lf 110512261243017) (lf 6107619411) (lf 3285391) (lf 110512261243017)) (node (lf 7969822190145161576584) (lf 68725718605909) (lf 1736788) (lf 7969822190145161576584)) (node (lf 1324114368627269666) (lf 59930162274341) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 46734412161093) (lf 68726792429645) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 10403111059) (lf 121510330671253) (lf 3211559) (lf 10403111059)) (node (lf 990879889489084564) (lf 139103322218715) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1417261) (lf 495453140528414790) (lf 1417261) (lf 1417261)) (node (lf 1026932878649892996) (lf 909359) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 1946329093) (lf 5973401685) (lf 3195211) (lf 1946329093)) (node (lf 15100813465) (lf 9298167940976811344028) (lf 15100813465) (lf 15100813465)) (node (lf 3288719401) (lf 860261) (lf 3288719401) (lf 3288719401)) (node (lf 128106595147913) (lf 2023635) (lf 128106595147913) (lf 128106595147913)))) (node (node (node (lf 13221798021) (lf 13758931085) (lf 140754468831452) (lf 13221798021)) (node (lf 118207768879251) (lf 1794139) (lf 138548666662936) (lf 118207768879251)) (node (lf 6778298373) (lf 6913040483) (lf 6778298373) (lf 6778298373)) (node (lf 12416516248) (lf 1941613) (lf 12416516248) (lf 12416516248))) (node (node (lf 11611119757) (lf 14295916691) (lf 3211529) (lf 11611119757)) (node (lf 120407060603027) (lf 68725987057749) (lf 1884262) (lf 120407060603027)) (node (lf 1384489) (lf 486444291670442020) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 139104127639781) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1220629) (lf 990909030104334484) (lf 3309885) (lf 1220629)) (node (lf 2214846487) (lf 139103053766813) (lf 2214846487) (lf 2214846487)) (node (lf 59927477723173) (lf 9076870068535266394310) (lf 59927477723173) (lf 59927477723173)) (node (lf 179227241021511) (lf 60480388137040) (lf 179227241021511) (lf 179227241021511))) (node (node (lf 86321931657363) (lf 5973385289) (lf 3244369) (lf 86321931657363)) (node (lf 12013838499) (lf 1826911) (lf 12013838499) (lf 12013838499)) (node (lf 11879686313) (lf 7047258153) (lf 11879686313) (lf 11879686313)) (node (lf 181426532859980) (lf 135255098540210) (lf 181426532859980) (lf 181426532859980))))) (node (node (node (node (lf 1335429) (lf 5436448837) (lf 1007723) (lf 1335429)) (node (lf 117108257235077) (lf 6510288921) (lf 3178861) (lf 117108257235077)) (node (lf 55528088969251) (lf 123710025195735) (lf 55528088969251) (lf 55528088969251)) (node (lf 417811) (lf 128108608659625) (lf 417811) (lf 417811))) (node (node (lf 1188989886728839172) (lf 6510223433) (lf 17249050849) (lf 1188989886728839172)) (node (lf 396334361072549908) (lf 14967070931) (lf 1376296) (lf 396334361072549908)) (node (lf 95119098552453) (lf 15504023779) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107741) (lf 68726792478765) (lf 8389107741) (lf 8389107741))) (node (node (lf 1155209) (lf 51132995510293) (lf 3211535) (lf 1155209)) (node (lf 33537319477269) (lf 68725718556749) (lf 138552693194836) (lf 33537319477269)) (node (lf 8560081976655523119240) (lf 130307497435301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125907840344261) (lf 130307497500845) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 5704425491) (lf 9076798002144061571270) (lf 3227973) (lf 5704425491)) (node (lf 1297054836638056472) (lf 139103322218653) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1062946280693907620) (lf 9076870067985174806694) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15436792007) (lf 1007699) (lf 15436792007) (lf 15436792007)))) (node (node (node (lf 2483101701) (lf 6241755205) (lf 68727664902204) (lf 2483101701)) (node (lf 954846693886673028) (lf 119311441764505) (lf 85772107743256) (lf 954846693886673028)) (node (lf 24741763391493) (lf 436900847076180048) (lf 24741763391493) (lf 24741763391493)) (node (lf 4093943829) (lf 128108541542568) (lf 4093943829) (lf 4093943829))) (node (node (lf 11342651529) (lf 5839167571) (lf 3195139) (lf 11342651529)) (node (lf 6789122479188201341064) (lf 53332555817045) (lf 138549740404776) (lf 6789122479188201341064)) (node (lf 1368103) (lf 15504007331) (lf 1368103) (lf 1368103)) (node (lf 2105505) (lf 8389501005) (lf 2105505) (lf 2105505))) (node (node (lf 10134659219) (lf 414377900465750036) (lf 3277083) (lf 10134659219)) (node (lf 121506572181645) (lf 105180088500219139439820828) (lf 121506572181645) (lf 121506572181645)) (node (lf 11611234467) (lf 1062975421309026468) (lf 11611234467) (lf 11611234467)) (node (lf 125908377247941) (lf 7449960495) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1677893637) (lf 9076798001593970114710) (lf 3227975) (lf 1677893637)) (node (lf 1319069) (lf 139103053652125) (lf 1319069) (lf 1319069)) (node (lf 3288719399) (lf 7047274569) (lf 3288719399) (lf 3288719399)) (node (lf 3837319128084159971336) (lf 679987) (lf 3837319128084159971336) (lf 3837319128084159971336)))) (node (node (node (lf 13221601413) (lf 14832771277) (lf 17181941996) (lf 13221601413)) (node (lf 47830433718291) (lf 119311307448473) (lf 116558433779736) (lf 47830433718291)) (node (lf 55528088969221) (lf 9445746397716005191840) (lf 55528088969221) (lf 55528088969221)) (node (lf 32988704571412) (lf 16040960235) (lf 32988704571412) (lf 32988704571412))) (node (node (lf 42334217805837) (lf 5839151123) (lf 3293443) (lf 42334217805837)) (node (lf 7969822190145161560200) (lf 51133398294557) (lf 1753174) (lf 7969822190145161560200)) (node (lf 127004935774371) (lf 486445941139456068) (lf 127004935774371) (lf 127004935774371)) (node (lf 55530505183301) (lf 68726792429613) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 12013723795) (lf 990910679573217476) (lf 3309863) (lf 12013723795)) (node (lf 990879889489084556) (lf 123709890977949) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 33538393350181) (lf 495453140528414758) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 1958122) (lf 1630279) (lf 1630279))) (node (node (lf 46731190509573) (lf 53332287348809) (lf 3244363) (lf 46731190509573)) (node (lf 1335331) (lf 9298167940976811278492) (lf 1335331) (lf 1335331)) (node (lf 3288703017) (lf 7047258185) (lf 3288703017) (lf 3288703017)) (node (lf 128106595131529) (lf 1859795) (lf 128106595131529) (lf 128106595131529)))) (node (node (node (lf 22541666164741) (lf 15906611405) (lf 8188182622) (lf 22541666164741)) (node (lf 10201784466) (lf 6376104027) (lf 92369446043676) (lf 10201784466)) (node (lf 88255274378863047984037892) (lf 7181475939) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1400987) (lf 7315742821) (lf 1400987) (lf 1400987))) (node (node (lf 95118293049477) (lf 14698602707) (lf 3227913) (lf 95118293049477)) (node (lf 14698127515) (lf 53332555767837) (lf 2064508) (lf 14698127515)) (node (lf 468400752277372964) (lf 486445941139210276) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 55531042021381) (lf 130307900350637) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 15944596496403) (lf 990910679573102740) (lf 3326269) (lf 15944596496403)) (node (lf 6375612447) (lf 139103322218709) (lf 6375612447) (lf 6375612447)) (node (lf 3984712917445207425036) (lf 9076870068535266394278) (lf 3984712917445207425036) (lf 3984712917445207425036)) (node (lf 179227241136199) (lf 60480388137008) (lf 179227241136199) (lf 179227241136199))) (node (node (lf 117108257235091) (lf 48933972287513) (lf 3342673) (lf 117108257235091)) (node (lf 11476983971) (lf 6510338139) (lf 11476983971) (lf 11476983971)) (node (lf 1450157) (lf 860233) (lf 1450157) (lf 1450157)) (node (lf 1794253) (lf 16577781975) (lf 1794253) (lf 1794253))))))
set_option maxRecDepth 524288 in
private def p2419679 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfee1fd82588ac30a5c12d4553823a0652225c0ff02a511260ed843d889211da219c115067508de1ab83550266112c0ed406980ae028200fc01f00d202aa11ac235046e134a04cc099012e10ca21bc1c1086e10f22a4c1c9069a0fdc12d4547866e0fac12440e181ba03841884519863e0cda13fc53701ba09fa273c477064210c223cc1bf022e150a167c479059d136e1d7840c88bb0c8422e44d1864e0e141a5410f803e043a260c01f022e0502246c0e5014d1116244848d07561112252c3ab073e0cd423d84390466018c126449f822a09a222ec1070671000e001845c8927089415d830e88ab115409a42f5878a106a04dc2f5013507f606f842281d307f4074448d89120cfc0de844489170eac23b408f800e023a244c39f063e0ce2242c231055e092a240c1c70af511d61de841a88e70fa40ca446f83ae07b2234c2ff060a1392232c02307060502230c23304950dde1d68376850b0e741f141ef80460a140f744538896077a02ac05501410fce259828909290ed60c281870861087e10f821b04b90d9605b80af051e02821b0c36107e60d9208fc42b0862114c23b83b5023d117e14185468873118421c445188c2117a220c4610881000e2428002889b12142344449891211ba222c48d08e9067e246819e887712342404437891a1192022c4490089000e21b8002887310e4001442f84ea1522015c297005510a61b5851a87cf0f4418e835686330ffc0f0835c807700ec20084a1034e136a17dc1e10aa50bd60018519089909b61c38572833f10bc001403b833e00ec121826c85e30f4421042d7857a10320cfc03b033d0a661858428833f00f42b080d700ba01f404184d1073a0a64253803d033e040c0ca83ed0a520e0419c84ba8533159c005427d87da0ce2136c03d033e036c06b80190176023a134c33904570fb40ca419f81ae067c0b240cd85020332067c40108190336039854e80770bec25880cf007612cc15680cd0942069c03c8562819b05fc16b8151019a08ac0b2839d077e040c1bb84ba84570b5c0a880cd02d1033e17d80cf09610886195834e83fb07f402240cf8076033c13e827b0981039e02280e703fb1114245845080770bec15681e905e200ec1158493050201cc11082d7072a153c125825107ce08c400a840d075207f2115c2ad045608841408494844315dc110848f093e01cc2a7824b022604141f382330462000c206843907420ebc21d42218aee123c039854f0496094408183e7036610341ce83a904421292115c2ad092a0b5c14080730a9e05fc0a8824b0206059c1f3849884430e2c1a8403b896205fc01d409184d20fd4136404d834e15aa01dc40b04860a642b8822b00620134110803d00760a8418c81ab09ce02dc027809085e30bec2bc82f1096107f61d7847303f90bc617c80cf8816090c17a80ef02fe00f406780d1054a0bc410f84d08af30bec2bc84b08af70e141a445798816090c17a857102fe00c401e804d042e0bc415280d10816090c17a80cf04f612e2067c2ad00ba033c2a7824b02060f9c0b68499873a103217cc27b05021262110c04d044200f417c4577834e157a066c03f019a13fc0d04575825215ce193834c8ae303b407a82f485470a8c15082668adf043425342fb855a0bea2b6c02f00990bee0d2856c85eb0bec0ff82f48adb0ec4209456b880210422b4c27d0a85159e090814f02c915960a781008ac7143c0c94561807a03ac06d442b891610ac00144678912119a21fc489087d157e03c845988b2064a2aec2c5082111ee23d81fc8ab704541bc81408ab30ab42abc39d083515561fa82568a0b0a342824553806a07ea2a8c3e70495153e0ca845987de092a0bcc17908b201122a6c2850a8d15061428540888f111c022454b863a0d522a2c36b0a891526117824a8a8f089c18a447788ee07f21bbc1b906ee0cfa2a2c31d075a0ce22a1c33b07d609322a0c0e50a7d09fe13f853f804602aa29ec387069514ee039824c8a7301cc0ca44838446036a087c10f028111e6241843583fa10d423c453780460a24054453587ca0ce21b3c3e103da0f2c0eb836683df0e0c11381ee8a671004281452785b2149a298c073033114be0d281908a5b0a94061452b8752103a294c12d024a002a293c23b04b9149619381c9070a0d32291c12b03a20d32290c3290691147e043825a805700ac0e581fa88e7070c239848b08c510b6216847303f9147618084248a370c7419c4519891a10ba28bc401081d145611782648a270fbc126451187d2108a287c3e9082114360e483488a170f441ee447588ea07f2284c14f0341141e042850585da08e412c443b83fa10ec23d45038602108a280c14901f2052a27fc18b09fb062400544fb864e0d2227cc3c5069513de0e4834c89eb0eb41f144f3863a0dac19d44f184760962274c3f7065613a412d44ef875a0dd419f44ed878a105a275c2bf04f60942274c07f0015139e14c80f50169139602281fd088e123423a44e385da1062270c23904d50b96176841a85af0b9416b820489bf08e413344dd80fe08f412c44db85961042225c471008a10ec22544d9821a064226bc0ff0275135608a81908867000c022842f091a111a218c003086610c2269c00303fa10c4244847688b31114245845889a3067c0b444cf844a0b0c18a44cd8392095a265c3750975) (ReplayFast.packedGroup 6 0x1014158840c821f05dc08742cb85961672230c1c905da166a208c5270409099604280da8443171c110426384ca098c04b8460838b0bac0e2859a874f018420842c7864e14f215ac3a7058e0ad423b426b84820274135452f81e606c223ec5490716148c2ee44578392169c1a7444d8382113422b435987a604cc1ac413f821a04fa201c17509c90e9620183a50819014e233847c80a3014402985b888470efc21143f587ea0972157c11d0b19087615d82af048e087224bc3e5098d120e15d84968773120c20d42c7858e0ee420942b5880a0ad210ec4e70675074e10e81d28387070c1a54431800e12c208cc43100f604640cc443188620ed4084852e8acf17642b383fc8b4f040c0cc436f86de0dc4254454983920e2c27bc4f70bc2152200ec01d001500a601a80290b4d15161c385448b7b09cc2de42fb87120bea2c8c1250b210bee14982fa83970a5c0e54575870e15d217cc30b05f1075610e81d48a8b0c9c27c424f87d6093a220c0670823061c0c94025804a110411442b5856a104223fc1110a89074e00b81d282bf0bbc23f414d829a057a23fc3c308351106220847e88b7116c0d445e5837e0ed22f1c3c102a2059a089c2dd0225125e0de825088470ca41a544098792106a107c40905fe108a09cc20f02710be614382f9092d178604384e88b9f0ca42e74573847615ca0bec3c102a205f40b341d9896e076425945df80f6154a093c12b0bb90486093812100151776091800a84ef0c0413b85848bb7030c0d045d9865e07d60c483fc822f045c0fa410580f2153c12582330209075600b81d488c311840ee413984260cfa07cc36301f204e20fac1bf067507960fa81e483f700d40e4838b03f5175e17e84228a3f0ca41cd41658a3e05922eac2110855174e15f85948b230f141104275860209d20b2c10502c9147e0c3859082cb05940c8416183a2147a01bc3b3006e05822e8c1d10a0f04b41a744f9825213e2075c28f0a0d00c601880eb016d173e1de834e8b9b077c0f644c5821a15c20e7c1cf0409128e26282e70945168602e81b30b4116ae0d981f08b430ab412f45678316002a26ac23909a915960d9825e84af095c00d825889fb014c27e450980ba065226ac28d09991326156841a898f0de419c44af897e12d4256c2ed0941082618882090625124622881a888c310e4238435580c201bc21c416b82f600ea064c3af059a104a063c0c9018e0c420b2c50903310406086819881ef069c1aa40078202001c0bf80ef007612d2003c101000e11840a7803d02d603dc062817f0ace05a42e48165020605a41ce8155098e1324257837d0b9e032c1f684d5037e06540d48067000504062e684bf000e11840a7803d02d616842558491031205fc19784ad0202040c0b4839d0702033c15680ef01b601740ca84bb07da173a256c03d029e03e40bf8164895704dc2b2449182fe1734257800708c2053c0b584ad048603dc0b48165073a040c1ba80cf055a173c19f848907da083c0ca805d0026036c07880ed0956124415880610b5610aa2e7c16902ca0e7408183388b4300f42e6800708c2053c0b5817f02ca040c25e84bf0b4212ea0b5c12502d6171e1df85c68b9b001c23082ed0b97106c2e4c3c9078208122e3c3c7040917161d4833e8093035402480d88a1301d41da4461817e13fc284424d80e6154c126819480e301c423c406380c611822e1c17508d1170620482ff083e0f6418745bf88ea106c1e1820488ab067c22a45bd845e0c041314113817e035a082c113020a10c22b2c189065e04842b245bb817e0aaa15ec2bd0ad5146e1b8851a8a9705d42a54481864e120213ac2750a2916e60a881a08b6f072412d45b58782105a050c02f014202d20ddc1bb023a0cea07dc1a101f6054a060c0c1031600241018153034116ce1e2816c88930c0417f84488a4307241c585208b630b6417482048b5f0ef420b45ad873a0f72126c10b049907661b783d103b10d7e197813706bd16ae0db81bb09a516a61d6811b0851169e12d8259043207522d2c3b10a2d168e20082f08b430ea4214459f860a108a2cec3a9019d0b5e1d482d68b37021414b825e8b3309f40cb455d80f201ac24b4355880215720ecc1d906020d541f2841e8b2f15bc258459580f210ba2c4c115030e01840ca43b7876e0694252c11b06ea161a126c335094a08c412642b385660bfc1884585844e0c3a273c31f09cd15a61e883568a1f0b140d3806b0ac50ae615c8588881f069c0cc819100ca01d41f481850a1e10c420782b9059a1612231c2b305fe0c3a0dcc1b90ad108ae12b825903660174115833a885710ac23181c08b27069c28b455f857e157a26ac3ed09a9164603281928b1f06441f6833a8b1b042c21840cb822a0cfa05cc0b901950e9e20183a7081d162e1fa825a8b1310142084447888e01140cf83b500c2064a2c3c27d0321146e1d481150a3516161d284768b070de408a813e8a970dc42a545818742100c207457f87aa0f34272457d844e0dbc285454b87a60f821b4c36907a2152a1f3c36907cd15ee1138312813f09ac027809e8387070c1a4448b873e122a2bcc23904ad15de1e882f1084a101c234457385b20962235c409083d072e0e5851e870701ac2a041c3803a074a049c1c3087211aa046c22707060f82002c08d000a024a2b8c17708c9)) (q (ReplayFast.packedGroup 6 0x2c100823903e90ac60d3831080570ffc24c81e1071204dc015800a8537021416140b5885a121c1dd404f816a013c05b422987ee072c114427380f611e2132c42708320b9c16f8111091e16d42ae84b10346105c1ce83bd09360dd408d859884930bd4258423385be106a0b8c3e302e20f72094c38b0252052a118c3d1084a0dc41e88227044a0c041828237064611a42248358844705fc077803a843f04942584201865e002a0ffc1290961079e280813a838b0ac42e0840482bf0b0426d4131864a04c42b441418a0e12c2046c403011902ce1398248816305040f3850c814b0bfc235406f849208cc11884d2809702c402580b28063012425984b505da106425a821302be12d425881c5014a01bc24a81ab052e00c2052c4b1010a02920e2c1c9043e1184052415f896a071410984b109c6029410081ff035e057a024c0490969086e0bb84f481ff097415a825e809303fc16882e503d20bb410d80490535087e17684750821086e176821b0446087c12f826505690a6e0f484e305da0b4c12e825f047208f414d826501da011c0d5836485a707a417681d501de036a168c08501fe12c4052c0a5092903fe062842701fd0ad611c829a851715fc2cd830d07b9093e072845e83d70ffc0f540fb852a03ea122c39d06860d042b683dc823f019408f4215848a0fc20f5c28d03d5044e14a828b0726044a109c427094503260d380c882cb069c15c81650b0211da009c1910b1e161c0c281870026175209bc389026d07ae0f0830909bd077e19683fc829b04a40a685b2835b0cb41cd419f86da0f4417883e506ad05ce11e800a8233046415a415f840a0bbc1dc4137865e04dc1b14141852e133203bc077037e093c08b40158a5a0682009c0150026066208cc4410231044616a82e30409014e1ba83ad022205dc0a0833f07c600440f580528227078c1ae40338066051a07fc30b083103ee11d82d3099902fe0e484970821029605281a3001d02960aa805d00de102c12184a1095e138c0448081001611d40af8205047603ec0528597017e13f40d080ef01fe06b40d58113029b011c0a140a5832a0fa42eb85ba80df05542d384cb09760a1c052806f04d104261ff823909d1029608d84ba80df102c051805d048601ac25084af00de046c08484bb06aa057c23a847105ca08141ce85270ae606cc0e484b305360dfc113857d04c21732037c06b0942090c20584af00ba01bc2d484bb02be012623a8049040901be0358243081612bc02e815500de098418080a5096610dc25d84cb0b4e17642b2833e814b028c02e81e906fe089c2bd829b014a16ac12f406f80d61284121840b095e0184037805d096e08e4282825d096606cc1bf822703da07c40ef80a508da15342bd843b033e0a7c18282d108a608541098173029917660518271099612ec0aa85a704c20a6c0f4811b00de0ce41f583210602098a233c3b7097507060e0846708ed10de193852503920e142408497040a149c02e80fb820605540cc81950346060c07d820d817e128201cc437004d0036006820d0071169e25883ad097515b61e5835c8acf0afc2a744a986fe12a225cc42709711076213841c82b7089c1e8857d02b60f822a4c13f02ee04bc1b3408b818a022a153c2a707f90f4e1e9817307c114261c283270a1913a60f0856689730b8c20e44a385be1062091c29702450996076826486b30dc41ac449985261422004c0f300110c2e16f84a285ef0c2c17b42f386160bca14dc30b053508b6185822c86130c2c1844317862e12e2183c30709710b5616a84b885a70b4c25c40f581ea12e2145c28b09710a4614884b885c70b8c25c42e185c212e2173c2e709710b7e16f84b881e303c425c4427884e12e214ac2950971125e1de850c89030f0c240436387fe07841b143a782520b1a007c3a7050e123403580e5032602ac0cc83e9030a003c2cf8503013508a60e4829709d107ee08a840e83cf0ab424c412b8752125c206409f87fe078404f4053840e07040298228824707242a481fb024604ac0f3800b047201fc12d432b8656002a290c32707f914260f0826a80930b6402444ef823613ba252c3bd0a4111f614b847c88630eb425243df80ba149a0aec1150196131c0d983ed0a12149a09fc177027d055e0ae815707bd00260c0856c800f00240a780070bb50d8609b8360862310c425041fd860a07f41884567851a099a246c06b091912f60bb83de858f0b1c25e45458ace12f21afc35f09790d4e2a284bc84db09b425e41e586a6079207cc0f9097915d62ba84bc85f70bec25e44ab895612f218cc319097913ee27d84bc8903120425e44d189a212f2292c52509790d9e1b384bc826f04dc25e41e183c212f2197c32f09790d6e1ad84bc87ff0ffc25e4387870e12f21c4c38909790e161c284bc89af0d4c26b413b86a604ea1b0c36109790d8e1b184bc86bb0d7425e432d865a12f2193c3270979079e1a981e6871f0d4c1c7438d86a60e321c8c353072116961ba83e08aa701bc2a9452f8336060429740c985721604064816508ed118e0d285a4858703b40cd8035052602da13bc22708c609dc18082c30626038c2cd41fb852e07ea024c0bf0091052e01a819b0295166e2bf84248b1b05fc0d8453d82ea0232080c1a302010dee1bd858684b308e4147825889ef072414b84f6880b) (ReplayFast.packedGroup 6 0x3cc017430380720cda031c2bf0ba6123427580cd00c603840df810b01350bde07083030a290aee2ef84410322042c15784d309160aec0de854682bb0df40ae42eb84f601e42b3402f833600ba132c265093900ee08c803a854f09ec2af4093850e01cc29c80cd04b206140c382bb0125059e1cc83970631050e0b38142852b083406b40fd85aa03d407e428d85ce1062020c2eb008202ba100c02303cd020e01f8083015d07ae1e7853c800f0a5416180f1015e03541fd8007039700fc05d800a821302142b9826a813f08e40e581eb02120b141ff84ff04020a9a015c28d0056027a0a9c28d013d023e101820d018206840778153011e035206bc03d01ad096628981948443021412c40c38406030c11042f5873a0ec40ff834a829f0b6c2784007829e001c10681a0813f08e4084809f0ae60c22117c0bb044102ce11780b285e706640c8807b030a134a0a1c0410285031606282f28087031402140c3818a030a002c0c50009034606884a081af035c25040d381a6128206cc0d909410b9e17384a0807b00f4250403f807e1282041c0830941022604484a081df03bc250407d80fa1282040c0810941010602084a085d70bac25042ef85de128205ec0bd094102ee05d84a0812f045404b42ed870212f20a6c16d0299079e1bf81e683e3087c0f84037834600da10dc379043507ce10f81f28073004401c4289851214fa003c189000d04961478124858b0ffc24c42b1877a147a105c229058901d617482b080cb01d403284d2840f12140ca85430bca11da0d6c15103590556103820b067d012603580730092128206dc0f702aa1282057c0db0941011e02380ae81ab0354250404b813a012a16ec2dd09410b6e16d84a085cb028c1f94141839a050207ec30701f90b8613e853883c70d7c1b083ff03c50b4e2ca84b681db109c20c40a184720a342db406985f612da027c0ed094100be017804f0141015602a8069034106c60b681b0810b021425042d1806210c2162c1c908fa01fc11e8560826f0ffc09b4031834600c425042c385c21282141c27b00f2121201bc177021a00da078c0f1094109162bf851c843b06cc237824483e3053c08c814483cf089c14181f0825305b40944137826e1264005413386d60f9c11881330a160eac2bb4097832a032c2d0840c80bf025c02f80a681d30374074414983ce0522037c489067e150c19d83ab043a0c84037422382fa08120f9c1f3069504a609484b082ab088c258414d829a12c2018c155006101260aa8048858316cc25842b58b9212c2158c40909610a862e884b0800f001c258429b874e12c2148c575096109e625584b084e31634258405180a212c2135c5cb0961095e21184b0844316e4258421786a612c2090c121096107e62f184b083ef164425841f589f212c20f9c5c7096103060aa80c083cb0554225417f8a5212c201dc03b096100f601e84b082c7058c258404382aa010a0a8c151096105f61e084b082f70efc258403f807e12c20a7c14f096105b60bd84b082a705540a9416982d212c2020c041096105ae1e384b082cf0f24258414582ce12c20a1c16d096104b61e284b0823f04b4258411982fe12c207ec291062d03ae0d28118816305ac25840ad89da12c2048c28f0472137412b800a809b050c0a280350719005613c8287050609ec24a84b7096a12cc11c81cb03ea0a0c259827b096a09e425b8287092a0054253804d097e048c25d8091076e0b140d3840f074a158c20982b90216047408f409185361282026c015094e07d413d84b504f212dc11c828309660a1c24a827101d6128402685b1094a12ec1b5809109e6004c0d981a304b612c403f812102f902462538103023605f4258404d89aa15e425d81b306d60c742ab8336802b07d413d84b504f212dc14184b304e200540568578802b0a1c24a8279096e09ec25a82830966013404884bf016212ec08a80eb03ea08e413884a1015a096c02e807f032a040400581830962053c00a40b18452135424b85b0812307d413d84b504f212dc11c828309660a1c24a82710a3612ec11485b709ee02c402e810308e5013609e81f504f612d413c84b704720a0c2598287092a09c4026800b00fe0ad2026c1f5050612cc13d84b5050e12541388091015a162c2aa804d00ba12fc257810109620b0c2c884ba815b06cc0e484bb022a13ca026c58b0aaa0214156804d09410246048827b096a09e425b8239050612cc143849504e202b40f980fd09aa16dc156805d010a128408084b10b2212fc158856281fb04f41c781f4815b07d41b98283096609ec25a80ad0366072425d831d086502b613c84b704e209ec25a813d03ea08e414184b303f20ad413c84b7050e1254138827b096a07d409e8239010a02b41518217040a0bdc19883fd01fa173c1c740ad84f612d413c84b704e215e2048c1f5050612cc13d84b504f212dc143849504e207940fb8125001602442aa825f015a1382092c07f0b1609aa048c283096607dc0fa81e504f612d413c84b7050e125413882c10b16017404280ad09420244150810109620b0c25d812504410b0e09e8333071d0b0614184b303ea079409e827b096a09e425b8239050e125413884e1015a0ad62db838e83eb09ec25a8279096e08e414184b3050e12540e58287092a09e425b827b096a0a0c25983ff0932))) (q (q (ReplayFast.packedGroup 6 0x2037c34d000101ae1a1800080c70734000405f82d60002029c3c3000101361a3800080970d14000403983a20002015c349000100a61a58000804f0d3c000402386a2000200fc3290001004e0e3800080230724000400d87160002003c28f0095000e1998001804612d400080070976000c006837d022a103c00a84bf0912004c25b8239051e004411583d1085208c415685a50756170c1874013800e12ec001811506fa008c18082770026031c28881948023004425d8115000e08e414783ff013e08ac02984b3055a16c40eb8585044e05f40d681ed05fe0c141e581b70119003600080070976004400684a702da066c00f83e706d204bc0eb804d02060484279807f047a06cc2b0812503b1007e00380150022000c01384b304ee007c25b402783360a5c04b80f300fe048200fc01104f2066c11c83ff012200a42d8808709fa077a006c003000e03dc25f4001804612d424a805f0006001c25d806b00021504099801e8003000c00384cb050e039403580ab014e12ec01184cf004e0004006831d0605009e003800301ca0a1c26782b3044e15ec22f8305055a15fc2d6841a801b001c00180e5050e133c265806b0156029c20584bb0046000413480390216047428c802a8003001c00184cf056612ec008839d073e122c20d8435085a10fc156844f08860c540708027001a000405c405f800e000c02f80f70939017e00380030a1e12fa00fc007050e12ec00180e50566007c01184b3099e054c25b83010a3a017c18983cd09ce134c1ec81c1020e0cf2030c4ad0835000e01184b50976000c0378011095a01c40ae80750446106a001c023096a01c4001402b800e0a1c01184b300560c04104823504c5000e25d806300de0dd420580110006040c253816d00f5000e25d801104fa161c13483390aa606a40308321000501c603784ad0aad01be25f840100c6001c14384bb06ea0ea403881c502be167c145406380c601bc24a84ad0022013c04280af00ee0754293826a80ef12b414b810880df008c25a406785b60972031c4bb0022008c25a8495097e021402783a9019e0ab406a8083017606c2011c0670976001c13d807300c6004403784bb00ce129c0b6837500ee008c04c82e1020601ee0a181f9040a0b74077829480df01bc05440678976019c003827b057e01e42a881fd09060a0c2bf842080df12ec183800680cf02a4008807700ce01bc08184a702da07e40a1820505ba083424a804f01ad01be25d800704f60dd4242848300460044244854308ee11ec0df83b508a206a40cb406780de06340c780670976001c13d8375041e0abc15d848b063e101c10a851880df01ec033806e815312ec003827b06ea0454139806f030e019c0ca406f800e09ec25d8375041e1224011801100de06f423d849105e501de25f8023800e100416b84ba800f001c03b84bb00460ea4067837d0196091c24f409b884e0a3204cc2810976004412683ef0a7606fc19a80b70a61008e03b802301e2004405884a680ef008c00884bf05ce03c425f841d052a0ad2003c0070969008e0038023096901c62ce84ba804701c403b82650976008c04c807704ca12fc00880ed094e0b5417180cd02da081408181f8813312fc15680ec80ef01c425d809906fa026c03b801100f204542ca81b9032a0b4c0c183ed030a061c25f84b3067210e4213839d08e203f425c81db040a0da416280c28137026416482b709760df403c8115032a0fb40c28187022e0ce41cf84d2813301c400880f5094e12fc0cd8154812f05b40a54071859612ea036c3e905e1008e1ba806d050201c424f81150b120eac1cf824d019a061415b84d2800f00440038023011303d40e54023823612ec0fd8134800f001c08d84bb06fa100408a813d048604ac1d481fb0b8a146c24482ad0272131c0d982cf06360fb414f8195012e107c02e83cb07ea044a003c2650022008c04c8089000d02660f484bb0236162408a837d048601ac0ca83e907da0614263833b075610ac26083db0841008e25d811b022a0994008809901e20b0c17280ed098600f4232802300ba05d405580e90151026625d811b022a1624035819507da061404c82130985026608a837d08ca14dc14481bb02ea026406e809a83970b0c042803c8237046c2534089811202040d8c3110015055621381b08237046c09a403d807a02ba09ac13505be12fa09ac0ed097d046e20084bb0a56069c1d480cf055a004407885a304f2046c05781cb01a9046e25d84010a56069c034c0810112002a029c2a3004b0c24133401188ce004425d811b06ee0eb41bd8031097d004603484cb09760eb408d813502ee014c170821b02aa156c2778011004904d609a84bb05a212fa09ac0690976046c26583ad094e12fc09a82e104c904d6213852e80d301a425d847f02ee132c1d682ed04360f5411285830ab611742778011093e115409a8067089901a625984bb075a046c2148069040e00ae25384bf096a00ac25b420789760eb408d84cb0a6a140a034c4bb0236132c244806904f6081c24a40698976132c08d83ad09de06cc214820f088a11b40ee85bd00d2129a09bc19b05f60a4c09b801b01e5059e18c816707ad081e039848300e6081a154c2db055203520a5c38902950c1e08a82ea816f0ed422d4029851e00a405b40f3806a02de07980b6805f) (ReplayFast.packedGroup 6 0xbe41b68003000a157400684b5057e154412581fd07d608dc253400d85f21254006802f001e12340d18095024602340898013002e0fdc1fc8093018a0a9402d400385f200a425a8495005e07a40118003094d008e039812302260ab416e82ef019a094408181b30046009a014c2f9092a000401a802f06da0f4425a8073005201ec15680cd02ae116201ac00d005e0234089801305ba008a00cc019006300041e8851d096d00660178083014201742568011048616c400f8071013202ac00c803100a2022a019c06d032500be25f85a3000100b6006819b006a06040a4400380020dcc00140298182027c00080c1001a00a40058181005a04ec0a34029841a080c0068189030200cc0f281a0802704ac006805f0025008e00f82048007043c0868002802f018c08f80228003005c000801b884e106407a81108013109c05640018012000425f40098012006c00b84bf01e200ec023402588c612fa00dc4b501d612fa009c0130045005e01e804704f600bc1ce805300e2048c00b80a3040a010c14e804f004a12dc01c84b306fe089c1f18177094e066c00d402584f60c042de8275092600941bf82270af605c406e80e6804b14740ee83cd0879006e16e83ff026e08fc25980fd06fe089c014809f00fa009200bc03d005e048c03880530012011c24a820500e6010c16e820d011e060c27f8195020615bc058801b002e0362017c03d008e09ec024802f094e083c02084b70602124c20d82ad05ee0912020c27b0702083c00480cb07fe010425982270096040c175804f08360ab416e82ef0b0a153c10280a705fa0c1402e804d027e05dc09783e307c20d9c108857e809b0ffc0928241013a0132025c22707fe0e0413d80cb004e06cc2a4804a809b03f4137805906b603440b1813880970024065802703a60464083402f807a0124023840b092a01cc107802f096e1324217402f894e01cc1c08261005e12cc11384c503de080413f8453036a05c40f580b48093011c00480cb01c2035c06381030366012420d82ad043202cc0538137096d012613d849500e60962023c0090969010609b802e807b0024020803d097d010e0d182a6807b069401e4041801212d401fc0db097d00f615e84b48073032c05c8166805f0ffc06580b903c203e4061402580b2015c02380d2804312b41104009804a00fc1218213007200c400484a709b20fa428184b6801300941098039007e0084065812d01c201dc297802f00a601c420a822d007a010c004403d810a013c208803d010d00be06580e10042106c0158253005d00e6010828f0472024401c403f804a044c17482d9024602b4065811b004204d40b98039001601fc1028119035606bc0a8816900aa011a01cc0cb07fe1512014c0e1019600fa010c0250426009401080290092040c01c80410929012607d807101d200440818039040a0f7c1218031033100a624a8021016e009407780390196129c2598227040205dc0d980288083129c2b884b280530a140134021804a00e40108029092a040c12184b3006201240cc4029892a03a407082430196027c01880bf001e0202010c495004a02c407080cb00520e740d980b70072090c01884b300920dfc11381e7032605c401083e9030a167c2234039824608cc24a812301f6048425384b3070612b40894025897e00e40128463011200060d380c90002129a012c03901ee021402784630082009408f81b10176062c06a822f05b60812012c0f7009e0214020804b004a14cc25b4025810a0a3c0a780248097032c02582db0079000606580e10002145a012c239051e0ffc012825b06b6081403581ac809701bc0548086807300e425f403f81ae04cc037403d8476083415482aa8073118c25f8039020600f40d38593075e0e840c8819905720614032403d8072045408f81730256067401f803d009602f414c82c300d2097201fc115023e05cc033839d009a033c156825d010200fa01ec03902560454065802b007a007201cc06700ea02bc188803881df0e0425440af834e15ac1668165094d00e60338075015e00e4005803d810203bc16180f1007903be0ce8299017b03bc13840af80ce10040658027073a1034156803f047a020412e403f817a03c4034800b007e02ba05ec06901fd01d606580e100ee0474054839d017a002c2c98074817b03841eb81e280eb020408580e10152021c16d80bd01de0352033c0fb016e017c03a8115023e05cc0088205001603cc07b808100cd000617a800081270cac00040038006024a09ec141000104e61588000826b07c40004133843a0002096c20b000102860508000823f047c000412b83fe0002094c1290001049e1148000824b05fc0004123825a0002090c217000102b60568000823b0a6c000411b8542000205ac0030169045e0f98000822b087c000411384920002085c291000104260a68000820f0b0400040fd8a42000207dc509000103d62d7800081e703ec00040bf817e0002076c123000103a6240800081c30e1c00040d7858e0002065c3270001031e27d80008187134400040b9870a000205bc525000102c613680008157115c00040a984ae0002053c1c30001027e09380008133173c000409783ee0002048c161000102360fa8000810f073c000408389aa000203dc5bf000101de291800080eb05ec0004071877a)) (q (ReplayFast.packedGroup 4 0x15da006c0a302260ab4003800104f60db41e882270b0a0f8418a8305001a05e4073810500890036000816f033d000e0028003001a00041e880a506da12cc113857d02b60f841d983a308820564179400d8016044c156800504f6001c22f849501ca008a005c005004a00fa003c0030965001625a8001005e002c006800307220004001836f000a00040018123015a044c16c85b1003e02a408b802b003a09540ec81ab000d003625a80010336000c1e8836d001e00442598015044e029400640118002000c01081d8801f0004091816d0256051426b8108801b15f41e983b3074611a427280e30af5002e017800b0002000c2598495049e15642be400b805e12d4000800300c20e742be84b2800700040178003013600240d1800b00f200ca005c003001a12d2001c00300160004007836d00220016253800107a20012008c02d0001003e00080a3005e04a408984b5055a09ec00780790aa20bc2007c001055a129c118854b062a0c3c06f80e680170004017800300220a5c00780ed07a2029400580130202129a009c00106da004402e825f094e16c40988037072a0192005c127002200bc0918097027a002c0b9807f0ac1003e04284ad04bd000e017800300350036109802e800700c41308002800b08c40bb83e08007006400083d103d2) (ReplayFast.packedGroup 1 0x2000c231801b097d000e004802e80030004005800506da000c00680070002089c2be83d30766))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2419679 : (runProg 5 (evenMask 217) (s2419679,get4 s2419679 0) p2419679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h26 h27 h28 h32 h56 h58 h60 h64 h93 h94 h95 h96 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u91 := (R u96 (R u95 (R u93 Z1580 93) 95) 96)
  have u87 := (R u96 (R u95 (R u93 Z1581 93) 95) 96)
  have u79 := (R u96 (R u95 (R u93 Z1582 93) 95) 96)
  have u127 := (R u96 (R u95 (R u93 Z1583 93) 95) 96)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u63 := (R (R (R Z4049 u27 27) u91 91) u127 127)
  have u72 := (R (R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87) u103 103)
  have u8 := (R u72 Z334 72)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2419679 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1892 101),(R u63 (R u57 Z3106 57) 63),(R u1 Z5 1)⟩,⟨Z473,(R u60 Z2239 60),Z3743,Z473⟩,⟨Z859,(R u63 Z2388 63),Z859,Z859⟩,⟨(R u96 (R u72 Z1225 72) 96),(R u60 (R u56 Z2665 56) 60),(R u96 (R u72 Z1225 72) 96),(R u96 (R u72 Z1225 72) 96)⟩⟩,⟨⟨Z156,(R u101 Z1940 101),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),Z156⟩,⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R u101 Z2304 101),(R (R Z3963 u27 27) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z891,(R u57 Z2497 57),Z891,Z891⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R u56 Z2755 56),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩⟩,⟨⟨Z293,(R u121 Z2106 121),Z3359,Z293⟩,⟨(R u93 Z644 93),Z2343,Z4107,(R u93 Z644 93)⟩,⟨(R (R Z996 u28 28) u148 148),Z2573,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨(R Z1734 u33 33),Z2788,(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩,⟨⟨(R u26 Z443 26),Z2170,Z3613,(R u26 Z443 26)⟩,⟨(R u7 Z723 7),Z2368,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1102 u150 150),Z2643,(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨Z1799,(R (R (R u56 Z2884 56) u64 64) u184 184),Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1907 37),(R u63 (R u57 Z3117 57) 63),(R u65 Z31 65)⟩,⟨Z484,(R u60 Z2243 60),Z3854,Z484⟩,⟨(R u26 Z869 26),(R (R (R Z2432 u79 79) u103 103) u127 127),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2683,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨Z181,(R (R Z2033 u8 8) u39 39),(R (R (R Z3311 u120 120) u124 124) u127 127),Z181⟩,⟨(R (R Z570 u28 28) u140 140),(R u101 Z2317 101),Z3987,(R (R Z570 u28 28) u140 140)⟩,⟨Z903,(R u121 Z2519 121),Z903,Z903⟩,⟨(R (R Z1524 u29 29) u32 32),(R u56 Z2764 56),(R (R Z1524 u29 29) u32 32),(R (R Z1524 u29 29) u32 32)⟩⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R Z2138 u58 58) u170 170),Z3385,(R u72 (R u71 Z362 71) 72)⟩,⟨Z671,Z2347,Z4156,Z671⟩,⟨Z1021,(R Z2588 u122 122),Z1021,Z1021⟩,⟨Z1752,Z2799,Z1752,Z1752⟩⟩,⟨⟨Z451,Z2218,Z3639,Z451⟩,⟨(R (R Z782 u8 8) u32 32),Z2372,(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R Z1126 u94 94),(R u56 Z2648 56),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1818,(R u57 Z2925 57),Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1911 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z39 1)⟩,⟨(R Z491 u90 90),Z2256,Z3940,(R Z491 u90 90)⟩,⟨Z877,(R (R Z2458 u64 64) u176 176),Z877,Z877⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z2698 u120 120) u124 124),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u72 Z185 72),(R u57 Z2070 57),Z3321,(R u72 Z185 72)⟩,⟨Z595,Z2332,(R (R Z4000 u27 27) u91 91),Z595⟩,⟨Z921,(R u121 Z2532 121),Z921,Z921⟩,⟨(R u96 (R Z1658 u94 94) 96),(R u56 Z2768 56),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z2143 u58 58) u170 170),Z3469,(R u65 Z418 65)⟩,⟨(R Z699 u94 94),Z2354,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1058 93),(R Z2593 u122 122),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1758,(R u63 (R u56 Z2811 56) 63),Z1758,Z1758⟩⟩,⟨⟨Z455,Z2223,Z3651,Z455⟩,⟨(R u96 Z800 96),Z2376,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u7 Z1139 7),(R u56 Z2654 56),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1844 u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z1844 u164 164),(R Z1844 u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1936 101),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u65 Z69 65)⟩,⟨Z500,Z2267,Z3953,Z500⟩,⟨(R u26 Z881 26),Z2486,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u101 Z2732 101),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z270 u5 5) u8 8),(R u121 Z2093 121),Z3327,(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z625 u5 5) u29 29),Z2339,(R (R Z4043 u27 27) u91 91),(R (R Z625 u5 5) u29 29)⟩,⟨(R (R (R Z964 u67 67) u87 87) u91 91),(R (R Z2563 u58 58) u178 178),(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1726,Z2773,Z1726,Z1726⟩⟩,⟨⟨(R u65 Z430 65),(R Z2166 u122 122),Z3545,(R u65 Z430 65)⟩,⟨(R Z703 u94 94),Z2361,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1089,(R (R Z2619 u59 59) u179 179),Z1089,Z1089⟩,⟨Z1773,(R u56 Z2862 56),Z1773,Z1773⟩⟩,⟨⟨(R u26 Z459 26),(R u60 Z2229 60),Z3666,(R u26 Z459 26)⟩,⟨(R u65 Z840 65),Z2380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1203 u8 8) u32 32),(R u56 Z2660 56),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z1866,(R u121 Z2943 121),Z1866,Z1866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u101 Z1901 101),(R u57 Z3110 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z477,(R u60 Z2240 60),Z3746,Z477⟩,⟨Z864,Z2389,Z864,Z864⟩,⟨Z1235,(R u56 Z2666 56),Z1235,Z1235⟩⟩,⟨⟨Z161,(R u101 Z1941 101),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),Z161⟩,⟨Z546,(R u101 Z2307 101),Z3971,Z546⟩,⟨Z894,(R u57 Z2499 57),Z894,Z894⟩,⟨(R u26 Z1517 26),(R u56 Z2757 56),(R u26 Z1517 26),(R u26 Z1517 26)⟩⟩,⟨⟨(R Z298 u69 69),Z2117,Z3372,(R Z298 u69 69)⟩,⟨(R (R Z647 u69 69) u79 79),Z2344,Z4112,(R (R Z647 u69 69) u79 79)⟩,⟨Z1017,Z2579,Z1017,Z1017⟩,⟨(R Z1735 u33 33),Z2796,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z444,(R (R Z2191 u59 59) u171 171),Z3632,Z444⟩,⟨Z762,Z2369,Z762,Z762⟩,⟨Z1108,Z2644,Z1108,Z1108⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u37 Z1908 37),Z3158,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R Z487 u90 90),Z2250,Z3866,(R Z487 u90 90)⟩,⟨(R u26 Z873 26),Z2435,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2689,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨Z182,(R u72 Z2055 72),Z3317,Z182⟩,⟨(R (R Z572 u28 28) u140 140),(R Z2325 u125 125),Z3992,(R (R Z572 u28 28) u140 140)⟩,⟨Z906,(R u121 Z2523 121),Z906,Z906⟩,⟨(R u96 (R u95 Z1639 95) 96),(R u56 Z2765 56),(R u96 (R u95 Z1639 95) 96),(R u96 (R u95 Z1639 95) 96)⟩⟩,⟨⟨(R u72 (R u71 Z365 71) 72),(R (R Z2140 u58 58) u170 170),Z3390,(R u72 (R u71 Z365 71) 72)⟩,⟨(R Z674 u142 142),Z2348,(R Z674 u142 142),(R Z674 u142 142)⟩,⟨Z1022,(R Z2589 u122 122),Z1022,Z1022⟩,⟨Z1753,Z2806,Z1753,Z1753⟩⟩,⟨⟨(R u26 Z452 26),Z2220,Z3641,(R u26 Z452 26)⟩,⟨(R u72 Z795 72),Z2373,(R u72 Z795 72),(R u72 Z795 72)⟩,⟨(R Z1127 u94 94),(R u60 Z2649 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1831,(R u57 Z2926 57),Z1831,Z1831⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1913 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z44 1)⟩,⟨(R Z492 u90 90),Z2258,Z3941,(R Z492 u90 90)⟩,⟨(R u26 Z878 26),(R (R Z2460 u64 64) u176 176),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R Z2699 u120 120) u124 124),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u72 Z186 72),(R u57 Z2074 57),Z3322,(R u72 Z186 72)⟩,⟨Z596,Z2333,(R (R Z4038 u27 27) u91 91),Z596⟩,⟨Z924,Z2541,Z924,Z924⟩,⟨Z1712,(R u56 Z2769 56),Z1712,Z1712⟩⟩,⟨⟨(R u65 Z421 65),Z2154,Z3488,(R u65 Z421 65)⟩,⟨Z700,Z2356,Z700,Z700⟩,⟨(R (R Z1072 u69 69) u87 87),Z2594,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R Z1760 u97 97),(R u56 Z2813 56),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u26 Z456 26),Z2224,Z3661,(R u26 Z456 26)⟩,⟨(R u96 (R u72 Z801 72) 96),Z2377,(R u96 (R u72 Z801 72) 96),(R u96 (R u72 Z801 72) 96)⟩,⟨(R u56 Z1186 56),(R u60 Z2656 60),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1847,(R u121 Z2936 121),Z1847,Z1847⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1937 101),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u65 Z70 65)⟩,⟨(R (R Z519 u3 3) u27 27),(R Z2274 u124 124),Z3954,(R (R Z519 u3 3) u27 27)⟩,⟨(R u26 Z882 26),Z2488,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u96 Z1437 96),(R Z2748 u125 125),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩,⟨⟨(R u72 Z285 72),(R u121 Z2096 121),Z3328,(R u72 Z285 72)⟩,⟨(R u93 Z631 93),Z2340,(R (R Z4044 u27 27) u91 91),(R u93 Z631 93)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R Z2565 u58 58) u178 178),(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1728,Z2778,Z1728,Z1728⟩⟩,⟨⟨Z436,(R Z2167 u122 122),Z3601,Z436⟩,⟨(R Z704 u94 94),Z2362,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1091,Z2626,Z1091,Z1091⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2863 56),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u26 Z460 26),(R u60 Z2235 60),Z3670,(R u26 Z460 26)⟩,⟨(R u65 Z843 65),Z2381,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1219 96),(R u60 Z2661 60),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1868,(R u121 Z2944 121),Z1868,Z1868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3111 57),(R u65 Z21 65)⟩,⟨Z479,Z2241,Z3756,Z479⟩,⟨(R u26 Z866 26),(R u63 Z2392 63),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2676,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R (R Z163 u3 3) u8 8),(R u56 Z2025 56),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),(R (R Z163 u3 3) u8 8)⟩,⟨Z557,(R u101 Z2311 101),Z3974,Z557⟩,⟨Z897,(R u57 Z2503 57),Z897,Z897⟩,⟨(R u26 Z1518 26),Z2758,(R u26 Z1518 26),(R u26 Z1518 26)⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39),Z2126,Z3382,(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u39 39)⟩,⟨Z652,Z2345,Z4133,Z652⟩,⟨Z1018,Z2583,Z1018,Z1018⟩,⟨Z1749,Z2797,Z1749,Z1749⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z2193 u59 59) u171 171),Z3633,(R u26 Z446 26)⟩,⟨Z771,Z2370,Z771,Z771⟩,⟨(R Z1123 u94 94),Z2645,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2923 57),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u37 Z1909 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z36 1)⟩,⟨(R Z489 u90 90),Z2251,Z3868,(R Z489 u90 90)⟩,⟨(R u26 Z875 26),Z2437,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u26 Z1296 26),(R (R Z2694 u120 120) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨Z183,(R (R Z2058 u103 103) u120 120),Z3318,Z183⟩,⟨Z574,Z2329,Z3993,Z574⟩,⟨Z909,(R u121 Z2525 121),Z909,Z909⟩,⟨(R u96 (R u95 Z1641 95) 96),(R u56 Z2766 56),(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z2141 u58 58) u170 170),Z3424,(R u72 Z386 72)⟩,⟨Z687,Z2349,Z687,Z687⟩,⟨Z1024,(R Z2591 u122 122),Z1024,Z1024⟩,⟨Z1754,(R u63 (R u56 Z2808 56) 63),Z1754,Z1754⟩⟩,⟨⟨Z453,Z2221,Z3644,Z453⟩,⟨(R u96 Z796 96),Z2374,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R Z1128 u94 94),(R u60 (R u56 Z2652 56) 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1839 u164 164),(R u57 Z2927 57),(R Z1839 u164 164),(R Z1839 u164 164)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1914 37),Z3198,(R u1 Z45 1)⟩,⟨Z493,Z2260,(R (R Z3943 u27 27) u91 91),Z493⟩,⟨(R u26 Z879 26),(R (R Z2461 u64 64) u176 176),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2700,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z187,(R u57 Z2076 57),Z3324,Z187⟩,⟨Z597,Z2335,(R (R Z4041 u27 27) u91 91),Z597⟩,⟨(R (R Z943 u3 3) u27 27),Z2560,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨Z1723,Z2770,Z1723,Z1723⟩⟩,⟨⟨(R u65 Z424 65),Z2161,Z3500,(R u65 Z424 65)⟩,⟨(R Z701 u94 94),Z2358,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1076,(R (R Z2615 u59 59) u179 179),Z1076,Z1076⟩,⟨(R Z1761 u97 97),(R u63 (R u56 Z2815 56) 63),(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u26 Z457 26),(R u60 Z2226 60),Z3663,(R u26 Z457 26)⟩,⟨(R u96 Z803 96),Z2378,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u56 Z1189 56),(R u60 (R u56 Z2658 56) 60),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1854,(R u121 Z2937 121),Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1938 101),(R (R Z3210 u94 94) u122 122),(R u65 Z71 65)⟩,⟨Z523,Z2276,Z3958,Z523⟩,⟨(R u26 Z884 26),(R u57 Z2490 57),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z2753,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u72 Z287 72),(R u121 Z2100 121),Z3352,(R u72 Z287 72)⟩,⟨Z632,Z2341,(R (R Z4045 u27 27) u91 91),Z632⟩,⟨Z970,(R (R Z2566 u58 58) u178 178),Z970,Z970⟩,⟨Z1729,Z2784,Z1729,Z1729⟩⟩,⟨⟨Z440,(R Z2168 u122 122),Z3603,Z440⟩,⟨(R u7 Z710 7),Z2365,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1094,Z2641,Z1094,Z1094⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R u56 Z2880 56) u64 64) u184 184),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z467,(R u60 Z2237 60),Z3691,Z467⟩,⟨(R u65 Z845 65),Z2382,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u72 Z1220 72),(R u60 Z2662 60),(R u72 Z1220 72),(R u72 Z1220 72)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z1906 37),(R u63 (R u57 Z3116 57) 63),(R u65 Z22 65)⟩,⟨Z481,(R u60 Z2242 60),Z3810,Z481⟩,⟨Z868,Z2409,Z868,Z868⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2677,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R (R Z164 u3 3) u8 8),(R u56 Z2028 56),(R u96 Z3306 96),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R Z569 u28 28) u140 140),(R u101 Z2313 101),(R (R Z3982 u27 27) u91 91),(R (R Z569 u28 28) u140 140)⟩,⟨Z902,(R u121 Z2516 121),Z902,Z902⟩,⟨(R u26 Z1519 26),Z2762,(R u26 Z1519 26),(R u26 Z1519 26)⟩⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z2135,Z3384,(R u72 (R u71 Z361 71) 72)⟩,⟨Z664,Z2346,Z4138,Z664⟩,⟨Z1019,Z2586,Z1019,Z1019⟩,⟨Z1750,Z2798,Z1750,Z1750⟩⟩,⟨⟨(R u26 Z450 26),Z2217,Z3635,(R u26 Z450 26)⟩,⟨(R (R Z779 u8 8) u32 32),Z2371,(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨(R Z1124 u94 94),Z2646,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2924 57),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1910 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z38 1)⟩,⟨(R Z490 u90 90),Z2253,Z3939,(R Z490 u90 90)⟩,⟨Z876,(R (R Z2456 u64 64) u176 176),Z876,Z876⟩,⟨(R u26 Z1305 26),(R (R Z2695 u120 120) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩,⟨⟨(R u72 Z184 72),(R u57 Z2067 57),Z3319,(R u72 Z184 72)⟩,⟨Z593,Z2330,Z3997,Z593⟩,⟨Z917,(R u121 Z2529 121),Z917,Z917⟩,⟨(R u96 (R u95 Z1642 95) 96),(R u56 Z2767 56),(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z2142 u58 58) u170 170),Z3446,(R u65 Z415 65)⟩,⟨Z696,Z2351,Z696,Z696⟩,⟨(R u93 Z1054 93),(R Z2592 u122 122),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1755,(R u56 Z2810 56),Z1755,Z1755⟩⟩,⟨⟨(R u26 Z454 26),Z2222,Z3645,(R u26 Z454 26)⟩,⟨(R u96 (R u72 Z798 72) 96),Z2375,(R u96 (R u72 Z798 72) 96),(R u96 (R u72 Z798 72) 96)⟩,⟨(R u7 Z1135 7),(R u56 Z2653 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1843 u164 164),(R u57 Z2928 57),(R Z1843 u164 164),(R Z1843 u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1933 101),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u65 Z68 65)⟩,⟨Z497,Z2264,Z3951,Z497⟩,⟨Z880,Z2484,Z880,Z880⟩,⟨(R (R (R u26 Z1313 26) u58 58) u154 154),(R u101 Z2729 101),(R (R (R u26 Z1313 26) u58 58) u154 154),(R (R (R u26 Z1313 26) u58 58) u154 154)⟩⟩,⟨⟨Z267,(R u57 Z2080 57),Z3325,Z267⟩,⟨Z598,Z2336,(R (R Z4042 u27 27) u91 91),Z598⟩,⟨Z947,(R (R Z2562 u58 58) u178 178),Z947,Z947⟩,⟨Z1724,Z2771,Z1724,Z1724⟩⟩,⟨⟨(R u65 Z427 65),(R Z2164 u122 122),Z3505,(R u65 Z427 65)⟩,⟨(R Z702 u94 94),Z2359,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1087,(R (R Z2616 u59 59) u179 179),Z1087,Z1087⟩,⟨Z1765,(R (R (R (R Z2856 u87 87) u103 103) u120 120) u127 127),Z1765,Z1765⟩⟩,⟨⟨Z458,Z2228,Z3665,Z458⟩,⟨Z811,Z2379,Z811,Z811⟩,⟨(R u56 Z1195 56),(R u56 Z2659 56),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1860,(R u121 Z2942 121),Z1860,Z1860⟩⟩⟩,⟨⟨⟨Z155,(R u101 Z1939 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z155⟩,⟨(R (R (R Z540 u67 67) u79 79) u91 91),(R u37 Z2278 37),Z3960,(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨Z887,(R u57 Z2493 57),Z887,Z887⟩,⟨(R u95 (R u93 Z1487 93) 95),(R u56 Z2754 56),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩⟩,⟨⟨Z290,(R u121 Z2102 121),Z3353,Z290⟩,⟨(R u93 Z635 93),Z2342,(R (R Z4048 u27 27) u91 91),(R u93 Z635 93)⟩,⟨(R (R Z992 u28 28) u148 148),(R (R Z2567 u58 58) u178 178),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨Z1732,Z2786,Z1732,Z1732⟩⟩,⟨⟨Z441,(R Z2169 u122 122),Z3604,Z441⟩,⟨(R u7 Z714 7),Z2367,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1099 u150 150),Z2642,(R Z1099 u150 150),(R Z1099 u150 150)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R u56 Z2881 56) u64 64) u184 184),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z470,Z2238,Z3696,Z470⟩,⟨(R u65 Z849 65),(R u63 Z2385 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u72 Z1222 72) 96),(R u60 (R u56 Z2664 56) 60),(R u96 (R u72 Z1222 72) 96),(R u96 (R u72 Z1222 72) 96)⟩,⟨(R u101 Z1891 101),(R u121 Z3039 121),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2419679 ok2419679)
