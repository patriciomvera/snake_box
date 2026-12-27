import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2447921 : Store4 := (node (node (node (node (node (lf 286725) (lf 468396903785332744) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 2951695242168969035784) (lf 97318390276241) (lf 59930162520101) (lf 3326257)) (node (lf 119309428007061) (lf 4362469408) (lf 16040960235) (lf 125356540198966)) (node (lf 88521223381137) (lf 15906611405) (lf 4169459615997977296944) (lf 88521223381137))) (node (node (lf 10000375941) (lf 15771984035) (lf 139103053652125) (lf 2089087)) (node (lf 10134659219) (lf 1499315) (lf 9003074085041038983332) (lf 3277149)) (node (lf 51129505521685) (lf 125357748953220) (lf 62129722466349) (lf 138551887888456)) (node (lf 8338730055520019054755) (lf 123709085524113) (lf 974899) (lf 8338730055520019054755))) (node (node (lf 92918464454789) (lf 1450159) (lf 140202833862871) (lf 141303419248833)) (node (lf 85771907383428) (lf 12282388647) (lf 57731273498665) (lf 131951596797976)) (node (lf 10805829783) (lf 3837283095438648967176) (lf 139104396091597) (lf 126459138850916)) (node (lf 125905424130211) (lf 4353854988144777674774) (lf 2056419) (lf 125905424130211))) (node (node (lf 918820095555379332) (lf 35737416605713) (lf 8302034753247350751392) (lf 3244303)) (node (lf 118208171532435) (lf 12953510063) (lf 128108608659657) (lf 131952670539816)) (node (lf 53328528777233) (lf 1925325) (lf 13503521126143666995246) (lf 53328528777233)) (node (lf 10847144907794660253730) (lf 123709622509769) (lf 17114783975) (lf 10847144907794660253730)))) (node (node (node (lf 1335443) (lf 101716168335497) (lf 68725718605853) (lf 2072701)) (node (lf 10805715081) (lf 132503030833297) (lf 468429893160960036) (lf 3211591)) (node (lf 7969714099905612644488) (lf 1153027619828400288) (lf 9224444023324234498218) (lf 139650191573046)) (node (lf 123708011454621) (lf 1712209) (lf 132507192107217) (lf 123708011454621))) (node (node (lf 13221666949) (lf 95119232770189) (lf 1135028616763637916) (lf 69827176611934)) (node (lf 7748434236364146507923) (lf 1466515) (lf 4353927054535982596134) (lf 3309933)) (node (lf 720662262378037388) (lf 179226167279687) (lf 68726792233005) (lf 1884262)) (node (lf 3020202019) (lf 1080987069898653840) (lf 811059) (lf 3020202019))) (node (node (lf 92919001391241) (lf 16040452267) (lf 122610245099679) (lf 3187075)) (node (lf 30238650343447) (lf 106115288719529) (lf 7047274569) (lf 117658213859356)) (node (lf 14966579355) (lf 128106595147973) (lf 139104127590573) (lf 131956831289446)) (node (lf 125905424130181) (lf 9076798002144061571222) (lf 1728691) (lf 125905424130181))) (node (node (lf 148437157003280) (lf 62126769446953) (lf 1859683) (lf 3178773)) (node (lf 1253401) (lf 17114341535) (lf 128108608430249) (lf 109962706092076)) (node (lf 53330676293657) (lf 5436448837) (lf 140203907735783) (lf 53330676293657)) (node (lf 100617059377319) (lf 123159866687688) (lf 16577650871) (lf 100617059377319)))) (node (node (node (lf 2483101701) (lf 8560118009301034123428) (lf 12839366271999406604316) (lf 68727664902236)) (node (lf 14027071633) (lf 132504104607889) (lf 130307766132933) (lf 3195211)) (node (lf 7969822190145161560200) (lf 1459208065542299652) (lf 62129722712109) (lf 126456722931776)) (node (lf 123708011454609) (lf 53331750363153) (lf 141303419347121) (lf 123708011454609))) (node (node (lf 22541666164741) (lf 1062946280693907620) (lf 69825498701915) (lf 141304359002353)) (node (lf 1946361877) (lf 294932) (lf 9076870068535266394278) (lf 3309935)) (node (lf 990879889489035404) (lf 14362935495) (lf 139104396091627) (lf 125358687682646)) (node (lf 2751766533) (lf 1522266157846519826) (lf 2056437) (lf 2751766533))) (node (node (lf 756688309946753156) (lf 1450033) (lf 53332689952801) (lf 3285391)) (node (lf 10256632915856673923090) (lf 101717040758936) (lf 62129454227497) (lf 100066832859176)) (node (lf 1318945) (lf 8560262142083443769540) (lf 1957999) (lf 139654083887216)) (node (lf 1026915284316102788) (lf 1777753) (lf 1040503) (lf 1026915284316102788))) (node (node (lf 11678236816) (lf 91882494582086001678942224) (lf 13060772241828668530722) (lf 3244321)) (node (lf 396334361072549908) (lf 2089135) (lf 132506789159081) (lf 125355869110316)) (node (lf 87046201075363972919820312) (lf 7315497029) (lf 1144046262788341934) (lf 87046201075363972919820312)) (node (lf 127005875298467) (lf 1794139) (lf 8389615707) (lf 127005875298467)))) (node (node (node (lf 4630814725) (lf 8560118009301034107016) (lf 139103053766813) (lf 1153060609606975708)) (node (lf 1543675923) (lf 417827) (lf 9003074085041039229092) (lf 3342667)) (node (lf 14698143899) (lf 125907571875973) (lf 62129722662989) (lf 1638472)) (node (lf 15235063971) (lf 12396716465226405969936) (lf 9445818464107209818288) (lf 15235063971))) (node (node (lf 40134926082057) (lf 3288719399) (lf 69825364451415) (lf 141304358772929)) (node (lf 86321931657363) (lf 531454995955236886) (lf 9076870067985174806694) (lf 3219847)) (node (lf 2080595991) (lf 40136939708425) (lf 139104127639725) (lf 125359358771296)) (node (lf 6778363941) (lf 119861130453138) (lf 2056439) (lf 6778363941))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 436899747296051232) (lf 3227913)) (node (lf 118207768879251) (lf 1581239) (lf 7584161833) (lf 117659019165736)) (node (lf 53330676293663) (lf 8560262142083443753096) (lf 62129856897071) (lf 53330676293663)) (node (lf 56628003282983) (lf 5973401673) (lf 8523800663) (lf 56628003282983))) (node (node (lf 5435957257) (lf 106114751783081) (lf 15772475619) (lf 3309863)) (node (lf 119307817394327) (lf 1581121) (lf 1080992019110232232) (lf 105565330604086)) (node (lf 123705863954589) (lf 15906513101) (lf 62129856946225) (lf 123705863954589)) (node (lf 1035927981531652258) (lf 14832853203) (lf 16980599019) (lf 1035927981531652258))))) (node (node (node (node (lf 141839281831940) (lf 468400752277372936) (lf 1810525) (lf 2089211)) (node (lf 9731940489) (lf 132503030833321) (lf 59930162274341) (lf 3350935)) (node (lf 119309428072601) (lf 12953526449) (lf 15906726115) (lf 126456051843126)) (node (lf 106113677893785) (lf 14832738445) (lf 508967238012370992) (lf 106113677893785))) (node (node (lf 11074117765) (lf 1053937981860438178) (lf 1135030266232520908) (lf 69827243663455)) (node (lf 10403094675) (lf 12282388643) (lf 1892455) (lf 3342685)) (node (lf 121506840682651) (lf 125358017388676) (lf 68726792429645) (lf 1753174)) (node (lf 1351717) (lf 132505178546321) (lf 1007715) (lf 1351717))) (node (node (lf 92919001325701) (lf 16040468655) (lf 123710025162911) (lf 1157564759124345056)) (node (lf 85772108734596) (lf 12282290327) (lf 7584161895) (lf 138548666662936)) (node (lf 1319071) (lf 3837319124235667931144) (lf 139104396091565) (lf 131956697071716)) (node (lf 125905692565667) (lf 122609976533143) (lf 2056403) (lf 125905692565667))) (node (node (lf 918828891648401540) (lf 62126769446957) (lf 9445746397716005126304) (lf 3260687)) (node (lf 118209782145171) (lf 12953510047) (lf 128108608659625) (lf 138549740404776)) (node (lf 53330676293661) (lf 1925339) (lf 132507192090855) (lf 53330676293661)) (node (lf 10847144912193109418018) (lf 123709622509721) (lf 17114783959) (lf 10847144912193109418018)))) (node (node (node (lf 10872832132) (lf 101716705222821) (lf 68725987057741) (lf 68727664902236)) (node (lf 11879456905) (lf 106114751733905) (lf 486445941139210276) (lf 3227975)) (node (lf 7969822190145161576596) (lf 1613893) (lf 1941613) (lf 1572928)) (node (lf 106113677861009) (lf 62128917192781) (lf 132507192107185) (lf 106113677861009))) (node (node (lf 13221798021) (lf 130304007577765) (lf 1135030266232406172) (lf 69827176546398)) (node (lf 1220629) (lf 409636) (lf 4353900032388126785574) (lf 3211631)) (node (lf 990879889489084564) (lf 179227241021511) (lf 110016382146554406048989228) (lf 1966192)) (node (lf 6778298403) (lf 6107619411) (lf 679987) (lf 6778298403))) (node (node (lf 110511187435657) (lf 1433767) (lf 1144037465621479582) (lf 3195139)) (node (lf 47832447000599) (lf 106115288719513) (lf 7047274537) (lf 123155772080156)) (node (lf 1302679) (lf 128107132035271) (lf 130307497500845) (lf 138553901154406)) (node (lf 125905692565637) (lf 9076770979996205891734) (lf 9224480056518695862450) (lf 125905692565637))) (node (node (lf 1302673) (lf 62125695639569) (lf 6913040483) (lf 3211543)) (node (lf 18143619768341) (lf 1499311) (lf 132506789388489) (lf 1409068)) (node (lf 53330676293649) (lf 6241787981) (lf 132507192058031) (lf 53330676293649)) (node (lf 127005338443943) (lf 123159866687640) (lf 2056315) (lf 127005338443943)))) (node (node (node (lf 4630585349) (lf 8560081976655523119240) (lf 12839492372788972978204) (lf 8389492828)) (node (lf 14027202705) (lf 8855301943827497287824) (lf 134706081079493) (lf 3244363)) (node (lf 10671595675) (lf 1459221259950268420) (lf 68726792478821) (lf 131954281152576)) (node (lf 2617548835) (lf 62127843385361) (lf 132507057660081) (lf 2617548835))) (node (node (lf 40134925950981) (lf 1062946280693907596) (lf 69825498701911) (lf 141304359002305)) (node (lf 1677893637) (lf 1499191) (lf 8781695141208057757862) (lf 3342703)) (node (lf 1302559) (lf 15436677319) (lf 132507057873069) (lf 126458199326806)) (node (lf 6778331173) (lf 14698602707) (lf 2007267) (lf 6778331173))) (node (node (lf 9887797121271134789636) (lf 26941189365801) (lf 436900847076180048) (lf 3326211)) (node (lf 10256777031044749778962) (lf 1400987) (lf 7047258185) (lf 105564391079976)) (node (lf 35736342749213) (lf 8560226109437932765320) (lf 62129856929895) (lf 139654889193596)) (node (lf 1368103) (lf 53332287348809) (lf 974951) (lf 1368103))) (node (node (lf 1187857) (lf 97318524526761) (lf 15504023779) (lf 3277089)) (node (lf 396334361072533512) (lf 2089119) (lf 1080992019110461640) (lf 131952938975276)) (node (lf 87046201075363972919820304) (lf 7315628109) (lf 1144045712696983726) (lf 87046201075363972919820304)) (node (lf 819750800968704162) (lf 6376104027) (lf 8523833451) (lf 819750800968704162)))) (node (node (node (lf 10000343173) (lf 11745468587) (lf 139103322218701) (lf 1153060609606910172)) (node (lf 3422724115) (lf 417811) (lf 8707908163813707907236) (lf 3178833)) (node (lf 14698111123) (lf 125907840311429) (lf 62129722662957) (lf 117661166649416)) (node (lf 11476983971) (lf 132505178579145) (lf 9445818464106941382832) (lf 11476983971))) (node (node (lf 9740061028098951421956) (lf 7449485359) (lf 69825364418591) (lf 141304224686305)) (node (lf 86321931657349) (lf 64874877337622) (lf 1908841) (lf 100065759117336)) (node (lf 6375596059) (lf 44535120453641) (lf 139104396091621) (lf 126458870415456)) (node (lf 6778298373) (lf 1761367) (lf 2023651) (lf 6778298373))) (node (node (lf 112710479126669) (lf 62126769446959) (lf 123710025212113) (lf 3244301)) (node (lf 100615985504407) (lf 1581231) (lf 62129453998121) (lf 123156577386536)) (node (lf 35736342732825) (lf 745549) (lf 69826572574767) (lf 35736342732825)) (node (lf 56628540153895) (lf 6510288969) (lf 8523800631) (lf 56628540153895))) (node (node (lf 3288604689) (lf 132503030849705) (lf 15504007331) (lf 3178801)) (node (lf 119307280507017) (lf 532528) (lf 1080992018976014504) (lf 109963377180726)) (node (lf 106113677910169) (lf 14832738501) (lf 62129856716849) (lf 106113677910169)) (node (lf 1384489) (lf 14832853147) (lf 16980599003) (lf 1384489))))) (node (node (node (node (lf 1204357) (lf 468400752277356552) (lf 68725987057755) (lf 2056427)) (node (lf 10805715085) (lf 106114751766673) (lf 486445941139456068) (lf 3178821)) (node (lf 119309428007049) (lf 12953526433) (lf 15906726059) (lf 131953610063926)) (node (lf 106113677893777) (lf 15906480269) (lf 508966138500743216) (lf 106113677893777))) (node (node (lf 13221601413) (lf 1417261) (lf 1008927827197264028) (lf 572024230805094494)) (node (lf 12013707411) (lf 12282388627) (lf 61029808136231) (lf 3318163)) (node (lf 86322065875085) (lf 1630279) (lf 68726792429613) (lf 1835104)) (node (lf 2751766563) (lf 132506252353681) (lf 1007699) (lf 2751766563))) (node (node (lf 110511187370117) (lf 11745452199) (lf 140202833862815) (lf 1157564758318907584)) (node (lf 1237015) (lf 16577388695) (lf 62129454243913) (lf 109961632350236)) (node (lf 10671579287) (lf 3837319128084159971336) (lf 132507057627309) (lf 138553766936676)) (node (lf 95119098552453) (lf 9076798002144061571270) (lf 1859795) (lf 95119098552453))) (node (node (lf 918828892453707908) (lf 62125695672337) (lf 9445746397715736690848) (lf 3293455)) (node (lf 819742003801809042) (lf 17114341559) (lf 132506789404873) (lf 139649252048936)) (node (lf 35736342700049) (lf 15705260236) (lf 140203907735787) (lf 35736342700049)) (node (lf 100616656707747) (lf 119311441666201) (lf 16577781975) (lf 100616656707747)))) (node (node (node (lf 1089541) (lf 97318121808009) (lf 68725987057693) (lf 8389607532)) (node (lf 14026940553) (lf 132504104607913) (lf 130307497681093) (lf 3342663)) (node (lf 7969822186296669536392) (lf 55530505183301) (lf 62129722712165) (lf 123158187999296)) (node (lf 123705863905425) (lf 53331750395921) (lf 141303419363561) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 130303739076749) (lf 1826911) (lf 69826908110942)) (node (lf 1677893651) (lf 409620) (lf 131407143297191) (lf 3244399)) (node (lf 990879889489084556) (lf 179227241136199) (lf 110016824868412175078228012) (lf 2064508)) (node (lf 3020234789) (lf 5839151123) (lf 549504032302579762) (lf 3020234789))) (node (node (lf 110512261177481) (lf 16040452263) (lf 1843297) (lf 3227907)) (node (lf 47832446984211) (lf 101717107875993) (lf 57731273269289) (lf 126454307012636)) (node (lf 14966579351) (lf 128106595147913) (lf 139104127393965) (lf 139653412798566)) (node (lf 1026915284316102818) (lf 9076798002144061472918) (lf 16980549861) (lf 1026915284316102818))) (node (node (lf 1433745) (lf 62126769446929) (lf 7181475939) (lf 3277079)) (node (lf 13745439023113) (lf 1499295) (lf 132506789388457) (lf 117659287601196)) (node (lf 87045020344130017658339344) (lf 7315529805) (lf 140203773485287) (lf 87045020344130017658339344)) (node (lf 127005875314855) (lf 119311374549144) (lf 8523849851) (lf 127005875314855)))) (node (node (node (lf 2483200005) (lf 8560118005452542083208) (lf 139103322218715) (lf 9445872513900345131228)) (node (lf 7674638256168252833928) (lf 1466419) (lf 134706081079461) (lf 3260747)) (node (lf 10537361555) (lf 125907840344261) (lf 68726792478765) (lf 138551351017536)) (node (lf 11208532131) (lf 62128917192721) (lf 9445818464107210014928) (lf 11208532131))) (node (node (lf 22541666230281) (lf 1062944631225090188) (lf 53332690001951) (lf 141304358904033)) (node (lf 1946329093) (lf 64874877435942) (lf 9076843046387410583718) (lf 3252619)) (node (lf 2214846487) (lf 15436792007) (lf 139104127639781) (lf 131955757547606)) (node (lf 55528088969221) (lf 14430134419) (lf 2007251) (lf 55528088969221))) (node (node (lf 86321394720901) (lf 35737416622125) (lf 436900847076180000) (lf 3350935)) (node (lf 10256777044239291965458) (lf 2056347) (lf 7047258153) (lf 109962437656616)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 69826572574827) (lf 35736342749209)) (node (lf 30239321546787) (lf 6510288983) (lf 974903) (lf 30239321546787))) (node (node (lf 2214731785) (lf 106114751783085) (lf 15772459235) (lf 3178789)) (node (lf 84122774184073) (lf 17114259631) (lf 1080992019110461608) (lf 138550008840236)) (node (lf 88521357631641) (lf 14027432133) (lf 1974385) (lf 88521357631641)) (node (lf 1035923583082487970) (lf 6241869907) (lf 8523833435) (lf 1035923583082487970)))) (node (node (node (lf 11074084997) (lf 11611234467) (lf 123709890863261) (lf 1139548161054703836)) (node (lf 5570207763) (lf 3691405347) (lf 9003056068993060733092) (lf 3244369)) (node (lf 981871590655615122) (lf 125358017413317) (lf 68727060930637) (lf 125357748158536)) (node (lf 12013854883) (lf 132506252353741) (lf 9445818463007429755056) (lf 12013854883))) (node (node (lf 9740205143287027277828) (lf 7449468967) (lf 123710025195735) (lf 141304224686273)) (node (lf 85772108734610) (lf 12416639143) (lf 62129454243941) (lf 1245208)) (node (lf 6375596055) (lf 44535120437257) (lf 132507057823949) (lf 131956428636256)) (node (lf 88255274378863047984037892) (lf 4353854988144777773126) (lf 2023635) (lf 88255274378863047984037892))) (node (node (lf 95118293049477) (lf 35737416605737) (lf 123709890961617) (lf 3162383)) (node (lf 118208171548823) (lf 1581215) (lf 7047028777) (lf 125355600674856)) (node (lf 53328528777241) (lf 181426532859980) (lf 69826438324327) (lf 53328528777241)) (node (lf 56628540137507) (lf 53332287234073) (lf 7986798647) (lf 56628540137507))) (node (node (lf 5436088337) (lf 132504104607919) (lf 15772442787) (lf 3244337)) (node (lf 101715094446217) (lf 532512) (lf 1925227) (lf 1490998)) (node (lf 123705863954585) (lf 15906480325) (lf 508967238281003088) (lf 123705863954585)) (node (lf 26940786663461) (lf 14967070931) (lf 2072827) (lf 26940786663461))))) (node (node (node (node (lf 1335429) (lf 92919941079177) (lf 53332555816989) (lf 2056411)) (node (lf 14026940557) (lf 132504104607917) (lf 486445941139456036) (lf 3227973)) (node (lf 6789122479188201341064) (lf 17248559289) (lf 16040943787) (lf 138550679928886)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 132507192107241) (lf 123705863938193))) (node (node (lf 11074183301) (lf 59926672416805) (lf 1135030266232520860) (lf 69827176611950)) (node (lf 10403111059) (lf 1466531) (lf 4353927054535982596166) (lf 3228003)) (node (lf 121506572230805) (lf 56630687899719) (lf 59930162339885) (lf 1867876)) (node (lf 55528088969251) (lf 1008921229187940496) (lf 1007667) (lf 55528088969251))) (node (node (lf 110512261111941) (lf 1433771) (lf 140202699612375) (lf 3162371)) (node (lf 30238247673875) (lf 9076626847213796245654) (lf 62129454243881) (lf 1277980)) (node (lf 1302683) (lf 3837319128084159954952) (lf 139104127590605) (lf 139653278580836)) (node (lf 125905692598437) (lf 8191327264458147414166) (lf 1859763) (lf 125905692598437))) (node (node (lf 253969) (lf 35737416572945) (lf 9445746396616225063072) (lf 3326223)) (node (lf 963870386419859607) (lf 17114341551) (lf 132506789404841) (lf 105564659515436)) (node (lf 53328528744465) (lf 1679437) (lf 132507192090799) (lf 53328528744465)) (node (lf 127004935774371) (lf 123709622395033) (lf 16577781943) (lf 127004935774371)))) (node (node (node (lf 1409359877) (lf 6789194545579406164104) (lf 68725718491165) (lf 8389607516)) (node (lf 11879587985) (lf 132503030800529) (lf 134706081112293) (lf 3162443)) (node (lf 7969822190145161576584) (lf 55530236715013) (lf 68727060930667) (lf 125357211287616)) (node (lf 123708011454617) (lf 62128917192777) (lf 141303419347153) (lf 123708011454617))) (node (node (lf 1122313) (lf 792728653582860428) (lf 53332690034775) (lf 9445881521099734106334)) (node (lf 1946329107) (lf 3355738132) (lf 9076870068535266394310) (lf 3285391)) (node (lf 990878240020267148) (lf 127008023060679) (lf 132507057873125) (lf 2080894)) (node (lf 55528357437477) (lf 6107586579) (lf 2023669) (lf 55528357437477))) (node (node (lf 110512261243017) (lf 1958063) (lf 53332690051105) (lf 3252619)) (node (lf 47832447049751) (lf 106115288604825) (lf 7584161893) (lf 139648446742556)) (node (lf 1826975) (lf 119310502109321) (lf 9298240007368015970476) (lf 138554572243056)) (node (lf 1026913085091496068) (lf 9076798001593970114710) (lf 16913440996) (lf 1026913085091496068))) (node (node (lf 1433759) (lf 91880723694654925561987088) (lf 6778806307) (lf 3178785)) (node (lf 18143619751945) (lf 2089143) (lf 128108474212521) (lf 123156845821996)) (node (lf 87046200935750735069642768) (lf 6241755205) (lf 1144046262788374702) (lf 87046200935750735069642768)) (node (lf 127005338427555) (lf 123159866572952) (lf 8389615723) (lf 127005338427555)))) (node (node (node (lf 4630683653) (lf 8560118009301034123400) (lf 123709890977949) (lf 1153060609606975724)) (node (lf 1204243) (lf 450611) (lf 9003074085041039229124) (lf 3293515)) (node (lf 14698127515) (lf 112713432342661) (lf 68727060930661) (lf 139650862661696)) (node (lf 11476967587) (lf 12396644407632368042000) (lf 9445818464107210014896) (lf 11476967587))) (node (node (lf 40134926016521) (lf 1062946280693858444) (lf 69825498701855) (lf 141304358904001)) (node (lf 10182728842672787832836) (lf 64874877435926) (lf 9076870068535266164902) (lf 3187075)) (node (lf 6375612447) (lf 1646665) (lf 130307900350637) (lf 138552827412566)) (node (lf 3020201989) (lf 14698569875) (lf 2007219) (lf 3020201989))) (node (node (lf 95117487743109) (lf 62125695688749) (lf 436900846807679008) (lf 3178761)) (node (lf 100615582834835) (lf 137450900242586) (lf 7584161865) (lf 1376296)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 69826572574823) (lf 53328528793625)) (node (lf 30239724216359) (lf 53332287348761) (lf 8523800679) (lf 30239724216359))) (node (node (lf 3288473609) (lf 132503030849709) (lf 15369789603) (lf 3211559)) (node (lf 119307280507029) (lf 1144019870683611294) (lf 1049465172316979368) (lf 139649520484396)) (node (lf 106113677910173) (lf 14832771277) (lf 62129856946257) (lf 106113677910173)) (node (lf 1035927981531660455) (lf 14967087323) (lf 17114833147) (lf 1035927981531660455)))) (node (node (node (lf 13221568645) (lf 15772000427) (lf 139103322218653) (lf 1153060609204256988)) (node (lf 3422740499) (lf 3691405331) (lf 9003074083391570215076) (lf 3277139)) (node (lf 1286173) (lf 112163609419908) (lf 68727060930605) (lf 126457259802696)) (node (lf 15235080355) (lf 132506252353737) (lf 1007735) (lf 15235080355))) (node (node (lf 84122371432581) (lf 11879702695) (lf 140202833862875) (lf 141304224555201)) (node (lf 83572884127876) (lf 12416639127) (lf 7047274597) (lf 117657945423896)) (node (lf 423355959239458838) (lf 3837319128084159971396) (lf 132507057823917) (lf 139653010145376)) (node (lf 95119098552483) (lf 4353854988144777773078) (lf 2023603) (lf 95119098552483))) (node (node (lf 112711552966797) (lf 62125695672361) (lf 123709890896033) (lf 3211535)) (node (lf 118209782161559) (lf 2089153) (lf 132506789404901) (lf 126455112319016)) (node (lf 35736342732817) (lf 1794253) (lf 69826438291503) (lf 35736342732817)) (node (lf 56628540203047) (lf 6510288921) (lf 7986667575) (lf 56628540203047))) (node (node (lf 5436219409) (lf 106114751766697) (lf 1876069) (lf 3260721)) (node (lf 119307280490633) (lf 4362469408) (lf 7449976939) (lf 117659958689846)) (node (lf 123708011454623) (lf 13758931085) (lf 508967238281003056) (lf 123708011454623)) (node (lf 468400752277372964) (lf 14967070875) (lf 17114816747) (lf 468400752277372964))))))
set_option maxRecDepth 524288 in
private def p2447921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150c30d4889886210dc3c748878072136c10246b180d21ac42b0488587161e3a441c42d064a0f1a3f9c25d05f50f7601c83dd0fe522062a68364901b075c0ea80c68ccf199c196456d8ada11e428447c58742025235cc60708011ade1e383c90bca0cca35ac29905361932353c04101291a66142879a876310c421986990ca20ec4329846f0b591a96309860d0812103c2f786928b770a9c16b44b3896616ec25b469f8236002a33ac21f06c901860128060837b191c32686750d26148c0de46978a660d92341c3db10191a06341868086bb1a941ae40698d4a01a2238c6b508e11a2e35a868a8ccb1ae43e2464b8d72192a32ec6b70cb911c6353847087631a7c1d8435d8d2e0d72034c66500d1197632e80688cc3198403444358bbe10d23bac4c10ee91d6e2ee875a906f13c441b449b89c6126a3fac5390fe921fe25f87da9073139c41c47eb824e1faa411c55708d612a23ecc5e5065e12ba336c32f1045198e336866300d1000e00187d90cd5192e325800290fb155c313487b83b608023ccc4d509b21d0a047c08f0f311e0e2d484868d5f121c355c5a9055d09de144827700e11a4602587828cff0d742b086910d721aaa339c67f0d5e19ca43cc381070608ca43bc1a3045d21d606f83c690e7013c088466f83661d0a308c53f094106760ce85ca88770b441844439887610e43c745bd8b7a01a20b6c06902da16f632e86b70cdd0f363088232878f0f1c2de83cc90e3074c15a46638d5e198a378c1b30de121be14b877e90db01743da478387461e0a435c059025121a627285690b35219e0d987da8853047c2144865859e0c22431c2970ef921860d1882090bf145c309485d8a16100c309449b838e11cc24d485b8aa2189a42cc3f907ee0f1242bc37b06ee0d4242ac2e305c201c2429c1b9035a1b7238fc71f09ba132436f471f8e3e1b52428c1ad104109e61458278909f037c087484d80920252425c5af0c5d128625085b3093521261c7858488570a2c184442788560d7c21348478a3e184a422c5ed0c1d210e3e782ac9083031421683c8907f17340e48498907b06fc10e822e907708740d048398b5e16cc0f5856b096120de147804d042d10be1d5842f077920d62f686289067016441947d38f9a1f4c419c1810261191e35b864700051a1e35a8686906308e42bf482f8b4e0ab232cc6b50cb120b6095812907f20e0c211482b87960f341d9844a9053103430746998d320d72413c1b309a2081215cc29705710e461c883448f2f0b1c1258796904b02c40794823809e0d52410c2970555031e06480c70c9d207e0d9876c903b032c2ef82b6903706143cd4275850a09d4038467b84de19ec034480787ba201a32fc65f00d1206623584a6902f097418048158732204e034869b0d6e19723fdc54d0ff520460b18300901f137c24c480d871e1162405c0e3058d1a4e349835c82b7056c17e480981be0f2a403c15d007203ca402c0ab03460aba401c4e30931200605581308fff0a342ce47fd89e2167234ac6a10ca30d7432886948ff7017c11b47f9863212723fbc5a3090d1fd610f82348fe7136c1c783448fe3037c16347ef88e6179419784e109691dfe2ee877e8fdb121c2d1860c8f7713040ed81fe8c5b076c266820083a318b430b837b0f7507360e6800703a11fae05183fb023919a628b860c816f000c05b86470d6e19a23f4c5310b291f9e2b18479095d1f9621e83b307891f8e0a882fc8fc30a5c15b4781852e1e023efc27b00e11a3e2f6860a84fb0a4413e80708c931924347835c8fbb155c219862a8fb711ac24347d98d72192a3ebc33509d20cc23eac5ed0c191ee6280824f0add18b630d86190a6215043dc414982920ffc2254343868601e419f462b8c5a167c31545a18b42169c31447d380b21f323e8c72b0c3f18ec392461b8c3616c430f47cf8b4e183a3e6c2eb05da01c23e5c24b042d1f262ab857c8f8f0cbc1e747c58d220d723bcc2f10ef11f0e10e82d68f83155c2c1479b85b61e6a3dfc4330c511ece16b81430f651ef613980708f7717e43dcc5fb06c91ede10b819504311ed615482a700151ece12380708f63070410a47af8a921262141c2830a8616723d6c37d06f618523d5c5f70c291ea61f387248f4f17b4292860c8f4b050c18447a383ca0a8c16347a18eda1bf23cfc5d50f3b0a5c15a479b85ba01c23ccc2410f2f050c038427984f201c23cac5430c2d1bce1ab835506ea0c8a373c6e704fe0a0c38946e78dce0a3437947938b9a152430b479188d612fc24445538ab2154c3c7c06906ba197c35c86908f1b10cc22a478b8a7e0a2411b80870b391c7e265871e8f13016411b46678d1a195603486550ccd1e1e0d182aa8f0b06b4155478380b202523c0c1b90555184628586108eff076c15a475f8bba1d7a3bec1b305551dee0b482fc8ef30bcc038477782c60bf21dbc3b70b951dd623581af090d193e00180690c961ae432f464d8006193c326477387660f3a3b8c25104251dbe14b82ac8edb0a5c157476b80060d7432686b50d251da612882fa8ca7000c32a86528ecf01a4138867b8cba1adc33d476585a608ca3b1c18702f201c23b0c4e703da085a3afc1db095216a415a475d883210841b2475b83be15642544435819e10d43acc3bf0b560ada38dc3d507b61c6a3abc72507aa1c8a3aac26305f5) (ReplayFast.packedGroup 6 0x18140a387cd05ee251c127822d0a11131e2a58364898309044d144bd897a13043a084c70e85130626084d10e9112f636e86e1097a1b7a4d1c69905ed26862dd8364933f185c1c08618872300dc1c847c3816a1ad233bc1170c0e1ed43e145778bea10c4312857708a5078e33b81e2933b17f430c499b8d2e08ca4ccc50b0fa9265e05581b905612656298861a9327017411b45bb8c0a16ea4c8c52f0931263e10d822e931b14c41b2498b836606f24c4c5a70555261e291840b0c25241e15882ab120e25ba4c2c1b1034a19322dec5bd02dd20ee153847b037e20ea34bc5450d2d25ae10f85330ac6142235cc1170d71233e23e88ce911f10cc447493989ce24e22ecc5d912d51d662ef87588197177c06543a983920ea2053c605014d219e263886692471384491411b8c0e046a4afc4ef12bd20262f48808901f11cc40748cf854e233a405c5e9101525c62f48970924f139449349298a7624a244cc5cd1131220629c8880916714d4459456d8bfe15b24c1c63d11152526302894880c30dfc0304981822a002a3e2c0590f8925fe0cd81f492fb087c16b4963801e02da45dc2ad055602d445d4959861e06ec24443fd829e0ff4225411b82360aa4004836312b20b5a1d4c4ef0632258c1d484a092f70a2c4a849798806114a4bbc28b10a92356219843111a925d629a861692e7108430d4971876a038c1e7496f928624424b6c30d061e1daa4b5c4330f7e16941de496982960b1a4b3c5ed0c49259628d81b912a5258e023831906a5258628f87d48abf175c2af862692bf011c4aec1c904310ea61bc83a892b717b443e437d86fa0c8a131c70b04c61baa4acc2470445255e28b895292ab10dc314495388d612f424348238bae208a4a8c04d04310a8e15181f1058d006e085801b021d085600f8322811708440458214814f0d8c28382d7014e04724a7c0b10d7920a62f6882890170a94405494d83920704005494b8ba218a225bc5e509d20cbc25b49498c0e0d924a3c247049606824a2c1b3053602b415749438bde144c306494183721e0a49fc1b9099e1e0a49ec1d3041d244e1c7845290871034058884288131024489490385620aac05780b50b4e0a643e7864d0c1a102420789028d5706e429282ab0b4e1832203c4070862114a342c30b01561aac24446478c8e1a14188493b8a2e1f520a0c1110282043249cc2cd03da085c088810d02821f7a49bc23b047212a21a0c34706820f6419649358b521df2141c63b050524ae0d581bb0d6a24aa499c0af055924c615585a9091124b60d9892c925f06ac326492d837209c2495c2ad015e192a494c4df08e6173424b4177830a05da493c56308f21f62492c56308f212c20bbc17700e1248e23987ef11921f62490c02506fe0c7a0e8c5cd03a1247e03b80790b092436486860c80eb01e403a8456923b17bc28a860c903b0a5c40e491b83ae075432749198bb61e720fec29703fa0bea48bc5db096a074c3ce4915880a244e2f8860e9223183c3068373080a1a4a0fec2b503fa0aaa487c16b0f1d24362d18484921702c4158490985620aac483c0b30d69241632f86610c961ad405682ac8f071e0c15548678a2e219a481c5130d2524060d9848a91ff13440d981fe91fb02ac15848fb8a1e17bc30648f98036009c10a44c5871e13143e448f78132034240cc4bd0bae155c40c4823897a208a47ac38f08ad23ce05080e4894f21f42d184a6911f0bfc31587bf02b205ac2ad85550bea1e3c447888506e6114a478c3c7029e20aa471c8e3092d23ae2f988ea9143143445048ef861e1ad2476c55710fa18ac2f9888891d717d43c748e988f2172a473c5f50c4922161ca88848197032c1eb881d0b560efa472c0b1100d238e015831e89b70e3c26d85828187170c30b40bd817a0014061442b830a10aa0e8c53b0c2e07442e08496910f09a444348e18bfa185246fc15905f92376087810d0302030246bc24511ad236e0dd82ae91b3176c3f048d78336088a3efc28f0fbd235619488d38d161a4a468c5a70c4d233e11081a0919b0a8c14fc2a500150a7614e829f0c95232e2ec84330c491a6e2ec83bd0d361892464c24d03e5154e2c2857f072a0e2c2a94789850a1e222b3c5670b31231e09a813d08a9231611e823b03fd230e11d867e9183096417d48bf8bce11ec0f884b0917b10b423048bb834a192a295c52b06ba1aa234ac5550c4d104634a84109173147430540ed81da08020d3c46f034d22de23984e109311f1e2f287c6901b0ad440682b6836b05943304031806206d410240f182ba03c2409c57f0b0a08f44098396916b154428446158b9a14ec30a48b38a8e0d92458c1690601069e0d38486915f06cc15848ad82c21162447c585111e0e5432f48ab84d20bea454c1ff0022080a453c0390401229613482fe81ab15242e6861c8007000c06a48a3826e18a20b9c5bd02e5223e2c2857f0716223a450c5190d25227e00380be913b155c2eb86248147028c05f446d8a1a11b4243489b8b0611443154469890e07fc23481d3096122662fc85350c39225e18482e304e91bc60d686f0912b0c2c1c483528d370c942a884ae8c9306b415843998732192434d489384be146c42448918aa215fa447c5550cc92236192833e8f7f17643df487d8bae21f2255c6610d160caa0edc5dd03b6130423584aa9117)) (q (ReplayFast.packedGroup 6 0x1a641e682d906421e6a1a4c9570e050c86190870110de1d02190c18512a626ac38185a3137d0b5609180070cee0d94299850b045a08742dd8113136a26b43a187130d320f3411784bd0e92068c3ed4123800e19dc1b285330a1608b410e85bb022626d417c81230dc20b540038677043a08b44d680790e1203f4310887e85ab001c33b83650a6608b410e85bb022626d409189ad0cdd048e003867706ca14cc116821d0b76044c4da847d135a01e4091822b81fa068636e86df034207de0d189568343087415381a1128e07dc17789ae824703f417c80070cee0d94299850b045a08742dd8113136a01e430489ad02461b0404788768247241c43340fd879a001c33b821d045a26b4091822b034606cc07e870e845708740038677045a26b403c80f5024608ac121c8210e0a1c0428b83210c1908ae116821d000e19dc4d3899b0c0a09dc1b281130a8a08d404781a311fa04a2091c3cd107603d411686d30da20a5c10e878701fb1da411740f5907603d44db821d000e19dc11689ad0e4e0bb407a82770e5601e430480070cee087411689ad054e11ec0f881a10bce03d411585cf01fa0bb413b825105de0024228851706ca090c45f84b906920cbc1a583870772100c2e585eb0c1503f610e82ed01ea09dc153847b03e206841158251000e19dc11689ad05de0f3441d807909f622fc12187271352114436b40f5843a0bbc41d80070cee08b44d68233133603d427d87b9117d03d60038677043a11ec0f8822d133608cc2f382ef00f218244d685cf01ea0cbc3dc84b881eb03d407e82a708f6179c176822d000e19dc00483b90b960bac16a8071025e060405f40fd843a001c33b88790246268207ac21d045a08cc2f381f108f601e430480070cee03d443c84c106ca14043e688bf097203f41a687c481fb001c33b821d045a26b441d899b01ea21e41b282330a0213ec45f40f5800e19dc10e82a708f607c441d822d133608cc2f382ed05de26b40048131017e0bac03887b9117e12e407e82c701be03d4301833081fb03f427d8603869602521e6c2d9079a08741168699045e068c3d043cd843a08b40038677135a01e441d86991336180c40d80ab0262100c1e6460385be168c2f687510e8e1b9426889aa8adb1b5c296c4d50e4d130643c842288a3134428b8605112214221aec21d045a08cc003867706ca15b4260432189a2145c3fb42f3870204b214ec6050c0615ba149c8410c51090e121856e80fb226c17f4079800e19dc03c807d11021a5c3a7407d80f2001c33b821d045a26b411a8233037e01f4371874f04ee044c17689b9011e02ac094407d8bfa269c3954079800e19dc10e822d135a1c9c03c821d0ef208b417989b505de001c33b872d110208d411981a304a2023c049807d0dad080e06287e080fb133c34283650ada1bf43dd872880f3001c33b821d045a26b438a8079107a08cc117850b1102068c3a287530dc6133c2e889ab1202168c03e407988a215d40038677043a08b44d682250012094403c81a3033206fc115820309b20a743a287470bfa174404782410526024c1ae8365084204c430d8387015602fc3228321055e11343d488bd0b410d7627e85090aa2189c2bf85830bea0db415dc35d0d5214b214ec715040613640038677043a08b41288079045606fc0cc81a308a215d4397872d0ba217f4047824105fe0a4c049868506ca14242a886271136169c39282af083e2002101c25100f206fc36b40798e2a001c33b821d045a26b415382350a1622043a287530ba201e437189b51076044c3a582d70aae17ac31340798ba2133c2c2857f0ab6155c3a5847b0342074c0f8820311521c1c03c82b505760bfc14e81350cbd1c562288575000e19dc10e822d135a0a9c38a87170e1e17f416b8147136a1b4c4408233011e09041498093099e174438a81b30d0a0d943b1847d11691d8e4c486268d0b10841c38685026111460038677043a08b44d68699107a08cc44087450dc6135449a89aa80fb18a413482ff11fe08142c2807d11460cf41b4845110251c263cc87510e120bbc38989bb0e090e4619683908e130b7c16c879b0e1206143b189bd0ed926fe40f860b137b02ac2018130937717540fe49b98e8a207c383483b83ce20ea4dbc2510d320bec36949b5907a1ef614087bc935708cc117850b0346121a483c1b3120d19be33786e093530bec389490791561c3a433c86705de241c36e86e112a61b7a483c907135226c438949a99356100c09880ab11561db4382490793521b8a433c9b310ce21fe483874310fe1d22483c90711561c42483c95b136d219e3a7874512a61d2a3b1c60b0b4617b424387468d83206c0a886c105de1d8c41086d08ec71d8c41087048ec7241c4da88a510cd1b064d986c113721d8a360c9b302860544360818100e226e617589a90faa26e2360c9b3136a1b044dcc751136f22ac38b49b58e2a22943a746c193661b044ad8907914a1c42360c5ed0e7a1d0c48386c093671b7437186e112ae1b7a4d8c71110cf219c38749a98e2a1d3c13489a8935f1b84372895b0dbd26b60e184c7046926ae17d86130dc609a43a749a98dc61c1c3a287bb0e95269e153821d05ae051c11680070cee09dc4cd49a58db609a439e49a38bda1efa263c537098d08b610e80070cee0a9c02f805906ca1e6c3bc847d0b76) (ReplayFast.packedGroup 6 0x41c0178083040204c418f86f080ab0a840cc86d680470ccc2f482ed05d601c402a812902920f3c2da80230635066608080d107ca0ccc07184f9033217f40e6c5e905da1f5c10e85c505ad066627c8103020203441f283330bd2048c15e805b0b6a17341e781cd0292233c3a9405b85da17a415e82eb00e2066446787530eba045c02d8130833317f40e68199032e172c1d9831f0262226402dc05b06c90c7e2fe800708421d7418f882c89f313e43e145c582921dcc08e44f9820203441f28333020a040c2f484f905da16d41e781490896163620c812a89f30ccc07185e905da0bac41e800b063717f419980710ec60154094802d0292045c169831b079e0d942e285350932185c284858d09f120f600580238bfa008c01581290262052408b82d308420f3c1b285c5105a073429c82330c2e09dc322482d8a6a185c24b85090b1a1912228c7bf0b4a11441df40d18e16034441e882d07d1210604c80b6907b0b340f6804f09d21da410b482d859a07b42f380df10160b1c1518825852a0bf415681510156205608380430015204e314842f0b4e169415688bb077e19ac47b40d181a21c2a1d6c5ab075a0ab415581b1034a02da068c0d10e49200617e87bb82a6057c3304571930a0d32217c29b126503463dd83e5066e0f44068872f11be1b5c46087230d8e10cc0b18301114a0dac22b8267102903463dd83e509460344397842b91be1c8c36b872d0866230442287d512ce101420584ff085619fa068c7bb0e5e0f441f283370946237c39186d70866230417687f30dd603f417587a100e220cc03982890806106421084ab0e56114c1b2842f0ae1027e47b80d1013e0ab2387c70f0e691b3e3fb87770d9d1fde36387db90521cb21a6c34d05551f5e36387d70dd51eee3dd87c28faf097440847c586f61ec23e1c7770d8d1eee3dd86d70e5e179c15083e90e5a037c2f688450e96100c3cc86eb102e113c314479981fa1e843cc813100ba002a3ddc6d70fe61b5c3dd87c301be0fa23e1c2a30f420bac17686968f770bb408082eb0d2f17f438c80710dd620cc20c842106ca19d423c896b0a72142434b872a8547179c15142d585420b523d8c9290a760c7c015880e8f5f17f430b40fb859a07b42f384e7096a171c163896901f61a423a2c0f90e910ee615085e701fa1f343d08059030220cc0948419084204541dc874506c91e8605c86de8f330a8406b811501521d2c4164763830200fc02a8761826200b4210831c8ea71d74095474b82061d260c0879681c70ed407180a9029225c22a2c2a5076a038c2a280a88e8b17e44744743803a00ac1a94717822a02a2215c42b0f1d1c5605d87108e2702ec01f871183020422387c2890f991c26148859c8e07062c0bd80708df317340e387ae81bb042c08880dd009201c2374c18100e11a5e2a886968d231f7c3b042898512060434846e18126165a36fc0bb00151b4e0f287b08d83072402a802c8d53012c35446b9809601c2354c18102211a5e13484da811f010c00d810d011e009c107468589fe230a25cc4b90fae12c233bc0c5110519be29a849e8cb3137426a871c8c071754301865385de1bf2327c54107361652301c5d10e5d17ae392841f0d8d173e39087930dd116ee23981c7093915c627e88848a8b05241e444d1811a024c10b44c187661ae225ec08900a111f6322861a88ab1bac06a872686d711541b5845685ab0ed416a4451818a0a84163442b82d609b418043cd872a22b21c3c0ad0166194a0c9c1930c9d0d7628e840f0c250d363e182b08697066c0f9434982ba2092190c0d7058d0bce20f861a807b00f432c866085ab045415f80a8848707144c9422d8b5e185a115c41906c907de215879a834325a4175807081fb03f4091c21d034208b409182ed03ee09dc2a2823283ef08b410e81a105da26d41778079000e19dc4d682d9045607dc285823304a20bec388871712b61c4a115c1a30cde08bc115824283ef182443f89b28343048c03c80070cee087411689ad03421a64119822f10f215140d1879b030a04c4055876d0e0a0d2438041a1824601e40038677043a08b44d681f70342023c16a81bf136a08d408982f285ab08b40038677043a26b403c812303ee1b4c3b481a1843a20f4119822f0a8a06640d086e0848709dc4d741f783ee048c03c80070cee087411689ad046608bc2a281a3048507de0fb81fb0246001c33b821d045a26b412882d5046a15143a187490e0a19bc3dd42d584a2001c33b821d045a26b40d182fb0e1e1c443dd86f883ef001c33b821d045a26b40fb822b91560d2a0fbc079045a001c33b821d135a15d4121412380f2001c33b821d045a26b41b2847d0b7618140898123046a08cc28481a304a21a6413b824103ee08ac2b882ef05aa22ac4d842d58e921c143dd87428457048c10e80070cee0d942dd811301ea0d720fbc21d000e19dc1b285bb022608b4091823304ee26d423e8079135a08ac3704123845a0874003867706ca16ec08989b500f226b409182d506421b743698699079a08bc0fb86de864308b410e80070cee0d942dd8113136a14cc09182d5069a26b41a58320869b001c33b821d045a26b425e84d1079a1c3a1a5c1a3045e1a640d9870e86430b5409180070cee01e410e822d135a0c8407e89b086430b5400386770a1608b410e8079135a))) (q (q (ReplayFast.packedGroup 6 0x25a41dc80490dda1a440ac408383da179c16680df10161e8c047800a807b1f0c01e85af007e008c02d87570e4610cc19a82cd0106013c04480c501b60efc2d282eb00e21ca444e80550e5502262d785b70e92043a041c4330e520b3404180c505da0bac03882590112012405c88dc80b70b340e680b901e900f63e1803d007e035c39485e90e3600fc07f843301060314068805a81ff17a439140d7809e0b1402d40d180921f3202dc03f059a008c02d408387820c9c38c405b85da043c17586e8807b00f43e1405589e2020a01ec03f00b6013c01e82cd0046035c07a8335059a013c06b847f05d60bb403886a901761bcc02a84f10e561ca44b286ea80b71f0c01f80230666016c38d82cd05d60bb403880490302043c06281e4807b1f0c01f8023007a034439340f5859a037c0e687a30dbd0346166804f01ae13bc369800b01a202ec19a814103e9035e06b80b9021903463d081cc807b008c199805b007a1cc43a0871d08660f5404fc32701a100f6011803f013e19142fe803d0c2e1064459409f89da0b3417582ed00e21f7c02481810f6e086408781c901ae002a041c3a306ad016e06f88f080ab03f4005403f8e4a1c2c36b803f00b61ddc363872d0f421f5442280fd1182237c1b9840500a901f608086c680b7182401f81010d8e1e8403c80fe807f00fc36b405580fa1baa01fc1010d8e00fc04f8055077610aa02ac0ff013e1ca41768023044a0bac02a87cd0d2e0afc354405585d6089417682d50d2d00fe36382a10046015401f83990e45015639180230bd2037c2a2805b05d61fcc02a884508061bac07a8833001601c402e81750261015617586f501ea002c02e871300e2044c02a405b81be0a2201fc72305420bb430485e901be1514144882b05d60cbc03881810212020c01f81290016052403c83c90b6a016a04fc023013e1c3408586db0946040436587f30f42048c377410b8db6128c08086cb0fe61bbc091819f0f9a0bac176810a833f1f3417582ed0302067c005803f057e1c52100c42f0ae107362f480df11e20e6408683a90665027e385809f04021b5a04fc023039a0dac15980e905420e6425187770eae027c36b43a9808a23321b5c7770046073430486d70d8e03fc17682eb00f201c4085c18106d60442044c10d02160bac0448070873317a406f810d021602243cb41cd8e16073436b43018bda10cc1ea8845081610142af896711be15743c7816b06020c7e03f8456839b0734100c4a309961f0c074811f0f42048c10086ea839b0afc0e6420184ba06b43c2820505620a6414d8962839b0c7c01183990eae0bac011831b0866128c17681cd0f7e1f742ec862b0d7217cc2fa820102a204221ccc4a30bd20bac176882b06661ae43f18108863f128c1cc4289863e0a221ccc2ed004603fc09182eb00e20604084836b833e00fc005431f85da0bac16ac0710d721c4215ec9490f650a2606f833310120ff41e340238e5e008c392426785fa0bec03d82550b7907d618c86c107521f7c4af4199833207d2068c0d10779008e011870a84b3010c05d8199020e07d60ba807080470f4401180c501be079639180e388660efc068c5a50c51008e01180d101c60f9439187290f860b3417582ed00e206643d081e5106e1f7439540e381c61f0a0ecc5a10559038e06883330046038c1f441998092060408340e3859a17a43d187a101c505663aa873481f3168c31184a881c70a8406f85e9059a0b1c3a280e303ca205207bc44f05f9008e38580230e49024e17d82fd04ce16f2011c0230d9e1b5c39780d10046024c08f83d1056603a404fc7290e5a1c8c2f6884508660eb446f88cb081610141df855d0cca19ac04f4093804617a406f872f0e5a211446088df0806102c20282a10e9601f43cc86ea80fb247448788168047008c385405582ea04a201ec5cd0c3a186429d86448047034401180df01ae03dc07c803d0db6056436d83350fe61bbc3e6812300b220cc0058129083210841b283e90a721fd414481cb0eca13d40498742807b1cbc36b82b30046037c01e83d101d2096201ec02301be034402a86e50fe61bdc3a687cd007a0fa202ac6d70046036c06f80ff01a201f41f4402381a2015436d802302b31b2c080c42f0ae2230440040238e7e1b6c39d84cb0bfa0bb401183350fe61bbc17587cd07d21ae414486450e7a26943c985570e7213d42c181b3112a1e42011c2a10046056437740238bd21d2c1f282eb024607d41638101020a0b54011800a82b31fcc36d403d8bfa0cdc0748073051219143a8879304d222943a381590366209c47f87910026076401e40558e5e1b5c0cc805501d20af20e6c4330f7e176431585f30bea073410081630d9a0c9c362431b8eee1b2215ec3d10566096639184330d8e237c409420185fe0dac1008259064e19fa0ccc1990dad080617f836b08ae099c1cc419981a201541f4819901fd073613484d9111d0666176807d85d6066403e419f822a21ac03841998e5201c43ee82890e5501f639984cb0e661c3c134855700f903fe3f986ea80ab0a8402a80d107ca0ccc2f482c7049607d407f86d70bfa00240e640ff8dae17a402a82c701a2092c0fa897f07ca1c7c2f48745058e067c12581d307ca0ccc09185fd05da0b5c0388149079e16d40cc80ff024a1fac30c861d0c8a16442c780948333) (ReplayFast.packedGroup 6 0x17c4202860a87a7007404a43c792ee0c221e0c2010d250efe12d8908836b0bf40da82fa8773059c01a845900fe08121dbc1a505320aaa1d6c0ad05110eae1fa85ac86ff11cc40140238c060ecc1e287e5088e008a012c02506fe0c8a06cc3b501b20f2a1d4c30903161e6a0a9c117025e21b40a94247848e14221c6c1a303721b9c10c43798d0e1a721b5c3a30b350bde2f685d1106a189c17d87d50af20bda1a6c91d0c26102c349434b877e0ef406784aa827b04f4149431f831a1c0c011426784ce06dc48443018a7a1672179c81d0e450b1e0ad86c6857b145c39340b9838e02e2141c0c5052509c634985f11221099e35a82ad015a03e212dc1bb125d01060978085025500b602081c50059095638385cd0e0108ee1d187fc847301341a941cd8a0e235a0cac5230c2505be302830082bf18144be4153825e04ac02f8059057904de4718498824313ac0e840fb836e0ac207cc1cd0c99024e07c86c7032a024c20f844d01f61bac090872b0fa2222a090c0fb0dd61af407c86c70126065420f844d0ba207f437e82fb04b604dc2d082ad01561f4a07dc0f90e4e065422685d104cd024e39685ed012603e40ca844d04e2080c2e8816e8127024c07c86c7032a113417d826904ba1cac3e882c70dd5024e2e8819501f2113439685ed012503e635e81950202048436b87270ba20954375805b0e5603ec07c81fd0df903ee25d84d305060e7c38c40f98dae0b3402d872b0ba20bec17e815f02a61d9c11c823b0c4e18ac2d380f9055a1ca405580fa84ab1c9c0dc82fb05fa0d3412a87ba82431c9c39682fd1206211409082f28407174410142718e5a1e9c39342678372099c17e82ab0b4e228a0b7c62705f60bf411d807b114609c4339816e863b100c422872c832b17440ca41df856a0adc0ef81dd018d0c6e1eb878c819710cc06543018a0a0b5a17bc7d5108a0dcc1f986848207180c08142f3835606ec0dc82ad0faa250c204829b03790bb61f983ab077906d612d81b485d711d44c842d58bfa0352163c54305e503de01980f683af15044c640fb8bce03ec0f689390092068209dc1351146169c15b41238ab6075c0914139827604e42d082b6826f0bf417d807b026d068615081a0857313a415c42c586ee0de430d419f8c06067a07dc3e701f5034e2eb80d281f3167c07c42bf8b9a1ec215cc3e50cd90a8e30182b880ab013402a429f89c616ea149c6030fc103462e680d08173173405c4245848a0d2a0b5c5cd02d50a2614d82ac83fb236417e876f03fa2082101c5ed0c4e080c3064093812618a2139c5e90fe106660aa819880b70bec17e826d04b6016a09bc1370b7906d60aa81b4840715e417d4141828218141b241fd826a0052049c8c105fa04dc04941f58f5a0c8a0f2c4f10fbe254403840fb87c60cc407d419982ca197a0cac62105f2040a0c9c03909ba08120b5c42102d505d620c84c08207040c385416b8a8e18720a4c5fd0291049e30a87c51251042e29c821f0461040e39280230ef61af207fc5f5086218a2071c36f01c5036e1ef86bc802b00543f0809901b503de01b891a8047008c39740db85f60bf43ce807b0472064a02dc15300b5034e2ab84a68047008c39240b988ea19ba041c4750a6a20fa02dc65f0cc224ac1a6403f89a62502011c0230e1603dc39640238e161ddc363802307b61c643ab810b010603fc101803f009e1c2c02d86eb03ca13c403cc7550e55016e3048078804703fc08580830e16034c219860900461f840ca80c5019e05ac0b186c71232176431584a5047a016c3aa86eb017201e2069c7230c1203a414b88d90eee0314363803f00f21bac0698099055901e603c800b0f42010c0e2805d0e2604240a8817505fe01c4128898e81a70bec46f826104aa198c06940838216182407f802303ea1c2c46c8777018a1b1c03c80b90f42002c02181c500ba049c01687f501060f943918317032a0d940a880da81070714021805d005a020c0818199063a09cc3fd41f582160a5c074870b0dd60ab446c8777104202640d481b7016d079641081a312320bec0e98770839b1ad40d482aa839710cc1e98912833f0a4c3f0411d823a0b5a0cac3d50866252c2d385a50be617d415a8435077a18ac22b823d094a060644285610cfe1acc1c6865481ef17b442280f7129504760a3811c82b30aa41db41498c32267c30b8419131903d60ea8840817317f405c82a9022a0b5c10f821b01ea04a4095805f04550506154811512fa0d92093c5fd01aa1064210805d03961fd41b2412391a20ad2089c6f300560d5201fc0b9007d042e01186fc81ff03fc36b403f8552036401f40ff8e16008c0fe86fc81eb050c17b40e386e6122a06dc1170b19035e25a84af032a2322068c5490f5d022603d831e810701743b0405b929618ac2f986b0807f0ed438b403d926a0aac158895905320a6c05b40238e5e1c94385803f004600f404187570e46016c06280e280b707b42f382cd05460b1c047829e807b00f402d87230e520c04396405b807e008c2f4805b0fed00f63858089007a008c01f808306360f54219803f059a179c0f684508113008c01f803d0106022416685e7010607b42d985b70b6212e44b4824f00e201240c0869102221ee42b7847d0a0e049c16b40898eae07b42f382cd011210cc228408983da179c16682a10342)) (q (ReplayFast.packedGroup 6 0x10e0218271059a03a40f482f50482083c0e480930e5d063639185c9076a17a416680df0f46002c13981e904b2023c3e1827082c7058c363401b803605440a7c2fd04e1006e39180df059a043c00d804f0092233413981e903da053c038408f8e4617a406f82cd07c6023c466827303d207b40c6879700e207440a7c14f066621d20c6c049031a043a047c72307c617a406f82cd0036023c0c682c10f2d09c616c870a83cf0b341cc83e301be0ed40548971028e0bbc2ac41e185de1cba0e8c04f0f52043a0c0c049127905f630784d3081618342898271013a24420b0c18d02fa01c207bc903037606ac19c842e819b11ec0f380f081970e943cd40898f5221ca03ac37909e900860958021025901a60e4869a80cf18f40e8403b8c7a2382000c0cb08660f542ea87590f7e18ac2d080cf019a16942fa85f30aa20ad41de81d3047a0c9425284b3030212ec22980670cba01a41a588eb0cae19e41b7834701ee00ec00081e080cf10cc2ea83d50f7e17d431585f30eb2033c2d082b5047a16941de84a50302114c22b81d30aa20c9425984bb1346019c03a8161068e0dbc32886a10825019e033843307aa1efc31580890b4a17d42f983bd03020cac22986890d16199435683730b0a1582044c43301110f1e1bc83c68c870ff41e342718fda144c155893111de09c2059c1b101661db2316c1030c59096e12d82b0885f18342d385a30bde17c415684850c2602bc1b7896d0c8d0ce629185130a2e10242178338847f08fc0fc431f88fa037c18f87968033006400b82b0892f218c37e431189160c442c24187830e01c2221c41d06c90dd624b83750b2905fe0bf844308c9077e03981de878f21540c883c68c83174441a427784ee166231fc17f032201c231dc3a510a9177e27885de8c730134109452b88a206443cd409d8c06096c240829b0b5a027415644ff86e613fc29545d78bd61862020c607022e010220dc41508360d9203ec4d90e5618e438585d70e5a040c0a4807c8c7307ec2b685cd0e5a175e26582f70e1515661ff844a8aa70ff40c8817f0bad0e162b1855282df1a1c34941259096185a05fc551095d02960928021070a02fc052811b02de0d9212bc55904ae160a31ac3a1032211922efc39f0b3917761ab835506ea0d922ebc07104fa15ac2cd44cd8f52063c23341df8bba077a04fc5d7013d0d2e2ef834a8073133401c41238bb6048a09cc5db027103661f280d88c63062c33643c785920f1a18fc06d063d040e31e8102889b113432143ef889a0fba1f5c44d07d51096226842488471134211462d889a19121d3c44d074d112e226844a884f1134213446588ca1c92230c4610e49118e231872488cf119c392418d831a1c920c8c1910e4905e60bc872482fb05f4392417f82fe1c9221ec43d0e49105e20b8724882b1054392418f831e1c921f1c3e30e490f861f0872488bf117c392445d88ba1c921d2c3a50e490e861d08724873f0e7c392445b88b61c92221c4430e4911162228724887f10fc392444188821c921cec39d0e49107620e87248837106c39244a98c6a1c920c3c1870e49107e20f872487fb190439243978c721c920c4c1890e490de631f872484c7158c3f441038c6218ec08140f38c7a0a341fe40f18ae20cbc25a401184c61caa001c3ad07be180c07880b102ba0ab407982b10ede169c14c801112aa1efc0014339895214aa0edc62d0672076a1b4c1b31205010602087b30255005614b860310420ab400a82b686430a941904235843e14dc11a431186d20c441bc83968d3713bc3fc45258a4a06e425f87ec8d3307b4164883710a9036619780d88d2f17e423c85630a111a46273863d051a14c42b185968d0b156c418879e8cff146c49f467382960392337c2e105960c241488854826b17344ba4015826a0052336c28b10990476004821d01fa0472335c23f03e5198e410876f0d4a06dc05780f8857b0af439540f1816203c2260c1ab131508e627883a30471128e25184c086ff0dfc394465f8fce1ca2093c1270e51035e06b8728857f0afc394429f853e1ca215cc2b90e5119563e387288c4720ec39444b7896e1ca230ac9170e51182e3ec87288bcf248c39445e5924e1ca22f0c9250e51176640787288b8b1a6c39445bb916e1ca22cfc8bf0e5111a623487288b2320e4394449b89361ca22c7c8690e5116363f7872883df07bc39441eb83d61ca2256c4ad0e51079e0f3872883e307c4394432f865e1ca22b5c56b0e51158e2b1872888f711ec39441ed83da1ca22b9c5e10e5115c62f2872889cf139c39444e389c61ca2274c4e90e5113de25184f68ad3179c39444e189c21ca2272c4e50e5107e625181f8896712cc39444b189621ca225ac4b50e5112be25787288abb15a4394447988f21ca2239c4730e510cd6251833489e7128c279433389460cca26fc4df0e51154e2978594826b04d417e4039807221ea2a2c3d70aa5141605988da89f316e42d7863d0f2913d616783a905161e6a1aec40911f60d72260c24f0ae50f060d6890a86bb0d741e044b9872a09ac2c242e185c21c0a255c04f059e0862254c25b0d25129e2e6899c88fb0f9442744518d320c22227c81b088f10ac184443585b20b42215c2910f350ff616783a887eb010c4ae40fb816603ea0fec60303f90fa61a9810506a10f9e31887aa87af) (ReplayFast.packedGroup 6 0x61c48e80f90626244211dc39d060108ce02e823283a30eb41df81d0844f06b414381a3035a0db43cd4217852e1bf20f3c79b0322111a0e8c96f130e079a0ccc42b0751058e00d86fe81ef074404a409b844e085a015c06b047608e4015837c80f706ec23584bf0c061ad433e82fb05fa24dc03d892c8033180c25f85250f220ac415580190532026c07b864b016e058c0cc82fc864b105c22142eb8aca1da41928599074a1de2112c4ed05d504fe09f86ea810f089404341f1844a07c206ac0d50dd509de13b86ea880b14ac3754235846a1baa08ec11d0dd50046112801087af1ef437540a5844a029214fc29f0dd50f5624d86ea877b188c37543b189f21baa1ccc4510dd50e563fd86ea82a7054c3754391898e1baa016c02d0dd502e605c86ea82bf057c375438b91161baa121c2430dd5073611281cc8217042c375414182821baa1bac6f90dd503f607e86ea8237089408d4371844a235a1b6c7890dd50d6e33a86ea84eb09d4375435993061baa1a6c8790dd50d2e3fa86ea80b30164375405780ae1baa114c2290dd501961128064843f087c37543438a721baa19ec5370dd5017602e86ea843b0874375427f84fe1baa031c22500c5088e1128222846708cc375405f80be1baa19cc54b0dd50cae2a686ea846308c43754237846e1baa192c5330dd50c862a186ea863f152437541c5838a1baa0dfc1bf0dd50a0614086ea850b0a14375404188320102189c52901f2079a0efc1df0f3505ee08380dd80921e6a068c0d10dd501be167806f02f6037210dc21b0dd50c3e1078211009e13ca11ec23d0f3d08be11786ea85ef155c13741118be61a52087c42d0c51028608780a102210bd62fe83790c2d0b7e1cf84eb0b390b562538135083507d618b81f484df132c3af407f88d6155c2ed88190eb606bc194807f0d1a1a2c34088a10afa15fc1ca826e859b0e7c2728552826f13b409b42c18a7a0dd215bc5ed0abe0bda15ac2d50dd50a1e29f86ea838f1e2c375413f89de071c2554139886e231c09c813b027d049e2e6812685070e7c26642538c2e16bc2f041c383861baa115c1c70dd502361d384d100da0234113c7b703f108862d785b705960b9418f81ff809621520ecc4050aee0f5a03bc40b1171004e1c786650f1e1a241968343068a01dc00981d902dd078e30886ea824f17f409341db912e1baa0ecc5171091072e14386ea836f0264397416f82de0c4a0d7c43111cd03562fe841f01a9061e1a6860d01f2169c0db82aa82f305e40c341a78dc20e9a0c9c0010d7d05de2b68782815b0b7c397407f8aae0ca434580ad0f9215fc03f838b11d902b6288852111aa239c34940998e46000437e40878dd61c2c05686d703fe137404385fd0b9a05ac319863d06f21cbc39583db071e174412f84db0b0a15542ad85570a16148430e84030aee072c489869311121a2c1c840878dae137439380870c7a0de4449872a810f1b5c39382270b5e06bc26e822b0e56021c3c881db03ed021e04c850b12e6186c20c836505b6158c34b879b02ee0884148859905b20b4c04382d10f4204a204cc6d7035e137435782b5034e0c3c04c80e9032625140ec82d104a6192c15981e28133047c35e80b70cde026414986fc845706bc19b857504be146c4b284fb104e0ad415b846883ff1bac05681ff0e1505ae2fe84a702d604d411541ff8dae06b419b84dd044e16cc2d785cd0e4e0a0c39584fb04be146c3ba81ff03a612c441382b5056f154419e8580850718f42274227844e0524395422784be089c26e899d0f5e107c2858848844f13740d686330c7a0de4397872b07b6097c1c7820509b6161401b88c50aaa142c29085fd111225e430e40ad8e1602b40fbc2d90df902b614b80ad0c6618f41bc872f0e56135c1c7867f0e4e17340fb80c90556068c0d481b70506142c11387c106fd0a0e342858504ca24120fbc297104206a40db82ad023e02dc04c8292815b0cdc0fb82cf056e107c20c842107de0d9409a80ad0e4d04d62fc8134815b0adc20c842106ca107c0fb82cf0d7a0a5c19b81b909a60a0c24385a301590a0e2fc850b0a36185c39585af0b6a1a4416f828306661cbc1e280010e4502b60dc82af015a141426982cd08de122418682c0859b06e415780ad0a0a134c27e82cd0ed625b4293848a859b06e415780ad0a0a0d6c160c4fd0c060b7c39783b10c510ade30d84a70a1600fe01f8726856b06e424542a587261612141c2dd05be112a0abc4c30aae175443e85a701a60adc33b862a8193055c064409d8bda1f5428985230556211404e848107561a4a139c517099e2432064c0c9027210dc09f42718f3601cc406425986f2186a083c283020d090623b82a70b9507c6239849d093e137c2a740bf8a16124424680bf0af907b608188e083d3062c148809483cf17bc2f8869283c310b423041d989ba229a0e8c02506b106861fe85de831b0dc41b683468293040c0a4416388d624dc17d414f8952163a045c2cd0ad2138c0f6832103422534045414583e211ec27280f0819b13a4066408f828a1002021c4790a1100ae11c802b03c9006e166872301be17a43d1827100360f94021833303da202c412827280871c8c02182a503ce02ac06f85e9031a0f3c21681d903c1010e39180df0bd20b343d1800b0e46037c0478271059a010c12c8163029d)))) (q (q (q (ReplayFast.packedGroup 6 0x143c2f685d104d209b42bc86d70c4a10e400d400f801e1cb4008802100f1003e01186c70e5a004400786d70bfa0be401a872708aa08ac021841b050202e40308234806b1cb400880210e5611fc01a809280471cb400880210e56008c17d40118e5a004417c86210c5a05ac3bd809280231b1c16380930022204201ac0b100c5008e396800f0dae004404987270046016c1288035072a0d940a980ab00c706d41d6825a80b7024c2fe81a3037e071400582a912161b1c08a82d7043608a40bc812c806b17f41a1821f021618740df85b70069008e008809304a21cb420d85eb07ba042a008c251001e1b5c396862105f217340218011004214ec276810302921dec0f6859d0b2e1af41bb842506c6128c15f808b004606da021c62101a20ad4115810b0c5a106a01ac5fd05ae051c02d83d70d8e090c4c04031843e010a007c621001e024c393872d05f2040436380310c5a05a440b80fd11620944134872b07160c8420c842102820d6c119800a806318840318945036600843958269110e209c01880350622146417f80ef055e16a414c86470911003e31080630e5a0be408086c7001e0352075c4a90e5d00660e8801880f717b4313401980320ab407583be8033250c35585a70f9e19a4306872b0a16148c03d82b1016210441f883f30c821cbc00c84a9029d01ee2d3860d0f9e0a644a186ab075a06cc0dd81bd07e20fcc03d86410e5d01ee2d3860d0a1619a439586ab095201ec0a7c55d05d61da40ef859881d7180c4a186ab075a047c15585050312168c2f685f10e5e1304309841106de121413984d3097e1cac3b484a9029e0db407587cd0df506264a1860f0c1a148c24083ab082103ae14b82ad052603ac17e418788821cba087c28d07fa111a043c0b1010e1b1a020c5ed0ba20ff41d28191021e118c31384030aa21a3c285804082ef069c2ca41758b12161c1f4413182621b1a0b0c56b049612ca0a2c63d064201f63cd806787461c22031c0630e1612ec39784dd09961364296806700f904de1bc82d480fb1c64395839f07fa0e1403e86c7064a01f436380210e5a17b41fe839f059a11cc0fd84670506118c1e883e1085a1c8c227822705a215a415585ab0b8901f6010872d0bda0ff41cf82cd08e601f4233828308c60f441f0894f085a1c8c3b782ad0dfa16ac2b485c480fb008418e40678a5a136425d807d0e5a019c39541178e6e0004383407d8a5a136426584dd09761cbc23987190e56045c03e86fd00021c8c2b8832f0c2901f62cf81450aa201f439141178e5e07ec0fb82b30002179c391408388321b1a03ec5ed1195018e39782f900f9012e08b86c680830e9414885988043012c30f84150c36020c01086430081008603186bd00421b1c092c0b1014b1dbc37e40838a16012c30f841500820d6447080830e4d0086031804b0c3e105402083590312186c010839f08c60ffc09580a50259008630f804b082a01040c4806306b20d7c0c383a5022e0082031c61f00961054020835911c2018c0dc84f50c36142c0bb40638096105402083590bf6187c470860909ea186433786dd10a20952010c12d0042018a020c0410c3e012c20a88e1024a1cbc38580930dfa056c40e86c70e4610f40ba40418c3e012c20a88e1024a1cbc393870b01260a840ad81370d8e0c844cb8040826f187c02584150c35020e2b689408097012c30f839d11c2173429d841f08361b1c38581010dae13b409b822501060b7c0d1820b03820834005827b12161af43d4816101410e76092872f0096187c1e083650a820e721e0c1250e5e187c298839d8e16024c0ad85eb0c35077e1ce83648097012c1f340a790a60aaa025c4450c3e14c42fc81350c36185c2db81df014e114418484570d7a012c22e87a90b32167427b8562814f187c22286c7026a029c1e086bd0cde116e24b872687830f040e540a783be1b5a025c4510f360b741d285990b3a158c28380a709ee0b5c02587eb0211115e074843483bf187c09a84450d8e0a3434883c7088e1af437e8727129e0a5c46d81de88a318fc22f8566888f063c43244458c3e107c4ca41378a620d8423a85cd026d0f9e0eb861f07cd0bbe4a7876e824b049430f82ef07cf106c30d42ef8a760c8417786fd048f1e0439341258bee187c12385650249091e30f85310bee185c2e6861f0aca14c41238599088a1f7c1778727092e1b5a123c4450a6217dc22d83a507ce01c42d98246824b14c409244438e5a10de4b0872a88671bf442886d6885f142c347872c88170f5c0e2822e854715ac15143ed8f0a1b5a151c5bf0b8e07ac27384b083eb0d441ab81f50429053e1cf814e8473000436c402387ca013c27885e50ae20cbc01185dc827b08e4038413b8c0604f409d88f4834b09fc18440ed834a07543b680ed05450ae618c82b8819b15c406643dd8346242a1dfc0b10d8d0356068862d01a90ede0c486c686db12ec25f84cf0e560e942ae859a86171a1433d858483cf13c41b540bf8616223405f40fb87fa079a07cc3ad01f603e214dc7d50bda189c32083f309fd099e1c783db068d003e12e800e816f16f41338660801f0edc0d686490f0a205c102800f053603bc05b413f850e176206cc27f027d033606680d9001505b633383dd02d90c4e1fe8282860313b403342e185960b840ed418788ce118c21e83ec81f3) (ReplayFast.packedGroup 6 0x4042cd83a50055023e0c783fd08c90136257804d0661015e02b838106ee0f4c11b407d80ba02ec098406d84021982003c00711f208fc1fa406b85720332033c30900cb056c3cd405b80ca1e6c1d2863080ab0bbc37e405180422174396404d830e027c0a340498dc609bc383403f809200ae08e810b00e1009605c80b706c9008e00280ac803b0534047400980061af2002c0510642002400e8005065e008c31e812109ca0084012828d059e0fac01582a30f6a011c16e8071074600fa015c28d0bf60d8c31e812109ca00ac1fd81190c32164403883a3009a00fe18280f680570a343cd82d700da060c02d4025804a01ac3cd4025803a09f402883210c7a04843cd81850aa2029c2d3809080130074272863d00fa007431e8009085606143cd40098c7a15ac2c58309028601c40ad863d003a1e6c1d481850aa202444a7882e800b008c2fd801d0c7a04842728021000a16bc2b886170012058401281f503320faa012c3a30b261e940384009804618f42fd80050b5e15c400e812109ca008400483eb012607d2004c63d003a1e6c1818185004618f42fd80050b5e185c00e812109ca16240ba81f5069e00940cb400580460d7c00e863d0242139401585b3024e12bc2b582d9000a002416781f3000e0c8c0ba807c8013001431e8198800b0b6400e84e5005616cc257856b024e16d4011863d00120a340028209040e1e940f2400580420074272863d0242008c1af802b0b6612bc0288589007e0fac093836306420dc42da82d90b6e17ec1a9837d000a19cc1e783ff05ad014600e84e50c7a01f2004c56b06be18f409084e5004207cc1688009000e0c8c02a80670c3601441fb835507d619cc32a40558b16162418484bd06a500fe1a8821506ad00ae01185fb003a139431e861901060fe41fb803f0056015405780b50586195205ac0210c7a19bc35e815d0c32100c09083eb016902be00e84e502c207ca02ac47b033900ae01f80230c7a17ec30c83f707f2007409080210d3207ac05783cf05ba01c40158055059e0faa05ac1f50712036c22c40af815e02d40a58070816b01ac01582cf01cd02be1af885907ca19cc00280e1064604f201fc0230bf6007431e84e50c2e12cc30c83fb096a171c190836308f615ac11182d680470074272863d004600fc00280af016a0d941cd85410c9e019c30d81a10ad60dec1a980510cde07cc09386170b8216e425a41278b6616bc25a40b58bf214c4116865e815f0074272863d015e12b432783650a6201f2057c01d09ca18f40934023803a18f409084e5004202d41978023015e0d941cd854100ce06842ce85950396154442a80a70b4e0a5c46586fe804713940cd84ad0046193c1b240b58bfa11ec00e84e50c7a02d425984af033616bc011899f06c902d600e84e50c7a158c05a83648123180c313403f803a18f4272800b007e0244093c0af06ca0074272863d016b150403e40af8bf214c412940918122024e1d1879a81231394010863d04c60d942a08317034216742ca866b095a19bc1f58350807f007431e84e5004217941978365073615040c4831706a60d44017804507a20d2435e401d8c7a049c38c801d0a1600fc190403d86c6012c08d879b05ae056c111889f0255007638c801d007a0d7c31e812702ee02440c8872681230d6420181cb00420f6c31e86d703420e241d384590122057418482cf0d7900f638c801d0c7a049c32c803d0e4e207c0fb403d804218f41ed8727007a0d642018083015e253c05a82e10f361bf43cf80730126246a0bbc0830c35021e16781590611007638c863d003a14c401083610ac605dc25d8691024e1c9c36b81b3056200c401ec1b305f2021c0c8803c8343139c3ff401d8e3218f4093802106ca1c9c0eb818903220d640e5834d058a0e0c2ce821d046e139c36b81cf11ca007435e819783d21e6a0c8c0210c7a1e0400186fd0cde1af20c4c1550c350616272836a8307073411181970c7104b602c812c82f30874021804b05ad053e1e5814d029d05ce0aa811e82db0454005415f822a057a04ac04d0742016404a411f81060d92060c11f018105ae08f842680cb047c03240bd823e02f2094c1290d8d04b609686c6825f04bc363412b82561b1a0b4c41d0d8d059620b86c680b30164363405d80ba1b1a05dc0bb0d8d056e0c286c682b3060c363405f80be1b1a0aac4210d8d045608a86c682a71884226414f8c42112a0a4c6210add051e317872e82830e5c397413985e21cba08ec2e90e5d042e173872e82070b9439741018aba1cba07ec6370e5d03be319872e81ab15cc39740b98c021cba05bc5ff0e5d027e2f1872e813b05b40b940938bb604e2045c5d1013900ae147802a80f30f6404f406389ae099a030c60702b100c6302803080b70a3c0f34043854e047201ac28d034100b602b802c804714c434b401b801e1c2a00cc43f0e5d005605a80af0ed5004642186bc801f003c39780150ca5003e00780110126006439340118022080c0074011804600443bd801a80470adc007401b801e11fc011801b0bda174414d860e8037004400d82fc804700440b282fc8037056c0aa80b6802300440fe86fc80231af4008847f001e17b42e8860f05f60a6c00785ed0c1a183c1b982b704ba145413086d7003610e43204011801e17b430681fd056e1bf417d800f0a3a)) (q (ReplayFast.packedGroup 6 0x42e0c980f9022d0186303806081cb1e1c0ba4061876615c40db816d0b96042c0b083ef003a0a541d9857102da01843da80e507920ffc1b1835f025e1e1c0be412f924200a43ed812e821715c40b683b30b9605d408587b4803b112400e83c8824f049c0dcc921046d035e0b6815f0c16056c12680d6836f1f6c04f40d782da057c305832f02b6052406b8245039608c2045c36302da05dc0cd827f032e08dc11889210c1609240a4819b0f36022c183897a82c315c40b6815f065e035c0b041b5833605d20d9c0ef09e906be11c86d0835703bc06840078f0e05dc0b680068327064c35d409381261caa08cc1410231069e28f866281f3245407c40bf87b61c62003c175017e043a002c007000901ae0358004807700ec0024137826e001205fc0bf000904fe09f8004834b0c04002419d847600120cdc22b0009036606c800483330c7c002419787aa00120cac2df000906461c8800481a30344002400f801e0aea0c4c1c30009061615a800483070a7c0024181848200120bec1f1000905be007816e826b04d4002417b85820012034c069000905e61fa800482ef138c002417586fe00120b6c473000905862dd800482bf1384002415d8bce00120adc58d0009052e26f8004828b173c002414386ea0012098c94d000904b644c80048257003c238412783c60012090c52f0009047e19e8004822714d4002410f893a0012085c1c90009041e24a8004820b13ac00240ff8632001207ec53d000903ee19c800481e7151c00240f189260012073c4990009038e24f800481c3128400240cd88ea0012051c2870009024e27680048117071c00240878a76001203fc48f0009018e2e6800480bf0c54002404189de001201fc5550a1e15f2017c00509c608ac13f82cf007e0862007c47f000b003c00d81f70036018c02080e10ba21c9c01781270002021c02f84bf10de001436b88230aea155c03f827f059e074c0ee81af098a0c3c2868519034600543b6405f852e1c9c3be80e10082000439180630dae022c38c83db0082006c03180870e5a008c39580e100021c8c36b808b0e320e3c39380e7005e04ec203805f11421a2c196833f09062082045c01b024e0f940278121065e13a4089408780c600bc0208727081a0da442f80fc80c700bc020800901c1000e414800280bf01041c780e10002049c2be830b0aaa017a017c01b05b200ba02fc91f00c500be0438609005e010407087270ba20f7c02f84d50dfa06cc40f80ed02860e1c1dc86a301c603fc209405f8dae021c09385fd014e017c085817280bf049c032802f01d2017a043c2d90e5a022c37e405f8f360b7402f402f85b21af40178727010e12fc02080e1024e0be437e800110de1b5c07e8823059e03cc03f81d3066e1e6c279805909a218c2017c2d9010e008c073804101c2174409386bd0dfa1cac0ac80010e460a5c22d86d704fe0b3c08880ff0f3e074c078871900c600bc0838805041d018e020838f07b61c9c1a28063065a0c3446940878d7a116c020812701c21b5c07e80870aea054a02fc059025a028c169840a80bb1e6c41a83a103c10106393804109aa033400d83b7024e038404982d90dfa041439680fb0e560af4347840303661db423680e301561044098805d07e2017c0a58364820b041400d40938e4e010426a81fb019a006c07085d1024e043c39680930e560af434781b308da038c20883f31069043e1db8379086a0e62020c6d7019a006c1db81270e4e038402082cf021e0514395893b0e59010636b811f024e006c02080e10e5a0334347840302b604ac395415b84fe0edc3cd83a500b21a9c051404181c2047c396801b057a01043cd411f819a006c09381058bd609641958343013e0d9207dc0e1019a049c2e880fb0f360e9402c81e9106a0414216808e8127038406683b70ba2049c0e583fd0f360e9403d88350aa210b404940cd8e4e049c00d80cd06d21cb41bc815b023e253a0adc727115e03360ad80cd0e59056e00d81270dae09fc1bc83c7088e01520a8c55104ed053e167827f0f3606043cf412184fe04820a6c3930681052e3028042828f09ac152414586f20692095c7271276038202ec131025601740b6408b81c21c9c14b808a81fb1cac00d86d7000a07dc07085ed0e4e03f40be871881fb006c167800f0e4e13c402780fc8187154403d40058e560384093872d00361b5c1908359076218f4002840301e61af40a2833307de030c0a3872300020c6c37e81510592076a0a3c859028d030e2da80c2828f053c1e241458036049c278814481e313a407884b708f2093c0a440b58c1602d4078824d0291000e00186c28287174414b80b3101904f642881f68253085c3c241278036091c0fb40cd819a1c9a090c4e9095503d63cf80f50525047e1708496810f09fc043411982320a14015411d933e047c30c41198612056c01541158f96026a085c10b00160aa40af410b80ba07141a540fd852e0e3415540f7809604ba051c12d014604c2073c727099e1caa070c0ad0035036e0e5843a819b033448181ab037610244a1876b002a0a22066c40f032902e607e81850055024614684e70282024202bc059026204a4025811508460d3402b821d001502de055812a816b140c280860a815f0b3c0ac817a814f0a9c0bc409f80ca012c096879a8127118c02885988123) (ReplayFast.packedGroup 6 0x13c0448005005d00ce4b080d90aea005a00cc001003200b619a872b00061ea40098313073e041442b808f07ee10a200cc0030f521cac189839f07fa05fc02880188057000c0a083e1030e18d4015402780261af4058876f03ed006613e819480071cb40098003081a21140814003802600cc36b8013000603640278041081a009c04c8018804f1cb400180010ba60f94009802d006a0b2c02585e901be08840c587970b8e233407f8045021a009c0878105002d00d636b8033881a1f3c37e877f000100b6009840d0082013c06c882900330064423872a8033000416782d9051a04e404d40038006004e39682d90dfa004c0168025003100c600082f70e55006600c80d90dad00b63968013005a04f4018872b05b200040fd82d10dfa0bdc08c402d8026006401680370dad00c6082803e805b00b400cc6d7076e0064395851f0faa02b200cc035073e0ff42858051024203f423183650faa0062016c6d700020edc018872b12b600b2018c031014600d2009c0330025012e16581ff08f900ce396804b05b204a401982b303ed00ce029872b0002130c28f86d700820b3c02782db0136094413c81330065014e36b8001020a0b3c027828d0229012e16c804a809b21bc37e404b80020364023c6fd10de1b5a01bc04103360b244bd88548017046c09880010236010401b82dd001609e4023821305b607e201bc04b0c0e0d8c02082a70f360a2c31c837105ad00ce2a2800080270b6437e872d0d7a03e401286d7000e25240538001033609fc02082db00261e6a003c19b008203ec003402590de0002009c1f90c71004606683648003006c16c800080070044396400180360004001801308660004001837909ea0092017c0a10181009600080030047015400ec3790bfa018c2eb4013803600361bc80d0800700040068013003a1cb400d8003002d0076009800d0e5a000437e801b01221cac0d3801b005e0bba009c00d0002004c00e872c803f028c093401d8036005c1fe814b0866072c05180cb0b39005e36b835d0e55004e396801b001a00040bb86fd00260bbc21b82cf07fa0a340ce817900b5004e13f819b02ee1bf417782cf01ba0862006c01b001a02b2001c14b00060092006c01b004610cc00083b705f2004c01186030dfa1cb436b87190bda1374026872b003a015c0068111002e03a426e8123052e1e7c14981d5019e00dc029401787b2137401981b1040a1db400b83470af601ea006c5ed02da1c8c1f18571001a007a01bc68b09ba17b4095864d0b5a025c1d7805902de1e3c01b814c80a7196c338866102e200dc1c9826b028e020428e8052803f03a407a819f05261db42da805d018a068c05d8109003e038a006c571001a067c02ec5c3076a029c005405986ce14744a4868f014e100c03e800a80af1b5c37e86030d7a02cc0768056809b052c1fe81cb0146010e42d859680630ff406d40138036008c21986030002004c39687a9003a010c0b2816906ca030c0184043876e017201fc3fd073e072c051859c8027008c00986fd05e61af2011c0230035009601f85b102da0404075817b004900fe06a816d020203ac0264023815a006c0008023007e010c39640578f360a4c3138073047a031a021c9610faa1cac28583fd0196068201fc01d00c9008e00d8023015900b613f80950055008e00d80570002008c01a8442805325843964023805a007607d811f06ca059404f401382da057c0ae860b02b6062405381ef0b6204fc14e40018002006a007c0ef0bfa018c09a811c800f017c0704003820202e4148802a800302b400d80030046018c37e80990e560a5c2b88001033200a438c878507b6135c1c780070dad000637e82970002008c395809905f217f4031803f00261c641ed84d7071e04ec00e86d702461874201868308a610c40218785001d010e1e6806c801f18240b9809d09fa00dc25c818d001d00fe37e82970002008c395809905f217f403186bd01921874201801d0dae0584091871911ca1a0c0b3809c803b018c07240038006006a009c06b02c1000e00980030e5a1bf414b83ed0dfa0a5c41482ad015602ba009c0610007000c0c8809900b20eec00180430e5a01942e885ed10521bf438c86d702b202fc26e801d0e56076403b813b071e048c01f8012803b0a5c00e405980060644001804300ca174437e86bd0dae0a5c02c4065833609fc0dc8196808701942d8804302ba066c13f81970462017c1ad4065836a058202bc9990e59000e001872d0bda20a40ac804b0dfa0a5c30782ad080602da00ec14b0396049c0d1879b055e02ac02b40038006100c2178061000605ac1fb83f90ba200740c9802d035e1bf410b8059816609c2016c19b04fe08dc02c879a803b01941b1857101160b4406b839907de1adc0a981cb0f360b74479805680070184001802d0c0e0072016c50b0faa045a014c16d02be02d200ec3b30ae2000c051815306c605b401485b700fe03c408382db013e02d40a480bd07de12bc258801d04ea01c401682d1048a0e64042822e805b0ecc1de802d00161a7c20083c3015100a61d985710006028c0a9816d0b9606043da802905a205741f7801d04ea019c414894f0d861b8c4038144805305b40c18069124200a43ed80f680c300f43964003836e042c03085b10b6e000a01ec0f90d79000e00182db0079))) (q (q (ReplayFast.packedGroup 4 0x2e002872b0dae0a3404983fd00421cb4004c0010ba617b43ea850b0085001600280ac800f000c395828d001d001616c800700c60024008800b000a1caa008c001059e004c00187190dfa132400880178336053a009c00100061cac049863d010e00ec146859d06ee0232008c0010aae0e3c262858304ae148413288ec80130004003800900061c6437e86d70d7a002c01c81ad0021002600380090002000c37e83ef02ae0262003c001008e1cb4009803d12c2001a009c0010e5a000c2f6827f10fa003e0cd872b0126007a003c72b051a024c16786fd0f3e074c43082108007000c09b82d9000e000c00781ab0866000c0d9800f8026002c02086fd0132029414b83e501560aac03781a304f212aa003c2d90006008c35e80070206000c0038125001d001e16c809907760b64003401181a218f43954009834a1caa003c0130012001c005c0010dae0bdc37e40078006018c020800700221aec005801702aa0d94066811310c2039a00bc5fd00c6187409680f306c9004600383370002130c37e80a5104206a41c3868d0652034a003c0410006050c0c2800701060042009c72b0006018c002c63d010e1eba001c72d004e006416c802b0aea004c00b80010006063c3d4801300820b3c002402b800200ac0164019804e004c0198018800b) (ReplayFast.packedGroup 3 0x3c00b86d4801f002400084c3000601d400c8000800f001400580110012258400340098002174c395802100121b8c049828d05b20b3c38382170556068c43882108013000439583fd000e063c2e9800300121b541ec8327108a100c17680150da201e4216863b08c500261fe8093051a0022003c00d000e003c0094007800e1b5a00ac7d50a52247442288210ede06a400a841080331c8400bc32701a5002e002800b0aea004400c86d902c6005c21b80750e6d00661f181f702ae0002009c2d90dc6005c38340118002002c002801100261af405882ad0b4e21f2009c01d00510046002800b001a1cb4007c95b0001)) (q (ReplayFast.packedGroup 2 0x2e16c87068013002400380050002003c00581ad05561cac1fe866f042d002e00085ed0ba61cac000800b0099002600080070012003e17b81f68013001c09e82d90011002e05183fd05c6215431383a502a1002600381fb000a0b4400480310e0900261fe8404800f000400280030016004400484c3000e) (q (ReplayFast.packedGroup 1 0x8142c1857f0a16000c19d80d28007000c390806305e90036000800b0aae07ec00682d90091002e007800b026e1d3a005c02110a2002a007c00d004a) (ReplayFast.packedGroup 0 0x6c0568001000a001c26580090016155c006825f035a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447921 : (runProg 6 (evenMask 217) (s2447921,get4 s2447921 0) p2447921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h58 h60 h64 h90 h93 h94 h95 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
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
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2447921 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z994 u28 28) u148 148),Z2325,(R u121 Z3143 121)⟩,⟨(R Z360 u136 136),Z1220,Z2548,Z3551⟩,⟨Z588,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),Z4044⟩,⟨Z795,(R u101 Z1939 101),(R Z2882 u184 184),Z795⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1067 93),Z2375,Z3211⟩,⟨(R u65 Z415 65),(R u121 (R u93 Z1274 93) 121),Z2593,Z3746⟩,⟨Z665,(R (R Z1762 u97 97) u106 106),Z2769,Z4112⟩,⟨Z859,Z2055,(R u57 Z2922 57),Z859⟩⟩,⟨⟨Z179,(R u95 (R u71 Z1163 71) 95),Z2414,Z3310⟩,⟨(R (R Z491 u90 90) u106 106),(R u95 Z1378 95),Z2651,Z3956⟩,⟨(R u71 Z736 71),(R Z1841 u164 164),Z2793,Z4153⟩,⟨Z894,(R Z2195 u171 171),(R u121 Z2939 121),Z894⟩⟩,⟨⟨(R Z295 u69 69),Z1196,Z2483,Z3385⟩,⟨Z532,(R u95 Z1584 95),Z2676,Z3995⟩,⟨Z773,(R u101 Z1892 101),(R Z2829 u39 39),Z773⟩,⟨(R Z940 u3 3),Z2254,(R u121 Z3036 121),(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1004,Z2339,Z3158⟩,⟨(R u71 Z365 71),Z1224,(R (R Z2565 u58 58) u178 178),Z3644⟩,⟨Z594,(R Z1658 u94 94),Z2748,Z4049⟩,⟨Z800,Z2011,Z2888,Z800⟩⟩,⟨⟨(R u65 Z70 65),Z1108,(R Z2380 u106 106),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z436,(R u121 (R u93 Z1280 93) 121),(R Z2616 u179 179),Z3816⟩,⟨(R Z699 u94 94),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2773,(R (R Z4135 u42 42) u106 106)⟩,⟨(R u26 Z869 26),(R Z2061 u103 103),(R u57 Z2927 57),(R u26 Z869 26)⟩⟩,⟨⟨Z184,(R u71 Z1171 71),Z2421,Z3318⟩,⟨Z499,Z1425,(R u60 Z2655 60),Z3972⟩,⟨(R u71 Z746 71),Z1847,Z2797,Z4158⟩,⟨Z906,Z2219,(R u121 Z2944 121),Z906⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1200,Z2488,Z3412⟩,⟨Z546,(R u95 Z1589 95),Z2683,Z4005⟩,⟨Z777,(R u37 Z1906 37),Z2837,Z777⟩,⟨Z948,(R (R Z2270 u106 106) u124 124),(R u121 Z3041 121),Z948⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1018,(R Z2351 u42 42),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z369 71),Z1228,Z2579,Z3663⟩,⟨Z598,(R (R Z1734 u33 33) u42 42),Z2757,Z4074⟩,⟨Z804,Z2029,Z2900,Z804⟩⟩,⟨⟨Z155,(R Z1124 u94 94),Z2385,Z3292⟩,⟨(R u26 Z452 26),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2642,Z3824⟩,⟨(R Z704 u94 94),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2781,Z4141⟩,⟨(R u26 Z878 26),(R (R Z2086 u33 33) u42 42),(R u121 Z2931 121),(R u26 Z878 26)⟩⟩,⟨⟨(R Z188 u67 67),Z1182,Z2444,Z3324⟩,⟨(R Z514 u3 3),(R (R Z1444 u90 90) u124 124),Z2660,Z3982⟩,⟨Z758,Z1865,Z2806,Z4164⟩,⟨(R Z916 u90 90),Z2223,(R u60 (R u57 Z3000 57) 60),(R Z916 u90 90)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1205,(R Z2511 u33 33),Z3471⟩,⟨(R (R Z569 u28 28) u140 140),(R u95 (R u93 Z1594 93) 95),Z2692,Z4011⟩,⟨Z781,(R u37 Z1911 37),(R Z2857 u103 103),Z781⟩,⟨Z958,Z2276,(R u57 Z3111 57),Z958⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1022,Z2365,(R Z3207 u94 94)⟩,⟨(R u1 Z389 1),(R u57 (R u26 Z1244 26) 57),Z2589,Z3670⟩,⟨(R u93 Z641 93),Z1754,Z2765,(R (R Z4105 u42 42) u106 106)⟩,⟨(R u65 Z847 65),(R Z2034 u39 39),Z2909,(R u65 Z847 65)⟩⟩,⟨⟨Z161,(R u7 Z1135 7),Z2394,Z3300⟩,⟨Z467,(R (R Z1365 u28 28) u155 155),Z2646,Z3868⟩,⟨(R u7 Z716 7),Z1822,Z2788,Z4147⟩,⟨(R u26 Z882 26),(R (R Z2112 u97 97) u106 106),(R u121 Z2935 121),(R u26 Z882 26)⟩⟩,⟨⟨Z287,Z1187,(R (R Z2461 u64 64) u176 176),Z3353⟩,⟨Z523,(R u95 (R u93 Z1580 93) 95),(R u60 Z2665 60),Z3991⟩,⟨Z768,Z1870,Z2813,Z768⟩,⟨Z924,(R u60 Z2231 60),(R u57 Z3011 57),Z924⟩⟩,⟨⟨(R u7 Z341 7),Z1213,(R u121 Z2525 121),Z3505⟩,⟨Z579,Z1606,(R Z2698 u124 124),Z4035⟩,⟨Z788,(R u101 Z1934 101),Z2863,Z788⟩,⟨(R Z969 u67 67),(R u101 Z2307 101),(R u121 Z3136 121),(R Z969 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z995 u28 28) u148 148),Z2329,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z361 71),Z1221,Z2560,Z3613⟩,⟨Z591,(R u95 Z1637 95),(R u101 Z2732 101),Z4045⟩,⟨Z796,(R u101 Z1940 101),(R (R Z2884 u64 64) u184 184),Z796⟩⟩,⟨⟨(R u65 Z67 65),(R Z1072 u69 69),(R Z2376 u106 106),Z3225⟩,⟨(R u65 Z418 65),(R u121 Z1276 121),Z2594,Z3749⟩,⟨Z682,(R (R Z1763 u97 97) u106 106),Z2770,(R (R Z4132 u42 42) u106 106)⟩,⟨Z864,Z2056,(R u57 Z2923 57),Z864⟩⟩,⟨⟨Z181,(R u71 Z1165 71),Z2415,(R Z3311 u124 124)⟩,⟨(R (R Z492 u90 90) u106 106),(R u95 Z1384 95),(R u60 Z2652 60),Z3958⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z1842 u164 164),Z2794,Z4154⟩,⟨Z897,Z2214,(R u121 Z2940 121),Z897⟩⟩,⟨⟨(R Z296 u69 69),Z1197,Z2485,Z3386⟩,⟨Z535,(R u95 Z1585 95),Z2677,Z3997⟩,⟨Z774,(R u101 Z1901 101),Z2833,Z774⟩,⟨(R Z943 u3 3),Z2256,(R u121 Z3037 121),(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1007,Z2343,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),Z1225,(R (R Z2567 u58 58) u178 178),Z3645⟩,⟨Z595,Z1712,Z2753,(R (R Z4070 u42 42) u106 106)⟩,⟨Z801,Z2025,Z2889,Z801⟩⟩,⟨⟨(R u65 Z71 65),Z1115,(R Z2381 u106 106),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z440,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2618 u179 179),Z3820⟩,⟨(R Z701 u94 94),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2776,(R (R Z4136 u42 42) u106 106)⟩,⟨(R u26 Z873 26),(R u57 Z2076 57),(R u57 Z2928 57),(R u26 Z873 26)⟩⟩,⟨⟨Z185,(R u95 (R u71 Z1172 71) 95),(R Z2432 u103 103),Z3319⟩,⟨Z503,Z1426,(R u60 Z2656 60),Z3973⟩,⟨(R u95 (R u71 Z748 71) 95),Z1850,Z2798,Z4160⟩,⟨Z909,Z2220,(R u121 Z2945 121),Z909⟩⟩,⟨⟨(R u71 Z320 71),Z1201,(R u57 Z2490 57),Z3424⟩,⟨Z547,(R u95 (R u93 Z1590 93) 95),Z2685,(R (R Z4008 u42 42) u106 106)⟩,⟨Z778,(R u37 Z1907 37),Z2839,Z778⟩,⟨Z950,(R (R Z2272 u106 106) u124 124),Z3105,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1019,(R Z2354 u42 42),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),Z1233,Z2584,Z3665⟩,⟨(R u93 Z628 93),(R (R Z1737 u33 33) u42 42),Z2758,Z4075⟩,⟨(R u1 Z814 1),Z2030,Z2901,(R u1 Z814 1)⟩⟩,⟨⟨Z157,(R Z1126 u94 94),Z2388,Z3294⟩,⟨(R u26 Z454 26),Z1341,Z2643,Z3825⟩,⟨Z705,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2783,Z4142⟩,⟨(R u26 Z879 26),(R u121 Z2102 121),(R u121 Z2932 121),(R u26 Z879 26)⟩⟩,⟨⟨(R Z272 u5 5),Z1183,(R (R Z2456 u64 64) u176 176),Z3327⟩,⟨(R Z515 u3 3),(R u95 (R u93 Z1487 93) 95),(R u60 Z2661 60),Z3984⟩,⟨Z761,Z1867,Z2807,Z4167⟩,⟨Z917,Z2228,(R u60 (R u57 Z3001 57) 60),Z917⟩⟩,⟨⟨Z334,Z1209,(R u121 Z2516 121),Z3472⟩,⟨(R (R Z572 u28 28) u140 140),(R u95 (R u93 Z1595 93) 95),(R Z2694 u124 124),Z4013⟩,⟨Z782,(R u37 Z1913 37),(R Z2858 u103 103),Z782⟩,⟨(R Z964 u67 67),(R u37 Z2278 37),(R u57 Z3116 57),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u93 Z1051 93),Z2369,(R Z3208 u94 94)⟩,⟨(R u1 Z395 1),(R u57 (R u26 Z1245 26) 57),Z2590,Z3689⟩,⟨(R u93 Z644 93),Z1757,Z2766,Z4106⟩,⟨(R u65 Z849 65),Z2049,Z2910,(R u65 Z849 65)⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1139 7),Z2401,Z3304⟩,⟨Z477,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2647,Z3943⟩,⟨(R u7 Z720 7),Z1825,Z2790,Z4148⟩,⟨(R u26 Z884 26),Z2170,(R u121 Z2936 121),(R u26 Z884 26)⟩⟩,⟨⟨Z288,Z1191,Z2463,Z3375⟩,⟨Z525,(R u95 (R u93 Z1581 93) 95),Z2666,Z3992⟩,⟨Z770,(R u37 Z1875 37),Z2815,Z770⟩,⟨Z926,(R u60 Z2240 60),(R u57 Z3012 57),Z926⟩⟩,⟨⟨(R u7 Z342 7),Z1215,(R u121 Z2529 121),Z3545⟩,⟨Z581,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z2699 u124 124),Z4038⟩,⟨Z790,(R u101 Z1936 101),Z2869,Z790⟩,⟨Z970,(R u101 Z2311 101),(R u121 Z3137 121),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z996 u28 28) u148 148),Z2332,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z362 71),Z1222,(R (R Z2562 u58 58) u178 178),Z3632⟩,⟨Z592,(R u95 Z1638 95),(R u101 Z2736 101),Z4046⟩,⟨Z798,(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184),Z798⟩⟩,⟨⟨(R u65 Z68 65),Z1076,(R Z2377 u106 106),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z421 65),(R u121 Z1277 121),Z2613,Z3756⟩,⟨Z683,Z1765,Z2771,(R (R Z4133 u42 42) u106 106)⟩,⟨(R u26 Z866 26),Z2057,(R u57 Z2924 57),(R u26 Z866 26)⟩⟩,⟨⟨Z182,(R u71 Z1167 71),Z2418,(R Z3315 u124 124)⟩,⟨Z493,(R u95 Z1386 95),Z2653,Z3968⟩,⟨(R u71 Z742 71),(R Z1843 u164 164),Z2795,Z4156⟩,⟨Z902,Z2217,(R u121 Z2942 121),Z902⟩⟩,⟨⟨(R Z298 u69 69),Z1198,Z2486,Z3388⟩,⟨(R Z540 u67 67),(R u95 Z1586 95),Z2679,Z3998⟩,⟨Z775,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2834,Z775⟩,⟨Z945,Z2258,(R u121 Z3039 121),Z945⟩⟩⟩,⟨⟨⟨Z35,Z1008,Z2345,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),Z1226,Z2573,Z3651⟩,⟨Z596,Z1724,Z2754,Z4072⟩,⟨Z802,Z2026,Z2890,Z802⟩⟩,⟨⟨Z87,Z1121,Z2382,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨(R u26 Z443 26),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2639,Z3821⟩,⟨(R Z702 u94 94),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2778,(R (R Z4138 u42 42) u106 106)⟩,⟨(R u26 Z875 26),(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u26 Z875 26)⟩⟩,⟨⟨Z186,(R u71 Z1174 71),Z2435,Z3321⟩,⟨Z509,Z1428,Z2657,Z3975⟩,⟨(R u71 Z749 71),Z1854,Z2799,Z4161⟩,⟨(R Z912 u90 90),Z2221,(R u121 Z2977 121),(R Z912 u90 90)⟩⟩,⟨⟨(R u71 Z321 71),Z1202,(R u57 Z2493 57),Z3427⟩,⟨Z548,(R u95 (R u93 Z1591 93) 95),Z2686,Z4009⟩,⟨Z779,(R u37 Z1908 37),Z2843,Z779⟩,⟨Z952,(R (R Z2273 u106 106) u124 124),(R u57 Z3106 57),Z952⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1020,Z2358,Z3205⟩,⟨Z386,Z1235,Z2585,Z3666⟩,⟨(R u93 Z631 93),Z1750,Z2762,Z4077⟩,⟨(R u65 Z840 65),Z2031,Z2906,(R u65 Z840 65)⟩⟩,⟨⟨Z158,(R Z1127 u94 94),Z2389,Z3298⟩,⟨(R u26 Z457 26),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2644,Z3854⟩,⟨(R u7 Z710 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2784,Z4143⟩,⟨Z880,(R u121 Z2106 121),(R u121 Z2933 121),Z880⟩⟩,⟨⟨Z284,Z1184,(R (R Z2458 u64 64) u176 176),Z3328⟩,⟨(R Z519 u3 3),(R u95 (R u93 Z1489 93) 95),(R u60 Z2662 60),Z3987⟩,⟨Z764,Z1868,Z2808,Z764⟩,⟨Z919,(R u60 Z2229 60),(R u60 (R u57 Z3003 57) 60),Z919⟩⟩,⟨⟨(R u7 Z339 7),Z1210,(R u121 Z2519 121),Z3488⟩,⟨Z574,(R u95 Z1597 95),(R Z2695 u124 124),Z4015⟩,⟨Z785,(R u101 Z1932 101),Z2859,Z785⟩,⟨(R Z966 u67 67),(R u37 Z2281 37),(R u57 Z3117 57),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u93 Z1054 93),Z2370,(R Z3209 u94 94)⟩,⟨(R u1 Z396 1),(R u57 Z1250 57),Z2591,Z3691⟩,⟨(R Z647 u69 69),(R (R Z1759 u97 97) u106 106),Z2767,Z4108⟩,⟨(R u65 Z851 65),Z2051,Z2911,(R u65 Z851 65)⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1148 7),Z2409,Z3305⟩,⟨(R (R Z489 u90 90) u106 106),(R u95 Z1372 95),Z2648,(R (R Z3951 u42 42) u106 106)⟩,⟨(R u7 Z723 7),Z1831,Z2791,Z4149⟩,⟨Z887,(R Z2191 u171 171),(R u121 Z2937 121),Z887⟩⟩,⟨⟨Z290,Z1193,Z2472,Z3382⟩,⟨Z526,(R u95 (R u93 Z1582 93) 95),(R u60 Z2667 60),Z3993⟩,⟨Z771,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2817,Z771⟩,⟨Z932,Z2241,(R u57 Z3014 57),Z932⟩⟩,⟨⟨(R u7 Z343 7),Z1217,(R u121 Z2532 121),Z3547⟩,⟨Z586,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2700,(R (R Z4041 u42 42) u106 106)⟩,⟨Z791,(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184),Z791⟩,⟨Z971,(R u101 Z2313 101),(R u121 (R u93 Z3138 93) 121),Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z999,Z2333,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z364 71),Z1223,(R (R Z2563 u58 58) u178 178),Z3635⟩,⟨Z593,(R u95 Z1639 95),(R u101 Z2742 101),Z4048⟩,⟨Z799,Z1957,Z2886,Z799⟩⟩,⟨⟨(R u65 Z69 65),Z1089,(R Z2378 u106 106),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1279 93) 121),(R Z2615 u179 179),Z3769⟩,⟨Z685,Z1773,Z2772,(R (R Z4134 u42 42) u106 106)⟩,⟨Z868,(R Z2059 u103 103),(R u57 Z2925 57),Z868⟩⟩,⟨⟨Z183,(R u95 (R u71 Z1169 71) 95),Z2420,Z3317⟩,⟨Z496,Z1391,Z2654,(R (R Z3971 u42 42) u106 106)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z1844 u164 164),Z2796,Z4157⟩,⟨Z903,Z2218,(R u121 Z2943 121),Z903⟩⟩,⟨⟨(R u7 Z304 7),Z1199,Z2487,Z3390⟩,⟨(R Z544 u67 67),(R u95 Z1588 95),Z2680,Z4002⟩,⟨Z776,Z1905,Z2836,Z776⟩,⟨Z947,Z2267,(R u121 Z3040 121),Z947⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1017,Z2349,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),Z1227,Z2578,Z3661⟩,⟨Z597,Z1728,Z2755,Z4073⟩,⟨Z803,Z2028,Z2899,Z803⟩⟩,⟨⟨Z141,(R Z1123 u94 94),Z2383,Z3258⟩,⟨(R u26 Z446 26),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2641,Z3823⟩,⟨(R Z703 u94 94),Z1799,Z2780,(R (R Z4139 u42 42) u106 106)⟩,⟨Z877,(R u57 Z2083 57),(R u121 Z2930 121),Z877⟩⟩,⟨⟨Z187,(R u95 (R u71 Z1175 71) 95),Z2439,Z3322⟩,⟨Z512,Z1437,(R u60 Z2658 60),Z3979⟩,⟨(R u95 (R u71 Z751 71) 95),Z1859,Z2803,Z4163⟩,⟨(R Z914 u90 90),Z2222,(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z914 u90 90)⟩⟩,⟨⟨(R u71 Z330 71),Z1203,(R u57 Z2497 57),Z3469⟩,⟨Z557,(R u95 (R u93 Z1592 93) 95),Z2689,Z4010⟩,⟨Z780,(R u37 Z1910 37),(R Z2856 u103 103),Z780⟩,⟨Z956,(R (R Z2275 u106 106) u124 124),(R u57 Z3110 57),Z956⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1021,Z2359,(R Z3206 u94 94)⟩,⟨Z387,(R u57 (R u26 Z1239 26) 57),Z2588,Z3668⟩,⟨(R u93 Z635 93),Z1751,Z2764,Z4078⟩,⟨(R u65 Z843 65),(R Z2033 u39 39),Z2907,(R u65 Z843 65)⟩⟩,⟨⟨Z160,(R Z1128 u94 94),Z2392,Z3299⟩,⟨(R Z462 u42 42),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2645,Z3866⟩,⟨(R u7 Z714 7),Z1818,Z2786,Z4145⟩,⟨(R u26 Z881 26),(R u121 Z2109 121),(R u121 Z2934 121),(R u26 Z881 26)⟩⟩,⟨⟨Z285,Z1186,(R (R Z2460 u64 64) u176 176),Z3351⟩,⟨Z522,(R (R u93 Z1498 93) u94 94),(R u60 Z2664 60),(R (R Z3990 u42 42) u106 106)⟩,⟨Z765,Z1869,Z2811,Z765⟩,⟨Z922,Z2230,(R u57 Z3010 57),Z922⟩⟩,⟨⟨(R u7 Z340 7),Z1212,(R u121 Z2523 121),Z3500⟩,⟨Z576,(R u95 Z1604 95),(R Z2697 u124 124),Z4016⟩,⟨Z787,(R u101 Z1933 101),Z2862,Z787⟩,⟨(R Z968 u67 67),(R u101 Z2304 101),(R u121 Z3132 121),(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u93 Z1058 93),Z2371,(R Z3210 u94 94)⟩,⟨(R u1 Z401 1),(R u57 Z1251 57),Z2592,Z3703⟩,⟨Z652,(R (R Z1760 u97 97) u106 106),Z2768,Z4109⟩,⟨(R u65 Z853 65),Z2054,(R u57 Z2919 57),(R u65 Z853 65)⟩⟩,⟨⟨Z178,(R u71 Z1161 71),Z2411,Z3306⟩,⟨(R (R Z490 u90 90) u106 106),(R u95 Z1373 95),(R u60 Z2649 60),Z3952⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1839 u164 164),Z2792,Z4152⟩,⟨Z891,(R Z2193 u171 171),(R u121 Z2938 121),Z891⟩⟩,⟨⟨Z293,Z1195,Z2476,Z3384⟩,⟨Z529,(R u95 (R u93 Z1583 93) 95),Z2674,Z3994⟩,⟨Z772,(R u101 Z1891 101),Z2824,Z772⟩,⟨Z935,(R u60 Z2242 60),(R u57 Z3015 57),Z935⟩⟩,⟨⟨(R u7 Z344 7),Z1219,Z2541,Z3548⟩,⟨Z587,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u37 Z2703 37),Z4042⟩,⟨Z794,(R u101 Z1938 101),(R (R Z2881 u64 64) u184 184),Z794⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z2317 101),(R u121 Z3142 121),(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447921 ok2447921)
