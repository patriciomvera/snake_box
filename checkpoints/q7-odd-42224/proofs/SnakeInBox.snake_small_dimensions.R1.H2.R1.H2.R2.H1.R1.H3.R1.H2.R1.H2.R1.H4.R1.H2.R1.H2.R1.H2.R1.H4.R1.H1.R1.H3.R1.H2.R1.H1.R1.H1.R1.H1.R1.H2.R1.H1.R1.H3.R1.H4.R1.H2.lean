import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227767363) (lf 155653) (lf 155653)) (lf 3020234789) (lf 745549) (lf 8523817079)) (node (lf 1140957193) (lf 486415151055323172) (lf 46734747664404) (lf 3178773)) (node (lf 18143619751945) (lf 3557179412) (lf 51132995575837) (lf 12885426183)) (node (lf 12819112095) (lf 140200686117047) (lf 64878098825254) (lf 126455112319016))) (node (node (node (lf 319495) (lf 14362992726) (lf 319495) (lf 319495)) (lf 56627600613411) (lf 6241755205) (lf 1810621)) (node (lf 14027202705) (lf 3154468903) (lf 122060287959238) (lf 3178801)) (node (lf 972865490711117960) (lf 104465886920854) (lf 8265136760400524181660) (lf 16644104312)) (node (lf 35736342732825) (lf 35738289045536) (lf 7449976939) (lf 139649520484396))) (node (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 1695823) (lf 2089209)) (node (lf 29139004497941) (lf 35737416622125) (lf 136904298930389) (lf 3178833)) (node (lf 18143888236565) (lf 103916399665325) (lf 140202699612319) (lf 123155503644696)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 15906726061) (lf 1491011))) (node (node (lf 112160656195725) (lf 32438613270563) (lf 6510223377) (lf 3326211)) (node (lf 116558702772373) (lf 106114751783085) (lf 8255152219) (lf 3187075)) (node (lf 121506572181645) (lf 1564735) (lf 15101206689) (lf 123155772080156)) (node (lf 2886000675) (lf 44535120437257) (lf 1144045712696787118) (lf 117660227125306)))) (node (node (node (node (lf 1327238) (lf 16643981379) (lf 1327238) (lf 1327238)) (lf 29140078338053) (lf 1695949) (lf 8523800663)) (node (lf 3288473609) (lf 130304007577741) (lf 990910679573102740) (lf 3277079)) (node (lf 17593863946248) (lf 103915996881045) (lf 15101305051) (lf 13422878792)) (node (lf 14966579355) (lf 140200551866543) (lf 16040911047) (lf 12215222316))) (node (node (node (lf 1368199) (lf 15436734566) (lf 1368199) (lf 1368199)) (lf 10847144907794593103878) (lf 7315496973) (lf 69827243663423)) (node (lf 3422724115) (lf 7449468967) (lf 122060220711062) (lf 3350935)) (node (lf 32437539397651) (lf 279255615845777434) (lf 53332690034719) (lf 92369177608216)) (node (lf 53330676293661) (lf 12953575585) (lf 16040960235) (lf 12080144436))) (node (node (node (lf 756688309946753158) (lf 139653010145376) (lf 756688309946753158) (lf 756688309946753158)) (lf 22542538801160) (lf 909391) (lf 2040033)) (node (lf 46732801155093) (lf 4362477615) (lf 136903762026649) (lf 3277139)) (node (lf 3394345040695296950284) (lf 12685107373) (lf 53332690051153) (lf 92369446043676)) (node (lf 106113677893777) (lf 1630279) (lf 7449960551) (lf 14228570196))) (node (node (lf 253959) (lf 102816082665643) (lf 1008921229322190992) (lf 3227913)) (node (lf 17044108140563) (lf 106114751766673) (lf 4501428942933745877018) (lf 10469212167)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 1925283) (lf 94569274638376)) (node (lf 1351843) (lf 43985364615176) (lf 7315529777) (lf 139650460008506)))) (node (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 88253503491431971867082756) (lf 1925327) (lf 16712007896)) (node (lf 5436219409) (lf 8707709976289488486540) (lf 1761367) (lf 3277083)) (node (lf 119307280507029) (lf 12148048020) (lf 15101305045) (lf 14228185172)) (node (lf 1318945) (lf 9371810785588751483038) (lf 136904835915945) (lf 109962706092076))) (node (node (node (lf 40133852209157) (lf 17047347326) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 15906513101) (lf 572024230805094494)) (node (lf 1220629) (lf 16040468655) (lf 119311441764505) (lf 3211591)) (node (lf 10404369013426501148690) (lf 549471593488007194) (lf 69825364451415) (lf 102264782405656)) (node (lf 53330676293649) (lf 680003) (lf 1925291) (lf 116560312827956))) (node (node (lf 24740957888517) (lf 792726454291169416) (lf 1958095) (lf 3162371)) (node (lf 46732801122309) (lf 4362477613) (lf 9150593986187843240136) (lf 3211615)) (node (lf 414348759850450956) (lf 12953559221) (lf 53332622934096) (lf 102265050841116)) (node (lf 8265006124671624773784) (lf 98531217821735768159698950) (lf 7449927727) (lf 16644489336))) (node (node (lf 1302673) (lf 129205167038635) (lf 6107619411) (lf 3244301)) (node (lf 10256524826167014998022) (lf 3959857203) (lf 122060556427418) (lf 11543085063)) (node (lf 4228128799) (lf 11732417495893935505438) (lf 884772) (lf 105564391079976)) (node (lf 1351717) (lf 128107668906121) (lf 7248412720) (lf 13893107776)))) (node (node (node (node (lf 4630683653) (lf 139651399532616) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 5436448837) (lf 8255266875)) (node (lf 11879456905) (lf 3288719403) (lf 531476438915366934) (lf 3227943)) (node (lf 7969714099905612644488) (lf 12752183462) (lf 14832804045) (lf 15033491552)) (node (lf 35736342749209) (lf 35738289045536) (lf 136355080093864) (lf 117659287601196))) (node (node (node (lf 40134926082057) (lf 136353669906516) (lf 40134926082057) (lf 40134926082057)) (lf 8486285992611741450374) (lf 15906611405) (lf 572022031244836926)) (node (lf 29139004465171) (lf 12819226791) (lf 136903762043081) (lf 3195211)) (node (lf 120409073901723) (lf 855787295844155546) (lf 105785658223678075989245982) (lf 10201194520)) (node (lf 88521357631641) (lf 5704851525) (lf 7315742765) (lf 136351522422836))) (node (node (lf 95118293082253) (lf 1044931881915957384) (lf 6510223437) (lf 3252619)) (node (lf 117108525703317) (lf 3288670225) (lf 9150593986187708924056) (lf 3342687)) (node (lf 121506572230797) (lf 103915996946589) (lf 15101321437) (lf 10469629980)) (node (lf 1335331) (lf 1035945575865442438) (lf 110621361574202983892762670) (lf 109963645616186))) (node (node (lf 1695903) (lf 1053944579064422562) (lf 46734814781461) (lf 3244303)) (node (lf 118209782210711) (lf 3959840787) (lf 51133398294557) (lf 1490951)) (node (lf 6375596055) (lf 106115691405487) (lf 7248314404) (lf 13892911144)) (node (lf 29140078338083) (lf 8560262138234951729288) (lf 1007699) (lf 126456722931776))))) (node (node (node (node (node (lf 286739) (lf 14362001475) (lf 286739) (lf 286739)) (lf 29139809902597) (lf 876621) (lf 8121147495)) (node (lf 3288473613) (lf 3984712917445207425036) (lf 414377900465750036) (lf 3277077)) (node (lf 144128933447761928) (lf 29140413874196) (lf 105180088500219139439820828) (lf 12886007872)) (node (lf 14966595743) (lf 105015911309487) (lf 15638257863) (lf 136350717116456))) (node (node (node (lf 581639) (lf 15033172047) (lf 581639) (lf 581639)) (lf 56628003282983) (lf 7315497029) (lf 15839494332)) (node (lf 7674638256168252833928) (lf 4228243499) (lf 999917878962077846) (lf 3244351)) (node (lf 1269787) (lf 1531963) (lf 1826911) (lf 17046683655)) (node (lf 53328528777241) (lf 4362469408) (lf 8255299691) (lf 12215287860))) (node (node (node (lf 110511187435657) (lf 139652339056726) (lf 110511187435657) (lf 110511187435657)) (lf 26940786647049) (lf 663631) (lf 2089185)) (node (lf 46731190542357) (lf 3288719405) (lf 123709622493337) (lf 3244369)) (node (lf 51129505521691) (lf 103916399665309) (lf 8265145767599913156766) (lf 126454038577176)) (node (lf 88521223381137) (lf 117111747322053) (lf 15906480301) (lf 13423263816))) (node (node (lf 112161729937549) (lf 58827831877675) (lf 101553310987325458780586000) (lf 3350935)) (node (lf 116560313385109) (lf 106114751783081) (lf 6241869851) (lf 3219847)) (node (lf 6936696433977169445004) (lf 35738356244527) (lf 8302034753247350751392) (lf 126454307012636)) (node (lf 225203073663139875) (lf 43985364631620) (lf 7449976913) (lf 123157785346106)))) (node (node (node (node (lf 872488965) (lf 17046683715) (lf 872488965) (lf 872488965)) (lf 3557138469) (lf 1794253) (lf 7986798679)) (node (lf 5435957257) (lf 130303739076749) (lf 120960776315028) (lf 3326231)) (node (lf 17593863929864) (lf 103366241058964) (lf 14832853205) (lf 1695751)) (node (lf 12819095703) (lf 140200551866527) (lf 15503777959) (lf 102266124582956))) (node (node (node (lf 1630343) (lf 16643981391) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 3984911095072614285324) (lf 69827243532351)) (node (lf 5570207763) (lf 7449600047) (lf 123709622509781) (lf 3178821)) (node (lf 50031738724379) (lf 549473243359494186) (lf 69825498701911) (lf 94568200896536)) (node (lf 35736342700049) (lf 869299194305052832) (lf 1941739) (lf 109963242962996))) (node (node (node (lf 900803498022609030) (lf 136354877866086) (lf 900803498022609030) (lf 900803498022609030)) (lf 26391030841352) (lf 1712335) (lf 2040001)) (node (lf 29139004465157) (lf 35737416605737) (lf 136904298930377) (lf 3178845)) (node (lf 414348759850500116) (lf 12685107357) (lf 53332690051105) (lf 94568469331996)) (node (lf 123705863938193) (lf 56630687899719) (lf 8523735147) (lf 14362787926))) (node (node (lf 385055) (lf 129204361732267) (lf 5839167571) (lf 3326217)) (node (lf 47830433718291) (lf 106114751733905) (lf 14967087323) (lf 10470088732)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 15705358498) (lf 98967321215016)) (node (lf 11476983971) (lf 128107668906183) (lf 7382859856) (lf 12885450816)))) (node (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (lf 95119098552483) (lf 1925339) (lf 8523833451)) (node (lf 2951695242168969035784) (lf 8707709974640019669132) (lf 47834326425623) (lf 3178785)) (node (lf 119307280507017) (lf 103366241058964) (lf 123709890928797) (lf 14362001415)) (node (lf 18144022470681) (lf 9371810785588483047582) (lf 128108608430249) (lf 11543371820))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 14832738501) (lf 572024230805094462)) (node (lf 15944596496403) (lf 11745452199) (lf 123709622509769) (lf 3227975)) (node (lf 102815008792731) (lf 4501284809600976371738) (lf 69825364418591) (lf 105563317338136)) (node (lf 87045020344130017658339344) (lf 1613893) (lf 1941613) (lf 117659824472116))) (node (node (lf 42334217805837) (lf 1044931881915957412) (lf 1712209) (lf 3187075)) (node (lf 83417800140907063963435012) (lf 3288702993) (lf 8265118743802991411352) (lf 3244383)) (node (lf 88521223397525) (lf 106115557073053) (lf 53332622934048) (lf 105563585773596)) (node (lf 8265006124671624773776) (lf 127008023060679) (lf 8523735087) (lf 17047142526))) (node (node (lf 1433745) (lf 102816082649251) (lf 5839151123) (lf 3326221)) (node (lf 10256777031044682629126) (lf 3557187619) (lf 1810525) (lf 11543830572)) (node (lf 6375612447) (lf 11732696719620923834398) (lf 7248314404) (lf 11274838056)) (node (lf 24741763391523) (lf 8560262142083443769540) (lf 1007735) (lf 116561118134336)))) (node (node (node (node (lf 4630814725) (lf 14227767375) (lf 4630814725) (lf 4630814725)) (lf 94569275629730) (lf 6241787981) (lf 8255135803)) (node (lf 14026940553) (lf 3288719399) (lf 531472590289027094) (lf 3309863)) (node (lf 972865490711134356) (lf 12752183446) (lf 121510330736797) (lf 15435874311)) (node (lf 53328528793625) (lf 4362584112) (lf 128108541313192) (lf 123156845821996))) (node (node (node (lf 79790579942186610048679940) (lf 139652204838996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486322024707295297670) (lf 14832738445) (lf 17114718399)) (node (lf 46731190509587) (lf 16040452263) (lf 119311441666201) (lf 3244363)) (node (lf 119857371906203) (lf 103366643761306) (lf 123710025195735) (lf 13892780056)) (node (lf 106113677910173) (lf 4899512325) (lf 893005) (lf 139650057355316))) (node (node (lf 112710479126669) (lf 1044931881915941000) (lf 6510223433) (lf 3260675)) (node (lf 117110136316053) (lf 4362477585) (lf 1794139) (lf 3285391)) (node (lf 121508719730843) (lf 12685058221) (lf 15101321433) (lf 13892812828)) (node (lf 2617548835) (lf 1646665) (lf 140203773485287) (lf 12482895930))) (node (node (lf 1695919) (lf 1417261) (lf 51132995510293) (lf 3260687)) (node (lf 819742003801809030) (lf 1482805) (lf 53332555767885) (lf 1491079)) (node (lf 6375858207) (lf 106115691405471) (lf 1892455) (lf 116559507521576)) (node (lf 3020202019) (lf 8560262142083443769480) (lf 1007667) (lf 136352327729216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557105701) (lf 876635) (lf 8121147479)) (node (lf 5435957261) (lf 486415151055273996) (lf 50583239688212) (lf 3211543)) (node (lf 17593863946260) (lf 29140413874196) (lf 12839366271999406604316) (lf 1105987)) (node (lf 10671579287) (lf 105015911309471) (lf 15638257831) (lf 139649252048936))) (node (node (node (lf 1122439) (lf 15034081376) (lf 1122439) (lf 1122439)) (lf 10846892702916925472774) (lf 5167947789) (lf 2089087)) (node (lf 1543675923) (lf 7449468971) (lf 122060287959190) (lf 3277119)) (node (lf 17044376608787) (lf 34638576115755) (lf 53332690034775) (lf 17046757502)) (node (lf 35736342732817) (lf 12953575613) (lf 7449960491) (lf 102266661453876))) (node (node (node (lf 110512261177481) (lf 126458870415456) (lf 110512261177481) (lf 110512261177481)) (lf 216195324652584968) (lf 647239) (lf 2089153)) (node (lf 29138736029701) (lf 35737416622121) (lf 136903762026697) (lf 3342673)) (node (lf 51129505521685) (lf 12685107381) (lf 9371954918371161129118) (lf 136349643374616)) (node (lf 106113677893785) (lf 13691846853) (lf 130307833036972) (lf 1491023))) (node (node (lf 253969) (lf 32438747488291) (lf 114912724066449) (lf 3178761)) (node (lf 116560313417877) (lf 106114751766697) (lf 8255168603) (lf 10200743943)) (node (lf 8117414157133615939732) (lf 35738356244511) (lf 1925351) (lf 136349911810076)) (node (lf 11208532131) (lf 40136872591368) (lf 7449976881) (lf 126456320278586)))) (node (node (node (node (lf 1409359877) (lf 13893173320) (lf 1409359877) (lf 1409359877)) (lf 3020201989) (lf 1925325) (lf 2039929)) (node (lf 3288604689) (lf 6936768500368374268044) (lf 118761551593620) (lf 3195163)) (node (lf 88520954929301) (lf 12617949348) (lf 121510733455517) (lf 1695879)) (node (lf 14966579351) (lf 140200551833775) (lf 1071984270166769830) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 16644694136) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 14027432133) (lf 69826975227967)) (node (lf 1812127763) (lf 4058562945784431853606) (lf 119311441764553) (lf 3195205)) (node (lf 10404224882845128286226) (lf 549473243359494170) (lf 53332690001951) (lf 98966247473176)) (node (lf 53328528744465) (lf 565315) (lf 15906726059) (lf 12080242740))) (node (node (node (lf 900812294115631238) (lf 139653412798566) (lf 900812294115631238) (lf 900812294115631238)) (lf 26391030824968) (lf 1695943) (lf 1843393)) (node (lf 46731190509573) (lf 3288703017) (lf 123709622395033) (lf 3244381)) (node (lf 414348759850500108) (lf 106115557138605) (lf 53332689952801) (lf 98966515908636)) (node (lf 106113677861009) (lf 98530627489893313900199942) (lf 7449960495) (lf 15033876576))) (node (node (lf 647199) (lf 102815948431523) (lf 6107603027) (lf 3178765)) (node (lf 47830836387863) (lf 864788446912544936) (lf 14832853147) (lf 11274616839)) (node (lf 2214846491) (lf 69823216705583) (lf 7315431461) (lf 12215189544)) (node (lf 1368227) (lf 119310502125705) (lf 7382859824) (lf 109964048269376)))) (node (node (node (node (lf 4630618117) (lf 126457259802696) (lf 4630618117) (lf 4630618117)) (lf 99517145063587) (lf 128657491869900) (lf 8523833435)) (node (lf 10805715085) (lf 8707709976289488437388) (lf 52232641372183) (lf 3309861)) (node (lf 119307280490633) (lf 105015642742935) (lf 15101305037) (lf 14362402902)) (node (lf 35736342749213) (lf 1581121) (lf 136904835670185) (lf 13892943916))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 15906480325) (lf 572024230804963390)) (node (lf 29138736029715) (lf 12819226795) (lf 136904298930391) (lf 3342663)) (node (lf 120407194837147) (lf 104466222637226) (lf 105784551419033653416149022) (lf 10201096216)) (node (lf 87046200935750735069642768) (lf 46734412161093) (lf 893035) (lf 123157382692916))) (node (node (lf 9887797112474236461060) (lf 8560081976655523119240) (lf 53331750395977) (lf 3195139)) (node (lf 83418980732527781374738436) (lf 35737416572945) (lf 9150593986187843240088) (lf 3277151)) (node (lf 86322065875085) (lf 12953559213) (lf 53332622835744) (lf 10469531676)) (node (lf 8265006124671624741008) (lf 963883583378350214) (lf 69826438324327) (lf 105565599039546))) (node (node (lf 1695889) (lf 129205167022243) (lf 102157552558725185994768402) (lf 3162383)) (node (lf 100615985504407) (lf 3557187603) (lf 53332555817045) (lf 12080021511)) (node (lf 2080595991) (lf 11732696719070832476190) (lf 557092) (lf 109962437656616)) (node (lf 29139809902627) (lf 7969930299079227113608) (lf 974931) (lf 117660629778496)))) (node (node (node (node (lf 73735) (lf 14228774996) (lf 73735) (lf 73735)) (lf 1368103) (lf 7315529805) (lf 1941725)) (node (lf 11879587985) (lf 4228259887) (lf 531476438915268630) (lf 3326247)) (node (lf 972861642219094152) (lf 12282282134) (lf 14832803997) (lf 15436144742)) (node (lf 53330676293663) (lf 4362584096) (lf 136355079848104) (lf 126455380754476))) (node (node (node (lf 79791760533807327459983364) (lf 123159664394326) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 15906480269) (lf 17114587327)) (node (lf 46732801122323) (lf 16040583343) (lf 136903762043033) (lf 3260747)) (node (lf 119859250970779) (lf 106115557187757) (lf 140202833862871) (lf 116558433779736)) (node (lf 123705863954589) (lf 5704884293) (lf 892973) (lf 12483739706))) (node (node (lf 112711552868493) (lf 1400875) (lf 53331750363153) (lf 3285391)) (node (lf 117110136348821) (lf 91880723694654925561987088) (lf 6376104027) (lf 3309935)) (node (lf 88521223348365) (lf 12685058205) (lf 15101305049) (lf 116558702215196)) (node (lf 2885984291) (lf 44535120453701) (lf 140203773452463) (lf 13893058618))) (node (node (lf 927837191354318982) (lf 26941055082509) (lf 50583239802948) (lf 3293455)) (node (lf 963857191877664902) (lf 29140480991253) (lf 53332555767837) (lf 12482723847)) (node (lf 10805829787) (lf 106115691372719) (lf 64878568857670) (lf 117659019165736)) (node (lf 3557072931) (lf 8560262142083443753096) (lf 679987) (lf 139650862661696))))) (node (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 2751766533) (lf 12175328519692063703106) (lf 8523800679)) (node (lf 2214731785) (lf 130303739125901) (lf 120960776315076) (lf 3227927)) (node (lf 13745371906056) (lf 3557064724) (lf 12839352759550854397980) (lf 13422362631)) (node (lf 12819095707) (lf 140200551866551) (lf 128108608413863) (lf 98967589650476))) (node (node (node (lf 1237127) (lf 15435874383) (lf 1237127) (lf 1237127)) (lf 10847144904496058220550) (lf 7315628109) (lf 69827243663455)) (node (lf 1812111379) (lf 4228243495) (lf 118761685827734) (lf 3309887)) (node (lf 32437673631771) (lf 67624193450011) (lf 69825498701915) (lf 85772107743256)) (node (lf 53328528777233) (lf 12953575601) (lf 549499634927362090) (lf 105565196386356))) (node (node (node (lf 110512261243017) (lf 136354475212896) (lf 110512261243017) (lf 110512261243017)) (lf 26391030841380) (lf 778319) (lf 17114800353)) (node (lf 46730922074117) (lf 3288719401) (lf 119311307448473) (lf 3227987)) (node (lf 144131132739452940) (lf 103916399599773) (lf 1843297) (lf 139648178307096)) (node (lf 123705863938201) (lf 14228750533) (lf 1957999) (lf 1695926))) (node (node (lf 385041) (lf 10994736874783114616866) (lf 123709085524113) (lf 3211529)) (node (lf 1237015) (lf 97318390276241) (lf 6376087579) (lf 10201653272)) (node (lf 8117414157133615939724) (lf 69823350956091) (lf 1892515) (lf 139648446742556)) (node (lf 11476967587) (lf 43985364631560) (lf 7449747505) (lf 136351925076026)))) (node (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (lf 3557072901) (lf 1794255) (lf 16712016089)) (node (lf 5436088337) (lf 8707709976289488486564) (lf 120960574849172) (lf 3244315)) (node (lf 84122774184073) (lf 12617949332) (lf 14832853149) (lf 14227767303)) (node (lf 14966841503) (lf 140200551833759) (lf 136904835915977) (lf 11543273516))) (node (node (node (lf 22541666164741) (lf 17046683727) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 14832771277) (lf 69826438225983)) (node (lf 3422740499) (lf 12819243183) (lf 136903762043093) (lf 3227973)) (node (lf 10404368998033204142098) (lf 549473243359428634) (lf 69825498701855) (lf 12215058456)) (node (lf 53330676293657) (lf 581699) (lf 16040943787) (lf 13893009460))) (node (node (node (lf 1155085) (lf 139654620758136) (lf 1155085) (lf 1155085)) (lf 128104447402121) (lf 1827023) (lf 139654621561024)) (node (lf 46732801187861) (lf 35737416605713) (lf 136903761928345) (lf 3277149)) (node (lf 414347110381682700) (lf 106115557138589) (lf 53332555735073) (lf 12215091228)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 8523735143) (lf 15436529766))) (node (node (lf 9961593105864873607174) (lf 129204227498147) (lf 5704933395) (lf 3195149)) (node (lf 47830836371475) (lf 864788446778294416) (lf 14967070875) (lf 11275395112)) (node (lf 2214846487) (lf 69823216705567) (lf 884804) (lf 102265856147496)) (node (lf 1400995) (lf 128106595147913) (lf 7382630448) (lf 12885549120)))) (node (node (node (node (lf 2483200005) (lf 136352864600136) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 1679437) (lf 8523833403)) (node (lf 10805715081) (lf 1433647) (lf 531476438915366982) (lf 3211559)) (node (lf 720660063086346376) (lf 104465886920854) (lf 15101304989) (lf 15033171975)) (node (lf 53328528793629) (lf 35738356162593) (lf 136355080093896) (lf 116559775957036))) (node (node (node (lf 40134926016521) (lf 126458065109076) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 13758931085) (lf 572024230268092478)) (node (lf 46730922074131) (lf 16040452267) (lf 123709622509721) (lf 3162443)) (node (lf 120409073885339) (lf 104466222637210) (lf 105785658228184424664121374) (lf 109961363914776)) (node (lf 87046201075363972919820304) (lf 5167980613) (lf 7315742765) (lf 126455917625396))) (node (node (lf 9887797121270329483268) (lf 1044928033423917192) (lf 5436448841) (lf 3227907)) (node (lf 99516339658901) (lf 4362477609) (lf 9150593986187843141784) (lf 3318163)) (node (lf 121506572230805) (lf 12953559197) (lf 53332488618016) (lf 109961632350236)) (node (lf 8265006124671490523280) (lf 1035941177416278150) (lf 69826438291503) (lf 12482797626))) (node (node (lf 1433759) (lf 1053937981860438178) (lf 1744981) (lf 3211535)) (node (lf 118209782161559) (lf 3959840803) (lf 53332555816989) (lf 12080701492)) (node (lf 4228112407) (lf 106115691405495) (lf 7248314404) (lf 11274936360)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 974899) (lf 123158187999296)))) (node (node (node (node (lf 188423) (lf 14362001487) (lf 188423) (lf 188423)) (lf 25841275035683) (lf 5436448781) (lf 1941693)) (node (lf 14027071633) (lf 7449485359) (lf 119311441649815) (lf 3309867)) (node (lf 972865490711134344) (lf 104465886920854) (lf 14832738461) (lf 16643981319)) (node (lf 18143888220177) (lf 35738289045536) (lf 1925227) (lf 136350985551916))) (node (node (node (lf 79791760605864921497911300) (lf 126458199326806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663461) (lf 8707854109071898083468) (lf 140203706269886)) (node (lf 15944596496389) (lf 1450033) (lf 123709622493385) (lf 3342667)) (node (lf 1286173) (lf 12953559227) (lf 140202699612375) (lf 117657945423896)) (node (lf 106113677910169) (lf 5704818693) (lf 7315497005) (lf 12886392896))) (node (node (lf 112711552966797) (lf 32438747504683) (lf 5436416017) (lf 3293443)) (node (lf 98966516727957) (lf 97318524526761) (lf 6241869907) (lf 3252619)) (node (lf 121506840682645) (lf 12684992669) (lf 15101272225) (lf 117658213859356)) (node (lf 3422855203) (lf 40136939708425) (lf 1076488969238724782) (lf 116560715481146))) (node (node (lf 1187857) (lf 216197523944275980) (lf 50583239802900) (lf 3326223)) (node (lf 1253401) (lf 3557179428) (lf 53332555702301) (lf 12483354682)) (node (lf 10805829783) (lf 106115691372703) (lf 64878568857638) (lf 123156577386536)) (node (lf 29140078370853) (lf 630851) (lf 67078128812082) (lf 1695811))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca2524c381063d291e0648300948b03244df4937868e24da43bc38710ed290e09d8336948307c42b845338a6614c44504a3f944611f251ec5231477171c31f4a37946e01ba51cc55107ba125a0d9c06f036628de33a86e10d2528d606788669467173c2bf46a58d4a01ba33dc6db0cf528c630087d2945f13b419b4a2d8c0a1f2a515c7e30fd214ac3f04a29840a15c2513c347144b09c419a4a2388f215d2510c451089a163250fc71d0011287607b811a943701141be8318943313ac250497b8c0225ea219c0e7093110be219842f07e5285e073831e86fb0dfc1be807c942b00a4015858c942714f42504a11819e269246bc2eb11ad0e3e1c6838f00f9283e07b811e941b0e3c4fe4a0b841615c2504c3c9140f11ac24d4a058636280e01380089403116c2f849ff863208bc03e89fd81ea0c6a4fdc231063d27e607b89f784620c724fac5f7060127ce37f807c93e3039c29184a493df084c136828c93db011412c49eb88e2149424b49e980b2070c0b546518dc2194400246af8dbe1aba4f3c0e7093519a636f866893cb133c2ca804707f9278e1e583e2887710ec03049e1819e26f64de83008d7f147424744078d7e101a4efc3410625277610e832093b7081412649d990de1fa24ebc9a905961e824eac50b09e1274e22e83e691bf0c7418d82b911bd274639288f2939f02c408549cd86c20c824e5c0c9021527262678595138f011c1fc49b9805a26e24e2c5f908fd270e1dc856e93830d6418649bf860626f62fe847e9377148c25449b9843a092a350c22b113d0b8617482e100f90b7616e86a100dd19de33b806e936f0b444d449b5879615f24d9c2cb074526c606d830e935f037418749ad80de1b04370867492eb170c4ba49ab84620c624d4c1a90745269e2f48570934b11ac23f49a3818625fa4d0c45b07d1267e22d85568d771aec203499d83420e724cdc2d7133300e4126499788d611f24cac0f7094d264e1dc8578932306bc082498f819e263627e8984931716f42b8498985ae0e8a4c3c3b9119526161dc848493070b441d1498186c20c624bfc1a312fb00e4085497b8c0621324bcc0f7063525de06484808d7b08ac18c465d880e197435e497580be0a524b9c039020d25c618e896f81ce04124b6c34904e20a4a4b5c2f110e921fe0e0887e92d3116c1f3496781ee0c724b2c50b091d258e064830692c30ddc19b495f89da04ea329c08f048e0934153806f0cea194c34986c1036a00e4231437580de0dd4352c67b0db61a92340c09d00f9035600280d50ca21b84340495d81ea01f24adc6eb12b3159c004495781ee12924aac3d309411ade32986b7080d254e07b88f092a3173c2958636929f1b8c32a494d85b6252e23085f08b530f642c983d483af16a42f082bd056e0cd20e8c1d100e2075a4a4c089010e0e824a3c18909de15124a2c46b093118e618085fd090118de31c85f30c6d250e30b832a928317dc2fd8634927f08143dc493d838a071c3fb42bb85760ac412c493b85ca248a49cc26d066924de493807d126b04cc1c28336924f09a4493493389e6123a498c5cf0bd524be2d98622925b0f4c254492b8432038418946b98d72101a494c0dd1215249e1c18334924b0d74187430585e20c121c5c389071601f2491c21304a12486136833a86f70364485437986f20dea48fc52b0c6921de43b8334920b0cdc19d81811209247606b830e92370e2419a4919845e245e1c18316922b1d843218766922709640f2825a92230ddc18d490f86960cda486c3870635242e28e848a921315a420a490787420d8419b4905856a01f2481c433078d24061ad88ff842e0c4a47ec217117123ee0f6800891f308c412b48f7843222e247ac5670b2d23ce42d831091e30f4c25348ef89fa0542476c381063522ee10c88ba91d7131430848e984560942473c22b00110dee1bd807c91cb00a400448e384560c5a470c2af11bf060403e48dd8012236e115831c91b3039408b48d785c601f246ac2150619234e26788d18b2a1842467c4cf0c2123361fd83f9085a0f1a465c46b090122fe38188bf0f191a36371868c91931c0c42d48c78e420022462c4f30915230e10988c18dee0022379c6f3001122fe1098008917b13f424248bb869a0c3245cc35b061922de26784c7107122d6388881d00f922ce381800891631bfc00448af8c861fda456c7a70c961ee2455c433078922a600488a783d20c32452c1e50011228e2e885c9114301bc20386770dc61ae244fc319063a062c07e489d8766123244dc51309152266288848a912f1324308489581b6224e1a8830e912313f40d48552911f1884187488d86c216162c283189117061407d48898a56154a443c2cb110b06841d148838a3a188a440c231063216342b282bd0bc121fe0e7807c90fb01bc01f86750dc2199243dc0dd062521e610e857e90ef09b4004467f8d6a198e03786630cfd21d60ff82fe90e7082c17f487187661202437c2f110db081417f486b88d617fa434c1af0739219e178830090cb06a41ce405182a2052c0288129024e218e002806f0caa1b8c33b4659800a195e32c865690c30bc417f485f81620c4a42ec005080e195c36f86ba8cc3001433186608d4319d437086a090b70854004485983ce002242bc50f0a3e105242ac45909fe155a429c4f70a4a154a428c2d10735) (ReplayFast.packedGroup 6 0x1e141b381af073e0b443b488b903e22b325adc76911fa1b6a5acc77d0ede1e143b88ad715ea1e025abc5bb0d752d563bd8a670e512d4e107857496a30d9c4344b4d86c218ca560c21d063122b645687e715822d325a7c5cf0c0e18c25a6c7451072299c3dc4b4b8aaa179c31b4b498b6a15c25a3c46d09ea11fa5a2c5cb168716d42f64b4186de18d221fc3b3087d2b0656087fb06a22c841864b3f8b9e17b2590c1e9118d2b063a287d10fce0b5c5608b210f3d2bc6304884095831f9c59e884b05ae1d1456080b1118e2bd44278643108e06bc0f683a106c22bc41904b3d8ace231a59dc02d02152c8654d83a306ce06bc4278643108d22b64568b210e792ce61b3899c966f03044334b218c961924572c7f3161620d2456c8ad16422b9259ac74b0f362cc43cc449f893e0c72599c7f108292cc62358b00965f16cc5144b2d803e00740834b2b840a0c1a590c64b16422b2c3ea4b2986be188a581cb03094d2c9e10e8a1695970bc456549f193e20412590c6410c92032443386fd0fae1f6c3f187e9035e0b5c10289db005e00cc5908b2594ee0c0a591c1ff060d2c861d08b1f86d20dac32f4acb81922b2a58ec1e504352c6e30b8367123d2c663d78414962f0c6418e818b01f92c560d781a10ec12c4e3e38414962306bc1d04b0f816225f2456c6490c962b9445687d5161b1f8c585c1af13112c26578831b063a0ae4583c1e504712bc60738990954b116c2f748ad8c962b9455287bf157a22b430b8af10c961fe4583835b150a1e32583cabd0c960c3457b8361063207944594b05925e15c2581c0f90a8a1282578ca8f157a192c57887f5123e0d8418c823511652c060618af989fa11fa578c64b15ae2bc401c87ec95e32a3c3258ad70fda2b7e22d83b907d12a9657282d715e22a9456f8af895ff0ae411c4afd8c2e247a57cc2d715f12a9632087bb06ce2a9256fc1f115be0c3257ccaf915f70d8418c821d048d2be616b8aa495ef185c56a4af58c0e173c30b83670c652bce0d783a2954b192455283a1035e2ab2578c2d70c8219243e687d3035e0d9c1d04aef876615d2572cae50e612bb61ab816a95d716f42bc4ae989ea13ec2034ae786ce0e6a572c64b0c821ccc3a38ae386ce2b8616b839a95bf0c4456ec35d01c12b6e0f888b904021caa56cc5cb0d59247e304891e95af12e42c7861095ab181c2e7863295332a643954ad3842e1b9a568c65f0d660f3a567c205159b0ee42ba4acb840a0c0a564c04f02d52b1e293852f11412b1601981ad02152b0e2a685f0958324044634abf88de11fa55ec64b0c821ff255dc0c10601298619683010246298255cc5bd13252ade10b830c956b12e44aa4ab38e862ac62b386e6955f23f43714aad8f6a2aae47e8708955323f43754aa78b1e204234fc4591141099e002869f04cd2a9654d879b154706bc550c2d707412a7e2b386c6953b07c442f4a9b85960e6a54cc8fd0dcd2a5e47e88b0952b23f437049f193e2154a4b4c03912d12a4e10082849523139c52b4a8f8c962a3632487f6951708042b84a89888a19fc1e84a8783b21952542c20113152a0e16885f0950316cc2b84a7f8b7a17c253ec7770ee6218a53dc1fd100a208c38b886294a30b9c16f8a5093fb084c115831d063203d41c1807d00820b9c128433d86ee0cf41d589fd05c129e617283aa94ef0bcc17a865894eb10e421a848e94e70e1c19a4a7189da0cea537c2050e9129b613686ea8e2b09a413686a900f91c4613688b28ca705c432947098e320022373c6e700111c1637d80088dd71c4400446e38e2a0022370c6eb00111b7e39280088db71bbc00446d78e1200222d4c44d0b511b2638684148d8f00ac00446b98e0a00221ecc44d07b10f5622683d487af11341eb46a98e1a00221e8c44507a10f3e22283ce879b11141e643d1875e0f421e7c3af079d0f361d783cc8d3b1aa434e468b8d521a2a339c6a90ce519ae354866a80df1b5c03740058dae001232dc6db0cb511d636f84748d331b7c34c46878dbe1a1a359c6df0d651ab637186b88cab1b8c32a467d8dc61ab2337c6e30cdd19d6370867488eb1b1c23a46798d9211d2037c67d00dd19d633a806e8cbf19e403740058cbe001232dc65b0009194e221865283af11440eb487d803a21f24b6c5c112d908a60108228844b008411240f1803e03c2113c021044d11d61d884748bb311242ec4539888e14e229ac4470a6914de223853687830eb41e0403f803a00fa01ec01d007900ee00e803a87a3008c1e843cf80460f3a1e6c0230799118e221846281e7007c079495f870e18fa026c025009901260128048809700940254469889611a207ec02701f903ee01380fa847300a411c45df88a2177a11dc0290475151622785448bc311442f04543889e150a0abc15712bd251e22789469117009c4454563889e112c2b149c787a6271a535c6890cf719ec037494f800a253c3424a3b947617ba534c6330bda0b1c31885ed02f60b64352c6a506e1299e064886694cb0a3c137800894c71b8c00d86558caa0012530c0b102c9158e2b1882494bf0ee41f24a5d8a4618fa470c09d11c1296e43387d48e071c0c0f4800894b311b42ff4a57825e195e00286570d1d295607c831a91b3009c01288d894a703dc2514a5180fa293e0138029062d27ce3ee89f2949b011c0904a4b840a)) (q (ReplayFast.packedGroup 6 0x30c5cb4ba5807209225cbca6b061d22be27a85528d9f007c00e81088d97030c05886cb14d6188c45782cd0d9d22be5358b970c8a22bc3d04b978ea60c4c3c6828b02d51b3e06186cb14d602c43674a9383e20c4a535c35106ba1d4a367c6230b661b3c322876702d6013c4578a930f4122be48086de8d9f16cc3a9831302d607c4027828b050a1e32365c0b1018606bc1d182cb0d260c4c0dbc1f1160901b604988ad036e01b40198ac50d4e194c0f0c1ab021501b603686a703c2194a353c6450c9a2122329c8af0ff9078616b826503c20a8622184490bdd09961b28b9683c30b5c5cf826508022e4c2fe85f908d611bc15081e107350cc620d8419090907860d08b2d06c619dc33d868d0d1204bc0798331020e00bc32a81dd03c2091a150cb2d020a2a841b18a6b054109961328b2d1312194c5ca82d71312068459686750cf61a9c34482a112e5194e0d082d7173e11fc24086530c360e6c16b8ba903420d8c33a86770d4e00e44cc824b03b62e9c32a46a78d82118c2f885b30b7a188c349c35b06ba1d2a329c5050d9e2e5433d4265965a0b5c2fa860308fe12045c9898903420e6c16b83630cea01bc36586dd0a0a10142ec85ed0bde15b4329406d8d2601b42fb85f304ca066c082817702ea0cb2349cba5035e2d0a132cb0b04c90dce29c855484cb01b42fa8b93090211fc30285f30bee0efc5cf826506e60b1c5d74373965a01bc33b86a706e62cb45a485b503ee1954195832d0b4a02b42f68243020d09965968b47173e1ab433b82650a9e0414349832d058e0a9c15582470ada17b2132c2c70bde17c4154856d048d01b65a38b2d04ca01b40cd8105021605dc0bc80e902ea00bc2aa855309f62e7c5d885fb0c32101c33081f70ae217a412381e106512ec65d885fd06592ec65cf8bad169216d419782430b4a17b25d6c4070cc22eae17b85fe84cb2c2c1324b9186c60e825a1c443088e1552150c46b08de03ca132cb47173e2e945c882c7175e0994356845909f617c4211848484cb2eb41638b2d168e2e7c3588b430bf617e42408b931752101c5d582a10bda19842b68265043e078a5d6c2c70072116c12582a90bdd0a86163848108fe2eac2f785ed0a9e15b40828247015a0a84153832897571204163847f0556174415282a9079e091c2b685f10a92153c19484970d2604125a1c6d10d0a0b1c5968b47168611ac2378539175a29640178baa975f17342f685b30b6e188c1a8835b0f192eae5a38b9f1756101a5d6c0f3020d2eae5cf8661043e07dc1234b43858e2cb45a38b9f09022e4c5d38ba90bfe0bdc32c86bb0b9a2d0a5d4c02f003609325d3c2f90bfd2e9641786450fdd2e465968b47173e19dc5c885f90c322e4c3564b91965a19dc5968b9f16dd296622c84fb0aa106de3008617165a2d045cf81b7072a0d9c31a863317222e2c52c4b9388fe10842404b8d8cba1b3c2824b67971619d433d86cb0daa14d423588cb08fe10842824a598c02185c5bb86250c1a2dac2e5864f0cee19ec2a38b8c836f06dc30080330216023c0468067173e2cb412585ef049a173c0ed8a590bfa0be4240822916cb006c32a869694b3076c5cf861716ca1a5c1144693968e2e7c05680f30d0a1a34356812f09f622f420c8556836f18045cf8b41165a185c5bb8b6b0cee2e4c0db810b005e1a4c17b82f90ca91a4e52c8676836f18045a0861716ee2cb45b586750d2619dc5cf81b717462d9a24ac4950af92e8e236812b09f22e2c2744ba1971614d252ccb9f14b22d9a5c9c60116d62e7c5a0861716ee2e4a5cfc3b1075a12025c9cb2d0cee185c3008b6e8127024c5c980c90f762e243218b0b0f692e4e5c988670f76190c3da81af05ae041407383a1173b0d8418d87a2973706645ccc36507392e56162836307352e4e4338b898f7619143d3409381262e2406487a29683185c5bd8b4102092e2643387a2812722b4300809306ce267454d8a670dea1ea43a6878706be2e445c480b1016e031c0b5816500b22e4c32a8b95172f06645504b958f5e1bd437b861716ee19dc14b807d030e061418d4b9383b223025c4c60106ce2e4430b8635171e2e225c8c2d503560e825c7c19902f204125c4c6010c2e0d9c31a8b8b14ce1ea437a863316ee2e245b585cb0cee19ec5c6c6ad0daa14d44d2842111952e2e23684dd08fd2e261b3861716ee06bc58d899107420b1433d8689170f03cc5b1c2f916c52e0e29580f296df2d1c5b34093915a180430b8b7714ce1bd43d3864d0f6a2dc45b58b830162030c05b80c70e9a0d5c0b5804f16de19dc0d6809296df185c3d486f516de19525c2c46d09ea149c2744b838c022dac3da8b710f521bd430b8b77168e2b145b3867697030d5c3114b7f88d611bc5bec94f01e52d0630b817916812dee0b881730c692de651b81b696ef1124223863096eb0ec42ff4b738b9618c2049c03305b211840494b6f85ee2dba5b8c6170a5e2d025b7c1f716db288c2ff4ad98be217b422c8ad896d7185c1b685d30c652d9e5b385fd05ee0be45b4c481077e19525b3cb6516ab2d245aa857496cb07dc103865516c711bc2ff4b61969215e45aac3bd0d5922b64568b550f052d7e3bc841496b3240436d4b558ede2d543b5877b16b21ca25aec1f111712d663b7864b0c9219043b8877f0f0a2c6c5ac87750c961dc4324877f0c82) (ReplayFast.packedGroup 6 0x4740e180e4981312bc2504c078d620f32600c2b31801301610783029807003c1814c0183d609da1a0c21906820c325ffc6b30d752ff610285748cff15fc2be82230cfd2fee2da885c8cff19fc1e64bf9878a121a017c02f017e042a4aec37d06320c6c11b895c97ef03b4075886297eb0f0433e86669427130c5094bf38a4612845154bf186c22b025f7cbd506192fb61ac830d042e1baa5f5c6090a5618c25f4c485168e0ed44504be78e9a0d4c3c34be585ae2212451c5f10bda118422c88a297c7085c459423f8c0e17b411f857e97c31eac2c787b68cf318c42ff852b0cf1018e031816a97bf11bc240417982de05e42a9416d86ca05b41ce4bdd85520a7c123416d82da0cb25edc16f020d2ef61638bbc95272a4c2ba4bd985962bca5ebc2c506d20e6a5eac21711612f4e55b86e6840f0efc1038574978f0b545e1c1ab07452f063d083590ecd2e9e2e5863297330d3c1a6874a972f110c223855097230ec41d6847c96b3110c22485ea94fb29041894949965a2e7c45048ad8f261bc43c788a086e702c44384031915a01b4018876e84c30d9c1ce425f85a21da2018c77b0e5200c43b886450c9a1e143bf825f016203240618b970ed5097e3b8825f14ce1daa12fc351168e18045b88b6b0ee61bb43bb825f035a042c0448ba684bf2d1c3008b7116d61bb43bb86770ee61ddc18681e183e22d52018c7290dda299c3b580310162030c05b80c70e920d745ac816b06261da402781f105a22f041d1827f0356097c1308a7c80630e5437687770c1a00c431286010c2e2dac1b38bc31672193c31a854716ce25240f040318f0a190c3bf81af06e62f3c5cc8030950f07bc1464031972206bc0858991168e1dcc37687770cf6198c36a8bc7150e00c422d85550a7211ac0758bab14f92f462e4857c979f0b6c1d14a878cbe21f434380010022232c0794373972206bc0858b4714ce1dac3b986ed0eee1bbc2fa860509022c04008874906ba188c2d9894d06e62e3c074855508b600fc3338a8700110dce008887d0cf60f8436a837297230b245c84bcd8356197a5ddcbbb02112f2e140827f085201525e4c02f040e09325e3c5f90c32186c5c98406978b09340ed824a88f317fc23c856e978718045a04bc186ca06641d04b91835e2e425dfc22904952ef62e685ec97772c9c12540e9816e03a40824ae58b7616d42b684070cc211bc05b8480935b26b4231406d80da2b9439e4bb98342260a572c7df17722b9441d8bbb0f622b8c4b587f306aa1e5a5ddcae510760d441ad87f307fe1e5a5dccbb9175e1ec25dcc6230b662ecc2b84bb5903a1052572c6450c862b925d8c20512c5067e019819f02152d86302894496bb039c18d406f859a0b5c3c6406d915a01b4398806f16ba02c406480c3172e1e925aec73100de1f545ae87a516c22ebe597862296c30d544b181ff0f152d763ea864d0fc619143f48b47158a1f6c37e835117622ebc163862316ba19dc297819b16952d76166878b0fb61f5c2d98b5d16c12ebe5a387db0fae1bf45da85cb0ba62ebc297819b0aaa2964082810b0bc6101c074802f0cc22ede0fb8570976b24bc2f64bb18faa0d4432687e3168e0d845b78bb1057e0eaa5d8c7d506a22ec41538247176707c41864bb18faa0d4432687e30c8a1fa45d7c7db0fae1bf45d34b6f83360a160bb810480df1cc403782850f4a032436287db0fae1bf416b8a4712c60e6c17982f504062c32142c731050a17661ad835d0f16221c3a842858e6201bc14280b1016e031c2ec831293bb0d844ee4b0d8cb22c7a2ecc1f10fb61f5c37e82d7048e176412682a706d600cc33b865503b222c2142c6c50c4a0e543ed87d70dfa183416b864f0a8e0a145508199034224bc30085f10bda0cc42e585d30cee2d9c35686150c690a1636287db0dfa24bc1b482d70be217b419885cf05091b1601981e0850b0dac16b8b1f0cc61a6436284630072266412581db045101be39887e90c862c32036c8ad00da0a1403787330c9a1d043008b7116d6185c5b780b1175e1cb44b580cf0e561c9c1aa816502462e1431187390dca1cd42d98ad914960b645b08676975f02c4449873296df01bc5b788670e592dbe399864d0e8218045a38b7116d6185c39c86e50e6a2ebc16c8b6f0ced2ebe1a88b7116d61ce43728735174f24bc56c4b8d834e155a56cc5f115b2118433b46cb83ca0c62145c2f106590a16571806e81272e4c5c6406f8e721b9439a87470c8a190c399874105ae024c4d4872700de02c4142872d10c202f40688b95074607d432a81b10ced0a161ae8623062605ac2d981f1009e0a2c142872a80df1ccc16b89a90e4e024c39c86e50e6a219c5a3872d00de0d7431185b30d9625342f885ed08b2100c36e82a90cee197c35686990b9208a236ec247001e092a365c1d90dcd100e32a86590cee173435d406f90ce1cb4237806f08fe16cc27e862306ba1c9a049c365033a2a82037c2d70be211bc23f854f074501b6049806d0162030c05b80c70d9601bc2018ba88bb3093408083a088071a4c53583ff86ce2a6a132c1d9116501be353865305ae099448a835d02d6188c189806f051610f403f806280df188c18985b303e217c42f68999049a091c22182a9003a19dc33a806f0d821b7423183ff0806195411085d88d971b2c5a88ba6975302c41874ba78162))) (q (q (ReplayFast.packedGroup 6 0x7c427186fd0fae1f6c0d4839d074632ec65e8730997f238c4584cbd808e06a40f087e707460afc1ce829d0c061bf43ed82db04a208742bf85cf0bce0dd40bd855499770a740d480c116de042c0448c76997302241ba4caf81ea047a0bfc12102fe0472509c7dd0dfe32c43de823104b2238409049f389c60f6c37e87d705fe0c1c17982f50196194435584770aea15c421183c092672bbc24344e39426138c37e87d705fe0c1c2ba82f305ea02c406780c101960ecc32c87df0e621bf43ed89f30fc606a41ce8933183b0a742ab8553012205ec32f4a1389c626a43f183070aea02c406780c107661f7c39889f38986144424444e38fb21bfc10281fd13e615ec1eb8caf0fbe138c0f087e713521f8c30186fd0fb60e8c1cd81950342069439884c30f7a26543f083cb0afa160415582250d371a6432f44e383c21f9c65787df0c06083c0fe86fd0fae1f6c27180b10172030400286550e621a6c509809101120fa41f383b307961f84258848c942707843f38603196632bc3ef820f03fa081437e87d70fb619dc0ca8cb506d605ec3f48c4b044a1f8c2c08a131839138e659820f03fa082c102830105ea29dc00286550ce21a3c34d82250afe32dc1db80830cee015c0ca85c9028e054427186ba810701940d28083028e05442718130996f17942b74cb58c060e740ca81a51966197c32c8a77195132ce14f829b0afd27ce102876f041e07f40f886fd0fae1f6c3f28cb5057e27cc05c865519660e740ca81a5059219da659c7e519661dba4f9c6fd0fae0c0453b87bd046227cc39881a1020a0e7407389cc93e71ef411886fd0fb632c41b0831d04a20e7407a8041032a06944f982970cbd32d6102876f073632ce1b08cb193561ef2657c0cf195b0ee431c4cab83fa083c53b8655195302e41804ca783fa1962652c2050af132860e48ca099471f7442b4ca1837601f264fc4ad0941327609881489937022464cc08b0be1325e04580870aa9325609a84f09927030c4d24c91895e1842647c2bf04b13236257848a981f303c1864c8b83fa0bfa644c4af01f5321e05b80c70ca9226e06e889a990b0d841cd4c8381b212224e0c219138132062c8861098ff0b5461e4c7d8322045a63dc52d0a4a2282462c0b1118931e618382ff018a29da63bc6770cbe195453b80b5060131d6102824698e707c41834c7186d20dac4504c6f8766123a636c3cb0c161602475c59511d531ae2e985cb114131a622d893098cf16442c64c6589722342631c0b113e131862e885ee98bf02940784c5d87960f9a62dc4730d0e03c2623c607188d31663048c578b9e26d262ac40b09d62fe2629c0b10915168e2d185fe98a3036c1884c4f876615ba626c2350641312e22d855481f7129c07d84a09893170c31140fb831a03ea623c5cf0af931161d08637123e06740d885d30b9618544508ad90d3e109c2a84c3b845622c2608c31906c218da02ac6750cda01525eacbd50f152fbe06d848a83c32fbc324864b0faa19043f487e30dfa1f5c3ed81e1182206740d781b10e62133c25e84c90fb21f843ef845b14b230e433b8c3b188a1ab261cc3691871311627a85509877184c2e58bea9823155422d87d909721f8430484c50fbe133c398845908c21bf43eb87db182225140768c3b079e173c4a88beb06d230de3098c3698771ad43598663163e30e62e98636982312e426287e10fbe18245f9c46b092d07865f786490c8228ac25c84af0fb21f7c1dc87db0fae1bf432487e30c821fa45f78a2b09721f6425787df0c961f5425e8731035e183c5f98c3908b6149c2978c3b18221dbc1f485ef005a0afc164825b03c219da61dc7db0fae1bf461c845b0a5e14ac61d4c4186d20b241d04c3b87c617bc1648a889873116c2e985cb158e13ec2ab4bf3806a2b7a5f7c6490c961f5432087e90fc61bf43ed861118722fbc3ec858f0b2a1f943b785cf05ae2fcc2958c3b08c217ba5abc5b516ad30ee30385cf06d619fa5f9c64b0faa1904324861117de1f642ca876f05ae1fa42c787e50b9e30e41b4836b0fc61bf43eb87db17e630ec34f85b5167d30ee3038c2e97e7192c3ea82d70bdd2fbe61c86410c92192c3ea86110fd21f8c22d8bf30fca16443b78c411876192c3ea86410fd21bf461c87db163e19243f1861117e61f942c8876f18820b5c22d85f10b7a1e2c2aa86490c961f543088bf30fca16443b787e30dfa1f5c0d4875106be2fbc3d282050aea0bfc1dd8a76988702bc0784c4185ae18bc5524c3d83620e8a5f9c3db0c821fa432587d5187219243f186ff0af60f5c5f986070b9e116c1b4836b0dfa1f5c3ed86310c26185461d8c3d114130ee0d8855498731904324864b0faa18443f487e30dfa1f5c3ed8c390ede16442ca87e50fb230ec16d82c9187a30fe2e78ad50c6e184c5634c3d88b616ec4984c3b8fb2116c2e785ee9873192c57087d4986f18544504c35876e0f8a619c02d057e0942618c50b091530be30a86308d3f118434f439985960e62616c5bd0bd930ae2958550985303041834a97952e1e2a613c20b060d30960678306984710d41e24c218b82105260fc5ab0b8930761e587e0983713f460cc45b0352155a60bc1af12f930560f6861104a6095c26280990095304e0d1810498230b5c55285cf0c821fa2607c215116122ae455848a981b06741ce4c0b823e) (ReplayFast.packedGroup 6 0x31825c2c61517092a260118a8897332e645f34d4b81ba1baa353c0d70dcd194e35386529a931e5420a489f8fba10522d4c82d082900a6014889e805700ac2d443d980560f621ebc02b07ad1f9e0f087e682b3048c0ac833304ba0a426a3c39b07460d8c0d8865e9a8711b423786611a8535160f582389a871ad42038d41879a2f4269fc2d7048d34f622d83e296a7085c36f43bb87762d4a69dc831082934e63d58c590f6532fe2f48cbe9a6f235436f4d35867e0eaa699cb3d109529562478a1b8b66313a171ca1b05d60b8c52a4d318456231a50dc2310b26286a697c50b0a3215945af4d2d8b6617aa695c0270056129a18fc0f9063d195e0fe86569a5308c458b43d580560f5252ac37d14aa01f2693c3770631349611783830631348e1a5862297e315fc5f889509a433244257859107ae31566048c551605347e1e2848e9a3b0d8467b4d1b99fe0022025c0990095346610a8a1e947328e4308445d88ba06c42ab4d1788ba155268ac3610d7a1b9a689c3b707762172688c52b123e17e424b404b8096095a0c5c31d03160c62687c18f095134360738a069a17235450f4d098b92098c2d34d0791aa1aa2682c3c512c9340e473831c9a03082c18148ab9156123267fc02700520c7267ec22f071a0c6267dc1f1062133e635e88c09987330c18e4cf78632239e01488e699eb07e432c4cc9805a0fda50dccc9143533ce2e78bea99e3181c1b485d70c6533be0588310919323241864ced91aa1c22675ccc5063133a610a86e299cf08543794ce586860c3a671cb1b03c133861a2833699bf1d3c1ae8cdd861a336e10a870499b3085438443c7886a0f1a66bc7f505a21e6266ac6410f4130462958ccd0b9e08746084cd38fe60b443cb4cd1869e0c3a667c7f905a21e72666c5cf0c1215fa50dca1b04b1230e46187869997192c3f94cc9804a00a412c49138a5e18d211dc9130475331e3038a32998b08ac3714cc3845623021f9c3c707e53306168872a89070ec41d68482997f1a7c2f385a6997706c41cb832b03ba0a644314cb1868a0d443f383670ff506160c280fc987703642638488949308d418e489f8b0e0f5a04cc2530132095a15dc2310576227c18c4a2b819e030439e489f8b22184444f8a15857a18ea44fc2310b22319c50a83d5099e227a15dc5910c2228e451582bb0c7708c42b283190c76178251cc231093e319a515c02512b124ee3ad84148dff0f2c304857c8d0312ac2888bf882fb05f434046c98b260f4c2c646a38d92002233cc35910f5196e10282f5016a0c0a32bc56d15ca11b424045b989ee149c2a944e388b615421b8c5b30add039662784868107138c04187d50cae1cc40728a490f79039607287e30b7213f427f84f701061f5437e87d70fb60dc418082ff0172032c0fe865b0cb21aec32287e90b96184c33c437181ca1f8c2dc84fd0fbe13cc1b883070aea02c463743718bf603943f184ff09ee020c3ea86fd0fae1f6c1078a770d461aec32287e90b9616d431986310b4e0a8c0bd83708caf03943f184e301061f5406081a30cae1ef4183810b03e2082c016878b05ca0944322821d04621fa451987e48caf03044fa45b989c6020c3ea85b90bee1ef45248abb0e6116e607287e30dfa1f5c2dc87310182068c55d8307020a052c2a982f305ea083c0bc84e70cad16e627180830faa1f7437f87bd0b721f9449d804106fa26aa49dc0830faa138c3de85b90fca03943f1893b0fb2116c4cf8551032232c451c8381145527ce17582e306fa01f44b7c0f5063d24ee1188593008e25bc12c45b981061f5427180e50fc61ef44f087df187616e43c586450fd2173c2bf821d127622c22dcc57b01ca1f8c3de89e10fbe1bfc37e87d70fb6082c2b8857505fe0c1c21185b90bfa0bcc17a80cb0d5619641ed86bb07ae27cc3f08cb581ee12c42534c3b8af61bfc01680470fb20f5c22d8c5d0aa21f8429180f70962128a524c1e10fce180c30286010fca1f843f4823101ee2922528c5bd1415195e32b8130947303dc08b811f016212ec25887d9130a1f7a4b7c7dd0dfe0bac171837d00fa03d465f44e392de1cc406084e292df1dbc4b787d9040a020c3ea86fd0fae1f6c32686450fc61fa422d82ff060e15c45a480cb0b7629dc35d8a1389ee149c2a849f38a4a28e24b7c0e50fc608144b784f309fa1f7c263893292df08141ed86fd0fae25bc18382ff0ae215d405c80cb05e6108c355496f819e26fa44ec89d0ae91aae32886ab07810396041864d0fa9020e0f087e701061f7c07287e502061f8c06786fd0fae1f6c183830103fa083c53b8c3b0dfa1f6c65e8b1f0c861fa2072c0830fbe033c07284e396561dba072c0830fbe033c072873103420e743de8361046225bc19040e589c6011c2c980830fbe04fc17d81030fc613340728a12820713f44f0408389c627cc0f882050ede020c3f2859302061cc402388f90f79040e4f982050ede020c3f281a1073a0e8c15f83610182138c2c981f10f7a08c4190825501ce00b4081408393e6082c3c582050ede083c0fe81f109c60f6c0f087e70dfa1f5c3ed860319761f8c61d8a510e6203040d0830107460bd453b8cb30caa1a3c3338083007e31dc0bb8102987732d41cd4a51808e12fc3ee86ff06c21ef461d825105be294443f8cae997b06945e74cbb93e608143b7820f03fa)) (q (ReplayFast.packedGroup 6 0x209428b81650c86048c41883938c2e0cb2097c2c905b61ffc3858441033a19dc65d868d0caa186c09781dd06510a261448392971b11845c64289982a0d8414487dd15ee3642144c289182933ee33086b4982b30543e34c67838a29e260ac71510621aa441485cf10f20c625bfc60510422dfc3e3469596fe1cea108c8290ef211342288c1518cd0016002869504211de613c8778944309e43bc823114412b1667d857093cb0ef42b7470d876615e2354c6a90631103e31f883085130ddc3e342798f8e09e43f889e50fba0a241a883550f5e25ac3ca43938c8a20c2144c9e50fba09e43f8823d081e104420486451062185c1c9873b158a24ec32681c5104a24743d782f11ade25ac05887951b46208457e836107561c3440e851d0c460a240b5470d8e1a20b4300886a9b4701d407b8dcd022e12ec0264d6f923a219c3d74ac587261cec13c87f10c8a20c44f287dd081e1044204813f158a20946b788670f5e0c341878da301b614846e7c5c50c4535be386882d0c021ffc385844d088202c418787af05e2033c05c80cb05fe20740fa8cb50caa20845b58b710cee14ac5a6c461034e1552562c2790c9a1fc21c9c70d105a09e43f88645106218044f287dd081e104420483930f5e0c3c0588ac51276067c5a6864d10492d3630b87ff0e162dc40d185b9020a21540738c6b169a0c6a562c2790fe20c3418780b103e21c3441689e50fba18045b587ff0e1611043268cd1104a20745b88ac50cee2d1c5aa43938e1a20b44f287dd0c022dac13c87f10ffe1c2c220840f0822102459b896b12761e54326882516e235bc279851d072620742378a450192080c562865e9adf08146e1857093cb09e43f8807b08220ddc19f83351ade27926d8c1c507550a0e2d982829adf09e43f88377067e36c244fc52b128909e65708411081e10241b0871510620d9c44f8d6f04f20cd26b6cd6d060d35be208840f08120d9c44f82d70ffe1c2c220834506960d243d7893b0f2a07fc1d1830710ea06946b7469b8d3608a26e6c44d089e294a6e5cdb10f291c3638687c69b9317e45a74dc38b662ca2386c70d1b291c5622784510c7d1c366e1860d0e1a01e403a84110c961fc4570836106ce1f9c1a5833506321c5460046a9846a1aa26e3cdb306313716226844f097a294a6e1c409081e104449d86490c9620943f88dc1835226226dfc52b11212c1e2c78b069b7b0d7448e4dbb88d614ac6dcc3cb092d36de073849c9b6b321c33b4db3843a31d26d8c9390d5136be23d85749b5b0d141874dab963e30f61678c3c9b53113422784ab0941369e53b8c8b0cb13696386807900ea1aa438a8213051d334606e8cd09b47085c3544da1853609225bfc44d089e2dfa6cfc2050491365e1b388649b2320a42b386a8982b08c43e34b7f81ee12a213cc07b082209e44f2c1ef04ed09e613c899384da1aa213cc07b082207bc13c439389e614746b5881c81c70874693404b8096038c1a1c64b0fe1038e1a1864b0f4e2424528878c8097159c6c8834b0c920d0c025862309e6147428f850f132610443d78829104a2074589822b182220844b38c650e76203406489848097038c414834b0c92209403d807908221024312839500960e4c49c85c48097102420889e5089a113c115804b18222082025c4a112ce3194307804a93cb084c2e240e381c6264e2b48d9681c724241a583430a3e192431185b3087a10d421881ed03d207bc19a833b0266038c243860f09923052071c3951326001c2ca89e501c605ac0ea88e116fd264e1ca89930b9e17b41688cd313861e424c9c79d0f6e20dc40a820b13253676528879a9b3734e45288d998f3231643c84d978696105409b81ef067536466ca89091b21365632088309b23364c1158d909b2719043e94d9186860c641c387bb1b1f29443d04343868623526c6c18b1a4a01f259fc785167e1e026c5c2050f6d36261dc87c29b0f18243d94d8586c224e26c1c2b10bc136065c880bd0ca9253e0648744921307a4484492181a202f44a78c5e92130d1c490826d121230841494d7f870e1e8a6bec2d70ed535ee16b877e921324844844d798fda1ff462c87f89843170c610490980be242233cc2170cf135ce3ba877d1ae61e026bbcad50f6d35d61e1851b090d274e25e84cf07a9191e3dd86470f6900de01b89d29ae731643c24d718a1614645894d6f963e35b60658a7692430d1c09b89208caf03246028657060535ae064847e9ad302dc55f4d6785b20b1c5634d5b9ab60c326b2c3b915d5358e1048a769ac304dc0b34d5f8c6a0aac318487385e221ca6aec1ef0e09356e0f487049ab3079c3824d57826e0cda6aac5ad0669354e05281089aa303742474d4f8cf61a240794a6d94da0cd2672ccff12b132fe06b8ce48407080c0fa8658946f19ac35a41b5946e06d25bfc09704a92bae1008aea94730ec45bf49fd800e27f2177c59114710bb6176807305dd31162958c44975b0eb45d64a6996ee29a25f4c443197d120e2418be896cf111c5b348a38542228a201c449080530765a18c1c982b07a460a4d13875a344a688c6091a2131ae2248c6a8d3f110c34f4c7b888e31ea5fbc01f17ed300e0688c028a67111c2994ba38c362e8a563c447158d3536305857c8d570eb43554b7f803e2dfa036c23d00d9237e67f88de8d43001c3504be7858e) (ReplayFast.packedGroup 6 0x210a5bfc64116fd20a632082790f0a20a455e4cb78c8220ea650c5651769323e28c8b329917082c1028768984324243824c158aae137429c4bc392121b6a5bfc64910912c0e60e839c945f0d7c28e86231443121c2e183c490af242436f406380c6215a4ffc0631b190b8e03182e291af018c46b49fd80c63082484c063121105f6031817c93e7018c4f9499380c632824aec06312b90b8603182e0926f018c4fe441580c6105219ec06306790df6031837c91c3018c470438f80c60e3a1c5c0630715241603189fe91bf018c46f487f80c621fa440c0631209218e031893686f3018c1bc483180c6220203ec06300f920b60318909001120a613c864916162122412c063121222ca410c5c11a75207642687f18ace1b7a09ec16302d613b409e473b945e1a8a220c0c9132109e613c8440863f018c46b83a7063d09e613c873b0c121f2c25787c909721fc43e142798c0e09e439d8609107e12bc3cac715106d09e639d83430c1203fc13c84b51a521df231dca670fcd0bbe1778d250c7509e639d87950c9603fc118880d0e2a164411887f3106a06bc13c480d895e2c5a3cac73b068618242fa877d095e12e4406877a8e77181c3ca873b106e0d0c3c08609107e17d4632807b1029203603d87748fff026c05082588f2b181c30483430f2a2b5c39d8c810ef61dd43f8c5f500f51f1e2b387048e771cec1a1876d0c0e18243ca87cf0b22324239dc73b0c0e18241a187950c4a1f1c1ed87f107ae3024275855916051fc6640873b068634ba39dc6070c120d0c3ca84870f8e1fc41ed8c8d0162180443387e7078a10d439d862304160d243c447f18c92189430383430c121e543e383db0fe21e041eb84a7004e34823f8c6070c120d0c3ca84870c4a1f1c1ed83c508162c0c2c186108f8f1f1c3eec78111d620523e3c6110f5f16442c787748f2b1df4640883e8ef3181c699475b8aca2cca39dc5f7191a02c41814715819227d2385c0c906051aa60318909118d012604b80488ac708d446343f987660fe2228c5670e11110630386011a650d0e102834288371f2428e874e882320e428e87648813154c20d8554868717dc17f42898a3a142c28c893a84f30c7418c80e706c204241d0802d191d08462b384ad140623c203dc3b912ed018e031807b105a3654303821080f7018c3008b7f10621cec32287150c861fc41b08869104901e62c8889680c7018c41682110f8e018c41680791b8a20846ca877918b2234c406407980c620b46ca80790fba192c3f885cf0ef21ffc385873b0c9220940d7807b0c2209e440684b911d6208440e8c410a562fac4a889450aaa184c30a81770d3d09e622d85ef0bd6155c16885b309e61e540efc3490c4501ee0d78d950ef21ffc3858595101a116c62585ef0bd60b6c16485b50b762b1a03cc063105a0d0c031882d1b2a2bd410840638512018c3d7807b00f21f1a097c01110f901e63bc8411081223dc03c87dd068a373a03cc7f10ef223dc3ca82d1064601e409788310c8620940d481af0eb636f439d407b80c61ebc3bc86211a0d01e63ee87f100f601e43128af507221aa4414412f9b460e7a031c2890c1a018c097836103be144422841df80c6077c4c987dd05121fc413c862306960d243ad879505a20e8c0c881a9034211042b142798b6609e4431444f835e260a220c4c70e7509e60ef812f05121fc413c870b0882190c41883690f8e113c41485710b9e07f42bf85ed044a0b6c34c8b1e932704bc1b082891ade1fc20efc12f00c60a243f8886303be190c4184863825e0d84144860d08a11a561e58d3c88a31c5432741df86ce1f1c0ef87dc889f1de42c98a2083bf36a44108451089e257c418880d18b23642097c06305121fc4097875b0a3a21443ca835f07360e7416d82c90322077c39d8199035e20942b184bf101a1ffc38584410c4616cc2b883bb089b07f463b41df85121fc41ce819100c604bc3ad851d081203640ef84c71a3d077e3bc84090242122402383c4825f0e740c881a103521cec41284c30a22158a031c2890fe22074031812f10a21e541a4835f0fba28d43ad412f86c230543ff870b08820d9c1b4836b0fba0d241a587950eb60b4406783a306020c1c0d281df05ea08244314063903a0a243f88063104204bc1b0871510620da41b587c712f21cec06487ff0e161104225ca4712c617f40ef8481003631dc1b8c2db178504be0318821103a04bc3ee87c706e2032434a437188a2113c3e3895f10620a243f8839b0602264c2fd8cb70c65018e40e812f0fba0a243f88063089621443ca877907360afc1b88da48897372c14487f107360e7416d82c90766032439d80bd01a21de43ff870b089a110422583b9101a011c1fa84cd104a067433b865f0caa29dc6454dcb88d604bc3ee848113270a243f887ff0e161104227845106020c1c1cd839d0f8e17ec0ef82f500360b6c164895f0cb2197c5bd883080c7207409787dd06c2018c6138dca881f172c2d34063825e1f741b080cf0eb60324227845100c6103a03ac1b1179d018e058836108120a243f88075066a37341d181911ba220944c9851700c537461b5870b088214ac0d88b61163e1a1c62f4dcd86c20cd416889930f2904be14487f110c20bc443380170162033c05e812f1b470d846b7c367182b1c54418412f8eb60e6c1ce8191025e)))) (q (q (q (ReplayFast.packedGroup 6 0x138a50ac58d0aca360a4e9c23113a6164450a4dfd88d6033c57c4dfb8ec22cae0678b2a9bf32bc43cb4df78352312a6fac8111b7e1d5a6f8c77d0ef636fc3a44def8efa0d2c6714da380fe01f261cc6230b6617c2586c77d19c61df42958c390ef6296437687730eee33fc49a882d0ed22c341688361070601f403f839f033a30dc48f4d87859614ac1cd8361063635be0738944961b0c6419a856518012bc60d489b295632c6c3f340a981520bcc0688b0c922f245c3b280cf10ce1f9c1a48b230f3d245e1af834b0f3e25ac3f34237846e245a54fc215118d28de46a88c68c5b05b43b58d7d154618b45524a2d9076182441948c590321824408486d8ece18243af47f18dbe1824371442d95e2213a1a1c16d1b0e1eea0b6c86d0c060d0c3068da302da1d0c3e7842d0bef03dc46d8a1e885b21b4301834305f617dc6b7878086871fc43218a9f0fe20d0c32287be86872a7c43687f1145a0d0c3b6816d0e5e10b43e187cd10da0eec0b6872f145a181430185f708b623143e483b900ea28da462c4b106f61d3c0d48301118a267a216c4bb07a6011c2c989c70aca0fec2168b130a7e128254fc7f10c8a2ac46f780f713ee2a7a65dc6c719692a7e3f88df1070e0d846f78ab106861dc43bb87730dda1dfc3b78a9f19761dea6f8cab11bde03dc1a189fb189a1b6a6f7cab106861fc443686050be617dc3fa8713103e200c41e877d1be20d841c387e11bea37bc4084df5808e164c47c8df383e221826f8c86d0c0a0d0c4d5877c997717cc2fb830101a202f41cd839d19760bfa6f7c301065a0e6c1ce82ff077637b60538cba946f0f8c1f483d1146e00ea6f5c9390dcd2a7e54f8cb49bd314646f3c5650829379648486e28d37008434d47f190da18043f84ddd846227ca59ec059027921b60b68ddd0e8a21b459e8da31096181c4278de10fa1377e6ef879e9bc714fc31f4de1870225e26efc6a90ec92cf66ee8b3c839b03dc253858b063906fe0e681bf00f93776325886c805303dc253802912cd244607b89109a5f2124304883c90db21b469787d0956305b45584ddb838601f26eccdd90f3534be0b6886d0e8a34bc6ed80f71a620c72491c2e71246231a641c51d190534be4368d2e9bb72cf46d14dd98b8210526ebccff071e24120e9c07303a5374e0218dd29977067465d4dd5808601f26e9c1c3024121b6320886c9b9f150c31f486d90da1f1c6c6c7d30c0e1f3a4fcc7d30c121f2a436c16d10da363442787450c0e182442589f91081364e15d880c9b1b05b46c68d93097a370e07b84a71b2b18442c8859507ad364e0b682bb0e29363640685910462328464089d3142b163450a831890db21b4697c78305f617dc49f82fe99231fe42b388b29437286c6484ca18e8e182439f486d82da21b438a880d097a03dc30884a70b360fbc08f81911942181c3fe89890f0932863c089890ff121b6650858710d932de2de856e90db17dc65b886d0f0932de2fb860910da1df2650c16d0bee292c17f4587897a03dc3088587094d286e65a85878b0e259a4fac9e912f733fc431480d996e181c304883e8e2b1d1c3038742889b242437342798b86147c311416d901a1c540b682790c86113238ac16d0c861c523cac5c10b511c5613c87f0889b25ec427416d9b1a36546e1860302da11343e783810bbb1af450f444d9b2605b66e1860302da1144422416d9b86180c50d87950e2a11340b68361143621a43f9444d94361c543e4416d8bee291c50d87f30bba1f7c0d78a1b0e1e200440d85f30bee0c041d180c505b60b240b6844d05fd17760d78dc314363654387881b1b1a181413c832313ea03043ae834b121e29cc09b85dd1a5e0e8c16d82c9073a312c0bd83748bbb20cc11886c9194215942ee86230ace2ed42e182769b9b143c28f8b129b87203450d87151071286e6ca86451435368e6d186030c0a20fa6d1c8410c16212a6c9cd950f8e363411883810631286e50d8da30c0618143fa87f70e021fac2fb83010162031406080b50ea6147448582ff091e12b40fe83b30fda198422d86b51b25286e6d186031b1a08f413c8a1b1b8621140d78dcf102a27d44cf83a30162031405a84f31b9a123a6e7c6030bee12b418080b10182242c3b14dc38bee373c18080b101821d8417f851d0d7e0ecc105856f1b861e6a6e8c519082937361d98dcd0739373e0d785f704220c041d180b1018a030405a839d035e373c279851d0aae116c3ab4dcf9b1a08f413c848f0766373614e81af16861b3c30282db1b9a05ec33d86d50d1214e407984dd0212267c43e4dcd8aaa17a42b74a1b9b46181441e81af0c0a27d405880c10ebe14744c18a1b0f31372e2e18dc58b8215bc6d4c415076625926d2c22f00f9368e40687fb101a211c0d789f513061e7c4068477016203043b2841114370d7c35f8a1b0c45365613c880d109e1fc44bd4d75895a35d26c9c3d107c512ce2598954846b08d458b4d919212346a650c75d0a3e143c6504d8d901a0d0c3c186030f02159c36d4d6f9b160bfa3adc5190eb52bbe5378aee9a7b20d428b875c9a77212428b87669a5f1c544074d2982ee0422683c8250f1932de683884c90530d841ce480d84f2203438a8cb6901b09e46c980ff04f220a4320880c9a430a7463b480d91d62dfc2a387251a42210c305884d190208c44064d078c16) (ReplayFast.packedGroup 6 0x133c25e860f19d6009c18a8259055e01f41738d9a9c8b00dc46d88b3006e193c46d84c9097a39140e9c6e30dd636fc37041818302074c1c84e458c9e00dc72281e111b612f458d86e29c9b08bc1284e45939a246418d8e2b870a33fc03e4e27873a0e6c04682c10369381e41e8c591025380e0f882fe9bf3195434b82249bdb236c3844ddb9b9238a418882150dd5372667483109b77125c2fc863513bb27742c04da58a5612726cbc0d9139a246418d838500f9343e2ea8bea9a0701fc4824bc19b9212624f1cdf70ec5275e178830105fe005c17883670c2e0cb41308ded0735273602081c3022d245e1b08978911306e46ed46ff949e369418b46278c4e15fa344c0f71a050136058847e806f00dc3c287fd1092245c026883b01b60c3c1cccdbd06b6275a026c0370f0a1ff44248917009a08e6421846b1b7a1d9c0d484fd08fe02c4715830e809b339401b87850ffa212448b80f71c9a0c6c1b0839d073606a41658bc0806f339402687f70ff200dc4f187fa806f339402687f90fee1dc448b82390fe612c426380db0fea1fb41878037068a1f5201bc6ff0bae14ac1e587010fde03fc5b88497093a00dc2398e448473339402687f7122e1c043f587ef01fe36f43a984fd04721fd4295846b16c2154c2a8847f08fa05e462f81a7028210643428689170a1ab433d86131abd08e607b84bb1af60c7418d83d70572343a026c04d0efe245c71381110e1223f43cd82cb07fe0e6c3f18361068a37ec18b404d8732245c026877b0962036c3be830f16360d143b7404d8732245c6de8749035213f402688890ef901361cc89171b7a1d240d486ed0ee61ddc672878101ee12ec7268d7b063a0c6c3ba835b0ede0ae43b4861704720e440ec804d016236ea1ccc917139a18346bd87e7163618346bd87e706ce36f425e875f0352365c1ad83990f31365e25e830f061a044472986e2939b245c67289cd1b2e12447038df9061e0d6c1a289a90596380a6fcc0db0dd623f46fc4e079b7a1d7470380db1b59394e0f2831c9b2f36f46bd8d971b7a12c4726875d06b637e2726c0f7063a0c6c15c82391bf7079418649cd922e33946de89cd0eca36fc6de87650352210407b831d06360ae41b0823911fa0e643cf4dbb99e2117402849cd9b7a36ec248852b16c227341ad83451c062bc470349cd81ce14ac6de830d11221d8c370895103ca27326ddcdbd1af636ec6cbc75f1b2e1f826ddc0f7063a0c6c15c823906c207941ce839b061a06a416586929af70d14187830d02220c740f28d1a922f339471c89170ff61ff43fb87f913c712f426784c90fea1fb46dd87f2922f38e467289170f6a211c3bf89e31ae721bc3f34aff9af62b9a4f1c77f099220d46fd834b1a8a0d84570877e922f38e467289170f721eec3db84bd099e13243d987ab1b761ec24c2c31d15fe0c6a48bce3919ca245c427884d097a133c2648843103220ec22d83b913c5245e71c8ce5122e1e0c25e84cf1ae5245e71c8ce5122e26146e08e4c9c9f31644074e4d8eca13243ae4985930a12f42678df51c9e3932728c8670fcd393e29588911b761d8a726c1030ebd361e1a48d44930b040c3b249179c72339448b89851c5a2ac41a5864f1b0e3932716c841099220ca4c2c91719ca2614267864e9b0f2a6c1b08d44930b11dc26889851adf078457a8b1b107d26164c2883f1b0e35ba4c2c34b1a8a0d8454d89849a8b0cd44ddc319056635124c2c34b1309245e71c8ce5097a12c441c89171c5a1f9c1b3861709760f5c07b89bb0c6938b625e80f71c9e1e7c71683611535393e25e86a89c9b13247054d6f9b221e724c2c9851c9a14ac4848927047235bc18e4e4d9b761e424c2ccff10221e64484892710c608e402c831d022227a4279850f0a3e10544b681f11309392e03f88629c271a1c7094e49992e0932723c3af0762200c29584969c8b19ec34480f09c87185c17885fe93b31e8442b89d89c3f38a43cc4e1b9952386c5ebcbd71c3d39061658a9b03fe26cc5eb836b049a38de04381b49c5b38dc7164e3f9c5e38b271ec3cb0ead38ee00f8023093938e6306864e9c6f0d2c7174e35986e19ec5c9868918bd37560128dd49c670b5c6224e3192a220da5cbcb9706d614ac4d28b610aa6317c0d88687163d343e68783909c5f0c840f583349c5b0c8419a82b30471389e187835b068a389c3cd4e2b86b626cc3d04e298a562d82713c3ff0fc510ce3fa852b046210ca712c5671181388e4c0839c8867388c2fc84330639388e1188981123d345e0d38d169c432b3c3f64e1f9c3a0e8c1ce82d5163d38760ca81a50cbd386e1018d6c99530bd46544e198f36385e48487088813154c20484f50d59310e309891f06d6310c2ff487592d60b2c0ff887507360c1c17982f506ea034432882a70cca00f41224e1586d63032709cc5f01e202bc1804e118a562fca568c44515a1383e39287e9105a1e82706c7df1c1738143cb4d11875e34444014e09803e008c503871297ff14ac48f8d11132e15443098615079e10645ff49d793ae1d9a6b6cd6d05fd381e3af8b1b0ea10b1616284fd131a261405d80cd03ee1962162c65f163e0b141d04de98a1637a2702c9090dd5380e3cc8b1b0f15380606c86ea947f2b3c40c4985877228fc4c24dff953e0c422b1c0f70ac60c72026c0710302013408b4d8389fa)) (q (ReplayFast.packedGroup 6 0x1d8a3eec83310220ee42ba81f107221d7c677898c8723035c6e441d3805200dc32781d311a23204446424f8796297a0e9c0370052193c64081d3049e2344409424f9902370c41e8c591089074e0e980290c9e00dc6e188d10b1d074e014864f006e1f7402381d3112e093c18e810f1155074e01b864f00521f7402383d7132a01041c88cff10d603d40e9807d0d7a34941b081e115fa2aba435c8db03a51f761c880290c9e33fc11e8aab11d621ac46e80f5130a14ac60589e30fb9302e62c8ccd1b361b5c10e89cc97c308ac4e64aab8052193c01b8dc307b22aac2ca88cc955700a432780370722370c5558aaf8ebe20cc4c78810955714ac675883711221d8a1c8c02907220104023803700521b1c3278cff11ba03d403e8d251add237646d86e3093b395450f4391806e0dec01b80290c9e234401b80290c9e33fc36388dd01ea039c5578aab093a287c35e804b07211276295849c955f08bc69281e1163620fc6cd89cd0dc512764a2849c955703d44c2c83f0dc608ac4e68d9a90d703dc46d8cba88671b1c219449d893a0f2c4074233879608ca363c0f7132a166e46d86c68b1f34e43db45859b321e72014c0290fee1dfc32780370c22161441488350eb61f8c2cd858f10263594555879a8b372bd4422458580521dfc3fb864f006e18443da85850b1e2b8c52887e31b0e1e6a2c2c0290efe1fdc32780370c22166c62285848b37166c30847af81b622aa014c64f006e00a43088dbd10521d6c3d787530fe613f44c2858f10d60e0c3fc49858fda223422d81cd18561fd2414c0db13091ebe3278037005236f4308875b03c2185c1b388290b1e21ac3d748fb98221d8a435c61101ee265418d83ef0302047a414c64f006e00a43ad81e106ce185c43581cd123e1df4557882890d70d9c30b83d7132a1ebe48f8af5107d1d6e68d8345114d08ce6db8dba805300a43b8864f006e08cc47d87f50f5e1d6c3ea8afd06c21614308475b8c22163c3f6875b0c3a2884435475b90d60d243ad486b88b61e340378a7e8eb7188c285875a8f5f00a447d87f5161a1fe2119c64f006e184401487a70ee21fcc11987d50c2e0bc43d780370ff22f8443587f497c32654575c3c9188d22361eb8d79132a1fd2119c0290f4e1fcc32780370c221dc411987af8b1e3882119c7f904660e0e60887f4805300a41c1888d006e193c47d877d0a56225c3d7837b1bee1d22446c3830f0223ec586877c870700dc327802911f60e0c44687b30a5615ec44b8be106f637dc3a6488d8c9e395c3278029006e23ec1c180370c9e0dec47d889715d60b5c4d486e90eb21d544468e3295d7384c06c8c830766302c575879887070e0c3db8b0d0f652fc61a48786961b173c5f843839cae2c346f783831a8a380c3b14d45840a25441b08319043a34fa1c1ccff01b20d2c49a8dd31a8a0e0c03e4def94a21e646c3c3491a8a31161b08ae0961b166c44b40978ec631643ab40298c9e00dc3088097188a163c0148df11bde2c32622c781188a30443be4c458f0208cc57a81e0812f00dc3278ce5012d20a641988111aca1e6204bc09710521c6c4038827106e20fc58d82d70a5607844488763069635141b08c449053395c71a8e4518221d7c41980cf164620a46c387989caf2b8c0f04e4598221eca71ac34b1a8a0d8454d8d9118221e6204bc233012e0784058861706ce219c6bb4e139c261d7a647c50b191d1cee3118a251272146439d4e2582ee1262621cc430811384e40f87131006386a701c71b100e209c70d4df586c22a826cbc79d1af7242450f4d0f9c4a1eda605c0971bc92616188889d83e2227247dc0f7063a33fc47d423381ee129c67f8985063a0c6c1eb823303ca0e1403e8dd51816338e1a2830c812f03dc08e811b012e237a594c51d16512e5e21186aa95f3020c3a849dd81221552414c1a910510b5670884450a562d8471d84911c8e11ac4a8836b06d22e5c16a84fb09ea276c64b8e351a1e228244fc19107450b561b582d51c262c7a122c527115d044e16581ff048900de6728037113e21346bd88430226133c40c83cb099220ec6868ce289a316f43d04113913e00dc6bd88431092044c3dd84d1098e20ec23589dd0162035c57c876693bb00dc44f811313a21eea268c4d10dff036c4e84113913e1ff44248ce5006e35ec421884d0dfe20ec2638819022606e406c87670dbe06a441488e28227213441d84c710320f2c0738113093617f42c0821d1c06165c12b41b9879606e43b381a913ba0e720dcc3cb10761c94405872301fe04fc0dc8d97005a1fa41f2886110ce006c6fa847388e6029424d4df581aa076c2c046ff913e212401b8d7b08ee040c26887670dfe044467149cd8426094416f82e700f91bfe3fe8047037203d436f86bd06c21bfc42887a08dff08ac109893704a20b7c1c841b9939a045c0c881b910521bfa6bdc0f719c7236c36f489f8c9e227c01b8ce5108a37b425e883d099e204c1e584c91a1a20d244fc64f099e00dc672889f1bea338c3fc8c590fd9338e6bd8ce29beb12f46fa811111b61b8a6fac4bd1b91227e327803719ca227c08888db143e133c72a84bd0dc533ae7278c591be9227e72280e70c9e132425e8ce519d620dc44f883e9ca714ac24c4ceb9c8a193c26484cf006e33ac7298e4e9cab316436b4e5381ce227a675c11301ea) (ReplayFast.packedGroup 6 0x2f0e3e787cb18b21f0a11dc4c9008e16544e483fb078608ea5cbcd9518ca3024253818d0a8a102c2858bf8961b084c3704afd8cee197c6558d6c957f0afc1cd423b88d201cc050823b0ffd2ac62de845b15052abe3d98c650f552aae0688c04955323543754a95817a2f7a51fc449088e18da4f1c2130e09014601b87bf0f9202a44f187a300a223dc3c4405193ce032c66f81a90f7a0e8466d84fd03521f143e086f905820b3c382831103b202c402849e3806e1efc3e287c10df2040c4f1874f147e1e22549c8f70f4528fe4eb8c210f79279e1a28cdc93c71efc3e287c10df238544ee836904160bfc18382f305ea034432a8c3d0ced277670a839b073a0b04167865f0cee277427d854b186e18d24eec9bd01a2360453b81f905fd02a601b87cd006e02a43df44e38a56138a4c6c98d0f1926be0588300830f0cd40c3833a92b710d42e2488f81b6223c64642d592b61d8a0dcc1e90db502a601b876d006e02a416a81b906f61e8c3a780db035212341d989b30f120d6c54942d5806e1db401b80a903720dec37c87c10f8a386c3a740a981520b524c6c939116502a601b80a90ed926166358c370c65255e31b86350c2a31aa47dc0bd157d22ae5548796815322ac05448dd868a22a20c3c187027522ae01b88ab0f462374474c36101960d1419a8d59061923760d48aa091571f143e086f91c35225e54a874a911b085c370468f86ba0d7c3c342038f0e069e48488c08153193c01b87c90e9e00dc6de87a30152395c54d84328153081406587c50f821be461080a90f1104c630b8634810b13f4067820308fe1a3c32f846f034e04c42ab8085029121d612586dd007901560408054903f24e4382445d8a1637420dcc81f03710b1647e800883731f7401b81b90f7d080e06789bf08fe11bc10141b9806e1db40dc80370df21f043e287c90e9e06a427e88910a5e14ac3e584bb0f861174162485b86ba26ba0dcc1b9103f132432741b9806e1f3401b876d037200dc3df87c9099e1f0c40f80cb06962b3c48e87a2815326cc17f8307036202a240fc4bd0f961f143e086f91c651b1e3b7868b97861da20dcc1b9006e1db20dcc1b905ab00dc3df41b9806e06e406582d5197e1e8a16ac0370fa21f243e287c10df20da41b580ff103e0f6c25d87cb0a5611ac16a8e110d162d820dccdbd006e1efc01b81b910b61f2425d86c690d733ec1e746c787b615ec01b86c70f9506e601b80ff10b60f6c25d81b91c621e8c3e887cb05aa1f3a42dc0370f46207e3e48acf0f851f7601b87cc8af30ef44cb84270af11ebe04781b48e4b02344ee46d78f1a2f8c189468b879e2b4435886b503621a2c62146c789223444708891f088a0f3c309861517fe1ac427d86ac886730843c44399842e231a1c8c207007908e61dc879083731f0c25d87ca81970d9c3de4037804a08e43fe884907221d9c0d480370462388a01bc0250ffa00dc0148239004e1eec1c88767109206a4065804707460afc0dc80b1060e1b7c0f888e88373011c01387bb0e4a05fc52887a117c21b7a065c84d004e1eec0d4881907ae32d442183cb073a0d8406580b106021b7c2fe89e711c5032e01387bb03520e741e58ca9135211dc40587230372039c24d85fd09160c0417f858109e6032c0ed8659183908e601480250ffa1e1411c80db061e0e6442443ef86b61e8211cc02504721eea1c8c029006e0dea11cc0250f0a1ff41c882390ecd0e466e088488473009401484770e4608e41ed8205049f0bfc18385750ae20bcc17a8019172d08e60128029027e11dc405872301fe206410282ff060e0eec17982f501a9074e1f783d683870b5c4ed4029804a00a441d404d90ce1fa44848b230f4100a601281c3005200dc42481d30ece13f4363884308d6013401281c30f76274401441d38f76035c4e841c38052009442481c3005a011c56f88188387009401b80291092040c3b381c30162219c36f87e9126e309c3d041c38e4a04840bf81c300fa363c117872510c60b7c3f48df304a100a601287fd006e00a43dd88490f0a36f43b388910a46255c11c4029804a1ff44248785105e202c39180ff147e0f6c01489b318fe067443a4029820627643b34025806e00a40e98027004a234464083d7132a223447b8dbd049e381c422424f8b0a093c29588fb072220dc6c18814872336fc727424f907e20442e7845b0b7a17aa013c6d7004d009601287f7005200dc2198037005200943fc87f70d8e0e0a012c1d3005200dc1c880250dae256412746d7808e1eba127c03700520e4402383d7132a00b40e986d7108a20d4409824f10791b5e0238041004a1f7436b8ab1118e08ac4ff46d78a561b5c41b8233101d1b5e48283610dae287c11589ff15fa1f9236bc52b04661b5c44b88db01ce376a3eec6e311b6043c6e4439183a600a401b802719ca0e4208ec0b1130d009e06d811d0622009c42d43918fba00dc01481d319fe1b1c1c8884519b2173c2bf8af5043a1f8c12889ff057e0b9c2f685bd0f350e461c8852b161a21ac41b439187b6207c3898803107e20cc1c88dc90ebe02c40d484fd0dc612140ec847f0aae10641df8d4290d72244435489781ae22443ab47dd87ae00dc01489950fba211441a8813107a0f2c50380e71bd91f7601b802907ae26540e987dd0a56304441b881508b6154427e886b9b7a))) (q (q (ReplayFast.packedGroup 6 0x33c41b589ad178a2f1a4e7c9cf06252f1e5e38be51b6a2d9a610cc210f792236186888d0e95374e324800c9ba30684061810493831e644e0875e9adf06646b74dc394ee31dc5df8bce8fbb0e6c1ce82db05921f726dfc699044936ee3a48c8b185136de1a487909b57365c3b14bcd82e606d25dfc199179927d65e28bbe868f0d1c4fa4d9b875a15ba6ccc01d02020cc44d6407b80f61e1a6cac01b14ed34fe16b8d3f049a088c4d6c033007226b2616c0ff01c12b7656e8a368253185c23586330c6a15bc2e58531077a0efc5d682f902520cb24fdc9fb11c2047a4cac2d1185921fe266887f0236048407a8dd48287050c23f41b7868a06dc671459b81ee166c25b89949b1f0ebc2be4d4d8462320425a8b168c5f08cc1e5862f1a99290e2098a4283cf1b6c0f38334998333043984a9f953e1e0a6c1c78911fa1c12673c1e50de5069e0d38c838432339a0d3c1a70ed11c661cc879e801b1c640068625072a11dc02887b5006e320c3a04ced99da1ed26b7c1ab0ced00361ca86250e3211dc02887b51766003238cc3950c4a00dc23b80510e321cb400688691a231cb468887a306c233e43b54d1186ce1e940d78d11069226cc3c34d1184020d841b387a515b71e1c49c88c091df0584287806313fa09bc149471991de2b6c1ca8625006e21a439489dd0e312b6e56d88ef10d12b6e1ca8625006e2b6c00648ef801a18941ca803706ce07c46b78ce30e621dbc0d788f706220c343c580b106ba0e8c688827d11dd35be1b381f11ade1cc40d788b913661e2a6b7c1f119c50036312839508ee00326a7c01f1a9d358e35e86f2834f085c36d407b834e1d32006c03700f600346b1864f1b0604fc0e88d871ade068447b8d610f35361e1b083670f9a07860f08d45868a35126b7c13f1ade03841874d459a8a0cd26c1cd63001a1d841ae830d03d21c22641c35d068a320a6bccced0efd024e04989c49adf0d1431080309ac700346b1807b06ba0d1468880c3035e21941b080cb16ba0412688c1af04c21d425adcd1116b5358e327807b001a21a41b0836703c2357619a8d451ab9358616883a09ab335641894d45861a33fc42c4d398f123086610874e8d171a2c3a44d1b85b60e7a688c8d511ee1bca141c3350c4609741414ceb91ee1e0a23dc47b077e21f40854aaf89222abc3518ab90f0d2d2e43487b4801b01ec02887b5035e00341ce83a306ce1e941a482d10f0d003602887b500f606bc1228ceb0f5a1ea437a8c41183a2d2c1b0836706d61e9419a825d001a13cc31185b3129a169a006c36b035e31042a985571ad2267c2958461163e1a1c0798109020a003443e4b4b87420b6c5a54cfb93161e1a675c0510f6a01ec11e81af1afa0e841b0824715821e8a353c30d0d4e085c4c5872a99830d1419a8ad383ce1b9a4eec35d191a0c3a03dc03700a21cb43a0864f13ba01ec27e872706ba2b4c45386a695a700dc028872d0e82193c4ee807b09fa249439349dd86c20d9c39781e106320d1418681e50dcd01ee028864f006e1d04396807b15a61ca4646872703522244295873f18ca2772646c35d11aa1a9a569c0510c9e00dc3968ad3061a0d1472b4ad3806e15c42de8ad30e5501ee02880370e5a01ec187498d92021b9a03dc35b19820e6a028c03700a21fcc39980c914b601443fb87f3006e323403d83610e66141427e87530696082c4c64ce5854e15fa66ec5c31665323601b80510e66258c3f9407b80a200dc3fb8c8d0fe61ccc06487010fd6337418089410a96081403d4cdd806e14143994ccd94ce1f5265fc3b90fd901ee082807b0215323602880370e661fdc64687f299570efc53b4c8d81921c043f58a45060617ec2fe82f305ea250448f89770a5e152c4e5810500222df2641c7e306ce310a513c20b1851004e06489bd028e291c4b184f309f2140400985fb05e60bd431186590b66289a63ccb15074531165238d6312c52f7e6218bdf14ce1f8a621cb1507392f7e09f885117bd30f62e08271051d30ce2878d60944f103c35d46a384f22424513890f026e1a8a615c3bd0909307627d84590aad2d2e62083a1130a14bc5a54b8389fa052a4eec99f0e6d1c6643287268b4f30dc4508c6b0b4d141606489bc80a300dc02887411046201438b88350192299c3f18301060e26f42fe87cd172625dc00d8a770a0a2c541ce83a30216022458f45058d9a1c6438b8823027e141426e894104162c7c725879a8883042c61983a080a300dc0288bff1c2a110439e881b035e21a44eb83a306d21f7c4ee8b830eba0304180810b05e63046044800f18ed2e0e1058e0a93bb06bc17f830718f20bcc17a80c5163e195404487250d0a2e0c0844441806e040c22089dd0e4d11060d789cb148e258c22083a3048601ea4eec0370e72275c39889dd041611324eec0370e72275c39882ff060e0bcc17a80d10cb22774226c44d0e5527766d589dc981729dc17f407b8bfa0bcc17a807b12ee0efc32a86670d0a00fc0328b83192d302630a85270c692ffe1d883ad100225dc39a4051803e1c3c22086e4806f00dc02887d296a72d4c186485790ae1e825f1c4e50bfd1f760ca8afc80a301443ee4be199b20c2a5efce190ec125b61688ae68477033c0da40618b820d24138896d051e0b9c030405180a202a401b864f099201e46ca8b9704762f0a1bdc4c906f5) (ReplayFast.packedGroup 6 0x1f6e1a58c328f5f0d2461e479380462b423acc4ad12a51b761a78d5a8c5f035c460462b86a2235221bc43707890e163938851089905ce066807b02e506961d6857482e700340d28429147e151c1cd839d05ae0b6c16487730e9206d46de8b7b02e61dac2fd86130c2a18dc19882ff155617940fe86590ade0ef435d41a595c21ca2066c07b01f2069409f800d08ee28fc1cd839d057e0b4416d82c90322065406682fb019e2364183830103e217ec56a86330bca18ac1a489270c5e37b438d8385046201f4360c04104a118be6cd87dc8c571bc43c78afc819b08f42cd8df30f0e04fc31585150a12033458c462b8c461bd43d48a3f0b66170c2e08b1909b627944c2459b868a2fc2251c8510f3d12762dd89e4834b214451f839b08520b5c3b98df30fba35f20a1cae10f0503e657080f882331cb447b872a81f31ca41cd839d05a20b6c16481950e56046447b872c819b09c40c3407b801a151c1b0836706d20dac066807b0f7a1f1437c874f0a2e0d2c40f878905a203e203dc0cd034a01ec1b387310ea236f43d283670e621bf43eb87db047a0d844d589790fca18ac3f0407b834a03341b08ded06c201ec11e836b06d200342a3814312f2293c4d584a3057e0b442cd849d0f2618ba24ec1c7126e218c020805901461b8c233849c8c5f0b441ca8cd7199e1e3c315459b8eaa1d643b1862b0ebd128e2a38143149e0a841d18d030369050e393834b028637ac39541438e720b441d187af14fd01ee0a189ab0e9a1edc1a585cf132a01ea0d2c0cd06ce00342a381a50e621f6c37e87510ede145c6de87a51c821e2c1af83670ede0d9c6de8baf0f49109628b85150a121d2c512893a87bf09cc46041a5801a0d84066842906d60da40d2854707be1d2428b834b084a0b443b489390db510963a4834b0eee03e21efc2d705420e8c5e389da866302f40f9c2f506010696066836b06d20d8400685471a8a35f43a683a30a2e1eb43a6834b0f5e30e207cc6230b660e8c3d785f0819b0d9c07c87bd019a279c3d18cbd0df21f043e2836b06d22bf2066c6f90f821f141b387bd06c21db470d87a303e61e244d981a5019907ce1a2881e819b1f1437c8b1f06c20d9c3de87c10eda386c3d18345066a338409182d706d60da40068547074603340a780b11ab1033623580cd17260cc423f40f981f207cc1b083df12f237b465e83611356033c18085fb16ee0bcc11e8369163e1a6411280cf094610944658a33107d128e1d785811be10f7e06783010bf62ddc2148cbd07bd10a600e80210dda0b5c12543df819e0c1c1b58369040a1dcc57e41f3997a0dac1b481198dca1ce439a8afc81f30dac1b4836706c200342a380f902321cc43ed87a50dfa23dc2cd89ab0f161f843f282d1074606941ef411986ce0d8408c89791356050c3d987b7197a1eb437a836b06d200342a383df072e07ca1efc6750d82173c62b85ed0bde107423141f38dea0dac1b487ad0cee19bc1b08a4f001a0e8c16887870692249c19b8123002a02c443f862f0f55005623588cb1726051c00a8056828708f46718df303e2262a08cc4a30e5903e61b380f90ede1e9408c81a513662a5a08cc36706c21cc44bc87e105ae1bf43eb87db06d60da458f8119019a0e8a08cc46b0dfa1f5c3ed81f2819b1a1c33480cc81f30d846a28d7d1ada0d8407c8d450f5a1bd41b58369163e1a6434386691a8a1dac37a87a9001a151c1d1819102861e1c1a48119019a11ac3d686f50f5207ce4d28b9309f22d144504119866e048c3b587ad0dea1ea42a387b3096e03dc71f857b13ea00b408c80b1029d050e34386690f5a1bd43d4814303e6033606680bb028a317c32c8997140e2f141ef803c83e711ac4d28b9309f231ac45085b70bd9050e3d686f50f521ecc07b8321043a091c36e81f30cb202ec2378143029d03e607c872c866313cc27c862318d636d20a4c67b0daa2c9c5d08631148631ac2808331029210a42f840f98e520d841a2833519c20b5c39c86e5027e0dac1b4800d0a8e2f5c1d186690d32069407c89f50e52048c39a86e515a6124423581850642087412386dd03e200f418980b1134a232c5c984f907c231ac2f74ad38e721cd4372814f01622b4c189414f8cf61b545938ba10c62290c6358501029e1212521c46d09f213a2251ccc119c503e639c86e506d60da433a86c105ae0d8400685470af6173c2f685ef0b66107431184630a2a14242ae855907b6315c20a83d70e7e128c07c8a429bef29443cf4d6d834a0e8a212cd6d1b2a0c020a7c425029d2c9e2fc8b269b87024c31a8b8f1bb536d62d985ec889703242254b65819206844e5830112c6003c6e1453588da14d2593cb93186d12560d080c3092a041211dc00d0a8e173c319863707360e742fd817305b60b2411d83008c572d942e783610c5615fc5938bc096cb173c235836b06d200342a38b6501a2033c6da82db163e29dc2ff4db59b6a0e8a6f9c34516b537c64d588069b870bcc6e14def8f3e24dc4634b6588d60c0418382f305ea15fc1128b6509012e2e5c78b8b1291346e0d58d1a9bdb1b944bc8e0880f708f45ad807a920b293c48240938c2618540494ddb8c6618d42e98b66812717e40494db58f5e17ba6cccbb70be208a46cc824a9b5736ac3f24c2198421e225e3c01d1c6d26b62e782d70bda17bc20e8ad5169e)) (q (ReplayFast.packedGroup 6 0x2e4c27984f90c4616cc11b82db05a219dc3378014846f1f1464c85a682730d846708123068a0cd41b5807b03a6374407381a10d9e310404580cd0eee1db411b8c4d02721244251c14f0745052631185b30b862d7c2b783b90a7624b43ba41398dde1ddc12e80c3173e0d143be846b134a15945c984f309f209dc31185c30b662d7c2d381391b45022e1a281d30c0200342a380cd0116128c51f8149061e23540588a1f0d72024c56a4149868a18940a444a386c20d1424fc335092b16c40f7856a88870d140dbc8d5140905263a485170c461a2c2d982d1167d022e03d80c303420e5424a808b074223dc0db8ccf09e6271456a408b8886124403d81d30c02374407380c3173e068408586cf188200342a3836106d63384091831b0f8a1f3c2e7814f0bde022c0a4414f86d6180403d80c3173e06843678c41001a151c16d814e892b01ec6e880e701862e7c0d086cf18820d14066876d0eee1e042e78e3f06c2346c56a8637171e2c9a221c07b0186068424a83a105a2110c47b81b70f3213cc4d2444380f63744066877d01da110a24ac07b1ba2039c0d080c302161b3c620834506c20dac67083350246110c24f82db05a2051c0a5800b09e6140431180571aaa19b424a87c50ce9127e442807a892b23dc226cc01062d110e0e9860100f6030c5cf81a10d9e31041a280cd0c4a1ddc3be8781134a173c2798623092a16cc5a78b3f05b62c9a219c35d0c4510762ac855d09490a8610c89de83a7074c3e880cd00f6374c2fa876d19be192458087cc83a701ec0e980cd0f0603fc23b8add1bfd07861b389c70fcd074e066807b0c4a374c2fa86070c1219240e981e1027e0d744a9830d03e20a8456b841d084b16441188c81093e20c220ecab90ee90a86685878083c3078415d877f05032c043a441e1962a1e04422876318ca13f44cf881483a7364c3be417386c20d9c0f040cd80f603fc23b823d05ae03340b98601001a151c21482a111d20e8468d8191034206640e9851700da36b40588b9f012627fa0e9c07b05ae0e840d0874e82e7033403d82d702e61f3458880cd02e600343e681d30e9e0d741b08d5d0195074e03d85f5160105ce06686490fa103360b98601019a1de20b9c17315c107360d083a082e7003403d82d701fe11dc1b38173039a1d4428b889f00d905ce0b9857b06d20d84006807b05ae08f421482a1039a074c01982d705422c7c34c834506d20dac1b0854700f62a141d18425125e36620e9cbbb13ea1a645df41cd97ca01ea0dac185189a2394190417386ce01ec0da86fd0fca17640b941b5868a08f41b08e3f01ce0cd412e836700f60b5c6e8842902e636ac10081818b7a0a020b9c2d700f60a841b4836b001a151c2e78d8f0bda17bc4d6841d088630dc0f8885f0d890336306862500f6374c3038129047a338c6d681f1016205cc066864915ae35141b082d713362c4440941738c922c24422412995c61f9a066c0ff046a1fc203dc62500f605b43038601019a04a43dc87a30f6e161c1a14129819a01ec3008625025236344fc87d1097a320456b876d0f8635946c14129819a01ec30086070c4a06d403d80cd0c4a180430486070251033603d816d0e5a18043a286250c921d0421980cc82531d6c32483951b7a05cc09480f7097a25e430884a7039a06040e94129907e20f460d8aa7025110ce60d872706ba0c3418781f10d4d0b564e98c8083a7074c08f41b5885a158c425417390da161c3b141299082233c40840cd8e2a32843a28ad70e6d01ee03d800d0a8e033409481730df21f143de861715a105ce03d80cd02521d3c428843282df11343934129819a01ec3e2839b05ae0b443b6878902522a4a098c4f90a02056a094c0cd00f61f0437c87dc81f3279c3d140cd80f600342a380cd02e604c41cd82db05920e740c8885101f20b54094851706be05bc30b82f114c105be51f800d0a8e0e740c886fd011a06d44a0816f128a0c043f080b1096e2872094ca3f0dd204a43a842d5947e1e2c378812884771ea437a87b313ca14ca098c17302620334006854700f60e6c16882c9147e2b4c47b87a50dea04a20b9c0cd00f6128c428800d1ba603e409881730a8e28fc11d82d51b220e6c16482db073a0e543ce86f1046202340da831d02de03dc5b08cd6847701ec51f85cf15aa08ec31b80210be51bde1a583490e95128e006807b01f20334098823d10a2128a317c8d50dc1128e6f987870b361d3437b890910c6145c31789e882e71d9435484a2826305cc066800d0a8e01ec1cd8ae105921ddc376876f0253023409840cd9172033403d839b0252033c4338082825328fc168800d15a623dc3d286170c6618d46bb85e50a46270c37a87ab025212cc3d94ad38f162bd451ac79d0ace1bca45cc0cd00f60e6c16b82d10ede1da41c28a351af90e160d388b881f300342a3807b070a03e439886170e721b94568cb6b0c6a02361ce839b011a2f3207cc07b01f10e16066807b0709261623589848887110c69f4a4381a2360246cc5b711b1207e2c9881e93ff18046ed49858bea350a0adca3f130905660ad815888132d0c20449cd9b0e21224e3c345146d254e3498b5a80c31034030493b895e2e5a477ccff13fd236630c8d088d470d7c477462786961a8a2f9c5f30c4d21fe3048e10800f001c4e6481f8976271a13cc35f04f1) (q (ReplayFast.packedGroup 6 0x1d82264c625085b0d0c21644c18ed612f63c3862717ca1d32251c4a30eda26cc0d786490f9912ce6148756819b03340d784b2894703fc1b0827b082e18941a1842d089a128c0d784b3041626cc6148748896726cc3b544a381fe0d8413d84170c4a0d0c216844d0c921dfc58a89b2889b14741a5890f0c460cd40c28d55089910b66e98625072a1ec420ec64900a1105e31281730eda192458589cc85df123c0f8870c850710dc24741eb99fe07aa139c16d00a108ee3d883431ba508de10e8cc68407081461441eb8d4200220bac1af0f99052607384710931050e2578c5480f70b245df40799212352a012c07b00f200940a4893f0f06050c3e8414980f601e43a280250f7205b43128395006e0524261820b0f3e144451081df0fce0d9c0f5407b80f201ec3e8414380f21d140238149004a1ee40b68625072a00dc26188c70456050c0038df682870704657407b80f605d403c814303d71f9c30b8ad51a65050e03c807b004a1ee40a1874482eb01e43a280250f720d9c3f3814394a237ba03dc07b00f2050a03dc02500f21ee43c1816d0c4a0e543a280370a8e20ac38f880905ae0da41b58e1b00f60e8a0a7c1f910b9052603c8139802620e203cc02500f204e40a78625072a0524312860706861edc50d87a2827301e40a7813882df1e5c702875c829f05b43128395029104e601280a980261ec203cc025015201e4394872d02da374c39e862511a2320432487370e8624ec0ba40a98e5a05b46e9873d095e01e4394872f0d421b9a03cc72d00f205b46e9873d0e721cd437280a90a3a386c39340a982da374c39e823d149624ca03cc72d047a292c0b68dd30e7a12bc39f84c10e822184398852b098a1cdc03c8c4b153606a40b7407985ae0d846e3872e805327f43114025804a1f4401480250c4a0e5409c80a90c9200dc6c680790ed902a60148139004a18941ca823d0c9202a444789f88273004c01287c880531cbc012c0130c4a0e540a78139005220e43c180270962130c2168024805304e40a78013072a075c312877b05aa192441b8607005105d662c873e829f004c3128395047a04e40a7883901b60c3c6d68cb10fce185c56a884b02ea158c2168899006d05d631284b1098610b4054414f827208f40098625072a053c32480a902ea075e264882882eb20dc2c38a2c829f18941ca86070293192401b4139956633fc57a88dd0e6102b662c8736811708041658afb153501ee5e3824c80ab008c0108580802701ec05680550192004c4ce808a80270154009863b00f50156056801300aa01ec3d487ad0dea1e9430b81390c0200342a38b6b0c6a346c59c808b029206646b78663190e1b645d5846b0a69052603d8055002602b409c8601001a1e9430b86330b96346c31a8b6b15aa1edc1d085e513861eac29184b3047504e6056805500f603fc3dc8dd30c0e1edc3d181391a9a08c42c887b5035e0e8415f82d11186094a09cc055015a01ec6be813916221ed209cc0550c921ee2056c01300aa0dac1b483670f4a04e43f3401380aa01ec00980ad0c0200340a4808b147e032405b80c70e9a145c101834b0dea1ea468d82d1125e0e840cc89950ba6197c32c81fb0ae10526056836b06d2052409cc07b0c02032459680ff08ee2ffc52381390895052602a80130e9a0d2c1b087a3066a0c640f588c0815b015431280ad02da181c1a187b90f461edc177807b015a05b402a87b90c921ed40d781490026015403d80ff0c4a0d84056816d0c0e0d0c3dc874d0f6e0d2c19b8649128e1ed46888aaf0c5a2ad43d540ad8026015403d8dd30f721d9406486a9184e1e7a009c07b0342004c1ce401582ea02b46a7401380f6030c0098601173e06843678c4106d600542258301027317ec5bb401580aa1eb41b5836100f6004c0d086cf1882030c1d182db05a219dc2cd866f066e048c00a814e802701ec0d0839d02720154009816d0c0e1ee43d182bb0f6d004e03d81a10746374c38f882b00f601543dc880903420d84168879f06920cdc091833504ba004a09cc07b027226720a4caa10ed504e603d8055018606841b583690d9e2e7c4c4876b0eee2d92098cbe50f05033632487b480ab074c02a80cd026204e404580b1061e2144349413986ce1d441ae8c0e819b04c402a81d30c0201ec00680cd01fe11dc3a4876f06ba145c1b380310116064405883a106260b440d3413180aa01ec06681a1167204be3b788f713061e2a02ac1d30262015404580b11b59022e03d8b2d173e01ec3008d1b147e00342a38dc280ab04c4045834503a6180403d800d019a18941b0836b06d2338419a805513561bec3e2874f0f8234e428b813304f624bc3118cdb03ae35541898c0101621c142b789c3025e076413983bf0f8601f4364807f17ee1f2a02ac345066a1ddc37687490eda145c6ab86230d1616cc6aa827b05a22d7c6008417087a0c84073812f0162031c189816b03e206441418055021104be08281070ade270c0d5812e8263022c1a281d30c0201ec00680cd01fe11dc09f81a10186374462086cf173e039c09c8d1b07420b44098814913ee24ac3c441498ed21df420e86230b820522098c0c301da04c44d2413980f6074c0d0836119c2048c09c84430f8a128c03d83610272110c3e28345066a0974670812306d6030c5cf81a102161b3c620846b134a) (ReplayFast.packedGroup 6 0x38457041d38f6e0f4c3d941cd8ade109c23e4181884e15ba094ce27073a0bfc2fd8b7a81c302a42a3839506c20d9c009873d0fbe1f246a287b101c234f43ae834b066a0974094879704161e5c6698180825324d44938939116a38044f440e180260d843e483670fbe35143d888010e1e206c1b4836b197a2bf2054c0250c0218941ca8037001a1cf204bc773075a2ff203bc73112f21f82012c0770252038423b8077004a10443b28097097e02a43dc81cd0c46074c3cf86a904f217043f385a918620786058886683a701dc0548a510f71073603b834b06be1f9c4b6879e8153025c03b80e1097e02a4012c02500ee04a631283950c9d009604b807701c212fc2888025027e03fc09487b90182289c433879f0fce077c2e085c30b52070e06f8c30825301dc094813985ae0b443c188f70f3d04a609481cd004904c61a28622825301dc01281e10261038603b81388153226c3b2407780ee02a463280968153025c05488eb00ed02a6312820300ee0aec04b807711d602a4312880d1ba61924554823a80ef038403b8097098a02a410881c30f0206e404b802501fe04a412f8af70fcd06e60dc830c8387009432480e1015204a40e981c284bf34ac12f851d1aea188c00485ab1212171212fc25f0ad607bc06f8c31030d097e20985b1030d074e05480e100ee025c2628d2b115106d60f48a1e82530d841b3849f0fcd01de070802500ee04a43b6847701521e8c1028c2908362c12094c1b5004a21a4094864908a106d6012812901fe0d841b387e7015206d419b41298c92038403b80a90252074c3bf877d12a21e020e9c025038721a401287b514a228a4102879b0b662b8c61487e70ec214740ef4129804a03fc1b083670fce0cdc0c28e3e80ef025c07084c50152009407f80770eda1f1c04b80e1098a24a401280ff012e038405484c500ee192458a8aa101520d8424f80ca80ef0c343088b1700ee2c1a070c649072a038400984bc81c3074c054802501fe0c3c070801317da2a143cb4077962e01dc15c80fd063502a604b80a909722344094802503862d443f341c3804a070c227859a82e7173c4ca412984be04a41a287e706ce21a401241298c920d1457f87e68153025c054864911a213140b940a9804a02a412f834102521df458d87e706920d2c6dd4129804a04a40d78349191630a44d986f683870d2464581c2868302a412f8025035e1dac3d98b1b0fce26cc2cd425f8c9200943bf87b5040a2b8c61487e706961d82054c34506b602a43f3417382e608ee31283950686014411d41738c92097c312834502e61f9c4fc8b1b1ba620ca11dc625047505ce324825f004a05cc434425f8c4a10b20e9c0130ef5070e6148a510ded02a6571825f15cd025e3128097072a070c0e980a90946193a0e9c09707321ee40e983410fcd074e04b83990f72074c0124399812e0e6420b8a368733025c20b84c1102e00943c18039108e06bc4be80b1062607c41cc824d05961e7a093c617024e14bc4a0832c8983025c20b80131072070c251c4ab0a22121c3408425886a188a20bc09706ba1d94658899d00490d060128097166e1d941af88730f3d074e1a4834b0f3e289c3b241c3812e205c4208c591a65033653a83c4815304e404bc0cd012e02a43248625127502a606680250c9202a415d87c30ace070c20b870883870aec3e540a9978603fc0f540978152033404b80250c4a19240e181d30fce185c0098ad5106e10943e441d3872a0d04009883519a62c420e1c0cd004a03fc0e184d31902074c4198c59106d10762d6833a819b03340128097083a1924312839509821dac0b68051095e26743a4890b094602c472844c1883a009404b80cd00261dec2578929133a1d2225ec7b102da12f220ec025019a025c32484c90fce1404260841d16a2204a20ec4af083a242c0588c1710de1ed2280c4c1095e24a420e44c9898212bc251841c8983004c16b8b11106912ce00987c8819b025c01280cd09661f9a25ec62500a21ec2259c64915c621a43bf442d9a5e374c41a41c38c4a23146e9880e819b033432481c30eea2a8c40941c383861df420b877e8387070c216444d8a66255a0e1c039038510b63d984170f69107616b8b15074103361a2864901fe03343e187cb0f9a105e0d78534840727e46e987c8819b0c3467f88a5162d025e01283670fce18940668417012e02a4324893a812f033420b836101fe107404b87c3063606145288db7066d025e1b080cd040603fc04b844d00961c1204bc361019a105c20e8649012e2c5407f8a27085a1f2c29a87cc885b0aec18d8185066e0d242c240978ebe1d3c15d8096883b1e8c4d5858e8407189420b842c819b080c20b80cd0eea1eac0b682051ba6203c25784a309650336101841706c202a425786250946033420e84bc894734ac28e8a2f094512f632484bd0c921db43b48143069224e41eb858b14060c8225ec2d718f110762578d2b04f6107428e84a38696002431184870ad2256a20ec20b1852266c3a440cd8ed6033425e40a98c4a0e54054816d0839105e0b988e884070d8407f8625082e0d0c6e984a304061dd43d5880f0f86081422684b2840703fc26084c90406192422687cd16161db2101c501035e080c29ac52b1895080e3be82030ebd140629a82030a011136313844c8a6b19243bf45018c92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161668387528ac718a42ff45358c8200da139c2730ff914a635786c28a0316cc07244d98e520d541a8872b12d61cb2269c51d1a450db6012883b002a1d1a152c36d06560a9431944c98c6218dc14e8c36830310840c044c18456001a25ec0b3021512a6012879f0c961e3224dc4c7091511ee67f800901ba07a4188444b84022662223c1cf037e00da20bc1711a511046627848e87d70ebc1d8849a86830b041cd41858c82105c00a839501fe1c843c18643088e1ee4225847b016203043b2841106be188c21683eb0fa2061402c82e7118e084c543418583aa01f40b28185068111ee20b844708961ee407f87d11ca20e1c1a48337030a2432225c7b9002a20e422580b101821d9420882791216123c25683c488971f443dc8e510e420d2443b444799d6105a216c5c30f29109e6c28864882f19043cf8643089e211a204cc4f12c90fb61078ca687d7150464a4341845e0e3419042f78f1623dc3b742818e9223dc3a5409582d202540b2401580260bdc1f587bb101620bc391801507360d040cc828087d7004c17b83eb0f0a005457043eb80260bdc097876703420d0217bc01505ee190c434801517bd0e5e27d8c2a868300541ce42f7802a0bdc3218b4a85ef00543218c430c8600541ae8ae110d235e215bc5ed176e174432c885d0a52197a140c2c9089508660fb865483a30e1c18c41b7990e2da2097c35d1a6d005600a8013025e1eec0e885b30192004c00a880b105e1c8c1808639082e08645df8397084d04be00a801303a2187430f85b3105e1c8c1b0847701fe1f4c0db8785131206440cc81ab072e00c4191812e83a3005400981d10f7603240098015105e1c8c18089bd05e213cc10c87e90c46068415b41d1802a004c1b0839505ee1924140831903a21884216830c83a3351423b80ff0c460d740e884bd00610bde1ca801505ee0c962a3864e85ef0a0400a801306c20bdc5ae8dd085ef1d9c69d8432856f0d2c3b3428180261f4c00ac64300260a041cb81af0356066400a80c9162a1c5c4118301137a0bc427987e306ea0d2c497842685030a0400a86cf16860862158c6190bfd0a0632188230e2e005410cc0c900260c041d182f1053a0a1465c89ca83cf11842ab41318bde28f42aa412f884e0dd200ac013002a11ac09787ad0dea1ea432087b90c0a190c3da81af09820e8c14e8b010e9a0dc42278c1d06ea19dc3c3868f0262149463d86190b3e1ea437a87ad04f22c6428786230b662eac5aa856f16c6298a098c29d0982181423585530aaa102427a86190bfe0c945f4412f88d612440978643162a26241d182d1166a23dc14081e6825f08641b081310c0a11ac248813f06ba190c2608e0906e20bdc5b08a070a460ebc31f82b1056e111c09787e285ef0d845ae42b79752264210cc643043211ac3e68b010e9d0866098860506e2124470484c10c860d743e287cd035e113c57989890f120a743b6867704320c4c15b80b101d6264215bc7c106261c1405881d90216232c008865485630d7419a8d570b5e0adc0f7827702eb09e420a41398b5e0adc2ef412f80260d8c33b866316ce321c36c82f70a6e186c2ff4015872a00543d9812f0ebe06844c483a30efa23dc66b412f827e190c41e81af13120e8c3be82d113810056009812f06ca0d8c32180150f5a1bd43d487b5035e262403a86630db204e427a8ae90a72312c2da847b0add04e64cf85531ad214e46a78175168d00561b0864306ca0d8c191847701fe04c409c8015032206bc1cb8b15100a1c5c411835d1ade06dc3bf803109e635a45e4865503ee2f145aa810102af11b423f401586c204e4321898919ee1ddc0f38157002a1d220abc9890eee055c279851f0a1e267c20a859f07460b6c6b48c1d0aa6353c5c581758212031c43e415786ba262423b80ff0062188c4c1876904f2170420a853f09e2069c1a041398c8611dc3e687c502721d3c00ac0c3035e26a408282db002a2e0a09cc35d0c861f340d789890eda1bec09c8dcd13060e8c3c482bf0b820864532413986ba190c3e681af13121db430680ff0c46055c09c8b130a7e378c278888b19b6129425484d90b120fac1f687050bbe07b415882548273170409c41578b8604e64c187888263190c320813915e6211a097c361025e1e9432187b5089e166c56d412f8262190c3f181af131204ba098c1750c860d840098ce1068a06dc2648199035606bc1cb8b1510461c5c3bf893506ea0aac15382470bda07c42d9831302ae04c2264c361068a06dc670812303ce13244c489830d15079e4c4877e82eb190c0ba8361068a134c671898903cd134e1b08ce10246190c66f80c317061f32264c0c317050a160b88284898305dc0bd8b60897b1af436f44b98c0a2fca251c5c712bd127e49c8a050e0911465278e2f001110b60f286de884f0aac2f6441b8112272a20bcd9512c50e6660083188683054c18942bb842a0c4a12fc13702d2059402c8880842324243c442038ad21052094c0d104120c1a070c01302521e5c012873d04221d74101877b04761ec405485170e1e206c07085470c021f241cd82c9011a18d44a0861706021f7c05883468253009400982110eba080c3bd823b0f621c3c40d80e10152151c300820b025108ee1ae8aa88423004c07082030ef621443cb821110361c3c40087dd0f6108461ad8aa88407) (ReplayFast.packedGroup 6 0x6bc4348af303e60a7432a8c770cce105c0bd8c4b007d106e0288837036a109c3db4393828a1d8c2d985bd16521e72028c49d036a1edc30883930c7207f41078b47104e201c38d80510ade2a545fd4051828a1d8c23b81b50f6e05b42a3862500a20d5c0f8820b0f3a362c3c082e512ea043441388070e3a1c6c1dc856d102a1b042e0841504be1f942c4841b08d61d0c31d883e8d8305143b18477036a1edc0b685470c4a2e04028441b82da185c5b58b7116c6138c56c81ad083518ee0e280470976048231ccb470aea0ef43614393836a1edc0a2876308ee18440b685470c4a01441ab810d01921d0c0e28165160a048c0da87b70416362c17e879d0f02319c6cb836107261f92308c84d0c8a06d43db81450ec618441af834b0f3a21cc3f246118c221fe43608743109a18ec31c46c1836a1d0c42685470c5a1f3a31dc1b50d821eda31cc1450ec61e746bd85dc8c231bbc4264145836a1edc0a28103106d138e32f86111141051608681b50f6e05143a180c1166e1f9431d87f90c720cfc2b886230416372c3ce4145821a177c41f870d098e051440a419788b6284c271852b09fe155468b819718d613242f741458e36201c41381b50f6e05b438a87f908b6191442684e30a56155468b8145032e2bf418085fb1abd1c560d489a900ea312c164852d15f91c360da87b7021a209c403871b091230c41d9870d0ff206a4654857510a60fb45ab856e8e1b06d43db86390ae6082c3ce8355005118e62d985bd0c460d543ce41e181a218e400d8306829f011c12d410d821a20dc058814f0ec613f423f85fd03c11bbe00a86450ff1053e0a780b1036a1edc6bd88670fc91b0e0da87b7104e201c38d8b490aea1aec1df8b248c230fb45a442c387da1aea0a7c10d106e06d405887b702da209c403871b0f3a2d1c37787e50e1a191419f884d125e0b0c0a787430c2214bc52c86c30d5a184c5b946c38d620f3c43f87148c231c6c4038827036a1edc0a7874302da2d1c30886c30a561c5641f89110f9d053e0b68b47029e184436187150ba6311432f47158bd615244de46c394b2120a308c0670d85120e63584c90bd9053e0b68b47033614bc5b78c1d021603a431a89410c260c0c601814e8587116c19f8b47104e201c38d85f10bd60afc16182d3090614bc62581910c220eaa241c5cb090613ec635470d836a1edc0b6879d0a8e209c38d87f9199e0e8c006807510a226f40b883750a9e0aac2f746ef836a02c443387b68d870b4c56c46818976283a29ac64b0a6907860da83010f6d04360da87b7021a07843f2410d8d02043436146c586ee1af2361c1b50f6e1e743a1844f0ff20cfc360c6230d5316cc505410d8d021e743e78a1f0162151c0da87b70e3a1aa408687808d5306d459187b6821b05b411581d1006e0ddc47180f5021a235c69a46a786ee0cd2340ca1f036a35ec06f87b7069224e430884268c7706d43db81a3104e201c38d83a3133a16ac1b882c916de0dd2308c3770f9d183e099890e8bbf12c4245417786020bcc18381af020a042c1ce83a302ee02240078d208887084c50f41b5836a1f3a1ffc335088626ea0dac1b506a20ffc308859b8c8621121ffc84d0ff20ffc41b8441802a03821ffc7f907fe02c430780db143e1d8c3a181a10b3608541158743020a039c18b83610881166e3fc83ff01b61d0c3078763143e0bec3c081a1109a2ce44d987e50f3a166c6fa893887ff1fe44268611108a1a043a184c30622009c2ef87810f3a0ffc31d46818ff2213434089250ec51a3e2d9870c8d032ce431dcdad0fc918a62a386250c9d18463fc8629106e18ec3c0847b0c2118ee3fc8629106e11ec3b181a90e3a23cc38e80b101b600243a1822b12e118a63fc80150e861a04314835b1b7a1e743b181a9143e1af41b08d608c531fe400a87430c76151c31446818ff200543a185470c760c3468c86288c7718ec0dac1b50619049e1b781268c7718341a887f9004a19044264629908a1e043fc864f0c5218b63c0884505ae1edc4d487630c5a218412387e5043a0e1c1a58935064229cc6ab80f70272373a316cd8b0f0118a66de86119b821d8a2eec7e50e3a184417882ff03e21f3c31482e7071e1772314ca1f0c4f08ac3608dd68bef1fe416b87810bee1f3a308c7b706b6342a307c0dd01ae20dc00a87428bbf085c50f44278ff2188c2138815143e131c2d985df186227f4505879c8bbf1fe405880d910ce1d8c3f281a9135226246678781126e1f3a213c5b308b62a0c3ce85c30bbe02c406c88670ec6287c21387e48be7192c32485348bbf0f6c68f45d981b22bb22d7c39b048e09340b882a7178d16b641388070e3603040d085ab133a0c041d1828505e20a7465c810a8b570684060899d06020e8c1b5836905e60c1c608810a80f72c7c1ce807b0735169e24c849701d621aa2d2c21510f516460d680330aae0244126451b8a360f0c61d41f3816a07ca2c7c0470b26095a207c61704c6103a2c4c16d1c850cb6152801712860cb431985a503ba029c13345878b0e1e32101c4870786080a257c60917810f562a3862504e6131425783d50c1e1fb43fa8c590ff21ccc2c4858f0ae216cc6f486228b1f0bfc18382f101821f541a587528b1331643fc862503e208143b887bf0462285412944b583fe091a257c4af096a09ca2c3c5c119b9)) (q (ReplayFast.packedGroup 6 0x1c22006c00d1b3903ee256848681730f4c07d400d817200343bc826b0fee18843bf825d08ba0d5431185c3082a0e9c1aa86230b6618843bf82e5189e25942438115098e096c12887090a6a08b2135c00d01721fdc310877f0ca609ac3b087cd0e822cdc3f18377046f184411b831884d71de400680b90fee09ac12e845d0c421dfc1728b290b6615bc1d984870e121f34115825104a60fc447a426b801a02e43fb8621074e1dfa12ec7f70c421dfc17286530c3e170459487610c421dfc3f186170b820d5417882e5166e21843a081f1051e097413581bf14f20d84195462186aa2cbc310820510c21f8c13886a70f9918861aa845d0c45187e3d783a784261c220b1c16d0af22bf41b18cb3073502e600687790c76058c1ca864f14a21e6c5948761197a0e9c1a480b90fc515e61b2819507390e9e311845d074e1f8c1388a730f990e9e5948761197a02e638b88051046219c430801701721f741b2836314f5058e1ca864f0c3e36742d9827b0b8637642b783b312ca02c443387950fc505661bc8336801b20d400687f70ca615e431082f10c2e25ac3cd83550f9a081418180b10192033c3a08761127a045c1b083a706fa27a402c861d02b2058a3cec2f101a2033c05e826715220cca310c00d0af218843a087e30fee1f341bb81450f362b0425a4621906a2ec42bc44b5859a12d22bcc00d0fee194c41a816d0efe15e43a087cd14ce1f8c1bb83190f3a18422bcc7cd001a1fdc3298579106a188441e846b14a216243cd81450fc51e762e788788c4324443f1891715ed15e62bc82310f9915e60b687f70f9a20d438b88050b5a188403f8041063a349c12880e701ee1f8c0f8883d16d62d242bc85331289003641a879d14a21e6c3d6876106be385c00647ad802a1d040678c25195a07c410287cd10261dfc2c7c2310b1d00360b6800d109200543a087e310ce21bc05880cf0efe1f343d687608f3b20d40b6800d109200543a08a510f361e743f1886710de02c4067877f0ec20d7c3e687ad99fa375c3ad807116791e760b6800d10920d243cac7cd0f03125453947798c1a1dde5bf8025151d1d8e1e5860b140d06d61368909030d045e0da8116828b06d40a24447836a111a162c1b50589097e0da825e8eb706d444446c3836a1b0a3acc1b5105918ee0da863a8c4306d431041bf836a06fa18fc1b5063d0b8e0da82e28e8706d446b417d836a05f239cc1b513e51c860da89928b5b06d42d642e1836a0b8219ec1b506790df60da837c8e3b06d4470438f836a0e3a1c5c1b507151c6e0da888086f306d41bc407d836a01f2386c1b510b10d061b1834084231ef4108874e8df7007c5be46ef8a5e2dec2a946c98182304a004c1b5001115ee300802487ff15ec1ff44958af6125209cc57b027101466f380508b1f163c02846c393f60142360c95500a10b5616a80508c77256402846398eb20142316ca4900a118866ee8050846b08d40284611935601422fbc81f00a10b8e17180508bbb24b402845db8d9201422d7c8f900a116b64ae80508b3723c4028422d845a01421e9c3d300a116662ed80508acf159c0284231846201422c9c59300a116362c680508b07160c028458b8b1601422b5c57b0ad515962b2805087b315ec1ec45978af6166229ac57b0b2d0f5e2bd83d6887310d421c84868a0b091c04482488887037468f43998ae2006c2b74393818a30120daccff0df501460288845036a19343fc432d8b5e0e8a0dac32d07321e741c98051108a06d43db8827100e1c6c6bd87630c86213470d87cf0f0224dc50f4399836a29443db432d8fca0cb40da88730f6d0cb6196884d00a2166a196c1b50f6e0d9c30b82f102da201c38d8867065a21821c9c3930ff206d43db8051108a05b4403871b0c8621341cc87e505e2219c43083670c2e2144196439987261fe402888450c8621343a181b50f6e209c403871b07321e746bd85ab0ec50e6622183930ff21d0c13d82d110a20e8c1b087cf03421d8c1a588831aaa0e6419a4443906e1d0c00a87f9072701443268844822f0eac15f82e101ea045c4dc8316828b0d5419e8927037d01460da87b700a21e040a287430e3a081452882ff0f9e1e7417887e50692249c1c981bf06790e4e0da87b700a205b43e781450e86151c3fc862d006d01460a2874300a213cc2a381b50f6e05b41c98837137a27843b18a510f3a110c01b8d970bb9110e3ce835f036a1edc0b688070e36319c6bd83610fca1914178884d05fe106e30b832c8727014428e876307261fe40d481b50f6e05143a1805109e6209c403871b0fba01d44d4829d0bee2bf441f852d0aa50e4e028850b0a3210540da87b7028a1d0c0b688070e3a1c6c528879d06aa0b942e08645072621343f282f10c2e0bfc18081f1065a0a3c1b0826b037e0eaa1c9c2e508861eba0a2c3930a0a20dc02887f9083605121c9c0510726141441b805109e606d43db830105e21f3c3f286210a3a25843b181230346052a282c05109e606d428287b6884f118416c85f0872706d43db80c101920e4a20dc1b50b5a1eda1c9c837028b14743b1410d82da14d2028c10d00a20e4c41b410d8ae2014441b81b50f6e05143b1810d03e2082c6c5879d0f020d7c20d82e512ea3714441441b828a1d8c0da87b704161e741af81fd041e362c41388070e361fe44a6841b0e86) (ReplayFast.packedGroup 6 0x1bfc2f844478d0203dc22346ff88a60ff41fa8593079200ac2c0821d12ce1f4a25dc7c510321bfc41d84c50976210c097876709fa269405889d0888f111c46f47c78ade134669b835b09a11f1637f883b1a6e0d6c3d087b78b7a270a1f7c3ef109e180c3028a310462259c42143ef9a6e0fbc3da87fd11a6075a3dac3511a6d1eb600d8019060d1e6e5368796844f15cc11385f08e2f14bc2938ac70b76194a1f0c36306570fb438b8bcf0a110776178832b07360e74430886703e60a640ee8717002e19620e5c1cb00f90266301807f0c1a16f42b8856f0be207c4106822707ba0f6c2c08535043a0262100c5bd04020b3412685730be2326c00883e1044d144e209851284ab0d946064045808a095204ac13701290dee021837d12f1080e101800883af20641bd87670f36075c41d437b86f604bc41d8d650f091e6e60d8b7e8f2b1e8c3b6862b0e091dfe1e086af0ab11de65fa803e8c9f036c47f400b8016107c02b4143810e193a007c143001d0b0e0a182c284c7050c13141638286058a2d5c1430b5501ee0a1807a832f050c0cb44e38286138a38ac1430e290cb60a1832c82ef050c0bb469b82861a6a3bbc14316ad13260a184c8856f050c15b4761828621723a0c1430fb91c6e0a18c708e2f050c5df40938286024a046c14301191c260a18afc8da7050c61b46d18286386a352c1430d4906ce0a181b28d77050c4eb40858286021235bc1431c391ab60a189848caf050c32b42dd82860b72351c1431a8d19fe0a18d128cf7050c5744677828630fa33ac14318ed198e0a18bf68cbf050c33f465d82862b92329c14315b1193e0a18b788c9b050c58f464982862282321c143175918860a18b548c3f050c4a4460982861ada2ecc1430cb917360a186ac880f050c20345618286198a2afc1430cf515760a186768ab7050c33a455982861aea284c1430cbd0dd60a183748867050c43e4359929e20e20eac351061906de515875d148e1c9a0c1c9a5119613f41d984c502bf119c1fa415d81ae15142a385591166085c06b8477086605741ac815f00510576459821706b2035c0db87f50ab6057c0a9815d0a1213c20aec15302ba057c278818303aa0274543455b9166085c06b8477086724243518030836f136c21987711166242410b81d90fd6035c3998701016211dc35180310322050c23589a5020a120421080eb01da0efc0db885d02162ef40198676886716cc21988b28ab3035c47b85448a8f035c2a28359002a2f4a219c2170d4610ca2a2c72b002a1e32266c53902861b4c36886b31a821ab222ec3d3193d061e22e84cc8287061c31d86030285061e4158641105e00940c3453d87ce14f225fc4bf14a5150e06d853d87aa122a266c4cd0829014622e84cd00a1120e5ac84828467181c11942a58c2e0a9229dc0211bf114de3058db88a5307142ec45218c1236921c2c27b0709111e03984468a2f0f5469e45158af6374a26ac54709a907562a381d48a27151c29044d78a8e135a234c54708d114462a38544839f151c2a1400d839e00320dec1bd001907060e0800c8a1314ec00644cd8a120032255c4ab0019132e2af800c896f12dc00644c5899a0032261c5610019119e233800c897f14f400644638ab2003222ec5150019112e289800c838f071c00641cb83960032224c517001911162ad800c87e3157400643e7898600321eac51100190e9e321800c873f1934006436d897e0032173c03907cd09ce265800c806f19043258649006d061e32587ee821b19240864143888a11242be404b807e105a01bce39009600dc0a14181965209e44104143804a207201bce3900960094427816d006e0db40a18819098a00343a38af305ae23443c24143809605b401b8e39004a00343a381af07460094427836d05920b6c006845b07b60f5c3a381af10161c8c0a18843030216d42e485ea8287050c64441819896267c0c08c7a809700343fe8e390ff605b401b827300961f9c0c3851d07aa314c43341878ea62cdc399404b9c721fec0c3882500121e3402581c3950a1dc20c3c18704e638e43fd87fd02da00dc17d800d0ea60b9c0e18586830f09cc0c3878d09a61d4c173c16d006e289c399418784e60d24594818683870f540e1418784e6077c2858186855b15a400441878e22061a007c1f302da1b2459b80c103460c0408583070bf60bcc00782ad0df614ac48f8c971abe1a92156c2851225037e09f80de851f0d34187426b85ce0b7c03e426397a216042be86bb055236fa12ec27b069a2d6a04ac0950e36059212dc0411bad089e20c83c10a52118a0cac2cd089502a62638026801b00343bb8846801b02a43fb800d0f6a1c241a888a6815302a43cd800d155902a6054877f01161f3208ac0db062207a400440a9801a1ed466c800d0f6a096c135835b0f360d143f180ff04ba1d8408a87f7047a1c5c4028823062202c406d8709106a02a40ec88490f9a08ac6eb86bd11b6189c03f804101320d8407380f702220afc050883d005618142358b61140e0e7c5d188cb172606541d9853707ea1b4c36886d510261a64356867b0796089c13185cd055909ae0068cec84bb00343da835d191a2f8212dc00d0f6a096c47b879a84b704543fb874104b604543fb8741002a20d400687b506ba1694384425b962a260a116c4ad0b35045600687b50c56))) (q (q (ReplayFast.packedGroup 6 0x47c3c882150f320474187421592ce05766fd86f2823f1e1c10a84770f1a11043d0811f0f1a11dc22087a10a8a0c440ae86f30e9608e43cc80f712f218b41b083d710ca12fa11cc311016211ac11c8480842b15143c681110c1a004c3d08dd700821bcc47a8214848b1e1c3cb839509e605b43c786f1054a1d2c287851f089235242cf82af0e561ce432287a104ae03441228c8b144611f41de82b998161562122c5270c2a09146af87250dde06ca157c8fb0b3e1e3c37880c9148a2d1c1cb82c2854b1e5c27989e084af322c4df418f87a6166c250818d0a21061622d8aa5147a15420afc50b090d04463cf84a919a9027607b84b1196a0f5c252897912ce111c15c818f1ba9009e3c18d31004e34cc18c83770fce0d841c08af7109d009e3fd8027013a1d12050c37f06fa1d0c4f6409d804a061442740279642057c3c18d33023612441ec879f101a1fec013846b004a213c6eb8041054a29443dc88c711b6189c05083110162044443883f4804f20343fd8025109e375c020879f107234c412881d1013a231c3f38257116e1f1c01380b1101e00aa12bc80d0ff600944278dd7008223d412b42a58f6e205a0afc783118e20343fd8025109e096c11589231bad047e3498b1d06320d8443283a6801b01f46ea800d02be047c1e48d0c84670c5415c807d1baa0a92077c52d01de2d8204cc7850dbe2a1447e87a0805703fc04c80e10f7600ac1d340998056046c24888c104660b0407a84c1055e343c16a80990c1a0cbc1ec878707ce14d42de8c4f07e90cbe233853485ab009432387b88133343c157823311820b0407a84c10f0e08ac23b802b04b20afc04c42af805608cc46082c101ea01f41ea822b07ce2414157825103e224ca160c23300560f9c16088df023d08ce16a88c103b21ea408d8491047a00b40238041021e1eac6eb862d06861eec1e582330a6216042be83e50bae17541db82250d3a101a16ac53d0057046c01587bb0a560cbc3dc86051986039c24c85f917d618d41b085cf0c2100ae6eb802b1986010416a85af06d607c467d42d582360b54661849107b20fec3d5836b15621e1a1fdc041098e0fec460822b0ffd00ae08d82d5198603d4248802b096e011c6eb84cf0f8e0364460874d0d7a13040d483611ac21e1a267c4c7008e027404f83f5076615d446081f10c4d12de3d58cc315621e1c6eb836b81ea010426088c0865f1834194c0250c821eea16accc311820ca43d885150f76375c020811b01ce124416a87ab099e165446683d90acd0ca646083290082330c3d8811b0f72039c07a86bd09820d843c386050b7a0b446b08ac312890ca607f80e10f760e3c67c42d582361d8c16a429985320ca42fd832e859f1ec422087ba82371a2408d428b8516046c07b84b712ce08bc11882c111be01f4403818f07ae294a160c041054b003408f428b92f2046a104cc7d0aa5046e08d800904560b043cc83b3196d046e662811b04120a2c306863b0a6a011c15287990056375c18e8a510f6633a412880a107ea044418842a5854a08c4160c11b04b6062c40f42a585161834104811b0a6a011c506881e8517046c6eb8209108200ac4e4881105161e642de8a0b13861ecc4198e2d004d0a2e0208071103d082608d8dd700e2010440f87990dc6046c6eb8041042a29443d9411b82361d7c39c87f5108603fc07082090f66200c389808d0fc237943cc820b0fed023617883670c2e15ec35d8635054a0232104c11b1b7a1d7a08dc7390fea210c07f811b0f66038406d8dc882371ce43fa884310420094306811b064a0f9a08dc7390fea18ec421811b01ea1b8c13087e110061c4c49b879904120e8c1ce82cf05820dac384420983b2064414580b106020c1c2fd82f5041233c435b428b82423494020807c84c30984145814110cd046e37188e306c20e740c8811f02360104058886710361f82410c441106512fe25b84be903f1304371481d855214ea40dc9191c550a2e30b83670515205616f8e4c8837218420d8866842b08ac10a82568e7300240f4873890270dfc4b7480f85e23402406c64b047a1ce454f87b9118e084c6fb4807808e131408f473991ce1ce4128804106fa2412402c61706ce07723fcc3d50c451fde54084d2838300340e0807c8fe3218412a81f90cb21f9435147ef870e355a3f2c2cf0582142235bc6590d6d18ae31586e08fc7131452647dd8e4a06cc2a945638ac60f3c5f586b10c261732392c7250aa51f3e2958e3b0922391c0cb81b318951bfe29586ff1c911f361a283510fa91f1e02384c702411f1631580088f6b036c37387330c561ca22d2c5a500111c9604785508b1b171c2c646ff8a561c9236ec2150dc1050e30b8601123e1d7c31a85270c66171c5b886e90eaa2b541188b6b0b96056c544869f0bb630d43ab4107820a050c08346818f461b743a741d783ae2dfa33cc6090cc90fbe1648c6083af2af401b81d70f762ac45a987a083af00dc3dd8abd07b60d6c3d083ef03ae1d1a289c2311a4d06fe0df812089a319e400443ef825e2f643c2430987da0c1a097c9d10fa613441f78747001208ac69b8309016204bc3b381a107460afc59d825089a31ed43fe42eb881a144a0acc74305d604cc0ac44bb87960ee42be89c30bc60f8a1f7c7c51032011c1f787c7076612ec26887b51a6e1ff41ad87a105a2) (ReplayFast.packedGroup 6 0x65408f8031035629443d585a5150a1dd20d5c1ab037e06520e6c2d3129506fe60f88828357065401883c3035607340df87a6839b14746a841bf8d52220a0d5cd75073e0f0c01881ab0d7e02c406e800903a207340df8a510f45074643387b31712073e2e7861717d5073652887a4837f00c426986c50b66063c545876a835700c41e1851b1aea147424780dd0012294411a87a2832b00c43f98195150a1dea08fc11f006206ac3f9877b073e0b3422d8a7e83571fcc0cac35714a22aa43d8411f8062047c0aec35706ba1e9c1a588730fa9047e0ae811f07b6036428e82830a51047e0ae818f023e00c40d58cd10e5a06543b541ab8c8a16943dd85bd034f31a4687418f94a200c20c4c0270fa10576018815d0f4e082c43987f70fa9057628e80dd091e0f6c6118882823f14741ed8031073e220c08f840d0d52110c3d3411f910616cc018811f14161e9a0acc45f0be1047e441851d01ba171421a843d0912132c0b541158cae270a088cb470ec1010e06d8043037d02d62778189039d02960d881e68143157433e856f07820064008810a810f313c043408981b61f1a018c0310f1101be2f680b50bd500c6052806f006202243d0838104290226018821502b2039c088860101421e4401881f1011201bc3c786f106c20ddc1be878b00fe185c08a87690de6076408f863316e21cac4b98c8717ba157208ac03103e201bc11e87390e56045404482f10e1505660188ce70639028605081e4822b069c3c340a1814a00c408a806f07021e841bb878b0c2e0444300837d00fe0d840f880890f1e1bc405087690c6618d45b8852717ba0486310855c822b01bc1c087a106ee1e2c30b836115a902961cf806e801b11ac2628073008600341b98120806301bc018815903aa1e1a018c06f00620e043d083770f160d8408a830d0f0d00c6052878700620566037815906020bc419f878a82b301bc04480cf06ae1d2a018c0a50f0e00c4044874b00de040c1cf403180621e2c037815d075605643b482bf1b8e1e1a0aec6a70e420acc693403180de19143d083230f0e04440448477048a057439580c9031e0c5c0738105032200c41d5839f063e387a0c7c21d01120bc4037872b01920c0c32287a1040a1da4663823082bb01bc32287a10e7236c43b482bf073e047c6d98316823f022408880e701ee387a052c1d500dd0226052831900de02243c38351011205743c340a581121e1c03783a5023e0c32044c089014a1e84037836106ee1e2c08ac2f102da1e3c378841a814308c42c980a081ab12b40c740c58bda17ac14e80b581220b72052c79701121e8411b8c8b00de21843c5833f160a01bc19f83350a32142c2d88d48811319140374087935e123a037c0890f1a04543c786f1040a21bc03789db18ea2ff44c482ff15c21eb40b8808714ee0a9c3268374811f08742bf82308113023c39581150f1a03143c885450f2e029405a808909a616cc06a87a1146a04fe2e78c470ade0f742f5411d8956121a06ac3a7035e312c22d8523094617aa062c115011e15143cb80a50f1a1cac05a808909a61bc43c783db0b66012e0f9857106e20cac10781fd033219541ce8667009502263c7874b01820684654899d06020c1c082810b050a0e8c179820f0df6022433140b585920e6c1d18369035e0312055c57d0b020aa4112408f8ed21e340558791008e023c11885930c2209641b08abe811f1da40558791008e03fc3c681150de202d43d080e108ee035466385cf049e07c40fe8251057e0e8c1cd85ef011e0da46df864c81ab08ac37940b58ed202941c38d62815704540b68769023602943c786f1016a17f417982f50776196406a823101560c740e881f101ce1e842b884990a621dda06acc6d103a26d205ac11502da1da408d878f06020bfc00b81f103fa02ac63683cb136a11cc40e40ab8ed202943c682310c2223bc1b08041157e0942052c7690f1602943cb854502360454178846b155605b43c786f105fe07f419886610bfe186c30c8407077a0732052c769016a1e3408a872b023a1e2c12a878f0de21aec3d082f1060202c40528791098e06aa052c1150f1a1e2c395811b023a21840fe816d04aa1e3c37886bb0f420bc4180801703e211dc0f4813f01aa02ac052847309320f2c29282311bae096c03f845b04a217fc15f86190be20e6c2dd8363115907a63c6878f0de21c543a541ab822a1e343c5878f0de2375c67e807f008204840c8875b073a1d2c0c1c3630e11047608a878b0f1a0e9c3d0811d04c21d2a08ec1150f1a1e2c3c786f1027e023205ac1150f161e343c786f1023a21840fe80b506ce03161d387a0816b2e6c1788301016a03144ce81dd0c360e741cd81ab0cea295c14c411d822a1e2c178878d0f1e1bc40d78301016a2e6c1ce83e110c104563c6811d0f2e04543c387970e56216c3a5811f062202c400481a103da25c208fc1e90de5045608a8786823b1e1c3c684770a8a047408f84410f4228340f283610d26060c43284c50465060e3c68477023e11043d085450d2628340f2838d1baa0e3c1b0818315c21da20c1c9670f3208f40d383110b1e02c41ec8182842b1b2c37941e5863207b4379411f8a8a1e3400a8477061a2d6c11e80e10f42044448e830f0e9602c410d81e50d96259c18e838f0f32039c08781830c0a282208ec7870a8a)) (q (ReplayFast.packedGroup 6 0x19043b380250ea51366679875e89a731ec5f9849902f21e4a194c3291165013605880dd001201343dd40eb81d602cc08244d1966e1fa411c87d2899f1b9437c87010e721bb2264c7fd0e8e1ce43c240bb88de02ec23f44c1802a0ae212dc3bf04b5104e2098028897f11ec00444b787a61052254c0db0dcd0d6e1368008842f085c004403186b600c218fc4d1006109ee18f8030823f09ec08f44a5902a00c2150c2a10061128e45d803080f301e4018449f989200c2243c64f00610a3e1478030836b06d40184181830200c2240c27b19a509ae135803084bb0974018447b956e00c20a2c1450061045e08b803088e725d401842c5858a00c212fc25f0061119e2608030805300a4018442d885a00c20bac17500610e161c2803083bf077c018444393c600c213cc279006110f63d7803080c30184018443591ee00c2003c0070061107e5948030868f0d1c018441b921200c2206c93900610bb613d82ec88131c4401843ff94f200c2170c2e100610fee49b8030867b0cf401843e993de00c21f2ca2500610f76493803080b301640184287850e00c216fc2df006109c6138803084df09bc01843d38b8200c2136c26d00610d7e1af803085cb0b94018427784f609da149c29300610a46148803080bf017c018405d80ba00c21c7c5c300610a5614a803086930d240184213842600c210bc21700610ba6174803086a70d4c018434d869a00c204ac50f01290e361df876084d309a4018425384a2094c0238534851b0a34018437382361dec3be877501ee18e4476809c8567046c3be89110edd05063df811b0ee104b623685270c2a180431885d3170a1bbc1598b4703961c942a985090d1a00640a080a70cb22eac09643698c262e9a1adc0db120200221aacc150aa90d0e71e875e836706cc60e433f8186067c23f8b9309f2187a15cc72f046f00b43a286410c961d1c0dbc21b0e65021e1c38232810b0d6c018402d815a1b9439a8343010e1ccc11b873d010a08e4398802d036e0ae43a38b6b16e218441b0837d181201fc09042b9810e191439941b7810e1ccc15c80870e66021411c833f0e6100b60438733010a08e439882370e7a00b40db833f9a2a2bda0dbc2390e6207c40ea872d05e208ec1ab81b6805b07c40ea872d015a08c40f8820b00620b9412982510b2600b456f8736810b021c3998355010e1ccc04282b98c8a1d1a042c72906e60da40438733046e1cf4394836b0e5a081c05687290e6a1b945678733067e25840918b850c420c8c5a482b90702019c03f808512f61c9a1c0c667007a15746d089da857314bc52c82b886d70ddc6a24369810e1ccc19f836b0e5a2f4c1c0435583e2292c0ea872c846f0d540188237071d0d5611b80870e660e34396835514960da42d988610e620ddc39d4369846e021c3998369071b0d545e943698e5a292c2b8433f867e0da211bc0870e660e3411b872c871b08f43da8892846f021c39982390e6219143a38617015a08f41a186e50e6a2dc45b58873046e0d841be86350c6601fc2e582dd0e2d08e619f8238810f0e3404387310e5a2944018821b0e8e0e1c1a48dea810f0e3439682f1015a1b9439a80870e7a0c0405e886107870fb41d2c07504aa1a8c1648508810f0e3439682f1074a1c9c28e8a5100622ca42d98086874b0e3439680ad03520e8c1ce829d06ca1b9439a82db0e110e36056838d0e520b5c4d483a48777127c01843a58e4e11ec39e8395074a00c42a3898c874b0e341c7ca850e510e3605688f7006227744db872687031ca41b9ca85006102b61d3839f0e8e02b439941838af2060a1b5c8610e610da626c87308687180c559432f8caa079a10dc0ad031f00943068625072a0c92046c261011902b655980e108ee173c57a89950e6200c40c7831f06da02b410d432991fa00c20c7c3450692063c396431f87aa1fe462485b30b820aa620a81518ade0ecc0af414b8346042c0a8814b0aa6155c040800b083e139c154430d8e060c3214fc5f1053e17aa18cc6030af90c5601587a285ab173c22d846108b207b416a8cc70c6e18c411185f90c261b4c2be85cd0586301a16ac5cf08b61184295852f0cbd02e625680b885a71d6401842cd90aa1922161c52d1c490b062958beb03da18dc2fd85f90ac6125a0b8c5bb0b6a180422d803907d215b44cc85e51ace0b64625863702e21322159cd5f0e4a1572110c22114650abe306864b06521e9a154c673080d03f607e8320854b0a1435241b7836e0c020a1c1430c961d9214cc3550061096e1dc83bd0d59050e3a781430c561d320a1c87300620b941aa8645073e1d9c0a1861104b60a620a1c36106fa01fc0a14299998e0874586825284b7183429a83db05e20e7c11d86070c2e2dd41ca823d10e6181c02a8b710c2e173c5b58c4703da2fac03783cd0d661dda12bcb37010508ee322812f0f7608e43f482f10e721d1c1ca823b0ece0c0452380b11076047c5948181048b16cc204423b8e7219143a3812f0f7608e459b87e884731a9c24a8512846b11c42ff84e50a6d08ce1a283fe84371cf4255873e842b1db407c87bc83d307a42ab4003800608920f6c527185d07a626e855483cf06740d8855c83cb05ec1ce41d18d3202aa0e5c4f508f906fe11d87b0837b11f4237846d0ec106ae1558ce4832b06f40e5415d993600ea08fc03102ba) (q (ReplayFast.packedGroup 6 0x1e143e98395047208ec26487e906ae0bc455d8016812b02243dd804d0f0a1f4c0b680ed0e8e0a2c04a87e910ce02c429e883b019e005c0e387e3103212ec31d4095823e0252076c0ed022d00362628047195e003208fc08914a21eea08bc0890f76258c17f857114a220ec17885b307aa077c3f440ed81121eec107820b03fa01343c28117002e0e7c3fe8015107603b41b6841f030216cc0a8411790161c8c04487bb03e61954342804d0f0a030426887fd03420dc44ce83a3020a0a1414e866301e503b604487bb041603b405888671c1d03b604487bb04160d7c1ea81f101da017c239816b02d20b7c0be40ed9a0a0602071c44b002d025602687850fa60fec36f404d81c603b408b8747150a005441d801706be02243dd886f009a1fa404a8180822f03b407180890f760e5410282d701fe05b42f983250659038e07680170fa602243dd87fd023e045c4b584b501c61fa208bc7fd038a0d5c04487bb10ae1fa41788205060602c408b837d06fe016409e411f81da005c04487bb023e20ec3a38a8510ae2b2c3f4411f88ee047c04489d90f7503b6076884f01121eec102812f184a20ea097c47701121eec102872303ae093a076c0890f761f4c3068a85040a00ec2b88307069216cc06780c110761d1c3fc8145064903560678b46815702c406e897d0342005a04ec2d3002d026618f8016811304bc04c403b90de020a00bc03b0e9a005c044803b0e9a005c1a885bd00761d3431780aa8077294400b809d0c8a00ec3b3409d873e005a01dc625013a1c9c01d875d028629bc3a484e50eca1d54374824101da1d7c06a87570b3a2e944b4845b02e208741e4858d0bd50356256845d01aa13ac49940ed8dd21d54272876502861d2404e8727048229bc0b686ff03d617e430a85711ca616ec0b880ed18d60b020f5c1430e9229bc37f852b013a1c9c00b829900761d745a4816d072a1d54374891f1abe0d840f58751054a0f94058828903e907ae0b6852b1abe196c1788b710726142432c8bb7175616ec2388648813b005c01d875d0e9e05b40a286450ea21d9c1cf861703d6027426c41eb828629bc00b874f028a1d441788303016205b4322876716d60e7c5b881eb02862bba0f5c03b0eba07ac279848d01fe005c1ca803b0eba1ba425887dd0a561d7a0f5c0ff002e0e5401d875d0bbe12242d6875f098e01fc3e787568287005c0a184ef0ea103ee0fb876081132e64446404380e6010a00bc75301121d9c00b80af82e618ea055ca8b0e91022600b85bd00761d743a9801701560e9c55887570eaa282c54585710ade1d343a4820d076602bc144859f011207ac3af84ad01f5022601d875d032206bc044872683d7155c2a984190a4a1dfa07dc03b0eba123405880db0e4e06bc4f840af8ea60e9c2b783b300761d7400b8ab10eae03ec3a98017074e2ac43ab8a0b0e9a2a2c3a4803b0eba1d3c0f58009098e1a82055c0ab015e088c279801709ca1d9431d860300761d7454585710ade0e640fd83b30842080c08e850307b61d7c3668e3d03a1088e00b875300762ac42b8856f041a080e21083c10d5e1b3428341eb97de07aa057c5bd002d02ae01d875d0ea6005c26d84f301560e9c5588757095a080a055c4df09c218ec27287650c0617fc26e8401002e00ec374875f1b72126405785bd011715c42b7820d03f61aaa00bc0170ea618ec48a80ab15ea1d4200bc03b0eba005c0048281011615a4144408b8ea6005c01d875d0116036c39380b1035e042c349863b0eaa1ba4014862309b616cc2b8824315420a14451408b802e1a4c18740178e9a1d4c3aa86e9002e02ac3a8808b122902ae1a483a70445005e3a7863b09ca005c1a487810649005e3a984e50eca1d343a7803b0eba092c31d86030eaa1ba43a8886f10ce21841d28749002e07f434c8659015607cc393811b1c7a131c023817f08ce0022125c63b0162219c3a8834904461e043a7422380761d74272863b0ece0c9413d8c4709560db41a141f583be1a3c247408d8b66077a045c8050119021e3008b6a807700ec31d40758a4a22ba01dc5150ea611dc2208767074e1d3c28a875308ee11043b3803b0e9a005439380870ea21d5403a808b086a046c23581f5062202c45c98b4711b217320fac6dd0e99022e3a7803b0e9a1d2444b851501161d4a03ac2550dd201d43a48c7f172a157203ac4351bae01fc1a0855c807714543a987550dd20cc421d81e103ea195403a803a83eb0764370403b8a2a1d4c00a87270e9e1ba43aa84e50eca0cc421d81e100760f6c0fa8749023611ac3018685044606740f380f116c215341f742238dd20e8c1ce829d058615720fac01518fe07d432886550cca00f416b89890496088c0f3403b8a2a1d4c21d81e106621d3c3aa86e90eae01d422d803b03ea26245f3832e80771d5c22d84e50eca14543a980150e4e180c3aa8749023638f434a8c5d13d62f441da8679007507d60fa82f305fd10ee28a875308ee110448a400d801a01f2148c43b0521145627287650c061d543748645073e1d9c2e781ed0a2a1d440a186170e922d8c16a8221040e19643bb89308a2b13943b2839f0c8a1d9c3aa86e90a2a2a14120874f028a1c9a28ac74909df08e43a744e783e20752120c6030b9e331c16a81ed044617bc49882d9048216d42dd8677082e1922272c60d0c96) (ReplayFast.packedGroup 6 0x5400c8061046e05b40228a5100b9011600f8023008a10a202ec01900ba018403980410206005c0098015046e018c046854d012217f423e83bf14ee2c0c1d140918082006402e801300c2005411b8103002e0d7c039808d08b215340b688fb014a018c29181e501220b241d0836105560a9c31f85ed0afe16cc2cc80a31946188a051c35f0082004c3f78174812305b427184050121023647d80a50206005c03185230aae067404685ef0b8e321431f407980f222c2048c64908da2f8a046c2c90a1207846d340738082040c00b816d0026005411b806306be148c27a84fb0a96152403980910ede046c235852d011a0b2416d8c7b09c616d417a85a30bd5023604683a081230b5c550808d86c204c2039ca7308360e1c4af813102720b5c30886da80c72e7c5c887d7016213cc1a340618082006402e810314a23082009c0130099017602088610662017437c83a50f820fb202ec16d03c20cc412a8867002a08dc02d805d0236124470483a50d0e196462f83ea80bb10a41d2865917221dcc2a5898880b707f44304045940e046a00cc041002a1cb418a876b008a1e9402086f50f520054167825518fe2e542b0805b1afa262457089a906c2017400c85230a9a28ea02ec54f0cf617bc2d085f080331bd42ad86650abe1a0c3d4818510ea006432485b5176e228c34d401988da186c5a3847d09d2006405380d280b71bd40208c7f008a1e9412a8b950abe1b5422084fb08020b5c52c84590a7217c42118996808b016c00b89b70082016c00b8891035213f405d86f50f52018c03f8855008a16cc1c783d31632136c02e876b1afa2a841038bb70bda05ec201405d808a16cc020805b002e13f405d86f50f52230411e81d90ae20e64002404580820054396806100c601c402d801709fa0d2460c87ab1baa06a42ab81df05d6011458c805d00e60afc6be83e9118101ce00b81a907420d8456d404589da241c22982bf1afa17a44818a7104da15ac2b8859303e201142c583f680c70d24020801501c201341c58ada80c30d24020801501c204f4026405b808200541a580e1009a016c1c4806080b7010400a80e1009a35fc02080150e5a0384026807300e2016c3ad87db06960cd4460841b04ea018c58c8091011a375455887aa812316f455887ab0ade119421f408d80820d2c00a872d0eb6016c19a80e1009a230413a87db1632106c03983950862028c176802b01f101ce03e838b0c1d016e020801500e6016c0388133121e03841c5804c80e7010400a834b00e60384026838b00c30f7c19a405b80fa016c02080150696038402682ad16321fbc3d1405199ea1f92020c051002e01843bd804114a206fa028c0610ef60104028804d074e1f240d48d1d1ac10186542804180c2010404680171c16024209ec269123502463bd873d0fbe21bc6de87b0811b01043bd82d700a201344d483a68083018439e8051009a01043e44079842608ac313818b04d501066eb80710082119c375406180a201341d3806100f202343d881af154210d43bd408d90021c3c03c874102dd01e61a483610f350186028804d10021c3c3ef83a7035e01843d8839d03e621845cd83e080c301842d98051009a0e9c0d780850c4613cc2ab85e915e50186028804d074e1f7c38780610ef60b4c3ef88010e1e15c40f983c280c325340d782d7162217c4500836506c61164050405180a2018452887b080c307743ef834500c10146046877b05a601e400b82fb00a2200438780e103420a041d18091054901e60ee8e0c80c30234554877a80a3014403080e103ba1f7c09e87b1011a1dec1508079185904f602880e1004a183431288010e1e0e5417d832505b604f400b8281054904f60ee87df011a1dec0708187027a1c3c40082bf042e0b6c1a48473176a097c05882a580f607cc18442178692104a0c3c2fb01c20afc0ee87df030e145c21e828118e501861ca848080a3014457980e080a307743ef80610f6217c42f785b30b9e29441a4805080c302343bd81dd0fbe0d142f885b30b7a188c641818708920182028c0510c450236046818f0402085c0ee87df19c60232113c1f10486273a046c7b1004a183438788010c4a1b4410280e103ba1f7c1ca82d714a2266c4ed8bc900660c9428b808d044d0776070832306ce185c400870f054a1dec42881dd05a710d43d842a595c61f7a124c01d00420922096c4f5025905ae0b580168087131c021428b8a1e005a144c50d002d0a0606180c10f6109ee22089c30fd9092e224801709e6324c056423b877a0efc321422381862e8a101c2af0f7107d61d784b91005071e25987be81bb037400b41b9837206060c081c68087010c2d6418183021dec0f58203010a088c1ea8bb903e9088e042820303d606043bd83e717721ca2101c1eb136e02120facbef0e5107ae1ae80168303060423b81c70882075e1d3804c838f0d443b841439bc2050a0c0c351010a0d743b889b7002d05f6320804c82d317dc3e5414386f6111a09ec213001104be0e38016823f1ce43e440d981b2005a08bc353002d043664d843281db06b464d89ca812b06b464d810a8113106c00b404d81da01340448747022e02543c287fd002a20ec4758324811302243dd804d0f0a04343e98739064a025208bc04d0fa6206408b81d7004d045e3068095064a03b604487bb009a))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc1a481df01ca01142d982a882e711dc10081730ed621441b086110f4507760ee8a5112da1e920eec06103ba07e63d28af51a1d07761ea836d007a033408ec2610105033606c8177186200a2057c0e7045902ae306862880ef02bc03b80aa8197123c2458437099605aa055c06101ba07ac09e848f019a188a03bc077015e02ac570885110ca021403080cb01ca011420a40e587a61fe2065c06107aa102c5fc83e704362ce417b40ab80ee02bc03080250c1a0e541a280ab10a201141e2862907aa047400484350ace1dd462c877c815701dc54d834500ee01840048487043606845504077815e01841b0807703ba1f0c3b680cb068a0cd405580e483bb0d846a281dd06ce018423b87d90ede02ac1878085136606a410040ab81b602ac10d41dd80c207ac0fc40e58e1a0c4a03bc06100ee07ac0ee4077847a0d9c05782fb042a0d9c1b084350c2208cc3ec89830342316403b40af80c2039405784350152113c10d41f981ba0c3a057c0af00c1077606e82bb001102be05783d506da021428087f881cb063c03081dd0ff216cc1ea836d01c907d606e82ef062507962e7863a83bb077410d808503d6221c0c041dd83ba07940fa81eb15e206020fac9b100c1079603084c70a850776018806083b3227418941cb886e05aa0e4c42f07e5014e2df84ff00a60edc21541c5826625820e1c98115ed022604481bf886a1e9a044c0f501620bec06f808914b503d6459822b037e03d418e41bf81b6043e52887a681eb03d40878466800f08ac2638047000e094407a8caf0e3a0c5a02cc059002d06f619d8337056a10740de81ef04ed06f6204833a837710941e24187810a1c0456687ed169206ec10387eb0c4613cc6b485910aea0ef40c387f508d6269426982c7048e093410f810100ea1d820c3c0850c4613cc0c381a30186154c082852301ce17720ddc1670ff617d43018a851602061e04281870c4504865b580c30446067c5a08120836b03fc1f8846304961b043fa41b182ea188a0c3c28b026a061a09cc2890915038e06c80e309110136070804d02720cd205ac0b5066d0136070804c833b10e45fc418d82ee188a083c4a7031a041a0bdc13502f5065601c8bdb12f9062e18382ff01a20bcc3b041878aca2cca033c0670d59059e0b380370f4d061609986f7036a22ca02fc05f0529059e6488abd058a070c3df818502ce31941c1418582ce09cc0c288d10ee1061654282c482f70a2c5994167957a1fb42e782c50b7a17ac22d8a8c802f059c00b416582ca005a0bbc35f002d05d6224801682df06ec00b405980b2005a0b0c161002d054e0a9801682c7072400b4155838a005a09ec51d002d04ee1a58016826f0d3c00b40d781ae005a02fc05f002d04d628f8016826704dc00b413182aa005a094c135002d044e0998016820f189428841038c4a1782026c63f009903e62a0804c81e314fc02640ef8c7a0132070c3870099034e322804c814f38ec2d340a5972206f2051cb2d020d024602a865e811b181c16a40818c1612ea03dc60b0469003e00a800e80e3180c2bf406b875a1dfa033c6070441019623681ca802300443bc40638b6e103a005c081001501060208cca80c31104020405d80821fca02dc35f0692005c57c8cbd02c501460ca80168097171c52e804c802b294400a804101fe00f615c805b007a017428580510b6607cc2b88d9b040a0e741d186cf05920cac0bd83a71896012a02ec1af074d016e01e850b057201442d9804d0ae2366c02d8023188e18ea02dc1f307da01ec03380650655014620f81df00b500f601e80510572016e00b805b074e013459b87d70dfa16aa02dc0c106020bc43eb86fd02ed014601e8349008a10541e981df0ff2005c0d4827107a60d241d1839d057e0d84148833900e204ea022c519093d00f620f8279096d00660208015015a1d14009c019007a082c00c8013007a1f04020810318420cc437c83c2807b004c020801902062184610810302520cc43e086f900c206744c140138032017402d80410206005c0b680510026005411b886100c601ac52c804516922b3401e86c702362d84073890d0fb2011c03c80b11b5e082203ccb4700e70c0c2ba8cab0ab100f65a4801505ae091c4ed8c97040e00f41c086650cd618842ad867b168e087c521405b80820064081801700ba014400a823702da01cc046805b008a0cc40f083a50cb208143b9407380d601440208015046e05b408d84911c762d840fa80e700820054039886700b62482039c0410026005411b890d00f101ae0288041002a08dc0b68103002e01a4035819d0aaa312c039825500c602340fe8205041e046c2358bf301de0b0c32a853b07421ac42f3857f079d023610286c680e70674020816d00a2040c00b8553189613d40328015046e21840d286210cce01cc08d86c705ae0e444ed4073833a155423582c3134e0e82028c041002a08dc0398051033a154c1058daf184d01ce0b6801d004238ec08d81130dd9014600a8013046e1894081801700a20ebc5cf8b91097202c4279811b0ee62a6c4d982cb12d607fc63f837503221f5c151834b159209fa028c3310252005411b8103002e1fc403081f903fe014432a839b0d0a0d840788b6102361df43b780f706961142030c2ff05e629dc32a86710fca0e8c1cd81b103ce0a8c5e5405d8082) (ReplayFast.packedGroup 6 0x219c05884150a16035a027c361077607fa018c31502da06a41ce83a305b60b2415f83d30c4613cc4cf807703fe0bc41b2886103e20a54027814d064e2dd4018870880ef0664221843c803308f40be8188801301340eb8015047a05f40c48077086a05dc00c813d008a00f410586230f4606bc2d983d3082a15c42b781f1076625940588009020a08ac0f780e700f60c8407789d480ef05dc0eb8077002604f406c8a550c45013600a804d192202943df84350f4e095c1a481b3033215aa052c04d192203fc052805d002a05dc09e86230b66161c2b8856f03e20ecc4b288b30f7e08ac24a807b09e203bc07c80f101f901ee094813104d60a32026c0a500ba00540eb873301221e9c06884910c761efc07a804d0faa0bc403d87ed098e011c0bf81f880f708f40ee87eb00f61a541e583b704ca098a026c34901c202d402640d7848a188a068c733002a08f40a040a583ae0054052809d813a06fa032c3b908b601944d083e3006a0f4454486b30eee0a7a04ec7eb01920274053c4fd1bfa1b2445e8a451ad205e41df81fd0df5027604e8ccc814b075c00a823d0e6602443d3814108d637f42c287d5047a077417885ff0c360ac43f5870101032aac19882ff03fa0fb4040409f917e163a03ac98701a201d2048c085119102063b0877713c901d61dc8acd152a01944d081fd07da19443bb866502b900c637c870700aa163a00ac1d7006201d400a844f0ee10056018877100ea005404d407580621dc40eb80750e5229443b581810b7a0b444d480d714f901d60188771010201d4048809b870a1daa048c1d703521bb43b9839d07461db416d81830ede0d2410040758e5205dc09e80d90c46063c03a4081810200c43b881d7070a004a040c03102fa1e0a03ac38f037500c6542803103ae2c2c01881d700ea01e40d18081010a02443fa809b09e6188c2d985870ae215bc0f883b30626057c05884ad12fa1fb204dc1a3133e1fb42568c6303b102460d18855005e11dc380885301d6024431185b3176e15c42b781f10d562c3c18940918e0211dc3f584f3191e267c2cf876100d607dc2ba40818f4e00ec36480e701ca1efa03cc177027a188c2d98a2903ea1e9a03ac7eb0062075c02e80750346215406189a3166213f45808b47020a1fb43fa80cd0bea039c0bc8523099a177203ac1d7006204e407f87010fd6017403c87a70c1a05dc03a84911922165c04d817b0c3a02042cf809103e20c4c459816104de0a4a048c19b035a180c3f587010aea2b342b883bd012217942e8824d0c9204045a3409b82ee068431185b30b0e15c407881f109e2054c1894081983a1c043f580790f4e081c279817b133e155c6b485530b3e1fb4230808103ee089c052856d056d020622985750ae20ecc2f185e9063209341e48cc880eb00c409c81d700ba03fc30684d50fea01d42cb808107b21fb404f84f3026a07244cb846901360fe204fc17703ae068424f83f3013e11a203ac7010fd6017403c87a702ee03fc03a8191034213cc30e89a5153a061a03ac6050e021fac03c87a702ee081c60e807501f6188c2d98bb7014e089c2b840a788d617b42f8845b08c2029c2a4852d1ad2100a07dc7eb0e0213cc0bd861d1ad2167c07d818680f3081452280c9169213ec03c41398062075c585816680632a140f3805d027200c415c413983ce017410481391b82075a09cc20b03ae05dc09e80450c4616cc1e98138841700f4396413985ae0364500820b040a2c643d584c70271082e6d4857283cf0b1423b820903ae004c1018b2b03ae082410581d702ee11dc009820302fa079c311828b026a16a40cc8d7283cf11dc009871f10120b5c10182050b6610b426d8ae1074617b4155862103cd082e0be847700261f42104ca8504120ca40eb87a7040a082c02e87bf145216cc10a8623191e066401d4215869200ea105c0cf09fa26fa104ca850e6608240cec177033908263df82090b661e9c0bb862302f6066443787d4841328a43d3420181c20eea0ffc0830f490706355856e801b0704006811a80ef320c349807683f3119c45941dd82ce18140a041cb8d2623220ddc3d316bd06ce070840c83431614036416782ce1fea0cec0d70dad066607083e4831f04e44b284c7037505261ad86a682770e541b0837d00fe06cc0ad405f871e017a00bc13300b2005c1bc82870671047606b830e8147028c5bd81048227285c08440e581c20c6a071c6f702260cda066c1a30aa501de06b830a80a71154029402b855e1eac26b845b09220d52014c07701ca00a40fc8061005604f4012839500521eac306813b0c4618a42d980cd02e61ecc08e83e701b204bc0e580e2823b0b445a28025132a174c37a87a90c02086c541845708be04742998b9d02921c6a0b9c4ab03390336030813d0276188c02280cd02662fe422289d4823b0094300836905a2265454183a10ba6115c0cc844c819b011425b402b804a0e5401487ab00c211dc306802b0c520f540668349008a2fe425587b318b2343a066c3950f4a0d9c59c839b036e0c546be402b872a0b44558820107461dac0d087a3005606da014c18f072a00540db806107aa0f9c5288009019a00a408e40cd87ce0f5406640e580ee01840c7836d07aa0774072800914a200a61a48029081a30c41b080b1060217ec56a856681cb077403083d506da)) (q (ReplayFast.packedGroup 6 0x24003806100ba019c03c80910f4e033c004800700c21dc43f5805d0c0200443df8141130e232c3f683bf008e003416f822f094a09640f885930606021466340918ee20044048407980ce002400380610e021fac02e80790f4e033c1028acd0fda13143df830305e60bd410385710cb219843bb86b509f228443fa83cd01ee311c2cd4079800e002403080110651019e004800700c21c043f5805d002206dc06180670f4e2cdc3ea834900f21dc4069827b0ae215bc10781fd077a1efc1ee80d10462035c27c80cb0189035e38087eb11f626940ab87610fea167c08185da818b001c02e83bd0012018438087eb0c0200440f987610b9603141b440d1800e017400480610fd61c040db806701a21e9a069c5bb0b6a195c2fe82f305ea35ac4bb84f9071903460048079198e078452380858bf60bcc17a8ad5054e14ea03cc2071452081432d85bb0b6a195c52282f309f21d82033c007001201840088067086a1dc2033c009036e001c02e80610186081c03c84f308fe121424e8cbf0e021fac1ed8067036901e600481b7000e017403080c3033e081c38087eb0c02004403c832303be16cc2c38bb70ade136c1de80850197030c3008193017f0a1407483690ec1021638087eb18d629a42f682c70da501e600481b700ba030c10380610e021fac300806d0faa06440908b6b1682042c08281f7048628e45a2833e804300740108d9f0de9001e003839f0022002401483d5010a1e9c05f8078810b0e7c0048029002202141ea80071166188c2b385b3015102fe008803b165e077a05ac0db051d02a600485cf047e15c2052c2d902b1023e147847b09510226102801101620c0c38282f10421001e0048007073e00a43b8407b83ca01ba003c07b000e0222045c3fb1165001e004839f002200a44598213000e1efa012c02502cd0226004839f00f60db4008802907aa02243d380850115022603d839f001200a41ea81b706da004417d808904ae05dc045c6230b6605442c3408987aa0db40ef83490b0e30c40de80df030901ee03d839f001200a43df80090052029203dc009005201ea03ec39f02cd01ee1cf807b0f4e01f43df407b873e0f5405680110112095c3df81770196004403d408987aa1fb4004801103be05cc3fa8c590c7501f60088c83062201ee04488b280c7286408384a0806f00440c482c5006e080a02dc06100b5015e0b183a900fa09a419c4041952a002430b80110f3a0e5c2ba820f0ec1006e02088388023004431d80090b7a04fa008ca85003600441cf401b8022002401487ed0f7e006c00480290ee2015c3088231162e176c2b282bd0205015e03d800900521dc402b86010b7a173c2b8808f1766070c3e6401b80f6002401487bf0ee2232405487cd00ba22cc045822b03850046542807b002216f452081d4802301ec004802900ae18042de87eb0e021fb43b88011036e07341868a6b0f9a068c093806316d616e416640118b7a02a4464805d14d6004400d407b801200a403d8a510f4e0e7c2de81a70011029607a853c80f7294400480290f4e01ec1cf408b8ee2164c11884770012015c3008141098a011c466825907923434361407b950a022c03d800900ae18042de8a510dea1ea43b587a304721ce43d2872d16e22dac0e685090d32262c0fd820d044a331c17187930f66198c290406380c60022050c1690ed9022e52887aa80f70024014810e80ef0024012805b8c96059a02bc05700b62a140dc405b801200943e2816680af294410140538d621ad42e685610c2614bc5a7404f87a22a243588c87032901363f58701001e06da025c21d1025011606e828e807b164c0a7402b826e047200cc11f0ef5005627e80c301760442004c0d30011004e32587d08013075c00480130032005431d87ed08b616f43f5870114a215c40f881fb00a615bc4e181cd0bd617c414f805d0b9209f40158733034607a433f8649016604940a3402b98a21e9a00ac0190026002400a81d7002218ea00dc4fd0ade0ecc2fb87f51bfa26943d380b1158900461ed87eb0e0208f4008801b0e6500462de81a30ae207ec2b78855039a00ac0458011097900ae12d8b00803729443d387eb0e02006c2de84fd0ae207c40fd856f04b633bc23f401b8152017200cc013001226dc0eb4013802600643d381eb1192005200cca510011004e00d8009002616f400c813d01ba104200cc4c100b9004e00c81d70036002400a823d002611dc2de8a5105a21cb437a81af1506116c23084590742265415580a10056105a00dc015003600f40f588c8807b006c08780088037006c0f5811c803700640eb8009002604f406c8a511562126c3d5401980320052004c04d002a075c0048435003500c604a802b802215ba00dc019006206a40098477007a082c37a87a90f4621540158349074632f41ce81ff05920d841b285090aba1584357866f009e16d42b78b4900360f0422d8c4b009617aa015c013007a06a442a820b0f521bd423b8045040207fc4328579074632f414e85090aba1584357866f0db2013c2cf85b50ade2d2420a83b300360f040af83db0055013e20384f70256052c0a680bf00ad00c616281a9047a0c541d1839d05920b6c1b08031069207fc1b2886103fa013c30886f90f82060a027c16d00aa016c28483af03a100c618a81a9073a004c0228031009e) (ReplayFast.packedGroup 6 0x16003800908ee0184008801d01fe00cc0068005013a1dc2006c77317fe10d43d44005806e00cc00e8009001a18040038005003e008c03486ed1c1238a462382e300ca1c1a002c01d00120034300800708ee0184096800509fa068c0618b01117a2e344e288550bfa0efc377804118d618cc35282a7053a0a8c5a285ed002a15b40f140058066004412e8009001a18040038011006600dc025803d16e2185c096801d000a0e5c0208461035a02542aa81050eee14ac3438b86808300240068601000e2dc45b5812d006611dc030801105ba2d143244005809600cc3b58009001a18040038011006e00f45b88617003a031c05b8041000a076c5d58cc708d601943d982e30f55010600e80b70012185c003800d025a180402c403d822e010401e82f68097001c0068009025a00dc019801d0c0211dc0308011019201e41cb80ed0ae207c40fe820f00960144635804f16d601ba028c009001a18040038397025a00740cd80be809f001c008800d0012180401989c30fb21dbc096803708ee01842418c6b0a5601bc2f687e119660b8a025c11706ee08e41f280e3038a0b8402f8b5e806f002423b81c70f821be401b80110f46128c019876c807b1a2c6418ce2806f007400380c9014e0044019801d000e00343b682e5001218040648397025a01e4076857103e2005c3de861716d62dc45b184e2802f0a6402f843d16260a2c09981df002e05bc02b403380120034003860d0c5200dc00e803d00662cb437a80b1112500f601b87a909ce0692019c03d006e00440198299008207541b58bd480831e941bb8ada807b002423b80610f7e00dc00e8011053200f459686f5153a092201ec7c100120034003801d040e04b4019803d09fa02ec0d180c31662033402d81050a5e1a140794033801200343008007003a0904096820716d62dc4019862100b607dc32e846f016e0be421382b1072e187a019c6970aba00cc16c89f4807b0044610401d8022012c00e803d02321ca201ec01d0096002423b80610022014400e804f0096004439c809a803b013c006802d0096002423b806100220104027803d001200343008011028a019c0368023003a382452f81430e0d01b6004800d0c02001c5b88b6b040e13f45c68b91017604b402d855c80cf004454b81fe80b708643104051837e1dc2027c011058a1e8c025c009001a1804003803d09fa2e345c880bb08ee018406a80cf1bfa0e5c4e286ef1656012c2678c6b09c618cc5b581ab0106013c0a081b6809f0acc28987288097003401e8b2b000e002430084fd019e2714377848507660e5c6fe898f01aa2e345c880bb0df231ac271863303561cbc05087c2807b012c004847700c2004401e804186521e9a01ec04b002200f454c872c807b012c01586f50f5200240068601000e0044025803d02aa0cf40278b7116d6045c0968040809f00ac3d2404b807a0024003847700c2004401b84cf00961fac3b881b7028201d43f6808b0faa073c04f404b807a00340168011022e00f4004847700c200dc267800d0c02001c0aa8739067a1dcc3b7812d16d62dc4020c13b07560ba41708813043a331c2d64037840a012c1248036807b002423b8061007a1a043df403d801211dc0e38009001a1804003804f0df200440bb80510c2e2dac5b887c1025a016c0f881fd0e5e1db40aa83ff06c22bdc1b48635007a3624020405b8df201443e08305000e0034004812d0c2e180405e805b00b32d24511823b0ae9014602786f9002205dc028806703e21ef43b682e5087a017c589828b02661cbc0aa83ff00b20de2033c007168e0e5c5cf8b4900e5014637c80510f82016e17e80bd001200343008007025a0fb404087770c2611e2028c0bd006d013e10286f9006e012e17a80bd060500de003800d001206940968b490aea0ef40c5400d801a002423b805a801b004400682c504050036003800d009600dc06184fd040a26fa025c00d08ee00dc008800900c2059c02780ff04060d6449f8ddf0095013e38c81d480970c143f3404980fe056a023c011057e0b840258c74801b11dc01b8745001201840b387d100220b1410181450fce0bc430b816d127e0142003c00d0012001c030807c801b001c006839f00b900360068049025e0e7c0238009000e01840ba80110b0a1f540ce87a705e208140bb80090e021fac0438067176e02a45a48303016202f40b28123009d019e00885b30319013e17882050012185c00882070cb219541338697066608a41b785050a1101260068011009200241cf800700c21612024c39f0012001c03087d5008e06dc11e82070e021fac006808702ea01b40c884cb0986012403385b3078e2edc054804f0fda0fd42c183fc809f00e40528a5f0212198c0274067802200340bb81b080a32db41814047802200341cf8009000e018402387a70ee21efc02880ad0236161423585890fa901461cf8009000e01843df8011001a05dc0ba805100ce1f541ee818500b238ac19b40798cae17f44bb856d12c5019e0238009000e01841cf87a7019200343f580930c020bc45b58b4115561c2c05181fd147217fa028c0470012001c030839f0f4e03243df8011001a05dc38087eb0c02064402889cb052e0f743ea82f116822aac32b81150219011e004800700c20e7c006801103961dc2006c39f001900f6172803c801b))) (q (q (ReplayFast.packedGroup 5 0x1cf2000c0130006001c0048001009a00b400882990006052412b40018026000c0038009009a1cbc00880130532000c003800901821be4000897f04820032000c003000e095c0d180c10216041459b86f9000a215400580010061002e00380030346002442a85b90022116c625899f006a14bc2798c6b1a5a077a000c0070012000c42a85b9002216cc2da87770c461764304866909e61a443368b8d0aae05e401f800b00023272009c0050022004c45587b08027183400380090c52004414c8015002612fc00380090006068c01786cf00220a6442a8241002e2edc00d8c4b003a267a00dc0070006068c36787ab003602cc0758105015e1eca00bc009000e000c0d186cf0482215430085b302e21eac00b852b0582178c2aa4017800e00243d981d3095a018c3114013800e004400980150006068c00485b90d9e0a64300825d0ed608e40ff885516e2021c01186110b9e01bc2d985b50c461a7c2798556802b1cb41a6808e80271efc15c8009000e1e5400181a30d9e00ca006c0070012180400181a30b721b3c01780050f86215405c87cb0a560b0407585550b961d842f1806b03ee15da001c00900060094001800701560022001c005000620041d683b10022002409e856f0b66077c3eb80450b121ea2001c011022e004c001800d027a0b143258027127e2c12001c015000a001c00480170e1e00cc00280170e1e001c004860100260e54008877b047210d43ef87b116e2021c0108cc70b9e073c2c481ed00de1ddc34c800308e900860048005002e004c3bd82390fbe1804003808716e21c3c01b8013002e00143bd8231001208e43ef8601002a001c0438b7100221c3c1ca802b05ba194c2008020806f16ec010c0230c21005e00a8007001200440228017004200ce120863a805701fc0d68c9b06fa044a011c007001218041b0837d1812012200bc0090022001c300813d022e0e5431d85cf0632015400b852b12a212bc24982c3035624bc03740178012180400385cf03da015403883190c4616cc63489310bda0f3422c84610536014a009c013000a1f2400b813d004600ac0448c6f194900ae00880990f45005e00287c90012180400383950022008c37c8017010e2dc403d4017802215c40f8876d05ca005c3de4023827a004408b892e803f359c2a8401d8dea002400385230a56152c00f801d0d6200e44be8d530ca9007e00480070a4614ac2a483d105ce00763d9845d0f55006e00281c0802b18ec00d82370012004408b800502aa00ac0a280150f6200643ef861715aa0d8402383aa80371cbc00287c9002b04f4008811702aa03640b5828301b204f424d400d8036) (ReplayFast.packedGroup 3 0x3e00880b5000e0024001814500ce003c00981cf0f65004e0048aeb1969003e00880b50006051403386f5000e0024300800f0f66004c0cb87aa8027001c004860116e203fc00183db00861bd43d980870a562d3400480070a561e4c284852118b6125a007c0f70c5a32ea005c00b0f7d003600386290011002e0058001000e002400782050df22d2400987cb0962003449985cf0ae2023427985ef0b76007a009c0090c02001c0018205000a065c127400d840a12c40068932801f0004004860d00221db4172863b198e08742218252801b15946b8400b8f7e000444a87a28003000c00280070012004c000870f001e)) (q (ReplayFast.packedGroup 2 0x16243eb8239012d002e1a6847b0d71001e00287c10001001601480088003000c00280110002001c02e87c90032002c0a2803a8017001402e80110f620d3425f40078c1a00340058001000e002400180110e72003c31d8013028a00ec04181cf0ef9004e0048601000600142488cb512220f5c01d83db06e5) (q (ReplayFast.packedGroup 1 0x4012829902920014003800100220b14101803b0005001e0048001004a192c0134005800201dc3e84001800a000400887eb000e002c3d483b10012) (ReplayFast.packedGroup 0 0x280110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h56 h58 h62 h64 h66 h73 h92 h113 h126 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4085,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u50 Z877 50),(R u37 Z1875 37),(R u57 Z3000 57)⟩,⟨(R u7 Z335 7),(R (R Z1098 u30 30) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3412⟩,⟨Z557,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2347,Z3909⟩,⟨(R u71 Z739 71),Z1586,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z921,(R u37 Z1910 37),(R u128 (R u126 Z3200 126) 128)⟩,⟨(R u71 Z370 71),(R u7 Z1141 7),(R (R Z2217 u105 105) u123 123),Z3545⟩,⟨(R Z598 u92 92),(R (R Z1393 u89 89) u123 123),Z2377,Z3934⟩,⟨Z770,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2703 37),Z4016⟩⟩,⟨⟨⟨Z184,Z4144,Z184,Z184⟩,Z976,Z1958,(R u128 (R u126 Z3291 126) 128)⟩,⟨Z452,Z1184,Z2261,Z3689⟩,⟨Z653,Z1531,Z2424,Z3953⟩,⟨Z791,Z1734,(R u126 Z2788 126),(R Z4036 u27 27)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1028,(R u56 Z2031 56),Z3327⟩,⟨(R (R Z488 u66 66) u73 73),Z1210,(R u37 Z2284 37),Z3866⟩,⟨Z696,Z1553,(R u128 Z2481 128),Z3973⟩,⟨(R u1 Z823 1),Z1831,(R Z2856 u120 120),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4097,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z881,(R u101 Z1889 101),(R u57 Z3011 57)⟩,⟨(R u7 Z340 7),Z1118,(R Z2165 u105 105),Z3427⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1331,(R u126 Z2358 126),Z3916⟩,⟨(R u71 Z746 71),Z1594,(R u113 Z2632 113),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4123,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z943 u27 27),(R u37 Z1915 37),Z3226⟩,⟨(R u1 Z395 1),(R u7 Z1148 7),(R (R Z2222 u105 105) u123 123),Z3613⟩,⟨Z605,(R (R Z1468 u30 30) u157 157),Z2386,Z3940⟩,⟨Z774,(R u128 Z1642 128),(R u101 Z2729 101),Z4020⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4152,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R u128 (R u126 Z3302 126) 128)⟩,⟨Z456,(R u56 Z1191 56),Z2265,Z3703⟩,⟨(R Z674 u142 142),(R u126 Z1535 126),Z2437,Z3960⟩,⟨Z798,Z1765,(R u56 Z2807 56),(R Z4041 u27 27)⟩⟩,⟨⟨(R u7 Z311 7),Z1051,(R Z2061 u120 120),Z3353⟩,⟨Z494,Z1222,(R Z2299 u173 173),Z3897⟩,⟨Z703,Z1562,(R u121 (R u113 Z2532 113) 121),Z3980⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2875 56),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,Z885,(R u101 Z1896 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u7 Z344 7),Z1126,Z2170,Z3446⟩,⟨Z576,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u126 Z2367 126),Z3922⟩,⟨Z758,Z1603,Z2682,Z4005⟩⟩,⟨⟨⟨Z156,Z4131,Z156,Z156⟩,Z952,(R u101 Z1934 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z440,(R u71 Z1165 71),Z2253,Z3644⟩,⟨(R Z625 u5 5),(R (R Z1472 u30 30) u157 157),Z2394,Z3944⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),(R u113 (R u101 Z2745 101) 113),Z4025⟩⟩,⟨⟨Z264,(R Z1017 u92 92),(R u101 (R u71 Z2000 71) 101),Z3317⟩,⟨Z460,(R u56 Z1197 56),Z2270,Z3752⟩,⟨(R (R Z678 u30 30) u142 142),(R u126 Z1539 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3964⟩,⟨Z807,Z1791,(R u56 Z2813 56),(R Z4047 u27 27)⟩⟩,⟨⟨(R u71 Z320 71),Z1058,(R u57 Z2076 57),Z3375⟩,⟨(R Z514 u27 27),(R u57 Z1242 57),(R (R Z2325 u105 105) u125 125),Z3901⟩,⟨(R u7 Z713 7),(R Z1574 u27 27),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3984⟩,⟨Z864,Z1864,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4113,(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,(R u37 Z1906 37),(R u57 Z3123 57)⟩,⟨(R u71 Z366 71),(R u7 Z1132 7),(R (R Z2193 u44 44) u171 171),Z3501⟩,⟨Z594,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u126 Z2372 126),Z3926⟩,⟨Z764,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2695 u114 114) u120 120),Z4009⟩⟩,⟨⟨⟨Z161,Z4137,Z161,Z161⟩,Z966,(R u101 Z1939 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z446,(R u71 Z1172 71),Z2257,Z3663⟩,⟨Z641,(R Z1497 u125 125),Z2408,Z3949⟩,⟨Z785,(R u50 Z1726 50),(R u50 Z2760 50),Z4031⟩⟩,⟨⟨Z287,(R Z1021 u92 92),(R u56 Z2025 56),Z3322⟩,⟨Z479,(R u56 Z1201 56),Z2275,Z3757⟩,⟨Z687,Z1543,(R u128 Z2464 128),Z3969⟩,⟨Z811,(R Z1817 u97 97),Z2832,Z4053⟩⟩,⟨⟨(R u71 Z331 71),(R Z1075 u69 69),Z2126,Z3385⟩,⟨Z538,(R u57 Z1254 57),Z2336,(R Z3905 u27 27)⟩,⟨(R u7 Z723 7),Z1581,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3989⟩,⟨Z869,Z1868,(R u57 Z2924 57),Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4087,(R u1 Z15 1),(R u1 Z15 1)⟩,Z878,(R u37 Z1876 37),(R u57 Z3001 57)⟩,⟨(R u7 Z337 7),(R Z1099 u150 150),(R (R Z2142 u58 58) u170 170),Z3417⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2351,Z3910⟩,⟨(R u71 Z740 71),Z1590,(R u113 Z2623 113),Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z924,(R u37 Z1911 37),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z386,(R u7 Z1143 7),(R Z2218 u105 105),Z3609⟩,⟨Z599,Z1447,Z2382,Z3937⟩,⟨Z771,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2714 37),(R Z4017 u27 27)⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,Z982,(R u37 (R u7 Z1962 7) 37),(R u128 (R u126 Z3293 126) 128)⟩,⟨Z453,(R u56 Z1186 56),Z2262,Z3691⟩,⟨Z656,Z1532,Z2430,Z3955⟩,⟨Z795,Z1749,(R u126 Z2799 126),(R Z4038 u27 27)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1032,Z2033,Z3328⟩,⟨(R (R Z490 u66 66) u73 73),Z1213,(R u37 Z2285 37),Z3868⟩,⟨Z699,Z1555,Z2483,Z3975⟩,⟨(R (R Z833 u49 49) u145 145),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2862 56),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4101,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u50 Z882 50),(R u101 Z1891 101),(R u57 Z3013 57)⟩,⟨(R u7 Z341 7),Z1121,(R (R Z2166 u105 105) u122 122),Z3430⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1335 u89 89) u92 92),(R u126 Z2361 126),Z3918⟩,⟨(R u71 Z748 71),Z1595,(R u113 Z2636 113),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4126,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,(R Z1931 u166 166),Z3227⟩,⟨(R u1 Z396 1),(R u7 Z1149 7),Z2250,Z3632⟩,⟨Z609,(R (R Z1469 u30 30) u157 157),Z2388,Z3941⟩,⟨Z775,(R Z1653 u92 92),(R u113 (R u101 Z2732 101) 113),Z4022⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4159,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R u128 (R u126 Z3303 126) 128)⟩,⟨Z457,Z1193,Z2266,Z3742⟩,⟨(R (R Z675 u30 30) u142 142),(R u126 Z1536 126),Z2439,Z3961⟩,⟨Z799,Z1773,(R u56 Z2808 56),(R Z4042 u27 27)⟩⟩,⟨⟨(R u7 Z314 7),Z1053,(R u57 Z2067 57),Z3359⟩,⟨Z497,Z1225,(R u101 Z2304 101),Z3898⟩,⟨Z704,Z1563,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3981⟩,⟨(R u65 Z849 65),Z1852,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4107,(R u1 Z41 1),(R u1 Z41 1)⟩,Z891,(R u101 Z1901 101),(R u57 Z3116 57)⟩,⟨(R Z360 u136 136),Z1127,Z2185,Z3469⟩,⟨Z581,(R (R Z1339 u89 89) u122 122),Z2368,Z3923⟩,⟨Z759,Z1604,Z2683,Z4006⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,Z954,(R u101 Z1936 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z441,(R u71 Z1167 71),Z2254,Z3645⟩,⟨Z628,(R Z1473 u157 157),Z2401,Z3945⟩,⟨Z779,Z1712,Z2753,Z4026⟩⟩,⟨⟨Z267,(R Z1018 u92 92),Z2011,Z3318⟩,⟨Z461,(R u56 Z1198 56),Z2271,Z3753⟩,⟨Z679,Z1540,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3965⟩,⟨Z808,Z1799,(R u56 Z2815 56),(R Z4049 u27 27)⟩⟩,⟨⟨(R u71 Z321 71),Z1060,(R u57 Z2080 57),Z3380⟩,⟨(R Z519 u27 27),(R u57 Z1244 57),Z2329,Z3902⟩,⟨(R u7 Z714 7),(R Z1578 u27 27),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3985⟩,⟨Z865,Z1865,(R u57 Z2919 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z913 u66 66) u114 114),(R u37 Z1907 37),(R u57 Z3124 57)⟩,⟨(R u71 Z367 71),(R u7 Z1135 7),(R (R Z2194 u44 44) u171 171),Z3505⟩,⟨(R Z595 u92 92),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2373,Z3929⟩,⟨Z765,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2696 u114 114) u120 120),Z4010⟩⟩,⟨⟨⟨Z162,Z4139,Z162,Z162⟩,Z969,(R u101 Z1940 101),(R u128 Z3246 128)⟩,⟨Z447,(R u71 Z1174 71),Z2258,Z3665⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1498 u89 89) u125 125),Z2409,Z3950⟩,⟨Z787,(R u50 Z1728 50),(R u56 (R u50 Z2765 50) 56),Z4033⟩⟩,⟨⟨Z288,(R Z1022 u92 92),(R u56 Z2028 56),Z3323⟩,⟨Z482,(R u56 Z1202 56),Z2276,Z3823⟩,⟨Z688,(R u126 Z1544 126),(R u128 Z2467 128),Z3970⟩,⟨(R u1 Z814 1),Z1818,Z2843,Z4054⟩⟩,⟨⟨(R u71 Z332 71),Z1076,Z2135,Z3386⟩,⟨(R Z540 u73 73),Z1288,Z2340,(R Z3906 u27 27)⟩,⟨(R u7 Z725 7),Z1582,Z2594,Z3990⟩,⟨(R u50 Z871 50),Z1869,(R u57 Z2925 57),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z879 50),(R u37 Z1885 37),(R u57 Z3002 57)⟩,⟨(R u7 Z338 7),(R (R Z1102 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3424⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2353 u62 62),Z3913⟩,⟨(R u71 Z742 71),Z1591,(R u113 Z2624 113),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z938 u27 27),(R u37 Z1912 37),Z3211⟩,⟨(R u1 Z389 1),(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3610⟩,⟨Z600,Z1458,Z2383,Z3938⟩,⟨Z772,(R u128 Z1636 128),(R u37 Z2716 37),Z4018⟩⟩,⟨⟨⟨Z186,Z4148,Z186,Z186⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u128 (R u126 Z3294 126) 128)⟩,⟨Z454,Z1187,Z2263,Z3696⟩,⟨Z665,(R u126 Z1533 126),Z2432,Z3957⟩,⟨Z796,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z2802 u114 114) u120 120),(R Z4039 u27 27)⟩⟩,⟨⟨(R u7 Z304 7),Z1034,Z2050,Z3351⟩,⟨(R (R Z491 u66 66) u73 73),Z1219,(R u37 Z2290 37),Z3895⟩,⟨Z701,Z1556,(R u121 (R u113 Z2525 113) 121),Z3977⟩,⟨(R u65 Z840 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2863 56),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 Z883 50),(R u101 Z1892 101),Z3052⟩,⟨(R u7 Z342 7),Z1123,(R (R Z2167 u105 105) u122 122),Z3443⟩,⟨Z573,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2362,Z3920⟩,⟨(R u71 Z749 71),Z1597,(R Z2645 u123 123),Z4002⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,Z947,(R u101 Z1932 101),Z3229⟩,⟨(R u1 Z398 1),(R Z1151 u151 151),Z2251,Z3633⟩,⟨(R Z620 u5 5),(R (R Z1470 u30 30) u157 157),Z2389,Z3942⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z4023⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4161,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R u128 (R u126 Z3306 126) 128)⟩,⟨Z458,(R u56 Z1195 56),Z2267,Z3745⟩,⟨(R (R Z676 u30 30) u142 142),Z1537,Z2444,Z3962⟩,⟨Z801,Z1787,(R u56 Z2810 56),(R Z4043 u27 27)⟩⟩,⟨⟨(R u7 Z315 7),Z1054,(R u57 Z2070 57),Z3372⟩,⟨Z500,(R Z1230 u120 120),(R u101 Z2311 101),Z3899⟩,⟨(R u7 Z707 7),Z1568,(R u50 Z2560 50),(R Z3982 u27 27)⟩,⟨(R u113 (R u65 Z853 65) 113),Z1853,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4109,(R u1 Z42 1),(R u1 Z42 1)⟩,Z892,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3117 57)⟩,⟨(R u71 Z362 71),Z1128,Z2188,Z3495⟩,⟨Z587,Z1384,(R u126 Z2369 126),Z3924⟩,⟨Z761,Z1606,Z2693,Z4007⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,Z958,(R u101 Z1937 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z443,(R u71 Z1169 71),Z2255,Z3651⟩,⟨Z629,(R (R Z1495 u89 89) u125 125),Z2404,Z3946⟩,⟨Z780,Z1723,(R u56 (R u50 Z2754 50) 56),Z4027⟩⟩,⟨⟨(R Z269 u5 5),Z1019,Z2022,Z3319⟩,⟨Z462,Z1199,Z2272,Z3754⟩,⟨Z683,(R u126 Z1541 126),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3966⟩,⟨Z809,(R Z1813 u97 97),Z2817,Z4050⟩⟩,⟨⟨(R u71 Z322 71),Z1067,Z2086,Z3382⟩,⟨Z525,(R u57 Z1245 57),Z2330,Z3903⟩,⟨(R u7 Z716 7),(R Z1579 u27 27),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3987⟩,⟨Z866,Z1866,(R u57 Z2921 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,(R u37 Z1908 37),(R u128 (R u126 Z3198 126) 128)⟩,⟨(R u71 Z368 71),(R u7 Z1137 7),(R (R Z2195 u44 44) u171 171),Z3506⟩,⟨(R Z596 u92 92),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u126 Z2374 126),Z3930⟩,⟨Z768,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2699 u114 114) u120 120),Z4012⟩⟩,⟨⟨⟨Z163,Z4140,Z163,Z163⟩,Z970,(R u101 Z1941 101),(R u128 Z3247 128)⟩,⟨Z450,(R u71 Z1175 71),Z2259,Z3666⟩,⟨(R (R Z651 u69 69) u73 73),Z1528,Z2414,Z3951⟩,⟨Z788,(R u50 Z1729 50),(R u56 (R u50 Z2766 50) 56),(R Z4034 u27 27)⟩⟩,⟨⟨Z289,Z1023,Z2029,Z3324⟩,⟨Z485,Z1203,(R u37 Z2278 37),Z3824⟩,⟨Z689,(R u126 Z1545 126),(R u128 Z2473 128),Z3971⟩,⟨(R u1 Z817 1),Z1819,Z2850,Z4055⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1088,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3388⟩,⟨(R Z541 u73 73),Z1296,Z2342,Z3907⟩,⟨(R u71 Z733 71),Z1584,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3991⟩,⟨(R u50 Z873 50),Z1870,(R u57 Z2928 57),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z880 50),(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57)⟩,⟨(R u7 Z339 7),Z1112,(R (R Z2164 u105 105) u122 122),Z3425⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2354 u62 62),Z3915⟩,⟨(R u71 Z745 71),Z1592,Z2630,Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z941 u27 27),(R u37 Z1913 37),Z3225⟩,⟨(R u1 Z392 1),(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3611⟩,⟨Z602,Z1463,Z2385,Z3939⟩,⟨Z773,(R u128 Z1641 128),(R (R Z2722 u49 49) u181 181),Z4019⟩⟩,⟨⟨⟨Z187,Z4150,Z187,Z187⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R u128 Z3296 128)⟩,⟨Z455,(R u56 Z1189 56),Z2264,Z3701⟩,⟨(R (R Z673 u30 30) u142 142),Z1534,Z2435,Z3959⟩,⟨Z797,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2806,(R Z4040 u27 27)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1046 u5 5),Z2055,Z3352⟩,⟨Z493,Z1220,(R u37 Z2291 37),Z3896⟩,⟨Z702,Z1557,(R u121 (R u113 Z2529 113) 121),Z3979⟩,⟨(R u65 Z843 65),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2869 56),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z884 50),(R u101 Z1895 101),(R u128 Z3095 128)⟩,⟨(R u7 Z343 7),Z1124,(R (R Z2168 u105 105) u122 122),Z3445⟩,⟨Z574,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u126 Z2365 126),Z3921⟩,⟨(R u71 Z751 71),Z1598,Z2681,Z4003⟩⟩,⟨⟨⟨Z155,Z4130,Z155,Z155⟩,Z948,(R u101 Z1933 101),Z3231⟩,⟨(R u1 Z401 1),(R u71 Z1163 71),Z2252,Z3635⟩,⟨(R Z621 u5 5),(R (R Z1471 u30 30) u157 157),Z2392,(R Z3943 u27 27)⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z4024⟩⟩,⟨⟨⟨Z247,Z4166,Z247,Z247⟩,Z1006,(R u101 (R u71 Z1999 71) 101),(R u128 (R Z3315 u120 120) 128)⟩,⟨Z459,Z1196,Z2269,Z3746⟩,⟨(R (R Z677 u30 30) u142 142),Z1538,Z2450,(R Z3963 u27 27)⟩,⟨Z802,Z1788,(R u56 Z2811 56),(R Z4045 u27 27)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1056,(R u57 Z2074 57),Z3373⟩,⟨Z506,(R Z1234 u120 120),(R u101 Z2317 101),Z3900⟩,⟨(R u7 Z710 7),Z1569,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3983⟩,⟨(R u113 (R u65 Z856 65) 113),Z1854,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4111,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,Z1905,(R u57 Z3118 57)⟩,⟨(R u71 Z365 71),Z1129,(R (R Z2191 u44 44) u171 171),Z3500⟩,⟨(R Z593 u92 92),(R (R Z1388 u89 89) u92 92),(R u126 Z2371 126),Z3925⟩,⟨Z762,Z1614,(R (R Z2694 u114 114) u120 120),Z4008⟩⟩,⟨⟨⟨Z160,Z4135,Z160,Z160⟩,Z961,(R u101 Z1938 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z444,(R u71 Z1171 71),Z2256,Z3661⟩,⟨Z635,(R (R Z1496 u89 89) u125 125),Z2406,Z3948⟩,⟨Z782,(R u50 Z1724 50),(R u56 Z2757 56),Z4029⟩⟩,⟨⟨(R Z270 u5 5),(R Z1020 u92 92),(R u56 Z2023 56),Z3321⟩,⟨Z478,(R u56 Z1200 56),Z2274,Z3756⟩,⟨Z685,(R u126 Z1542 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3968⟩,⟨Z810,(R Z1814 u97 97),Z2824,Z4051⟩⟩,⟨⟨(R u71 Z330 71),(R Z1072 u69 69),Z2117,Z3384⟩,⟨Z529,(R u57 Z1253 57),Z2333,Z3904⟩,⟨(R u7 Z722 7),Z1580,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3988⟩,⟨(R u50 Z868 50),Z1867,(R u57 Z2922 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z918,(R u37 Z1909 37),(R u128 (R u126 Z3199 126) 128)⟩,⟨(R u71 Z369 71),(R u7 Z1139 7),Z2205,Z3524⟩,⟨(R Z597 u92 92),(R (R Z1392 u92 92) u123 123),(R u126 Z2375 126),Z3933⟩,⟨Z769,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2700,Z4014⟩⟩,⟨⟨⟨Z164,Z4142,Z164,Z164⟩,Z971,Z1957,(R (R Z3263 u123 123) u125 125)⟩,⟨Z451,Z1182,Z2260,Z3670⟩,⟨Z652,(R u126 Z1530 126),Z2420,Z3952⟩,⟨Z790,(R u50 Z1732 50),(R u50 Z2772 50),(R Z4035 u27 27)⟩⟩,⟨⟨Z293,Z1025,(R u56 Z2030 56),Z3325⟩,⟨(R (R Z487 u66 66) u73 73),Z1209,(R u37 Z2281 37),Z3854⟩,⟨Z691,(R u126 Z1546 126),(R u128 Z2480 128),Z3972⟩,⟨(R u1 Z819 1),Z1822,(R Z2855 u120 120),Z4056⟩⟩,⟨⟨Z334,(R (R Z1097 u30 30) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3390⟩,⟨Z546,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2344,Z3908⟩,⟨(R u71 Z736 71),Z1585,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3992⟩,⟨Z875,(R u37 Z1874 37),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
