import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (lf 2886000675) (lf 5704884293) (lf 15906726115)) (node (node (lf 918828891648401540) (lf 102264782405656) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289447) (lf 7584096337) (lf 974903)) (node (node (lf 954848893111279762) (lf 16644489270) (lf 954848893111279762) (lf 954848893111279762)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3260685)) (node (lf 720662262378037388) (lf 138001528610971) (lf 12986944727638820388896) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 2751766533) (lf 12101532535098593296452) (lf 139104127639725)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 14698569875) (lf 16980598971)) (node (node (lf 12282175639) (lf 13893107776) (lf 12282175639) (lf 12282175639)) (lf 12282388643) (lf 68725987057749) (lf 3375385)) (node (lf 10805829783) (lf 4362592315) (lf 15504007331) (lf 3162443))) (node (node (node (lf 1105927) (lf 10470088732) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 1794243) (lf 131407344877774)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 972894631594852500) (lf 8255168575)) (node (node (lf 119307817394327) (lf 1597552) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730989123407855654) (lf 123709890928797) (lf 3408169)) (node (lf 53328528777241) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3178845))) (node (node (node (lf 2751602697) (lf 14227767303) (lf 2751602697) (lf 2751602697)) (lf 1384489) (lf 13758931085) (lf 974899)) (node (node (lf 5704425491) (lf 14228488276) (lf 5704425491) (lf 5704425491)) (lf 16040583343) (lf 6510288921) (lf 141303889002688)) (node (node (lf 102815008776339) (lf 16913129596) (lf 102815008776339) (lf 102815008776339)) (lf 3825655833) (lf 15101321375) (lf 3359031)) (node (lf 88521223381137) (lf 106115624206496) (lf 62129454243881) (lf 3457381)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 5704884293) (lf 16846282987)) (node (node (lf 385055) (lf 10201194520) (lf 385055) (lf 385055)) (lf 8560081976655523119240) (lf 123159329751244) (lf 17181909224)) (node (node (lf 1237015) (lf 13087752250) (lf 1237015) (lf 1237015)) (lf 864788446912544912) (lf 14967070931) (lf 3260687)) (node (lf 990879889489035404) (lf 1126004372998078618) (lf 9445746397716005191888) (lf 3522881))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 12101532535098593296392) (lf 130307833036972)) (node (node (lf 3288604689) (lf 13892812828) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 46734814781461) (lf 2072701)) (node (node (lf 1253401) (lf 12885819456) (lf 1253401) (lf 1253401)) (lf 837769598262853778) (lf 68725987057693) (lf 3490073)) (node (lf 12819095707) (lf 34638576148511) (lf 7315677221) (lf 3342667))) (node (node (node (lf 581639) (lf 1409159) (lf 581639) (lf 581639)) (lf 96218610196643) (lf 1679437) (lf 62129856946225)) (node (node (lf 82814444134824463330082835) (lf 123156577386536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 14564253847) (lf 1720442135784570942)) (node (node (lf 972865490711134356) (lf 16913031292) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642841255) (lf 139103053717709) (lf 3522857)) (node (lf 53328528744465) (lf 860289795624386718) (lf 128108608413863) (lf 3277151))) (node (node (node (lf 92919001325701) (lf 15435874311) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663433) (lf 1695823) (lf 811091)) (node (node (lf 46730922074117) (lf 2031788) (lf 46730922074117) (lf 46730922074117)) (lf 62125695688745) (lf 16711950553) (lf 3227907)) (node (node (lf 1286173) (lf 16644735060) (lf 1286173) (lf 1286173)) (lf 4362543145) (lf 53332690051161) (lf 3506487)) (node (lf 123705863938193) (lf 1153027620231053472) (lf 860201) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (lf 11476983971) (lf 112163408068740) (lf 1941613)) (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 6107603027) (lf 2056315)) (node (node (lf 30238650327059) (lf 123157785346106) (lf 30238650327059) (lf 30238650327059)) (lf 483379) (lf 16846119067) (lf 3358995)) (node (lf 6375612447) (lf 532539) (lf 9445746396616225063072) (lf 3260743))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (lf 94569275629700) (lf 876621) (lf 7584211051)) (node (node (lf 9731940489) (lf 10469900316) (lf 9731940489) (lf 9731940489)) (lf 130304007577765) (lf 12544200349672429731908) (lf 141304224653533)) (node (node (lf 48929945329673) (lf 1695939) (lf 48929945329673) (lf 48929945329673)) (lf 3825508373) (lf 105181121531399715726917660) (lf 3277083)) (node (lf 14966841503) (lf 4228309039) (lf 1603340847951921220) (lf 3375445))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 127005338443943) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 14161191059) (lf 138549740404776) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 122060287918230) (lf 141304224751841)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 9298167940976811344076) (lf 3178801)) (node (lf 87046200935750735069642768) (lf 4362592289) (lf 1044962122311188646) (lf 3440993))) (node (node (node (lf 1206980094371930116) (lf 2031623) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 31339370061833) (lf 909391) (lf 2056419)) (node (node (lf 83418980732527781374738436) (lf 12214362166) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695639569) (lf 123709622493337) (lf 3293443)) (node (node (lf 88521223397525) (lf 16644833376) (lf 88521223397525) (lf 88521223397525)) (lf 1531963) (lf 53332690018337) (lf 3522875)) (node (lf 123708011454617) (lf 581699) (lf 15638249640) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 1035941177349128326) (lf 8389533805)) (node (node (lf 1433759) (lf 92369446043676) (lf 1433759) (lf 1433759)) (lf 102816082665643) (lf 14698586323) (lf 1007707)) (node (node (lf 100615582834835) (lf 138550948364346) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 68725987057755) (lf 3211543)) (node (lf 6375596055) (lf 1024065) (lf 811043) (lf 3424585))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 1794253) (lf 7584210991)) (node (node (lf 11879456905) (lf 100066832859176) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907596) (lf 12544200349672429617172) (lf 139105000063196)) (node (node (lf 84628054252196339615170568) (lf 15033983072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638441930791) (lf 139103053766869) (lf 3211559)) (node (lf 53328528793625) (lf 106115691405487) (lf 1603340847951675428) (lf 3490133))) (node (node (node (lf 1677795333) (lf 1105987) (lf 1677795333) (lf 1677795333)) (lf 127005875364007) (lf 14832771277) (lf 13577312604388730732592)) (node (node (lf 7748434236364146507923) (lf 1409091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226795) (lf 1777753) (lf 141304157634784)) (node (node (lf 87421711769747) (lf 1695856) (lf 87421711769747) (lf 87421711769747)) (lf 104465886920854) (lf 6510338139) (lf 3424565)) (node (lf 123705863954589) (lf 11806208975238511067168) (lf 7584161895) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 85772107743256) (lf 112711552868493) (lf 112711552868493)) (lf 89464347826477860678582280) (lf 1958095) (lf 1859763)) (node (node (lf 86321931657349) (lf 116560447045686) (lf 86321931657349) (lf 86321931657349)) (lf 97318524526761) (lf 1794139) (lf 3449251)) (node (node (lf 121506572230805) (lf 138553901154406) (lf 121506572230805) (lf 121506572230805)) (lf 105015911276715) (lf 12986944728738600517712) (lf 3326269)) (node (lf 8265006124671624773776) (lf 1630403) (lf 7315742819) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (lf 3422871587) (lf 630853) (lf 16846266603)) (node (node (lf 253969) (lf 105563317338136) (lf 253969) (lf 253969)) (lf 128104447402121) (lf 6510223377) (lf 7986798647)) (node (node (lf 954846693886673028) (lf 138550679928886) (lf 954846693886673028) (lf 954846693886673028)) (lf 106114751766673) (lf 14967087323) (lf 3162383)) (node (lf 990879889489084564) (lf 102816351084699) (lf 141302345490653) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 335909) (lf 12101460473105837752328) (lf 139104127393965)) (node (node (lf 2214731785) (lf 10469531676) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 1744981) (lf 16846250171)) (node (node (lf 12282159251) (lf 116561118134336) (lf 12282159251) (lf 12282159251)) (lf 12282388627) (lf 53332555767837) (lf 3408153)) (node (lf 12819112095) (lf 4362592311) (lf 15772442787) (lf 3195211))) (node (node (node (lf 73735) (lf 11274616839) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 1925315) (lf 131407344681134)) (node (node (lf 1204243) (lf 11274936360) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 990909030104334484) (lf 7986733119)) (node (node (lf 119307817394325) (lf 2031683) (lf 119307817394325) (lf 119307817394325)) (lf 93696104730989123407855638) (lf 139103322218701) (lf 3424553)) (node (lf 53328528777233) (lf 105015911309471) (lf 128108608643271) (lf 3277149))) (node (node (node (lf 2751668233) (lf 14228185172) (lf 2751668233) (lf 2751668233)) (lf 26940786663461) (lf 15906611405) (lf 1007715)) (node (node (lf 1946361877) (lf 15033794656) (lf 1946361877) (lf 1946361877)) (lf 8781505959783715651750) (lf 15101272277) (lf 3162371)) (node (node (lf 120409073868947) (lf 123159530176596) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 14967070879) (lf 3408183)) (node (lf 106113677893785) (lf 140750441922736) (lf 7047274537) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 5704818693) (lf 16040943787)) (node (node (lf 9961593105864873607174) (lf 13892780056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044928033423917192) (lf 114912791199888) (lf 17181909208)) (node (node (lf 17044108140563) (lf 12482895930) (lf 17044108140563) (lf 17044108140563)) (lf 864788446912512144) (lf 16846151899) (lf 3293455)) (node (lf 1302559) (lf 1126004372998013082) (lf 8302034753247350751392) (lf 3547567))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 12101532535098593280008) (lf 1135037413930401964)) (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (lf 130304007577771) (lf 51133264076869) (lf 1711436586065690716)) (node (node (lf 13745439023113) (lf 16644571200) (lf 13745439023113) (lf 13745439023113)) (lf 417829) (lf 68725718556749) (lf 3522841)) (node (lf 14966579355) (lf 4228341815) (lf 6644342821) (lf 3457357))) (node (node (node (lf 1122439) (lf 12214255623) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 5436448837) (lf 62129856913457)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 14161600663) (lf 1720442135784439870)) (node (node (lf 972861642219094152) (lf 14227767375) (lf 972861642219094152) (lf 972861642219094152)) (lf 105015642841239) (lf 121510330736797) (lf 3195179)) (node (lf 53330676293657) (lf 1581121) (lf 127008828350631) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 15436144742) (lf 92919001391241) (lf 92919001391241)) (lf 57727649128487) (lf 663631) (lf 811059)) (node (node (lf 5704458261) (lf 16912842876) (lf 5704458261) (lf 5704458261)) (lf 62126769446959) (lf 15101272217) (lf 3252619)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 4362543129) (lf 53332690051153) (lf 3522871)) (node (lf 123708011454621) (lf 140750441808032) (lf 7584161833) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (lf 15235080355) (lf 116561454579844) (lf 7584194667)) (node (node (lf 1695889) (lf 10201464856) (lf 1695889) (lf 1695889)) (lf 1342104577880973346) (lf 5704933395) (lf 1024123)) (node (node (lf 10256524826167014998022) (lf 126456320278586) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 417827) (lf 9224371956933029675162) (lf 3391763)) (node (lf 2080595991) (lf 483357) (lf 1859683) (lf 3342663))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 12175328519692063703106) (lf 62129856929839)) (node (node (lf 10805715085) (lf 16644276252) (lf 10805715085) (lf 10805715085)) (lf 130303739076749) (lf 12544200349672429731860) (lf 1153060609606910172)) (node (node (lf 31338296188937) (lf 14227767363) (lf 31338296188937) (lf 31338296188937)) (lf 303125) (lf 105181121517887267174711324) (lf 3522847)) (node (lf 1318945) (lf 4228309023) (lf 1603340847951921188) (lf 3391829))) (node (node (node (lf 1122313) (lf 12885426183) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 7315496973) (lf 13577312605488510992432)) (node (node (lf 10403111059) (lf 12215222326) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 118761350283414) (lf 141304224751809)) (node (node (lf 10404224882845128286226) (lf 15435874383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465887019174) (lf 8265136760400524181660) (lf 3309873)) (node (lf 87046201075363972919820304) (lf 35738356162593) (lf 1071984270166769830) (lf 3473761))) (node (node (node (lf 86321394720901) (lf 2031751) (lf 86321394720901) (lf 86321394720901)) (lf 57727649128457) (lf 1712335) (lf 2056403)) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446929) (lf 136903762026649) (lf 3326211)) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (lf 4228341803) (lf 53332689952801) (lf 3195197)) (node (lf 123708011454609) (lf 680003) (lf 16644907176) (lf 3359083)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 2751766563) (lf 4765294601) (lf 7584194637)) (node (node (lf 1695903) (lf 11544002588) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 14295916691) (lf 1007675)) (node (node (lf 10268893331) (lf 12885450816) (lf 10268893331) (lf 10268893331)) (lf 3691405331) (lf 53332555816989) (lf 3227927)) (node (lf 6375858207) (lf 1024029) (lf 7181492323) (lf 3457353))) (node (node (node (lf 13221666949) (lf 10200743943) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 1925325) (lf 7449960551)) (node (node (lf 14026940553) (lf 102265856147496) (lf 14026940553) (lf 14026940553)) (lf 1062944631225090188) (lf 121510330785941) (lf 140754468831452)) (node (node (lf 84628054252200188107210760) (lf 15435874371) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 34638441930775) (lf 121510733455517) (lf 3227943)) (node (lf 53330676293663) (lf 106115691405471) (lf 1892455) (lf 3539285))) (node (node (node (lf 2751537157) (lf 1597575) (lf 2751537157) (lf 2751537157)) (lf 6715398561535624495238) (lf 15906513101) (lf 1007735)) (node (node (lf 1220629) (lf 1597612) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 6510288981) (lf 141304157634752)) (node (node (lf 102815008792731) (lf 2031695) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 6510338079) (lf 3473717)) (node (lf 106113677910169) (lf 141300197744817) (lf 860263) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 92369177608216) (lf 95118293049477) (lf 95118293049477)) (lf 89464347826477860678565896) (lf 1712209) (lf 1728691)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 6376104027) (lf 3482023)) (node (node (lf 121506572230797) (lf 2031728) (lf 121506572230797) (lf 121506572230797)) (lf 105015911276699) (lf 12986944728738600517664) (lf 3277119)) (node (lf 8265006124671624741008) (lf 1728707) (lf 7449960547) (lf 3285391))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (lf 6644097059) (lf 696389) (lf 15906726059)) (node (node (lf 385041) (lf 10201096216) (lf 385041) (lf 385041)) (lf 792726454291169416) (lf 7583965201) (lf 141303956185305)) (node (node (lf 954848892909928580) (lf 105565599039546) (lf 954848892909928580) (lf 954848892909928580)) (lf 106114751733905) (lf 14832853203) (lf 3211535)) (node (lf 990879889489084556) (lf 855786745484361882) (lf 141302345490593) (lf 3473729))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 2751766533) (lf 12101532530699875680264) (lf 138554371817676)) (node (node (lf 3288473609) (lf 13087506460) (lf 3288473609) (lf 3288473609)) (lf 1053944579064422562) (lf 51132995625029) (lf 16846119099)) (node (node (lf 12282224791) (lf 123158187999296) (lf 12282224791) (lf 12282224791)) (lf 12550824099) (lf 68725987057741) (lf 3424537)) (node (lf 14966595743) (lf 4362592303) (lf 1053968771877191842) (lf 3244363))) (node (node (node (lf 188423) (lf 11275395112) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 1925339) (lf 131407076245678)) (node (node (lf 1543675923) (lf 13892911144) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 990910679573102740) (lf 7449862207)) (node (node (lf 720660063086346376) (lf 2031811) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104703966975552176150) (lf 123709890863261) (lf 3457321)) (node (lf 53330676293661) (lf 864796144299262110) (lf 128108608643239) (lf 3342685))) (node (node (node (lf 84122371432581) (lf 15033171975) (lf 84122371432581) (lf 84122371432581)) (lf 57727112241189) (lf 14832738445) (lf 1007699)) (node (node (lf 46731190542357) (lf 15436447846) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 16711885013) (lf 3187075)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 1008928926708908190) (lf 3424567)) (node (lf 123705863938201) (lf 140750441922720) (lf 925801) (lf 3539301)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 12013838499) (lf 117111747289221) (lf 15772442795)) (node (node (lf 1187975) (lf 116558433779736) (lf 1187975) (lf 1187975)) (lf 1044931881915957384) (lf 123159329751184) (lf 16712007896)) (node (node (lf 30238247673875) (lf 13893058618) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 14967070875) (lf 3326223)) (node (lf 2214846487) (lf 1126002723126591642) (lf 9445746397716005191840) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (lf 94569275629730) (lf 647245) (lf 138554371571884)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (lf 130303739125925) (lf 48933972254741) (lf 141304224768237)) (node (node (lf 31338296188949) (lf 138551351017536) (lf 31338296188949) (lf 31338296188949)) (lf 466981) (lf 68725718556701) (lf 3195163)) (node (lf 12819095703) (lf 4228341807) (lf 7046996005) (lf 3227987))) (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 6241787981) (lf 62129856716849)) (node (node (lf 10403094675) (lf 11275206696) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14966907031) (lf 1720442135247568958)) (node (node (lf 972865490711134344) (lf 14228774996) (lf 972865490711134344) (lf 972865490711134344)) (lf 100617327796375) (lf 139103053717661) (lf 3244331)) (node (lf 53330676293649) (lf 4362592313) (lf 1071984270166999238) (lf 3375457))) (node (node (node (lf 684626317392527492) (lf 917511) (lf 684626317392527492) (lf 684626317392527492)) (lf 26940786647049) (lf 647239) (lf 679987)) (node (node (lf 5704491029) (lf 102266795671606) (lf 5704491029) (lf 5704491029)) (lf 35737416572945) (lf 16711884953) (lf 3260675)) (node (node (lf 6241394717) (lf 126458870415456) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 53332690051105) (lf 3359035)) (node (lf 106113677861009) (lf 1597507) (lf 136904835915945) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3539315) (lf 1335431) (lf 1335431)) (lf 15235113123) (lf 1630279) (lf 68727060930667)) (node (node (lf 1302663) (lf 16644243480) (lf 1302663) (lf 1302663)) (lf 1342130966160039970) (lf 12470404363979179180050) (lf 8389615707)) (node (node (lf 10256632915856606773254) (lf 12483166266) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 417811) (lf 1810525) (lf 3490067)) (node (lf 6375596059) (lf 1024059) (lf 843875) (lf 3375433))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (lf 30239321546787) (lf 1695949) (lf 7584211047)) (node (node (lf 11879456909) (lf 138548935098396) (lf 11879456909) (lf 11879456909)) (lf 792728653582860428) (lf 12544182333624451366932) (lf 140754468946156)) (node (node (lf 84628054144109948558278664) (lf 14228676692) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1387139474911428628) (lf 139103322218715) (lf 3178785)) (node (lf 18144022470681) (lf 96111964126363120197550110) (lf 1603338648525766692) (lf 3424597))) (node (node (node (lf 1140924421) (lf 12886007872) (lf 1140924421) (lf 1140924421)) (lf 127005338427555) (lf 100344827939109294114897932) (lf 13577312605488510795824)) (node (node (lf 14161207443) (lf 12483657786) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 122060287819926) (lf 141304224555201)) (node (node (lf 10404368998033204142098) (lf 15436734566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465887019158) (lf 9298167940976811278492) (lf 3375413)) (node (lf 88521357631641) (lf 4362543153) (lf 1071983720075411622) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 16912449543) (lf 95117487743109) (lf 95117487743109)) (lf 89464347826477860678582308) (lf 1695943) (lf 2056371)) (node (node (lf 117108257235091) (lf 12214460470) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681310224) (lf 136904298930329) (lf 3350935)) (node (node (lf 121506840682651) (lf 15435956326) (lf 121506840682651) (lf 121506840682651)) (lf 4228341787) (lf 53332555800657) (lf 3244349)) (node (lf 7084274890716363292816) (lf 811075) (lf 1925227) (lf 3391851)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751766563) (lf 5436383241) (lf 68727060930637)) (node (node (lf 1695919) (lf 100066027552796) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 1794259) (lf 16980599019)) (node (node (lf 100615985504407) (lf 13087801408) (lf 100615985504407) (lf 100615985504407)) (lf 3959840787) (lf 68725718605909) (lf 3277079)) (node (lf 86441664369572614550798358) (lf 1423205656265441308) (lf 6913024035) (lf 3490121))) (node (node (node (lf 13221798021) (lf 10201653272) (lf 13221798021) (lf 13221798021)) (lf 30239724199971) (lf 1794255) (lf 7449960495)) (node (node (lf 11879587985) (lf 105564391079976) (lf 11879587985) (lf 11879587985)) (lf 1062946280693858444) (lf 990910679573217476) (lf 8255299679)) (node (node (lf 84628054252200188107194376) (lf 15436636262) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 34638307581975) (lf 139103053766813) (lf 3326247)) (node (lf 18143888220177) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 1695751) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 14832738501) (lf 974947)) (node (node (lf 1677893651) (lf 1409103) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 53332287332377) (lf 1157563659344150720)) (node (node (lf 102814874558611) (lf 2031823) (lf 102814874558611) (lf 102814874558611)) (lf 4362543159) (lf 12913153249393756454942) (lf 3506485)) (node (lf 123705863954585) (lf 141300197744801) (lf 7047274537) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 11543969816) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 6510223437) (lf 137454121795762)) (node (node (lf 117108257235077) (lf 126456051843126) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783081) (lf 6241869907) (lf 3514795)) (node (node (lf 88521223348365) (lf 16912449648) (lf 88521223348365) (lf 88521223348365)) (lf 105015911211163) (lf 12986944728738600452128) (lf 3350935)) (node (lf 1335331) (lf 1859779) (lf 109412288176133265261609002) (lf 3375473))))) (node (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (lf 87650737709102135901454371) (lf 565253) (lf 16040943843)) (node (node (lf 647185) (lf 13087473688) (lf 647185) (lf 647185)) (lf 1044931881915957412) (lf 62128917192721) (lf 140754200363224)) (node (node (lf 954848893111279748) (lf 12482797626) (lf 954848893111279748) (lf 954848893111279748)) (lf 797232803100295312) (lf 14832853147) (lf 3244303)) (node (lf 990878240020267148) (lf 1126004372998078634) (lf 141302345474257) (lf 3506497))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (lf 303109) (lf 12101532535097922191368) (lf 138554371817644)) (node (node (lf 5435957257) (lf 10469629980) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 51132995624981) (lf 1135045110511911098)) (node (node (lf 6715326495144419672198) (lf 126456722931776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824083) (lf 53332555702301) (lf 3473689)) (node (lf 10671579287) (lf 4362592287) (lf 7047241765) (lf 3260747))) (node (node (node (lf 319495) (lf 1409031) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 62129856946257)) (node (node (lf 1812127763) (lf 116559507521576) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 14564352199) (lf 1720442135784570974)) (node (node (lf 7969714099905612644488) (lf 16912449603) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407757334) (lf 139103322218653) (lf 3506473)) (node (lf 35736342700049) (lf 864796144030826654) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 92918464454789) (lf 15033491552) (lf 92918464454789) (lf 92918464454789)) (lf 31339370061863) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 1677893637) (lf 1409136) (lf 1677893637) (lf 1677893637)) (lf 35737416622121) (lf 14564368537) (lf 3195139)) (node (node (lf 981886983952621714) (lf 14227996756) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772715033) (lf 1843297) (lf 3473719)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 7584161833) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 15235063971) (lf 116561924366530) (lf 9224444023324234498218)) (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (lf 1044931881915941000) (lf 1728595) (lf 140754200363224)) (node (node (lf 30238650343447) (lf 116560715481146) (lf 30238650343447) (lf 30238650343447)) (lf 450611) (lf 14698569883) (lf 3457297)) (node (lf 4228128799) (lf 9224227823600260169882) (lf 9445746397716005126304) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (lf 92370051022980) (lf 630851) (lf 1957999)) (node (node (lf 82209907429036952849055752) (lf 126454307012636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125901) (lf 51132995510293) (lf 141304224768221)) (node (node (lf 31337759285257) (lf 1695811) (lf 31337759285257) (lf 31337759285257)) (lf 466965) (lf 105180088500219139439820828) (lf 3244315)) (node (lf 14966579351) (lf 4228341791) (lf 7315431461) (lf 3277139))) (node (node (node (lf 1368199) (lf 12482723847) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 6241755205) (lf 62129722499121)) (node (node (lf 12013707411) (lf 16644374568) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 122060287918278) (lf 1720439936224313406)) (node (node (lf 972865490711117960) (lf 15033172047) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642742935) (lf 139103053652125) (lf 3309867)) (node (lf 87045020344130017658339344) (lf 4362592305) (lf 1071984270166999206) (lf 3408225))) (node (node (node (lf 756683911430455428) (lf 1106032) (lf 756683911430455428) (lf 756683911430455428)) (lf 57727112224777) (lf 778319) (lf 13651140118577370775602)) (node (node (lf 5704425477) (lf 105565330604086) (lf 5704425477) (lf 5704425477)) (lf 62126769446953) (lf 136904298930389) (lf 3285391)) (node (node (lf 6241361941) (lf 15033303136) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 53332690018385) (lf 3440955)) (node (lf 123705863905425) (lf 565315) (lf 16644907238) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 12027736546106338197510) (lf 8389501035)) (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 1342130966965370923) (lf 1745107) (lf 1007723)) (node (node (lf 87421443301523) (lf 16644522042) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 53332555817045) (lf 3178773)) (node (lf 4228112407) (lf 532509) (lf 876643) (lf 3408201))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (lf 56627600613411) (lf 1679555) (lf 62129856897071)) (node (node (lf 10805715081) (lf 11544100904) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907620) (lf 12544200348022960848916) (lf 140754468946140)) (node (node (lf 84628054252200188107210772) (lf 15033172035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 123709890977949) (lf 3522851)) (node (lf 35736342749209) (lf 106115691405495) (lf 1603340847549022244) (lf 3473749))) (node (node (node (lf 22541666164741) (lf 1597447) (lf 22541666164741) (lf 22541666164741)) (lf 127005875298467) (lf 14027432133) (lf 13577312605488242360368)) (node (node (lf 14161240211) (lf 12886310976) (lf 14161240211) (lf 14161240211)) (lf 11745452199) (lf 122059885166742) (lf 141303956119745)) (node (node (lf 10404369013426501156891) (lf 917583) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 100617260679318) (lf 1826911) (lf 3391797)) (node (lf 106113677910173) (lf 4362477601) (lf 1908841) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 16912539772) (lf 95118293082253) (lf 95118293082253)) (lf 89464347826474012186542088) (lf 1827023) (lf 1859795)) (node (node (lf 117108525670547) (lf 13893025846) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795094032) (lf 1117015867454554264) (lf 3416479)) (node (node (lf 86322065875085) (lf 16644882534) (lf 86322065875085) (lf 86322065875085)) (lf 94905178124557991190806554) (lf 53332555735073) (lf 3277117)) (node (lf 8264866511433774596240) (lf 1614019) (lf 7449976939) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (lf 303139) (lf 5973254153) (lf 8389501005)) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 1728659) (lf 16980599003)) (node (node (lf 10671562903) (lf 12885549120) (lf 10671562903) (lf 10671562903)) (lf 12550856883) (lf 53332555767885) (lf 3326231)) (node (lf 10805829787) (lf 1564735) (lf 15772475619) (lf 3539273))) (node (node (node (lf 7231862348606289805445) (lf 10469212167) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540137507) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 14027202705) (lf 11274838056) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 990910679573217428) (lf 8255299647)) (node (node (lf 88520954929289) (lf 917571) (lf 88520954929289) (lf 88520954929289)) (lf 93694038668630720082395158) (lf 139103322218709) (lf 3375401)) (node (lf 35736342732825) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3391835))) (node (node (node (lf 1677860873) (lf 1695879) (lf 1677860873) (lf 1677860873)) (lf 8486322024707295297670) (lf 15906480325) (lf 974931)) (node (node (lf 46730922074131) (lf 1695916) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 5973385241) (lf 141304157438144)) (node (node (lf 120409073885339) (lf 16912449615) (lf 120409073885339) (lf 120409073885339)) (lf 3825655849) (lf 15101321435) (lf 3522869)) (node (lf 123708011454623) (lf 141300197630113) (lf 7584161895) (lf 3424613))) (node (node (node (lf 918820095555379332) (lf 100065759117336) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121824393) (lf 62128917192781) (lf 974951)) (node (node (lf 117108525670533) (lf 12214730806) (lf 117108525670533) (lf 117108525670533)) (lf 106114751766697) (lf 6376087579) (lf 3547567)) (node (node (lf 121506840682637) (lf 16913465468) (lf 121506840682637) (lf 121506840682637)) (lf 138001528610987) (lf 12986944728738332016672) (lf 3375425)) (node (lf 2617548835) (lf 1613893) (lf 16040960235) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60259dc0f3022e052259cc3350e8a09d259bc07b04560aea254c669095216d259ac11b09a12cce23c84750ba5287e1aa8353023a287a598c24f06a52cbe0d6809e8a0b141428184ce965b0efc1de809e96570c144ff4b2980d60302593c4450aa12c962408658964704242684b2190a2027a58fc1090aae134258ec22905360ad258dc29b042d2c660ae8182962f1a4c3654b1580ee07840c44b1385820d02588c2c10ca529ae33983fb0d6e1ad42828a6a961f134c26a849d0ac92c3617f83e2961713a42684b0989ca1342583c54d160b125c26147a98f5210ca581c2231603179c13d4aff8c221ae257ec30f06892bee2a684be95f314e42894af7890610a2502c35706aa0b745024af58d4608c2579c0eb02792bc6018806c95df014c10c828495db282c2d84aeb8a4212ca574c66509652b9e087810d13312b961118ae3861e0cd2570c23306ad2ab62028aac94030cd433684b28e8b28043a24adf8dae2b76274868a95b708cc13c4ad987c22b5e18182fb013d2b5617a898b9316022a569c7e10b61284e35587e194261f82392c72510321f44568c4e115792a4e2708a928e57206439246ff8dfe1caa382c70501152b3e4c68796959b16542de41ab8356059a565c07d05751bee37d87449593188c5404ac784a60d4a562c6d30d112b0e0e080e50a461604259864f0cd216ca3a1c8190e85266e13d83d913361d0a560c481039610ac1ec8abf93361e6255ec4810b012aee28a84b89573048c1ab47a58f4a10ca55bc091078927e64fc8a9c956b072c177836f00c609ec559c13d13671d1440287268f6726cc3d94ab18b722abe3ee8740955b16542d84a878d3a19c42e68a870ba12aae09084d2955310142f285b8954f014c13d4aa589ba072c09b4a7f81a629fa551c4ed0d192a86076852315392a7e2da866909692a7626d8a9b880a12e254cc39f06a52a5e276868a952707045494a9589be2a4e031813c952313d43454a8f8da61aea546c2ff05792a2e09083549513086419a4a8785be190a542c0eb096904fe09f82849507092c1a947a78f861bbe21986ef0f4d2a0603e82bc94ff069c0b347298fae1ca253ec657084218bc20a85d494f70a7c15d49ad83ba26b253cc5eb090210a253bc12106ad29d6341823b068129ce2eb85b10b72165411188e50bda22da538c5dd047609d2537c387070a1a940d3816494db08ec2f1827694cb14e45324231863e0edc1c4422d845a003c1184a6b88c618142234a69819a299e28381648e2f1c243fd877a8dc702f404f40f1801203c4371881b0e2d299624c84c2905b157c24e84ce8f4320b441787548c13182433e46e58dca1e842194a638b2a16ca530c81d0dcd297e17984870cb1260e34083a30c6a17844c14a5d814a028c1ec45fb8bee17ec2d84a5b835614342b24a59884e029c2104a578cda12d252ac23304a625dc367c5950cfe16fa366c6cf0cb61b32529c6610cce1b2a528c1e303ca2492527c2df05aa0a32526c8250f6b20643da4a4b85fe28d2524c68107560d0a523c2f90509291651c809f1487056c1e1838894730a6451c4a4185fa0f8451fc2dd051928f631a865094771e8c2194a3987820e1a51bc6a10db128d6114828494670a6c1c64a3181f628be2a68497097d28b618f83c306a928361dc8a0c9457067c50bc389071a068c50b4a2985f2027a513c39111a928964e5881e94470a34104828e93d314842c047e793d21f9a510c3b706a9287e127809e943b26c425a4a1b8732225a50cc39911d5285e16c809e8b1318d42df41f58b1216440d281f4942b117c22e86b28f231fec3c84a13900a209a508c24b06420d5a507c75f0669265619a89950b6928361dd809e94171f8440287b69413093c1de8358940f0b4c502c1a3013d280e17e824f0519280637d875a93ff0bf404f49fd8ffe1f7641187dc8def1f7437b878107b127ee2ca89268e5b207439649f98b0227564ea87b293ef239c17f89288e9720743a54935926a00724fac6d30d1d27ce431894d013d1f7e40c87de92132424428801c93e31b1c4f7c9cb0f9927b64ce873e93d7139434549e9905e1ff24f3c3ab0d95279609b87618ec220bc39049e3811610cc382881d0f452786222855493bf150425f49dd8d42153435b49db8a7e12fa4ecc7870fab1f5c3ea49d789e61a32410c82113ab208c3e749d3892e134a4e8c9a70ffd273e36389cd93961ff23f5c8190fd51dae37f876a939720bc41649c986de0f624e3c7eb103220ca4e2c6a10cf9270e0d380d3024d270631a8652937f153435c49bd90661d9640c87649377139434649b9893219f24dbc6110d691d7e37f875e936b125c26747578eae26ce411872293631bf43ae49af84320a3a4d6c1ef013d202e405866e8f2701dc15e470d8f261bd604586f50e1926ae108825e9323264425947b98df2209237ec6fd0f7126a615e82b904160a924d3c82310412696279868a93471f6c4d0c82f0fcd267e3bf899d905e1d824cdc8190f052666004808b0dce207438246eb80121ba637586e8932f16cc4cac75b132720143f047898dfe1e224c8c781131f208c3d94759801210cc37488170f491be637c8758931b208c3ab498b8e06206c3a8498983d2076404f4987921e261620284b08887110c00e498384760d8c2df866b068118de12086370b7d260623f85270b01) (ReplayFast.packedGroup 6 0x16025e9c681047218e41a08bd1937a1b22183c33711061b4c5d68306979f21f45d6c88b17592eee5dd8391122d2eee5dd839112312f36274868697772e341c8890f11022eec5e5ca27175324345d44bc980c60bbc2f58ac0978f1e6c3934ba997822ea25ddc6d1122224540e583a317752eb65e08bac978b11fc4f14b6b8bd22daa5e1c1cb17770bbc5dd400980121d3c14a4bc18d6e1aec34e869f0c4600425dfc01900361efa5dec01900360fe25ddc3d90f061e1c3958bb98f321f5426e80630bd6120454a8bb788562ed625785809767184432c4bb18d6e1aec34e869f0c462e625d7c3ab0d020c5c1b38a49172a0d025d6c6b70d761a7434f86231757006c00c880297531adc35d869d0d3e188c5d3c01b003224225d2c06314f12e8e00d80190fad2e8620a8b9f80c6138453c4b9d8d6e1aec34e869f0c46212600d8848972b08e45ca4b9b920a0c1c48c46e989d225ca27fc4ff0dd12e6600d80190ff52e5e36986d112492e5611a8ae69727184435d4b918cb21d0c400470d88da1c3420b4b8f8c2216ca5c6c36306ca21ea183c6d307ca0fac16983c9011e0c1a5c5c68106812e2646188bf13312e1e03b82b4970b19cc25f4b83843e2e0649b894f10ca26621a8c30105f20d425bcc3b707c22b5c08e8b7896ff0bfc1f04b7d807a189415e4b7b85361e8c00d4b4f864e2d3c00c4af9931a1d8a55ac6a50a2528ee1938325088128ae0af86a5046126ae18983150dd525264a28b5505721184261494588c6117c261494182b60f0c1c2493d85f60c0c49a49398c32233208bc3270936045c0b080d8926b283404f815b0709216e42d8931864a0e3248ec673098123ce273814e91b719ec26148c184462262452c30f0685221e187834090b71a94220816310b30c9c1c6416382c6110242bc94d05360a7c00888498032204a420c67b064a20be1fb84c290470a6414d87bd013d207601b807e9037248414f801112420a6c14f881980321fca40bc4e11569205604a8a2a803b21bc00e480d90ce2032402c8771009200e41e88028ff721cc3fd47f5909a1fd23f9c8550fe5204e43189348fdb21ac3f647d790821f5a3e5c8450f951efe42487be8efb1a7c57c444790be111a020c0410ef90fe602883f887db21641f6481185c22dea407c04f1355106623a84188f7b217c3de441788da0fc420b444790b6111a00dc01b088d0046008844680330064223401d92820072406c939003920164a4801c9007221c00e47fb928a00723fac8f300391fce48e801c8fdb24f400e47d7914a00723e5c8c100391efe46d801c8f7b24c400e477d90ae0072220c44100390fe61fc801c87db0fb400e43fb87f6007221bc43700390fde1fb801c87fb0ff400e46f38efa1bca3bcc77d0ef11cf63be873c8e3f1df438f408b8f96022a004c7cb00111bb63fd86ec8e031fec3804495902e125239dc8170e751c6e40b871a8f1f205c3c7478b903a28ea373c81d0dcd1dce40e87728e07206c38142078f16081a0cec78b03391d263c587488e672064399479990321e6238ac8230e291c4e41187128e23208c388470790461c1a385c7d70e151e763eb879c88ab201422a40af900a02ba3d7c80510051eb640287ec8f3720143cd45fd905e17f2280c82f0a01032641780c88cdf204433747ab902619ba39bc8150cdd1cce407866e8e2b203433745fd8fe617f2389c7f50bf914063de85008e231efc28044958f5a1252387c7af092911563d58454840f1cdc103419d8e660672064c71101911c2e38a80c88e0f1c4c06440af8e1e02ba045c70b01151c0e381808a8de31c1c04540098de20022376c6ed00111bce379800896f717fc3214ac389ba2b0a553c32f154d2ad62f58ab495cf01145734a45863e2912219c471086528ae04d8a2a96f30c7c1aa46378d0618da59dc1d516752be624c8af894f7188453d4a39863e28e2524c3171491091e02382468487011c1214245808e091224ac3f3092918fe238863e8abb11bc2ae44178092105a08ac0450229044e022811295e3012c578406f809601ba036c04b00d9122e239848a891b11cc246448988e61222093c04d024d26ae16b89aa84bb013c12e425b809e096a12fc04f04bd159623b8564881f0fdc207441187ee1042209c3f70825190623c86408c8711e4321464588f219122d2c3fd0b4910661fc841894d305e45344a5b88ee296a4e1c04d13852dde31a8b758b2a16fa5b9c71d07170e2c0454b71822629860048a610e312dbe364865305d21b1c329819b05e21c2638483b48dcf1b9c0044b6d80ce0a125b5c405084d2da632886590c620bc44f14b67880a10823b8c78b0ee11db6417876c940f02f45034b6582460d525b1c5b316c319ac19a4b5f8602027a405c82f10152d7614d83868f471a8c1c3472f853a085a374c15500121ba43974433886618fc3d1881d0fed2d6e1be82b496b3155c2674b57824a0d52082c00f02092d56231846505712d4e09084d4954f036c1998aa7029d0d46590809f063e01340278350964324345904b51863e2d3e351829f070d2d36111887a96970e6c1ca889e96930bfc1f54b4789221d625a2c4a909611cd639a808a839f022c0e787358e06206c39a4b438122023c1e447178212014c0a347098e2e022a1c5c7fb0e110e161c5867507092d062318550967f0c3c53a4b3d80ee)) (q (ReplayFast.packedGroup 6 0x4f2635c62318d3256400d801100320072633c10906a931961d983b10e09318e10e85b298c31a643654bab91161a7434f8baa8387070c2c04bbb8cb22eec24387048f8731342598c530f8518ce37386eb0e0a18cc3d24c5f8a2e15ea62ec045008604ea62dc46b08e2195a62cc3fb07fa19f262bc46b08de15fa62ac47f0a3e15e2629c4b3089e12d23e1c6ef0f8614c2628c6e70e71313e1f983ef0969313624884fb0965140624885170ab21402530c49314c20452625c18f03221b2a0e9c73503a53126238846f0d8d311e1f983f51015308634d855b18412eee32c865308fe2eea622c69b075a310e31c86c8987330b42dc84090f15009601288d11872233a61dc8c5187530e645d8c43118a1aec35b869d0d3e22dc5e086231871310e36983911179310631785ce8e671ccc4194c3f8ab61c3261ec61b0f4930ee0088c39803600643e5481987422fca012c02510312fe65fc8656986f0e7c3644c35890227e2609c3911259206648c8897103225aa561c39f07c1206618880eb06da304a012c02510322b0c48b4c338cfe25da618c6350cfe1b1a561c265158625ea60dc39112552b0e4b4889512020e4449586d512e20c444ae8c1b0d3a1a7c3568ac308a5309e1c988b29587112426e80eb06da256c43889430446179c19a875d0eb61ca437e87d513262c2c54f8c29185a0ffc3d48c2705d22b0c4748be70dea22cc03e81b908ce11ec2bf4c2786da0cd43ae872916161d6c3d78755139619d459c8233184e04dc0848356985f15fc32686cc985b184c2cb85b29857042409b4c298922145c2594c2783721bd41648639184b195c2b986cc984718c43098652983725a444a84dd0d360c44075836d12b621c44a186b90c22088c2f383350eaa1d743ad89cb0e521bf44c98b0b153e16cc204865d0cd216542cb85990966145c3d4873d18360ba45f386f518430ebc3654c1b866a1d6c3d7865316720b2c123407980f226a25e7c47b08cd2f2e04c808f06152ec64e68652903320644878bb1175d2126008884897631b4c1c88922903300945e78bb11796206460d88e6983f16d43f287e30ebe1bf419a866d150930760dc8136983703ac1b68c1b120a0c44609c22318260cd260dc8ff10de256460cc3eb07ca0efc56b4819979e2f2c075836d1032088c60983350622235260bc39f17e53056084835a97bb24845ee4819976203ac1b68c150bae2062609c75d0eb61bf44c98c1290331aec40c86b71752188431186710d221a7c1888c01088e088c19a83eb07ca1d5417282fb06060e7c4e58b390c862cb457c823308ea17544aa4c15958a2062609c4df177d2e8e0088ba298230114021813897972ec41c88bca97631b4c5d88915072224a25d8c6d318222ec44824bfd97fa134a5d8c311172e1374075836d0446179c19a875d0eb61bf44c98bb098231b441c88c091221303e3d6875a981b156c08a4c0b874a0e9c3784c0981d6205e111881695670db45598b02980f16542ee85b2980b16d4601c7dd0f2d06fe0e581bf1159300647b801b002200643fa4bc386de2f0a5dcc63517712ffe3ee85b29773120432b88091002201c37f8bb897fb04945fdc565099d2fe63ea880697ef1374072852309652fd616e825c97e71a6c57c42df8b9a174416f8642979f2f3c4404beb81c203bc3ac4bcf97d62f3a5f8c4050b692fbe25886f317db145c28f87a897d71b4c1c8888297d31f743ff89c0977718c43c54b9987fe10542104af98cfe18d43644025977600944b58897123225fc5cc8af897bf1e644004ba7846609da54ac0eb06ce0cd43ad86fb00c629b40758367066a1d743ad87290f3a1bec1b384dd1616018c2f58a9504ee29e40dc82390e192be60758ba715f12efe2f48bb1880a2a7a5d3c3ab0d361a0418b836709d216342ab86cb10722e6e3af8bbe973325fc49686d715f325cc5ef897c804b2eec19b8025120a245c3698ba917350c1e0088ba6804b2eec18383ab004a0992229c01117310a5657c8334815f2574057426592ba23a4057cbc11761009644a896912561b544b8897b01d60c5c1b3869b17a61374340895b10e2250c5f4899d0eda272c52488870d961b2408682350ab218c414a805d05e207242438b0b04ca1c8c393898d015e0cd422980250eb10a562ac83670d02221c11a8a49021e043434d831707260552132c2f1090e2c2c3918727131a1ebc19a82650cb10556045838b0e9e1cc414a815506ed2fa60758367062e1d545df4be78ab2156c4f14b0b80ba072409e4b0180c62c02183cbbb060e0eac5854be380ae09da064c493021a0322585cbe317ce2c2c5d7c8e1173b25345e08b9c96172ebc4738baf0d361a0418b836717d21d544e586cb0aae267452481090eba1e7435b867309ae1344585841509b22e944714be981d62efe1118334977b00445df4baf81d61a6c3408367062e2a3c35b86110c42188c338869f04460cd43aa875b133a272c37d899314ea221c36586c9046611bc3178baf12ea25642ea8bc117792ebe1b385e70b720fbc2058baf00ba0bc413d4be797c62f9640c88d697c71b4c5cb892317be24a25f0c49309652f7e18b836701d6137403185eb0902088c2028acf866a2b3c2154bdd8036006400887f297b71b4c46b4bd98e921e7a40cc6b70d3e1aec311862112422f0400d881897af2f1c09e4bd58a3e) (ReplayFast.packedGroup 6 0x1082553c2ef0bae244436685570902344c40488010f121e644e483d9110206cc09084d5029a1054029842880b70bbc41c88350f121d7c3a487af13920f6444081b30376073468985d7109e241c48586390de2088c5818aa700b626ac19a4c619a02307c482868d0bae332448a89110d020e8c69485bb0bda22ec1778c6110721dac6994c6185de244424083a30d02213c483890b1a5a18e43188d370ece26743d7877f0cb20f6430d81bb039a2f9c63089e29a6f18c4177848107461a044278907121634dc365855b0ab234ec699cd330212229269dc4810d021e7c40486590c36310c69cc7a500c21e3c20b8a789a6f18c431c82ef07461a0442789071216199c35e86990686042469987d9101215fc32c81bb039a34d630d89e29a671e243af89c907b222040d9814901b62b92696c91109020e8c34086570d9a1b243fe88090ffe155c3338665133a1e244c7834307b204242b684d1092e261a694c915122618d460f8905074634043468cc91222214420c8d331a5a34a2699c6350d021fc43f5876b10662be436686670aae0d0c698c10909a934a648784810b2a18d41d186810bae213c483890b0c6e16fc119823b117610146908af90d9a199c33286970aae135408483430ec61d9c4ce898f0f361dfc4c3842b0a3e29745f34d21906220dc41a87dd0f3a1ebc2da842b0cae0864676c05305ca0a12664cd01183e241448a891109b21a346948cc911da33b448986351a42136c4878d2d8d02274c67381090aae1b34695c8390ed62292676c3071a02307c26c89051222138426d8881121e125c69684bf1a561abc676800d001e0ca4697c59f0cf934b607d8397113d34ae26084bf0a921042693c0fd098200c40a54cc99a02136434689111a4e347c27084db1992220448785c90242125c1ab84d106460c840d883f90aca03f429c84be9a5324441cf83a311da347c693c85108323322692c6990d8d348e3f588330d8d332626c84e109b62204664890e9a43214420c4d1f89b2138426d8881121e048466485c906b12f162438bc4935f26bc2da4d1d85ca195a2dbc6690b6d346e0718a92980f088c6034beb8a2e147c5f54d1989da220268bc4e5121d27e62f68688860f307c4828397144e227c4fc8621060d34561d1899f87b2267c45249d993b20f62689c4810bd6195a687c4811a1d2ea634f85390d6d0c1e4868ba90c460c1a688cba911a9343e26d85809a1b175c3444d0b866633ba4e4c1cb1391342651e87e70b79307e3698c1f152e2202655c48119562ab260fcac50bae1b4c6808911183e22ec2f68915122627ac2408595121e101466b889f13f2184467fc5b119571f7c4008a3c93f3243435d86b50a7a153c67f410781ca070429189f882030404006810693ff341c6558b2d03ae27fc1f14d0783ce0c141f54c1f8da61a2c272890f01d61b4c34584d9158a175c2028c1e945f13945174d058bae241c485891515ca088c240806309c21d743ad87290f3a1bec09c8b0b085609dc2038b94860f14f41834d0381d6307a680c6d115b933fe34e830699fb13bc3454cfb8da22f32109c21319f30a1c14580b900d933b6486853919d933de0e0813697731784177836f03962ee267ac9bd15f133ce13d89b302752f262708bc899e31e6c3e94cef86de0bbc5804ced8a920c1a675c7af0f0933a61ca890499cf13944da4ce5880a17a454e8a0b0b71337e16b8cde943b039c50e813d0e4626344c7833500522a12671c22706692876010802314392d761928b5c99c30c9c0ae838899bf08441514cdb861e0e8c1a14cd199a2336c36b8cdd872e24b2510c31f1441307e1b68223183e19ac3348a1d943a0cd266dcadd19a133664d08588983f088c60f4cd78a46070426e80e51869335619a8cd38eba1ca43ea8137163e15ea668c9730a460704072897d09ba30d2667c7ad0ecd333625e84bf199700ec208491d923a11745c24cc98242274a663c32106460fda18cc31906361b9a657c48109be018c30c8caf080a198c2d88c03085533163638cc3939a1942660c72b0fa132fe3d78658997b136c25c8c290802278a65dc4b50f6604e265cc9cd0cad27c64f88578996f2b7c4b64cb595be238a652c4dd0a4232943554cb38f361eda658c4dd090e07244f44caf89ba18642f38063080a32b261fc4810bd61aac412882710521e643d787d514f21964328857905d20bc431a8c3e995b148424086ab08561e644124cab965a0f92654c4dd15d5329e18b83ab14ea26f45f94ca5904a1ed425c4ca386061e4a650c4930969327e0c681990af50c7618e84930e29327616284329937165c2d843a9862e043c1d44c998f4a16643754c97907e228c4f14c438f16319462189e2992b168412b85ce98fb31f41f04c91862e3242649c3ab0d9132461d58376991f12442584c8d8372043c09d4c8b8c621b223d3c3e116ae2b5a297c7a70a5d3226295861d0d55321e0558658990b11ac2378578990711ac238865098c716646314c819822313c4f14c7f80be04f263ec793165931ee1a08b95068531e602b822504f531de13d81ff04f131d6123827887530ea41a14c39985a30e430d878a98e7186c30985af0f521bcc24980df096931c64b0801b002200644024c6f8aae1b2a424c94d10912eae34f869d111600445d54c6d8d3a1a7c5ee4ae182122b820dec05d037a))) (q (q (ReplayFast.packedGroup 6 0x18641118a628d4f261c48786a713d534ce0f381d7165a34ca4c3c05b1232245430c8d5309b2101427684e91102244407589870cca32924c3c4050bca18642518521130e1edc3da8993104a16c46acc6630d55355e1f181e7165935562028d029aa71a9c34546cf8bce1b3a6a8c3ff0985353e31c863113c535362cf86429a9712042ef8a3c9a9317b42e94d1f85c20f12353c6a7122932ce1cc89048d4f1a9c6a4890e939f1a4c4e74aa7996610aa4e7c619080a1794652812f19591a9e02d89191a8a241434986d712222144272868d0bae120435385ed1226106430c86350cfe26d451e8557139d1a9e6a289050dae2444272868d00b62a9c4408d1f1176018c45d849712321a4c428884f0be2186461f85150a5212f425f889f01fe03dc2088cc7121210e421d85a10d4e19f26a4c05b1232351448286d712221a4c553888100b6246469fc619080a03ac65249e98c32120455689e90faa1f8a553caa70dae35144824aa789da1a3409089111a3e016c48c890d109e0e644828d17122a1a4c69f85ed0b9222ec6a483590c3230fc1ee8aa690431aac41085789a9314542948521113e243c07d81e3098a053c0c48031016201ba6a3c5150a5212fc07d889e959b176433f863515992dde2ec8b769a3f347c6a2c05b073224626a1c5670dbd347e48286d71222350c44084d909b6243c24b81211a3e134469383bf0aca10e428184110979350e02d89190732241436b84e1122135062ab89b49a3f1364488890d10a2048468b868d1a3e106269fc4ed121a214456f84191a2d34f6190825706b534ce56b83e29a3312042bf49e593ca2292664c4d3099e06bc0658126860f0c1c3e84cb98d9a27346894c1f8ae6195a5fcc64d178a1a5c36443078e861cac09e833304f5016e02d8c1f120a0c1c1ae88ec860f340460f8905060e016c5fc8cc910a21064342890d1a2e048465c4d1789aa134c587867b03622d5a664c05b183e2414664868c97f3016c60f890517f233261b58d1899730dac4404bf980b6307c482868d0bda0da445d4bb9807610e4208464b8f9a1f644e587890d9a192c1ec405b80b6179448a4bb587b233ac32a424383961204179805f07b21e0c3c3872b0f321f5409e8bb50845080e26485d080b70c1c02d86851992340460f8905122a24441018243039634625dbc3a50c720bac65c86cc9583147c2008c550cdf275425842438902090a2cdc6971a65090e2bf87cd0fb21f444ce89cb0e921e64121862f0c6a244c2cd82330cde22ec17786cf844609d22cdc5d3082a166c210466f8466094c47686810746294c1a042438afe1f4c3d787d10f321f344e589a10d9a195c1d182e505de23b445d824300a610ac2cdc4051a2d090e146823304a61b3c489420380b6139448784051216241c4278d0112220c1c48a8cc900b613944878c1f120a13b444081cb0d0a2b045db84810ab2156c5fc8bb91176080c3cd89930f5e10ac32b805305ca0bac1478705043230e2101c67f0902072c427890712161e143e98835187a160437887050a3e1cec3c58d2d0d2e166c1cf83a311da080c2df89a10ffa3182101c7270466090c1ac8203021219bc25381369a7710842de89a10f292fe64858907109e2edc240855b17f21e143e985810a3e30f43868be708421e644008c618c26194261ec3a505d60f625fcc79b0f5e108432b82eb0e192ede240855b0c6a18e4318870d17ce147c200858119e21082560c48103960bcc02f8bb70cae1b142028ac0976f202440088070dfe1e643ea8bb702791b063c783d38c2630f202dcc1f120a016c6808911122a332434685d707a6244c2f688bb18c223b436082ef09020e7c5fc857f0fb21d241118b0104ea2204119812106b12fe660f890507a2016a553c05302991b0617783a5074e213c483890b0d821b1468987fd10121ffc40087490fba1e64553806116052a9e24087051a521d2c2cb86130bfa318c14943d3983e241402d83a5073e31844768d010d1a175c664891512222434428884f120e242c2dd86350cfe10641e9855719ce1354267890f0242049433d888106a62ee411988bb049e027c67f8595080a02845f385bf0c261fa43ee8c9a87a719fc31a8481074a0e9c2eb884f120e242c1e986c70d2e1a645538cff13c52a9e0e682f317f215fa1e9c837106a1f543d7857f07a6195a02dcd01183e241434685d7199224544888851109e241c485805b117617b448984190c6a19fc2ca8481154e0bcc1758cff1a5a20dc41a87d50f5a1ebc2df86510466184c6908be707fe10142bc890f0a2a34e624b84bc9a5b18d457c86cd0d2e2f9a67fc4810b2a186c2018cfe954f120431a86570ffa20243ff89cb0f12263c57c86cd07b219942ab856d19ce261a02dcc1f120a24541778c6111da340434685d71992244442789071216016c55386350c7218c42408d2d07b21e0c3c287870f321ebc3ea86590b0215fc30d84fb0ab634e46944d338d32278a696c90b183e2414680891103762454664868d18c223b402d8aa70c72213c0e681c5113e072c44081b30c6a120431882ef0bae241c69986590c362f9c1118a530e1a048469681491a6f1e7c06d8a0e9a67307c4828d01122206ec427890b039a1bc43c781c5113e072c44081b3122a12044008799082e34b62108429080a014c48780fb029d34a65f3870d0806) (ReplayFast.packedGroup 6 0x182630486428c17094c3058ab986462ae2305c5ed0d1a362c4fc82530c160a2c1468a4f04a635342e884c906ae0d64190831f07b60fe468f822b011e0c226c5c2530bda35242e784c90cf20d5a6c4c4050bca195c3ff898f0fba2a7a305c5ed0d1a094c599804b174613241ab83590cf20c842e783f910220b84017806700560a1c59686430612182c15d4ba38096094c2f68b331a92174433886790b420d5c1a98c59035a0b84033809e915322a45d14a878d761ae43428a869b0f19bc2bc4d858bda1a326c1c49709c614fc66646e3833e1b8a6c0c06309c204f26bfc48f0cca31bc2894d7d8d421a946384d7b85b20b7410b432980360ca26bac4a1019a144a194c0190022111c1948c589ae32ba43554d6984460c5406e83349ac712d433485b09ac316bc63984910969354e28d85590af532ce3d2870f0d2e202a658c4810af132662cb8c98987f0c1417e8b2d013e30de08e835882df048427389d282d705ac0b785809763146c5b0c5590af12d0e25e84bf07fe036c5b085b49483053c0d0814a90a3087c375484f844616e20acc1e702b11a9e02d891682b3075c04f408182b2060c0c08465010111ee05280a70cb10a560f183ea8493029c051857e81cb29d411d866b0b7d016e35388ed04920d8402d8919187e22ec42780e50bae17b423d8913122a32cc61f88bb049204a4353805b1232214436b89110902354c6b78521121d039635388ed01ca014c02d8919187e22ec1cc890511aa0c3c17f828d0466213c48a8a410dae24443408693049204a44288295133a0d146b7812b121e101465242958d4e23b4072805300b6246461f88bb0732241414a830f0432213c36b8249025221443aa833501d635c214ac05b123230fc45d8399120a0a541474a4180b6186448c490785ca0a32427cc3f1176213c4fc8912909f016c48c8c3f11760e6448280e500a624344288b4b11aa341c17f8d6907c60fac6bc81b303ae244404f82dd051a175c4f5891513d2243a30ac49709ca12fa072c05b123232cc61f88bb01ca0a5617f88d481cb21443538249025230fc45d80e51ae203944888d69186e092402d8919121a21444278907121614846ba89150d260a541f081b301d604f45a587230e56075c0f389a70fa2027c3558c891ac632c415f861517cd0a5635388ed0d0230fc45d824902522434428839f07ba2ec45a18a41013e06a46b982331ac20a3c10c830f01d60a544434d61849204a402d891900da00b40158181169529063538b43073e2ec41ee8c3f1176092409482dd148235841434d778bb232b26bacc3707c60fac0d1839f187e22ec12481290d4e0f2404882dd176235ce143828d1ac300bc0364bb18d4e23b4340805b12321a4c61f88bb0bae11ec6b08bb1122903966b48c3704921b5c6bc83e307d6227c1cf81b31ae6243c072813d0e461f742748d751ad935ce02d89190d261b5c61f88bb09de27e46b689130bae11ec65689149ad335a46b94d719ade243a61bc24900b624641728d71073224145a58d791222137402d89191ae20b941cc8905169635e44888521049203ac35388ed122a1a4c3408d770f621eec3da89cb0dfe209409e86ab0366192461b4d7785ca016c48c8399120a2d2c6bc89111aee35c26bcc6d703d60faa6bbc24901d6016c48c8521153930de61b83e09aeb30fc45d85d70bda11ec55689129ae3243c6b88d739222016c48c8adf196535be2728d6e9ae3159c2728c3f1176092409486a710a235be34685ed0832185a6b6c6d70d1d35ae3d787269a8b08e411a89989a0b06bc0934c3f9a8a2414124805b12322b7c4888c3f09ca243c48a8caf8bd632ba61fc24900c635144828adf122235a435388ed06ce016c48c884f0d1a175c48a8caf0c321a4c4878c3f092e145425f80db1a0935a627082489acf26744d083450b823596084841509a5358e26e85210af527be36589ef0af5185e24b84e519ce274c66481af097e140c2b2421d8c2e08743ac4bb197621b226a3c27913da0d1a18cc319068932b657c863517612f4634085d10b9a08cc3178bd1110d300e07d84c4944b289457c4a638bda2a8a124c88114c6092445d4b498b621636601842088f7016c23d8918849313b435388ed0d02016c48c8d45120a09243d889cb169623540f18b7f073e358a23dc619122909262768249121e1a34276805b1232175c2f68913122a18644f586d7122212046a38d5284931a9c47684ed0d02016c48c86930736227c0f182490a2a148448886d70b221a3c2c6847b0bae35842ab89150c323312124c24909b6244436b8a968493016c48c824912221b5c5a4424980b62464349839b113e078c2768405121a214454e80db0292053c08f811b00a601ac034809f12120bf41248d650bae245430c8cac9acb0a1c11488d49ac7016c48c86930d921a346b0c5ed122618d448a4d5f83c603ec0a44b4987322d2c48288d503c62d226aec98f0961356e341823b14da106c2e04a639102298c48884ed00b624643468d470bae098435388ed00b62464427890712160e6448289150be21a4c34084810c3216ec355881f104a209c41489cb0f321f7c3d787d50cb2194417282f105d218c46ad855b17ce1c34201842504da16e26adcb170afa0e7c0d983e09aa71a4c35589d11479351e290890f092e351a531c05b12322a5c36b8cb2930f)) (q (ReplayFast.packedGroup 6 0x1ebc3ea86510b0218c431c81c91a5104be3088a8e825b00942f281291b3212042708567025a1e6406ac4e5092e03545cc84bc825b179424084e10ace20044f589bb09ca125c30a80d50da612f420a88d107fe00ec21086190f2e19643ee82e514e5035627284970c2a2ff45dc84bc804b232c2f281291b322314422848109c2231c07589cf020e234444c8ac50da61a2c09787d1100203540968515150e1adc30886a10cb200941728d56825b1384096858081ab101420a8d9b099210841ab87970cea263c35b85151539016606a8ba31ade159c6f0883d00b213947068863809a217c0288095161d01662dd836b09c201644318d1d1ba2384c20c81c111c238ac58687cd073e0edc4e58e0a80b3011c2ef86350cfe1204270833701d62a64627859519fe101402c8a9d1a4212d469d8a3d0cae1994249846d0c260b043638bed17ce156c2b6871f00be04542158bc702692a662ef8635090213843db879b13261ebc32b82e50b2a1014577483d9bc2011c2ef86350cfe2e8c1b5848109c235bc2b38129107a246c48f832d0b2a24b4706892301d610146908d6105ca016451e861115321edc3cd899315df10ac57785b49533101454e84b50a2a199435c8af90cea2a6202cc7ff1002263c3ee879900b20cc26b0c0eb0cae36243ff8801044e087c4c78d61066137260268dc910a937865d18d6f1bc238b26e4ce0f1b9138be1ed8dea9c5b0dac71686350cfe013442a8359144236b41cf805b0fd71fac4198bf29c5b16ec20c85df0c6a19fc1b5848109c2159c1968e2d1b5a1fa43f78e0d0fba1e7449180591559378631a867f0f6226846d64ba381aa2e8c6b78253009e10641198de11c5b17941b5848109c2159c33f86351b5a1fa43f789a1131e1f743ce87d50ffa28f402c8e2b03823834709c96b129a384c4554e2b8902160468c85150aae339c4b58dd1175d01662ca85e501d610146278d3b08562a7c024846d00b137862f28d6f04a6013c119836b090213842b3891b10a6247c6f0867f0c6a36b470687e90fde248c4c787dd0f3a03ac2028aad08562a7c02cc0591c4f087c6b04de39bd2389268ec48112ca177c1964ba38902179419680d4949f01d415e434d8cf60d3426b4a039406093c17e8e27005e0a1a06ac0d51ade159c4358de11c1a25944aa886b090213844e7810712f2384c45740d58bca0dac6b785bb0bda094c4fc8b331b161a3406a8d1d0ba22e8c5278d4c9a3b18bc02884c906ae0d64190831f05c20fe468e8de300ce2cb268ec9bb090213840948923078a04bc04788011a3a35ca196c619147a1ffc1968e298fba370a713c09100da280a712cb2d16ae027a711c31f049e0f041a94e218faa160428a86b89c3f1a8435c4e1d8fc6386e3ea8d189c3312f425f803b01960ff2553caa7096132fe3088cbe9c2f153c35d4e1586a619ec2674e138da627fa708c39500b5383e1ed83589c1b26ec24b84e50bda10646facce717fa372e21c85030c2a332c25e4d6f9ade36ce1b089009b5707246a74d6f86c221340948e050ace36ac6b78dca9b5704a46d58db3158a273c6fe4db3890213847028db3025236ac2b385d70bda37d433f863506c221346b78dcb139e10140838dfd1a4222743698d071c0e0e7c5068e0b97e6016a704cbf31a43165441a8d210f5a377a703c3e307ca0bf40ac4e0586c20db445c49cf89c2273a360c6190d5504be20284810bca1e643da87df0856108409783f108da105c6b18c290d81380e29185809c03155c4f84dff893e048c26b4d8b9b161a32241c483039a16026f8c15d030d36ee241842a9b63100c203875886cb2484445836511ed06b61ab81ad06a520f66d8883c9b5736ac6dd8882825b1014099812d1be137f644b8361120537ee12f800f1bf301b45114df7934616f26fac36111f937ce20284811be32a9c54e4def80620a12198c5e5080a1ed43ef8d6306622aa26f6c4c1097e11742084db18026002c00a8db086130134027835685170a1c14583089bd70a1c017828c9bd30c040338de784560a3a541c3211505379603b81849bc70d241ed828c9bc30dac4934af5863e0edc1aa8353049e092c6ed82ff060a027c49a81a715ea0a8a6efc2331b59274630c85210ca6274435546558c2219526bbc6930c3235da4fec9fd0b653776029828e8ba718bc2e94ddb82b20f826ecc7dd1b79375e49486d312f9375636b89289ba70f8417181589ba3248c369896a9b9f0eac5f94dcd972e25ca6e5c36111f13726025804f0519371e1b589229b8b0edc1f14dc38c3236f26e0c68118ca1c146dfc55b0d9536f62ca85d90b6536ee1ae887e9b7319fc5bb4db786d624a26dac36b125936ce1b088f69b570dac6d588ee9b630dac3f94daf86c223fa6d6c5950bb216fa6d5c361110512de1f983ef096d36a60e5836f1b01276e0738059027915d627189da8ad315a42ba8cc49b4f209c3d7881f1396176431a8a3d0ade1b1a6d2c3211b47095c1ab4da180de05326cfc0fb0c2929ce2eb83ff082229cc2dc846108be086415e4d9d829200b40a64d9b8b9210626cccd97117a0dac43d4d9786d20db44414d959b2622f41ae88b89b270da41af88ee9b230c841fc4d8f911e258c6c6c8c91aab137c2f48d549a3f003400b822e85170a1c05c828a96bf0b4c5af4cdd8736337206ac32306a60b841ab80d51a9a) (q (ReplayFast.packedGroup 6 0xbbc4b74e65960212045c8491d892e2472731c29b002a003c51981851262152c00d4e6192e60e64492491d89ca247272fc4970cf935ee14d8015001e28cc192807d00ee006c50685a312621a8c0d48a45078e35ec17082b30c1d397600a800f14661a842a686b91cb7188c310801a9cb322f472bc39911a1394e1698e529cab39542ee85e712e9395646685d9119537761878ddd14e9394e49e83c69b6b12f40bc84c0923b247414d8015001e28cc6f68db5097a152c0bc8931003536d614d8325002a003c208845f08ba118456582b9041e281c0c283810cf9247614d8015001e28cc5ae8b7b070a1a8448e854b00fa056c07d84bd07fe117c56582b9043208a41728ad7126a0e64468889712fa17a46da8cef0e8226343ee8b42956318642dc49359252220c49688bd1b3217a430c8ab116010956104821104aa2e1c49a4e518d6a118c35b4e4f87562e2a593c43b164d278621d89e09c9b14e42a48c009467057c3528a3b1465389e0758ce31c4e0cd2725c0eb0965392606f8be09c8f0bc41748be68c8f1a642ac86c70c8e15e2722c6e70e72091a721c3b90709390616c82b49c7f057c0c24e3d80f60af271dc6cb059a1b1a71cc39511d938de3a4827a9ae3263c4d38d709c6b263c50049318d4624c2719c299056938c63528e2d82be0e223d1c6050f4538ae0f380730311386634f853d0d6d2cbe02583eb07ca0b4c05c8b2e966b127c59a4e1387161c7408a4e0f8dbe1a2a6cdc31f092e274c6738bfd009a296c35289b90a060e3c10a8d9a9c1706b41a9821705b20f126f9c6d719f91cd60c6823903a31cd40e84de3955e2aa26f0ca5314e92c6e19285a104522c6a3b0c13b0ec20d1a664c497136a33240d78ded001a049a2f1c35f04461654187868304760d143b187670fba1bec3d685e30b69303e2ee8c0e9bbb1dac3f24cdb8d02336a607c5950d0608ec5728c0f0b8131061198c409b57057c0c34da7836215926c5c15f15692fe62358bf898871a0462147c3989e1f0a121c4df0485356e33f8da68427003c1094b7d881a2df265ec4db1b552f261b78bc894c30fcc530462d8bda362a064c0df019115d624b85748c4f189c21d862c96df31245b74c439892310a5b4cc8316d112de25b8cbc8f8711bc3e1463388e218ca63dc36718f52a561878a9493d3177c4f445e38bc6356a109c20f04252df601b8b7c9b630fbc6d84d7f8cbe35fa6d5c5e51be5353e2388d4e978b11ac5e249e586c227926a2c0471a89039634180e4933f0d744cf4ac189b62b025f3c46f17cd366e33b8e18820f137c08349878bc2261a530c04514c1325e4538c969713210c5c44b7b864a2dea502c309140935a61b68d6895cb0d7c57240c986360322420c327108104b6180812c955b176c5564ce9873233a2280c6990a011c36024870c9afb31ac4734815811e20526b7cdd512dd35861b688ce98d718846354bbd91be2ef2229c95d08a5045e07a81169aaf013c6cd4d298d4635f240ec46110391066028841884bb084412e4d2390161f6a68ecd5d0f2d33fe5e3813a99870a7c1c64bb98c421ad25d1c2e51bb9295620382270b6928de0a4814b016e01ba48bc49712d117f60d885090ac904ce6b7802506da04cc467434d873625fa09ac3230ff504ce1b5892b026623a417f8134869717f43ed4135825212042f285570696094c55c84e112ba21cc2b3832d146e245c34d8311026a1fec1908a830b4208a4525839f165a0ef410b8053016202dc148829d0c86175420a84290f2a1db41bb8151072a0e4c15e83eb12fe22cc3588184826b094c19681250212179424084e112ba21cc115812d050a2cb404f8053006200b401583530cf219ec5dc85d5082a132421484c10f3e25a437f80eb1be615b409a434b92ba21cc20c85ef1bfe280c47482ff00b2092c1a68de30ff504ce2f28481069620d43d687af026625dc2f7863514aa195c47482e515df2ae402c413389c2179441b879d09021f5468c8133085610144b48429082a0ffc0e088b312ba21cc1b5892b0ace27fc36c8b0701ee1824539c0ff0ff518261298321150616841de84970c1217521a5ca730bca1204270895d10e60dac495856711d20bfc51b89170d360c44618897704a62bbc1cf8b2d06961b343178ab9025a1fec2d082291496175410b8053016202dc20a829108521e543cc876d0fa20ddc2bc839302a214540c288b295df159c51b89170d3630c44bb825305fe179424084e112ba21cc1a98a830cf219ec19187fb04560a140298067006200b40158aef0cbe049404f8ba30baa2ee616d82b497471054264842909821e5c4b4898f173303ac5b6c40509692bbe34d8c3112ee1204270895b10e2250c3638c210c5e175420a84c9085213043cb879912d2263c3e880eb18aa30a46d58d18946f0bfc4ae8873076e0c7c1f083e3034228dc11883871472034c14d809f0ff637a41a982530bdd2a661db831f06a529ce1b5892b14e623a2543ccc30d9929ce51089170d360cb4119825312ee19fc31a8d231b590cb617f895d10e62ae41ac8357165a0c843fd812d84562db202ccdeb050e08a43fd40259ade0db402c81291b3212042f280250b760cb42f88ac511a100960948d99117e210c4618025025a145441e89cf91a2211636989ea907b179424084e10d2618643558821104a209c414855b0f32) (ReplayFast.packedGroup 6 0x1bac3d4874d185a165c149834a96b312046c08d6b0ca124d64a58861126616ec41e491d81d6148426e86ab105620943af87b514011bde4b38c25119902fe6bd86db00de086405f87a10c221bdc1cc892311de1a4c55487e50fbe1d7c4128ae50d56036c28a852114a206223d0c325153229dc37bc399056331e449140bf8db6005414d8d7b00de0ae449e80bf0536086415c82e504521aa41928a770732248c2028934817f0a6c6bd82b9002a24f403780bf1cdd09d614d8d7b057200540078a331ca62dea0a1c515142502fe14d80151af60ae449e822917960b9436d800f1466083c10c806f1ca62d745bd86930d460b542e784130bae18641cc892315521f7c41288010d56196428a8bce80df1b6c00a800f14660a6c6bd80bf1cb625ac4bf897d05622c7415a88d104320824107806f1532240c1af85e70c2209d40f18d7907c225cc1cf8811028625e46ee8c068287175420a84051552136c240858c80df0c9414d814300de0e1c00a800f146602fc72d8d7b05620ad410c8b1d0db625ac30881b3073e2344496836912fa0bbc37b8aa882f31e241ec406f864a0a6c0a1838d070e06a400a800f146602fc72d8d7b05622c7415a8209043225fc36d896b0c2224740bc88d1125a0da44be8b5912060f1c3d0809101d601bc44b8aa909da1f6c0a38be9933a042466d4b599aaa29dc44b49c18bce2fa4603491d864a0a6c6bd82b1056a082410c8b1d002a003c51980bf1cb61b6c4b58611002e062406d810314ee1e86468897d1206122e57282478eb6264c5544143802a003c51980bf1cb624b414d8d7b05620ad458e88d1041225fc36d80170d2234a45aa845b0286062406d8103048e362427a858a848f0c942ab8a7712060e8c3408ae50f421b2a0a1cd7b0db600540078a33017e396c4bf829b05620ad46948b5502860e040ad81510d462c74468892d06d2082410c896b0c2205c412382759aaa225a123c1b312fa0bbc2f3894712be07f400a8b1503ca027c4b982bf05c618bc32086530b761ff440487ff0a021e243a487dd18720f6413a87390746091a0a1c00f002e06140c3810303ca050c70742b1801e0054519829b1af602fc72d8611064a24f4158848b11a228a40ad8385071a281c694856f88c60612245c92d05ca122c4be448d8cd619741a0448b8bce0a6c192822306d2122c2468275123a08cc3ef8217100216844e08978891b088c39f8741133a1f7460385b312f2164c32e82170466095c443890289170da4111829b064a0e7c5ae8671042e0e8c11989030d9e095c3a08dd912f1119e4d089cb159a30c420a8b5886171a8c32140bf8ade25fc6bd829b057608a44688015057224f449683690db625ac10483251aaa225c23380bf09161234185845903ca13d4169818916ba036c339869114ee240c34083a315ca1d544ce89cb19b6316e58f86ca88cf15bc6bd829b057608a44688015001e28cc36d896b1aaa225c20982b904120c946ae846700362dec49881a918b535762b78d7b05360aec11488d1002a003c51986db12d6355444b897f057224f46ae8b7b0a8a362636f8a9685ab0b543214d5d8ade35ec14d82bb0452234400a86db12d6355444b82b9127a082419282d30616023c62dca771ca515be14d80151af60ae449e82bb0452082436d83250d420e1c1c682d30352316c2b788bd12460f1c53b8c799aaa220a62dc29b1af60ae400a893d057608a419286a1070e0b4c1c681a904121b6c4b388cd078e29dc612cd55112515be35086b9053600546bd82b9127a1a8415d8229064a0e1c169838d03520e7c172820f0412086436d800f146607f428a85470a9e006c2fa860f0c5e0f1c33e848f14ee15bc43d88c71192136c24080eb1b1115be6cb8c250ade223426d8d13080a35743ff456f8bce27243bf87810f061e144e5898d131e1d0c3d786cd1ad209ec63c8c5b0ca6195c2ac80430c3615bc72589330eb130964b18d55111d2b66075889492931e0c4008c2507b1247613a85b30466164c10b47c981c21bca36dc91d1cba25fc14d8d7b15b20ae430880150db62c6c4a48e75123a0e7c4a1895b10e225ec2f3839912560edc50689010142079c349868106be0c3c5e98e630ec620c444388a50d961b240cc863107161bd43e48e710d5620ac412875f0fbe2b944278027018a3512738c19912b6250c27d87a90a4a1572731c98d134e2b9435580db0a2a062256cc29b123a005449e8e631cba24744bf49499cba24744bf801505362474738891d16ba00540078a33053619cc1c28b7b129205c456c8e629cf70e644774d7b802a003c519807d1af62dea58dc24d163539d648e88ce9ce70e6445e4a29802a2c741808a2896bf0ae415a8611043216ca56cc29b070a056c00a8ad88db70a6c36d8b5d002a003c5198b7b0ce6397448e897f16be2524738c93d1cc52d7e48e80151cba25fc14d838502b605c45af4e63873224aa5afc39915b224aa36dcd7b1cba0a6c48e8e7316be005414d8e5d123a24f436d4b5f9af600544ee8e751cc606a47388b5f163939c648e8e710446233a73cc223119939c648e8e709cef25ec30c897e9ce327747384e75802a0a6c6bd891d140e39ce15a82191ce30e7c4bf897b12ee38a63498af91c5220c2737c399125139b657288fc9aef23346bb88ca9cd7272c3498af89cd317c43464e679192))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac2a3858e84130c9419c86a10412084c21a843f12421b4c35a86b70c520a6c17f838d02ea0faa109c0150426065c46b42138da60c2a104c3390412084a10bc53d1b15084e350848d064a084c35c85150a9a153c10b845b0b460a8430782e1070d085e1e58325013602744a8894d094e092c53b888b039613740758c3484271a842468611042625544a882170a9a1ac44a686890bae32aa10bc6a1013a026c1e586b7042e129e1e38b5d11bd085e21a843f094e11d423b8325001e092c314829b042e19dc2678a770d0a33e2253c2290c51123636885470d6d0b8617086448427084c22d83250d42168c33e8611032e129a109c1970d420c94728854f0da21ae4308845f094e19f424684bd0d0a13cc10944a7892e123647285d911c22ab43ef880111c6122e2408a3c88b7065c350801b0a7a18a435c433992c2065c475430b9a0e283470342d5835a388c04f4275955217943ef8801179d08262d0824d0bda17442e783250d1a13b4263867d0d460c2c16a80911ae5065e05f80268223065c09b402780de0a6c13a8d7b004e250421d864108b6082451482e50d5239641cc8927022224a2104c29b1af609d419c839f064a0ad41048352867335ec14d8275128228a4013843b00de190422d833904320ad4111848a86730e6419c445b876e116a19cc9271c5224a213ac027087601bc36d8015053635ec13a893d163a0ae415a8b550c220864320845b073e28340f3818901b60ce438588fe86730ce472a835f15ca1d543ad899d13262cfc37b445b853635ec00a893d056a08246e943399caa231c46588b9119a1a4c33f85950c6a36f418787db0fca1f7c4d089cb10161d7c41285bf0d921aac19c84a715c509d6013806f002a0a6c6bd827508b6123450387a1045228a415d815b0add1e8603782751ce5123658e8e7288b709d403786a9053635ec1c2815b1452396213ac2751cde01ba13ac223053635ec0378275057218441cc82611caa249c4778dbd0b2a08ec3418cd90fb509d603782e508b6249c088c6191381009e00a800f14660a6c6bd801b16f6168c35180270572183c1698645004e0a6c00a800f1466006c498815b069609d2013cd7b053600540078a33003624c40ad8a2916f60e7c037845b091a009c45e893d02220ad446582191c51009e24685e70446123422d8015001e28cc5bd839f00de009c05f8e29124d009e2468015001e28cc3088d7b05362dec1cf806f0db624f408883b7004e2832385ce2911f9009e0f380a1004e36f437bc5b9080a2592013c7e50ebe1f6c73588fd1cda1a4c013448d88b600540078a33003618446bd829b1262056c5148b7b073e24a4466893d02220edc15a8e5512ea23fc10c85950b660d7c6ee448b85ca35da22dc39900dd0d1e2f3822508162ac219fc3470cc20cfa212c06309be09e44d98138817f1094111806f07321094088829b1af624a422d82e5017e0ad222dc29b02221094494806f0c320d2c36d8923163636542d08325017e085c1198de30d9d02fe1048111017d10960888b1b1ce601ba1a5c11100de1b6c58d82570f4239ca12ac25706a5044636d8d7b053600540078a33002e24f41a58111076e2de45bd810316aa0622088c29b002a2c6c49e825508b6122c212829b1af6005436d806f127a0ad412a86930ace0d2c10c82b90c221234088455d985a1bba088c1fd0bfe2404571830f12d2250c438895b0eaa1d743ad86f90bce1a044e586fb132620946448c2d15621aac252840b0a2a14740c28c390f5205443e386f30e160444621855d05e22c5c19e86ce8bff0d7c480448d8536005449e8d7904a9122e12a8015053624f42454425853635ec00a800f146601bc58d893d04aa1a4c1a580db03122d545bd8a0d0142116c212848b9af225ea22dcd79119d10961cf80271af22402013c30f06be179c06d81890a2a0ad410c82b90c221aac73188250ec61ffc41887df19062ac45af83ef004e19742468343018a1b2c0cc8d4484ab01bc349834b002a1b6c0078017053635ec49e8a3300de1aa437b818902062de406d8b1b0572184412a88ff12ce23343dc896e84ab0d2c00a86db001e005c14d8d7b127a0ad4519806f0d521bdc0c4810316f2036c0c283251636086415c861104aa16842ff845b07c20e7c50688110b9e0e0406085d7084a19f42478aeb13a2122c4644aeb91f230b42cb830f0d02348a4e8c5210d5620943da84db15d517fe1a580150db6003c00b829b1af624f415a8a3300de1aa437b818902062de458d82190572184412a85a100362dec2fa85ff073e2834212864d89120302212c0db00a6173c2ea85d7082a274421288c71192148465e442589162d64212448b92c6122c47d442590621e5c612864d14f2109426d83ef10c223e420186811c8e1b2a3dcc52115ca1ee43554c258ffe2c924e8c9d116b21ffc5e7c4810ca12d664d386ab0a42231c3ee8e631562101447c49d1919223ec7318681126b20c436446f796aa15421a5c015001e28cc14d893d163635ec36d825500de0dc40fe81b303d6078c0ac82bf07720b8c5ae8b7b0c5e1a4422486f71b1e0ad410c82b90c220d2c463887b026624721a5c2b504320ae4308834b1076223444285e70a422744355881f104a272c3ef8c2d16be391c32e86c686970db448e894b10c224cc2f389350a322d6407380dd0de6) (ReplayFast.packedGroup 6 0x4241cf813b07b2014c483417b863e0d5a04ec399072e0e444bf88b313ba1a9a04dc97713d62e644b24025804a257433f868112aa0d1447b4025804a2572036c5ed13ad00964ac82131242116c4b0821108ea10f404e809b08ee10d4673894d004a2d4c27683c70d161a3426a84cf0da2103c2eb85ed023619ec3398951080a255424084db0c6a348440c890d0126184446f8b5d07121ae43de816502f61e841158069007d009623a847719ce253422d8961042211e4012806d0c5a25541408d0112a10a064ac85df0c6a184424080938ca21ffc3ee8aac80db0094308888b08ea11dc673894d12b2084c490892f10ba11a447b8365074601b426c84e912a2072c240843f0c6a177c3288a87176a1ff4403855b05e60bac4e587d50dea34b42c0843117d901b623a84771499009622d896105021b444a8888b12b2084c490843f0b7618d42ef806d004a256422d89610da22544240888b08ea11dc673894d09ba072c46f809305ca195c2398807118a38822c7c31f070d024e23b84751bfe084422d89610da2339c21e80930b1e2ff434285cd1bf21ef22e6c21104560a3c01582bc8b1f116c4b08211087a10d43398391121a1ae42c786450aa501b64ac845b12c21b444a882110902222c10989210396027404988f706ca0e8c03688110d0a11cc1728dfb1ae511ce49883d880db084c1b288f70422116c4b0888b12421b444a881cb08ea027404d809308ee135c2678109024e1a14006801700da097c14682e51a2910fe4ac8481111611d423b8ce7129a137410989210396084423c8955068a35242f688f706ca08cc2e684050bca0e8c33b84d702120cfc3b087670ed2267402f879b0faa1dfc2108d19187a156c38642819116084456e8951050227e44aa428192b212042ef847508ee339c4a684dd0c6a084c490845b12c2084421a84051a4220644868d290d69084e22d8961042211d423b86d319ce2b7c54b894d158a254444584dd0bae084c1cf8b0d11bd084e109890d12b2116c4b086d3042227e44aa863508ea11dc6738adf129a254420284811c11084e109845b12c21b4c10889f905022bac21a8d2913da10fc19283270f7a18a417f8b0d04560a141bc802b0569084e22d89610da608444fc828115d610d469489ed0d6e14544ac843f08e611dc5998b8b0f7a2dec109854d12a225343458ac50c5213642eb8bcf05fe08ac247828509022a9e2028053154d2e2e599821108b6258421a8d290da627e40068b8b071a035c5e7c43f0b4a19f25c5c45b12c21b4c10889f905022bac21a8d2913da0274049843f05460ab41558285152e01b25bdcb3308b62584369821113f20a0457584351a5227b421e809d0136024c21f87bd02ca0e3415182ad05560fac142806915ba07da599c45b12c2084421a8d2913da256421e809b087e005c1048165071a0a6c3144aeb88b610d4694821112b210f404e809b04be203c00b8209064a05941c649ed8da61ad24d9c6d10d15250630d8be68503116c4b082110da62a641db8ac505020f8a462c45b12c21a841d0890c8387121c0e147c783c62dfa22dc95d073224843e3847508ee339c4a68693118a256430c845a918b08441cc892112b224bc42e847508d211dc4aa85ed13f21a3436b895119ce13b44a6888b1047148441e421184222312263c06d05090d1610888c504a617b459942118422257219cc07b030d0b8628a8afe84b708ec5bb421184c211d404e809b08ee11e44a08b7b11ee0b844b086d312420f1c4118955098e1a141c886a70d42096c1c3821117150b86170833912aa09845bd84c70446250434285d711ee0c3c1af8aeb0d0227b45e789b3068a014c0318763111626340f1814f184b036c5724bcf96f62504130833912aa131c342847508ee11e41198b8b8baa19dc26749ed88ea11dc698433996f623dc4ac869313da33d419c49ed984a1ff45e789590c6a0e7c49089ed17162544575895903c60f841728d12984b2dec47b823b0d060c3c1af847508ee26741a2810909aa13b44f6c9ed11152f3e5bd882311ed2e2e5c5894096f725045bd895117171b4436b82e112c12dee5a9888b06da11d423b8ce7129a03ac4a084dd16f624843698961072a14843538a2102122e2c6b8872300c604e25c5c94116f6248436989610c3225625bdcb53111611d423b8ce7129a03ac40b8958860f072c177836d0bd6018c1838d1896b309244f14b5388ea11dc2768b5295d710d421e843f11522bac1cd896095d710d421e843f115225043698397124129a64198948949b20442674a33880a18642588a29949a1aaa198c659066220024f6c47508ee339c6aa894c93a304e43ab8ae493670d144f6827684b711d404e84790cf20c9412d85d48423084412d481188ea026c23b8810928311d423b8ce7129a2a5c6aa888a926333ac32b485f8c361ea2411c3a312b20da4177843d087e10d42f08ca70c6a0e6419c83970d4e2584694876511521234419894912a1204626a849f024d1f1e56f89508f73153435d47a190be026c04980f901e629a4411838c8e17073437a46f784760cfa322c22b1c79190611580330579163e42f809b01261ef44118229056d15be18b8e4e898f11d404e84790b9a2ccc2d0825a894f088c1af827688b714845098aac86730d7c59f42e187322482150c35d061e0e8c5c542138daa)) (q (ReplayFast.packedGroup 6 0x12f43688574887f19fc06a843f119610644e9804d1c1910fe06a8615092e12f401d841108722ff40288cc7082a117c2f283ff0cba26ec2f685c3119219f42708481169224e44688a8f0d420b7e45e826b872222ea0a9c50b0cf9035606a897b004a035411184750946245c340890102a624ac1b6865d0cb6179c13584790c32036c07185b3072a22cc3ef86a711d228ac41283b7032e1aac5a8851508a601f46f887fb081a130a135c0d5044611d4251836d0cc210fc271897105be10b4071826b15250b7e33f847501aa10fc27189710902136413085f300c625fc2f382230946245c4bb836d0cba198433b85b50b660ffc30884c30d72036c338869d066a0b7c3ae84150f3a2e9233bc6610fca1f8c3af879d066a10ac06d83ff160910fe23a80d512fe179c11184a3122e0db433081430a2a10b429f80e312e20cd427081c119a5050e32e8661097a19dc25f40d588ea054c33f80d5028624a44ba8681087e23fa374c4e5092e19743308615097a19de06d83ff1329050e1b684750286035221fcdf313761d1431f41438cba196c11185e708f2186406d85b30286185206ac47502a603546eb89ea81ab054c23a80d5087e13946f98dcd0d1510fe49689250503125c27286d10a7e15d425e40d582521a0423a806309460db42b384e109021ba406a8617042610540718a93178e2e9206ac47502a619fc33b806309c203541b684810dd213944dd85670bca1a2c36982230e8a1a9c1c98947092e145424084e10ace128c32e8281086a2ff42fa8415174a1e7c3cb87990e921f743e88b010b6a15e417882e9080610fa3a2c4e515320edc2e48d9a8e230e4c35346e98bca198427286151a72036c1ff842b17361e7a06ac68102a611d424084e10ace17941b6866111de24b424b84e50446035428a854d1142038c0e08cd481ab198406a8d370c2919de33b89268d871a7434f84528cef21144bc447588ea11dc6aa86770d0f2b7c4b1467788ea11dc3408d5511f224cc4a5844d02a60db433f80630bd6120427082230cee25ac6e886870f3e1f643f28a79085630b420b840311c21e345ce86b38f1614545b0468784460db4330875f0e920cd458180e305ca22ac1f583e303ce075c1de89f28cef088c32e86190b660e543f286a70e922e9c54c463f872a1a9a23cc65d0cc2088c2f38619132e0cd223ac1531aaa248a218c49d1b15080e1018356885f26c419a42078bce16ca057c0af125507d64b880af91d21b5405785430a6a114c34e8bb882a70e64218815312fe25f4111868701b603ac14b4153886211e433f81f5040e054c4b686d1179a175c1b6865d0cc2088c19a875b132616cc308863f0d65081e06d80eb040d07d60a981f508ea34e421781f502a611d469c86768d0f0db433083350e8a33ba33bcd55072e0e44455848d0d421a9a0fac15308ea054c34081f51a0223ea0facd5503e918fe350856187221a9a0fac3ff02a60db432e81f50ac21b445e685d70aea259c177806304462c0c55785b48aeb360c22f86ba8ac3258c24b86150076203419085a10cfa1a84209c391122107d60a983cb025207d44b18615072e03dc45641f5893e048c26984d1064600343688561179a17242e1841308220d6c33e857508ae1a8407b8ab703e911e6218815307960984340867f12e225dc48084791aaa25a448b8575097a18fc1918123157213444e9835504b2172c2b089c5078918fe01d87fb0642168412b867d06a606b434e869f0d420f142298e0b05b20b4c22f8461057208b22e6c31f0d4d11e60a9897109c611de6aa89688863054c218843d08ee25c42a3845a88ef054c23ac4e909ca10ba21ec6e912fd10c6218843d072e22d42a084699aaa25aa21ec5430a6a14fc2a3843d08b70e5c459443d8da2018c21e82ef089b35544b3443d887a1a741cb88a8887b1a1c2eb836d0cba10f413d87410fba2e3c35a443d84c20e5c460443182a625cc1cb88ad0a9a10be6aa8962868b0e5c456415389c2054a140c4450a7210d2103c61512c9054e111820701b603ac071839902a60d14140897c8427240c47c854d1139054e677820701ba072c217815306da1d1c3a187290faa1e0c62b83d90d8615fc2438212840f0db43308206885f0db4330805701ce04f4135c7570669054e0a9847d04d510b64b488b30a9a25fa140c9670a9a22c2135c1cb05ce0bbc176815306da0e441e7826b0ab61984103842d06da1a0406d80eb01ba0d1428a85810fb21bfc62e86f101161c1438d874f022a0a04134813a84d710c41b6867f0cc210bc3e687d90fa2272c3af86ff0f321b3419a8c5d0c7e03743fc87f70f1e1d2c20b828104d209ac23e8428885f15ec226857e82a70bb417782e703960db43308399072e0e441e78153040f0cd43ae87291b51054e1b6867f0cba198406d80eb01ba0d1428a842f0bea10f421f857b0f9a1f644e586ff0d9a31740a9863f04d21fe43fb86eb0e96081a21fc5590ab62f9c64b88750a9a21820a9c67f0cbe196c62e813b17ce15ec3e687cf13961b3464e863f0e221fdc0c9872d02a510f64a188a3126628bc4a3442f885e10d64b588b50a9614ec638442f92ce0d962a685390a9222a21a2c97b0c2a259a14bc61512d50a0632e8661085e10c43738207852e081a109c3a7039631743408c0b0e360454031813a84231bfc3c4835706a6) (ReplayFast.packedGroup 6 0x943d34921804a3062008c025002100660128018921b00945e04907804a2d3a47bc02515ad0d46012835091bf009449e401b804a006a465c02516f123160128b2c91770094503488b804a287a42ec025140920660128b0e9023009453547f9804a26b23fbc025142d1ef60128a448ec30094506409f804a027a3abc02513111d1e3ab89788d67197c32d8521146519de73d89028cc30ba43864609844618642d945c39432235a2bac6a719d2304a234c39908d22342206c0ff081a13122afccdd116a0e6445044798d6e394435a848d0a6a22a4310889a85ab00945a88b4f0022316206ac54d06ca0a7c44d40af81d60dac552409b8d02026c480867f12ee03544678253015e25fc0a1c399072a1d8449540af8136050c057809b028606b61c886a70d420e5c47488b30a8e1ae4310862308a6157c21841438136050c4bd405980b223a20a1c02501361a04480867f12ee035446782531572050c4b884dd01d6197c32e866102660b5449581ad0cf20c843fd800b090210145cc85e5020e1eec3db88b30ebe1bfc3cd89930f5e0cd42e185b114fa08640d9861105ca31f447441ad804a03ac340809b120219fc4bb80d5119e094c32f866106120d5c0d68109165610145cc8cbb0f76014c3af8a8905090b5604d897102860f2c33b86e10a2a09920a1c6810136240433f897701aa233c1298969122e050c271853f097a00ec55c87fb0642168433e86a10d4e15d436a8c1a8287026c48b82d50d4e0e444958681120219fc4bb80d5119e050c4b4812908f1170e09984e112ee094c09b8109065a23a223cc25315720e4c47488b3065a0bfc26486090ff604b411580ff050a2bc458342d5804a026c34089010cfe25dc06a88cf04a62ae418f86a106120b5433e85a10ff60b7e09688e88287026c4b8867f0d0225a448b890112ee0354467825305be1a9c04d897b01360e4449580d5119e245c09985e5072625a4354842d097a050c01d84110432117c2308a8d11d100ee25e803b097d0b7e18f86a10cfa167c2d08211097a12fc01d87fb0822048c21c84d11b4e0d6a108c5390a92114a101c4bd097e2854665409b8d02026c108820312050846340809b05be139447c80eb09d223ec32f865b0e8d080e04d868105be13a447d84e511f219fc47e80d5117217b426c865f0cba2b1423c412f932616c204dc0d50cfe04bc4658203013625e2101c0250cfe0e641cd8395124e22bc353831f06122bd204dc67f025e0b7c274896d09ca259449d895309b2197c32e82030bae1a144ba809b09021edc3da84050f36264c3e884210b62105c308861b0c261e3435986ba8407009433f812f05be13a44b684e512ca03544658ac5124e25d41c886770d4e239428a8523063e1a8470f88af061218840138a450b4a37a433e849f18b104be16f84e90422094c2f6812f05be04a44fc862d0b861a9c1c88dc904051e861ca8dd68407094c55c86df1406353432185d10406132419083591c5e110a3b0ca990d4d0846012812f01aa23441cc839b072a22f444c88bb116e0c7c54c83b7061209640ac87a6825f0b7c354812f0bda1a241088dd70b9b170c2b0421185be04bc2f684e5158a136432f8661042203ac316862f0b861a9c1c8892502661794202848117321eec3db875f0f361ebc19a842b0cae08645d145c384a618b42f6831f1c46353410142118bda094c26c8dc712962184499892312c618b40e5862f0902179410887d91012346432b86510ab2156c17582f30c36160e30989e28423084421fc3910b9904be06a88c9119a035416f84e5118e136432f865d090210fc45e86d3158a175c5cc8405020e1edc44c89930b6218440978e170d6a14f434e8c3a887f035433b83910a2a170c45d42df81aa1a0433f82df11fa22e42f6843f1ada23bc67d8399120510fe340843f05be23e4075865f0cb623ec2c189030e8f148465487b5104a1aac30c88fe8b071a0421f82df11f223ec26e867f11fa035445c85ed0cbe19744fa847991fe23bc33b83910a2a1a9c350858285bf10fc33f865f0cba0b7c4b2847912ea26cc4bc86190ec235b42eb84df0e8d1d8633f87578732249a23cc67f05be11e44ba474f945232a223cc0250cfe0b7c4b68133087e259426e80eb0cbe1974346868b0bae10642028b991a2e1eec3db81090dfe264c55285b1124e1864369897885bf0b7c06a84788e8f2e642028aec85bf035416f843f1b0a2b7c46388bd0e9e1d1c2a3850a8e9f03546c282df15be39623a3c4df0cbe197436885e5173210143db8993172616c216fc0d5087e197c32d8d85118e232426e82df0a2a19dc45e868b0da628cc468467789ba197c72587b50fa2072c55e42df81aa3614464843f118e137432f865d0d1a175c5cc84050f6e264c2d886111272234454782df0b871a8426e865f0cba160e2f28b99080a1edc4c98aff0b6110fe21f867f12ea035421f84799b0a233221fc67f0d02035423a843f092e11e420c8ce713d6140c2c18bfc88f310fc06a8d8508f237cc2a088bd0a170e5c44c44799b0a10fc28a849701aa19fc46188bf1086232441e88d10a9a14e42a4889918761a742cf867d063e0e4c45d443f8cfe1a0406a843f08eb23f428588b8887f19fc21f8df308ea249c4f586d1073225e223ac43f1be6035423a84788a1717b44dd44798d1a17b472c4475892e))) (q (q (ReplayFast.packedGroup 6 0x1a044808121091a2484474448d90e607b4462848d0d65054e2c68153186512360f681db0282027c12c835888bb11742a840bf817e1a9a0a9c09b0b1a22540d686811202304c35381530daa0cb61ca897e82a7163404d889502a6139c4b484d912e216340d6897b0902026c44a86811202048432e84050bca12341ee85cb0fc616d411188e9119e094c19645cb8cbe1e7437e842b096a014c06d8144891b163404d88950d02240409081ad06aa0d6409a8253119e088c59687e30dfa123455085cb03c622ca2e5c5150a4622cc07c8189005605120a9c58d035a026c44a86811202048449786b3077e0f746ce813506ae172c12b87fb093e13440a985648d6721cc1aa8359026a09646ce860983da076c04f458d813616343048a97169d182604d89eb0d1613a4276888f111a182444b8521091a1edc4c989f910f62d34596460981361a2c27689eb111a101426c865f13f221ec5a68b2d0fc621f437e84b10a2a2eb22c6c1ad01361b5c2c68b4f16c228322c6c09b035a1b4c36b858d09da13944498609112d16360d6809b0da61634449897d0d0223fc6098e108c131acc447458d8dae1b4c04d858d072a016c304888f0d02304c47d46098dae1b4c04d858d072a016c34685ed0bae1d1460986810c11298e0a7865b898200c46f646098cb6298c45c861914261822609c12114411d1636b834b0e8a1ace359888c8b1b1a342f685d70136234444b89730d02088c240890316f204844b5892f165a136c20284150b193016276868e980700644014bfd8292053c08f806b013d084e3d78212942f226450b88b6979f07840a28bcd81f22f0607987fa974f12045a4458590e60d5c1ac8585026928d60968301146a1fea5d1c54d18052a8e12b85d083f302440fc46b389b61aca53bc0f90dd301940a7421385de344a0d6c1ad04261a044804213941a026c1a584ed1b0a084a246c65f080a136c25842138dd2084c340839912060e4402d83970d42123444e4a0d8cfe1a0447e46e98d0223ba109cd950d0222e4374868111f6197c2eb88ff04460e641778481072e240c10984db080a2cb43f187df0dfa20041c884b10cb2283402d46e981362a8c1a5421391f2084c3744a638a2a148429488f91b3e22721a5c68110fd06b604d81ad06962254495867f12ee094c090817b0ac116160348d9d029622ec01c82848697026c1a588830cfe298c493434b97460d2c141c4f51b0a0484346868b08322aac26a867b0b0a29dc141814c97470d2c2768b9b824224bc5c7c68d0b9b17b420c434b81362d3c2e6834a97170e4402d45d3814a2f9a1a5c09b1b0a2d3a0d6c34b1256174c0d68b32965b197459645d3869624ac2e98b33873225fa2e9c34b1256174c1a586e08ba725c433f8977119e0da404d88950cba25ec17782230bce2ccc26c84e70be625a424084050b6a1f943f187df0e921e7440086cf0842344c11984150ba52cce4bd85e7044625c404d8895024221cc32e809d072e0e444b488b311d21a9c35087bd011e206420a848116652cb62f48bf086972cb45c58b8f09ea2e6c33f8927024215d42af85c3069607940a48d9d173b03cc3f94b9b965a2e2c5c784f50aea157c2e1839903ca065c09081491b3a03cc4024b8b9a022cb65c58b2d171e15d433f831f0e8e13b40908a770d1e2e4e2e4892e971f026c50d4b8b965a1b7a50dca1b11052cb604d8b2d169e13b47344b2d965a13b4090868d125e01442e48a7706b205ec33d8a8d00b62bac26880f9072206c40a4814b11ae0f1445d802f005639025bdc4f316f31a34090849702de349c2e48a8d14ed2d9618487bc965b16ec04d865d10f6223c4418d9911262cb45a6839707220bbc1cf85e710f221f444086a1063e0c2424087bd01422d9444684db080a16d43ed87e50fc61f7c4e587890f3a25241ec84210c7206ec3864b6589ca2cba5b0c4ed16a7048420c892e969f19fc4484b3389b610146028420965f125c1854b2d91060e5c1cc839110f2225c43e88810d420c7c1c4806f16a233840af88030022188c2a78e1e965704d45b287fa94e703dc5394b0f8c42114a575caeb072e0e4444f490f92d60e544874b078026002c00a887707321fca57fc923073225aa484c39112112bd64918391121d2bb629e854f18012bae482839311412b7629e854f08a52b5e3118452929b25340278a98956f0ddc14882b4886b128c1b28434955f18445a44a938306061c0d080b303f52a361918d9095130e4c45a4a7d8032004400d880c94d7006400d80110fd9182632e8608881b152c2064a4d81fe130a09ac32102691d3e290874e948b013402884d2945f01340278358926324c44904a0b955a282c5034a2b940e258a514caad12d9287e35b86210a7a212250bc53d0c4230ea50ac0db14070ffc5014a0d8c22145470f4a0789be2e62502c54917b9080e29f82029407145426249ff892e332426949f5844622da4eec327101926b668284ce932f1e64210430b8a9a1ae401d84bd0c461042012c0250615065e0128196804f009401340bf804a02fa1a5c025069526560128b2e931300945954961804a396a4aec0251ca501be012806e8db7009436d4959804a376a371c0250dc525560128c3e92a300947034329804a0ca24a6c02515e924f60128e24927300944ff4931804a34ca497c0251a2d056601281588f4f) (ReplayFast.packedGroup 6 0x2cfa5acc3a316f22d625f7ca7b00212d661b183a305de17ac4ec8481196232e40dd81cd176e1f343e78631071626744c7871d19b612dc0708112964718d43b288330d9912a657d80bf11f2227425480bf09b6156c47a88f1109623fc17788078bce2efc20284810f2e1ffc21586570842018431c86350e1912a605f8d9309b612a235fc7dd131a1b2c529866317de0cd2254c0bf164619dc49786a111fe179c17783a5074e23d4478884b044612a428a851f0a2e1ae43088bbb10121ffc40387490fba1f545818c2d16b112a6111892f0d4223fc2f382ef073e33841d283a711ea23c442583d10f9a1f643e787d30ebe1d244c787dd0f5e280458188d3185a036c07080ef0952014c0cb84b10fea0ffc204807b007e306c1c2838702a20c342808bc51932195c35f871498371a8414f82ad15da1ae2591c677109a23d4478884b04460e44469805b032e1a8447f82ef0bce306c59185150d72188c3108c0102be0ce43fa8a3b01e633841c6818305b22a8a60dc7cd0fb21f3c4e587890fba1b2c36683d90d3218e40e68c3903761c12591ccb111fd2bee57d892a8ea708ec5ba408b815a022c5fc875305ed28361128a0c85db0c3433d8b230685054e2b6856b07b20bb413481528867147c2194afb9666233c57d84db12d12fbe25685b495f72bec5ce433981f20ce257dc96906ba0e8c57d4b4f81e62d3a4ecc2ef13b23462385c1bb0e150cfe0228047067d2e7605f8900973712045b4465f89ce197a5c9c6a118e1104601b84108cbf13b44b884ed0cbd2de6238895705de32e2109c3a3167e18d410987668cbf02fc32f88cf12560d8c480465f919e197c4954b5381f22e725a7c32716a5197e05f865f169d2d4e08d82d6969f24ac4b484d915f62cca23ec483193e1c34213842104d211f41ec859b0ae61b2a57dc0bf120221c44a1895b0252088c2f48405177e1d8c3e788a5110e08d457d875d0eb61bf44c98a9f0b6a12a407080ef0b2e2fba57dc87112860e4457286a701c203bc35086ed18e21c7428a8c9f02252a8e0d183c681e3057c0784a1f986a1a843118a1e825f1edc331812e951b01ec5c94a0d881616d2136c4050842109c2b9856b07b209b45a2445d80f606240c0803f0a0e1172502c99d13963782497c3a3074223b232fc3a312010b5e24f865e857f37b401e84c082970afc04f40bf829602fc16b8b9a878b175c14743c181f62bea0fcc0fd0ff505ee026804f012a025c517817b0789052e0fc814b124907e605f81f907821b7c4d243c1829607e445e82d71246088c49685210d262154429891f025217a426d8b4519d2157c2e18cdd0f9e20c418f8197193a155c090814909a203e407983fa83f302fc16b83c10296248c05f82d70d1a1aa43458dd7080a136c24081f88d6703ec55143c196f22a32082c017020907e62eb8121125e10546ab842106b20d5c0bd8795073e19ec02d89cb09a21a6c637414b85ae02fc5a9868d05ae0484359892f18be01446ab8d9d06b205ec0fc81a301f20f140a5802f078124be090892e817f02fc495485d941a12fc36ec5391409027636e809c817f2d3c4bb83971166217407c80f3017e1fea42ec85d18361a9a62fc121125e36941fc4a2d8946283451684be970b056c64b4b4f8b760b5c5a9485d85ae0c7c0a4c1210296052405b885c954715345c286b8951b048420c89d2945b0d944554a278ab2317a45dc67b151a2aaa417cd290fed0f0645d82d90782289c03d82b485af13b416b41f9834607e41e2443f81f220ba0eac43f03a920be079880c85af0b5c49541d583aa027a370c3fb105d10fe03581e102890b5e16b8b328613123c3328c6f09ad0b5e21f86e106120b5a484c6630d7a16fa184c121061203cc07c813506ae092c3fd430988320484184867b06460c8418f84d71212289c52d806900f605140c381d519110c26090830906aa0d5c5a78aa304960b740a2806900d62424516809e8dc31b84276892a926b1c5449a46e18dc232aa5fac31f02f62fd41aa4cab89da2cca370c6e109da233a654c8b309e622aa16bc39709da22ca12ec2d704b91b8621f84ed12ee0e4435386a112f61b8417789b71381327671d857b0af2312c05581ce87a30f442bd4c9783aa0602644c53d0ac92cf6009815d167a027a078c53d0305031606280f098fb188c70f4c798de2302c17383d898e31b8435b4c5d80f6204a5f5c0fb16592efe20287dd131e088c2da8b45177e165c2cc8bea968b10143ee898f168a2a7261fc1bb0af530d635086b498671ed460cc7d11579300e3188bec8703056c18f83090f7a027c1c0825906a52d3e0a08b4e96c303cc07c8804965b03cc07c8812887f0484276892b087e116c07980f9026a2d8221fc4ed12562ccc276892b087e2cb25d6c1e100ca01cc5c9c189007e153c2074b2d89da24ac0908b2d093e03641c886a702ba116a596c4ed02422cb45b0cda30ff52cb6276892b08b613b4474812100f62cb25a7c1e110b92cb65968189162a2172596cadd0d3a188437086b4817f23a41cb8391017e22ca551c49f0246036452d8dfe941b1a7469747458b422a8a359c12317262ae232fc15d01b1197609084e702de349c1fc45cb8a9212322c6c62305791236008801b18050b5607c806503c2051a0d6c44705a9054e38684288137163461981530136163444a8873035a)) (q (ReplayFast.packedGroup 6 0x9b42f18215124e0e3c6078a5b082a339a08bc4970c2a130429c854917ba1b6c2b987f3022e159459a4573807a00dc53d88d68ae309ac45e80bf0cbe054c6c98a3111de198406d80f501fa1fcc57584970bc6249c2b885728cc309ac45e865f02a6116c518866115d51bde4ce89cb18b62292330c6150a7215245ee80bf1b26125c47786db0cc2235a36dc5a304d9198626089290c96249c42e83270cc21fca22dc92b04d7116c19f826a881b1b6c33d86730932126c1fd8387081a0a7c008466f928e1a4c623450b8b76106222dc45b02a6197c518850a81ab1a8433d8499093606a406a829f0d72188c45441a9870e06a41c643c197461a842a686b908be0f0424c866f0c42111a359c45f0c5119be1e086b30db626f424c83fb0c4618840084571933a281458f86f688b702fc32f815304d6116c5188571072e2bac5188497113622bc2f1866f01ea03f43eb466f892e178c30a84c1145a0d9419387d70cc300dc01e8a7a8bc71684136457194d211f61cb88b088b728c41cb889c84db0c944e2426b9666197c0a98a3108b5054e23e8153017e197c494826b0aae248c45e88ef10a6246c48f85710bd616ec20c84d50212178a135c153124609b405f88ef0756241445e83b10766214c48d891f0bd609ac28a851f0a2e387c3088b9b05c21ffa135c923117a214c48d891f0bd609ac2c1464b81ca2c8a2c1c4db196115ce3aa8ae484db02fc0a9857304da24a44918d95117a23bc429891b123e12042f584db05c210143b187970f9e20c421588a5196231543668061031a2aba2b9c9291246365445e88ef10a6246c48f80e50ae312042f584db0ab60b842028b590f2e1084178866084db054c49188bd1252136c429891b123e17ac68c826b85c21f3a0a9c39702a6395c0a980bf0cbe09ac2ab826d0ae215b42b988c7119a160c3b18767131e1e6c32584150bca2d9a325c8c7099e123c4c24583917236544668cdb021213542688415091e17942028d1d084109b645c88c70746155c6ca88cd0ab6156442188bf118609b43b4899d0eca1f543bf88331a1e0f6461e851f05e612a66a7859b0d9109b645c88c7074636544668843117e230c66d810909a219cc1368839106220dc3c487dd0faa0f6461e8d0f05e61bd428a86b917da17942028611193509b645c8d9519b6042426a84150746233424084db108622fc46185e5080a12a4210826d0f32147c60c44a985e60f643c1879914b109b66ca83a31a9e1b242cd82eb0bca11ca135c153113202fc45c88c704d606ec0e684db04d90b5636686cb0d32353a136c8cd0746210c45f88c3090209b441b87d518aa32c428b8d4f0bca2edc2c18a8684db1b3436586390cca2b042cd426b82a6197c46380bf09b623346ca88b90746210c45f8d190f9a1f643e7864b133a272c3c487dd19b61b3436583d90212198c3328699116e09ac17282f31582065c4de8d4f0f96062c005807b05aa027c14c8b5e847303845f0421393de15ec332866e82a70e5c0a941a9835205920a9c4a9042622ac0a9823881cb09b4072866714e9054e451883f02a629a44584239842622ac25488a3114e20fc55188b081cb18d42f08af904da271c07241538ab611bc1b183a309b610142f482e10f021d8c3cb87cf1062336c443823902a5084e109847d95f60cfe32f8e0e85c3136c5df421395f62e2c10984a90cbe0b842ab85590ab6259c5a7894b126621844708197165a204c2f3822305de0d8c240833f0ec61d9c3ee86fb0f5e30b4367827b0cb208e40308d34867f01ec00583a319b60bb408482d509a22de424e8147031200bc2a78bee85c3084c4b384a90426197c05f83a306c62c8c4b282ef126621840948b4f11c2065c59688130016007c21981b3133e0f643bf8781133a26344438ae5018b08d4062426d8eca20cc3b387ad047617844848af88427084c2548afb1716197c13686a10446136c20285e9067e1d8c3ee8b4505c216e219fc5e9080a136c1d18363100e156c237833f19b6221c11c893f177e1e043cb87cf1062054e0a9847c900f0c3c2ab85bb04762cfc20c87630ece133c3d6848f0bba1654484871484db197c2f48a6905de156c237855706c60e8c26d88070ec61d9c4ce87650f361dfc419894907b218e40e6870d04d9201e24084db169e0bbc350836307460cfc66d82ed021213542688051091e201c0cb8c5901f201ec16a8b790312051c28a8aa696f31a840d987f707b205d43c28cbf0d71201e26d88d9100d2d6626d880694d30bbc1b183a3167e18d42f0876514d1084e57d8b8b042612a2557c5171a9d2a8e17784db1545260e1d186350d9a20e441a876b0f5a260a551c363074617ac4ec8481197206ec0e68bb70c6a18c438686f509022fb465887cd0fa2272c3cc86cb084210042cd49bd8d4203cc193815d19c20e3414f8299154606040c1807d0a7a0062385c32702ba330c00c421389b604a43508212886701ec35081890302153c29e8a5b02b60044310829f0b3e0ae4307895d0c5e0e1c36689bd05d9084e1b183a316f217a4109893f10da10145df87810ec61e5c3e78831167e336c44386cb0d9a08e434b8699086611f2109c5e906c60e8c1778213008a010c0238d4684270d8c10983a313b207340dd85e909022edc38682ef197218c45bc8b590e1614545f686b907de0fd45574b239646) (q (ReplayFast.packedGroup 6 0x16e20f0c4dd01d6072c11e8c790e3607843dd8e49140204543ae8729015d07863af86ff1ad204540574117808a2184057883a817f1a642ac83d10d950276204844b111a072c2c04089811202746c48970813b02fc08b81e1013902fe04489250826022405f8117086602744b786a910ce24941cb88ad11c608244de8383101910ce276809d92e20226044809d0866103c49544338112045c27381c5013a24aa063c621053e29ec15b830100fd0276044809d018e103e36f89ea813b0224063809c86c706942b240c78112045c06381e189e607165c7849719ce274c0d78565087214e466640c781121aa42518397072210b40634089838a02246c48968838b136c0448cdd03c2228408b8089038a13b42e183630aea2d3c0cb87f286c724b403480f9045611740d989291b0a27a449341e1872e0e6404481c5022e13b445a8a190aea21dc5a7806f16c22014034807b04561174520803f03c2027c20782f908be2a02109c7df0f6a16dc25841c581122ccc4954089838a248c1cb808909da071445581170112238425a8af4838b120c1098117011224a46c289270c6a214c48d81c50d1a175c24080930b2a184c30d88d706c6228429180ed154232f43d887b70f6a26843d787d10c6e195c2e9858286c7045c6c289270b2a1a342eb836312520c3c42a88531236247c25a8383120a1fcc34d83ab03fa2be441887dd063a10ca241c4ed0111084e26d8397011213b40448b8b022e022434685cd0bda175c0e2835d0746084c41f88a7114622c445784810c6a10142ca80930c22186c70f85150ae2042445287670ed21d943d687d5106618dc2418d2c8ae3134c26a848f0aae361a109c6a10d1a17342f6835d061e0e8c2118109114a12d44238212896b1a342e68423023e01341b186a900de0e0c1fd844117f50e0e115838284271d94419845b0ec6263c4ce840511ce23940ea8af90cca084a211c6a109a6135433d8a5b0bfa0e22109c8d90eaa1ec43ed83390962145428f85170d72326430885b10bca239a044c969011224aa0a0c1ff0489044e1ec84b50b01022626d81c5072e22cc0a08117017e23a404485150ac21aa403789bd0ff601a411580f900f600fc63e840e818f2e4c353408986ba0c3c06380890efe1e543d887cd047208f4109835d0746336c08982a0847b156c61f42138eca20cc1ae88e907460e5c45988711286256c3548261080a2a7425880db091e199424886cb0d92155c268811b02f206cc10987fb00de1582109c06904562a320bcc3d90b020b14045408986ba0c3c06383a3133a336c15080890fb21f3c3e88789131e1e6411c81130ab606ec2028212822721c44a1895b06ba04a408987190e3a1c6c3738791047a08fc3788417039a29741ec80ad018710142114089933a0a841ae8cdb13960c3c063812901860222063c0ef08160ce44d884b881870d744ce8cdb193e0a844e588e907460e5c45988711286256c35482610186038406382390a021eec1c8875f0d4e2b8c03782190ff601a407c8a8d036616040bc84b58582022a044c8711286256c64f84830112044c11e8b72867f07341ec80ad0b010ce60778ce2828325a40a0892a83ab038465040898de61bb4373871d022602240418c9f1b821a5c5f64141838a0e8c4748117017e05041cb88b306720cfc0ea82a0878b03845b8433987460d741cb88b3114a07563b288330ec61f744c78227043e101410c887310e2250c4ad84d90d520e4419986a718522a7425a806f137a145428f866509261fec19c86c90dd601a407c8bad02b61e9404f85fb05f20f120a0c873038a0d74474830f0d52045c05f814102120cfc1508763131a263c19a83911542036c35388b300de26f43fd8069045601ec54681d5007d0cfe084823310e61aa41cb839111661a9c03789bd0ff601a411580f9067d0506439835d07460c3c3548397114a22cc3b1898d066a0e4406d86a700de26f43fd8069045601ec546803f028207560ea840f05f22b2222dc47108de1b3219fca8d148e07520e2c0bf11a602fc47c88ef11fe0cfc44e81c50a462a844ea8d0e86c7127c08d868d0b9a134a19fc0bf022e2e7427688ff11f223bc42686a9067e0d8c1c187f503fa082402d892f06221a6c47a88f110961a342eb85ed090223f431a8bf30b2a024c418831d0c26186c3ee84338e2a29545a3438380d203e403d8a41029e00fc0f0809f05f216342074363845608a43fa433f822e2cec08d868d0b9a2062135c2f91c65045e08b892504d60bb61cc897284d709ac08b80bf0cbe24944718391072e24441e088ac84d7045c1358e6081cb0d8c1d180e484d7045c4b18925017e197c35488c911f60d8c1d188670446238c135896d1cce25bc2f38391072e244445686a100de2d3c21f880d00f6116c2b881b3086606040c4855702be153c19f8a7d0cf20bb41c18621080a1d8c3b2860f0fba20cc31785b50cc61b222b8c3a307b21dfc3c086f70fba198c5f8445b8d5201bc5a7880d00f610fc35088fb0746219c33d849d067e06cc0f083d90fee1e040ba87dd0d720e3e3088aa8867f1a8443381810312056c2a78a7d0c420a7c15c895d070d09ae325896e81cb03944c141538c32179c35587e1109d045e08b833f08b5045e0a9845b04d622f405f88ef0cbe125c2b8839f07562414350811701b603d407e87f3064a) (ReplayFast.packedGroup 6 0x72c26e836b01e2086e3c087cf144e084e11c851f08fe1602078c98d131e03c2061c0490086045c393879b0902030a078c4dd01d60e4402d831f066e022c0cb86a106d6062c10c80bf01e205ec3de8077060229ec0a085a50cfa123c5cc41418bda094c14340f189ba03ac614845b0d4207340e5836b01e2145428f8e1f0c22188411e8c3b0ab6042e0af841281e312cc25c86650d921b2c31c863108122f9a05fc4dd01d630a422d81cb06d60bbc110821b13921e0c3c287870e561ebc3ea8aa5027a084c13785150a3e387c308823d0ca6042c05f408b91ce237446c81cb0722016c26e80eb06d6302407888d3061e2794045898d02820cd441c87890dfe1dac121cc3d07b204f41a080a50ae1022e0e584dd0f021c8c31e808a828303ac26e81cb13ca04241b5830f021e237442388d9131a263c19a8c290486145428f8e1f0c2208f404282f3090e0f645da877f0c6a18c44ce8bed06821cf40a0423d9a9e12a411e82d48487237442384dd0966199418486c9082a18e43188243096d03c645b884711b2072c1c8805b0d421374075836b066e0c7c521817b1c46027c050808b131e008c10c828b11ca18d40788839106a1e2437f87ad1bbe160a078c8dd108e23640e584dd01e2145428f8e1f0c220cc2145c5ed04a60a2a198c6351a5a1b3411ec2eb0ad62ed211ccc3d07b212a42ad8c2e81e312cc3328af90d9203c4472408b91ba211c46c87810f9e20c461e83d9144e30bc2ad84a901162f52011c1cb09ba03ac1b5898d131e0cd40c58839106e1bfc3ea8aa5004604f2109c23d14c212ca0c5cc29066a28043338a530a3e1b240bec55b1a9d044e2a7853d091903c6317862c817f1bcc601409d814e1aa40448397072221e443e805b00de1a840e6809d073e0e8c670887f10060c7c5a88e2d002102760538089072e21e443e839100b61a840e68113112602741998b4d08661ae407880bf0c2218840be8171091a136c27c81b30446089c10f821910fa20ec44288890426147c11c82e505e60bac15a8291031620c441b87d5065e156c68c432f8b36278c6a785970e25062e17582f305ca20ec44288891a5a22442f684a9031607ec05b828e847306cc1ec877f0f02272c4c78d7f16d9084e1098c3d07b20bcc1978831106e263c3ea8239047a2662197c4f91afe12cc3da87d10b0208f404542138efe1e044e5898f1afe12ca0e6c54f0377188c35c4113872e21e443e839100b61a844498d9907aa10cc35c84db090217943088330813b084c044839710f221f4053839100b6224c08981b3017e1454219887b0bce136c04e40bf8d421aa403786b90c461884246815f030a01ec1578859100502761eb81cd037620ec44286610f9e1ffc418809d017e0b546a78c1e8227029c26d811284270224053839100b6224c1098089072e21e443e839100b6224c06d80f1086621ec2f382ef01c203bc197883b110a222408983d9095a1dfc3c089cb0fba1afc2dc85b50ab2186c64c421387ae06ec1cb887910fa036c078843310f620ec442888916b1027604e847f0c3619641098800822702241c8805b112620ec4428889089621fc187864b15c61d543ae86f9133a272c37e87d50f060d046148c3d07b20bbc1798c2f0226156c36dc51f0951197e6a786c88c9721f41cb887901b603c428a864a81e31a8435c86230c4212340af80f1030e01dc15781fb03460e12225c08910fa0e4402d86a111260e5c43c831f1486197c28a86b70d72112c30886230c42036c246815f07120e3415682ab055e06140fd80b70db621ec381c285051e0d3c211c5cd0d0a108a36dc2ef0bce0f643c0898d0fba2d8a32fc83b110a197c33087810f9e20c461e83d9144e08f45fc85808cc3263471a465f872e21e443e80db0896192e219864b10f5112e3508a39063e290c354806f0d72112c311862103f6123403b8daa8c970bbc1ec87870faa2af2053c0a71665107607584b9083a16022fdc0eb1852072c1b58e4b047a19942fd463d94ba04f231dc697133a272c1a086c90c760912307c697074618f436488390f121dac58983d88bfb0e8c3aa875d0df226744e587290f060d0409e83d90582297413487030b361d443648d4f05ed029e1c886a70d42029c28a8c708827072c26e84131c3620da209c4dd1afe2e62150ca530ab6120a053c089112a25a44b881cb07221a9c35084dd06d621cc4388943072e22cc47480a70432088c2fe87b10f761ed44ce89cb0f121f4405f84130f7a24041d181130541104e350807714f6104a2fec227043e022444a897107221a9c35084dd01d621c44a1895b1852392425c86eb08121e942fa841395ba31c2053c089112a25c44b484dd01d6072c1b588711286256c2e987b10f761ed44e587890ebe1bfc3e880bf15c60cd4552813d047a16043338315014e104c08a871b181617ee0bc86c88ba703ac54e45b78d9a163633286970f85160e09e8ced07b115ce19c81ff05822b9a2b8c021096b07fc573448389061b2408a82c516e5120e34b8bed0e3e0452011c66d06260c5454280230dce1c6420e8c0d0afd11de3368b98822708f4642811288bb153c29e884910ae188415c444b967a062403d880288671aa403786a10a9e14f4385848d1006188414f8b368827022423b889487e71a642ac86ca87a30fcc1f78933150a22121c1c44f08a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17945dd8c2310bd001e00183cf072e0e941d383a3073e029c04e81cb0722016c35084dd01d60dac044898f07a2001c44d889d063e0e2452d8023090e019c393872b0f5e1f442c0857f010f145436286550d71019e6338aa480470e4402d86a1063e0e2451c8b5d107e1374075836b0046086460488990c1605ec1aa81a701a6027c1a887d714ce059420c8067051e1adc2878685099d001e00183a3073e029c1c8805b000e212c0428846800f029c04e839100b6000c1cf86a119c2022426e898f07a20e8c075836b000e021c05084870116065c0e680850fea007c03d80bf043229ec5768c0102be0e240c2867b03f606946c540bf931e30a44c686a10cc20cd428a851f061a199c33589ab0d720e1c3d286110522029631887128117263c35080eb06d6234c18f83870116072c26e84b30b02123c3ec867d0dfe18345528cdf1829022e28a86b90f46337c1a940078722016c1cf86a119c21374075898f18520e941d383a306d6001c0cb8023010a1fd400f821f11ea263c1d283a709ba302c382874b18e60a4c375832f0a3e3922042c6a1039a065c18f8b510712057c0d64023931e30a44c686a10cc20cd428a851f061a199c33586b91a9e0e1c624861105221c4c4f140078722016c350898f01d61aa446e88d30dea0c7c1c38c09116e082471182a30bea2fb425b4003814e02740e584dd01d60dac1cb8003107e229c45188b1000e20e441888350f121d7c37f876b0f5a30f41ec8aa5027a0bcc011821906560084042823d113902161ec82ef1132182c2c188af00ab08cc5bb4007839622c445188a7107e13741b580070f021f3c1ec8a2705e6084a003c1cb1162228c453883f09ba03ac1b5898d131e30a4003889d061e27940868ae301160214179848707b21dfc3c18787133a1cac3ea8341027a2c2c2c081ff00aa147c37586e70f4a1ce431d408b81d613740e589e5021e04341878c2906d603c43bf8783133a1cac1a0813d03fe008410d40079162072c26e80eb06d6042c19b84dd01d6263c614898d1162228c453883f03960e4402d836b031602fc44c860b115e18d457c86cd0cca1a5c2ad8c5313c612042ef82eb08e5000e053809d03960e4402d84dd01d60dac0458003127e255c003883910621e243af86ff0ed60f64552813d14ba029447f830f068215cc57140a58fba050410c80a51cf105064c784dd01d611dc19a400783961374075836b02f2001c3c087230c79001e0bc808503960e4402d808b12ae24fc43684dd01d60dac4c787dd000e30a410c832b1cf2088c10f8227014a23fc4f2810d0dd61bcc373873903c21dfc31d814083c302140e584dd14ba04f4390872b0c761f445f6833e82f3072c045895710da1374075836b04c61e043b1872307b22a9409e817911fe0c3c0878341058209a44c582f682f3072c26e836b01d61c8c55281090f020f6417287cf0722016c3508957127e21b418f8179043239e411180a50fc605ec1aa86fd0f7a17ec5c387930a2a0df46358d7f140d05e619b81cb09ba1f3c513836b01d61c8c09e8aa50f020f641c8805b12ae24fc43681e104e61eec3af83350cce0c5452986c90ab6120c0bc42738722016c35088cd063e13741b580eb0f9e1e044ab893f10da17ec23b8515066a387c3ad8c6b1326057c05282ad071907860e5836b07b20b9c13981e10a2a147c70f861105121d6c4c985b30cc6165c5f386ca851303ac1b583351ad20a82131c1cb0722016c0458957127e21b426e80eb06d6263c3ee8007185208641958e79043e089c05288ff13ca043410dcae70dd61bcc30781418f4a2fb4061c40909710296350817b0f7a01dc18082bd028218445568974800f263433083350a2a294c70f8557086231aa001c0a7013a072c1c8805b0d42022c0e684dd01d60dac04480c3000e000c41c8831106e1e243af86ff0ed6263c3ea8c3d07b22a9409e83d118ae0294011832b0042086c11ec4b50681086e0e584dd06d603ac09e86a104de145470f862105163002011c0eb06d62b8c0114003813a03ac26e81cb0186029c1c8805b0d42022c0e6836b0006042e17983d90f061cac63f400381d613740e580070006042a003c04513ca212a001c1cb09ba03ac1b583f10006001400383ef11e2313c18789e5021e1ec43dd87b7133a1e243af86ff0f360d0461e83d915c604f4119826317120b9410c8053051212042eb84208217116c0e584dd06d6086c22d81cb09ba03ac1b5898d131e062c195810b13ca043408780f10efe1e0c3c3899d0e561f541a0813d03fe00843798ae70c1e2fb468740f189ba03ac614845b03960dac61e86db01e1042e26e80eb1852116c35081cb06d60c243c187870e561f5409e826f0a2a147c70f86110c42042c11e430989ba03ac614845b0d42072c1b58c3d01e2145428f8e1f09521884085c55b02163002078c1cb06d630f422d84dd01d612cc33286c90d9618c42ad84b68187029c04e81cb0722016c350808b039a1374075836b01120cdc061823901e220e441888370f121bfc4c787d507b22a9409e83d105ca0bbc08480530046086413785150d6e387c310830908460a3a184cc3b0517057c209849d0aae362a137c1cb09ba107211cc31f01422d92078c45b066e072c26e80eb06d603c40028c4f0f761ed43c486ff0fa230f41ec8aa5185e156c70940f188b6) (ReplayFast.packedGroup 6 0x30846228bf316161c345d2400589ba03ac48f8371000a0cd43aa875d0eb6272c39486fd13262c2c6148021096612e433286c90d9618e4318855b08123202010c6a91236247c291851f073a1ddc2f3855c800b0c7c35088d709ba03ac42a80210f7a22840e08523000a198439181bc80431a841b888d70d522154429891b014200140d981c111420e740e6819700ee1dd404389ab0e16007c62c400586e21aa426e885312360014291839d00421dd2002c3150626199c26e80eb0cc227bc39187cf106215642ad813d0b021b2402b847f0c65000e001800515fd022e4d5849510150016001800500530e644be40238926202a010c0eb0cda26ac02b840b027a1ecc5424005800615d400182ed000a0e8c00180a7073e00841cc8903063e1b7c23489f906aa0d4c3a38109046618d40578dad0f5a1c9a010c0891435001600182ed0abe02240538003143603ac1b5839909ba072c4a3895f1786001433b830f13ca008441c87890ebe1bfc3b5824315c500861b58399061e03ac0e584dd13ca043c086895f10ea251c0108ae319c6087c37386f30e72008c014877f0f0226744c78341048a183c5f68a9c80531ce40e58c3d03c21c12011c4810c6a177c57c84730cca1a5c34c82eb05e6278c28f8c3318a5008607581cb09ba2794087830f06d61d7437c86fd0faa1e0c61485fb0a3e17f2002c0890dbe286c5e18e570b860dac58380eb063e27e43a386350bb216540028839106a1bfc3d68aa515c216fa002c36b0732257c43a8947039613740758af90d22199411c87bd0602001410c8b870f260a7c3088625089234b419889911879001657c86670bb218d419a86f900460bac4a440038006259c0018005072e22aa002c003014e0014010839f07460e8447c808500b50086001802115e9008e31a85d915f234b423f80288043000c044888d1b8e008447c896300460bcc17581cb129624cc43084e1014a2794045821f044e2b9a045c4e113ca0434571808b0eaa1d744e5872913b60272052c5e509c20bcc17581cb0666039c06e808b013a20c441b87dd0faa30b468c8abd07062f9a04ec5e50902027436586c91b8215642ad86310c921b9c3c5870d0b32100c5a4409d8bca120433180290c921af470e85b280531a5c33186cd128200a2045c5e5090218d42ca80290c22186c3098e1f1a5a2f9c28a88370faa32c2014c9fd0ca1008e4b181cb07b21e143c387af0faa1a840e584e109022af428a86b90bca2eca010c0a7000a1a840e68003143e0c7c0428a39148627cc03b8021118e0c0422e86b90c4221240af8087071a02dc15687028043000c044888d12c6205c177896313921e0c3a18d0a800b2384001c00312de000c0538005073e0e8c1d088fb00b60e5c456808511c500160448003111e029c1cb839111c6016c00287810ec61fa4391883109be22b435081cd06d6219c01188fb061e336c086810f005206cc0e380210a7a057c043809d0d710086350819710ce24dc4a78a7d0e16008422188c9003e31ea014c30f0d4203ac1b58865126e253c61e83d91cce0bcc01084f90a7a057c6bf84a918a628745c187bb0ebe2b8a010c6a1032e219c53e870b004208ac2214023915a1a840e6819701d60dac4338865126e1aa418f87bd014201dc01181b3036e021c53e870b004217d42218219003e08ac46485e71a06102416a80290eba1bf43e18c4d0cca197a014c3351ad2199c18986c90c722e02002c0030112223c26f800480431a840cb886714fa1c2c53d807b0885001e310829f056d00164c7898d014e000c4718397115a0e4402d86a1039a022444780eb06d6219c49b894f000e23ec1878ae3000a20e441a87890dfe1dac3d78cdb0682043408781ff004206cc0e383d70052145435c862114fa089c043849d1b162e0403b8563029500a64328937129e12cc25c849100522e0431c8c730b5a194a010cc3d07b204f4179802115cd00161b580eb131e22b435081cd10ce219449b800513ca06cc0e381b70116145435c862114fa057c043809d80f60abc42d408b81d612cc25c866509221b242008d4e800b03ac4c68ae3131e22b435081cd10ca24dc3548109021a001428a86b90c4229f410f84f902be35fc6298531044e1bcc3e24005931e1a840cb84b3000a199403d86cb101a155c193870b05ae14f46ba4007814e000c4718397115a0e4402d86a1039a022444780eb06d6219c18f87bd00ee001c41c88350f121bfc3d680230366021c53e862114f6387c10c85150cc1021e29e8e3e80470f6409b8e6702120d5c119825316ee25b2003c8e3072e22b4433839100b61a843de8077131e0734075836b000a145435c862114fa057c6bf8a2a800b263c33084b30432123c3328a7b0d9629f42ab82168007000c1d1839f014e02740e5839100b61374075836b0112001441c8831106e20d437f898f0faa1ebc08b813d07a2008c0458007010d022e0e584dd06d603ac41c86ff027a20dc3ea8831131e09ba011c39100b60f3c01140878a4622c2033c0a50f49001600183a3073e029c1c8805b072e0014458800791fe0214473400580060f3c1d383a3014e02740e5839100b61a8426e80eb06d6022400387230f9e1ffc08b8aa5027a315c0338c0b0e36008c002811480471a8426e81cb00ce315c51383a5074e008a033c4870492021c2c040238dea)) (q (ReplayFast.packedGroup 6 0xf2c3a38029020a0364069856705de178431a839100b60c7c1cc80eb09be018c0a4816911d601bc5fa8109084a04e411987210e460d4c4e5898f073e16dc57c41498796157a082c0d30732225c27a839100b60c7c0a4810502ca2d82082c4a3024204145fa418b8a8a06220bdc02d050905065418b2a81b30dac0bd81a501a605ec0a0818b09ea361406c418b8316042c44a414182f605040d2c35d120105060bd81a502820d7447e41a586ba23fa0a0c3cd02f605040d28d0101a506961ae890283172e3443f417d80d6053a0bdc0d901e205ec069818b04a605f40908584831713d46c2417b82f6106406c80f101a6062c0d241a7978222ca0d2c87302422aac2c28a11093e0fec12787f91b39062e078817d89d6034a0bdc0d901e20a0c06940d981e2034c06c84f513660da472b4179962a0e040c14165832e28620a5c6d1152105062ec86190d260f5465641178b7617c2078c89501a60e64078410b89d23612078cd01112d03661b488ce81a70f2c2518002817f26744e5856f18821b22057c15d152637c406c807d0ce6128438540a7893e048c268408585b626a2038c6b70d423442033c5e916890016350805a8007000c49480030112220c4928923000a24b43498d3e804318746a7400580060014494400f859216fa002c021000a02240018925014e01c45758905075602941d7822306221a6c10c839f1106248c26e88531236247c46b80850a2a147c28b800f0c2202bc1b98066815f145c28f8227043e22f447784dd01d6214c48d8723106202fc09b80af021229843d883591016094c4fd40bf839215b46a786c6815f1c8c113821f09ba03ac09b8a61140d019e113821f0d36263c08586eb1932019a042c227043e0ebc1d683110d36137407588531236247c54e87b10f6e263c3d7808503921c1456a86e70926202c2d385a906ea14045dd4071924a0294441892309ba214c48d891f06e201c445081c10a46087c1138085131a0cac26e80eb131e30a425984b91c92389c332866908121bac3a687a50c621c4c1638292810b1f3c55e40718d420dc4492839f0d520294441892309ba03ac429891b123e05a46708223117a082405787f3043e089c70f88d70c42188c042807b17ba23bc27c815f010e0c3c1d983b1071206cc33d8d8b034a07ec050870515ce1cb4373813702ae124c383872280af188c5ee4021800624a400189230112249405280571256148c4508515000a0e7c44180eb004222f4038890506220eac19a88ef11ae1d6c4c9838f15061ae400786750d3e08ac1aa87f314fe032c54940718d52220c07582091c3e184412386a1066a2b8c18688ef070e1e8c0428e23054500860018923124a015c28b851f000a0224052888309ba03ac48f85e71a06129401089050d360c441d683af066a1d543ae880b0e521bf42cb8b0b190100860448883124a13742f38d030816029428b851f0a2a0e7c07588531236247c1b88e1f017e18443ff883100e21d6c4c9802080e30cd4571866713562dbc31887a480af000c0028089124a0294491888301d6137433087cf056222f406980a511060e7c0758057120a0c4419a875d0dfa2a7202bc0a5110624ac0b480eb0d52214c48d83710d42338410487f3003e2a743dd875f066a26ac3ba839c800b000c49480a70006249404480a5000a248c441832b00e2088c45e80f1120a1a6c10f822700ae20c44c788bd0d36087c113805710621f7428b851f09ba214c48d891f18e6042c64c8715094a04562f285b082170c742d581d480af137407588531236247c36480570d9618c4477856d17da279408686f2801f215435c869f0d3a2f7403e8acb15020b3c1528017001e040c0c486e3030d03c649280710a46145c28f832b0d52214c48d891f06e2087c113839d0eea1ddc37586ef09261a5c2cb8631126901c619589250112029444184dd10a6246c48f8223117a01c4482869b0726174c3d887b5133a1db44e587d11842311436480570d9618c44778559178a29241a0810d0b0207fc0e4815480e302244418925044622f426e80f10f6a1f4406986fd0d420dc419589250d52214c48d891f0112220c0b48209015e387c308821f044e235c1ce81cd0c421dd43bb877917ba1bac380807109f2124c3d486970b2e1eaa038c7b50fa21edc26e847f0812160422a81c900e102be35082190a9e14f405788d714f61c2c03d87f281e3022444185d31249034e45081c1157902be2a7853d17b9029e001892a814b220c0998db6813b1a8435b40058006248c0028929117a02244418925125603ac05287550eba1d7c4e587290dfa1f5405380af11de0c3c0448883124a03ac05385230a3e145426e8c29013a034c482409d90a6246c34d86cb013a15b463f40d391ae2284354891b123e0dc43508e1f073a0734310877717ba1bbc0af86970b2e35fc39b40af8a46272c354891b123e015c34d869717da1de41ce40a789ba30a4429891b123e12cc33286cb0d92156c31c8631178a16040e484b6814b22f40448883124a24ac26e80eb066a2b8c333866d11de015c418898f17ee2a1418886a910a6246c1ce8775081626aa02bc6c915f218bc3168926800b000c49480031246001402b409d8d9205f436540578112220c4928853152a23ba002c0891106249426e80eb000a241418883350eaa1d744e587290f3a) (ReplayFast.packedGroup 6 0x1a7c00c406f80de07842da821d0b61072e3518cc2838b061c0c1807d00ee20ba0dfc19711a503560cb87ec80df1474647400586820d0c120823f15cd000e2b08209000a128c00186a907961a840378c71072e10b2037c6a1092e14fc27186b9097a117c6c1400584b6000e1048003000a34040e24005800a0822001c20900de34041e5809b000613941cb889904da1582037c06f01aa0824101856103961394136847d037e0dbc17783d90f0e1f541a284e10526346420a828a839717a4226806306de021c17788611266258c4e481cb09c212045e487851336276423984030b5e1ebc2ad855914be353a101cd0104110356037820907421a9c35080d5000a139424b8203038903561b586a1000a139424b820304da06fc1e7839701aa226446088b109c2090c03185e9163e33ca136c497148a1a842a68b2f00761ae41368d3884071b44101426d84da168c35940058796026c002800281ab1a8444d88ad01aa1b4427782028413082459940bf8d0202fa145c55719cd098e04d80028413098c10483cb081d08261cc8263059223442b084ef10ee0e5c45a849712fa082414542d5846636e2164c39904c60f2c164840e807700ec25f42c98bd2088c037836b09de125c4be8cef072e1d0445a898d0fba15045a142c781fe0622160c049008610a2158c0f701fe2032150c22f007a2932149c2ef173e2afc4e4428b8a82277c01dc4bd007603dc1fb428989ca27fa139c4e5092e37d2131c3cb0136009c57f41f981ea07e20d8c917097d01be0d8806f04c609cc44a809b0796022427883910d4e0e5c47483c1116501be2b082730362098c04d83cb112a022429f86a90d420e5c474806f11650a0e01e83f684e706c459942638362096e043896883630e640d8826301360f2c044825b1366026c1e5808904e6128c07d8541052d09ce1cb88b484df03f437442638362026c01383cb01120e64680896a84b713d412ac09b011106c61cc88970362026c013888d092e0e441cb888110fa21e4350830a848f03dc07f88028363026c01384e5111905964b086b8815f02bc078c54b0a760412074c0691bd9037e02480470b81034e30f85b0810f158404d839701d203c409484a30796034c01388b3048e23a42a388730d42065c06f81650ff601ec043830105f2027c3ab815b03090596439832702ba33841c682d9053e1d5c1e3818502ca06c403e8d7508a5021e439822b00f6001c15a82bd0532188c3ab808708a5037e2a388730d421ef406f81e900ee0c040c28189049305741be810300722e1a123c02701e2355446740df863e38c43508ce110e61ef40cb80df16a20c043fd8ad70c8108560ae87ec832b183410a85a48327004400d8c5881d3026c07440558c32137c519852b00a903c604d8561072e03c406980e9004e064a0c6c18d1896199c1a141938796225445981e50a8e23a44de819701b32f3406c40c7939626740ca819314a60d0a019ca7b0066031a078c0f10ac1090e2708306837b1a0c0de423d88b612a211cc09b0ded086e2f482e08127177c0494217945e1e9a109c3b117a5031e21d80c6838b13940e241e187ea32620e8c4970cb9071e04d89e4837b17743a941b788c6285a0d6c67f04b5069619082548317026c45241798136221a0a3c6a113d9042e230841081e30e5c074802701a603c435086a91166151c474806f90e601bc3de8bcd162903a60138b3281bf065c4398e31070e338414c829f0ff61d5c229807b031503660c4807b0ff5029e295861f0d55009e0698005004d019630085a480ab137c20285e51ac616c406f80e9193100a66b28acc804f00a41e5857500ca034c0a38399004e042c4bc4027834a257c4a3887500ca036406986350bb223ac013890300aa029c0bc86cc814f19942dd80d901a6159c2ab843d0832281c26a8be90f6101562ec895f128e21d40bc8af8804f176431a85bb01d621dc4af894710ea159c26f843d19a222d4013817915f21b3434885570b1a1ef405387b1100a268402a812c82f3101426f80eb107220c43af898f0fba281c0bc8d62834b257c4a3887500ca03641cf83a312060c7c1a9823304a625e45bb87f10fd21d7c4c787dd09be281c55681798cda389a0a3c06501a60f2c1cc889709ea3614475855f004e2d840f2814f00d20594402406581a6001403240e58c463002002c391000a1b441cb847881571d0413b4065873223446aa8064810731dc63a4065873225f4468895f128e21d407280d30796225c27a81a5072e28642af857503ca01bc5b0806512060c3c17780d901a6159c0d680ab0c36184c04186990f5205e43678b03046a014c0a38109114a1d8c4c68ae506721f220bcc30f0e7e1d044ce898d110e2b9419c82350f91020e069856701b20bbc1ec830f02f2020c52e8b030e7e1d044ce898d110e22945728339046a0f120d6c77f0f0626743a188a50e2e2c0a055c2230bce0bbc1ec80ab02f2198c2d987db133a221c39a88a482f30c3c5e981d11896063469540ab85de0f642f38a5d015605265c88b0280cb01bc5b081e509ea21dc0bc814f029215144028d2900ca1ef20d2c4f510ee0e7c1d083a300b6240c18f835306aa096412b811d02321fe4402809f00ca053c1cb80f9116905960ae8183029314dc2a281058e161a8c00c40e5820a0e64468897d12f2039448141059cae))) (q (q (ReplayFast.packedGroup 6 0x16ec0ca40bf817e0302032c5bb00c9158656380c08abb178c06045319b4a0302286c5bb145114063a280c089772dec06041a5834a0302036c06d018109762dd825c896f361406044b58b763952259cb1b018112be30580c0895b2f4406044a99a7a0302252cd49018112864fc80c0893f3254060425984b20302128c251018112562e480c0849b0934060425784ae0302246c5a10181094e12980c08907171c060447f8bda030223ec5bb101d097e2dd825e88ef175406044738b9e0302234c5d1018111762e280c0888f167c060441d8b7617ba097c40509b61484519812f0961106e439800315be21521adc36713a10a860738ce2839b0a84208835b109a013c00a800b009a004c1c987bf0fae0d5c33a841b039a1adc5dc853d088d106e369887288230054009800b04590d6e43b83950543213404b8095011a013c00a800b009a004c590831f06b60edc116c0030fe5067e00d82a482030f441f283050ec103064bb8411018232da06ac6a1119628e430440c1833e224420d874712f20354080839b115e078c1ca891311ca0a840c085070ace2e140cb815d0fda03045a0886b11ee118c535829f056a00bc47940c190d623dc15081010ace08b415c82bd0aa20a6401784590182027a20dc19f112225dc04d856708b9067e0cf84110836107221ec497098110764bc81010a2a25d44a9893b10d220f21a8c3b70b1d096e24382f10cb109566328c7a842b20a43f1825a833f104410a88af072623944898977033e25e4350810112ea051c728862114d614e466b8964842b067c4bc88e50202153c29e8a6b083a2ee20cfc10110d61aa43a3839b072a22bc48988e508f205d41074101842a11a44bc810110d61d1c1cd8395115e244c47282a1081e06240cf81e711ee1d841f1421592ea11a44bc8255112204044a9893b10d211cc1cd8395115e244c472821510462592150c19710d610f210ac19710d608541a883dd07be05646f882990fda0ad411582830542236c21444739a8611a64bb84730da6104212ac9770ace026c12a897908bb117454b4401953228841db831f1196097408c81e314dd0956080825510d60e6c1ca88af122623940f18b1503061d840ad88f707c109562b38254872308ac13541038de2040c4f14101820225da081c20918590406234810108e625e2080c39108ee000c493810108d221ac1ca891311ca11f4207807700f601f43b08401020511f6080847d019a056c0bb810311ee00e45ad83e688fb05c4107447987d60f94181876088ef11a454b44738d6e1aec20e862311c911a6234809b0ace11744bc80d5872a0e6c48988e5115e03cc07c80d488d30e444b2897512a624ec43488910006249c369882312f111563da8a9a87231154489897707220e4c1ca8927115e25e447286d301fe03dc0b387ec88bb1b4c044445588aa239222dc6a10da61ada22ac41108aa22bc1b8839b12f2106c038445581fe03dc06a422d832e21ac078854b0a761fb4535807b045908560cb8183058e0852225c0f1030510f603b807b00fa1d843f6840188023382219c159041e0a640b982b88863125c27384be8117026c04544298ce60e1a213c6950a321aaa212c02f0181108e34d89e6836b043c0da8136883b1a7c34e8a6a88371b4c4bb441987d60f941df898888271f7c08a42c780f60b1a208c003124d103e107818488031a943518a6a82cb1b4c0b241158c3204521ecc5750b86065c5a981970312060c03d815d0fe50f5e04d882d011106ae28681aa87ab127c08d84d287a30fac1f181ed0ec10f3e6ce8da087030d7c1c043cd92ce21144be84f3092e0f1c07d81e314c50f1e1cd88b0878b372c2b241c582be061c0e2807b14750f065a58a88874f015c46b43a5888e006c008801907ee0fec25e427985e209e21d1c69b19250e8636f89eb04c504ee02f81c90275015e3108056873331b42a788a0872f13a42728262871f026c2ca85dd1bee301a1c0cae50eb6264c37d85e9044616546078a6d083616d21bac9f70c890dce56986aa86df0bc417489e286d7065c43e435d855a1ada1a8c19700fa01dc03d87610dc2210419fce31120d0ab629c85ca845b0a7c46f82b8841f056414c8e42815f065c05780ff0fe508363688262841703ac07189230a9a22820fdc1bd0c9229c20b3c6bb0d6e1a7c4b041658da20222067c16511ae00e411487f3019a033c07b855f15d61a841c682ad0d7214e42a4881a82cb00e4116822f1a3e082c107820d067e03ec0cb81650aea1a7434f89610a9a2f7435d807d12561b4415c8bcb02ce07ec0c241658cfa26e425d81650ae90d163358206867f0cfc57589b903510cfe4508aeb0d423372198c4e51a710cbe35181a886572e5c35a43099342272c6dc8acd15f230c41198415073e155c70a40af81ee02ba183c00317b623a217bc6a10d3e059a179c3b7000624b2177c199031509ee111827a85db30d435b853918d502be19380ae85d714ec6d5403f80f600fc5be829f05690b9e4dd85570b9a339a170c623161d0b5e06d8d50859313944b142938a7631a2145c54b0a7629f2104c22710a1081628f8517095e08220ffc20503fe16ca136cd590b65096e3558663040d030e28f80c284870c3c18888ec848333fc21341fb817a07ea0c9c4470032064a088c18f02210876624869312bd08260f085b48407) (ReplayFast.packedGroup 6 0x10a4261401f91c6067c1ca8911073622b40cb802101e22034001892505160a7c1b9807b056a00bc351835111f6007c28a83911192179c30c82b102fa253c49b88650d261aac40f882b104a26743af87490fbe318c0cc888f03c623ca0ccc30f0446026c6b48b010dce0bc412a408783ae056420d8e3280430664488896311c6021c49282ab0ae222b419f802107be0a9c21983e0854f0a9c1b943df833224444b18087124a15c447188ad067e065c15583910b4a106c1b983df02b60aa40c0843f0b4d0aae0cf85a312c6021c49281991222238c2d482ab06e516a60cc891111c6258c043892502d20cfc010839107c229442d3cd8d111d008647183db00410c06471807d0601169647182bd150201ec1648300867f11e40eb815908360ee41f1430191c6065c03d8077101a027c19f417d833e0e44464836d111e0da40be8a510b4505f60cf839111920d7c47d8369124a0db444788e3039a05f217cc30105f2025a09fc583049e04fc50445a3873622b21c8c391115a15c61cd819e8723238c001892505fe05a40cc891107220fac01083e08723238c0cb8159041e05740b983911019112e0ae844a881f0fac0ac82dd098d06661ca819e82fb0e5448840cb83da05f2010c8ad013e079c1dd83b9032e01dc124802103022cf41be880d170e2d54017864c8043092428a88ad032e067c04f80a1076e23ec1cf86a9087e0ac44478963164e25c42b880211946118c312402186c20c3c06d819f0d261a0449b8865043200e419a880d0eaa1d7437c80cb01a226744e586fd104a0d0c58b86c90d5606642ab802109a213646264249915a027c03b819703ce0624207843f056209222cfc37308360aa40ad840e8b3712344dc803e8ae3000c6b7419f833e25c2286c6a11b8a0edc11883e505fa15c2141c2831bdd141e035814c89ff0ec431c8b1102f10f1e24683c6890b15bc5248245021a31421e3c3210cf90dde04f838881df0c4407780ed01c2002427f8376878b08cc561834086570f6c61b857a85930c944ee4203890a1c320cfc09b12e60b244b1819f004e2e5a0cfc2c912c6026c01382c912e6258c54b888f01d6249420284df1b1a12842ca85db0406145425c87b7132614342da86110432051c47182ff161a0cac15e82b70d3e1a7423282d9033d080e35b869d0406238a164c0031b9a0b22101c167121a2a3c35b880d0c46080a164c4a305921a2a182cad119e22e7a139c305137617344f5827300063752182c4e5092e26ec4f582930b9a27fc673811f000637541e242d180be2bda149c4e5137617344e94163876e37141f282d1034202f404b4073872a01cc48a412788f20f440ed841a819b136426e8d6f0d1502561828b28806f24540668036807f005c14d8197035100de494803712fa00fc00e8073873622c40cb88e6807f00fc0398017093602544bd897d024e31a431586a5071a0abc0b1853b078d058e20783c6824f118c22f8330819b2454494803700e6166a04ac01d02c6033404a40738b3e00fe1928327003900de4948293007e11143018351006e0e341c2867b07760034251892912f60f34094812700e625bc6b78cfc80e7159c2b28b08806f24a4149803f088a35f44be8073007a00dc31382b506e60f1a039c97d0a0e0034039859f0cf636d4272897a8b3f18043018e5e80e71114197867b11b613044f084ef12f500fe14989290b3601cc01f897d0a0f03fc1e342eb88c60baa01fc3850b3e00fc33d88db128a0bae2838c68807f0e1c339803e80e7027c2c788b101fe01cc71582eb08c631a21e6c97b079a224a149c9290c0a0a4c2cdc59b08b625ea2d0c5831652027c5bf459b8a9214e463442938c0a166c2d084630525168607f8605160a167e22f86248b3722c42c7c39b12f9106604f8097102a0f82005c00b08310406005810081ab002c06a41958016065223cc00b08f1163600589308867002c219440f8016103a0e2c00b0389083e005820e8507002c14143d180160f4201dc00b00751036005840c8b0b002c3704583801618222bfc00b17f9009600580248af7002c4c44573801625622b8c00b0dc51296005895488d3002c4a84443801624f2220c00b127105660058158886f002c49041638016058a20dc00b11ed0fde00583f687fb002c1fe441180161102200c00b08850fee00583fa86e7002c46f422d801610da0e6c00b119506fe00588c4825f002c445409f80161d8204bc00b013d00fe4a286248063002c07f803d0062189c47b803e812b2514634408d917604846ce40518c32259a027c8ed037e2272026c55b189615ea025c0e319ed005627289ad09a5004e29085e5080a186409786650cd20dca005c04f009a21cc00a80130016100400187f308362034437804b090208b40e68337012e025404680510d0a18d430b89f30126184430c88050f7e30d41e48b0c880321cc276804f8836218a025c0150026002c208804d009e012c14682ff0f7d08b60268873012e0144027847f094a11a43038642809b08b44398051009a13944e9422d8016005400987cb012e025404689f3080208b420d8873012a014400a800b009a004c2b8880309da20622b8c0150016004c43986d3100a106c4068caf0039100600a800b00261004401887309da1a2c43944018016005400987cb011a025c04a8d5513e506562dd84008183)) (q (ReplayFast.packedGroup 6 0x1ac3538285051e092c1a78685179e309a08eca8b011b023408e8285027e0d241f0411d8af6076c046811d028a07bc07c82ff063e14dc46a41ef85fe0c8419187be811b023413f84a4811b04fc034808d09da04d20eec1ef03ba025a1fdc49b07f50dae065809e868322c4473859f12290bf60cb8546848f220443c836b048d0b2e17e858283bf021c005858703be15ec1f141d3873e027c58b86c9068202842fb82cb17cd04e609b81d3027115166608d1887af0f5c2a245a78d0a00c22d2c2531531088611080e715c5154606b855082c30c9c1bb8161012d11761818a4e86f311e435082ff0a1a2c3404f80b3016e0ad4142828f10220de423e845d0cf910be26e852101d62474333842f15d108961128be28b47026c57e427980ba09e22c8c1bf1662110a0d4c1a9012d162e51e89cd17e5161e0df81f3001515c63148445054d159e15e82b70166155203cc43b07c60ef403c81be8aab068c2aa4085810a0ae22b2c1df03e6025a299c53308d61f022aac2d9012d154e00189228aa311e41f181f3013d151e5f58197030606240ae8c5c8a8b047c131454396022f645cf429d853a188415b40e58c4203922a0c6eb0781074e05181d28a7f2a5c43c45378726226a29aca9710f90666001892a804f009c0cc4103804e040a1e9c02707a50dbe013836e840b009c102406f804e01ba297c0270eb10016013800480ab009c02a41e1804e0782288c0270e11073e01381ce8a1f009c71344f7804e2b5227ac027196513c60138db089df009c5f644eb804e20f2274c0271b81138e0138d4483a7009c0e94489804e31ea238c02718c911be01389e288db009c297446b804e1b9221fc0270ddd10ce013878a8853009c3d44423804e1bd21c5c02707151036013870487bf009c5ca43c3804e1e921e0c0270de1055601381548747009c57343a195b225a2167c1f3037d0836369820c80af31146108481084210ac030870c802f1a743508aeb057a0aec5e582cf054a005c02b43918e921bfc02e8139027a04240548adb06ad0e1e28785110cf90dce00188d686c7077c04b433f892e3332197c0af0d150c3635b86bb02ce1a743594215816a1a2a002c6830009063e30c8214831b063c0c6421b804e086a063c681018d0b4627082d083db0db468d413b89c204ea04ac1ed01290c2e34083a286031a0421142f786e20f02164c5670db10ac62b384f683ef159c0fb42ab8ace1552153c5670aa50a2e2b385508503159c24442638ace159200fc58b003d09562c8801e83df07bc00f41f383e6007a0ecc1d9003d07760ee801e83bf077c00f42498a6e007a117c535003d07c60f8801e843b138c00f41eb89d6007a0f4c587003d07962a2801e8397150c00f41c58a82007a0d5c1e5003d06a60f4801e833f151c00f417d89e2007a0a5c53f003d03c627a801e81af1b5c00f40b589d2007a057c4ef003d02960f5801e81131b4400f40878daa007a013c95b0112222401388c308da02d4043801f014a257c05785d712ae18645cf8bdf190502be04d8089111202d404380a512be02bc04380f1003d02d601388c3011222246aa80b48113035c4af814b0111035e4ab80271186026c30c85e708de11c423586931989009e013847f01ae257c018cac50d121b4401840d7804e026c06b88890942021c00f816d129603c626e80f082db11fc4dd40f1810e007c3548521190a1f344e5821c81af009c250802700da252c354809b010e007c2908693043a20c44ab89a70d8102fe3698a96804f009c238846d08d6026c2ca89570c32176468440af9376252a043c95b0dae02ba013c95b12be021c013888909c202f6680801e804f02f44ad895f017e252c56f8026817f256c36889a4817b021c4ad895f003e029426d80b593d6252a057c003123d021e043894b013611c4236846b0b2a176c2028d3a8113029454b895a804f256c04d8027123d021e4af8087003e0a044ad408792b6257c04d8567015e1f344e58089015e1f344d0851512b6257c2b380a508de11c4235809b13e2198c6868086815f02bc4af40898062312422d8088815f11bc235857918ae256c2b380a50a2a02bc0b688a6815f11bc238846b0136027448587b90d36255c30885d919890296369803081131a6c485408788da11c42de4031800600c203fc197081a00ea01ac6350fb61f7c4e5880116dd00c601883a1125500c6495826311ae00c401a869f09320e5c185403581360224131892b11ae00d42a683a7137e19cc636839700fa12fc06780f715022b2c167805700fe061453f81ab09a101fe1b181a109a1015e17b8097017a061201ac54d0d5202bc70f81c500ad00c646b826312562bac018862300ae00ce29c8499072e3332018c2631256387c2a485390dba0e5c40d8031000e0ae4067803500660c9c19287f28067072c19780d71bd900c64958263003e026c04483971c3e14e42a4881b0dba145444188a10382038c49480a5006200cc3ae87d515a100ce350833515c60c34477803f070e0cbc51c83c3001a0be404b822f016a29ea018c81b0d4208641118a7b117a02d440e807f00660034260867b035100be0888dbe80430eac05f401f92de000c49280210722238c0cf86a907360e544568911032e0ac400f859f049200bc164822f101a0c04043844a805f167c16381d702b210cc018829911b6) (q (ReplayFast.packedGroup 6 0x1674096430d886e00b2183cbb900590b8e29086aa85bf1a041d9847109c60c6216dc4050d26186451986ab0cd2104c41242798c322c92101c0630bca137c5b582030855089619e8279044a0e8a16bc02d08360f8216ac2cb059b098c21c8503067d0b2e04781db035e0f3a158c7fd092e119a155c61118690a9e3f481ac854b035c197421581ae0852141c8b3072a22d434d8283054702d409742838da6128431a809b09022a5c4f58879115600b409984e101d6024c17f8b0d0c220fac1cf8a8f0ace1b2428a82190cc220c213fc6b717720d9213ec78f07a509ee130850d0da6007a128c5591a49093e28b84b083b312c424984910a5d003e166800e835307640d4424b9ac22252120cdb3112908de23f8030843b138444a41f384a20a120efc01f1201008634d802082030b2c080419d83720ecc0ce41d3892e08e20cec10f018e156c0ce41a195ca0b5c42741998ca20b1427b417b80be0e8a069c73b078101be069806e82b31a4c0e98ce0826b194c09a8650815302a464340238636008a0a4c1a1012d04d605684f6824b158416a8352816308cc5ba82528073087469c402d86e604d4016812911d2049445b803911c202c42858288816300e4470816d11d100e605888eb11ce004c01c4125826a234c016836111ce02c447582610072211c4fa85e700c6049406082f10e8209ea0a1c23b130e268c6dc4141835e098a09ac039005a239c05885c3026623ac1cd889b072a1a9c4a688b71532211c4fa80c104660edc3f487411b721b3c12c82e50ae504b611b8588824b00b41b685eb00c6098401c848109c202c447588d9108e27d41ca86a701821c8c3a0879704ee10ac11984071532234c64684e301ba0f7c1ad40c18c3217ac4c687dd134e35a4631884f185a109c27840b78476168a058c3730d5202dc47480390162226c06084a1004a11a446a839f158a239c2eb84810b16184435a8e170d3a1a7c5de40c18162226c45b86a9016e23a40168d5511c2139424b854d00760c3469c40b182d21aa405b88e9007227ac060839311a9019622b8254807323a465a8372805b23a4032803900ca02dc01680b111c1030622d814708c615c2032c53511d100b643e802d152e23a2016c87d11ce02dc03288e9005a000c46b80d70182035c279850b136a274c21881af0a0a098a060c09b0d2613cc45b89d70bae186424084bb11a60d7c187839b1136078c6af814f0212014c060899d06860e7c1f082e5029103063ed881f109e280c35540b7860e23aa032c0fb0736226a016c02d11d201942e685d70006235c05b80bb81ae2a5a05bc8e70c6a19fc24084ed025e23ac30c80130d2623846a08cc480cb23a4032830718090196474806511d602c44dd88e0805b23a403688e108fe019401688eb0163004c473406591d203c4347803981ae0dca016c307094223a200fc8cf04fa007c01c8199005a02c44b4824f017625fc47480b7161a0f8424b8141119e00b4127819902b222cc00f824b00ca0c7c38840658456164422e86ad00ca19f205dc63f076e02ea059c39507c20edc35340b1816625fc05880b312fe093c05dc39b07c2056445940b3912a03ac251824b049e08cc4bd81250d4e0edc18f86a10ae602ec1f0841906a20e2445984dd0166148c099812d054604d415e80c1070e0b8209ac2190cc21fa46dc412d876e0c7c350843b088a1e8c15386b8824b25ec1278233025a0e7c1d683af0176128c44a850b0562050409a8b57024a19ec26941358a1612042ef84dd0d3618d404d88711286025c0508423026a12742678557186227c4662883509de1eb42fc85be826b23a403a822b05c20af2096c4a3049e04b41df834f03be142c15884d309aa1424131412d92f6177c05d84810b160e4c0a086111166191447440bb810e02ec1b183e8805b233c0cc827d003e00b44b4812d06a6225409a839f076e1a9c4bd831110e2250c0ef84dd02662fcc41c88310ebe263c3ee850f155904d61db832d0d4d04b64678039026a007c20e8dea805b233c0cc8039003e09f40a1897f016e0d64096859106460c8409a8125050600b41f0854d03ee052a096c0b706a60b7c09a40bb83e6021c1f440b7876e1a9c188869b037e0e7c4bf84a312f6305c41c877111d20e4c459842d03ce01dc0c480b714e605441148ab6816f15340f38de481630edc31f4039919e066417f88e8803f007c0cc402d826a236c01c817a803f09f4467897b003e23a2015c75d0eb61bf44c98d62803f094c17f801f037e158409a822b050a00ac15e801f037e158409a82ff04a608ac1428af10b4a1a9c44a832d0ac204d417f825304560a14015802d00a60d640848679150609fc2eb85a50c420b840ef83e1056a299427081b3054a0b6c4b4813308ee101420a8240803f0bfc1298091025a04d41ab8ab90ff628d4114848d0e5e02dc05880bb0c8611dc26584cd09920af44ca801f05c21ab435883870a25007e31282c908c6007a13fc2ff04a62bba13ec8cf001606620f7c0691bcd05362c183dd05c504fe1df8c36825f1b4c345400b8242304c504800b14221a9c2c1814d028a13b45e68c26823b1004208822d05560e92046c0d70d15002e005827d00d606fc1ac400b811a002c165813e811b0474097824f011a160c09085070b2104be195828500d606fc046812e823b04740df83b707b6) (ReplayFast.packedGroup 6 0x226408e80d701fa004c1df88aa804f048c03688991162179c460887906da02ac44e8039004e22aa055c8b100da22641b68b4b0d52157c2f388c1107e2a64510823302c6035c03180c10155048e45886a90abe01b444c81431696048c44e412589a6135424e82cb04c5048e54c83b7063e288412e812314dd00e643c806d1aaa2262013c06d1132018c18788b1114620fc3498619024a02bc10a87630e8209dc11a82830a2a00e442787e50ebe0884013403987fe00e2141c6190d26054c355840710561d7c0134215931a1f744d38335109e28543554125861e1a4c109861900c6120427080c109d61c8c3ff85190a4a32345b4406d834a01b410a410184860dfa036c8b10506227c03688b50da60404350827b094226dc28588b1090218d41448093115501b64588283113e1864036889d095e0edc18f81250fce352a036c8b1002622ac30c869306d221e4654806d0562352a1b4c3371162004c45581290635069600188a0832b1384392813c81b3065c5e68b1901b103f607e88ab1162004c06b811d824e2d2a07ec11d054a1aa407a80fd0fae036c111883f114622c42f386191696157c1928693032a0de435286a3003611240d2889d061e2b9410987550eb61be44e589930f5e20946168279084e10cc17884e8834b0edc0d24195916209840a181951139047613084a306d20d7c4598ca9114222744d280d70da622d41e280fd01ea0e5408e889f076e06540d243c591660da445089a50da622d445884a3077f32a41df851508610efe349815307fe10f21d7c22301810eb61f985591c7614421d2c3071c990e263b1856e86470c8c1464025804a23320eccc2d0b722a7c2da861b040a16640ec438795a233046c042d9882a1e5453c42d385b20b4c13e43078d3a0c1a101c40504050d7622f84630979020604088b0805b0d740164105820a00b21a7c34f005909fe13f802c85fb0bf401640e581ca00b20ddc1bb00590dfe2a8802c810b0214016429d853a00b200bc0170059049e093802c86f3166c016403f807e00b217cc2f900590dd62d0802c86e712cc01640d581aa00b20cac19500590b1e163802c86cb11e401643638f8e00b20b3c167005909ae135802c85c30b8401642ed85da00b206cc0d90059001e003802c86b32cf40164197832e00b21abcb5f00590d2e5ae802c86072c340164217842e00b217fc90d00590bee5bf802c85df106c01642bd96aa00b20e6c1cd00590aee58e802c85732d4401642b794f600b2159ca4b005901de03b802c80eb01d401642af855e00b2154c2a900590a7e17d802c85370a7c0164295856600b2143c621005901ee03d802c84e70a6c016424385fe00b211cc9a9005908c615d802c84570ae4016407d80fa00b2114c6230059083e15b802c83df0af40164159845600b2068c22900590336181802c819725ec10a8356814f164c3d5402592f60d5c1e580251126029c17588b0804b033435380cb004a137c202858f01d608c455d845a819b0e4c012c8b1079600944be8dd701030bbc70c8d7c804b18fc06583cb004a02046eb834b00e5032e1398966814f224c1e580a71bae2a5a053c3cd0102224c1ca86a7004a0f2c01689f7032e1f1c00e809f01f207bc34280ca810300340538d07019a224c14a81e301e60bfc040857a819b029c2208daf01d604a4012824308d2341c00683cb01a225f434485d705de03343088405005627dc19a8219081d0346012863e814f0f2c4fb802d1bae1a4c06b8521013624fc43683950d4e057410783e10166027c1dd83b911fe01dc59e830f01b603cc068889309ba36bc11c86ab0c22328c15c821906fe029c33087631062056211cc30f07c20e7c04d881f1056267411c875f0d0a0cd410c82868697000c49480eb01ae13746eb852106961154412434b8d261aac308837500590bae4bd82eb152e25ea175c39b1bad08c63dd875f000624a425180e312f608341c98071005a1a9c3508c3517720bac11888ff1b5e2b9457188cd04320de2177ce170d6a1a7434f8c68856b1fac6dc41db8132076c2bf4299853200b2080c10107a10ab60cd82ee84fb0ad401642498d2e322a03fc07f005901ce039801c80ff071403f41138ebe2b92033c27d082d015e0168bab0c46224c02b887b05fe019c547889480cf2eac31186a10d3a02f4357811308ca2d544d4809101320b640fb83e680af2eac311869d017a015c26d821d111a0ab454740578446015c097889480af2eac31186a1110201e41a58057158a225202bc5e7017a098408b85f3151e139428a888d00ce10143cb883100ad01e644a835906b6092409784d911262d341b286750d422eac1b9888d06c600b4308807905f60c0c221437386b627aa1b2c89506b60924449812f06b22d3426c89b706c627ac446435d97720d721b1c0bd09020d6c55487e3005a1f542c6843710f206cc701435b8da609221acc895112602f400188830da604bc13d84a10c6a1204272888d012618444db802d17560bfc03c42c5837e0f8a05ec0bd11290926001888283cb19641628650820b06ac2ba83d9032e09240f281050fe50d5e001892886a3044c43c434f832e29cc163844b0ff50d2600d801100320fe219ec6831acd0cae2ca873318610a1e1e282868647288c12f43218026224a18dc4e513fe0c662e689ba845b08b4208828a825b))))) (q (q (q (ReplayFast.packedGroup 6 0x30b47238d18806702d42a98089074e08a40194089822a01a60448068822b11fc45e80b50aa601444418063044604542eb8929090213840d78e1f120a083618881bb89ca185469c80db07fe2b3a0d7c515049e06ec106418189820afc08582b6819f02d42a9811d052606bc13184390a720cfa00bc261022a088c2ca8929019e06043ee8711040e0aac3088089002e1454028888304bb038c106c1c1070d033e49485d9019e301c3ef8801016a154c1278be50916022200bc261016a154c35c86bb0ce631b42d384bf097a118400b40cf816a154c12782610c221ae435d867318da169c25f807d002f033c00b4181925218d43a0822304c224a402888831b322c043f481bd00a2220c4948595013617642df81810c36184c30887cf1236214c32787110556387c04485150382391c2be418180a2220c07189290ffe20c4111809b0bb2214c60386530fca099c3af8393066a199c5b741418282134a08ac0511b3102d60c080b51aaa22f2083c3a303160ecc09c40b580a2220c2518929016a004c496820d04ba004c49684810c6a041a05ac25d0b2a10142518929016a1a2c106892d0c3204543498a0b0fb6123c233425d925211fc018892d002602d434641078126041c30886b507321aea0fbc07d03dd0606028888282d305a40fb40278302009a0c2c185004d061e0c380268307060c013419f833e009a0ebc1d7004d01de03b802682ff05fc013407b80f6009a07cc0f9004d03fe07f802682e305c401341e783ce009a0f1c1e3004d093e2a6802681e703cc01340f781ee009a03ec07d004d09162a58026844b153c013415f82be009a0bac175004d05de0bb802682b7056c013417382e6009a0aec15d004d0856111821484430cec1124139982204e2105c67f065504661218374801b003408c41fd864a0de20f5c5e504f104b633f812c83bb124412741cb86da0882063c3b3018d07162268024816f0d7c05b403f864a00fa0ddc003041505660018dd0823303d408c40478a9206ea022c045008e168c425408f811e0be403a815903dd034e069824480db0a3c142806d08fd06ae22c82808087010c023827681b3148428a852d01b2009a0c4c189004d06a62ff88ce834b0e6c0138395069e1a9a0cdc53d004d063629d802682cb096423940d9835603620a4c35306aa09640a4414d83ba07ac2bf40a38146073a092c2f902b209f2091c33d0e7d047e0ac826a8233046451b4117800622f2028c051152e045c001892905d6009c0f1811f012e0bbc1f083b90f421a9a08fc4ed000624a41758027017e25f459d811f000624a40f18d9d00e5045e028808f0122000c49482eb004e02fc4be81e309da29dc039839501e60d64353406997ca072c1178c6d074e1ad2028c05100d203ee251820d152d02ee3ef88011a9501fe1618652801f003c24384f680d301fc034801300a101a6001892d128e21d403f8051013602ec07885950bb218d4276868d0b9a136c240840501260f5430886130c3603ec0298069085620143ca879703fa272c4c787dd04a20754082ca550a5d03ee121800b020a056407d8284820b090c005880501a20acc07dc47d041d03c627684b6817723444a3887500fe014410d87e90176240c0d6808c817701fc0288875128e234410d87970bce101426d848108421054001892d09da0484092408d84361e5c2f384db080a12042158061084220c43e7876306be023431c870d01360ab40c68d18811b0d7c10d87970bce136c2028481085620c43ff87630446026c13a8d1304a2184c30d826906de0ecc0bc407f800603c403f808d125901fe05d80510d2603c4001855f035604141ec80f90a2a053c034840502a622f2028c19b00a2059407d807f134903ee001892d09e6078c07d814f092e196a03fc16500fe0bdc353407f80a205940cd84f302460984001892d00fe0b5424b89bb09a2339c08f8c13022e0424241849512060c3c1af809b05de05341f0839f013e0d0c13787631bda263461241658336269404d8164833701440cbc003032d048e02880030246065e6e88a96825f090c1f5412380a2000c2798123125a22f45c7812f05260f5c08e412f81122692091c051024613cc097412391a22a5c27980d70526047408f82cc80a313b4354800300a2048c4918197038a06ac1ec41978d52157a09ac19b026900ee2ba803b0abd048e02880ba80ff035c4d24051952e1aa46a1807f072a1a9c091800312ce002c47c826110c21a4c0288197103e209c4d089cb0f5e12dc31a85d90b2a30c431b855b0269048e3548d4300fe259c1ca86a7118e24cc43080510246065e349839b0d56009c28a81e305f9048e24085e70446026c40f8825104e20a44e587df0f5e1f54616884f04f2100c1728e47162e0e7c1f081b303c6048c2be416385de02ca03fc6a91a8626ec24b807f05aa045c2688ce7023e1254241839505de1a9c0a683e1013e09bc6f6839b007905362c182990299048e2948026823b0c64673407f87360e5401386a706c603ec1b5403d81f6009a01dc1c5032e01fc01d83fb01fe01ec16384c5035200f416940fd839211ec09e40c1838a009a052c0a5004f009c45940ab89fe13dc32c406d85ba097a01cc30d0b060ef414f83e2804f009c01c88ab00da22646aa853e807327ac013c027116a1b4c0d240278d52157c01388b100da) (ReplayFast.packedGroup 6 0x11fc11b8875128e25ac44b826b09ba04cc07585e5080a120466b806b085610840298417051e0a343c682190466094c3b9813512060e241ce406b81d61e7c077879680cf004c01280030002019c4b5889719ae225c075813309ba251c43a86350bb200c412184050902024c30d8613011e240c048806b0d4e0bcc05fce23063e0bec0f3844280d7137404d831101e23084622806a8123017c0e480fa811f120431a80930c2203ac26e8337011e02fc0f782190235019e00180310da60c0c097839f0366019c4468baf0a2a2b443e687d313961ebc57c8d4b0d2226da036c225029d019e00180310da60c0c09781a30c6a019c0b4809100da0f241558481012501b613d871080cf1b4c09781b306060e7c2ec859504860a4c14481e70d4e15545f9883910621bfc3ee835702fe01f454781670d6e0a540368bab00a613740998af28027000c01882430002250c438896903be007c4bf889509ba030c01284050bca335c12080eb061e019c28a85170a3e03c408286a70026086408d839d0c620462009c1f7000e114c0098288823709d41ce861302331de4277410589021a04610830b0602353c2b6805f01f704f45e3842a81e303ac41c883101df1d7c4c787dd0a1e358a033c0eb0902179420284dd0d022a7465e87b10f761edc3da805f133a272c0ce879b0f5e1f4405584210c8e019a061c9690002225426e801f03be21c44a18003004a18d42408cd70126184c12080eb011e13bc3bc839d017f0eac082408f8c6a120404986130c3610142ec859509ba1a0425c8cbd0f621eec02f89a11396067431b806b84a211ba009c15f093a2ad470f856303da079c1ee809705320e12000c051000225a400980248003000c0188001119e02fc468400180d600044b481590941000603580f1080a01ac17b894303be25fc0128281090200042918aa10f6e1ed43cd87af0fa210840e18bb10b0215e420b8191059d000600180310486078c1f0800103c60dcc04f83b901f201dc08c81ab0311000612181e307c20e7c240828110e2250c202809b0d4e023c029842b0f2a1e5c3b689cb131e1f74610830107e6092462281d50186000410f81d88187075434d80ef01862a7c113852e811f078c04780f9028a0ab408d820e811f0934159406b832e142c2ed8595000600c417b809b080a01ac01284810c6a024c69d861b0c2601241f880fb05a613b41ea808f0a462a843d887b513421f4431b81c317ce15e2047c6350902024c308824303c60f841cf81050d4e027c03b808f05762012082c595080a026c2ed8635090234ec1f880490126184c30d869b056a0c2c11f8831131e1f7418e81dd020901ae20285db0b2a000c018824305ee077c012841d090201ac0768523154232f43db8053132626ba035c00b0486078c1f081a700a601ac215809f0f2a1a9c4e58dce85ef136c0cbc19712d1034e2b78c4501a50bae69c8457067d03a625180030062245c0744157887e14bc3988157019106c64b484d903610a261f583e303ce027a09fc233027d09b607f80f7003907160e28892833306e40e485770331099e09e813700be04341c5870e847705cc1c2420781fe1fea0fdc36d0ffa1ffc4ce8045075d07ce0c68c6882f3269c3ee826c82c30334177829f02b605841078026818b05e4062818a8247225c572875d0f3a2e7c20a8288816f0c3c1b685e70446165411d81bd03e602dc09584a7092e139409141f38b2a1d8c3b387dd0df61eb40fd8206837b08ec2ca830f0bce088c5728b390eaa1d6c4d08993037a192410341db8486099a0a7c19b109103a627382bf01d2076c0a7857b03e6160a16ec1df04820e8457142d581d20afc14742d380a2077a0d3ca3f0645064e53288db032503e607c81a6859f1c343c783d303c9083e03d87fa83df07bc107807700f611f4263419983321962145c22905150b3602386b517520a2a0dbc6b5036e1ada165cd510b690b1e0af8452858b165425a85b2857b394419442a9852621fa145c287187502f605e8896845b000c018c031125501be3ee898f0cd2124c506806e817317a42f2802480eb01d405c84ed029d01d603b8189004e057c0ae828b057a01d416240f383c60f84177815b070a09cc1548027030a03e4079822c858b09cc116417d83ce075c04f82ef07c5033e0ad80ce80d303040be803d00d10ade052836480670c9401941f7845207da0f6c15f03da061404f82af855e0e12158c19f0d750a0e18682cf05050ab60f18189028a009c0cd8a7e848b091403e818885270c340eb81e705de0b12142c1e7012d0a0e1f183e5053e1592140c5e512f501d603a846308b210940f7427d80a225fa13cc07700f6027c1a58805064e05741bb426f82ba2012135c311061e24642d2890280d309ac03442398d721a7411c426b82160622134c0110692006c00c83fd08ed099e0f183ea84bf089435d401788b6005a04ec22f013907b603b8184826b26344c78a570669033e0c282a9070902d601e843080d300f406084c4807718d440f88271342272c3d78637186204d457c403384e600fc0af838c80630e5c05a85530d16005c6a1803a802f02d42a984e5006201a400b80cf117900a631a830b107220d43b587ad00522922018c033006106be24b811586ba0cfa044c4e100c6088c2f380e3038207b455983870e461cac29387dd0fa2)) (q (ReplayFast.packedGroup 6 0x147c046898d0fba0ce419a80e10409023604d801d0e8220c46228c21011a0f841cf81bf014208f2046c2e505de04fc3674087803a128c0118013112a000c018897f00ee24044bd85e701aa1a9c34d809b10e2250c26d84050902086c3cb87cf106210ac0268581188a01840e7407792f6007425180230026250c037c871003a086c153808c804701bc6aa801d064201440378023112a0074657897a8047000c011892a80df128c000801c80470074354839b072a078c16483650d4d007600e80030062008c343896880cb01444b44023800600c4011806500de01dc07d82a31bf901de0378065000600c401180770736035c0528293025e381443d407780de0194001803101ae008c1af836d07360aa2037c05100cb01bc0328023003e0902037c02300ca22541308d6080cb008c001803103e201944bf8087061a04640d440658736019400180310c7e07c446782fb0486030c1dc80f902990196001803103e2008c2ff81cd0c7d008e0328051004501960118003006207c404e806f00ee02544bf869301b2029c032840502a5029e00180310046049c04e4095810e067c15881ed05c101de1cd8003018200c2037c023000600c404e81f1119e0d94121811905f625fc04f839b00ee030c04a80f903d201ba04ec6a7065a000c01887110201008e00180230062035c04e82b7014d015634986190d5620ac412875f0fbe0d1419a40538bce16cc3ef88010fb6026c4e5880b06260c54297863116dd00ae06782ee8047008c0ef8d551129008e4a1889500a61a4c354809d000600c402a80651cee03ac01185e715ca1d543ae875b0df2267439489930f5e20941a3884f18c61aac25580a8804700740018031013a0154053830f112a03ac1b880530d5239dc032833710e2250c3498281080a137c07882db0056147429582dd0672008c3d887db1ac5008e10f8681017a165c64d80230fbe200405640bd8a5e055c06380c8814f18fc0294055800600c404e80a506ca0152037c189030601f403d815d02be114c08d87fa80ab1a9c0658317017a014c3498213194e179c130868110e2250c44a85f3080a137c16d851d014e080c1d48763131e1f740378054814f329c2f383170d021a4c3ca87970f3a008403780a6817b000c018809d014a04bc4674053817a000c018809d014a040c06b812f1aaa014c4684103800600c404e897f0203021c0cf8264813b0e6c04e40fb81ae0a0a04ec0bd0e223554001803101f6027408088d1051608bc00b409d800600c44bf82e1010e027207dc003006203ec080814711a103ee001803112fe021c61a40c183ea25fa054c4ff020e11ec054813c815f01f408140ad843e0824373852f07a618c41248c230ca202b423840698a5e1b9c1248c2305e211c200ec22d003a07c40a08068807f19cc24c803e803b050409c801d0526019606b897a803b043c31f813911fe050405280c101f625ec0a280d7015e036c07f80f700ca0e0400e867303f904e60a0809b01f617a40878693079618641ca86a702720cdc0a58987009318d43ed87df071e272c400804916dd052e1db82b9014a030407d8261054a17cc0a58245058e060a0a5c3b7057203bc13984a9093e14041c28643099205dc0d7829f045504e608780fb072a1a9c0a083cb028a036c07f824701ee052c1b681388297013c3fa4145814a03040c4818300ee056c04f82d6827303ec349830f042618640608223013617a435484a315ca1d543ae875b0df2272c33787290df6264c4128c2d1562318c35583ff070611b427d8b170766088409c84d91a7105061cd810e826b2a3c5d480e482371a8c01f4115897a045408bc10b0461019625e8065199903ee07d811701f6046c46888cf01ae02bc1cd80c1014a0bac12a411b810e052c5d4828b0d750466043812e81f7000c07d8031021f043c043832f02960992087c2a512fd04160c48245020734a413c40fd81ee03fc40240fb8062090c1cd8395018202943538101018603bc0c1818902ba083a077c0f7040d030e01982bb0d4a1a8c03e8452816303dc07f87f480ff1414033c141099d000600080130d26019c01288bf1086231c43d861905c6137409980eb0136207c4158827085e32943a789cb0dfe1ebc113821f0b5a10242488493005e03f42978b8904920b0c611406780261aa4000800300620094033807f11f202c42d2890e8163179404d86190d5218d46a587fd121e26840588a9880ff009400080030026019c44681331266218430c86930bca120403584eb0a32149403f80e701ba07840498631078608242d9808b0fb5024e30c86510ffe0ccc5ff407f90c224cc27585250a3213842f2807f0c7218c421484330f1a105c0478471084606e408781c6811f138402f81c917ae0b4203fc4e109021794187809b0c321a4c66286510ada1ff440489cb0ebe1bfc36482a115c604dc09e83b1043e05ea035c4e109021794187809b0c321a4c2ca86351a9600ec66287fd10121ffc35584270ab6268440586ff0fba15b431b8dc30666099a033c09b0c321a4c19082e309ba04cc075881f10562094413842f194a1d3c4e586ff0fbe1ebc2d683ef081212442498c11005e03f46a7810300fe1b22009c001000600c40098025119e2344463887b0da6335c029c307036e1a7c145825f1875004e00080030062090c009802500ce) (ReplayFast.packedGroup 6 0xf2c1ca86a71442042424080610fca1f7c37f8801027607ac0f282f480c3009455883ff0661013e0578075031200ac07e8273045500fe1db80be8077087c10486ed09e900a6017812900c200ec027890312fe25f44688dfd00d2009c02d84e5092e00a2013c243015e0a2415d80fd004e075c0f383dd012e0a6408f826f0709009e12182bb007e0f840138435077605741be8125080101a64bf805782da2342027c02f00c200ec02b8901117205b471c824311fe0dc4144804f016201a40eb81e707ba025c14c838502e6057408f87f480d31864349803f07c214541cf8a250d55015e017803b01360f2c02b80250b2a0d842ec8069008a333c06f406986c20074009806a80af00ec012802f00c200ec02b8e1100d2075c0f3809f012e0a641c2817102ea1852034c07301fe03dc03484e50662042c0d783f7030a09cc0ad82ef045501a630c802f06c20074349806880e718640178361003a1a4c01f80698a2a1aac40f899d008a13aa02bc8cf0c7e090c00e82c9051100ee01780610076240c4bf897d016e25fc111897d0bce0074481836700ae1a6c1d584e5092e074c3aa87950fb62d0c5d0807e80af25fc4be80130d4e01a402b81d703ce027c04b8299070a05d414b4069920604a400e80db0245015e0578105048a009c21a8d2902b6111c17783e106f6397a01dc02f00c20f2c034803b072a1a9c01b807500ae03fc07b807280af015c037407583ae079c177809f012e0a6411d822a80df00fc12281f280af0a6c272849709820afc08b403b805e1a4c1ca803b009e02c4037403b803a18642f381fb04b6088c1b68693061e084c01d85190a4a015c57280db00dd015e349875500ae2674022403f830606240ae807b0216161401f84c28077179c30c822306da00ec0bc8741008501a600e83950d4e0b240be836480c3004c00e886111f225ac4b380010d020d9c34986190446179c18781fb0426096c01d85190a4a015c1d781cb15ca35a43b18741106201a424482df046a04ac2534057803a1d543ad89cb132613a4616843280770d9c349830f0426179c11186190d020154355817901ba039c41287630e821f7c24482df18c60882017c03b00ea00ec0178057112e00743498013111a225444986191a961ff4272830880af020c01dc057005e0f2c0308077112e21fc349883b0b2a225444981430c32176401d86ab072a1454123861480ef00bc028801d013a014c03b88cf0592076a03bc051028625ea030c01311f225ac009801d12ce050c000402f805e018403ac07500f1018601780770106225c44a8061010e0e541234087912a224c349806e810700741498051059101de0098065111900be0178057807a01d444a835b00ae09fa03ac03d049e02d2036c5e7034100f6354801312d205645d7830700d900be017801d000200f444a806182da21ea01ec01d0002014401e80e9119d00be017887100a220ea017c01300a60c3c1af809d0d26088c04d801d072a1a9c03a81e300c217a426c802f00a200f448b81a5048a01fc28a818d06921a8c08d897b1cee0b240b0805502a608541f384070ec60e7c062402f86be004c4b38619006200ba03ac6930026223444a8893048e01be27284970c2a130428a83ff02a50186030805112f501860f1835f0d26088c00e85e70c321204018802f00a200f40d282450a2a06340a981791042114c20188310ab2156c2fa8c42805f0d7c18786930426078c00e8223072a1a9c0098969005e15642ad80f3073e027c03a80db00aa2b942928755139608f2029c90100a221fa018c5e7003a0bc412d806110121d24581402f83c6004c00e896901e60e7c04f8b1700ea20e406d811280471ce4206805d05e2020a009c4a300de004c02881c48027023401787110946000c018806f00ee1b4c01780ed003a148c011801304460aac672402f803a128c01180130bce01bc111809b000600c404382930da621d44a380a109ba03ac1b68d03081200bc18883350eaa1d743ad89cb0e521bf44c98094805f007405084dd0946008c00985e700de340c205840906da03ac0018031010e0a4c369894710ea0cdc11186a7153228841198109005e028c2cb86970c2630b402987e50cda283a051c36d078626ac19a8b390eba0dbc3948c1c805f021c353831f003a128c011801300de02841b680eb09ba000c01882930da621d419b85e70446026c34c8517185219843dd872310620e4401783ac8143000c018806f010e0a4c3698076813b09f444b4087803a128c01180131aaa021a04acc4518422c2c6148c2d08dd023600e84a300463554009408780de000c0188077010e0dc43698307011a2a5c02b408d8d6e066c15e40878da60c1c3538071024e0d4203bc06f0046014444b406f803a128c01180131aaa01dc011889512fe000c018806f01aa1c42037c023003a128c0098943120201bc4bd407789460074011801310e2250c10d801d0946008c0098895000600c44bf80770bfe25ec2f380d50d4e026c43889430f2e1ffc4188c21010e145c28f84db080a1204215827100c2353c6894087804625fc44a84a3000600c400e801300ee17fc06a86a7013620c4610897b188a1f3c3cb85e710e2136c20284810b02028c2154077912a128c001803103c600740118013044625fc438894300ee240406a86a712f60c442f380870a2e))) (q (q (ReplayFast.packedGroup 6 0x38c1b081c1061e000c0098137027a06d44ed810d00be078405588090ebe00ec571400f87360012006c49709ce04840b784d1082a155c56689c71861002e00584e70242003429881d0800b08b400980051266250c49f800f128e1864028888507ea0fbc1f8801d017213845d3400f849e1b4c5478ba902ce0bfc1838229001300641f64005803a00bc0078005007a0024127802902660c4404d802b10e2007c2f382230042008c6de89c10fb61f9417482f11342272c3af812d18420a846b48540804716542f3809b0622007430886b90ce6009c6108022804f20e4418875f0fba009c19a40238c26186c31a85e70d3600746228c3104a2391c5f38bc50cae017471b88088043003c002802b007a007c00485e7049e0994438809b00520c4434d802f003a04cc19b80130042184417086ad09f212641e380ef14ca0ffc42787db0fca1f7c4e5875f0e9220046108c45054235a4011825b0dce0f042cc808a8043003c002802b007a093c35c86c300fa19d400f826100520dc4010402b8da60a4a013c0db059500862f98021019a0a7c22140218d721a74338808502ca08e2002c00f005e00f41278005004a0d9c010402592021b4c09a4021803a003c0048005007a00a434d824f005e1a041d58317042600843088229050e00944ce876d139601141d4856f14920fcc1248031046a04340aa40258bce1d543ed8ae500da213c06d867307fe064a010c01d194e0eac130869b151e1ae433885f3095a0084270806305b100264bd86d301010016007803d0056001407289010da62ea2002c02f001e00f401480250bca00ac308801d026600140048843046e21c2002c3ab062200745f9858b1072121c3af876b05420012004c00f007a00a41d5802f004a007409985e500560a1c11486110622026c35483cb090200243aa87950f9a1f6c3fe82a103ca00cc41c876b004d00ce00e84810ca218c432c81e509c2004c61083f300d213dc299847b089e36ea004c01d090213841d5869b133a1db44e583a90ade2924622830106160fcc1248233021a155c31782690efa054464882010012034c27880e7012100ae00e800f004a00bc01e80290d360dc4127812900262a3c35c8901119e19cc34f86c3048601f40fb82390456034404c829101de0a0413181b10986061c24083ff02a2270c64884d70ede10544cb4029849e0f2c35380710d42005c70f803305c203bc0f6815f07ba0abc0c340278ade07fc242400f805e0074007897f12fa026c015802711a2088c014803501760b12014c0290026003c4b5897f005e25f404d802b004e234411185e7003a04cc43a84e100c6120401a80311cca0b94174803f00b61a6c18884e5092e06ec21a807f0bea10541828b9f036606e43ca879f0f2e0f843b689cb0ebe1f741cf8d6918c60fcc0aa4035803a003c4be8481005e00a44bf801312d6026c015802711a2018c27082230bce04cc43a86110c36184c01a805b0d360c442728497037601fc20a85430c92391c4f8403585e600d415c8434804f0074009896b004e05b402d86350d3613842408e01023900ae007897f12fa0074015803711a2179c1118043058a1f7c400848a808700a4009800f12d625fc4be802b006e234411185e70a2a00bc00e813309c2018c2408e6505ca00fc106805a807f0bcc18f803e806f026c00e801312d6009c02d85e50d3612040b6863505ce3312015c5150052004c007896b12fe00bc00e897d0266184422886130a661a642ac84fd0056234401a805b0622088c2f3801d002625ac2708063090206ea01ac2f3009d00ae009896b004e016c188820b02d9003e014833707961a4c007802b006a010c1ca80370c32284c4c340378d4e0f2c19b8035006e0edc18f8075042d00d62ee867f0d26004c43089670c32261c1ca80348087003c01585dd0cfe1a4c01483370796010c30c8987072a0122021c0290a2a0f2c1ca86a706820edc01b807507c100ae00e802f002600ac021886109d6259a021c02b001e00743498029066e00bc1e5809b06da088c1ca80610c32179c0c780550d5605e43ea80dd01ce20943a087ff10621f7c0218b6f18c618e43738e45004609dc098804c80c31a9c1e58037076e0ae403a8a9900de095c136402b805214541ca86a7076e2a6412c806103ae00ac0594061850a058a01fc3e103ce0522007c01d0d2600a41e580250136186403086ab103e209c41489a113961ebc3ea803f0b2a176431a8d5b15f228f406f8653009a003a034c01d0b02079432c81c9058213da01fc01d005e009401f84ea80c300a40128619003a026c349802f00c2176431a8569004a18d42ec8595003a186404d869300d1018601480250c32007404d8693005e02e427080610b2e18c4034c06909023312034c01d004a04cc30c856b0ada19440498809072a01aa030c01d005e00a4270803f003a1464292846b0ea202e428a8025026618641e58073107220d437f87af072a01840cc86a7066601a201fc843007e18fa039c01d0a32149423587510786145403980dd04120182039c01d0a4a146421f877b004a04cc30c809b0d2601cc58b8e3b072a009419b83cb076a06e42a2811080e70f0c3c7801d01720094099809b0ab615ac2b6841700e6023c237407383ca3114404806b8d4e1bfc034cc2b1441018600f801d000202e401281330c32) (ReplayFast.packedGroup 4 0x1c1af82230bba25ec0de81ad0fe21fa43f787490fba1f542408a6d0b6a107c0b54007800608b400988cf0486005c0038895083a245c27382d503f203d40688059053a11f41088114800f000c00b897b0bb20074438809b000a04a40e0836101c60084353821d000e1c843aa87cd0ffa012c4ed8ae31aa626046a5810d043e184c29740218726001200bc34d0009000e002801d0006212c02988ff0266022423a890080070014007802106be008c0138711045a1b4c0288003000a00743508017005a0bb428a825c804f0144002801d12fa225c0718122804700143888023112a003c4bf86a1008e125c273855d067e07e40c08210804725ec438802106be0014044801c80430014388800f0042015c11686d30d4208dc1664021919e0dcc010889503f203a2010c00501c60d8400e81c10136003c4bf897b10e20a042708481000e1c843aa87cd0ffa04dc09e81b513b62b8c4c08d53021a017c10f8d4f18c214ba003c01d045a25ec240800501c60d840e088cf048621c4001899d00422b440ca87d90fa6017c3af819d0f5e2b8c05582190c22001c1088e1e8043272c4ce801d0902138400280e306c2070418785150a4e146c70f861100421c8c393872b131a1ebc3e882a115c6194468c80ad0d8a04340c54021933a007424084e1000a)) (q (ReplayFast.packedGroup 3 0x140108003000e001400e836d073621d4044897c801708b400180150016225200ac8710006001c002801d06da02244bd4007803e00540034017908a08b200ac01d0a16139424b807f00ce10e419f4007845a007c0b6800f139d000e0098003002a001c446401580260192003c0130006001447c801d00020d7c4b388610111000e0028003000e0e6c4814007920208b436983a50049000e001822d000e014400b8015000a0d7c1cd897d112e038c0de4017845a014400b80158da62ea41838023003600441a4801907f60052011c22d0452152454740218736027200bc051000a0e6c18d88d0800f000c2ca8005003a) (q (ReplayFast.packedGroup 2 0xc009800712d208b400e800112ce2184002800f02b200e4446836d0111001e00380170029001e0058003000e0984002801d10e2003c4bf897b001a22541258088801b08b44bd80d50d4e1a6c006400b8006001c1168005003a002c02880150da6008c03c8ba9060e006c008801906da31a40208088802b) (ReplayFast.packedGroup 1 0x13045a0004499894300061b4c0118ba9060e006c00880088007000400789468003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h22 h26 h30 h36 h43 h50 h58 h60 h63 h64 h92 h100 h107 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),(R u36 Z1723 36),(R u101 Z2732 101)⟩,⟨⟨(R Z296 u69 69),Z3944,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1003,(R u36 Z2028 36),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z489 u90 90),(R Z4047 u60 60),(R Z489 u90 90),(R Z489 u90 90)⟩,Z1220,Z2299,Z3376⟩,⟨(R Z699 u94 94),Z1489,(R Z2461 u64 64),Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z878 26),(R u36 Z1839 36),Z2788⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,Z1067,(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨(R u107 Z529 107),Z4069,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u121 Z1276 121),Z2341,Z3432⟩,⟨(R u71 Z736 71),(R u63 Z1557 63),(R u121 Z2529 121),Z3661⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,Z935,(R u101 Z1898 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,(R u7 Z1135 7),(R Z2167 u122 122),(R u63 Z3227 63)⟩,⟨⟨Z579,(R Z4096 u120 120),Z579,Z579⟩,Z1363,Z2368,Z3509⟩,⟨Z771,Z1590,Z2618,Z3742⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3921,(R u36 Z160 36),(R u36 Z160 36)⟩,Z970,(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨(R u26 Z450 26),(R Z4008 u22 22),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1175 71),(R u36 Z2241 36),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z637,Z4129,Z637,Z637⟩,(R u26 Z1397 26),(R u107 Z2415 107),Z3572⟩,⟨Z795,(R (R Z1653 u92 92) u94 94),Z2654,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),(R u50 Z1729 50),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z314 7),Z3949,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1019,(R (R Z2058 u100 100) u120 120),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z493,Z4052,Z493,Z493⟩,(R Z1232 u120 120),(R u101 Z2313 101),Z3386⟩,⟨(R Z704 u94 94),(R Z1496 u94 94),Z2482,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,(R u36 Z1843 36),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u7 Z342 7),Z3970,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,Z2126,Z3158⟩,⟨⟨Z546,(R Z4075 u120 120),Z546,Z546⟩,(R Z1282 u90 90),Z2345,Z3437⟩,⟨(R u71 Z745 71),Z1565,(R u50 Z2548 50),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3902 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z944,Z1905,Z2863⟩,⟨⟨Z410,Z3992,Z410,Z410⟩,(R u7 Z1146 7),(R u107 Z2205 107),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z595 u92 92),Z4100,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1378,Z2372,Z3515⟩,⟨Z776,(R Z1605 u127 127),Z2630,Z3754⟩⟩,⟨⟨⟨Z181,Z3929,Z181,Z181⟩,Z976,Z1958,(R u57 Z2926 57)⟩,⟨⟨Z455,(R (R Z4014 u22 22) u60 60),Z455,Z455⟩,Z1189,(R u107 Z2255 107),Z3321⟩,⟨⟨Z652,(R Z4137 u60 60),Z652,Z652⟩,(R u26 Z1405 26),Z2436,Z3578⟩,⟨Z799,(R Z1657 u92 92),(R u50 (R u36 Z2663 36) 50),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z849 65),(R (R Z1761 u100 100) u114 114),Z2753⟩,⟨⟨(R u71 Z321 71),Z3955,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u57 Z2070 57),Z3105⟩,⟨⟨Z505,Z4058,Z505,Z505⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2322 101),Z3401⟩,⟨(R u7 Z714 7),(R u30 (R u26 Z1501 26) 30),Z2487,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z916 u90 90) u114 114),(R u37 Z1876 37),(R u63 Z2808 63)⟩,⟨⟨(R u71 Z361 71),(R Z3976 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1115,(R Z2138 u58 58),Z3198⟩,⟨⟨Z561,Z4084,Z561,Z561⟩,(R u26 Z1302 26),Z2353,Z3446⟩,⟨(R u71 Z751 71),(R u63 Z1571 63),(R (R u50 Z2562 50) u58 58),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z950,(R u37 Z1913 37),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z422 65),Z3997,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),(R (R u107 Z2219 107) u123 123),Z3302⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,(R Z1388 u92 92),Z2376,Z3545⟩,⟨Z780,(R u30 Z1609 30),(R Z2644 u123 123),Z3760⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u22 22),(R Z3933 u60 60),(R (R Z268 u5 5) u22 22),(R (R Z268 u5 5) u22 22)⟩,Z987,(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121)⟩,⟨⟨Z462,Z4036,Z462,Z462⟩,Z1201,Z2262,Z3325⟩,⟨⟨Z679,(R Z4150 u60 60),Z679,Z679⟩,Z1447,Z2442,Z3596⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z864,(R Z1814 u100 100),(R u50 Z2764 50)⟩,⟨⟨(R u71 Z330 71),Z3960,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1051,(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z522,Z4063,Z522,Z522⟩,(R u57 Z1250 57),Z2332,Z3424⟩,⟨(R u7 Z723 7),(R u30 (R u26 Z1513 26) 30),(R u57 (R u50 Z2497 50) 57),Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1891 101),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z366 71),Z3982,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1126 u94 94),(R Z2143 u58 58),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z570,Z4090,Z570,Z570⟩,Z1346,Z2361,Z3500⟩,⟨Z765,Z1581,(R (R u50 Z2567 50) u58 58),Z3713⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3913,(R u36 Z156 36),(R u36 Z156 36)⟩,Z961,(R u101 Z1933 101),(R Z2885 u64 64)⟩,⟨⟨Z436,(R Z4003 u22 22),Z436,Z436⟩,(R u71 Z1169 71),Z2223,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z626,(R Z4125 u120 120),Z626,Z626⟩,(R (R Z1392 u92 92) u123 123),(R u63 Z2385 63),Z3566⟩,⟨Z788,(R Z1631 u64 64),(R u50 Z2648 50),Z3764⟩⟩,⟨⟨⟨Z289,Z3939,Z289,Z289⟩,Z995,(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121)⟩,⟨⟨Z477,Z4041,Z477,Z477⟩,Z1209,Z2276,Z3333⟩,⟨⟨Z685,Z4160,Z685,Z685⟩,Z1484,(R Z2456 u64 64),Z3604⟩,⟨Z808,(R u101 (R u65 Z1698 65) 101),(R u37 Z2706 37),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z825 1),(R u50 (R u36 Z1724 36) 50),(R u101 Z2734 101)⟩,⟨⟨(R u7 Z304 7),Z3945,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1006,(R u36 Z2029 36),(R u57 Z3014 57)⟩,⟨⟨(R Z490 u90 90),Z4048,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1222,(R u101 Z2304 101),Z3382⟩,⟨(R Z701 u94 94),Z1490,Z2464,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 (R u26 Z879 26) 50),(R u36 Z1840 36),Z2799⟩,⟨⟨(R u7 Z339 7),Z3966,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),Z2117,(R u121 Z3149 121)⟩,⟨⟨(R u107 Z535 107),Z4070,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u121 Z1277 121),Z2342,Z3433⟩,⟨(R u71 Z739 71),(R u63 Z1560 63),(R u121 Z2532 121),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z938,(R u101 Z1899 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z387,Z3988,Z387,Z387⟩,(R u7 Z1137 7),(R Z2168 u122 122),(R u63 Z3230 63)⟩,⟨⟨Z585,(R Z4097 u60 60),Z585,Z585⟩,Z1364,Z2369,Z3510⟩,⟨Z773,Z1591,Z2623,Z3746⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3922,(R u36 Z161 36),(R u36 Z161 36)⟩,Z971,(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨(R u26 Z452 26),(R Z4010 u22 22),(R u26 Z452 26),(R u26 Z452 26)⟩,Z1177,(R u107 Z2250 107),Z3317⟩,⟨⟨Z644,Z4133,Z644,Z644⟩,Z1399,(R u107 Z2421 107),Z3574⟩,⟨Z796,(R (R Z1654 u92 92) u94 94),(R u36 Z2657 36),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),(R u50 Z1732 50),(R u101 Z2742 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3950,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1020 u92 92),(R (R Z2060 u100 100) u120 120),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z494,Z4054,Z494,Z494⟩,(R Z1233 u120 120),(R u101 Z2316 101),Z3388⟩,⟨Z705,(R Z1497 u94 94),Z2483,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,Z902,(R u36 Z1844 36),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3971,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1106,Z2128,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z548,(R Z4076 u60 60),Z548,Z548⟩,(R u30 (R u26 Z1293 26) 30),Z2346,Z3439⟩,⟨(R u71 Z746 71),(R u63 Z1566 63),(R u50 Z2551 50),Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3905,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z945,(R u37 Z1906 37),Z2866⟩,⟨⟨(R u65 Z415 65),Z3994,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u107 Z2211 107),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R Z596 u92 92),Z4114,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1379,Z2373,Z3519⟩,⟨Z777,Z1606,Z2636,Z3756⟩⟩,⟨⟨⟨Z184,Z3930,Z184,Z184⟩,Z977,(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u26 Z456 26),(R Z4015 u22 22),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1191,(R u107 Z2256 107),Z3322⟩,⟨⟨(R u30 Z664 30),Z4138,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u26 Z1406 26),Z2437,Z3579⟩,⟨Z800,(R (R Z1658 u92 92) u94 94),(R u36 Z2666 36),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z853 65),(R (R Z1762 u100 100) u114 114),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z322 71),(R Z3956 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1044 u5 5) u22 22),(R u57 Z2074 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z515 u43 43),Z4060,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u57 (R u26 Z1244 26) 57),Z2325,Z3403⟩,⟨(R u7 Z716 7),(R u30 (R u26 Z1506 26) 30),Z2488,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,(R u37 (R Z1888 u5 5) 37),Z2810⟩,⟨⟨(R u71 Z362 71),(R Z3977 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1121,(R Z2140 u58 58),(R Z3205 u122 122)⟩,⟨⟨Z563,Z4085,Z563,Z563⟩,(R u30 (R u26 Z1305 26) 30),Z2354,Z3467⟩,⟨Z758,(R u63 Z1572 63),(R (R u50 Z2563 50) u58 58),Z3708⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z952,(R u37 Z1915 37),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4000 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),(R (R u107 Z2220 107) u123 123),Z3303⟩,⟨⟨(R Z620 u5 5),Z4122,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1389 u92 92) u123 123),Z2377,Z3550⟩,⟨Z782,Z1614,(R Z2645 u123 123),Z3761⟩⟩,⟨⟨⟨Z284,(R Z3934 u60 60),Z284,Z284⟩,Z989,(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z467,Z4037,Z467,Z467⟩,Z1202,Z2265,Z3327⟩,⟨⟨Z680,Z4151,Z680,Z680⟩,(R u30 Z1449 30),Z2444,Z3599⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2699 u100 100) u114 114) u120 120),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z866 26),(R u36 Z1822 36),(R u50 Z2765 50)⟩,⟨⟨(R u71 Z331 71),(R Z3961 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1054,(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u107 Z523 107),Z4065,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u57 Z1251 57),Z2333,Z3425⟩,⟨(R u7 Z725 7),(R u30 (R u26 Z1519 26) 30),(R u57 Z2499 57),Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R u101 Z1892 101),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z367 71),Z3983,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1127 u94 94),Z2150,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z571,Z4093,Z571,Z571⟩,Z1347,Z2362,Z3501⟩,⟨Z768,Z1582,Z2594,Z3715⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3914,(R u36 Z157 36),(R u36 Z157 36)⟩,Z964,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨Z440,(R Z4004 u22 22),Z440,Z440⟩,(R u71 Z1171 71),(R u36 Z2234 36),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z628,(R Z4126 u60 60),Z628,Z628⟩,(R Z1393 u123 123),(R u63 Z2392 63),Z3568⟩,⟨Z790,Z1641,(R u50 (R u36 Z2650 36) 50),Z3775⟩⟩,⟨⟨⟨Z290,Z3940,Z290,Z290⟩,Z996,Z2011,(R u121 Z2944 121)⟩,⟨⟨Z479,Z4043,Z479,Z479⟩,Z1210,(R u37 Z2278 37),Z3335⟩,⟨⟨Z687,(R (R Z4162 u60 60) u120 120),Z687,Z687⟩,Z1485,(R Z2458 u64 64),Z3610⟩,⟨Z809,(R u101 (R u65 Z1703 65) 101),(R u37 Z2712 37),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z827 1),(R u50 (R u36 Z1726 36) 50),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z305 7),Z3946,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1017 u92 92),(R u36 Z2030 36),Z3095⟩,⟨⟨(R Z491 u90 90),Z4050,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1225,(R u101 Z2307 101),Z3384⟩,⟨(R Z702 u94 94),(R Z1494 u94 94),Z2471,Z3617⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 Z880 50),(R u36 Z1841 36),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u7 Z340 7),Z3967,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1075 u69 69),Z2122,(R u121 Z3150 121)⟩,⟨⟨(R u107 Z538 107),Z4072,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u121 Z1279 121),Z2343,Z3434⟩,⟨(R u71 Z740 71),(R u63 Z1562 63),(R Z2537 u114 114),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,(R u101 Z1901 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u1 Z389 1),Z3989,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R Z2169 u122 122),(R u63 Z3231 63)⟩,⟨⟨(R Z593 u92 92),(R Z4098 u60 60),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1365,Z2370,Z3512⟩,⟨Z774,(R Z1603 u127 127),Z2624,Z3749⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,Z974,(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨Z453,(R Z4012 u22 22),Z453,Z453⟩,Z1182,(R u107 Z2252 107),Z3318⟩,⟨⟨(R Z647 u69 69),Z4135,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1400,(R Z2432 u127 127),Z3575⟩,⟨Z797,(R (R Z1655 u92 92) u94 94),(R u50 (R u36 Z2659 36) 50),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z845 65),Z1756,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z319 71),Z3951,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1021 u92 92),(R (R Z2062 u100 100) u120 120),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z496,Z4055,Z496,Z496⟩,Z1235,(R u101 Z2317 101),Z3390⟩,⟨(R u7 Z710 7),(R Z1498 u94 94),Z2484,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z912 u90 90) u114 114),(R u37 Z1873 37),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u7 Z344 7),Z3973,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1109,Z2132,Z3186⟩,⟨⟨Z558,Z4077,Z558,Z558⟩,(R u30 (R u26 Z1299 26) 30),Z2348,Z3443⟩,⟨(R u71 Z748 71),(R u63 Z1568 63),(R u50 Z2557 50),Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u37 Z1907 37),Z2869⟩,⟨⟨(R u65 Z418 65),(R Z3995 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u107 Z2214 107),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4115,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1381,Z2374,Z3521⟩,⟨Z778,(R u30 Z1607 30),(R Z2641 u123 123),Z3758⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z3931 u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,Z982,(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u26 Z459 26),Z4034,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1199,(R u107 Z2259 107),Z3323⟩,⟨⟨(R u30 Z668 30),Z4148,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u26 Z1408 26),Z2439,Z3589⟩,⟨Z801,Z1659,Z2682,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3841,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z856 65),Z1765,Z2755⟩,⟨⟨(R u71 Z327 71),(R Z3957 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1046 u5 5) u22 22),(R Z2086 u43 43),(R u57 Z3111 57)⟩,⟨⟨(R Z519 u43 43),(R Z4061 u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u57 (R u26 Z1245 26) 57),Z2329,Z3408⟩,⟨(R u7 Z720 7),(R u30 (R u26 Z1507 26) 30),(R u57 (R u50 Z2490 50) 57),Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,Z919,(R u101 Z1889 101),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z363 71),Z3978,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1123 u94 94),(R Z2141 u58 58),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z568,Z4086,Z568,Z568⟩,(R (R u26 Z1312 26) u58 58),Z2358,Z3469⟩,⟨Z759,Z1574,(R (R u50 Z2565 50) u58 58),Z3710⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3910,(R u36 Z154 36),(R u36 Z154 36)⟩,Z956,Z1931,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4001 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1165 71),(R (R u107 Z2221 107) u123 123),Z3306⟩,⟨⟨(R Z621 u5 5),Z4123,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1390 u92 92) u123 123),Z2379,Z3563⟩,⟨Z785,(R u30 Z1617 30),(R Z2646 u123 123),Z3762⟩⟩,⟨⟨⟨Z285,Z3935,Z285,Z285⟩,Z992,(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z470,Z4039,Z470,Z470⟩,(R Z1203 u22 22),Z2268,Z3328⟩,⟨⟨Z682,(R Z4158 u120 120),Z682,Z682⟩,(R u30 Z1450 30),Z2446,Z3601⟩,⟨Z805,(R u37 (R u1 Z1678 1) 37),Z2700,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z868 50),(R u36 Z1831 36),Z2767⟩,⟨⟨(R u71 Z332 71),Z3963,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1056,(R u121 (R u107 Z2102 107) 121),(R u121 Z3136 121)⟩,⟨⟨Z525,Z4066,Z525,Z525⟩,(R u57 Z1254 57),Z2335,Z3427⟩,⟨Z728,(R u30 (R Z1524 u22 22) 30),(R u57 Z2503 57),Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,Z928,(R u101 Z1895 101),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z368 71),Z3984,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1128 u94 94),(R Z2164 u122 122),(R u63 Z3225 63)⟩,⟨⟨Z572,Z4094,Z572,Z572⟩,Z1358,Z2365,Z3506⟩,⟨Z769,Z1584,Z2615,Z3733⟩⟩,⟨⟨⟨Z158,Z3918,Z158,Z158⟩,Z966,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨(R u26 Z443 26),(R Z4006 u22 22),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1172 71),Z2236,(R Z3313 u127 127)⟩,⟨⟨Z631,(R Z4127 u60 60),Z631,Z631⟩,(R u26 Z1395 26),(R Z2404 u43 43),Z3569⟩,⟨Z791,Z1642,(R u50 Z2651 50),Z3776⟩⟩,⟨⟨⟨Z293,(R Z3941 u22 22),Z293,Z293⟩,Z999,(R u36 Z2022 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z481,Z4045,Z481,Z481⟩,Z1213,(R u37 Z2281 37),Z3337⟩,⟨⟨Z689,(R Z4163 u120 120),Z689,Z689⟩,Z1487,(R Z2459 u64 64),Z3613⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2722,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,Z833,(R u50 (R u36 Z1728 36) 50),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z306 7),Z3947,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1018 u92 92),Z2031,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z492 u90 90),Z4051,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1231 u120 120),(R u101 Z2311 101),Z3385⟩,⟨(R Z703 u94 94),(R Z1495 u94 94),Z2475,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u50 (R u26 Z884 26) 50),(R u36 Z1842 36),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u7 Z341 7),Z3969,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,Z2124,(R Z3155 u127 127)⟩,⟨⟨Z540,Z4074,Z540,Z540⟩,(R u121 Z1280 121),Z2344,Z3436⟩,⟨(R u71 Z742 71),(R u63 Z1563 63),(R u50 Z2545 50),Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3901 u22 22),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z943,(R u101 (R Z1904 u69 69) 101),Z2862⟩,⟨⟨(R u1 Z398 1),Z3990,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1143 7),(R u107 Z2198 107),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z594,Z4099,Z594,Z594⟩,Z1366,Z2371,Z3514⟩,⟨Z775,(R Z1604 u127 127),Z2626,Z3752⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,Z975,Z1957,(R u57 Z2925 57)⟩,⟨⟨(R u26 Z454 26),(R (R Z4013 u22 22) u120 120),(R u26 Z454 26),(R u26 Z454 26)⟩,Z1187,(R u107 Z2253 107),Z3319⟩,⟨⟨(R Z651 u69 69),(R Z4136 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1402,Z2435,Z3577⟩,⟨Z798,(R Z1656 u94 94),(R u50 Z2660 50),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z847 65),(R (R Z1759 u100 100) u114 114),Z2748⟩,⟨⟨(R u71 Z320 71),Z3953,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1022 u92 92),Z2064,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2320 101),Z3395⟩,⟨(R u7 Z713 7),Z1499,Z2485,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z914 u90 90) u114 114),(R u37 Z1874 37),Z2806⟩,⟨⟨Z360,Z3975,Z360,Z360⟩,Z1112,Z2135,Z3187⟩,⟨⟨Z560,Z4082,Z560,Z560⟩,(R u30 (R u26 Z1300 26) 30),Z2351,Z3445⟩,⟨(R u71 Z749 71),(R u63 Z1569 63),(R u50 Z2560 50),Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z948,(R u37 Z1910 37),Z2875⟩,⟨⟨(R u65 Z421 65),(R Z3996 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1158 71),(R (R u107 Z2217 107) u123 123),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4118,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1384,Z2375,Z3524⟩,⟨Z779,(R u30 Z1608 30),(R Z2642 u123 123),Z3759⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3932 u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,Z986,(R u37 (R u7 Z1973 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u26 Z460 26),Z4035,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1200,Z2261,Z3324⟩,⟨⟨(R u30 Z671 30),(R Z4149 u120 120),(R u30 Z671 30),(R u30 Z671 30)⟩,Z1411,Z2440,Z3593⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2694 u100 100) u114 114) u120 120),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,(R Z1791 u43 43),(R u50 Z2758 50)⟩,⟨⟨(R u71 Z328 71),Z3958,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1047 u5 5) u22 22),(R u121 (R u107 Z2093 107) 121),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z520,(R Z4062 u60 60),Z520,Z520⟩,(R u57 Z1248 57),Z2330,Z3412⟩,⟨(R u7 Z722 7),(R u30 (R u26 Z1512 26) 30),(R u57 (R u50 Z2493 50) 57),Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,Z921,(R u101 Z1890 101),Z2813⟩,⟨⟨(R u71 Z365 71),(R Z3980 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1124 u94 94),(R Z2142 u58 58),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z569,Z4089,Z569,Z569⟩,Z1341,Z2359,Z3486⟩,⟨Z764,Z1580,(R (R u50 Z2566 50) u58 58),Z3712⟩⟩,⟨⟨⟨Z155,Z3912,Z155,Z155⟩,Z958,(R u101 Z1932 101),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4002 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1167 71),(R (R u107 Z2222 107) u123 123),Z3309⟩,⟨⟨(R Z623 u5 5),(R Z4124 u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1391 u92 92) u123 123),Z2382,Z3564⟩,⟨Z787,(R u30 Z1620 30),Z2647,Z3763⟩⟩,⟨⟨⟨Z287,Z3936,Z287,Z287⟩,Z994,(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z473,Z4040,Z473,Z473⟩,(R Z1205 u22 22),(R Z2275 u100 100),Z3331⟩,⟨⟨Z683,(R Z4159 u60 60),Z683,Z683⟩,Z1473,Z2450,Z3602⟩,⟨Z806,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3873,Z35,Z35⟩,(R u50 (R u26 Z873 26) 50),(R u36 Z1833 36),(R u50 Z2770 50)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3964,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1058,(R u121 (R u107 Z2106 107) 121),(R u121 Z3137 121)⟩,⟨⟨(R u107 Z526 107),Z4068,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u121 Z1274 121),Z2340,Z3430⟩,⟨(R u71 Z733 71),Z1553,(R u121 Z2525 121),Z3660⟩⟩,⟨⟨⟨Z87,Z3897,Z87,Z87⟩,Z932,(R u101 Z1896 101),Z2829⟩,⟨⟨(R u71 Z370 71),Z3985,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,(R Z2166 u122 122),(R u63 Z3226 63)⟩,⟨⟨Z577,(R Z4095 u120 120),Z577,Z577⟩,Z1362,Z2367,Z3508⟩,⟨Z770,Z1585,Z2616,Z3735⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3920,(R u36 Z159 36),(R u36 Z159 36)⟩,Z969,(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z444,(R Z4007 u22 22),Z444,Z444⟩,(R u71 Z1174 71),(R u36 Z2238 36),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z635,Z4128,Z635,Z635⟩,(R u26 Z1396 26),(R u107 Z2409 107),Z3570⟩,⟨Z794,Z1652,(R u36 Z2653 36),Z3778⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3943,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1002,Z2025,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z484,(R Z4046 u120 120),Z484,Z484⟩,Z1219,(R u37 Z2291 37),Z3339⟩,⟨⟨Z693,(R Z4165 u60 60),Z693,Z693⟩,Z1488,(R Z2460 u64 64),Z3614⟩,⟨(R u1 Z814 1),Z1712,(R u101 Z2729 101),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
