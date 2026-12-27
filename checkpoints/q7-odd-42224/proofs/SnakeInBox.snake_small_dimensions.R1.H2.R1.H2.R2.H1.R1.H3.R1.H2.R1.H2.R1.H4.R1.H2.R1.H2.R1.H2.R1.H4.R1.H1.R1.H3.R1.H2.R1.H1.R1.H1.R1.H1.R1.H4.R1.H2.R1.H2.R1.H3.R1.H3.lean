import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2293377 : Store4 := (node (node (node (node (node (lf 155653) (lf 8560118009301034123428) (lf 51682885648454) (lf 3309885)) (node (lf 3288604689) (lf 3557187619) (lf 53332690034719) (lf 15033171975)) (node (lf 119309428007061) (lf 483375) (lf 1941613) (lf 126455380754476)) (node (lf 123705863938201) (lf 5436448837) (lf 69827176546398) (lf 17046683727))) (node (node (lf 1105927) (lf 1053937981860438178) (lf 123709622509721) (lf 3293515)) (node (lf 1220629) (lf 417831) (lf 53332689952801) (lf 109961363914776)) (node (lf 120409073901723) (lf 680003) (lf 62129856929895) (lf 139650057355316)) (node (lf 24741763391523) (lf 15906480269) (lf 3195139) (lf 131956831289446))) (node (node (lf 40134926016521) (lf 7449485359) (lf 8255152219) (lf 3309933)) (node (lf 46732801122309) (lf 483371) (lf 884772) (lf 10469629980)) (node (lf 990879889489084556) (lf 127008023060679) (lf 62129856946225) (lf 13893107776)) (node (lf 95119098552483) (lf 53331750363153) (lf 3211535) (lf 95119098552483))) (node (node (lf 9961593105864873607174) (lf 62125695672337) (lf 105180088500219139439820828) (lf 11543085063)) (node (lf 5838659603) (lf 4362444829) (lf 132506789159081) (lf 116559507521576)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 8187953202) (lf 13893173320)) (node (lf 88859811084653856798556166) (lf 46734814781461) (lf 3227941) (lf 88859811084653856798556166)))) (node (node (node (lf 548899) (lf 8560118009301034107016) (lf 122060287959238) (lf 3350935)) (node (lf 10805715085) (lf 417811) (lf 69825364418591) (lf 16107233392)) (node (lf 7969822190145161576596) (lf 8523309087) (lf 7584194637) (lf 102266661453876)) (node (lf 8265006124671624773776) (lf 6241755205) (lf 2089185) (lf 131955623329876))) (node (node (lf 581639) (lf 3288703013) (lf 136903762026697) (lf 3342673)) (node (lf 29139004465171) (lf 106115288703145) (lf 53332622835744) (lf 123155503644696)) (node (lf 6241361947) (lf 4899512325) (lf 62129856897071) (lf 12482895930)) (node (lf 3020202019) (lf 647239) (lf 3260675) (lf 139654083887216))) (node (node (lf 79791760605864921497911300) (lf 909359) (lf 14967087323) (lf 3309935)) (node (lf 99516339658901) (lf 1532074) (lf 1892455) (lf 123155772080156)) (node (lf 2214846487) (lf 1646665) (lf 62129789829168) (lf 126456722931776)) (node (lf 94569275629730) (lf 114912724066449) (lf 3326223) (lf 94569275629730))) (node (node (lf 1302663) (lf 91880723694654925561987088) (lf 121510733455517) (lf 12482723847)) (node (lf 86871620378758) (lf 1423172670513840156) (lf 1117024664621220008) (lf 131952670539816)) (node (lf 53328528777241) (lf 745549) (lf 8523833451) (lf 136352864600136)) (node (lf 26940786663461) (lf 46734747664404) (lf 3227943) (lf 26940786663461)))) (node (node (node (lf 872488965) (lf 10994736881380318609451) (lf 999917878962077846) (lf 3293509)) (node (lf 14027202705) (lf 3557187621) (lf 140202699612375) (lf 17046757502)) (node (lf 1269787) (lf 1581121) (lf 13429734148749316948012) (lf 12080242740)) (node (lf 2886000675) (lf 14832771277) (lf 2040001) (lf 126458199326806))) (node (node (lf 1630343) (lf 3984712917445207425036) (lf 136903761928345) (lf 3244381)) (node (lf 29139004497941) (lf 136901614280873) (lf 15101272225) (lf 139648178307096)) (node (lf 3394345040695296950284) (lf 117111747322053) (lf 110621361578709332567638062) (lf 123157785346106)) (node (lf 3020234789) (lf 1695943) (lf 3350935) (lf 3020234789))) (node (node (lf 24740957888517) (lf 26941189365801) (lf 1810525) (lf 3219847)) (node (lf 116558702772373) (lf 4362559541) (lf 6912786470) (lf 139648446742556)) (node (lf 778271) (lf 44535120437257) (lf 16175194349) (lf 1695811)) (node (lf 2751782947) (lf 6107603027) (lf 3227927) (lf 2751782947))) (node (node (lf 1695919) (lf 106114751766697) (lf 14832804045) (lf 1105987)) (node (lf 18143619768329) (lf 4362559535) (lf 8255299691) (lf 102266124582956)) (node (lf 53328528744465) (lf 1695949) (lf 8255135803) (lf 14362992726)) (node (lf 26391030841380) (lf 120960776315028) (lf 3244331) (lf 26391030841380)))) (node (node (node (lf 2483200005) (lf 129204227498147) (lf 136903762043093) (lf 3162443)) (node (lf 5570207763) (lf 12349513892) (lf 9371954918370892693662) (lf 98966247473176)) (node (lf 10404369013426501156891) (lf 12953526433) (lf 16175177901) (lf 123157382692916)) (node (lf 1351843) (lf 15906480325) (lf 16175079617) (lf 126458870415456))) (node (node (lf 40133852209157) (lf 1062944631225090188) (lf 9150593986187708924056) (lf 3244383)) (node (lf 46732801155093) (lf 136901614182553) (lf 1925283) (lf 102265050841116)) (node (lf 121506572230797) (lf 56630687899719) (lf 8855513644349823500462) (lf 139650460008506)) (node (lf 3557138469) (lf 53331750395977) (lf 3326217) (lf 3557138469))) (node (node (lf 112710479126669) (lf 35737416605737) (lf 53332555767885) (lf 10469212167)) (node (lf 47830433718291) (lf 3959857181) (lf 132506789404841) (lf 105564391079976)) (node (lf 1318945) (lf 43985364615176) (lf 8892402629997261095088) (lf 15435874371)) (node (lf 6912548903) (lf 102157552558725185994768402) (lf 3244315) (lf 6912548903))) (node (node (lf 5435957261) (lf 106114751733905) (lf 8265136760400524181660) (lf 1695879)) (node (lf 17593863946248) (lf 532511) (lf 1941739) (lf 13892943916)) (node (lf 88521357631641) (lf 1925327) (lf 2089087) (lf 15436734566)) (node (lf 101716705222821) (lf 1761367) (lf 3326257) (lf 101716705222821))))) (node (node (node (node (lf 286725) (lf 8560081976655523119240) (lf 51682885648406) (lf 3326269)) (node (lf 5436088337) (lf 3557187603) (lf 69825498701911) (lf 15033491552)) (node (lf 119309428072601) (lf 483359) (lf 7584194667) (lf 131952938975276)) (node (lf 106113677893777) (lf 6241787981) (lf 17114710238) (lf 17047347326))) (node (node (lf 73735) (lf 1417261) (lf 119311441666201) (lf 3342667)) (node (lf 15944596496403) (lf 417815) (lf 53332555735073) (lf 13892780056)) (node (lf 119857371906203) (lf 1613893) (lf 69826572574827) (lf 105565599039546)) (node (lf 29139809902627) (lf 8707854109071898083468) (lf 3219847) (lf 136354877866086))) (node (node (lf 40134926082057) (lf 385067) (lf 6376087635) (lf 3211631)) (node (lf 83417800140907063963435012) (lf 483355) (lf 7248314404) (lf 13892812828)) (node (lf 990878240020267148) (lf 963883583378350214) (lf 62129856716849) (lf 116561118134336)) (node (lf 99517145063587) (lf 62128917192721) (lf 3244303) (lf 99517145063587))) (node (node (lf 1187975) (lf 62126769446953) (lf 12839366271999406604316) (lf 11543830572)) (node (lf 5838725143) (lf 3557138461) (lf 136904835670185) (lf 117659019165736)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 2039929) (lf 123158724870216)) (node (lf 127004935774371) (lf 51132995510293) (lf 3309861) (lf 127004935774371)))) (node (node (node (lf 9518817198302440767492) (lf 1400875) (lf 999917878962077846) (lf 3178821)) (node (lf 14026940557) (lf 3959840803) (lf 105784551419033653416149022) (lf 16643981319)) (node (lf 7969822186296669536392) (lf 1040431) (lf 7584194605) (lf 105565196386356)) (node (lf 1335331) (lf 7315497029) (lf 2089153) (lf 136353669906516))) (node (node (lf 1122439) (lf 7315267629) (lf 119311307448473) (lf 3227987)) (node (lf 46731190509587) (lf 106115288703129) (lf 53332488618016) (lf 126454038577176)) (node (lf 2214830101) (lf 5704884293) (lf 69826572574767) (lf 13893058618)) (node (lf 3557072931) (lf 778319) (lf 3285391) (lf 139654620758136))) (node (node (lf 92919001391241) (lf 11745452199) (lf 14832853147) (lf 3342703)) (node (lf 117108525703317) (lf 1532058) (lf 61029808136231) (lf 126454307012636)) (node (lf 270367) (lf 44535120453701) (lf 508967238280806448) (lf 131954281152576)) (node (lf 98967322140834) (lf 8265082710607389065360) (lf 3178773) (lf 98967322140834))) (node (node (lf 1433735) (lf 91882494649641645491191824) (lf 14832853149) (lf 12483354682)) (node (lf 1253401) (lf 1423169371576303644) (lf 1925227) (lf 136350717116456)) (node (lf 53328528777233) (lf 876621) (lf 8523833435) (lf 139651399532616)) (node (lf 22542605918217) (lf 50583239688212) (lf 3309863) (lf 22542605918217)))) (node (node (node (lf 1409359877) (lf 10994736881380318601250) (lf 122060220711062) (lf 3211591)) (node (lf 1543675923) (lf 3557072917) (lf 122610245099679) (lf 85772107743256)) (node (lf 32437539397651) (lf 532529) (lf 16175177963) (lf 13893009460)) (node (lf 225203073663139875) (lf 15906513101) (lf 1974497) (lf 131955757547606))) (node (node (lf 1122313) (lf 130303739125901) (lf 9150593986187843240136) (lf 3277149)) (node (lf 46731190542357) (lf 136901614280857) (lf 8302034753247350751392) (lf 92369446043676)) (node (lf 88521223397525) (lf 13691846853) (lf 110621361574202983892762670) (lf 126456320278586)) (node (lf 29139809902597) (lf 1827023) (lf 3178761) (lf 29139809902597))) (node (node (lf 9887797112474236461060) (lf 62125695688749) (lf 53332555817045) (lf 3277179)) (node (lf 116560313417877) (lf 4362559533) (lf 128108608413863) (lf 94569274638376)) (node (lf 10671579287) (lf 43985364631620) (lf 16175177961) (lf 14227767363)) (node (lf 56627600613411) (lf 5704933395) (lf 3277079) (lf 56627600613411))) (node (node (lf 927837191354318982) (lf 97318390276241) (lf 121510330736797) (lf 13422878792)) (node (lf 18143619751945) (lf 4362559519) (lf 7449960491) (lf 105564659515436)) (node (lf 53330676293657) (lf 1794253) (lf 13946306040904549089338) (lf 15033172047)) (node (lf 22542538801160) (lf 118761551593620) (lf 3178801) (lf 22542538801160)))) (node (node (node (lf 4630683653) (lf 129205167038635) (lf 119311441764505) (lf 3195211)) (node (lf 3422740499) (lf 12349513876) (lf 1843297) (lf 102264782405656)) (node (lf 10404369013426501148690) (lf 106115221553312) (lf 15906480301) (lf 126455917625396)) (node (lf 11476983971) (lf 13758931085) (lf 1144050660901912768) (lf 131956428636256))) (node (node (lf 40134925950981) (lf 1062946280693858444) (lf 1794139) (lf 3277151)) (node (lf 29139004465157) (lf 1116998273120764072) (lf 15705358498) (lf 105563585773596)) (node (lf 121506572181645) (lf 98530627489893313900199942) (lf 9372026984762365821102) (lf 12885450816)) (node (lf 3020201989) (lf 62128917192781) (lf 3178765) (lf 3020201989))) (node (node (lf 112711552966797) (lf 26941055115281) (lf 53332555767837) (lf 10470088732)) (node (lf 2080579607) (lf 3959791645) (lf 136904835915977) (lf 11274838056)) (node (lf 18144022470681) (lf 128107668906181) (lf 1007699) (lf 16107044931)) (node (lf 3154436131) (lf 1744981) (lf 3277083) (lf 3154436131))) (node (node (lf 2214731785) (lf 132504104607913) (lf 1826911) (lf 14227767303)) (node (lf 17593863929864) (lf 1040449) (lf 15906726059) (lf 116559775957036)) (node (lf 106113677910169) (lf 1925339) (lf 8523833455) (lf 16107044943)) (node (lf 128105521160357) (lf 52232641470535) (lf 3195197) (lf 128105521160357))))) (node (node (node (node (lf 286727) (lf 8560118005452542083208) (lf 47834259308566) (lf 3244351)) (node (lf 5436219409) (lf 483379) (lf 53332690001951) (lf 15435874311)) (node (lf 6789122479188201341064) (lf 1040443) (lf 62129722712109) (lf 136350985551916)) (node (lf 106113677861009) (lf 7315529805) (lf 2089209) (lf 123159530176596))) (node (node (lf 188423) (lf 3020251173) (lf 123709622493385) (lf 3178833)) (node (lf 29138736029715) (lf 319511) (lf 53332622934096) (lf 116558433779736)) (node (lf 1286173) (lf 5167980613) (lf 62129856929839) (lf 12482797626)) (node (lf 2751766563) (lf 1695823) (lf 3227907) (lf 139653412798566))) (node (node (lf 79790579942186610048679940) (lf 385063) (lf 8255168603) (lf 3244399)) (node (lf 83418980732527781374738436) (lf 1007675) (lf 557092) (lf 116558702215196)) (node (lf 990879889489035404) (lf 1035941177416278150) (lf 62129722499121) (lf 117660629778496)) (node (lf 99517413499043) (lf 101553310987325458780586000) (lf 3260687) (lf 99517413499043))) (node (node (lf 1433745) (lf 62125695639569) (lf 12839352759550854397980) (lf 12080021511)) (node (lf 84023517438318590189256710) (lf 1423172670513905708) (lf 1117024664621465800) (lf 123156577386536)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 16711884985) (lf 126457259802696)) (node (lf 1035923583015338118) (lf 50583239802948) (lf 3326245) (lf 1035923583015338118)))) (node (node (node (lf 1335431) (lf 32438613270563) (lf 122060287959190) (lf 3195205)) (node (lf 14026940553) (lf 3959840787) (lf 105785658223678075989245982) (lf 16644104312)) (node (lf 7969822190145161576584) (lf 1040415) (lf 62129722466349) (lf 12080144436)) (node (lf 2617548835) (lf 7315628109) (lf 2040049) (lf 139652204838996))) (node (node (lf 1237127) (lf 3020201997) (lf 136903762026649) (lf 3277139)) (node (lf 46732801122323) (lf 136902151184565) (lf 15101321437) (lf 131951596797976)) (node (lf 6241394717) (lf 5704818693) (lf 69826438324327) (lf 116560715481146)) (node (lf 29140078370853) (lf 909391) (lf 3293443) (lf 29140078370853))) (node (node (lf 110512261243017) (lf 16040452267) (lf 14967070875) (lf 3252619)) (node (lf 117110136316053) (lf 12550750362) (lf 7382818886) (lf 131951865233436)) (node (lf 253975) (lf 40136939708425) (lf 62129789599792) (lf 136352327729216)) (node (lf 1368103) (lf 8855446076609906966672) (lf 3277077) (lf 1368103))) (node (node (lf 1433759) (lf 106114751783085) (lf 15101305045) (lf 12885426183)) (node (lf 18143619768341) (lf 1423172670111186972) (lf 7449976939) (lf 139649252048936)) (node (lf 53330676293661) (lf 876635) (lf 8523833403) (lf 14227767375)) (node (lf 26940786663433) (lf 120960776315076) (lf 3326247) (lf 26940786663433)))) (node (node (node (lf 2483101701) (lf 102816082665643) (lf 123709622509781) (lf 3227975)) (node (lf 1812111379) (lf 29140413874196) (lf 8265145767599913156766) (lf 92369177608216)) (node (lf 50031738724379) (lf 532513) (lf 15906726061) (lf 116560312827956)) (node (lf 11208532131) (lf 14027432077) (lf 1974465) (lf 136353804124246))) (node (node (lf 13745036271621) (lf 130303739076749) (lf 9150593986187843240088) (lf 3342685)) (node (lf 29138736029701) (lf 106115288604825) (lf 1925351) (lf 94568469331996)) (node (lf 121506840682651) (lf 14228750533) (lf 140203907735783) (lf 131953878499386)) (node (lf 3557105701) (lf 1958095) (lf 3211529) (lf 3557105701))) (node (node (lf 9887797121270329483268) (lf 62125695688745) (lf 53332555816989) (lf 10200743943)) (node (lf 1237015) (lf 4362559517) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 14966579355) (lf 40136872591368) (lf 16175177937) (lf 14362001475)) (node (lf 3154452519) (lf 6107619411) (lf 3326231) (lf 3154452519))) (node (node (lf 1187857) (lf 132503030833321) (lf 14832803997) (lf 1695751)) (node (lf 17593863946260) (lf 8523358267) (lf 549499634927362090) (lf 11543273516)) (node (lf 53330676293649) (lf 1925325) (lf 1941725) (lf 15034081376)) (node (lf 26391030841352) (lf 120960574849172) (lf 3211569) (lf 26391030841352)))) (node (node (node (lf 4630814725) (lf 102816082649251) (lf 123709622509769) (lf 3244363)) (node (lf 5570224147) (lf 101167217803412) (lf 53332690051153) (lf 105563317338136)) (node (lf 102815008792731) (lf 565315) (lf 1080994218401956012) (lf 131953475846196)) (node (lf 1400995) (lf 15906611405) (lf 3162371) (lf 136354475212896))) (node (node (lf 22541666230281) (lf 3288719399) (lf 6376104027) (lf 3318163)) (node (lf 46731190509573) (lf 1116998273120665752) (lf 7315431461) (lf 10469531676)) (node (lf 720662262378037388) (lf 98531217785703672605851654) (lf 1974385) (lf 109964048269376)) (node (lf 3557072901) (lf 53331750395921) (lf 3244301) (lf 3557072901))) (node (node (lf 112160656195725) (lf 62125695672361) (lf 53332555702301) (lf 11274616839)) (node (lf 47830836387863) (lf 4362510381) (lf 136904835915945) (lf 109962437656616)) (node (lf 53328528793629) (lf 8560262142083443769540) (lf 1007667) (lf 16643981379)) (node (lf 6912532515) (lf 51132995625029) (lf 3178785) (lf 6912532515))) (node (node (lf 3288473609) (lf 434227) (lf 53332690034775) (lf 14228185172)) (node (lf 88520954912905) (lf 8523358255) (lf 16040943787) (lf 117659287601196)) (node (lf 88521223381137) (lf 128657491869900) (lf 8523833439) (lf 16107823216)) (node (lf 128105521225897) (lf 47834326425623) (lf 3244349) (lf 128105521225897))))) (node (node (node (node (lf 286739) (lf 8560118009301034123400) (lf 51682885550102) (lf 3277119)) (node (lf 2951695242168969035784) (lf 417827) (lf 69825498701855) (lf 15436144742)) (node (lf 7969714099905612644488) (lf 8523309103) (lf 7315742765) (lf 139649520484396)) (node (lf 8264866511433774596240) (lf 5436448781) (lf 2089201) (lf 126458065109076))) (node (node (lf 319495) (lf 7315234859) (lf 123709622493337) (lf 3244369)) (node (lf 46730922074131) (lf 3355754518) (lf 53332622934048) (lf 117657945423896)) (node (lf 18143888236565) (lf 5704851525) (lf 69826572574823) (lf 109963645616186)) (node (lf 29140078338083) (lf 663631) (lf 3252619) (lf 136355548954736))) (node (node (lf 79791760533807327459983364) (lf 7449468967) (lf 4501428942933745877018) (lf 3285391)) (node (lf 83418980840616371454885892) (lf 8254873643) (lf 7248314404) (lf 117658213859356)) (node (lf 1302559) (lf 1035945575865442438) (lf 62129789829200) (lf 123158187999296)) (node (lf 99517413531813) (lf 101553901283135817486237712) (lf 3293455) (lf 99517413531813))) (node (node (lf 1695889) (lf 62126769446929) (lf 14832853205) (lf 12080701492)) (node (lf 118208171548823) (lf 1423172670513905692) (lf 1117024664621465768) (lf 126455112319016)) (node (lf 35736342732825) (lf 8560262142083443753096) (lf 136904768684216) (lf 131954818023496)) (node (lf 1384489) (lf 50583239802900) (lf 3211559) (lf 1384489)))) (node (node (node (lf 1327238) (lf 10994520702001000833058) (lf 118761685827734) (lf 3227973)) (node (lf 14027071633) (lf 1482805) (lf 123710025195735) (lf 17046683655)) (node (lf 7969822190145161560200) (lf 11732696719620588290078) (lf 7315497005) (lf 109963242962996)) (node (lf 3422855203) (lf 14027432133) (lf 2040033) (lf 123159664394326))) (node (node (lf 1368199) (lf 7315234853) (lf 123709622395033) (lf 3195229)) (node (lf 15944596496389) (lf 101716973658265) (lf 15101305049) (lf 136349643374616)) (node (lf 6241361941) (lf 97926090784102505085681668) (lf 110620845065368920025317422) (lf 117660227125306)) (node (lf 24741763391493) (lf 1712335) (lf 3326211) (lf 24741763391493))) (node (node (lf 1155085) (lf 1450033) (lf 122060556427418) (lf 3187075)) (node (lf 117110136348821) (lf 12550750362) (lf 7382818854) (lf 136349911810076)) (node (lf 6375596055) (lf 44535120453641) (lf 62129655382064) (lf 139650862661696)) (node (lf 25841275035683) (lf 5839167571) (lf 3211543) (lf 25841275035683))) (node (node (lf 1695903) (lf 106114751783081) (lf 15101304989) (lf 12886007872)) (node (lf 13745439023113) (lf 532539) (lf 8255283307) (lf 98967589650476)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 8255266875) (lf 14228774996)) (node (lf 26940786647049) (lf 990910679573102740) (lf 3195179) (lf 26940786647049)))) (node (node (node (lf 4630585349) (lf 102815948431523) (lf 119311441764553) (lf 3342663)) (node (lf 3422724115) (lf 101167217803412) (lf 9371954918371161129118) (lf 94568200896536)) (node (lf 10404224882845128286226) (lf 4362477601) (lf 16175177933) (lf 117659824472116)) (node (lf 11476967587) (lf 14832738501) (lf 1843393) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 1062946280693907620) (lf 9150593986187843141784) (lf 3211615)) (node (lf 46730922074117) (lf 136902151184537) (lf 1892515) (lf 98966515908636)) (node (lf 121506572230805) (lf 1630279) (lf 140203773485287) (lf 136351925076026)) (node (lf 2751766533) (lf 1712209) (lf 3227913) (lf 2751766533))) (node (node (lf 95118293082253) (lf 62126769446959) (lf 51133398294557) (lf 10201653272)) (node (lf 1677910035) (lf 3959857197) (lf 132506789404873) (lf 102265856147496)) (node (lf 14966579351) (lf 43985364631560) (lf 16175177905) (lf 15033172035)) (node (lf 56628003282983) (lf 5839151123) (lf 3195163) (lf 56628003282983))) (node (node (lf 1140957193) (lf 106114751766673) (lf 14832738461) (lf 1105999)) (node (lf 13745371906056) (lf 532527) (lf 16040960235) (lf 109962706092076)) (node (lf 87045020344130017658339344) (lf 1794255) (lf 1933532) (lf 15435874383)) (node (lf 26391030824968) (lf 990910679573102740) (lf 3309873) (lf 26391030824968)))) (node (node (node (lf 2508919334607006007301) (lf 129205167022243) (lf 136904298930391) (lf 3260747)) (node (lf 3025491222364862709779) (lf 12148048020) (lf 53332690051105) (lf 10201096216)) (node (lf 120409073885339) (lf 581699) (lf 1957999) (lf 136351522422836)) (node (lf 1351717) (lf 14832738445) (lf 3187075) (lf 139653010145376))) (node (node (lf 40133852274697) (lf 401455) (lf 6241869907) (lf 3342687)) (node (lf 46732801187861) (lf 483379) (lf 884804) (lf 109961632350236)) (node (lf 990879889489084564) (lf 98531217821735768159698950) (lf 62129856946257) (lf 12885549120)) (node (lf 88253503491431971867082756) (lf 62128917192777) (lf 3162383) (lf 88253503491431971867082756))) (node (node (lf 112161729937549) (lf 62126769446957) (lf 51132995575837) (lf 11275395112)) (node (lf 5838675991) (lf 4362510365) (lf 128108608430249) (lf 13892911144)) (node (lf 35736342749209) (lf 7969930299079227113608) (lf 679987) (lf 17046683715)) (node (lf 6912598055) (lf 51132995624981) (lf 3277089) (lf 6912598055))) (node (node (lf 5435957257) (lf 3959857203) (lf 69825498701915) (lf 14362402902)) (node (lf 119307280490633) (lf 8523358239) (lf 1925291) (lf 123156845821996)) (node (lf 106113677893785) (lf 1679437) (lf 8523735135) (lf 16644694136)) (node (lf 6789194545579406164104) (lf 52232641372183) (lf 3277117) (lf 6789194545579406164104))))))
set_option maxRecDepth 524288 in
private def p2293377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193633c837c8c8f19dc007463d8042003a317c031001d18b6338800e8c5700bc3e4434787620d1a1a1c3b106850d161d883448c1319e4007433f87520cfa19ec3a906790cee1d4833a867f0c7c19f433d863e0cf219dc31f0675180e30486028bf318242fc45ed8c1217b22f2c6090bc9175630485d48b7318242dc436f8c7a0dba030c63d00c1002e31e800a8c2318f430845a98c8e16a21ecc64d07b117a632685e88bc319342f045d18c9a174230ac64d0c291886328883e8b4319442d0460d8ca218ba2fdc6510c19171e32885fa8b7f193c2df45738ca615ca1ecc62b07b1170e31683d886df18841b740618b8e01822dfc5bf00c116b62e18060801716b400545a98b52002a458c0251161186e1d6861a8a770ed429d47d180461f42435c51510d5078601381e087b30c841ec4531875a14c21e3c3a7078d14be1d6852e8a670eb4299448d87561232245c3ab09150cbe18e832e8093008c02440478046011a022c02300890cfe014833e867b00a419e433b80520cea1e2c3a70789039601280e4875f0ebc47943cb875e0f2a1e6c3af079903a601680e88f93092c3e44539876a14e20f2c02f03c9125e1d98496892b0ecc24a449987661262303c24d11a504de09b860690a70ecc4294153805a054a48cc3b30762104c3b84917879e232a45ac341116917162e280608b4707542d1491587a615822d0c5a10015244e2a3854f0a4609943f2491181422082487c47b0b05243633787ca8c370dbc297861b0ca2190a335c72b0cd5242e05c88aa92130f442b0490782460b2a482c0d50825240e2808901833e13022d1c5a300c123fe1f083e491fb11ec25248fb88f623e628f858291ef19fc23d840a8bbb01840bb85bf0c9e177247ac527099d10461a084108b970c3c2e580608b8b191c2e248f387220f32478c3c304ca1532477c0b9115d04f609e839f00bd23b622582ca91d700cc1b248e9836a0a521f0c3e10989239e1da83b109a92396343800e91c711242044397872e0e441ae48e1805e00c426a48df817e227240ec279103923760dc84c091b70f3c20248d9877e153a46bc02d0062104a335c66b00e5235606a847b0819234e27e822091a30c9c26248cf87aa11f420048cd80ae05f40a2459d8c9e1674005460f8c9a183a2dbc64d0b6d232e06f84028c47188c1b748c9836a07da463c27d054d231620b83f09187119c22748c187820d5a45fc4fd0ab122f605080fa917702e407d48b9833e07fa45bc43109c622d602683629167156c1f348b181b6035c2d348af836a2082456c327097d22ae14a855f07cd22a623d841284ef0ce4268426d84ee09b403947bf84d21efc03048a782d212aa2e0c5c100c1229619c84cc9147033c14d48a187ea0c8c1aa489f80c2189432785be90e7146c439489d879e0f9a44dc0a107cd22661548298912f02cc43f48958b1e1e7a449c3bf06b122461df84aa8c3b18741b7488f8872103a446c3cf07c9222e24f80f4911307340f84887817e221622d88809107142c2604881864e0faa43fc16910fb010c07d487b84e208ea43cc05b028921de05c83e890eb06bc0fb461f8c6616ae1b785ab0c3d21ce02d823a90e30764268486f8a1608c2436c04301ed21ae10d823890d30efc1ab4867804a009c153486583b207c2431c1d903e5218623383f48c0f112c09145cb8b8a191c30340c5801603142ce864f0b95217e25b800e90bb145c1be4619868210222cfc59f0c320dba42dc26710b30f0c2a7453b89ee14ec12682c890af149c3dc485589da12fa429c155089a125a428c3cf0805213e1aa807f06a521360da871e9097085c164484988a20fd2423c5270a8d2116280857690870d042094841838e034414f483f8c360dba41ec0cf105d2006337880090770c143a74839842e0b3a41bc0cb105d1f2e3e582c8906b0abc419c0c9053520c633e8800832b081c0ca8208905f11d41f8482d89720df2415c1c5053d20a60e28298904f04940694825802a005c26248238682103a3edc2a90cae1f6a403c66f100d208613e8294903f1c7c3468800903b09bc039481b83860a62400c7bb100120662188566871f0d941b1838f0669205e1e783e88baf19442eb48158d12003a409c66f0f752046346800e901f09c40e382a903fd2036406827104ea1d2a406c6f304f61c0a405c667001d2026331800e900f0704007480588b60faa2f7c6510bdd200e15a827103fd200615782988fff0abc15a870a8ffb0aac14c47fb8cfa1dbc03947f98cde003a3fbc66b001d1fd62c4874687ef03341fb47f385560abc36c47f18e16164438f47ef8862108c3ca47ed872e0cca3f5c00f0fd3066414c47e78a5214843f2c06106de1704328861a8fc70c8c1f947e1885a159a3efc0cd05351f7622d816d094d1f6e3dd82988fb30b243ebc19d001d054e0a980e88fab120c25347d388ea15da3e8c061009216fc32785b28f9f047416547cd819e0a7a3e5c217001d172630b85b180c216c42e447c9833607923e3c1b10981169e00580610b4219442e045a58016169c2d247c581420a7a3e1c32b0f83002c1b785a50c9a18722d7c00b0b6216ba3dfc5bf0c9e17ca3dec1c705311eee0e1800e8b4717042d185a103a2002a3dcc1d9099d1ede06f84048f6b11ac23b837c8f67077c29484ce8f630eec3d7c45d09551eb622a847d094d) (ReplayFast.packedGroup 6 0x67c2624a158cb21af43f24a1393a21312508c2a503e9283e31089ee941b0cb40db84c48bef17dc1354a0b86de1902504c3d107c9281e0b080db01f1281623d84fd0b05187e30f846094070a9c07781f294030c8418e83e493ff0e9c1d685469203240414f49fd92f626ac3f249fb82e200fc07d49f98a42133243ac1a10b4a00dc43a41a1834207440f849f78c2a27d619d84d093e7156c2b785711376188a15fc2bf13170b142b0489f8a12140c25e86230b5e0f4c05383e88edb227c1e2419183221a94396876d060a1e323b6c76d0ede19ec2c585890b0e1d0c3c2878904c605cc17982d305aa1bec17885770a02146c28a885b0a9e15242e083bb0a3e18342c1847b094e262c23249f184b607da4d2c97d0a2e1d2a4cbc03d02ca03ea146c5190a361df41be423584ba098c3794191851a19a439287290d360644391858b0b2e165439c87310e6a265c05080b3014e02dc35c8145009e269411a85a113df0c3418585c0932f1a6c0c8899693d715dc4f4c50113cb06d426049cf834a13024cbc7230b2e1cc44c389570b2a1cd43948669137e273c12a85c10aee095439487250a02265c0d281b703de22c407b49cf8e46162c39c830b0e46165439a85970e62162c39c87290e4a19a44f4419185f6064211ac18b0fed084e01e89ce83231a6c39c85890b0e1cc439a817304c6064438480b901ea255c4c3814d0aee1ca439286690a02152412481b513d5064634d826302e61ca43928669051e15dc280885b0a9209244f280a10166029c05b829f0d72067c0a281f1009e08d43788231032213cc2d285f10425279607a80fb130e053401b85c10b62254c49880df0b8e18fc0f8848d0342129c22d82ea851b0a344f249ed824a03424f2c30513c927ae4cb85c093d321144b049e782d612aa4b0c54f12c20f0c2e044639376118a4f2c6b113c7162c177869c920707c400a81f491d316842d285c10a4a1872146c8e912060a324f0c18b0ff1277e02181f2933f0a144cf49dd88a6129a4edc025004603e24ecc9d50e0d275e11a814493ab20ac32849d38902129a4e8c19f053d240e050857712060a7a146c8e9060a0a3401e8957139a1fd44e7c16f01f50a3614689cd05de1fd24e6c58b0b2e1e7a3fac7f50e9d272e4e487a90b261e7a4e4c5890b0e1e6a4e3c3a7075a15324e2c38307020faa4e1c1730f01270612a8245049207c425e8548851b0a344dfc1611333053407a49838c4616bc4b1c28b0ac10a36177828c8f030e9c1d584a8851b261c4d5828f0f0226cc4cc825512c60a3431083bb08b2153c1c583ea851b0a342ad8987135626ec311860304aa25b44c185490a160bb24c1c987135626ec12a86230c0625b412381f103620bb2146c63704aa25ec4c3828d079e0f4c24689bf137a00dc4c149638a4a258a4c1c9871356260c31149bf83aa07d24c1c9ab0b5e073c0d281f0851b09544bd898713560fa44dd828d137e158414585a50c3a14944c149bf806e00740fb428d851a15823c0c7810b161cfa4ccc97b130e26ac2e089990ab615bc4dd8620933325ec2e0897b135626624dec3bb08b212924ddc3e707120fa2231c5ab0c66118a4dcc9b5136f1d1c2c9874a936b165c2ca879a935304b41f3411587a2045422b89a9088d122e4d4848a93570c8418e83e892b3093c0f848e9860a23a405080b90166029c05b86650e1a1c4439089ad0d6e16242c387190e3a05cc0a2804f05e20bcc4ac85c113561682474c2ef11d226b24d9c9af13631d3c2c3874a935f162c2ca87a8935b1c842c5870a9357062c40549a987a210f41f349a7851a24524ccc987133126960b8895893470f44229847f088d26861d683ab0b01267e190856092b300f41328958933b0a2c0d2899b87c215824b0c54f0a920eec4b049999332157c145828d07d20cb42d04999933226564c48995098926660d281b7122a16824cbc989098e2656195862093271b7c1be49919056193a4c7c5090c3926362938580931710ec1be49898a0613024c3c3d108a60f9a4c2c5231307140c2a443a386460e8a4c0c4b7102125fe01980fa92fb1d041be497b804a008c07b48d591aa03d24bcc3c70b3e18924bbc5090a9d25d637789738a021f1a4b8c71306f925be1df854c92db02cc22d83e692d721142604969864613124b3c50b098d259622984590c45258e422854892c3148c310495f8b5a185419e495d836a2342474c28511d1256e23f84870fc925661e1808692af00f40b880fa92ab010c0fb495381f603d401e88b0841b08340c94951806e07ca4a7c3d301ae027a42ec6f910ba1c0a4a6c3d307cd252e2c885850e9d250e01b89429293010c449494790521a0a4a2c8290cf9250e05b80fa92830eec3f2493f833e0a6249ec19f0f8924ee4148652927320a440848d591aa129a49bc04310d124c60ea893091970f3c24188ca926b16442c7874692671644379493183a222c2497c50b0f8d24b60d88864925709742a7492983a206840f949278752172419f492584be153a491c5010981191e285854e8c5b16c431f45a78c5a191c2d3492184e20ad418d491f85020a0c2d2491d87360fd248dc39d07320fd2479c1b50d65234e10b867c907f085410b860900e51f2610b87f88d071a0c00746578cae003a33ec67d001d196e33f800e8ca7196c00746518d22003a327c65f001d)) (q (ReplayFast.packedGroup 6 0x1e0c185830d0efa2e243ba87510cea0e940ec82a514722b742d687710c2a120c2018407067a0f5c1df804310da0d6400d85a29233037c48c4b6b96fa1d042c5878317121dd415082a316d52e0e1828b8297132df42cb87408fbf0aac3ef4b778efa06d45bb88830df12dde1bc837706e22e145bb4b87825e04ac2534b85876a0c143c14b838b161e0a5c0c17f06352dfe0928122935304ac4d44b7d85f60ed43c14b7b8ab626325bcc17314e920fe2db80468cf306640e440678cf201bc03382dd059220fc37c4b6d81920a7a3becb6d0efa0bec2c3878296ef2c8c5bac84b0c112dce1f184c4832f01c4037837905920b2c1108137032e0a7a5b8c0470b6e16b21dac3b3076a160a5b7c1750b612db63a085950ef92dae3a88675074a0a9c51c830b061a27bc5448a2d03e6006407b4b6987620ecc5b3c41b08112d961d8806f076603a42094b63836207c25b0c52d0c412d7e0da81f28127024c1534b5d833a08825adc28901ae0a9a5acc2a910352d5e2c8874096ab06741644b538b0a1e0a5a8c2dd0e352d3e158881a969b032414b4b4b836a1c6a5a4ca01015a168259ec59d0b6520b605c86ae842f066459e8217105a294411c482d967a20b25a3c74b0e7a1d3c53e874894a3146c5284b4584c62192416c05b10592d0e0e287cc96830cc423983ec967f01044604089827e050c044805e967b047c41c4ad9817228f456c8294967702e41f34b39814e253259bc26504aa256a59ac56b08fe160429f84a496670c9c4b34b31823e0502597c2ab05352cb61248580965700f407c4b2980c21922561c11f05952afe27d82c8951b033c1fa48d391a60b220d1c1b30346169251fca8d098928e601e8aa2941f0c8451f49678362259a4ffc31f1471253e053894e93070c744c149a19342283a489c9ff12251f9e4e387e691d30eb44744a978f022afa544c023152d2a1615487bc92830eb4542463d874e25021d5c3ab1511168e01385a2822b15c408a45a78c7a169a4adc3ab12b528e61d58a38942b0c7456146c18d822852106c28b0419253e144894e84130ae410449a38ad6268a493c029124d2176146885c964f033c33e49cd8192195a146c51505191fd64e687f4964b1be41be4b238e560df2590c77f06f90d1e0188346868b00c41a2473794ba1cda58fc3d107a616bc30b8623163b0cec4fc4a97807a00dc54b4b1b84360b3a58cc0df14912c5e0e28650962b1e0c1be4b138562260640d86508a97020c040854a8f4726043d14a39890611fc51c42538a16094c2a44b0d961a12aa588c5010a8d2c3e0168031081d2c36228857695b306ac56c434380620d0a585c33307e92c261e0817509552c1e1e084a8960b0f041ac47ed8fda0fca581c03306c10e4e1c983cc9603028414e4aff90260a6257ec81b0d05196e14c81c30cb52bee14c8af98386202257bc1c30ca12bd60e1881495e716143834af18b2216343a541e58b221d0a0cac19503c92bbe2a184ce95db29542014aeb866a0d72104c4e3009a0822574c0cb08560fba573c0b5007203ea572c0bf01621a92571c76b0f1a221c3904ae18d860df256fc4df0682135256ec3b10766104a317c00f0cb618bc016841295432a841534adb836a0a0c052829495b312f444f83d107d12b5e22a847f094d2b5630e85c30ad21582569c3ed06462b462bb8501097d2b3e53b83ec959b106c2074acb8a162372564c12b025e12aa563c45508fe1292562c96907d91f8e3f184c495871674560c60b065d2afe11f84ab094e02140a885ac957b17a42d64abb8356169255cc1b5098d2ade23b8ab58a2e15da554c2a915512ace20b8408827b04f409f4ab1823604c2557c07d00fe153a556c07f00f612a2555c0b311392aa65228298954f058407c4aa581b6052c07c4aa382e203e2550c1eb01ed2a7e06f82a6953b0ab414c4a9b81be0ce4202855f054d2a6606f88da952f28b42e04a9581ee2a4e05380b70b412a4605380f69423284407c4a8f89da1f02546c1d910c60d342684a8b877e1292544c48508fa1f9217fc1b503e10bf617e82ff0fc92a1e19183f4950b14ac29187e495070efc4234a818142235253fc33906ad29f629388a490330acc40c4a7b819e0fc253cc4f10ac129de19184be94eb0efc2544a6f881e29bc2044a73877e0d4a538c51b0aed29be0ab80e894db149c26640538b7e16ec0294a658ad22992535c3cf0801263e281898e94d3153c533c451108929962b587e494c70c941a94a61923e0a5252fc5c10b8e0baa52ec5850e72164417d872294b7119c1f84a598ad616024a0c3c31281295e285854894ab156c5134a5381662212496c2591259294628a837c949f13e428e4a4d88b60efc0b684aa94971ecc4584a4982d203d2523c33910e129160e187f69487098c4aa47ed8fda0fc2520c42b07e528fe1e783d309a21684125c6130675066e125819a947b06f414a419b8336088251dc0df01e928e619d86150c39172626784cd03ae172251bc5030f8117262e4833a946b0ccc1f64a33806e02bc07d4a318a0e1f1a517c1b104ba2192516c28705121682515c32f0bf616d2514c0cd053d289e24185808fcf153c2a483c307761f9a512c1c50ff1288e2a481e9099d288618183010b59287e3b183410f1d28761e983e89437071415e8298829305240a784a69433091c12081f0942f) (q (ReplayFast.packedGroup 6 0x2694518843b0fc90bd62b280cb085a0f6c23a8881114625d417a849902f2047409f49758aca10b423a8bab177e25d42bb4bab977e15dc40e8922910311d4065842b020615dc0a283a116151b0e5c288608acb1b0c2b288330e321d1c16882dd17551e0e3c186d28d87159441988810db21b5436186d50db21e0c5db48818aca0bec44088330e152206185830d0e8619b439f812501d62204211874509062fac0da8c0b96e622ba5f5c4a717d61292440c74312ba1cf21d9c3b30679030e19388ff11020f940d281b707a616a42e680c28acb159460144c7865622341c684c698070bec3a34bd9823e2f622b2c5650576300c26482fb0cda1b643a18c0b08661d141a4848310a22f2c071830b054a257c55681f517ef02045fb4c0b8202108c39e8743181630363798a25053d302e0d888d0981307144084c07898a301619386f698073014601848305f61b643a181d9079e2144151857b8ac215ec2674c0585f61d22601cc0305f61cf4211874498070aec08082fb0e860c9c5094a978b4a2a5a5e1c2dd0f770b7c368829d8e0e0b443bf87388217042c0268bc282170334085829d005a1eea26ec4dd0acd2dee5bd8402980300ac0854bc3819a1fb25ddcbc3177520e6233883897ff05342014bfd955a07d25edc12517b52f5e5eb871a97f7096c5f34bf9871628525fbc08509512fd623f89dc97e70cb426249098ad624225f8c6430a612fbe45487dc973f05e45cf4bed85aa1cda5f5c0830bb92fa618a84a697cf2ab40fb4755863e0c843aa848308012f962b6827f0ac12f8e23b8b1497c30ce435f4bdf804a00a420342f585ea1b5a5eec2dd0df52f6e16a8b690e112ee65dc86ef05c21ada5ecc46b027d237e22d88de97af12dc4054b0782d62c1a31ac6350c9611941b6852e97ab11d409f8bd38b3615dc08f8bd18a7a26925d5c6ff17561cc25e7c2d10e620b7c36482dd17561bfa5e6c4a706e2114c3104bcb890629aa4afc3a912bd2f265e186fa978f116c44288ff015602f40d285a49753119c5d44bc5896a2c525e1c2170cf91266370841b08ea12642bb859b0a26145c4c98bc1823e230a5dfc5770a32166a5b5cb6b101523fe19388ff110125164a286fa977b0b7c3684bbb85be1b125dcc2df05ba1ad25dbc2dd0da52ed60e188109767206c40845558aaa15da5d8c1ab0b412ebe0dc86fe975b11dc02c81449757085c3414ba988e212d41be4ba78e0a18243674ba5830a05ec0394b6596ca1b3a395c72b0aed2e8e0f1800e97430bbc39b4109883620da073c109021e039c0258072973f05f40394b9d8a66002c3244b9b892a160a4b7c26312dd137626e84e306892e663a484b70ff12e5e16f82dd05a22e5634986970d36085c32b4b938a3611dc2bb4b6996d20b7c16886b8876b0ed43cc4b918a3608825c1c74905be0b7416886cb16ef1c043998b75842e23925b5c2d10fed2da639182d90d752d96235847716412d76238837c96af11444484b538a3614545a0c4bf15db0df4191886095bb105c5a04a8588e2119c58a49a58e96144c4d24a7388ea25aa533c78508de1b12528c76f0de5279e05080f492330c8c1ac47518ea21cda44ac5851129239e2c2878c907311c44be481d837206d436947e18c7e12323dac4ab087a12323c1c2170c9d1dfe10b865080cf019c3da477d80ce20723bcc06714a1085e033821684db019c136437d80ce0df2039c06700e51dd60338217001d1dc62358701096a2c923b7c067042e1fe23b0c51516291d4603386d1042e19423a0c475032e086c35a472b88ce11c4590471385a21cda37cc5030fc91b7e0468091040d1b0e16886d68d470ccc33ac3990aed182603382171021180e25b881486c70c8c1b143b5896e1a0a1c1c2df0d9d0de616f86ca86e3129c1c184a8842313b4260419788ea119c2388ae0826f08440c9407189ba0ae43f0406780ce1dfc5a982fb16ad01be53384aa80cf01c43a0806700de0bbc395406f8aee2dd41b8877d0a7a0de428e406780ce1c4c038806f0e560bbc3a0406f826e01bc37c41378446065a037c6df00de071c14f8609026e20e21d2c33914e50dde14984c480cf0ddc395807100ce1d021bbc07105a21d02091c3c313cd03a630182e880e32e0c39580e90dbe0ddc038806f06f20b2c091817f12422d7416440e980de03a41da8783074a158c36f86750ef22b7447384df0b2e1d843b886a30efa0dc43ba8437077e120c252891708a228d43b74675876a1e0c33a877d0a4e2b743b885970eea120c576467592321a8a1d9c5af0c2d0ec60bf8920874b0e945c1872a874b2a1436f83790592066c490817f0d86165c3ba8b770e2609f40e683b107660a9c06a83a516d2102c3b78423110e1d821d2c7710b161e0c185830d0efa0c4436f8b6b0ea219d41d283790336088c490859702b205fc3ba86c309062b5c25483c30c7a1efc4c24a85839a1b7c1bc86a317061cac5b2877101be0a9c13e82c90e262a140cd4b8f814a02d42d745e38016178c0df46df96d61b7a5c6c07b06b12e2e19c840097130cac25f4b858646131a5bec5a3054d2dde1bb806f055620cc4834b6b96ee1c4c1bc837706e22e145918b7d0e8201bc1658b6b0d460aac419812296d70de41bb8371170a2c8c16580eb02a62dac5c48919054d2e261bc837706e22e1459182cb01d6054c5be87410b16) (ReplayFast.packedGroup 6 0x30ce0cf8c0311062bd2618c3cf1715300e6018af9838e2be2601cc030da530266048704985f05bc2e04947857a251a616c233059930ae377884b101530a600e83ea80cf04ec23580670ef2086411c4c03838a193a57dc7bd15f52fae5ae86cc8afb15f435b446388c622ca3c1c7830d6526464c886d280a70044029422b845613024bfc0a112fe080a5eac049140d2f1e0ee8192917f144c45f49cd90362732403c2fb0ede0bec40381b91831271628d897c8c530914267427f84fe0a522dcc3eb095603ec03f89c506a20f1c02485b90c511f0e0d587c2978b0c9c39e480785f6019434e88070e852eae5aa87f8923f0cb448f4b0188b22c025d1c3bb11d12e3655680f896c300cc1014b478a2a086c11b4b3188d62cc258bc84b0ca52c0619583ea95fb11641dd84aa93ab261c3e048b794ca1f944a084f4900f02e4410477f8b4216d4024441186420c743a988770d3d09ce58b829882371dfc383406580ca1d3c139872108220acc08d86d10ca220a4170870688230194139872108221f2615789808823019420886ec8dbf144c58a441180ca1d3c20886d105aa0b8426ec739085b1c1c4258650882301941b287a90e9e09cc39080c9156e2754383825905a606c439c886505961e9408f8bc486cb14f42cd42b98082168a139c0650e9e0b7c368874f05ba0a72061c1c103c6080a032c065018609cc13ac719055e2bf2139cc0300cb030c17d880105f601943854071971a12a2032c2fb0822030c36f874504e610b415c80710b1a13740328b4684e70bec20880c30f920d9452d827516c209ca3e4c0cb182d0d9636f841108560d0c17d873d0e8a120c337866d0e761cfc061836502b229d41b884a90e960f04186830b0f9229943a48a2709b2147c5d184d486cb0bec208836501851f2619c8407054a13421b2c3050e462f5435d82e30de60d945df42758aee2d842cd851704e91b7e17d8411083620dc60b436588ce09ce238827480bb145410d886b046e09cc02e427592fa1aec1718b690de61f2428a859b04ea201c11b410b855e042a0cac42d106d019615c842d009a138c45b836506620192048cb0107cd01961e680650122065436f476f860a1c8a2f3c50b077e2492208c0c308221d0c418871505a21cb416f8bc70d89104606182fb15fe0bec336873f01d60c14186830b0e46104424188df17d6243437981b916e62082208c2fb0ede0c143918c1905c6030c0f380eb037220845b981b90e8a0c2c186827d0cda1cfc5f5847b0afe179c47f82a70e7a035420845e797921d1413e866d0e76308c0dc88ff0e7a2eac2d785a10c2e179c19d84cd03c12eae0ee8baa8823102c2088337099a1d22613c74910461cf241ac2af103620d43294c25818206f44104c23818228f2610c81b0cf91dbe3b780c305f62bfe3ff8aff0e152f7617086ce977708bc25f476f97ba1dbc3a182d117761cb23b7cbdd05f630843a288df0edd3086211873d110e1dbe35d83050ede1c8a50ec0ad1439307e14989aa983b0c742624bdd983a2f743a14c1d84fa03ac60d82dd0e7e19b460e87450906237c42880e303720a541858b7317d53076211873d0372234260dc2fb0de5305617086c898072f3c3a340c38186300a5e8c82b0d050bd62418a8a8187030c17d82f517a230543854bd197a20bec60b4c19921a1bca60bc7f90d760b8c5b4884b0de52f4606182f5106d2d8623a857717a2166a30dc0cd16c10ef631e852f0c36192c1de85b0982b0334609c3f318230c8c50949a5870a2692061c2fb01862bc417d86d917a719bc42b8bd296232c442bb4c0f85661fae33787ea97a7217c3a44bcb879e0f4c0724bc9815a253249dc93b0d692f1e16e8bc8976f215c38e4b5d8e0625d610b88149033136c40c45d98dde15f610b880a823703245b040c385ea0bec36c80c3061a0c2c2be847b090615fc3a287b90e92046c30c873c823704944ba874280f3116c05f888107ce17642d683d302d6046c2558079026115f6182872306160c343a1845b0cda1cec39f84a7094a05ac2df85b10b5a189430b8bc716ba0b2c429857c96bb2f2c446833d0656215c1e3457d8e7a1d1419d88711755030e17d87430db219b439d873f05ea03ac35d8305061a0c2c3918b5d17d611ec241857f0afa1d144cd80c30e7a1ee45d5c6190e91266e13e81b5133622ba5aec45117a60b2a505c1f51206011a4d2ca0b0a210bd617a8c028773119c5ae42f5934a106c2158343085a0bd417d86d90d761d1439e8483160e0c14186830b0e461d141648a470e920ee42bb8bbf0b36154c2898551033613521dcc66d0e7e16c432584830e7611442338471094a2a2c4be83b909d629942978a2696df20a400749a598060bd417d89a50db1289614c8a250de52d86159829a934b1d0c35d845b0cda1cec39f830d0616269439e84230e8a120c1e7888d1796129c25283e7070205ac0938a6513de257c4d18b610b012696185830d0e861aec4bac66d0e761cfc4d2816b12e926963a186bb08b619b439d873f09560f044ba4881817e22ac44083e692eb2f1c2d6488187a6068a2b2c885127a23fa24cc16316dd0bd617a87470aca10b423a888111461c6416e8bbf0dfd0bd62b2842d05ea1b64215873d08361d140658475090619b439d873f060a0c34185872317aa05645df857709520dc453a86f30782)))) (q (q (ReplayFast.packedGroup 6 0x2a3e5a787f894bb1f1c36c4a4584ca09543f246278c1e189a473c2fb11cd28ee2418406940b033c0a249c785f61e3401a86b093872af40f049338a82219247dc37306f6147243ac4030802038c4af486f84ba2d8a42ec581047e2992063c38906b1025e07a80f90026031c04c80970ac1210605180fa851b1bec23a82d10de215dc561828c8fb30bec49987048faf10ac1f84779805a3002395c6f30e5306c436c46798cf21f32389c44907e9182618a85dc8a7329dc1fa4383875a2ca429842cf8b0a1ca4167871f0e2618241c142cf8e520c4407582cf0142071a167c5890f3a05cc1678a3b0f290b3e39480350f1603ac167873705aa1f5a167c68d10be0b3c3958153089614e2395c8110ef212e439547d78fb21baa29cc539049a105c1a242cf8fae0b3a3eccc5f0f151e064548a748e5316143948bdd0e091ca62c280350dd61e2c38282dd176a1c7a388c1bd157518be17082dd0d6d181e209867e845708a4115456f8f9e01ca146c28d10ba144c38145398922103227bc29f033e23fa175c2730e0d0afe006862e849b124462d40d18a92273c29485a50f8212042d6403585f600d4029c69105de1f6439c4035862a00d405c8a3b062a034401a89db05a20b7416f831305f6162405c82f705f2270c41088bb130e06d400a8587057e09340298734849b0be417b824c857f014c366424d96ba014e02987d104630f0c118419d8ade1582068c589179e00d2029ca75007e31fa01ac05301a21adc621803481a3014c01a83cf01a20afc38440d18b122b0c01a83f90596047424a80530e320c5456182c901a2160c2bb84fd049a067427b8220842702cc22d889c80a700d41e7858505d60afc18a8213079e31e44b68afd0f0231bc18980530d71084e2c48c430d91014e164820b0596044417b80df129e03d407c82130142014c14f819f10de300a175c0350b0a0bac6388607006a0f3c15f80350b120fe418a83130a72245c118849d18d9181e2c483cf0c0e0afc39846078b120fe41658ac3023a181a175c2eb174118b61e184aa85d7161463a42318a9a23ec25440d188a211dc2538a0512e100d601a82fb0b121c643328711062a0bdc17c80d10d6e02cc22d8c7c81a300d417d82ef0e12162438c82cb0222253c09282c904160be417b870d0cca1c4418a83130b0e1c744a185c10b6216b42e3863f05d621d406880b7186a28b452e40d195fa03ec4c38a4500a627f400a8505046100d6177803505f6162418a80d10e621ae4394866901660bdc17c85870e6a261c3ee894318fd034617d8589006a0c4c54782cb062a04442c3862d01a2271c4ed82f705f221044a185c10b62171c31f82eb01661f744c3848c90830b2c088894f138e158c07586ff1082084c372484187b62102068c0d1053e1dee0cf88828c5b276c17d89c90d9a1dec17b82f912da02cc22d87dd07a203ec098848d00ee18b2547c3db062203ac2c286cf05c21c1449c8841057900d61778034838f0a7c0e3829a8c0f31dc5cd40358b120c5418986070e620bdc17c8587006a1cd252ec51f0b0611ec2538bcd07be29e2522c0fb130e1f442468a7492870f0c037885a806b297418880eb006a0a7c14d8a45057900d657e86690e521c9405087f701ea03ec4c3818b01ae00d445889fd002a262201ac3c310b600d4547854c8c0f162429cc3150a71084e18880eb03ce250c15e829b053202840cf89ab042631ea29cc2c918d60b245618587190213f4126853906fa2e4c3034c8185922b0c2c1847b094e11442bb8abf06fa2e4c0ce822100d6003a63ecc7d01f531fe316848c98fb261c3ee84ab091a01fc3164c7b8b4607c227bc4f70a3625c263cc3cf0b0e27244b686cc98ef0b2456184fd049a06741108b9306f931c62c3831101d627240b980df01ea0284638829a98eb0b240ce881098e70f441f34607896e181a638c29f15ea0af24e1c9c30ee526660a5899898df05340a8885098db0edc2b183db01d610d439783cf01be22343db80f906460d2c19b803306be1c9a58bcb170d6931ae0ce868298d301f445d4c6783162022632c1c3053d318e25c837c98c30cac28784be97d70b4416f82dd17d61cd20e3c1c7057906660cc88e492eb1c0c16f897498bf1b3c0e387cc976b2ed43e64c5d87ea246c1994c5b882631660a9844e970b0fd40cf8b8498af0e6c1fa435586520d5215cc03b0571180e30187a0972f2e5c34c4c558ef215da014c029004e134227fc7250ada267a25dc4ff033a12ea629c1c7053d310e06f8c4298a33144619c2af186531465b486b6989f06342f14c4d855e2bea40fc6eb103e1aba619c81b0ca52d2638084b710112c7e1e78b1e8edb03045a443a7874e1db2029c02300a522d626f88b497b70c445ed4881940222021dec3ad07792f363c08bcc8edb008c3b64aa783ce30ca06ec0dd154d26961d389a480bb0dd402e405380ee014a45ac4231169257e014895e989703244054b4d85562d321cdc39b066527364e6829a971314245c44c4984360b22623c21d1015311601180270cba098c0fa4c4382ce02cc07a4c41855e20cc3de86b488c715a42b5855b08c530fe2be8708987b22f414f4c3b864e30be56c84be82bf057c617497592ea1b3261cc31d097d15f62be86ee986f010c0fa476d807a010c3b640d187b603ac068404b8096043a61ac25f14ad) (ReplayFast.packedGroup 6 0x194c0bf87f900ca0aec0fe83e306ed0c6616e866283fb00340cc867d0522199c03180310056208416e819f1012161c34483090ce60e3c0fe8873066a0f341af43098ce219dc0108327115a2874388898e860f00340cc829101a604cc0bf87f905962daa148c00d033219f4341802b005a0a44155810d0ef205640bf80a10ca6116c018802d113a23dc2534291851e00340cc867d0d0600c4015802d0ff20a4408380a11896194c3ee845b08f62274205867e8523003434187f900ca01ac034806302b20624148866305a619ac16582c9026a088427d85768523088c006828f024a1fe433b80210b0e1a244a182ef05ee0be452f419980d2018c015802d033203343bc8107055620bc0c44199801a00ac0168667033201941488653019605fc0834291805600b413680a10ef20c64083426d805e00ac006882105c6067c40488af1006197a0ccc667001a20dc32982df028f162c337407980d600343e982c915862afc5c8864c809f013c3cc80790b2e1d2203cc14716a21c040cc80790e35051e1848732826322ac1f58c73179206f43e1407996ea0de2027c30708a2066438d87770eb21a1c3428131009e11dc238839f073a1b2c3c382e305b202fc38088ab0b16067c3d28987047609c413686e7028e0c2c03c404f8262013c355830708a2066438d868705220b8c16c87010e6631241be84670f0e02fc455819f094209c42ba8237042a2e9449044a18332310a148c3070d9611ac62d413183322e0c38d404f860e114447287a103321c6c3bb87590d0a1d943c3890b0522013c365846b08ee0df427589d4809f0c1c22886f903321c6c3b28787121612841f5801d033e15d447287a10d0a0b8c0b488a70f621c041e18791022204c40278055047616f413888810dcd1e4618386f903321c6c22884a10eca1e1c2c587a50d0a23943d088a70786261c0b487b10eb203d40a482d90e66242c1488777059a082c1858ad9116d1d9618386f90b161e94250845111ca1e8423a86cb02d2224407a84a70faa1d9406a847b0f2225ae20b840c8df3066438d86f90e9125861e187cb84ca153a250c1990e3602c405c84a08df300d416f84a18f0e11d4365430983320b4438d4307860e2d4c3c3430791ca1e845c481990e3623943d086f912d629840d581bd130e1ddc3ac8685060e12fc50e8a36860f128436583db03321c6c24d8579100e067c0dc870116961b9c138887311ca1f2c3d087770eb21a1419384bd0eca15dc28a837d15861ccc5f28307079e1aac5bb8790860f15b41838309134e128c4b0817118d12dde0bf82b5009a108c0874a6191ca1e844c384c5065629824b5c96b03320a4c38d4b5183322d4237cc7a50b16066438d84a10d961d2416882dd16ed12860cc871b16a61e1c16f8749094231da251c5ad18de1f92250c1990e3602fc22d88e50f4220141968b89130e2f243bb87590d0a31d40ae816b09462504250854d0a8e08fc37c4c7583321c6c47287a10eee1d6434284ab07862ec25a9c7cb03321c6c42284c10aee06e45a9870094ef29dc43042f5877e2b1c17a848308ba12a4583815d128221742a64a6183321c6c3bb87590d0a2624262861d065a2982637c71113112ec64108bb113dd31b617487110bf9128e4a0858110ba22cc251854c98d7116c6364c63937a250442e854898bf052c53a47cb83321c6c3e5873305a21d242c583050f491f2e3e587010142066438d8b3583722082472c8e50b2a1d22476c41b07e1239617d8c6e833323b436588e50332318a044c11f011123b647688e50e920b8463e48ed91ca1d2439982d511ca1d2439986cb18c6317c169870091cb23942ca87a091cb239463582ab0d56165c3cc82a90dce1ddc2c587a5061631e42808c750aee11444768b3506fa0dfc23b84710d961e1c059895702b6140c4fe4c758b1631d43d24c798b161e9463a8c7918fb1f2c3804c7998f231ac15486e705561aac2cb87990b161e941858311051e1ddc3ac868504ba153c2a483c30776148c182895b094e27bc0b485c705cd31e663582a90dce165c3cc858b0f4a0a3c18887770eb21a1463c87010b161e943e58c7498f309742a7854907860eec2518523060a27bc2e3862115ae0b9a472c8e518ef162c3d24c75860a1cca472c3050e660b2410f88e4923b24745024113860216b42d28113129d2cae0b28b2a82b7036c0ad80f48f971a1c3e54c71847a249a637c5870f4931b60ae84a6914f116c4534c6b83320a62631cc6316da1aaa631c749006a1f343c34c5f838a239262dc37d09722392621cb4b0dcd2f762c8858f17b9300e1a48b0a9803032c0a24bf9878212925eec58500c90ece201840101b20eca5dac1c30f9920fe41f8644974305c401e84ab010a07da5cdc47306622ba25bec04d09be08124eac0b9121606f40d58c2f06562f244ea4b6395e21d32551c0a1115e193a072c2a7029a03924e2c9710972202a4e1c9c50de51cfe1f6833118c5106624d8579157610a420c873d15e21d1453e87490e7e13042808ba90aed1cfe5788a7d0d3a19b439f81b5035609f406f830d06160a9c55189c296bb010420fc26503e9106620c841f15752a8e01f8aa2969f02c458c49c58a2a2712052c0df036a22bc05280b5054e07442608bf909892ca6142830316f9294652886ba957b07643dc82a704922a2255dc8070e9d)) (q (ReplayFast.packedGroup 6 0x116c15f8663035a069c3bf42bf8ce200841118c6c848b00d4122866e8443003432b80ed0cfa00d433782210fee0c14122429188f60afa122c00d0331088600686830cae03b433e80350cde158c03c843901a600dc33f86710cee0084122822108a2116422985770b161a442ca86890a760a4425483c3061a318a148c02f0ce2008424e85470a9e211c2918b370d0e2b7c32f4221801a1a0c32b80ed0cfa00d4337856300f210e40698037094e12ac2c586910b2a1a241e18afd08f62ce401a866f0ce219dc010847f090e250411080a1016e0a7c14d819f0552197c2d18a0284430d2433f8677004200b41104245806a19bc1a4867f0cee008401685010aee162c22886910b2a129c2558b39090e1a2423d83c30a8a14fc12282218442197c42185c9009d091601a866f0ce219dc05080b7053e0a6c0cf82a918f6197a076c0ed0cce00dc33f8079082e19cc069800d0d06091414886890a32144c28b86630c9a0ccc0dc891110c1091601b867f001a1a0c018802d048a15da148c031005a1e02076c0ed006e19fc03c84170ce6034c006868300d200c4016841308f6125c126ca7506f1091622888a9094d061e021886281db00dc33f8031005a03b4224841281db00dc33f800d01da1fe4018800d05f6093432840ed86e600dc33f8079082e01a403180ed030e057e0678b0a820f010c4aa886318e207ca076c00d0cae0dcc01b867f00f2105c33980d3005e00ac58580a110fa197c40782a90cc622640cf88830d1209ec18d40d3801a195c03c86830ac605640b48653020e03c40af866701da10e406780d308d2315c50240d38ac6056400686570d0605cc33781690ca601e421c824501a6197c32687cd033e218c25a8686848b033c239891c81db057c333800d0cae041c07880ed01ae1a0c0b9866f02c205c401b867f00f219c433b84170cfa088432f8245141a06942d188b1047e07d2122c6710cee07cc5068930844300bc01582a9044207fc10384e1154d0886015802f101e198c1548987049e09ec34482210ef60812110c6710042137c027850b0fcd057e0068657020e03b434181730cde05840b8800d0cae035c41086710cee00842c5869106161c442d641478d12198c1df822f0a9d041e00686830cae05a40b9816102e200dc33f806b00d2018c0188677004200b415382450b8a17fc0a38691060a19ac2098853092e0b341bd822104460ba2069c00d07b62c9c04bc2a9053500de006865700f21a0c2b183f901be10dc0698651006e028414880f4806f003434186570ac601e41fc843701a6194406f8037052203e201bc00d0d06195c06f856300f20fe421b8435006e100c23e847b0f6e034c32883db0692025c343833d0c2618542c185fb0a3e14d434483490ce219dc4c78825097e151c1c0832e812f0034341865701be158c03c83f9086e10d401b8403090a1edc069865107b619c433b8021157a209408382a7099e157413e828705120a1451682490b4e16a4187815f00fe173407a84ab025e025a083c3490cee091426587d100fa01fc2a68378806f003434180d30ca20d2406f83f90abe0f5c153803708f612141fd82c302e203e403e807f020e013c47c84cc820f01e4083851f0a6a153434442c3848a19c433b80210b7e16cc16180f501f2004c2d1804885870034328829182e6051a01bc55f01be0a9c12283d507ae003434180d30ca20d241fc8407006e07640ee81fd0522169c41280f70032006c26242918ce200844cc8aa500261dfa0fec17117190436260801d097d00de122834900f2003434186710cee1a1c19e86170c2a17b408385350d1200dc0f0818d131e130201bc6150c2e09143388677004228e40e885ad0b5e00dc552410780d2160c470849506b61c4a069c34901be120c51d840306160c342af855b054e289c265851f0d0e257c4708a3909be197a03cc079020e003406986570d0604340fe867f006229ba0fec0a1001a2c6444e8b270ca50436050800d01a6195c34186770042199c13e8821021a15e4587867f01be266415380f701ea09140c6807b002a05cc2e585a705860f5c04f410d820e003406986570d061a44183810c80f301e4086cb0f0cfd01e6035806900c607f43fd829100d601a403182ef0cd6296c03c810c86f3161c344430f8ce219dc01085cb061e05c430280f501f2004c2d24377816a28f2148c2910cdd0c1e06f827d054e09143388021090628ec18687d5094a100c0b8855b07aa289c26583bd12be0d2c42a429180c601ac03481fd0ff60034069865701be041c34186710042162c3488483060a28ec186830b0faa1294201866b02d2157c2ad83d50596194c1f882a7144e112c23984cb0c9a13ac1de41fd801a034c32b81fd0d05041e006868301a6195c587867f020e028422883f10cfa07f601a89170cde120c0ccc58b0ca1017e1d0864d0a2a017a086c069120d041e228806b00d2018c00680df1632266408380f701ea194c3fd807b093e100c2af83d7054e09141f88b270cce208400a818d0b4d041e48b80df1115034e0068683005600b40cc867d0522199c1838107021a02840698987066a0ad43fc81fd00c90cd60068aa2860f00340cc867d0d0600c4015802d02b20c1c25384ab08f60edc205867f111a0c8c1af83270ce50c1e18387790522199c00681990cfa1a0c2b1845b08a6) (q (ReplayFast.packedGroup 6 0x1a043ab87730a460d04114812d02610d0605c8b3484531a043ab8c6c828f1d5c3b9855b1352118a09cc6e504de2f3c3a389b50fea08a40e688f504de1aa413e83470f0a073415380df0f1e035c06a8bcf0e8e26d43fa86810eae1dcc09c8c3b017220840cf827d136a165434087570ee61d8c0a38c23185e06e45d883230dfe01d41b08393079a0e5443d413980f204e444742298f0a1aa405c8821033e09f43728747136a1fd434087570ee60d04101822900f230ec3b142298f0a1aa405c882104fa1a043ab87730a4e08a456c85270d021dcc2a48547010a1ecc1bcc30d0f7d08a611782290a910d061388bae84df2f3c3a387f5060a1cc41378747056a0c6c164817f04f61b2410a8340868b018c164426f860a1cc4138827904de1bfc006834486b70b2c08e826c868f225417d8934868b0b8c364434185c61bfa19ac0cd11d90c6601f88c0861f076413e82a7029a21945af823f00fa2dc2184c735060f2d5440a42c39096003a006c00d0add0afe0068b9e857700343ba4291801a2dba0e5c00d039509ee0068ba481cf0034073426d801a1df2039c00d00e504d609a805e84a3121c0a584a6849b02c4524424584ba1522007c00d001d088626484ba809f206402741e38c32013a061c0c3009d072e42f804e833322d402741899086013a0a3ca1f009d050e411804e8273134c027413583c6013a081c341009d03b629b804e81c712dc02740b789b2013a03cc4df009d01ae26d804e80d3135c0274063899218aa02fc4d5009d00de25a804e806313241a3402f8992139a016c4c909c900ae264834480430e641ce83ec801b003401087f905f600ac328402180421644346402b804216143464021801a00ac3fc82fb001a00842c486508057165c010c00d00be19f43418021006e01e4015866711be19fc21188870ce500ae006868300be19f4010845b006e01e401580a1113a19fc21188850ce500ae0158b2f006d00ae33b802f001a017c33e86830042116c2b187f9006e01943ee847b00620f9c00d807905be199c0508069024a018c0c4802b005a0414157865f11ae19fc23e80ab08660d240758671053e067c07684c1131e0de2018c031005a0f3c303402f801a017c33e86830042116c018802d005e1fe44468bef0cfd00be006805f0cfa1a0c0108037100a028405f8b2f0ccd00860068653016e01ac00687f9006e312c34180a11042067c02f867d130e01e40808065005e19c401082f90626161c3448335061219cc2118b7d0cfe013c40b84bd0fcd01ae05b800d0ff2194c01b807901c6040c035866305360b74333406b81c600343fc806b00d2018c177866b172604d4326846b023e15dc6168142826b145410d8577026a0b32071c563006e00ac016810501c604e414f82ba827300dc015802d020a00343fc82af0cce0c6401b802b005a0414157866701c601ac03480630272051402d81470cd62f6432685150aed04e6035806900c611ac23b864d028e19ac43581391635051e00682d10ff1038e01b802b005a041400687f900ca017c33e819f01c60abc0fd866710420b7440488d10ce6161c01b8079084619fc006805f0cfa018c018802b16e622341918361079a0ebc43c40e3801a1fe432f81c9033e161c5c98689168a1a1c25a864d08d6275c2bb40b7801a194c02f867d006e01e40cc80b70cfe108c33980e3056a257432f40e3806e01e42118673033205fc0068683005e00ac0168105014220840cf81cb03fe038c127827b028d072e01b8335033305fc015800d005a199c62582ab020902de01b800d0ca605fc015802d051e02dc0cf88210142041415a81ca816f02dc111827d00be01e42b183f908660d2400683110cfa00dc0758c2301c6197c45781b5015a03b42fe82e9060a06620d3c1f100fa07ca076c671004216dc2d281d103e207cc03e804681c700bc0158802816f198c05b80d381422cd205bc66300be0034329803702fe0c4433e80eb0d0600ac3388677004200b408282b50cbe0b5c0d68821018202b451884c716e602dc42884a717f6038c2ee85a304a207c205bc6710cee120c23e85ab0ae6266a02fc0d3062202dc3338079006e106c33f842b0ce60034341805f0ca609b45c38ac909060efc4d9405f80d601a403180cb02fe162c23a8c010d220c1433587d317b2017a069c037001a1fe405b866700f2106c33f842b0ce6034c32f8a470d0e12d416f819713d5034e01b8065001a1fe405b866700f210ac3398683005e00ac06985770b0e140434483bf0a9e249412788090a2a146c326833310c2028408088b91041034e006847505be194a05bc03700d2018c015802d019a02dc06982af020a20cc0c440d3806e033403c841b0cfe10ac339865f148e1a1c14f819f098a0c8c5d483f4816f1f7c01bc079001a1a0c035806900c600c40168657006e19fc05b8651048a1fec20b84130ce611ec006858b0ff205cc12640b780d2018c03580d304fa199c14482870abe157401b867f001a195c03c868301da2cb418682a303fa169c0d380b7015e006c3fd8653142e1f320d3c06b00d2018c07b8039002e19cc1f484170ff503b601b829081a700dc33f800d0cae01e4341856301a603b433e84390692088433380b9117603d441080d7048a069c23d802d1086013c2bf82a5099d069e00a80350ce200842538305155a) (ReplayFast.packedGroup 6 0x7ee2358be283f3019420a419b8b8a1e343e486b10b821d3c0cd81670bb9066e2e2878d03360e4c3e486b10b821d3c0fc8797139615dc28080df01ea028407c8c53053e2abc0098707033e097c49284c306a216b20fcc5c50f1a066c1c983e915a5066e3e486b10b8a1e342e0874f13020ac40b984150bca1ce417b82c9033615dc22885cb150a12ac14f84fd076e07ec0fc855883370b243e486b10b8a1e343af85010aa6155c28c85130e0e0b4c0cd8ac315ee1b4414f8203098204340508033035204e22f2c5c105de1d3a2eec6d115ee1f322e6c3e907e1172e2e2878d019e1b4400782d50e722a142e4c21f059117163e486b1006a1d3c2e0c2a91301053e19c83271862236c13b84cd115a213c1a9814f048e215429f83828b7b143c28385bc8b7f0f941f583d107a602f41f085bd8352159a2d8c8d30df516b626181850a9d15be2b784aa8b5720c435245a3945e09740d8850b0b46153c2a481f7143228c426183bf0776005c299832f0c2219222d3c2a91841168e28581b104ba07dc261854f155e005c1a881848b3f040c471459b889a102a2ccc73f001d0b4e5428ab5162902262cc87210b2e1e343d480cf13662adc3e985190a261c1c58a808905a61ce22ccc0650f51165e01a89b2835b06b412e8954832b16343b5819505c21b420cac7a9032a2c4c3c68b330dd9101617d86d8870f0cbc307848a80ab28ac024401180220e1c02a434186720efc53f8405080e00e41eb84850b4a11e20e1c341038504e61a08138861f0d0418742f586820bd2089c3410225128e1a084a28b270d044c7458f86822912217c341085d16261a08b288ae70d0442e456f868225e2068c34101a1159e1a087c085fb0d0417e42b986820ae22aec34114c912661a084988a970d042ee453b86822c7a29bc34115b114d61a08a8889f70d043df44e786822b52272c34112c9137e1a085a289b70d042e544d98682292a26bc3410b9113561a0889e89a70d0451044c9868227ba263c3410fc912ee1a08982896f0d0430f44b586822652259c34113f90dbe1a0836e89630d042cf44af868216aa256c3410c4112861a08622893f0d042d8449b8682171224bc3410b8101861a08060892b0d042df448f868224c2245c3410c3911e61a085ac88e70d044a9446f868222c2236c3410fa1118e05c8294887320b43c541c58a022a0a033c341019210dc050828f006a0bec34f86550cae1ac40c582170d36019c28085870d5a12fc456832d065607140f3828501c6130458f8561037e17944f941c585f61ac42c28a1a80cf00d40648657038a019c2bb44378d2e00d43794435891a0d0431c86370c2a2c74310443382062aca1a0c341039510be0a58608884f05fc600404b856a012a212c39314cd01962ca80648843126c21a441d893611e220cc49b086d105624d859a8797126c1e543cd89360f32205c49b092d030625980c087f7123c06043e9882a03021e2c4b101810ef621080c08773107406043b5885e03021d7c4ad018106060c080c0875b11bc06043a98b3203021cfc4af01810e7621380c0872711b406043798b2603021b9c58901810d962cb80c086c3109406040658b0e164c03243478b0a16442c7806486830ea41d684cc84df1f4c5c9876080cb09bc03282fb0f560b7416882df0ea22bca032c26f00ca0b5c5d5873680cb03043a7826f0e9a2aec032834108ea1f4c20c8501159d0d06379890d16d10a3625c800e84df09bc55d828d08ea305a146c26f0ac62efc2bb822f0de509be1378bbd04de158c147880717720b7416f8b69177e1d04164426f84de00d42b1828d0f1a11d416e8bbf0e0d0a3640384750ac60b745df826f006a158c1b2828c84eb15fc253426f80ca0bec358422f8a022372114c82b001d070e0da8adb12aa168413289ee830b0e0419786270789051e12e81b112a9012e0c2804a821710ac085406b80d6159a044c37308d20222060c0c1068e1e72060c1470dca03043a389b50fea1a0c0e0c85701c50306060871903821bfc18881470ac6251c06087190386070437f80cd17a1070e060871903821bfc5e881c10dfe1e1401a86a901821c6406486c90d060b544258730838330540a386e50362096443280c10e320c442b18147038201940e1857901d61b940d882591396153c61a81f703e228c4261807f06a2091c2998017107d070e28589c883830c4435482bd006a228c3c24147828e030413a41478d06051c3a386a9006a1e14060871903861f340e08b550e61088611082c883831b240a382d50e8d051e060871916b21a0a060c0c10dfe2f3c0a34165882e0fb20a3c747159626d2098c10314dd03060608bcf02621d1c2ca81470fea1d1c2ca879b0772088c3408773076a149c2bb8501061615242a3808506f104e607d80f702ca22c2098c7470b2a051c3728271027214543e981310d91051e3cd89e90b161e7c0a38857006d051e1dc857682732d1c0e0868282630b6439840c1979e1fd41828bcf0fea04c43a389b50f0a06d441080bf015a030434087570ee604e417485fd0b8e16940e881a713dd04e634087570ee609740fb81a10b4227bc12e807f0c8d04c6372826f0d521e1405c8bcf0e8e26d43fa8139006603dc45d80db01be035c182830b0172051c41086810ee604c42c0848b0c7617142a58165045e08a2098c0b91042))))) (q (q (q (ReplayFast.packedGroup 6 0x166a303c03b0c0b162c38343fb85522bea01cc039007e11ba1cec577073a1bbc03287030a3a0e6430283730ab21c1c1fd86fc8c0b006434b827d06ee140437a8661077e151c2a78241123602844578821137e06ac20689fb09f510360b9885b08de03d21cec3d900321a5c2bb83490ac60e7437e80df07f61c1c2c5858706e61bcc28e841902e60e644f383ee87f70f6401d836518350e7600c8577069231741fd839d0ab20e6459243fb851e006434b85770a021bd433080a1019e1ad4404816910fe062c26080f5021a035c2f143c7951a1ad21cec3e907f63164206401980321c1c2bb858b0a021bcc1e3853880330f6400c86fd00760e741b286f307e20f1e06683c680330d2420d83ed0cea28d2009c013003207ca049c289012517ae2a485eb0a8d17ce12781f48bdb0a2448a438b892a2b020abc41702ad0e161c5838506b117ae04284fa8bcb149c53684bf0696151a2acc3e907d9102e37d828f08162ee43e9850100ca1c0c12485488817095c0328702881311fc2b58bf5165a020c128854a82af040c0a1840902ae102a10fc21f1649155e5ac88088a5f119c1f643d98e0a16143ec8706813b027406f83d889db1bac1548bb288bb2fdc27d440189d6159a1e3c0cb17710dc622989d286a30e4c2bb434f85a225d439a40e981d2128217ac2fb0d750b9e5ac86528573019436642a380760bec1b286ba84d7020c2a584a68423185424541fd8d66228c37040c785562e0201dc2fb003e00ec06386d90b2a1ba2063c2fb018e00ec0fe857904222bfc2b181f884230c1401d8595061107f634e85950d5900ee06385e506160c3417d848300760d4404183c314d106ce14c87f30d3a0aa434a40838106129a0d7cb871041007e1fc8755018e1794185830d05f6120c00f803b0aae09941e182a50a9a12942a78851080613b41c683d5095e18cc028403b89062f7c1fc87550076257c43a88cf14aa04b629189410c7a0dc4252845d0a9500ee2418bdf07f21d5417a854b14e9007e00f848317be0fe43aa80c70bca0c2c18282fb0076155c55682a503a2214420184070ab60f5c513812d0c26190c19e852f160e2fe4582836b0c6a00742d7412d8b8e16840d781b305c9014625284a902d6119201dc48305462f7c1fc875506160c3418282fb099212542f98051025a100c20080e1054a00ec10881f4825b12542f985c708f20f5c0d1803b025a07d426f81af05c904b61eb81a30b8e00542d081a105c90146186830b092a17cc2d984c905f6120c4af887514760f5c1528a0b007707bc13581af1252168200fc48305462f7c06385e506160c3417d805109921254030860d0c4a192400f82a703e6038401d895f10ea29ac467855b144e14bc1b581fd078e04b201dc48317be018432483f90eaa00ec2d082b90802156c513819309e614ba15cc48317be0fe43aa83fd04230d3c25284a90a9611742ae8560803f0c2c186848317be0144030864907f21d5406385e5054a214420184070ab60f5c1ea8a2712be14bc1b5801e80a3120c1a88be6803f0c2c18682fb09060ae40fb83510992125426f860d0be609ac0fe8051170e007c1a5812d894a04b425441fd8a96119425340c78bca0c2c186830505f6120c1fc80df0eaa2f7c1518403080e07f415383d70992257c2e380c709be21b405a80af05cd031e24180df080e0a8c15385e50806156c513830b061a2f7c0fe80610c9217ac26485c712be0f541fc8755060a0bec0f0818d04220bd453a80c701e61562108c2110a5d0a8e2af82a30805179618282fb090617945bd82a511e9179611087230b2a1cd22eec835139a1a4a2e5c04d0856043a2e2cb59001d170601989188b5b2ed4007458f9036003a2acc82105cd020e04184a4818f0efc54580c71281155e2418bfd06a3120c5fb434388a22c241c941ad912a06b4376819b068e1c820d6c58d0f52252c0d687210bce1c1c1a88343138d0d4639085e70e0e0d4430d86b10086098c50841ad8aae252c2c687a9035a2f7435841ad96f20b7c16881ad08f61b4439c8707178209ba2abc94b17ba271a26dc1cb0ed6010c0ec8187186e07ac12a826309b6155c00e8aef06b1136e07b80f9003207643af8b5b0b12052c26d45578ebe0954237818b0ca102d60d980b51041154e06f80db13ee11e226dc68f09b515462d281a5050e07440c945358656159a289c4df03e5107e0db895086a30d0c35889c702ce0b4c3684343856609ca169cb43001d03be50680ef03e206945ad85a503d611e416983d108a627041f242d389aa153c5d1854881df0b4c12a81ef131203bc4c38b01137e163a077c0ef01e62dcc15384a702a214d2169c1eb141a281c0fd81f5034a0954101c46f152a125a0f5c03d083d07a60e88a0d091e080c1b6836b1312140c0f481eb0a92281c07b80a711d1080e0ea81d10406137c2d7816109ca129c57e84810acd080e1e980a71376261c4df84b283f7281c0fb81f304aa09940e8846f1522137a084c53d00ca1c840cd86ed03f61e3423a82030ed6022435881090f2e0d0c523857700ca1c840cd86ed0a7a26cc28c85530aa21c1c02f825903622222101c0650e42033c29e80890d622e6c21587d314b61b7a0fdc0650e4214f44d980350d6203244e889230a7a26cc032857703f600d4390819b0dda080c496803684071c8435880c913b1) (ReplayFast.packedGroup 6 0x32c23a8c57084d007e0af80d3022200642c5801f047a051c199c5a30dd9051e23a8333019e0dd427681470d5d0dd601d830d0a160efc54185470a9e14ac1308927150e0d4a199c699028e1b5211ec01f0b1616b4390850b030f2a0c5eb401f8b2a26cc38e85ad08ea1c7435686e9019e010c0d8801f061a25540c389df047a096c49388a081a7034c3e9891b08ea300a069c0d30031057e00c815f05db1c2c12bc1b914e5087e5658af082bf11d406783f506921f4c1cc8332822311d41a4801906ca1f4c0888375045e057c38541118fa6140400c811111ba1c2a088c3790fa611d406781110a39070e5da87f882230e641d083ef078a051200cc4f30a4a1bdc0e1801904ae087c37d81110de6165438183bf0b161c1c09282ed0b8e1984193835906ff00fc264425784ae087c37d425782221bcc1bf827d0a4a1bdc0e186f50cc2093e29b88ac8387006429286f702221bcc34b860902fe1bec27886ef04ae093c18d82b503861b4a12bc69702221bcc2c587070b2a1c0c29286f70032182437d8365077e1534291854f09e21bbc13e86f50cc230144688c230a12287414981ab130e159a10fc0190a4a1bdc23a83f70739043e18c84fa80331ad429280190df6087c37784f10d2e02cc087421f80321bec35a8525017e043e27c84f280331ad408786d300321a5c29286f702221bcc1b283c702d210dc097887c8033149437b81110de600642288393078e2244095859b0fbe1bba087c6b50a4a1bdc08886f307b2095c377827d06ca0f1c1df821f15920a54200869700320ad4228889102b2162c383803b0dfa106c1f985c1021d087e29286f70d6a0b6437880a11042100434b80191012119c238821f0591100629286f702221bcc1b283c70dea19840b48437049a1ec4573845108aa035c1ce81ab0801139e31c816904fa1ec421b8a7508aa139c24645258a4a1bf408886f307b2181c279452582221bcc292860488bb11743f3452582221bcc1bf85250aa10bfe17f80930026099409b45518da6215c5a44525969213cc0f383f90692044437a8661061a0c2c2938a6d067617ac30a85030a12164c4ff856b131913e6602880489e704441b286f289e313c40cf8c0689e304443fe86f2886f05a444843f789f215da1e3c1110de60dfe2ca870286e305a4519831783b21ee44388b5b0676184c2d08a2d0492069415381a70aa5099e519847284af04442ab86f282d7296c0ab415d82d6057427d42318b421322088c3c70222140445685ef06fe099c088850107ee216c1e38311086e1bd4330823106da12fc19683130a920be4278852509e611e42f6855109461b4c62686ee846304442f7837f04ce14041fb885b078e0c4421b86f50cc208c413182570da63134377831706e213f617c849686e309f42568bcd07a211142b042318bde0dfc13381110a020fdc42d83c705f60bbc37a86610a920dc4377827d18460be417b8497093e13f430b864b046214ca27ec247095a261c22982f90eda127c27e437187ee044428085490bde0dfc133885b078e0bec1888437006a1bd43308c4d0da6187c0ec82470a66190c32584ad093e12641b8461f83e2282c0cf85b5053e12b405089868bdf0fdc29e811111f617ba30ec3ab10e917be27c8b2484cf0bec1b9870682230bec3838373022215da118c8c709a2133c19d852101c204da0dbc26702ea08c2088c11105be1ad42358477164a00dc08883c708a20be41fb86190dea19843d9849718ce05365e485a10eda30a4410413784fa231c0a6849708f217bc2d08711026d04460db8349078e0fdc17d8707062210dc33086ef189a15dc369845106e618640888b4503b228340cf81a5053e283c44d461982ea18b2088c3c707ee0c4421b8c4d0da6098c2288349006a1bd4330811103e2240c505819f034a16d414f85a101422532088c311078e10dc17786f1189a1b4c37a81110d6a11dc3b84111941a0be416582a1054a137c08883d30156027a0dbc1b70ded13f632581dd0a6506de1e388ad078e0c9c1fb82fb0e0e1bd4330850909fa1b4c2bb845106e60f9447f8b09112225bc1e983d1036e06940b188e889fb0fdc2848503078e0c9c17d8707062210dc37a8661189a1bbc13e8c23143a0dcc46881ab0b5e159c2728a088817106c60943c7878e0fde381858705f61c1a1e3c53d0df613f428085750c3a14741ce83990dee0f1c377827d05be1ad456e8ae90dfa1a5c06f861908160ddc17d82f90e0e0c541b980f910b611b21e3c6fb09fa15d430e853d0a3a0e641e386fb09fa15d430e839d0dee14f428e839907ee187c3698c4d0c461a5a312c18b08dd188e17b853d0df613f430e851d06fe15d41ce85010cc20bec17c870706e6216c2fdc4970bf612fc310c32f0036005c07d461f85ee14f437d84fd0c3a14741bf8575073a1404330826305f60be4383837310b6125c2fd84bf065e06dc00b81f687ef05b40b3836107ee1a5a30ec4f909fb0bbc37883d90fa61ad42bb846708e22c941c9816d0ac614f4188841508a20b2427e890f094d172e06682af0b95186e22888fc8c331bdc0f3881d1042028413e866108c61bec05286fd082e25a41f741c38c321a5c05a80430dea1984032858b0e061c1c5af81d103851866304895d0df5182630488368c23291c01b460988561bdc23a80188b3722bc369415582aa)) (q (ReplayFast.packedGroup 6 0x1d0c015873d148e2b343a2412d850a0c0c433830506020bbc096801903b2079c0d3872b03e1069e3dc8a31034d04b62c5807181120c1403886d104d20b64182878d025a052a134c1d9060a01c4368828502960224075825b0606219c153830108b60b6439082ab04e6006403e820d913a261c1f38bcb0ba6174424d8639091a020a03ec089055607640d1825b050a0a9c06a88670142004c04980c7052e05640cf81f1041a2a5a038c1d9060a0a140a5808901d6068c12d830310ce0a9c18082ef0f72049403e810900f61c843d4852100e22bf40aa898a81e315c431e4071824a03ac328818b00e222ba044c1d9060a03c43588285054e09a43688867060202240f584db0692154a0fac543095503c607889e280f7152c03d808103e903c63dc851f121e096c0ec8b5b050a219c153830506020bbc2b180f083470c7c26840f183b2079c2c589b3057a1cec0f584d305da03c40f9819f03460a6438542ed83b207ac53a855284d3096c142830310ce0764153830506020bbc3dc82ed0d3a1cec13442ed8b16096c142830310ce0764153830506020bbc3dc86b10ebe09a64d9816903b214840f587b10aa6131c1df8224834f09740d3425b85de0c143fa41a784b60e0a0bbc69301be1b1a0aac3d117961754250414b85de20ea096c7df0e4104160da8013061d034e3da84a8818f041418d80330be501860f881a7047e0182062cbe10d8d01f65a680c7033e2562030c0610bed01c60098093018901462ca858b0b221ab435886af00a20d2417d869d00e215e41a882ed060a1a6c165815302aa0622038c85706a200ec18886550d3e017e2938a6d0f660bf419d80d30c2e18542fc85930a8e15241e1826880a30d44188869f0d420efc02888570a4e2a0c17e854d0f661404281850b0a1212b42fa826901022c32028c3510d42158c1df853d00760c4432a869f00a2079c18584e900be121c0a584a880bf0efc02f804106d6140c4894041877e0dd41df8b3f04ca01042a7405f86d20db417e81770a3e2cfc5ae8337039a017a028c351077e00ec18886550d3e0c34185805106d20db423f8177094a2fdc5344051877e01f4291857f00a201c409641c383860cfa028c325064e0ca425684af0c2616d4319833f00a201141ab407d8a8e15342c986150b6e0cfc1a98357065201f402243a18fb61a520afc32702be12fa1cec25d14ad0e16285892a838b07142bb4177877e126c4ad84c70bbe29d4563817686eb249c24f8a6309410b0e161801886a30dcc1b286b1069b0bec34e41c7838e00621a5c82900310d061c9835114e2140428a837d067312fc191852e8483153c12085468497149c1df83c307760bf41a088f50b02075c2ad85690aba1334256833904950d0629383bf0786120c24384d680830cfc493861300820e142564131882e04c215dc2bb00310b3e1678694867312145ff43198a12140c1df804306b212f44aa8541166e099453a814b0ae50a865968083092d074e0e988f483bf0ce418c8a9b01be07740ef834084eb09d438582fb0b0a1c8213ac3110ac61fc2123c327065614ea116c3050b161b420e1c6150b2505d605c829314e61e320b1c3d50ac211145c5408785c2070c1ba8325064e0c740148275099a0d2c1a6816302ea12ac11284650c6612bc28384c1045608b404384fc844b0a84255416380520dd418e8327064a091c13a84cd0696058c1948a2d0ac20e84256850709ea089426041638c1a0e74256856908ca12ac252816309321f821d0c443087e12921cec4450882129217ec47f14b109d613a83150bce0bf41b6802905f20bec1c142fd96120f04150c43d095109d62f38375063a0c94193802904ea12b425786430c6614c423282fc84eb0dd41938247064a08ac01485070a5a130411682a10c6e05d417c8497091a09d20bac16302ea125a150c52d005218342328b09062a129c0a88277893e1f8213ac3c1155a021a123c5e700520dd418e8327064a0ce426688cf04ee091c13a8507098206a4194839d090a0a842d0839987ae0a2453c42a1848e125c58484650c620a841cc85a4873b0ce4152840684eb12b425784a10c8618cc24c853108ca09d21ccc3d714f10bf658482fc86eb2eec262423d88a60f92117c3e507a60f442b341c3849218a20afc50f0a0e0c9c50085be82232abc022401f8222007c00c815f0e7a16543b381c30e1e16b449786dc83871654565876682bf044400c815f06ca0d843e9883d045e1c2a0afc15f06ea1c2c0328111047a070a1bac23d022216540e1433384c221620e1ca4f0fa5057e0af811108ea006406788c50386162c2ca85ad066626cc01d879286670ccc01d892f0dc50bb6358803b0d4d070e088815f003211d406788c50e8a00ec4d985a303861b6211ec15f02220064198823d05da095e23a8a8c847b00641b2833115ba11d41fa80cf04ae087e38b803b1359057e00c815f043e019456587a6843f057c10f801882bf044423a801f047a057c2c88a7b0e1508f6088871f0b5a19e20afc429028f164439e41118e8604442ca8788822300643a18111125e1b82088cacb0221034e293833b0c2e185406988470a920214186849e81a7141428689ff14b2122a00fc01f0032034c3a186e10b2a0d943c4825d077e191a069c74301a604462d3871481a716545658788803f057c2c8801f0692) (q (ReplayFast.packedGroup 6 0x1aec0e5802b0876114404d8373010e1afc20b8598813710fc22081cb0ac210f41b4802b00de19643638b8b0806026c02e80a58a16161c366405d898212fc0dd81a9142900ae01580a502f60172052c02b00de10942bb402b80de1b1400784b9032e15dc015806f0d8a029406686930d76003c0c580a10d7a14040bd810d018b0c5c36640a5814a03740e3802a814b00ac03786c5039630cc359829f1426067c51f832314821afa02ec373018900ae35b82b901fe14f4062837300ba1a4c015834903961aec3d986bd0cb204040bb80a502de231c07a83c310b608940ee8b8f0a12140c250405d81fe01bc36281cb0d760b4435c853d018a0dcc015834901d62904215807d06460cc452d86b3098a2b840cf805c814b1aec13e86c705f201bc32c869302ee02940b9837708da03e2080c02b00de1b1446281970972194a015c5790cb2072c35d87b304fa01bc36286bf00560efc08086c7036e081434988ed0c362d9a102c3bf02e629d4112816385f209da080c6bf03961aec3d9806f0d8a0be45f08163074a27e4191832507ea0d0c36040ff81ba1aec0e5806f0d8a1af405082d10d72019436680c506e620840cf88f3035606f402e81970aee140425f832307da0c5c34980ff08560404016834504090316366806f0d8a03740e586d1082a088c53683e906c2031218bc2f7081905ae0b587ec862b10942e642ff865e12fa121c1b504fa07440c9824305fd0b1e2b885350989092e4ce81d1058e064a037c1cb04961aec01a869300de314412586bb00de00d434983170c5e2c5a183c073018f03c4164406f8d661ee412586bb0d7a196417d831305ee0be418a86d10b0e1b341b9806f04961aec17d86d106e60c5422984a708f60c1a037c0c700de1f9a1a0c47d13b90c5e15785dc860f1ee428f82fb0b061b42125c24b0b2a1b3217ac51106de1902125c58b0da2149c3dc858b0da20374367836511ea073429e83110d7a1964359803b00be0d2419388d1115a0efc016819f0a160d641008b6083db1ee449984c083af149c47a824b05fa075c2a6884704ca07b42818509154a131a06ec5910b0a0bd4368406b886201aa05ac0b515b607442d78617008623244348265067e037426f42ed875629ac201814912bd0b4e16981090da205a40b387f4846f08dc32842d385a616340328721033603ac2ca826a85af0c5c0ec841e85a7042436880650e42066c3768a3305a60194390819b0dda0b5c08486d1146614f42cb878d0a1e06c4347876b0ca2062c1768797082e131419183ed09722a12176c0a301b3285426240a381b2028c07a42db882e1f8a16bc0650e42066c3e386ec85a7066c37681b1027a1d7c02189df091e03e2135c2bd04d50a9e307847885430b840e040998132170a14cc1050dd102ae1e980ab07cd0a5e10e8b2f0ff109ee19682468383003c13d859104d6252c158840503822bc2148c37b04d109ee2c2856305f6194417782350e6d09e610e800e80f7010c45e401980f60062139c2d30031088e1a08018803f088c00f427198a60062137ca71003109b613780188187030c00c426b85220062134cc550031096e5c9801884772d1c00c405d80ba006211cc9390031085e10b8018846f2d0c00c423590960062119c223046908a649080188443233400c421d9056006202bc0570031086e11980188433086c00c421584320062106c5150031080613880188393088c0e441ff8472006202dc05b003107d628d8018834f08dc00c41a3847600620bdc519003101c630181050dd201c41108734827b00f44f8412d877229ba082c3070209045e1968566820b045c39a81050e3a0aa40964105820a1b3416c8734825b041436682db05b200643de871c822f1d2c08286cd05aa1cd2082c307020a0c4439a8305136504163a58beb0e3a041435680350b5a1e22082c105055e0ad40964105820a032438e8beb0e9605fc1d8831b00320b5c1ad8734820b045c3a5810502fe05ec111831b04da09e409e811d05ae1cd20bdc1170e9605561d88018825b1d2c093cbeb0e39045e5f581058e3a2bd414b40e788ce11c400785c906f901b615a806d02f6039a078c2150031022613d8089001d0256243863c81130874164408383fe0804026802c80fb09f443381d9020a22ba00dc3d108fe15ac2c0852b134609441508987047a020c25384790bae006c09380950b4a258c08b407b819a08a2038c0710b1601c43dc851f121e018412d82ef03b20c04142886706060224075807b03460c143dc826b095201f422989b3018f148431e407d850a0bbc18081d9060a0c0c12d808910ce03ac030807b0d7609ac03e801f115e03c203ec1d903460a9c06a88670f72028403e801f0e86069c11187d30856296c4e1407d8952114c1ef8a79179a18f45f8406180e2022407581d90346096c142830310ce0a9c182830105de1ee4096845b041a018428f85870e961484487845b094e12944de81270c7a05542b8844680c30c1416c82ef135a0224155830103b20c1414282a710ce0c0c12d80eb025a116c10680a101aa0bbc3dc807d052e031c0cf815903e207d4030412d80e20b64096858b01e3088c038808903b2068c12d8285054e0354181886706020bbc3dc870b0e8603342c3874b0a42069c2158a5b138621c42bb833708a2103c3a283fd07fe158407884a4834f) (ReplayFast.packedGroup 6 0x3fe4df827d052a0ddc12785370356040407f846f01ef11b407b40ff82e22abc45d40c1807a1c8413e80670d620b4c3d480b5013626fc347878d0fa614041bb81010182039e0b88aaf01f5030607f84fb11b102d601e8721052600f439080670d6202e43c680b10056028400f87d304da1404361409b80ce1ac401e8721013602c40ba802a813700f4457872080cf00f439080c101361e3403386ed00ca1ea405a827d0ebe1a3c0da8c23115e07b44c480bf015a00ac08d87390602092c18185a50c8a11e429988f0818300f439080b50f761fd205ac03d0e420b8c01581090f52019c376850b13c9026e01e872107b6007c01e87210f7600f439080670dda06d441080a100ca1ea43a787f5013600ac23a842700b60a4458a886114b610ac1cd409b807a1c840da898903da20843af868f05b204bc09580bb0152090c44885af0ed6185c073833d0f2e233c3d88566803f0b7400f4067807a1c845e180670fe9022610b802a80cf00f4390856300ce07e203fc27d1846287426281ab0b5e12fc281850909ca08ba033c067005600f439081e700fe0a64565815480cf019c3c6803d0e4209f40f3807f0532308c3af868f017e116c46f880515c620841f38797064606ac123819880ff00f4032872080cf0f6c2b1803d0e42019c188807f003f0b8c00f802a80ff158c033807f010f0554015407f8ac6019c10082b5007a1c8416c873901120c6a033c03d03f21c82030c03d053a1c82027c0bf130d00f60cd86ed007a1dac027874f00c20c9c03380870d62165c021889306c9019e01e876b00c20c9c027874f03361bb44b389ae80c3013c3a7878d00c20b4c3d4819b0dda00f43b58043009e1d3c1b288930646019c12b802a80cf21fc0b480a110922242027c03d0ed6066c376804f0d620b4c01a87a90f1a290c0cf829f0142033c43e81670055013e0cd86ed007a1dac027806700fe1ea4599842c80ff00f43b58109005622b4280857706f211442b240678e720c440a5404f81361e3201ec067007a066c376804f0d620b4c05a404f809e1e34033807e809f013c015819b0dda019c01e81b10e9e1d7c34785950f52142c517825d10de068451884c303aa0cb4060845b048a02ac5ce40c180ce0d943a740b5925e1ea2027c067009d01863ef86b0809f00f41a4819b0dda06c43a7875f0d1e007c08487a906ca142c517825d03e207541c2839d03ee28c426183c30a66005c0f4883e807b1d3c04386b1009e00ac08d8739007a08dc3c6403d85a61ea40cd86ed0ebe1a3c1b28a0d060603bc0e881e902e200f413283c303f6153c11284d4809f1d3c2168739010e1ac416987a903361bb43af868f009e1e340598a0d06020c0c4cb81150226125c0d284b4809f013c3a7842d0e72021c358819b0dda1d7c1b2816900c204c43cb8a3301be028c5958588810f0aac175406783361bb418880b50f1a00d4358808702ca1ea413181570056019c3d4804f0ac6096c0b785770a02083420a854f162a0ed40c083b7027e1134060416f809e158c20a83ac82af021c0ab416b857600aa0b2c1090056055e16a84dc810f066c3768259036202d43c6834903e221940fb81d5010e28c40d880350a1630d42618aaf0a660cb441f40b583361bb404d86b105a61ea449780b481bb09cc01540b5809e026c35882d30622158c20a8361072615dc1378501041a0ce458a409b819a09e40cd86ed125e021e3d4810905c200aa027c19b0dda1eac0e0809b0d62021c60780b5125a013a05ac7ab0382026c3588087032a303a04dc0eb0f56026c3a789c7016a00ac0d6876b085220f205ac09b0e9e0a843d5409b8f560ab43f48650810f0c444a5407f8fbe1d3a037c311056a1fcc36a402b805601fc368402b80de1b1405a86b701ba1b3c04d86cd00561af432c81651276021c15586b30d26215c151830b0d8e055c18681310d7e24dc1df83190f96249a0b2c09b0d9a142c05a86b7010e1f1c359415786ca00aa073c4170866055c2248ac4816b0594015858b00de1b1434980dd0d9e039c35988af0142026c36688f303da1af432c86d105461b1c18a81310d7e02d44ef416581ba1b3c04d86cd01ce1acc47981ed115e028403786c500fe1b4415186c7083605ac18a40e7805608b435c81e700de1b142c583650da2039c2bb800f0a02038c06e86cf01361b3401583110d7a19641518a8300bd0406124823f0a9103fe27d84950a9e182c1dd82fe818b0c2c27d854e814b06942b3409b8b2a00aa043c2e7005501fe2c5802b8d7600ac17d86d0805700ac052806f0d8a1aec015809b06e6072c04386bf0d7a23743e384c1097e1adc35981bb064601fc0cb84eb020203fc36384170189040603786c502b205cc2e5869281ff12ac253838108fa0e1a062c06f0d8a0fcc05080cd0d2605cc46a407f83961aec1b984bf064601bc362802b010e1afc0b283730d7600ac0e580870d7e13040dd84bf0f8e026c03786c5018a10ac349817702e603e4255838100fe0152062c6bb00560dcc46e86b7097e0c8c26081a9037601bc36286bd07de02840668587018a1a4a04dc09b01fe05bc228802b039601bc36286bd0cb2130425f810d03520c8c1c481010ab212dc23086c70c6222941cc85a482df00ac0e586bb00de021c26084bf037604061c4832f0c1e18c423240ff814a00aa04dc06f0d8a)))) (q (q (ReplayFast.packedGroup 6 0xda0dbc0bf08b622aa02bc05702f324bc4d940578d3a015c0648c0c80af1a743858057004e07a402985770a02270c43083231571015e38581b511a21a740db805701f327943854057941a19b40da88af015a0f84050827d0e761584277803703f2015c39181c7058d015e0bc805681b703ac0a640438086036c07c424f823e0b2a125c1ab04f5091e0da80b11041091605f88ae8487070402c86ae826f033c09b423f8e2e0abc32d423d90260a7a11cc20d1325064615e87ea82fb1d14308873c822729440c8409382261d3202bc145018e024c02b417982fa05e4183421b82ae218421586a280b707d402d402b823e00ac10d82cc846f0aac064829a823b131c2b380d71471024e08e82ca80af015c039401383b2024c00989f50c26185c51685d501c9041e0b484a681b7010c06b80db01be07cc083835509bd034e13a870f08320efc1fc80d2846b1d1400a871680430fa40104233819e3194007422f819e2e1414f422d8aee05ec0ed40398142003c07d80f5031600e2112c39715d5088e00a812a824b238c1cb81248117022c1e5415f88b6057a0fdc5910225073e33688d10e7a2624506873b0aee114459c8ba1098a0cac0fd8745079e2274176825503e207dc0e780f30682159a0fdc57708a205940b480b303c7129c07a847b01aa06220b2c1650aed0556075839f075e05540f1874482cb05940f281fa84430864164415782ae0fc210fc05501f5044e08983470e1500860108a34842f07a4422420585b21c8a0fcc1e503f106de385866d04fa308c0db41fb806e25f20e9c1d30a75016e02d81a282272e640898a8f0db1044e0e0858d03ce044c0ec872903e107e60b2897c83df142c4564141866e040c54c874480c302c40304125824a1072015c141005505e60bc802a80af015c015413b827600aa099c1330055060e0c1802a82fb05f4015417f82fe00aa0f4c47500550326064802a80b7016c01541e588ee00aa08fc11f0055047608e802a83b715e420a403d8b0600f2076c0ed00790756248803c8393162c01e41c78516092a0dbc1b5061d06665ef83b283032804117416f8052135a0a6c1c104d504de0e081c68197087c09540bb863a0e1a054c3d10479015600b805480ef07045d3401180ee004203fc18103c901660e0816e804f06043a1402588e209ba00ac1b705ba0a3c16f802b004a009c10681f506fa11ac2c280590a0214e416f802b05ba0a3c01282d1004e0dcc5ca82bb02f60d3c39281730a02028407d84c1002a06ac18b4059830200d41a880030d5d009e3e98181006a0d4400185850d5d00960db82d105be00ac012828f05ba1cdc01383730006032c3e9825b0a0229dc5914027841a1f4c0018198804b0b7c01582dd0575003605d80a90acd002616e812a800f009401388c68007000c5f48059000e00240c081b708a611642c3807104fa219c03f84bd07ba216c080831305f2152453c84c68013307c0c040078302016400182df005600d416882dd04fa208443380a1001228043928451000e1a7a004cbe9030206dc1f1858700fe01c2002c987052a131448f848a8007060402c81b705a20b7c01580350006019403882dd04fa219c002869f1356280439280a108a2001e0638221001900160c081b70af209f40a882df00fe308c17b80050c32216c1f184bd1041001613e8479092e126c2d285d7029a18ec1e980ad08a6123408c80e1013d000e14081810b0e01c4001818d052a05440ed82810012001403f898916e60f8419586190ac2111426340038b0e01c416e82d108f60c4c17b85830a3e001c0018009000a06ac2a68989078604da02cc05905de1c220dbc2fb0079016602c802b05c230aa0d6c1e70316130408685e28337283426f8a0a80b317640cd8181006a1a640068059057e2cc44e28181006a1a6415f86650e1a11dc5d680a1130e06b4280851700e2097c17c87e7039506b617d803d0b0e01c428585e70e1e12fc1e483a280b3066c3e780588337311c164405980e601641468ac312e106060cd8181035a01c20c0c18115961c540db86e10b56060428582fb007a19ec1b98173124a0efc1e183bb05f20bdc2fd41b7925e06020d6c2fb0343161c01e419b91ce1e2a0ccc2fb032f0dcc01e41818b6206020cac151170e26620c0c2ef0e5905de42d817304c6153c46c82f305e20eec2fd4175833e07bc61e4143882e01a42198103028611ec06a84a901f20edc47540238046009c0f9401b88a6006a0b7cc0902de08d4408416f84720aac3a6873705aa2db40154145828a00aa0b3c2ab06950596235802a82af11a40154155875a00ac2288aab06a1052e336873b098a12fc0dd85bc827f0cac19684ba825f141c260412b84ea1c7a089c25904661d2a067c0cf0055042608982b30211044e089811b8db20bec08ac5850079044e3f48a9d03920702084c563055a101436c82cf007902d605080c9110a00aa035c2b700d5026e0a88c5e80cf29f40e54053819600aa01ec03d00a61d3a01ec03d0b221eaa030c15b020204e4557846c807b00f402987f4807b00f4390827d016a0a540dc803d0e42019c35882d30f5202d404d875f0d1e018401580c184fa0a540b480fb002a093406b8b4f137e06ac07f87110b4216a431c84e70b6a034c1e1804880c3018401e872100ce1ac416987a9016a026c3af868f0182) (q (ReplayFast.packedGroup 6 0x7601e8197008e03ac00a803502e6009c09b81e9004a1c342bb8501041a216c1be82f7097e1304191801d10c20284007862501e9011e01e804702d60bbc34d404780f6002c6208047007901ee0f48577041a140401280531681015e0618810807b26cc046819700ae2e640b487b1007a009c39d866d0016079c040870b011e1c8c142807b0e8a077c54f8b190146077405785e301b101ee57c81e700f61cf420b829f014203d446a80d508a209a40ea896a811f1c2c57c873b0cda0a7c3fc8221014220e407a857701ae14040d6408d832e015c5cc803d004e1cec336800b03ce07a42bb8501138612fc21d832310c2028407387b3137e13ec3f3407b8cda224453a845108f615dc28089c300f6230a040c0b1018101ee1df80eb02a6104c19b83030a9e090408740578d3a015c00588010e1630641024057807a009c0f480530aee140453b89c2807b065c39d800b00ae00f40b4845b14a602cc58c815b15fa041c639873d01ea1d1421a847b0282241201ec73b0cda079c5288723050a0c0c03d891701be0f3c54f847b08fa236c180819d0c7a00f426585eb0a9a140427d857702e21144255403d8cda00f428f80ed0bd607e4422407b80f6294439183030e7619b40f38b990f66020404680a10ff2261c5808435097207e42bb850108b90236138870a81030c9c45680a91126140c284803f098d01ee39d866d03ce01d605c80fe80af065c005869d10021c2c39d866d0396015c22d80bf07ce0fac125882080af072c0f3866d0e7609f4611805714a21c8c13e8c2300f61ecc39d866d00ea0b142178561078602044bb853a80f709f40d581dd0582064a03acafd0a76262a02bc32711a22874054889303561c442ce85930b66044200ccaf91451002e005801900ae1b6400a86d5021200d407582e1057a07f202bc00b0db2006400a80db0da9006600586d90032015c34a8acb0daa142c17080c912010066005801900af068414c401980161b640cb869500ae00640b680150daa0334514819f0982131428083230aee290422888910db9006634a81e900a615dc10d801880af002c36c805705aa0b0c36b405780ae002c36c81970d2a000c064899080af002c08d86ea803307d411c400b8016006449789b3006a0b8401381e912e615da017c1b101661314195845b112e05a44cb8987025e15ba00cc00b01d600644d8814d024d0066005819701d6006401a8173188a009c01787b1032a0534012826302e600d400a8bdb018e0b24165821912e2119c090857700e6140425f807511b227041538620805f002c00c8035004e065c0128c45002a03740f485770a0208340bb8971049e1c2200cc00b032e0064017816900ae01ec3a2808d08a215dc28089c3098212fc0cf8323053e14bc050841710fa1cf2046c16911221cf420b8a81182501ee0b487b114660f6c33687ad014602342bb8501139e130425f819f142a01ec14f408d8cda0f6c39d8451107222442758567017606942624057848e1c2a017c1e90aee14044f2822f0e15006639d800b032e009c00c81690f6202cc44b821308b6261c07a873d0e8a041c06a814908f610d40c44019832e002c00c80eb0cda1cec01380570e1614f42b1808d07f22e6401780a503f215d404784eb01a2067c14f87f9027608540ff40d182c205c439d866d098a2344260832b02de150429481f7098e03cc4c340a5822615dc28089c3098207540cf844f02660a7a047cafd0cda1cec02b870b141a11440fc889109562ce425384eb0e7a0f0c04781a502ea060425e80d0811f0edc26284c1064614fc2a284cd03ee0cdc581408d801600640cb802701d619b429e856308421d14052802f029e00c439e808f08a20794112888d079a02341b1408f832e14f4089826f15d6023c1e640a58cda1cec01380570e1603ac0528159022611442ba889d127a073a052c66d0e76015c3858a0d15fa0d0405285770a02273c07c8175098103e61e785490a9e0efc1e18199093a121459c88e8814b1cec336845103f215d459c84eb014a073a02bc1b5121602e44c48459000900de2b180eb057a23bc512870a8033002c049801905c2024c01a8027002a04ac07580cf0536045415e40198016024c00a80db0255002e0058019125e06840384019806e24bc005c057004e002c00c814c8017015c013800b02a203e2093c1a1024d05461618bda81f32e5c0cb81e9004a15dc0d08501041a049c131805311b203e40da89710e1e10ac0ab40f995da130a02bc00b032e015c12181a100e2098c62280f908b61f740558a4d0c322834500815109be07c450581a5167903e602b81c104d6015c064827880af0f6c0058047832e000c1114037822a06843d3400b82f2015c34e819701f200dc0058026806f03340128c1110c229041f9897d083605f2005c1a10e960a3c39d866d08b602ac5068037034a002c2d085a50c0216d402384bd0152164a023c45b024602ac456804708f209540cd404786060b9201bc45b03421d2c0918a0d01561a7439d866d008e14042bb873b0cda131419188ff0e7a26240f681b70e8a108c08180370b3e25f416183910e460d7c18180330a2506de19583cf13821872023c45b141a02ac262832b131223fc09189cf0b42159c2da804703e6137c2408c6a81f3065c38581b5036e009c07c8501036a15dc4d9883903da) (ReplayFast.packedGroup 6 0x24276812b0172232c4108795033e016c009873704762d94590811f089e15dc249802b030601cc07882cc808f116c4b6827b07d5002e00182fb012600c4005807f0f15004e18280028017004c00182fb0126002402c812b0016221c10080468097000c17d85950125004e00182fb0126004c018c5910dd5004e00182fb00260024025803100060bec0498201009a01e4035805680972f743c5403180060bec009800305f6024c004820100b204ac00580310fde237c023c17f063500c6026800305f6024c0048201008e138c104838f033e012c018404780060bec049800b008e002402c812b0402015429e88df0f2a012c0cf8083039a23d2025c00305f6024c023800900b204ac260850105b21cdc413806d009601cc07882cd0aee112c5bf4047812600240434013828e1da2004c0090026072a00fc49708f216842f481e116b5004e00980030a161792004c013125e007c0048364803f002400f807b0395007e0098003003e00241a882fb0e7a19b439d850b014605040968745122e037c244857f11b60c2c2a4826112bd007e00182fb003e00be40086d8801300bc001800900760bec009850b014a028436e86db0cba1b8c34a805f061a0ccc09886e1008e006c63081a903762504129808c8143028400f82a9127e011a052c01f01d6000c17d8047033e06ca050c003001200ec17d80130e7619b4047401f8142007c00182fb0e160d94009850b030e000a03dc0030026142c29384c10a9201ec2a340a1803e000c17d870b01420d92051c0130006142c29384c1021a1ecc2a481a904c20c3404640a1802624bc001800900760bec009801f0cca1c34047c05f039501ee25f81bb04c20612023c883002500be49780128013004c0178047125e0022023c00305f617140494043808e0584239402f8256007e56580138026000c17d89b8802f0bec1d489b68027004c038807a8027165400b808f005e01ec00182fb0026009c39486d9027a000c336873b02d200ec021874506e2050c39e40178b2a000c17d8013011e00bc03d801f002e08f2019c9d105b5005e001816915ae00ec3a2866d0e76009c05080f501f61fe406b80330316052c00b85a101460dfc39e40a386460d24270841706ce28541db87ae805f165400f801300060bec03d8027069a0334001803b08161d12009c59500060bec39d808f0026028c01786d88147023c00981e7005302cc402832d0051004e00f800307b60bec03d808f0e7619b40af873d08b60d3440087290db2318451885bf064600ec009874500d2040c21181250aaa0d72048c0c9019e1a92047c59500f6023c00182fb003e03ac2b181910122009c06781e918220fd2048cb99047a000c630830d0cda1cec05087f9130e062c04881bb060a1c8c05185690592141c1058080814712bc2b385db0232253a048c003025e2fcc25785670bb6253c2f6856d0231023e2ca800305f601ec00f873b069a19b440086d90e5200ec3a2812f011e009c63080910a020594009c8d110e2004c19d8987042102464008a5c811f07a419a402982d2116c05985b8803f00a4171801e810314b427a401f803e00a638e800305f61654385401f80060bec4dc81cb00060bec00f827d0372118c014407d80ca0a62014c1b90006131418e8c2500521304283850f04fa208405683e3044e10245e3856680f7000c17d8af100060bec5b1805d8b2a1e9a02ac595053100d60da8034808f255c5808987096611bc5508988807b0fec0044035947e01f200ac00700e9002e15a82b70dd5002608486ea800707240cb80150012000c01e873d077e142c115854e8007002400180150016065c01e81cb06921cec33681e7008e00d434e40478a1605a426081a9097e1ec4199804700ba0154420404784f625b201acacb0e161cec33687ff006a142c22d84c1033e06a425f827b012100f601e800a806b042c013400980060b8400a4003802a000c004870b1366142c0238035004d011e00189b3008e1a7400a800b032e020444181a9037607bc28583330e7619b40f3873d0282023c237807a811f01e4129851f026a1fe2046c46d04050206285869d0e7619b40f384c1115a06a40dd83330f66136403dc07b152616d45ea849680f726fc07b4009800601ec00a4003808e005400581e7032e000c0d082990a16002401ac1e9045d00761c584be8013079c0d0829904be142c01380350d3e195417c81cb09821f9c0cf87c5130d000e0048197008e005400581e700060f6c0d082990a162b2c34c866502e624941df83c3077630d412485fb003a2a92023c00b008e200400a80470e1601ee0dc81a111061d2a023c00b106a00240cb80150016079c00181e900a6068414c8acb0bce1f5c38740098016024c0048047006a08cc0134047851e079c023881e8013024c0048014808f0ac42c740158016005401ec1a1020900e6073801d80aa12fa00ac03d032e00740b6800b03ce011c17b82d500f602041ed8025002a2be4146837d08ce15dc2808c3910b60b0c34d829f0f62028401c821f097d0056012801505aa05b417b86990cca1c24110837d08ce15dc280885b097e0c8c430852f014226fc58c849f046a18fc20b80d28103009c001803508b62be43ee81230caa0a7c050889d18e6058a03dc01505aa01ec00c82c30e1101ee6268002808f00f400e82c317d9))) (q (ReplayFast.packedGroup 6 0x83401583f506462524261819f053e25c438780cb082e296a015c0cf1015007e00f8023800a000c01e83050e59007e02a8023042e002c00b80070622130401581ab037a05c40b081010096007a015c00300160154003831109820c3402581bd0356000c00b8009061a040400f85eb078615fc25440238012004c01186d70e12033c04b4023805615f200ac09d013203d2005c0090006002c1828b948017072c004800502fe00540058715006a08a4370401583d205fc029814518ae014c0f487d6801f005c1df835711260cfc1928210801700140048091043a19f2002c017001e116c00183db05f60054336873b00160014014803b0e8a008c44b816901661cf41b881e28047000c1ed82fb002a002c00b803b0e8a0014014800f08b62834055800900e205ec336873b069a27842d785770c2e00c439e833b10e2008a018c00307b60bec00a8017000a00a400782450e16116c05a84f68047040c03484230249003e004800307b60bec00a800b002e001401481e7006e0d34007870b01920a5a007c00307b60bec00a800b002e001401481e7001200dc336873b115e0c14007401b8b2a1d6a00ac00b000a1654038400f8006002c00b803b07b6001401482fb0012283405682e90bfa174402385a4800b000c00580170a7a158c0ed8005001e000c00b80090046006c18280150cd225ec33280b30055008e002800f01d6000c00b83db00120c8427f841112da00ac386401b801e000c00b802308b605a4059812311661ec412880170006006c00282fb0012268418584fb1309008e00980050012008c0158aa90dad00ae1fd87828047008c0048c3e804700140078075002d0016002800f005625ec332893d004500ae018802b183a24f44d5402b8006005c0078a0d005500c60028003002e003c506870d0057006c186830b01de074401580a70512010a015c1d1002e137c2d2859312c100161228004801f003c027800305f60024015865d0cca2be40d9402b801e000c00580170056116c500803b0062005c001802b08b6280400d804f015600241df888500ae23fc05e8527189e133a007c04d001e0142026c0030016005c0158a0d08b6048c50080ab05f619b400d804c801f013c004805b001e199202dc0170016000c015845b1402006c50681230156013601d804d0461013e01580170006116c05f82511602013c0918a010156001c18584a280af0c9c45681c306a500c6001800b002e00ec17d808e8057004c29e800b0ac6000c00b81db005600240188050809b011c0d284b50b9d011e0e8828701c900c601887f702ce1c22018c089046e202a015c003000e00ac2b6899f008e00c40018007005615b44cf827f008f005c001801b0ada02b4149898907c204fc262402b800e00ac0238031837a005c0018987160226ac17d8059006217b2023c0170006261c58089ab05f600244c480e88057001c149802a800b000c00b81b5141a001c60e89890036011c262802b065615b4002899d0acd011e14180ad052900ae00b8003183a006c4c482fb0012131419580e8801700ac00182fb01260174001804d060a005c1ed800b008e015c059875d00b601840d280b3002e05a4001830b04cd01864c480b3002e000c17d8009160212bc2ff82e480b7261c00b405780120134095807700261cda026c01707b6002c02380eb087222ba023c009048604ac00b83db00160914004824302560f6c00b800b109a302c0048243025609f400b83db001621343ae800305f622ac26283e1065615842b58030802f0d940018017005f002417d8a510edd005e1b280470006005c17d866d0e76009c026802f0e1602fc4db827d104228f402b8b8900b62f2402c405b9212000a02bc003002e0bec0138047009a00bc38589b7017e0b6413e8a3d104219b439d845108ae117c094805700b20f4c04f80d501c21d141de8845115a309a02cc1ab00061c442d085670b26148c4c28547010a132202bc27d0006005c17d866d0e76009c47a87b300ae0f4c152809e80af06ac00480030e22159c2f885930ad2083c040404d80060bec0268bd30005013600182fb136d011e001801705f619b439d8027069a011c38589b7009a015c45684c1037a06ac03040578a12140c29b855f05020a0c59d887708ae045a026ca0d13ca06d456d85090a0614dc485828108ae159a023c01700060bec00480470db227b4138404b8012000c29387b30bd5011e001834d002e009c17d89b701662834023845107ce0fac5c48bc50cda1cec1a481d302a9011e001834d002e009c17d89b70166265c506866d0e7600242bb85011386273c25f843b0656011c4a0854706160e9c09c40478166266200bc36500060bec1c989b7002e1fe42bb80e30a020082007c167001d00f6004816a8043000c2938a230981005e0018365002e0d8400482fb072615dc28083391385005e00182fb06ca0e4c39e8003002e15dc01080670e89005e14c8017000500a614c80290b2a009a014c29900060bec03e803d0532011c2ca8009101a0a64001870b069a05ec57c81a300520a7c09d8576808f165457f403d8b2a1b62018c009000615a42b680e88017000c17d80930062002c015c00305f61644049400b8f46000c025829900120bec049800b0d5e1e2c345875d040200ac023803d0255011e05988210356011a015c0030d5e) (q (ReplayFast.packedGroup 5 0x1c00080eb006a072a003c00f002e000c00580090076072c003806500220a62007c001001e1c2c0668009052d003e000800f03961f7c0018595176d003e0048001002e000c2b1806f001e19942ca86d500761c74100823f08362f5c02f88f5069207340168207045203f43f6400f82ce006432740018016001400a80010d4a2b9400b800b02d2000c56b824d000a19ec13e88af1042035c51e801d0051000600b80150006000403286ad0caa002c00781b5115e0c2c0d78989159211fc04a400f802e0054001800100120194356803b0caa002c00780118a4e017c3d983bf15061534280815d16ae15da007c017002a000c00080650d5a00ec3538655001604c435083bf01362b1c00885010a06164c2bb800f0c2a16dc228833f02460d4c19480448023005c1df8003007600242a380130189000600a800b016222bc005801700ca05a405880fb01ea0b64003800505321ec400880010071004600b800b02d2000c3d88ad7077e29d4448803f090e11444a08b108003005c001800b0f622b5c00485010a06164c2bb84af096216dc22885db0b76048c2558149009200440008ab0803b1ec402c4015802e000c0058005002a009c33d86a50e2a05a42ca8789061a1ec456b801f0dc228cc18580230a46140c2a38961077e007200fc0050b8a009a00ac5630012007c385801503ce0af451240158006005c00f834d00121c2c2b186d915f20094015870b00121b6457c8003002e00ec3a2874b101a00840bd84c1021a12fc0d3820b00c600bc39e8325002a15a40404015802e002c0b4800315ae00ec0028009091612bc2f08015037e063c0c6857a805f002457c8017001605a4270897f00650096001801700761d142b18131004a00ae29e81da804b005c004874b101a05ec05b81a3034e00941ca808a804b002400b80030ac622fc01240218006005c2b18009004213ac012c8390459008600b800b02d2000c56b800905ea26941c684aa803f014400b801f001605a44ed8021039607640128c3702ea277a012c017000600ec16b4023898e04740e881ea8043005c001800b02d22b5c4ed859500760c3438e87170616075c098870f063201041df85230a8d007e00f83a10d31007e00b800b02d2000c4ed81cb003e165414c843708a2071200fc003002e00ec2ca805f0531004e29180128017000c017800500161d4c18e81e915a1004e557800e80170024005801306221cdc0fd8ba68017008c0098217003e279410b80170006002c00f81e90b2a0c244b08021004a1c2401d830b061a033c1f8872f124e105c49b8726804b002418881e90b2a0c2410b800b002e007c2bb80250112) (ReplayFast.packedGroup 2 0x60004004830505861cda000c00500021cec18f8003039629b400d400585f6000a000c005000e19ec013800101d6005c00185630016002401d800f039600d401486e111ea14f4293805f04020ad40e681dd05fa2a0c04185030a12067c0068820801f001401380090e2a0aac4a24007801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293377 : (runProg 6 (evenMask 217) (s2293377,get4 s2293377 0) p2293377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h31 h44 h50 h52 h58 h59 h62 h64 h66 h73 h113 h126 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u95 := (R u31 Z1553 31)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2293377 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1018,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3603⟩,⟨(R u7 Z342 7),(R u57 Z1244 57),Z2386,Z3925⟩,⟨Z588,(R u31 (R u27 Z1564 27) 31),Z2753,Z4012⟩,⟨Z797,(R u37 Z1906 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4130⟩⟩,⟨⟨Z88,(R Z1072 u69 69),Z2256,Z3668⟩,⟨Z440,(R u31 (R u27 Z1352 27) 31),Z2444,Z3948⟩,⟨Z641,(R u37 (R u1 Z1677 1) 37),Z2807,Z4033⟩,⟨Z865,(R u101 Z1941 101),Z3319,Z4158⟩⟩,⟨⟨Z160,(R u7 Z1139 7),(R u37 Z2284 37),Z3816⟩,⟨Z460,(R u31 (R u30 Z1449 30) 31),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3969⟩,⟨(R Z702 u94 94),Z1799,Z2863,Z4069⟩,⟨Z891,Z2029,Z3384,Z891⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1198,Z2351,Z3901⟩,⟨(R u27 Z509 27),(R u30 Z1514 30),Z2692,Z3990⟩,⟨Z765,Z1867,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4104⟩,⟨Z940,Z2126,Z3491,Z940⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1022,(R (R Z2217 u105 105) u123 123),Z3613⟩,⟨(R u71 Z362 71),(R u57 (R u27 Z1251 27) 57),Z2401,Z3932⟩,⟨Z595,(R u31 Z1569 31),(R u50 Z2765 50),Z4018⟩,⟨Z808,(R u37 Z1910 37),(R u128 (R u126 Z3293 126) 128),Z4136⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 Z1087 30),Z2263,Z3696⟩,⟨Z446,Z1431,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u30 Z662 30),(R u50 Z1728 50),Z2813,Z4054⟩,⟨(R u50 Z871 50),(R u37 (R u7 Z1971 7) 37),Z3323,Z4164⟩⟩,⟨⟨Z164,(R u31 (R u7 Z1149 7) 31),(R u101 Z2304 101),Z3824⟩,⟨Z478,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2594,Z3973⟩,⟨(R u7 Z710 7),Z1818,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4074⟩,⟨(R (R Z913 u66 66) u114 114),Z2050,Z3390,(R (R Z913 u66 66) u114 114)⟩⟩,⟨⟨(R u71 Z327 71),Z1203,Z2362,Z3907⟩,⟨(R (R Z540 u73 73) u91 91),(R (R u30 Z1524 30) u62 62),(R Z2699 u114 114),Z3995⟩,⟨Z771,(R u37 Z1875 37),(R u57 Z3116 57),Z4111⟩,⟨Z971,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3501,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1047 u5 5),(R Z2221 u123 123),Z3639⟩,⟨(R u71 Z370 71),(R u30 Z1293 30),Z2420,Z3938⟩,⟨Z599,Z1606,(R Z2777 u62 62),Z4023⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),(R u128 (R u126 Z3303 126) 128),Z4142⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1099 u150 150),Z2269,Z3745⟩,⟨Z452,Z1435,(R u128 Z2480 128),Z3959⟩,⟨(R Z674 u142 142),Z1749,Z2830,Z4058⟩,⟨(R u50 Z877 50),(R u101 (R u71 Z1997 71) 101),Z3328,(R u50 Z877 50)⟩⟩,⟨⟨Z264,Z1183,Z2329,Z3868⟩,⟨(R (R Z488 u66 66) u73 73),(R u30 Z1501 30),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3979⟩,⟨(R u31 (R u7 Z725 7) 31),Z1831,(R u128 Z2887 128),Z4082⟩,⟨(R u27 Z919 27),(R u57 Z2070 57),Z3425,(R u27 Z919 27)⟩⟩,⟨⟨(R u71 Z332 71),Z1219,(R u126 Z2372 126),Z3913⟩,⟨Z551,(R u31 Z1555 31),(R u37 Z2714 37),Z4001⟩,⟨Z776,(R u101 Z1889 101),(R u57 Z3124 57),Z4117⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R (R Z2166 u105 105) u122 122),Z3521,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1056,Z2252,Z3661⟩,⟨(R u1 Z396 1),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2433,Z3942⟩,⟨(R Z623 u5 5),(R u128 Z1651 128),(R u126 Z2794 126),Z4027⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1937 101),(R u128 Z3310 128),Z4148⟩⟩,⟨⟨Z156,(R Z1127 u94 94),Z2275,Z3753⟩,⟨Z456,Z1440,(R u121 (R u113 Z2532 113) 121),Z3964⟩,⟨Z687,Z1773,Z2855,Z4064⟩,⟨(R u50 Z882 50),Z2022,Z3359,(R u50 Z882 50)⟩⟩,⟨⟨Z288,Z1193,Z2340,Z3897⟩,⟨Z497,(R u30 Z1506 30),Z2680,Z3984⟩,⟨Z758,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2908,Z4093⟩,⟨(R u27 Z926 27),Z2086,Z3445,(R u27 Z926 27)⟩⟩,⟨⟨(R u7 Z338 7),Z1225,Z2377,Z3920⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u31 (R u27 Z1559 27) 31),(R u113 (R u101 Z2732 101) 113),Z4007⟩,⟨Z785,(R u101 Z1896 101),Z3211,Z4123⟩,⟨Z1007,Z2170,Z3551,Z1007⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1019,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3604⟩,⟨(R u7 Z343 7),(R u57 Z1245 57),Z2388,Z3926⟩,⟨Z591,(R u31 (R u27 Z1565 27) 31),(R u50 Z2754 50),Z4013⟩,⟨Z798,(R u37 Z1907 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1076,Z2258,Z3670⟩,⟨Z441,(R u31 (R u27 Z1353 27) 31),Z2450,Z3950⟩,⟨(R (R Z647 u69 69) u73 73),Z1712,Z2808,Z4050⟩,⟨Z866,Z1957,Z3320,Z4159⟩⟩,⟨⟨Z161,(R u31 (R u7 Z1143 7) 31),(R u37 Z2287 37),Z3820⟩,⟨Z461,(R u31 (R u30 Z1450 30) 31),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3970⟩,⟨(R Z703 u94 94),(R Z1813 u97 97),Z2869,Z4070⟩,⟨Z892,Z2031,Z3385,Z892⟩⟩,⟨⟨(R u71 Z319 71),Z1200,(R Z2353 u62 62),Z3902⟩,⟨(R u27 Z512 27),(R u30 Z1517 30),Z2693,Z3991⟩,⟨Z768,Z1868,Z3052,Z4107⟩,⟨Z947,Z2135,Z3495,Z947⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1023,(R Z2218 u105 105),Z3632⟩,⟨(R u71 Z364 71),(R u57 Z1253 57),Z2404,Z3933⟩,⟨Z596,(R u31 (R u27 Z1571 27) 31),(R u50 Z2766 50),Z4019⟩,⟨Z811,(R u37 Z1911 37),(R u128 (R u126 Z3294 126) 128),Z4137⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u30 Z1091 30),Z2264,Z3701⟩,⟨Z447,Z1432,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3955⟩,⟨(R u30 Z664 30),(R u50 Z1729 50),Z2815,Z4055⟩,⟨(R u50 Z873 50),(R u37 (R u7 Z1973 7) 37),Z3324,Z4166⟩⟩,⟨⟨Z184,(R u71 Z1167 71),(R u101 Z2311 101),Z3825⟩,⟨Z479,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),Z2613,Z3975⟩,⟨(R u31 (R u7 Z713 7) 31),Z1819,(R (R Z2883 u64 64) u184 184),Z4075⟩,⟨(R (R Z914 u66 66) u114 114),Z2059,Z3412,(R (R Z914 u66 66) u114 114)⟩⟩,⟨⟨(R u71 Z328 71),Z1206,(R u126 Z2365 126),Z3908⟩,⟨Z546,(R (R u30 Z1525 30) u62 62),Z2700,Z3996⟩,⟨Z773,(R u37 Z1876 37),(R u57 Z3117 57),Z4113⟩,⟨Z973,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3505,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1049 u5 5),(R (R Z2222 u105 105) u123 123),Z3644⟩,⟨(R u1 Z389 1),(R u30 Z1305 30),Z2421,Z3939⟩,⟨Z605,(R u31 (R u30 Z1608 30) 31),(R u126 Z2781 126),Z4024⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 Z1934 101),(R u128 (R u126 Z3304 126) 128),Z4143⟩⟩,⟨⟨Z141,Z1112,Z2270,Z3746⟩,⟨Z453,Z1436,Z2483,Z3960⟩,⟨Z679,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2832,Z4060⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),Z3351,Z878⟩⟩,⟨⟨(R Z269 u5 5),Z1186,Z2330,Z3870⟩,⟨(R (R Z491 u66 66) u73 73),(R u30 Z1502 30),Z2630,Z3980⟩,⟨(R u71 Z742 71),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u128 Z2896 128),Z4085⟩,⟨Z921,(R u57 Z2074 57),Z3427,Z921⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1220,Z2373,Z3916⟩,⟨Z557,(R u31 Z1556 31),(R u37 Z2716 37),Z4002⟩,⟨Z777,(R u101 Z1891 101),(R Z3129 u62 62),Z4118⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R (R Z2167 u105 105) u122 122),Z3545,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1058,Z2253,Z3663⟩,⟨(R u1 Z401 1),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2435,Z3944⟩,⟨(R Z625 u5 5),(R (R Z1653 u94 94) u95 95),(R u126 Z2799 126),Z4029⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R u128 Z3315 128),Z4149⟩⟩,⟨⟨Z157,(R Z1128 u94 94),Z2276,Z3754⟩,⟨Z457,(R Z1442 u91 91),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3965⟩,⟨Z696,Z1787,Z2856,Z4065⟩,⟨(R u50 Z883 50),Z2025,Z3372,(R u50 Z883 50)⟩⟩,⟨⟨Z293,Z1194,Z2342,Z3898⟩,⟨(R u27 Z499 27),(R u30 Z1508 30),Z2681,Z3985⟩,⟨Z759,Z1858,(R u57 Z2924 57),Z4095⟩,⟨(R u27 Z928 27),Z2117,Z3446,(R u27 Z928 27)⟩⟩,⟨⟨(R u7 Z339 7),Z1226,Z2382,Z3921⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u31 (R u27 Z1560 27) 31),(R u101 Z2736 101),Z4008⟩,⟨Z790,(R u101 Z1901 101),(R u31 Z3226 31),Z4124⟩,⟨Z1011,Z2181,Z3599,Z1011⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1020,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3609⟩,⟨(R u7 Z344 7),(R u57 (R u27 Z1248 27) 57),Z2389,Z3929⟩,⟨Z593,(R u31 (R u27 Z1566 27) 31),Z2757,Z4014⟩,⟨Z801,(R u37 Z1908 37),(R u128 (R u126 Z3291 126) 128),Z4133⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 Z1081 30),Z2260,Z3689⟩,⟨Z443,(R u31 (R u27 Z1358 27) 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3951⟩,⟨Z652,(R u50 Z1724 50),Z2810,Z4051⟩,⟨(R u50 Z868 50),Z1958,Z3321,Z4161⟩⟩,⟨⟨Z162,(R u31 (R u7 Z1146 7) 31),(R u37 Z2290 37),Z3821⟩,⟨Z462,(R u31 (R u30 Z1451 30) 31),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3971⟩,⟨(R Z704 u94 94),(R Z1814 u97 97),Z2875,Z4071⟩,⟨Z895,Z2033,Z3386,Z895⟩⟩,⟨⟨(R u71 Z321 71),Z1201,(R Z2354 u62 62),Z3903⟩,⟨Z515,(R (R u30 Z1522 30) u62 62),(R Z2694 u114 114),Z3992⟩,⟨Z769,Z1869,(R u128 Z3097 128),Z4109⟩,⟨(R Z969 u91 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3496,(R Z969 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1028,(R (R Z2219 u105 105) u123 123),Z3633⟩,⟨(R u71 Z367 71),(R u57 Z1254 57),Z2408,Z3934⟩,⟨Z597,(R u31 (R u27 Z1572 27) 31),Z2769,Z4020⟩,⟨(R u1 Z814 1),(R u37 Z1913 37),(R u128 (R u126 Z3301 126) 128),Z4139⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1093 30),Z2265,Z3703⟩,⟨Z450,Z1433,(R u128 Z2464 128),Z3956⟩,⟨(R u30 Z668 30),(R u50 Z1732 50),Z2817,Z4056⟩,⟨Z875,(R u37 (R u7 Z1974 7) 37),Z3325,Z875⟩⟩,⟨⟨Z187,(R u71 Z1171 71),(R u101 Z2317 101),Z3854⟩,⟨Z482,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3976⟩,⟨(R u31 (R u7 Z722 7) 31),Z1822,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4076⟩,⟨Z917,Z2061,Z3417,Z917⟩⟩,⟨⟨(R u71 Z330 71),Z1210,(R u126 Z2367 126),Z3909⟩,⟨Z547,(R (R u30 Z1526 30) u62 62),(R u37 Z2703 37),Z3998⟩,⟨Z774,(R u37 Z1885 37),(R u57 Z3118 57),Z4114⟩,⟨Z976,(R (R Z2164 u105 105) u122 122),Z3506,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1051,Z2250,Z3645⟩,⟨(R u1 Z392 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2430,Z3940⟩,⟨Z609,(R u31 (R u30 Z1609 30) 31),(R u126 Z2788 126),Z4025⟩,⟨(R u65 Z840 65),(R u101 Z1935 101),(R u128 (R u126 Z3305 126) 128),Z4144⟩⟩,⟨⟨Z152,Z1121,Z2272,Z3749⟩,⟨Z454,Z1437,(R u121 (R u113 Z2525 113) 121),Z3961⟩,⟨Z682,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2837,Z4061⟩,⟨(R u50 Z879 50),(R u101 (R u71 Z2000 71) 101),Z3352,(R u50 Z879 50)⟩⟩,⟨⟨(R Z270 u5 5),Z1189,Z2333,Z3895⟩,⟨Z493,(R u30 Z1503 30),(R Z2645 u123 123),Z3981⟩,⟨(R u71 Z746 71),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u128 Z2899 128),Z4087⟩,⟨(R u27 Z922 27),(R u57 Z2076 57),Z3430,(R u27 Z922 27)⟩⟩,⟨⟨Z334,Z1221,(R u126 Z2374 126),Z3918⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u31 Z1557 31),(R (R Z2722 u49 49) u181 181),Z4003⟩,⟨Z778,(R u101 Z1892 101),(R u128 (R u126 Z3198 126) 128),Z4119⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R (R Z2168 u105 105) u122 122),Z3546,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1060,Z2254,Z3665⟩,⟨(R u1 Z402 1),(R (R Z1338 u89 89) u122 122),Z2437,Z3945⟩,⟨Z628,(R u37 (R u1 Z1666 1) 37),(R Z2802 u114 114),Z4030⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1939 101),Z3317,Z4150⟩⟩,⟨⟨Z158,(R u7 Z1135 7),(R u37 Z2278 37),Z3756⟩,⟨Z458,(R Z1445 u91 91),(R u50 Z2560 50),Z3966⟩,⟨(R Z699 u94 94),Z1788,Z2859,Z4067⟩,⟨(R u50 Z884 50),Z2026,Z3375,(R u50 Z884 50)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1195,Z2344,Z3899⟩,⟨Z500,(R u30 Z1511 30),Z2682,Z3987⟩,⟨Z762,Z1865,(R u57 Z2925 57),Z4097⟩,⟨(R u27 Z932 27),Z2122,Z3469,(R u27 Z932 27)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u27 Z1239 27) 57),Z2383,Z3922⟩,⟨Z583,(R u31 Z1562 31),(R u101 Z2742 101),Z4009⟩,⟨Z795,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u31 Z3227 31),Z4125⟩,⟨Z1014,Z2185,Z3601,Z1014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1021,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3610⟩,⟨(R Z360 u136 136),(R u57 (R u27 Z1250 27) 57),Z2392,Z3930⟩,⟨Z594,(R u31 Z1568 31),(R u50 Z2760 50),Z4016⟩,⟨Z806,(R u37 Z1909 37),(R u128 (R u126 Z3292 126) 128),Z4135⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 Z1085 30),Z2262,Z3691⟩,⟨Z444,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3952⟩,⟨Z653,(R u50 Z1726 50),Z2811,Z4053⟩,⟨Z869,(R u37 (R u7 Z1962 7) 37),Z3322,Z4162⟩⟩,⟨⟨Z163,(R u7 Z1148 7),(R Z2299 u173 173),Z3823⟩,⟨Z465,(R u30 Z1456 30),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3972⟩,⟨Z705,(R Z1817 u97 97),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4072⟩,⟨Z901,Z2034,Z3388,Z901⟩⟩,⟨⟨(R u71 Z322 71),Z1202,(R u126 Z2361 126),Z3904⟩,⟨Z526,(R (R u30 Z1523 30) u62 62),(R Z2695 u114 114),Z3994⟩,⟨Z770,Z1870,(R (R Z3102 u122 122) u123 123),Z4110⟩,⟨Z970,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3500,Z970⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z1044 u5 5),(R (R Z2220 u105 105) u123 123),Z3635⟩,⟨(R u71 Z369 71),Z1288,Z2409,Z3937⟩,⟨Z598,(R u31 Z1577 31),(R u50 Z2772 50),Z4022⟩,⟨(R u1 Z819 1),(R u101 Z1932 101),(R u128 (R u126 Z3302 126) 128),Z4140⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1094 30),Z2267,Z3743⟩,⟨Z451,Z1434,(R u128 Z2473 128),Z3957⟩,⟨(R u30 Z671 30),Z1734,Z2829,Z4057⟩,⟨Z876,(R u101 (R u71 Z1988 71) 101),Z3327,Z876⟩⟩,⟨⟨Z247,Z1182,(R (R Z2325 u105 105) u125 125),Z3866⟩,⟨Z485,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3977⟩,⟨(R u7 Z723 7),Z1825,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4078⟩,⟨Z918,(R u57 Z2067 57),Z3424,Z918⟩⟩,⟨⟨(R u71 Z331 71),Z1213,(R u126 Z2371 126),Z3910⟩,⟨Z548,(R u31 (R u27 Z1554 27) 31),(R u37 Z2708 37),Z3999⟩,⟨Z775,(R u37 (R Z1888 u5 5) 37),(R u57 Z3123 57),Z4115⟩,⟨Z982,(R Z2165 u105 105),Z3519,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1054,Z2251,Z3651⟩,⟨(R u1 Z395 1),(R (R Z1335 u89 89) u94 94),Z2432,Z3941⟩,⟨(R Z620 u5 5),(R u30 Z1620 30),(R u126 Z2793 126),Z4026⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),(R u128 (R u126 Z3306 126) 128),Z4146⟩⟩,⟨⟨Z155,(R Z1124 u94 94),Z2274,Z3752⟩,⟨Z455,Z1439,(R u121 (R u113 Z2529 113) 121),Z3962⟩,⟨Z685,Z1765,Z2843,Z4062⟩,⟨(R u50 Z880 50),Z2011,Z3353,(R u50 Z880 50)⟩⟩,⟨⟨Z287,Z1191,Z2336,Z3896⟩,⟨(R u27 Z496 27),(R u30 Z1505 30),Z2679,Z3983⟩,⟨(R u71 Z749 71),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u128 Z2900 128),Z4089⟩,⟨Z924,(R u57 Z2080 57),Z3443,Z924⟩⟩,⟨⟨(R u7 Z335 7),Z1222,(R u126 Z2375 126),Z3919⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u31 (R u27 Z1558 27) 31),(R u101 Z2729 101),Z4005⟩,⟨Z779,(R u101 Z1895 101),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z4122⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R Z2169 u122 122),Z3550,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1067,Z2255,Z3666⟩,⟨(R Z410 u137 137),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2439,Z3946⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),Z2806,Z4031⟩,⟨Z864,(R u101 Z1940 101),Z3318,Z4152⟩⟩,⟨⟨Z159,(R u31 (R u7 Z1137 7) 31),(R u37 Z2281 37),Z3757⟩,⟨Z459,(R u31 (R u30 Z1448 30) 31),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3968⟩,⟨(R Z701 u94 94),Z1791,Z2862,Z4068⟩,⟨Z885,Z2028,Z3382,Z885⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1197,Z2347,Z3900⟩,⟨(R u27 Z503 27),(R u30 Z1512 30),Z2683,Z3989⟩,⟨Z764,Z1866,(R u57 Z2928 57),Z4101⟩,⟨(R u27 Z935 27),Z2124,Z3472,(R u27 Z935 27)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1242 57),Z2385,Z3924⟩,⟨Z587,(R u31 Z1563 31),(R u113 (R u101 Z2745 101) 113),Z4010⟩,⟨Z796,Z1905,(R u31 Z3231 31),Z4127⟩,⟨Z1017,Z2188,Z3602,Z1017⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293377 ok2293377)
