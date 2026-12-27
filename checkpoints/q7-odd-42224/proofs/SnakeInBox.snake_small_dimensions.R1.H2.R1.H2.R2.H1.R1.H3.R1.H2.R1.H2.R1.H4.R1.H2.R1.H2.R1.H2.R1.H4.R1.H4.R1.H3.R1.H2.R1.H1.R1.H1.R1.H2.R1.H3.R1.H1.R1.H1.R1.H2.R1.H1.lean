import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2479497 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8389607516) (lf 286725) (lf 286725)) (lf 11476967587) (lf 106115691421857) (lf 1013431976714764496)) (node (node (lf 385055) (lf 3211559) (lf 385055) (lf 385055)) (lf 57727649128485) (lf 1679437) (lf 7047274537)) (node (node (lf 10256632915856673923090) (lf 123155503644696) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16040468655) (lf 4353854988144777773126) (lf 132507057873125)) (node (node (lf 8117414157133615890572) (lf 125357211287616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 34638307581975) (lf 6510321741) (lf 1085498367919390896))) (node (node (node (lf 9463472261) (lf 572024230805094462) (lf 9463472261) (lf 9463472261)) (lf 55528357437477) (lf 11953940561512800755716) (lf 15772475619)) (node (node (lf 9731940489) (lf 3342661) (lf 9731940489) (lf 9731940489)) (lf 128104447385737) (lf 15906480269) (lf 132506789404841)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (lf 26941055115281) (lf 6510288983) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 9076653869361651925158) (lf 139103322218653) (lf 2007267))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (lf 1026915284316102818) (lf 44535120453701) (lf 9003074085041039229092)) (node (node (lf 10403094675) (lf 3195229) (lf 10403094675) (lf 10403094675)) (lf 128654538801323) (lf 132506252353741) (lf 8255299691)) (node (node (lf 101715631349897) (lf 1409068) (lf 101715631349897) (lf 101715631349897)) (lf 132503030849705) (lf 6510288969) (lf 140203907735783)) (node (lf 53328528777233) (lf 139100905906333) (lf 12913288357932669026334) (lf 2023543))) (node (node (node (lf 900803498022609028) (lf 3244303) (lf 900803498022609028) (lf 900803498022609028)) (lf 10847144912193109418018) (lf 128106595131529) (lf 135805189808295)) (node (node (lf 1946329093) (lf 3244399) (lf 1946329093) (lf 1946329093)) (lf 6936768500368374268044) (lf 5839151123) (lf 68726792478821)) (node (node (lf 119857371898002) (lf 126456051843126) (lf 119857371898002) (lf 119857371898002)) (lf 417827) (lf 4501428942933745877018) (lf 508967238281003088)) (node (lf 106113677893785) (lf 140200686117047) (lf 53332690051153) (lf 16577650871)))) (node (node (node (node (lf 1335429) (lf 139104664527069) (lf 1335429) (lf 1335429)) (lf 12013854883) (lf 869299194305118384) (lf 1013431976446263456)) (node (node (lf 1433759) (lf 3326251) (lf 1433759) (lf 1433759)) (lf 468400752277372936) (lf 6241755205) (lf 62129454227497)) (node (node (lf 118207768879251) (lf 138548666662936) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 119311441748167) (lf 130307900350637)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (lf 531454995955236886) (lf 53332555702301) (lf 974947))) (node (node (node (lf 10000375941) (lf 140204578824383) (lf 10000375941) (lf 10000375941)) (lf 3020201989) (lf 112163609419908) (lf 59930162520133)) (node (node (lf 11879456905) (lf 3342663) (lf 11879456905) (lf 11879456905)) (lf 8560118009301034123428) (lf 62127843418185) (lf 128108474212521)) (node (node (lf 18143619768329) (lf 100066832859176) (lf 18143619768329) (lf 18143619768329)) (lf 62125695672337) (lf 53332287348809) (lf 69826572574827)) (node (node (lf 14966841503) (lf 138553498501216) (lf 14966841503) (lf 14966841503)) (lf 9076653868811560468630) (lf 1135030266232520860) (lf 2023651))) (node (node (node (lf 9740205143287027277828) (lf 3260675) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1368103) (lf 3837319128084159971396) (lf 9003074085041038983332)) (node (node (lf 12013756563) (lf 3244383) (lf 12013756563) (lf 12013756563)) (lf 216197523944275980) (lf 123709085524113) (lf 16846266603)) (node (node (lf 7969714099905612644488) (lf 123156845821996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 132503030833321) (lf 123709622509769) (lf 131407411994799)) (node (lf 53330676293657) (lf 35738356211759) (lf 123710025195679) (lf 974903))) (node (node (node (lf 86321394720901) (lf 3211543) (lf 86321394720901) (lf 86321394720901)) (lf 127005338443943) (lf 8560262142083443769540) (lf 9076843046387410583718)) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (lf 8707709974640019669132) (lf 119861130453138) (lf 62129722662989)) (node (node (lf 121506572230797) (lf 1572928) (lf 121506572230797) (lf 121506572230797)) (lf 12282388643) (lf 14967070931) (lf 508966138500743216)) (node (lf 123708011454621) (lf 140200551833759) (lf 436900847076180048) (lf 8389615707)))) (node (node (node (node (lf 872488965) (lf 1139548160517701820) (lf 872488965) (lf 872488965)) (lf 24741763391523) (lf 869298094524989600) (lf 7181475939)) (node (node (lf 5435957261) (lf 3211583) (lf 5435957261) (lf 5435957261)) (lf 128104447402149) (lf 14027432133) (lf 7584161865)) (node (node (lf 100615985488019) (lf 100066027552796) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 122609976533143) (lf 132507057823917)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 101717107859607) (lf 8389369885) (lf 1007699))) (node (node (node (lf 13221666949) (lf 140203773386943) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 179226167279687) (lf 486445941139456068)) (node (node (lf 14027202705) (lf 3260747) (lf 14027202705) (lf 14027202705)) (lf 8560118009301034107016) (lf 53331750363153) (lf 1049465172316979368)) (node (node (lf 396330512580509704) (lf 117659019165736) (lf 396330512580509704) (lf 396330512580509704)) (lf 62126769446929) (lf 48934106505241) (lf 69826572574767)) (node (node (lf 53328528793629) (lf 139653278580836) (lf 53328528793629) (lf 53328528793629)) (lf 106115288604825) (lf 53332690034775) (lf 2056403))) (node (node (node (lf 92919001325701) (lf 3350935) (lf 92919001325701) (lf 92919001325701)) (lf 30239724216359) (lf 114912455614661) (lf 4353927054535982596166)) (node (node (lf 1677893651) (lf 3195235) (lf 1677893651) (lf 1677893651)) (lf 103915728511147) (lf 1008921229187940496) (lf 16040943787)) (node (node (lf 7969822190145161560200) (lf 138550008840236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106114751733905) (lf 123159866687688) (lf 1080995317913796782)) (node (lf 87046201075363972919820304) (lf 69823350956063) (lf 140202699612375) (lf 7986798679))) (node (node (node (lf 95118293049477) (lf 3195163) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 17044108140563) (lf 85772107743256) (lf 17044108140563) (lf 17044108140563)) (lf 7449485359) (lf 50583441129492) (lf 62129722466349)) (node (node (lf 121506572181645) (lf 1867876) (lf 121506572181645) (lf 121506572181645)) (lf 409636) (lf 9224371956933029675162) (lf 132507192074417)) (node (lf 123708011454609) (lf 1581121) (lf 436899747296051232) (lf 17114833147)))) (node (node (node (node (lf 2483200005) (lf 69827243663423) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 4899512325) (lf 13060772241828668530722)) (node (node (lf 3288604689) (lf 3350935) (lf 3288604689) (lf 3288604689)) (lf 97318121808009) (lf 15906480325) (lf 132506789404901)) (node (node (lf 819742003801809042) (lf 117658213859356) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737416622121) (lf 9076770979996205891734) (lf 139104127590605)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 105015642742935) (lf 123709890977949) (lf 679987))) (node (node (node (lf 22541666164741) (lf 1148555359906676926) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 14362935495) (lf 130307497681093)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (lf 129204361732267) (lf 12396716465226405969936) (lf 7449976939)) (node (node (lf 101715094462613) (lf 131952670539816) (lf 101715094462613) (lf 101715094462613)) (lf 97318524526761) (lf 6510288921) (lf 13503584177088541573166)) (node (node (lf 18143888220177) (lf 138554572243056) (lf 18143888220177) (lf 18143888220177)) (lf 105565532782744) (lf 69825498701855) (lf 1728691))) (node (node (node (lf 110511187435657) (lf 3326217) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137507) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 1946361877) (lf 3195245) (lf 1946361877) (lf 1946361877)) (lf 97318390243469) (lf 712787) (lf 1941613)) (node (node (lf 120407194837147) (lf 109963377180726) (lf 120407194837147) (lf 120407194837147)) (lf 7084346957107568115856) (lf 1794139) (lf 1974385)) (node (lf 106113677910169) (lf 11732696719620923834398) (lf 1008928926708973726) (lf 17114783959))) (node (node (node (lf 918828891648401540) (lf 3326241) (lf 918828891648401540) (lf 918828891648401540)) (lf 1384489) (lf 1794253) (lf 7584161895)) (node (node (lf 47832447000599) (lf 1245208) (lf 47832447000599) (lf 47832447000599)) (lf 7449600047) (lf 1761367) (lf 68726792233005)) (node (node (lf 8117288054694580748428) (lf 2080894) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 294932) (lf 53332555816989) (lf 132506789224625)) (node (lf 3422855203) (lf 35738289045536) (lf 123710025179345) (lf 17114816731))))) (node (node (node (node (node (lf 286739) (lf 68727664902236) (lf 286739) (lf 286739)) (lf 12013838499) (lf 106115691389105) (lf 8302034753247350751392)) (node (node (lf 148437157003280) (lf 3227943) (lf 148437157003280) (lf 148437157003280)) (lf 216195324652584968) (lf 5436448837) (lf 57731273269289)) (node (node (lf 10256777031044749778962) (lf 125354526933016) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11745452199) (lf 4353854988144777773078) (lf 139104396091627)) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (lf 279253416822489110) (lf 8389402717) (lf 1085498367650955440))) (node (node (node (lf 10000343173) (lf 572024230804963390) (lf 10000343173) (lf 10000343173)) (lf 2751766533) (lf 125907840344261) (lf 15504007331)) (node (node (lf 11879456909) (lf 3211591) (lf 11879456909) (lf 11879456909)) (lf 128104984289417) (lf 8707854109071898083468) (lf 128108608430249)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 62125695672361) (lf 5973401673) (lf 8855504637150434525356)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (lf 9076653869361651925142) (lf 139103053652125) (lf 2007251))) (node (node (node (lf 40134926016521) (lf 3195139) (lf 40134926016521) (lf 40134926016521)) (lf 1026913085091496068) (lf 40136939708425) (lf 8707908163813707907236)) (node (node (lf 12013707411) (lf 3244381) (lf 12013707411) (lf 12013707411)) (lf 128654404575394) (lf 123709085556881) (lf 7449960491)) (node (node (lf 119309428072601) (lf 105564659515436) (lf 119309428072601) (lf 119309428072601)) (lf 132504104607919) (lf 53332287234073) (lf 132507192058031)) (node (lf 53330676293661) (lf 105565801250972) (lf 12913288357382577635358) (lf 1040503))) (node (node (node (lf 900812294115631236) (lf 3260687) (lf 900812294115631236) (lf 900812294115631236)) (lf 100616656707747) (lf 128107668971721) (lf 9076870068535266394310)) (node (node (lf 237589) (lf 3285391) (lf 237589) (lf 237589)) (lf 8707709976289488486564) (lf 14698602707) (lf 59930565189677)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (lf 417811) (lf 14967087323) (lf 508967238281003056)) (node (lf 123705863938201) (lf 140200686117039) (lf 53332690051105) (lf 2056315)))) (node (node (node (node (lf 1335443) (lf 1139548161054703836) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 869299194305118368) (lf 1013430876934635680)) (node (node (lf 11678236816) (lf 3178801) (lf 11678236816) (lf 11678236816)) (lf 468400752277356552) (lf 7315497029) (lf 7047258185)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 122610110881991) (lf 139104127639725)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 531458844581478422) (lf 68725987057693) (lf 974931))) (node (node (node (lf 11074117765) (lf 140204578693311) (lf 11074117765) (lf 11074117765)) (lf 6778363941) (lf 125358017388676) (lf 59930162520101)) (node (node (lf 14026940553) (lf 3162443) (lf 14026940553) (lf 14026940553)) (lf 8560081976655523119240) (lf 62128917192781) (lf 132506789159081)) (node (node (lf 18143619751945) (lf 1376296) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 6510288983) (lf 62129856929839)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 1135028616763637916) (lf 2023635))) (node (node (node (lf 9740205152083120300036) (lf 3285391) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 25841275035683) (lf 3837319124235667931144) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 486415151055323172) (lf 132505178546321) (lf 15906726059)) (node (node (lf 7969822190145161576596) (lf 125355869110316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106114751766673) (lf 123709622509721) (lf 140203773485231)) (node (lf 53330676293649) (lf 35738356211743) (lf 140202833862871) (lf 8523800679))) (node (node (node (lf 95118293082253) (lf 3227927) (lf 95118293082253) (lf 95118293082253)) (lf 127005875314855) (lf 7969930299079227113608) (lf 9076870068535266164902)) (node (node (lf 83572884127876) (lf 3187075) (lf 83572884127876) (lf 83572884127876)) (lf 8707709976289488437388) (lf 5570600981) (lf 62129722662957)) (node (node (lf 121506840682637) (lf 1638472) (lf 121506840682637) (lf 121506840682637)) (lf 12282388627) (lf 16846151899) (lf 132507192107241)) (node (lf 106113677861009) (lf 864796144030826654) (lf 436900847076180000) (lf 8523833451)))) (node (node (node (node (lf 1409359877) (lf 9335178535360133824700) (lf 1409359877) (lf 1409359877)) (lf 2751766563) (lf 1613893) (lf 6778806307)) (node (node (lf 2214731785) (lf 3244351) (lf 2214731785) (lf 2214731785)) (lf 97318121824393) (lf 14832771277) (lf 7584161833)) (node (node (lf 118208171532435) (lf 1277980) (lf 118208171532435) (lf 118208171532435)) (lf 26941189365801) (lf 9076798002144061571270) (lf 139104396091597)) (node (node (lf 6375858207) (lf 138551887888456) (lf 6375858207) (lf 6375858207)) (lf 105015642841255) (lf 68725718491165) (lf 1007667))) (node (node (node (lf 13221798021) (lf 1148555360443678942) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 179227241021511) (lf 486445941139456036)) (node (node (lf 7674638256168252833928) (lf 3293515) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400875) (lf 62127843385361) (lf 1080992019110232232)) (node (node (lf 396334361072549896) (lf 123156577386536) (lf 396334361072549896) (lf 396334361072549896)) (lf 91880723694654925561987088) (lf 5973401625) (lf 69826438324327)) (node (node (lf 35736342749209) (lf 131956831289446) (lf 35736342749209) (lf 35736342749209)) (lf 105565532897448) (lf 69825498701915) (lf 2056371))) (node (node (node (lf 110511187370117) (lf 3178761) (lf 110511187370117) (lf 110511187370117)) (lf 56628003282983) (lf 128106595147973) (lf 4353927054535982596134)) (node (node (lf 1946329107) (lf 3228003) (lf 1946329107) (lf 1946329107)) (lf 103915460059301) (lf 1080978823225868432) (lf 15772442795)) (node (node (lf 1270031589472165906) (lf 139649520484396) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 132504104607913) (lf 123159866687640) (lf 1144046262788374702)) (node (lf 88521357631641) (lf 69823216672815) (lf 122610245099679) (lf 7986798647))) (node (node (node (lf 112710479093893) (lf 3178785) (lf 112710479093893) (lf 112710479093893)) (lf 819750800968704162) (lf 8560262142083443753096) (lf 7047274597)) (node (node (lf 30238247673875) (lf 92369177608216) (lf 30238247673875) (lf 30238247673875)) (lf 4228243499) (lf 48384015106068) (lf 68726792429645)) (node (node (lf 121508719730837) (lf 1884262) (lf 121508719730837) (lf 121508719730837)) (lf 409620) (lf 1810525) (lf 132507191877809)) (node (lf 8265006124671624773776) (lf 35738356162593) (lf 123710025212121) (lf 16980599019)))) (node (node (node (node (lf 4630683653) (lf 69827243532351) (lf 4630683653) (lf 4630683653)) (lf 6778298403) (lf 55530236715013) (lf 15504023779)) (node (node (lf 5436088337) (lf 3178821) (lf 5436088337) (lf 5436088337)) (lf 128104984289445) (lf 13758931085) (lf 128108608659657)) (node (node (lf 963857191877664914) (lf 123155772080156) (lf 963857191877664914) (lf 963857191877664914)) (lf 62125695688745) (lf 9076798002144061472918) (lf 139104127590573)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 135802505322663) (lf 139103053766813) (lf 549504032302579762))) (node (node (node (lf 40133852209157) (lf 1148553160883421374) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 15436677319) (lf 130307766132933)) (node (node (lf 3422740499) (lf 3244369) (lf 3422740499) (lf 3422740499)) (lf 129204227498147) (lf 12396716473473078755344) (lf 7315742819)) (node (node (lf 88520954929289) (lf 138549740404776) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783085) (lf 729161) (lf 13503584176538450182190)) (node (node (lf 35736342732825) (lf 139654083887216) (lf 35736342732825) (lf 35736342732825)) (lf 106115557073053) (lf 69825364451415) (lf 9224480056518695862450))) (node (node (node (lf 110512261177481) (lf 3244301) (lf 110512261177481) (lf 110512261177481)) (lf 56628540203047) (lf 119310502125705) (lf 131407277777063)) (node (node (lf 1677893637) (lf 3244397) (lf 1677893637) (lf 1677893637)) (lf 130304007577741) (lf 745555) (lf 62129722712165)) (node (node (lf 120407060603027) (lf 117659958689846) (lf 120407060603027) (lf 120407060603027)) (lf 8855234388183685070992) (lf 6376104027) (lf 62129856946257)) (node (lf 123705863954585) (lf 11732696719070564040734) (lf 1144037465621479582) (lf 17114783927))) (node (node (node (lf 918828892453707908) (lf 3178789) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786663461) (lf 1925325) (lf 62129454243913)) (node (node (lf 47830836371475) (lf 105563317338136) (lf 47830836371475) (lf 47830836371475)) (lf 11879702699) (lf 52232775721031) (lf 110016382146554406048989228)) (node (node (lf 8117414157133615939732) (lf 109964048269376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1499191) (lf 8389369947) (lf 1085498367919587536)) (node (lf 6644080675) (lf 4362469408) (lf 123709890961617) (lf 2072701))))) (node (node (node (node (node (lf 141839281831940) (lf 8389492828) (lf 141839281831940) (lf 141839281831940)) (lf 15235063971) (lf 106115691389089) (lf 1013431976714764448)) (node (node (lf 1302673) (lf 3309863) (lf 1302673) (lf 1302673)) (lf 468400752277372964) (lf 6241787981) (lf 7584161893)) (node (node (lf 10256777044239291965458) (lf 126454038577176) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226795) (lf 4353827965996922093590) (lf 132507057873069)) (node (node (lf 2214846487) (lf 138551351017536) (lf 2214846487) (lf 2214846487)) (lf 531458844581576742) (lf 6510321693) (lf 1085497268139327664))) (node (node (node (lf 11074084997) (lf 572024230268092478) (lf 11074084997) (lf 11074084997)) (lf 6778331173) (lf 112713432342661) (lf 15772442787)) (node (node (lf 14026940557) (lf 3227975) (lf 14026940557) (lf 14026940557)) (lf 128105521160329) (lf 1712209) (lf 132506789388489)) (node (node (lf 13745439023113) (lf 139648446742556) (lf 13745439023113) (lf 13745439023113)) (lf 35737416605713) (lf 729175) (lf 1957999)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 9076626847213796245654) (lf 1135030266232520908) (lf 2007219))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (lf 1026915284114751620) (lf 44535120453641) (lf 9003056068993060733092)) (node (node (lf 10403111059) (lf 3277149) (lf 10403111059) (lf 10403111059)) (lf 128654538793122) (lf 132505178579089) (lf 16040960235)) (node (node (lf 119309428007049) (lf 109962706092076) (lf 119309428007049) (lf 119309428007049)) (lf 106114751766697) (lf 6510288921) (lf 140203907735727)) (node (lf 35736342700049) (lf 138551150084252) (lf 123710025195735) (lf 974951))) (node (node (node (lf 1155085) (lf 3293455) (lf 1155085) (lf 1155085)) (lf 127004935774371) (lf 119311039013001) (lf 9076870068535266394278)) (node (node (lf 172037) (lf 3309935) (lf 172037) (lf 172037)) (lf 8707655931444491223180) (lf 14430134419) (lf 68726792478765)) (node (node (lf 18143888236565) (lf 138550679928886) (lf 18143888236565) (lf 18143888236565)) (lf 3691405347) (lf 14832853203) (lf 508967238280806448)) (node (lf 106113677893777) (lf 140200686117023) (lf 53332689952801) (lf 8523849851)))) (node (node (node (node (lf 10872832132) (lf 1139548161054703804) (lf 10872832132) (lf 10872832132)) (lf 8338730055520019054755) (lf 869299194305052832) (lf 1859683)) (node (node (lf 1187857) (lf 3260721) (lf 1187857) (lf 1187857)) (lf 97318121824421) (lf 7315628109) (lf 7047258153)) (node (node (lf 118208171548823) (lf 92369446043676) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 122609976631495) (lf 139104396091621)) (node (node (lf 6375596059) (lf 125357748158536) (lf 6375596059) (lf 6375596059)) (lf 105015777091763) (lf 8389369933) (lf 974899))) (node (node (node (lf 13221601413) (lf 140204310388927) (lf 13221601413) (lf 13221601413)) (lf 6778298373) (lf 1630279) (lf 55531981545509)) (node (node (lf 11879587985) (lf 3195211) (lf 11879587985) (lf 11879587985)) (lf 8560118005452542083208) (lf 53331750395921) (lf 1080992019110461640)) (node (node (lf 144128933447761928) (lf 105564391079976) (lf 144128933447761928) (lf 144128933447761928)) (lf 62126769446953) (lf 53332287348761) (lf 69826572574823)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 1135030266232406172) (lf 2023603))) (node (node (node (lf 92918464454789) (lf 3293443) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546787) (lf 3837319128084159971336) (lf 61029808365639)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 486413501586505740) (lf 132506252353681) (lf 16040943843)) (node (node (lf 7969822186296669536392) (lf 126455380754476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 132504104607917) (lf 119311441666201) (lf 140203773452463)) (node (lf 87045020344130017658339344) (lf 69823350956087) (lf 123710025162911) (lf 8523800663))) (node (node (node (lf 112710479126669) (lf 3277079) (lf 112710479126669) (lf 112710479126669)) (lf 100617059360931) (lf 8560226109437932765320) (lf 9076870067985174806694)) (node (node (lf 85771907383428) (lf 3219847) (lf 85771907383428) (lf 85771907383428)) (lf 3288719399) (lf 6241689621) (lf 68727060930637)) (node (node (lf 121508719763613) (lf 1753174) (lf 121508719763613) (lf 121508719763613)) (lf 3422855189) (lf 14967070875) (lf 132507192107217)) (node (lf 123705863905425) (lf 1144019871287591070) (lf 436900847076114464) (lf 8523833435)))) (node (node (node (node (lf 2483101701) (lf 1139544861982818492) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 5167980613) (lf 7181492323)) (node (node (lf 3288473609) (lf 3277119) (lf 3288473609) (lf 3288473609)) (lf 128104984289447) (lf 15906513101) (lf 62129453998121)) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 8191327264458147414166) (lf 139104396091565)) (node (node (lf 3468267126628559306774) (lf 139651399532616) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015642841239) (lf 105181121531399715726917660) (lf 811091))) (node (node (node (lf 7231862348606289805445) (lf 1148555360443678910) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 179227241136199) (lf 468429893160960036)) (node (node (lf 1204243) (lf 3342667) (lf 1204243) (lf 1204243)) (lf 1342130966160039970) (lf 62128917192721) (lf 1080992018976014504)) (node (node (lf 396334361072533512) (lf 125355600674856) (lf 396334361072533512) (lf 396334361072533512)) (lf 91882494582086001678942224) (lf 6510288969) (lf 69826438291503)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 105565532897432) (lf 69825498701911) (lf 1859795))) (node (node (node (lf 110512261111941) (lf 3211529) (lf 110512261111941) (lf 110512261111941)) (lf 56628540153895) (lf 110514274869385) (lf 4353900032388126785574)) (node (node (lf 172051) (lf 3342691) (lf 172051) (lf 172051)) (lf 95119232770189) (lf 1080987069898653840) (lf 16846250155)) (node (node (lf 1270064574955225115) (lf 1490998) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 132503030800529) (lf 119311374549144) (lf 1144046262788341934)) (node (lf 106113677910173) (lf 69823216672799) (lf 140202699612319) (lf 7986667575))) (node (node (node (lf 112711552966797) (lf 3211553) (lf 112711552966797) (lf 112711552966797)) (lf 1035923583082487970) (lf 876635) (lf 57731273498697)) (node (node (lf 30238650343447) (lf 94568200896536) (lf 30238650343447) (lf 30238650343447)) (lf 4228243495) (lf 50583038361620) (lf 68726792429613)) (node (node (lf 121508719730829) (lf 1966192) (lf 121508719730829) (lf 121508719730829)) (lf 3355738132) (lf 6510321755) (lf 132507057856721)) (node (lf 1335331) (lf 4362584112) (lf 123710025212113) (lf 16980599003)))) (node (node (node (node (lf 4630814725) (lf 69826438225983) (lf 4630814725) (lf 4630814725)) (lf 3020234789) (lf 6778626117) (lf 15772459235)) (node (node (lf 5436219409) (lf 3195205) (lf 5436219409) (lf 5436219409)) (lf 101716168319113) (lf 15906611405) (lf 128108608659625)) (node (node (lf 963870386419859607) (lf 125354795368476) (lf 963870386419859607) (lf 963870386419859607)) (lf 62126769446959) (lf 9076798001593970114710) (lf 130307497500845)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 135802505322647) (lf 139103322218701) (lf 2023669))) (node (node (node (lf 40134925950981) (lf 9408965512754617893054) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565637) (lf 15436792007) (lf 130307766132901)) (node (node (lf 3025491222364862709779) (lf 3342673) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 95669055742114) (lf 132505178579145) (lf 7315742763)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 132503030849709) (lf 5973286937) (lf 132507192090855)) (node (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472877) (lf 69825364418591) (lf 16980549861))) (node (node (node (lf 110512261243017) (lf 3162383) (lf 110512261243017) (lf 110512261243017)) (lf 10846928735012546469922) (lf 128106595147913) (lf 127008828350631)) (node (node (lf 204821) (lf 3309933) (lf 204821) (lf 204821)) (lf 103915460010125) (lf 679955) (lf 68727060930667)) (node (node (lf 119857371906203) (lf 123157516910646) (lf 119857371906203) (lf 119857371906203)) (lf 1466419) (lf 8255152219) (lf 62129856716849)) (node (lf 123708011454623) (lf 106115691372719) (lf 1144036915530088606) (lf 16577781975))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (lf 22542605918217) (lf 1925339) (lf 62129454243881)) (node (node (lf 47832446984211) (lf 109961363914776) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 47834326425623) (lf 110016824881924623630434348)) (node (node (lf 8117414157133615939724) (lf 117660629778496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638307680279) (lf 6241869853) (lf 1085498367919587504)) (node (lf 3615787041520735256611) (lf 106115691421881) (lf 123709890961569) (lf 68727664902236))))) (node (node (node (node (node (lf 1204357) (lf 139105067180221) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 7121298999747529801888) (lf 1013431976714698912)) (node (node (lf 1433745) (lf 3326247) (lf 1433745) (lf 1433745)) (lf 468396903785332744) (lf 7315529805) (lf 62129454227529)) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 4353854988144777674774) (lf 139104127639781)) (node (node (lf 4228128799) (lf 139650862661696) (lf 4228128799) (lf 4228128799)) (lf 531458844581576726) (lf 68725987057741) (lf 1007735))) (node (node (node (lf 13221568645) (lf 572022031244836926) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 125907571875973) (lf 1876069)) (node (node (lf 10805715081) (lf 3260743) (lf 10805715081) (lf 10805715081)) (lf 6789194545579406164104) (lf 53331750395977) (lf 132506789388457)) (node (node (lf 48929945346069) (lf 94569274638376) (lf 48929945346069) (lf 48929945346069)) (lf 62126769446957) (lf 5973401625) (lf 62129856929895)) (node (node (lf 14966579351) (lf 131956428636256) (lf 14966579351) (lf 14966579351)) (lf 9076653869361651826838) (lf 1008927827197264028) (lf 2056439))) (node (node (node (lf 9740061028098951421956) (lf 3252619) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1026915284316102788) (lf 44535120437257) (lf 9003074083391570215076)) (node (node (lf 12013723795) (lf 3211615) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 132506252353737) (lf 15906726115)) (node (node (lf 6789122479188201341064) (lf 117659287601196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97318390276241) (lf 5973286937) (lf 140203773485287)) (node (lf 53328528744465) (lf 1564735) (lf 140202833862875) (lf 974935))) (node (node (node (lf 9887797112474236461060) (lf 3326223) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059377319) (lf 128107132035209) (lf 8781695141208057757862)) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486540) (lf 14698569875) (lf 68727060930661)) (node (node (lf 121506572230805) (lf 139650191573046) (lf 121506572230805) (lf 121506572230805)) (lf 3691405331) (lf 14832853147) (lf 508967238012370992)) (node (lf 123705863938193) (lf 140200551833775) (lf 53332555735073) (lf 8389615723)))) (node (node (node (node (lf 1089541) (lf 1139548161054572732) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 869299194036617376) (lf 6913040483)) (node (node (lf 2214731789) (lf 3309873) (lf 2214731789) (lf 2214731789)) (lf 92919941079177) (lf 7315496973) (lf 57731139051561)) (node (node (lf 118209782161559) (lf 94568469331996) (lf 118209782161559) (lf 118209782161559)) (lf 8781505959783715651750) (lf 135804653068487) (lf 132507057823949)) (node (node (lf 4228112407) (lf 126457259802696) (lf 4228112407) (lf 4228112407)) (lf 105015777091751) (lf 6241755165) (lf 1007715))) (node (node (node (lf 11074183301) (lf 140204310257855) (lf 11074183301) (lf 11074183301)) (lf 88255274378863047984037892) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 14027071633) (lf 3244363) (lf 14027071633) (lf 14027071633)) (lf 8560118009301034123400) (lf 62128917192777) (lf 1080992019110461608)) (node (node (lf 396334361072549908) (lf 109962437656616) (lf 396334361072549908) (lf 396334361072549908)) (lf 62125695639569) (lf 5973401673) (lf 62129856897071)) (node (node (lf 35736342749213) (lf 138553766936676) (lf 35736342749213) (lf 35736342749213)) (lf 101717107875993) (lf 1826911) (lf 2056419))) (node (node (node (lf 110510650499205) (lf 3326211) (lf 110510650499205) (lf 110510650499205)) (lf 56627600613411) (lf 3837319128084159954952) (lf 61029808136231)) (node (node (lf 1677893651) (lf 3342687) (lf 1677893651) (lf 1677893651)) (lf 486415151055273996) (lf 1080987069898653896) (lf 16846282987)) (node (node (lf 7969822190145161576584) (lf 131952938975276) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030833297) (lf 123709622395033) (lf 1144046262788374758)) (node (lf 87046200935750735069642768) (lf 69823350956079) (lf 140202833862815) (lf 8523800631))) (node (node (node (lf 112711552868493) (lf 3326231) (lf 112711552868493) (lf 112711552868493)) (lf 127005875298467) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 1237015) (lf 3277179) (lf 1237015) (lf 1237015)) (lf 4228259887) (lf 50583441129540) (lf 68727060930605)) (node (node (lf 103914386137229) (lf 1835104) (lf 103914386137229) (lf 103914386137229)) (lf 3355738132) (lf 16846119067) (lf 132507192107185)) (node (lf 123708011454617) (lf 1144019320927797406) (lf 436900846807679008) (lf 13946306041455445885018)))) (node (node (node (node (lf 4630585349) (lf 2089087) (lf 4630585349) (lf 4630585349)) (lf 3020202019) (lf 6778593349) (lf 6913024035)) (node (node (lf 5435957257) (lf 3326271) (lf 5435957257) (lf 5435957257)) (lf 101716168335497) (lf 14832738501) (lf 7047028777)) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (lf 62125695688749) (lf 9076798002144061571222) (lf 132507057627309)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 100617327796375) (lf 139103322218715) (lf 811059))) (node (node (node (lf 1122313) (lf 1148555360443547838) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 127008023060679) (lf 486445941139210276)) (node (node (lf 1543675923) (lf 3178833) (lf 1543675923) (lf 1543675923)) (lf 96218878664867) (lf 12396644407632368042000) (lf 1925227)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 91882494649641645491191824) (lf 794713) (lf 13503521126143666995246)) (node (node (lf 53330676293663) (lf 139653412798566) (lf 53330676293663) (lf 53330676293663)) (lf 101717040758936) (lf 53332690001951) (lf 1859763))) (node (node (node (lf 92919001391241) (lf 3227913) (lf 92919001391241) (lf 92919001391241)) (lf 30239724199971) (lf 114912455614601) (lf 4353927054535982366758)) (node (node (lf 1946361877) (lf 3178861) (lf 1946361877) (lf 1946361877)) (lf 103915728511141) (lf 1728595) (lf 9224444023324234498218)) (node (node (lf 87421711769747) (lf 105565330604086) (lf 87421711769747) (lf 87421711769747)) (lf 132504104607889) (lf 123159866572952) (lf 1144045712696983726)) (node (lf 123705863954589) (lf 11732417495893667069982) (lf 140202699579551) (lf 17114783975))) (node (node (node (lf 918820095555379332) (lf 3277089) (lf 918820095555379332) (lf 918820095555379332)) (lf 1035927981531652258) (lf 181426532859980) (lf 57731273498665)) (node (node (lf 47830836387863) (lf 100065759117336) (lf 47830836387863) (lf 47830836387863)) (lf 7449468967) (lf 50583441014804) (lf 59930162339885)) (node (node (lf 6936696433977169445004) (lf 2064508) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 3355738132) (lf 68725987057755) (lf 132507057660081)) (node (lf 2617548835) (lf 4362584096) (lf 123710025212065) (lf 17114816747)))) (node (node (node (node (lf 2508919334607006007301) (lf 572024230805094494) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 24741763391493) (lf 6778560517) (lf 15369789603)) (node (node (lf 2951695242168969035784) (lf 3227973) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 128105521160357) (lf 14832738445) (lf 132506789404873)) (node (node (lf 963870386419851410) (lf 126454307012636) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416605737) (lf 1777753) (lf 139104127393965)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 7010591510958326464662) (lf 123709890863261) (lf 2056437))) (node (node (node (lf 22541666230281) (lf 3162371) (lf 22541666230281) (lf 22541666230281)) (lf 774711505958748292) (lf 1646665) (lf 9003074085041039229124)) (node (node (lf 10134659219) (lf 3178845) (lf 10134659219) (lf 10134659219)) (lf 1053937981860438178) (lf 114912724066449) (lf 7449960547)) (node (node (lf 119309428007061) (lf 100067101294636) (lf 119309428007061) (lf 119309428007061)) (lf 106114751783081) (lf 729113) (lf 140203907735787)) (node (lf 35736342732817) (lf 139101174472861) (lf 12913153249393756520478) (lf 16913440996))) (node (node (node (lf 756688309946753156) (lf 3211535) (lf 756688309946753156) (lf 756688309946753156)) (lf 10847144907794660253730) (lf 119311039013061) (lf 131407143297191)) (node (node (lf 1946329093) (lf 3211631) (lf 1946329093) (lf 1946329093)) (lf 130303739076749) (lf 6107619411) (lf 62129722712109)) (node (node (lf 119857237680274) (lf 125356540198966) (lf 119857237680274) (lf 119857237680274)) (lf 450611) (lf 8255168603) (lf 62129722499121)) (node (lf 88521223381137) (lf 106115691372703) (lf 1843297) (lf 16577781943))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (lf 26940786647049) (lf 15705260236) (lf 7047274569)) (node (node (lf 47832447049751) (lf 117657945423896) (lf 47832447049751) (lf 47832447049751)) (lf 12819243183) (lf 52232641372183) (lf 110016824868412175078228012)) (node (node (lf 8117414155484147122316) (lf 123158187999296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 30239992635415) (lf 68725718605853) (lf 8892402629997261095088)) (node (lf 11208532131) (lf 106115691421873) (lf 123709622460577) (lf 8389607532))))))
set_option maxRecDepth 524288 in
private def p2479497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148c5dbc41709e52ed602e846e9767185430b89f09763160c2784b9f806e2e7a5d7c4371612198c310847e974b2e945d6c79109e12eae1af8370975303d407989fe974f08944fd4b7b882e2dea5d2c4f70ffa104c36c864697470dd45d0c79909e12e7e1248288973b03e43ea8386973710bc32a4b998696278619d808a86670ccc4f08082972f0c9c1fd4b9590be020a1b7c22506dd2e4e307865097230c7c1fd4b8f834605825c6c07505d12e2e13583a0902b12542498814971313642784b878d3219025b1c0d916c52e1625785f0970704541d24b818f92259a5bfc8af08ed2df60dd83f696f7183c3184b798f621e9c5bbc10f0a312dd62f1812e96e7105c343863696e309241424b6f8a7207240974b43818a2d0a5b6c0e30b0a2da25b5c6350f2a13ca5b4c535082e13da5b3c10f07452d961e383a096c706f45af4b618a7a2d7e022813496bb07840c049b78f8a26da5adc10f075e0e8a5acc20f06e92d5e34e864096ab03742794b5381ba0dd25a8c7f112f1128640884a103012d3e1158376969b0d4c3c24b4b8b5e181a5a4c13b054d2d1e35587849163087c145484b88ee212c4584b458606081c1624b43833e05825a0c0450a8e04c259fc7bd0f5e18744fb880a967b109c3224b3b8f1e18ca59cc76708921c94216866c966f08ec15686410c8a126401384289457076c5154b35821e0e940a5814f00462ac2599c695095e1132598c10f07492cbe30d87dd086e1a6c3344a118fa62842596c6330f1e1ffa595c67704aa0a12594c2550d060a1a551caa3101a2c9e24b8aa4848f03741bc4241848200241234b25893a1b2c23f4b2383d60d441d8840e9643020c1ed889590c6238c44a4b1f8dce1ffa58ec23b05592c6e0ce8b19815a022a58bc23d046a003258ac5cb08712c4e086851696231d043eb878315e60f942e7883a961f1cfc586c7030ef52c2e39e86210cc52c262e28b0789c6144a582c10b01152c0e0d683f696030d7c1c34aff86be286257ec3cd10452bee2b9880095f30d040454af78fca1ff257ac0cd13f92a063f88a8095e70d5c1a1808a95e302b4180808a95df1ff43c887e90fce13c42778aed88ee0394575c421115623ac44d4841908222ac23b4ae9821e10dc28c4ae78e5a16d44124ae58c1e18ca571c33115c312d43b44adf887a1a8c21c4add8fca1ffa551c811101e1c0c3898aa295b71ae435f863095b3068c2b685da95af13642814ad58896025c2244ad381ba14f4568c373104f1e642794825904e1e1c4124acf8f1a1e4c4114acd8f1e18d2565c1e103c625fa557c345155d2b260f78410902320443cf88149557153c5554ac78e66207a562c35f12512b0e3c98800958317340454abf867e101c55ec309055d2aee21b851c957322b423b4ab78b9e20da55ac7db07452ace2e587d9106d2ac61b48a36955f08c41534aad8b0613da555c1e302912aa64378aa788ee214642888b48d7b16d441142cf8f3a203a15ac2c9059e1af415a4aa58fe62a8e3fa847e954316840f18a9f898e153c3054a9d87c60f940454a9b855e07fc1584a998b0617c254bc26701152a561a4823905612a4e2a781e3029d2a4611982ac951f1c6c3204a8d8e1a1902545c3490e2a1e12544c499092e202a543c26b05592a16009837895071fc44054a818e8220d253fc86d114f238c4534a7d886e1f7428c4a7b8fca1bd43ff4a7984c6003253bc65f107929d6208819b081129ce1318369074929c61f087db106929be3e48a6d86be0e12535c26714c329841ee8a698f5a0e9a533c26306d20e7a532c2ff14c7066c0454a6187ba0e7a52fc33f04ce0aba52ec33f0115091615882af03fe091252dc71510192966238846f092210aa52bc7d90a2d295621b866890e323b44384a5394a60d141a4898294a7250c1a9894e94a31ef438d880c949f161429b84f6949b183c339863494971364524c52509e5291e2a781ef029d291639787271487020c23b885f11da22b2520c7f1101928fe2c281c30bd528f630d869d0cc928ee0cf80c5023128e63968762946f0dac0064a35834215c2519c2550ca528c62cf8a2f8b3211fa299c533131128b62c88800945707b4045498f8d02263a3b8c3110ee21dbc142820f0c8128a61a981d9081d289e01b8132944b020c025885d11d6214a511c7d30ca61e5c1c44a219152219e041885110cd287e1078370943b08741b84a1b80d602ca50cc22b06e1285e1038276942b07740f8808a90071b644014a138b062002508c2550709283e06e8372941b104c27949cf8fa6273a505c22506e1282617582e704020b12503c1c907ed281626686069407183c500c2210c6527fe0028083108623b442f4847800a211c42249fd86be0dca4fdc35f06e927e61f083c293ef165c2ce847e93eb021404383ea93e708ac31949f1800a11dc42288e9115d27be0a380cd06e527b636c87fe93d713341aa878293d30014428884e93cf038c1b949e58132278e041833513c32174475888a93bf13643cd49dd8fee1fe423f49db83ce075c04549d9877607a420649d78ce61a344c7826b125d2756350826b055d274e4b5897113a3105c27749cf84aa194c3cb8384939b096c3978652939703fc2db83cb1393140c3cc8386938f15e42d885ea9387270c4e2c52b0a8226224e1c9970a5e262a4e0c95f0d0a258a4dfc32707e9) (ReplayFast.packedGroup 6 0x15cc18887fb0b5210fc045895512ea24ac4b78693189e31644b6854d021a0524066816709e213dc0d5879117c216bc2eb85e912f21d6c40f4c59989e0d7c5c48c5906e1326e4b487fb129a16a41dd8c4108193266495835f190e25cc12a83890512063c64bc31b065e32361ec8895912a020a431c8e310c5316662c880498ef2cbc4b94b11896a0cbc3b349a5929a1fec2d483bb18820d2c206494d878e253458883450ae62a744d24b11878e25343fd85a907761fec6208573153a10441d889a597020f1c643895512de31a41af8385189e31ec1248b2f12e125363fd85a907763104043834b00b201ac05984930b4a159c0bb80e701d200344a680cd0ff616a4401853719062574499835f13f6083c11282e1134628441038b2f134925361d8823115362abc17086a3142d1d262b9894d0e9231dc58887fb0b520eec1a68c8c992b079402d83b7080d2c462b9894d0e9231dc588803719160f1c64a8a9d1702255447c896f12f20d7c1c2838701ba2f0c3f2882113f613dc0e382f703ee00745d44c958ae625343a48c7716221fec2d483bb069a079402d8c93876e104263bcc8b127e23d406e89fb041e13c427b879108261ff436c862f12961a943244b11929a1d243fd85a90ae60d341dd8c771622323664683b70811324636c82ea991f037447c4c8d8d563226645857311f2255406e89fb09e213dc107879108261ff436c862f0c9225c2401c573019a05c45d184f1041e1e4440182ea96230d3464483c7153a2e043ac843f1622321c34f84370fba25544bc835f070a1f9441082490e4a19aa644c6ab191131de1a681e518ed32261e38a9d19122e063e18b80991714dc29f8900991323e44aa80dd06be0e144fd8249041e0aaa3a4c7491281302e112894a8e932534605805900ba1d243fd8c410b520d3461ec3bb08192c46641895512f231ec4b6835f0fca207c26c87fd0f361afc5884c0b9282253460587fb0b5231041a68c77077610343a4c1210ff60f1c3a48c870d3e30f2643c955125625cc642c35f1421320e29b8525132d32064b78955189e25c263fc4a5085a11b263ec7c70f92256a3a4ca9d0ff61d246348c7b92de25e463cc5b512d931de2658a1a981715cc1a986ab07620ac41078c0a929b253459a4c738e2e1e02634c3c717da25e22d5c0b3093e01ac2d54c29878e1032588c4d918b61e6c278848b0c52039437d8421113e236a4a6c57318e62c44634894d183e251c2928c2917ae243a639cc7306be0dcc263834d18da038c63aca31122531ce263834d18da15cc5188c691222307c638c95b188b14945eb4c29898e1664518873f188a0d5c6144c45988a1e0433786ab0d4a1b64493894b044a2b92637c1ad081931b639f87050f0131ae07189fc983f152460f4c698bee07c450a8a9d0e8a20ea633c3b1082131961af8a0a98c703745c44c61806e11c262fc20f1755317621b851298b7136429284ee98b3035407282131832315e002848b109e108444c88a098ab1b9c4024c53834a032a627c53706be313a628c7910ff9313e4028c190c5e0dc2626c79509d618d2625c1090a2d2f9e1248be698931b642b988048c8708e430d8642966b15cc560cc0712f1259e1d183a102162a5a485c10f02951d263e087c30f8e1f244db890b1342259c34f8c410a9a30f421b810f0e920eb459a851b00b209c45604c4784ce0e82622c7830f0a310e24e86c508fd31060f081ef0b5130fe01780ec987b15343ee843718761694610c5650ac6144a5d7c26b165e240a4dbc7c3136d1d262a787dd086e2c2461d8471175e11fc2fa84c90e92308428d4c3b892e124c2344c398f72145a61bc3df07ba022a60fc7d90b96182424984c913ba307a61ac41308d130ce1e38a1096231a7c5884c2b8456087449a4b118e8230ac5884c31943a24aa617c35f12a930ae26685f518552b16071837906e608745624c2d843a263e5d58954926f263c34b867f126d263e4c7892e98572a7441d4c2995e62a742e7883a984f08745d54a5d86a22972367c7db107620dc3d986cf074209ac3a84c2587ce0fa40454c23821e053a610c10d0115307e54e8836983b136421785049837015c059483b90761e9c41c4c158f3a20ca5e4c573182a085c1148801100a2ff437c80d5179130664008c178f2213ba324c6490f42190a60ac5731815304e26c8504982312bc3b44c0f84d21d343324c0d84760032605cac306e116b65618a1c8b5316b423c85a8963b015458e4c098f1a0dca603c7e51001301630d8bde980715cc5d04c0186a6103a5ffc0dd17412ff6561837297f7186c30e8756857f1b4415f4bf98f7a08ec3204bf78a762daa5fac79d0f4209a43a1866497e70d545f8c05b055d2fbe26f85b10a012fb63f2882297d701ac0ef818097d323ac41f8004913f23a444f4be7878e0e125f2c05d055d2f8e20984ee97c3160c3b484af09062bba42bc8e910ad2f7e3eb87410cc52f763d3879d0e26202a535c3ab14d52f6e28c851b09c6176a5ecc34508112f5e0718ba197420dca5eac58b100122d645a847697a70894344828a97a31b644024bcf84920ea25e6c35f07112f2e258844c94c70e941d1830914c5116e3ce87a30a2e116c28e4bc98fd21f9c4f84bc78d4e26c25e2c0d702692f0e06e8134978303bc0974bbf8f4e0e825dec0e91777039c0064bb989b2)) (q (ReplayFast.packedGroup 6 0x26963a2878082cf059c4d289d912d12ade087851493b327641a6834506760d2c61b8c99075a23e406e853f12ea167c0b1808b19021f6c4ee8ab699330eec0f489d9164b0d2c61b840a93b32c944ec4c818ae625e44958c750d6e3202592c3bb0b3215cc61b806b193223e429f80dd1746083c1758b2505c132661dd81e9192b0eb42084c4180ba0542549c05d021e2a4a565c7b50f621b5a4d2c16712d226941a5833b0ae6022c61b81d50776326420549a592d20eec3fd81670ae62b2c4d28c99080e310464a4c99875a325664888f898b32ec43c887fd0dda1b7462c4acb8a3e14dc6418c8b1912043c56583ad080e053c02c8c36934b269461b4ba581ba2e8a58ac2251359200e388864882cf2f240b389408b53136c3cd420984121eea0b3cc95162a16a40b3857310062cd44f04aa78d4e324a401c5731006324447e48038776058c2b9853b11f231d406e86b7174613c427b820f09ae1e4426c8415082e1ff44b68c5912e21b64495861d068a2e9440182e305d61e9415c82bb00d605a40388aa6992b2c542b98c9111f52c5658a8954990f038c5fe4b1582ce2c5459ac53b12d52c560b3896b0ae61f244b485a902ce27842cf8b1506220d341a2833b069625d40458691180e25e44ee8a9d0b9e20dc41d87d90fae1c944b68c990ece111c62d4b158ae61f244f083bb0b3e2f5c63a835f0ff6310420883b1166a27744ec83c7070a321c12487d70c421d1c4198b150cd931665d184f10446084c627c4dd09b627c25c6cc4d09dd16a65e485a9128116ae2168b328b5331643fd85a912d20eec0b38c890ae632541a6834506760d2c04581d50b56326c1db840a8b573254188857302ce32244b58969069a25d4348896f095e1d9c39287690db217a42d787fb0b520d2c19d808b03aa0d144aa8c4f12e20eec09085ab193a04340d5856702ae169458b847b092e2e3432482c50d66187c3ee86470f3e20f45604c9d8b5e20ec63d4c958ae6059c644896f12aa313c4b887fb0b5225a41dd8c9511f203745d184f109ee083c3c884130ffa1b64175864900d605ac65083b7080e0f1c64e8699190d328647c80dd09ee104c5d1820f09e21e443fe86d90c921a9c64d840c992b1fec2d48969077604846208ca10b561032455c83d0e4a1d823a4c749010516ae2b98167191225ac495896f12aa313c4b8835f12d21fec2d48163078e269454e8c87070e0e144bc8c690c36064412487e50b66208463d87fd0e4a1ae43ee8c950cca10b434c8975170a1bb45998477008622ac2d581cc99431fec62085a9193f0eec6334c958c361f743364c898a7614dc4c54aeb849a07f2553c00d0116044c0654a47810607343a4c85d0b5723ac439451b8fba28f2201c711047219220b3cbc90ae610fc4b4874902ce100c28d85ab129e23d429f80dd148e28c435b8ba309e213dc3c884db003a1ff43738aea8a371e343e4851b13ce07a448845ab8ae616ac523853f11ee0d7c6444a4797ae291c4788921121a03745d184f10446084c3c884dd09b600143fe884f0dba1bb45534c898a7e279c4784a4797ae23c449080dd174613c427b820f0f22104c3fe86d90dce322448e45ab8ae616ac64888f68b5716ac1a283b70ae60d2c1dd81e9148e102a640c7e5174613c427b87fd003a084c26e84db0dda27c2523c35f078e32042a48a46992303745fe45ab877607a42d58c92983f021c04283ee8b570eec0f485990ae61fec2d58c1f19022762644c6a90c9132061e38a9d190214fc47c4c8186be0e1c07788f912ea25e406e8b9d0fca13c44b6882109ae29f43968972983f0d7c2a4840d078e291e47c8839973a25b2152c2a508d516ae264805b0b55100e4a087fb1882100c28dcc7d183e2e02201c7fb188215cc64087490a360d141a5833b0622058c201854f0ff631042b98c7512ea24ac349808b180e25e43fb85cf0c1220e425287250ecd119e08685cd0a29100e2a787fb18820f1c201808b153a25540d481a50c12291c22b846706be31d46438979070a18843f2882104921c94333451b8ff631042b9851b190327842928b35183e25b24f0cbd71225146e4f089d88a2b14543d5851a93c31fec4f08a9d1669315e124838497c31f7421b851a95df03bc0a549e18a9e310426480590b56158c3044167979225a43a4843f0ae6059c64589e1127e253c47a80dd13f613c427b879109b600743fe862f0dba2bae3768aeb08ed2786645857313c21e2c3e488f71533037427849e18ff616a464e8c9517c207544f087fb0b522f840b581ad087e15cc64587fb0b520eec47c897512aa25bc62780dd15322e8c255820f19222bba5f0c573191610fc6408311068a23e44ba895512de24ac06e8693174613c427b801d042613746278c5717c1320664e85730ff616a41dd8407076e32243548c80992b1fec2d483bb191607941a5806b192a200c0bb80b30ace124c2d24c9d991615cc4d28c9b878e23e44ba895512de2a7406e835f070a0e1c4bc8ba309ee1f94410801d03ee1ff43ad87311532071c5d449a58ff616a41dd808703ca0d2c035880302ee159c2d2847b093a28220b3cbc902ce25024a6c0370291059e3fd896918822f243a4894d134a326c1a2833b02ce31663e4895482cf0c4421f857312de14dc0b3803712aa25d44958bd30d260a2462c89710492095463b896c82cf) (ReplayFast.packedGroup 6 0x28e45a84d19849203bc1d44c0b843a302a68bc21d06f134562dc81049a270f3c1e8884c9a23183c33b86329a1f12e442088b69a1b1b143a84d0b839206ec48d4d09933208844a34d0781aa341607289f09a070c043a84d01882e18d267fc5750b0222d267ec729116533ee30d87690ece1b64392863f0cc6104c67cc42d08911af63e686bc91ab1f2c46a4cf7909a22942194cf58fa6095433b860f0ca933ce347841716d533c61de8ccc99df0ef4676c715102133ae2d985b9148533a601f81c70269339e0228695051533964a78ce38e2611fa670c32f0515337e26e84f099bb204466dc71f19b31c2c23f4b738dd62dca66bc08311ca1cda66ac4ab1485334e28b84e308fd33462d7842d0a29333e18f83f4999b203c40887f30fea1c7c23f4ccb808a150c5994cc9919616fa663c24d04220a1a662ca210869330e3228641093210a20cfc7d70e8e198a062c19f018a047a660c4cd0c152ec618e86dd14852e16124838901de052414b814a95731f945f683f707ea20040c4855b0b7e0264467c867119d23be3a386210dad23b61a283b1080d14ce476853311f923b6297854711fd23ae2a2854111f923a602c84cb0165238e1b08363108d013602680b291b3184c3cd48d1926a1b9c49c466b900a1ffc2bf85930fce2dfa333c6670f5219aa466cbe9108e21ec5bf86f3045d23062a08b8491331f545d848979132225a444c899111121e644c887890df226443748599132216223bc8cd08ed020e4668082800b2334002484991c62122441c8e9110521f6474887c90d723a443548a591d2229230cc8ed0c3122ce4768ab8908723b4421489d91da2362432c8ed11812186476889c90bb23ac42e47ef91de1fba30cc8d10c3111de459847681072194041485d90ba020a426c861010500164268004909321240024c97865a325a4b3c3af12cd272e3ea89ca96c714d45b14cbd8a4a2e22501c67714052ec62938bb091a70ec44694bc38a7e2f0a4e6c7d3139928a61d88a2897e71aac5f94c0f8fae303a321c69d0c852b963398ae4952b1a9c54a4a5f8756297a4ebc68b13ad2fd63508bf4942f0c0c50b42bf860e0afa62cc4a50ecd007e00f8c58997713240454cb98e5a32ae3078652993f25cc33f896a992b2eb44004c9387c2103a634c5cb0c0931666288912987b0d7c5074bb58fba10dc3314bb189b203e42814b81886e2ed2431c863010522be2c18c5888cb16445eb401f88ca25a41dd8167003e2e042064895912a0dcc1bc88af13bf0d8c1b08223108d22562bd89de87af22541eb4b8187760f741ef8c3700d605f40c080c101d60584004802f08fa2e02560c0dd18112a9e07c8388910f1ea43ce864688cb255400f89690776324c560801f12d2059c2328c3d12d1210e421800488cb0eec2328a9d07ca0f8c035817d030203040b080eb08fa002411b8b8088cb0f1c1dd87fb110e32ec03a806b06be1f241c2897904922fb42d786050c0e134c2318465143e0aaa443c8870a3e14ec29f860b098e23f2443c35f0f920e141c389790fca20845f685af0c0a181c263855509f21c943e4835f110e177c47c896b01ba03cc4fd8cab09ee2bdc20b86d912e22a9c3be4ac192d20eec206816712d2007c56083bb153a0f941f1806b02fa060406680c112de32dc0b080eb041e11f40048b81858a0b82557c04d054d277e2c68476803f25a41dd8c95003d2356396882091a7015c557401f92d20eec00f840c915b0954143488787aa0e1c0c88bec90bf1a3434989ac909f0aec17148458b5e20f2032c5830ff9007e4b48167197a2ec454e8c9f003e01945c083c7024225544bc892b12ea0d7c3f28385070e28446348821049a16bc0c88729108a27ec07280d5110e0014313884f1086226447688d510d218644ef8102908b0eec10782e3060a022c0d08cb902f5019654f8b81078e25544bc892b12d60d7c3f2853b0d2e0e1c5088c69104225cc2d787250c0a181c3be854b094a1a644b6897109fe105c224401f8bbe327c5d88a9d17020f1c1dd87fb0db225544bc892b06be1f946608cbb12ea01943498af70af616341c28387142231a44108251049a06443948477115e22b447488ed108a234c42f88c7010616fc19784d901fa1da43cd8005012e1864072841f0446007a660c6d90e222a7c495897112d608943468cbf882e18da65ec16712d22ec454e8ac192de160c560488792f225d44b886e70d0a2bdc276863690a311dc4288886997705f40c08cbb034203041f78161060a11e423e82e1162e1c8265dc17d05ce068418283ee97630eec043808500d62fac0be80cd01ce058423e856d14122ec44b78cb9882204fc3024bb18db2160c29b8bb0996f160c29b8ba294cb02b45324cb58526051a659c61f041932c63d78664995f1e5c3194cad822a0e8a41fc005045e20fc475887a94ef29dc1d44c878c661e5c1ba4c518b22321a5d8cc51176132ae17b81f70af616342df88c9118e23a44768845110622b4002847704461ccc12f4ca98b06301a653c34f067a022a652c2bb0419328e2d78822990311dc39b88ad11da237a5e4c54f098e180a446c4ed13f521de44688e310ed059e5e489410ae6059c6404ca18a4a14fc47f4c9d8fc2045c1d14c9b8f6620da64cc3a104ce28525d2c53f1749320664389128d9f1b3c41b82670f660e824ecc10701d9))) (q (q (ReplayFast.packedGroup 6 0x15dc726c7e91001392e40087ff091a39262bb8b7e959b1a3c1128417159a284a723c32b1c8b072c1fd4e43835a051a720c5b70b62290a71fc0d706f138f65ca884d1086238c06783729c7732bc1b84c9b8332067464d4e159c2a18c271cc6e116fd38de2b984f09c6b089431b4e338d1208941424e318b761f34396881e9c3719f470d4e2d8dba38b2717c31d1762290c716c7e70ffd38ae39887291485277e1bc89df06e538a635b89f09c4f008c01782ac9c4b08dc03882eb05c21b2c1624e238492195a710c4150891387e58b89409c3b19ec70dc72f0ecd386605b81009c2f19ec217844c997319c465c4e158f1e1ff2709c7b50f522dda64dcc9b074538461b487df04de0ea2707c4af0bdd383624b842a9c1717943b34e0991aa1e3c3284e078a2a14645ed87b903523272702c42f0cad37a66f4863e9bf31fac6fc4e03915222944338d130e622092700c22512e137fe26c85009bfb2b3c1c24dfb879e0c741fc4d2d8db634b26fcc7ed148537de01b844c9b8718d401b8dc29beb238c1ba4df38f2a19426f8c6210f7537be3f6881e99ab12d466a452d81f214b45ce87990a0537b63c2877b06021d5a688c2251a2137ae21685069a0f15d42c08d069bd300cc2144de7885e19426f2c4211bc727a44504de1895e1a543b34ddf8f2236d26eec3510821339e1918ce69bb71c344068aa30f5e18fa6ecc7071afd375e30d86689bab2d446ae4a8d8d4e2a326e9c3cb1ba306dc1fb4dcf87120e14424818f1b9b21b40814dcb86120c2c41a4dc99086228c2184dc7845a0dd26e2c7cf1b892be61aa8af8993332642074dc586be0f341c34dc3882611aa6e0c8a516fd36fe26384729977181430585cf197536f63c988209b770eb461b83a1074609c45824db986ca0d9c4214c73869e1314639474b8e9620d26dbc255051136d63e685b5103d280637a8a009b670c2c1394db1882e1a3c6d7c6310f2a13ba65bc57b10012f7e4a483bb12352e2608a84e514f929162938b8891771afc3cd48958ed21d8c25a84ab14890a0622c88bb0cde1a3434b86810d2623e44b8896b12e625d406e8bdf12f222546c2837906e6088c14088e31a260fd25efc61b17be36bc21b896f12da160c65b8c5b0b5a083c2098803900625026d7c4c70e8235e43bd85c71b5b1c3c6d5c70108fd36a62c18c909b4f1e8c31f4da5884611fa6d1c591180d22ee22c88f9117622564b480dd141e091c5fe8793043a1ffc4a08895003e1b741a689749b4313742794d9f830a06442f54d9d8c2218c25b0cb41030a2d826cdc7950ca9366639f87f71065365e5bf8613108d357e1a6801e9177037429f83791abe283c5fe820f0446084c11287930f320d8c1af88e30b0615ec2c6884317d225c43ff8b5511762dfc434889b0db2104c21086dd0c9201145a08b6112ea12ec34c8185089a25cc21781049b2b0e041444d9386320f3c1fa4d9180e206026c7c69f1b1b1f7c311826f0cc9362e17c8a42844f107c1138b6a91bb084c421488f911e0cda23bc6fb08ee23726c4c0990269361e26d84ee9b0b0cac0e283fa9b071ca44104ab587c22ad26b7c58d0dda1ff26b3c125050d34be3098d669a3b186c34d864088b311644954abb8fba2aea458c7270ca1123e01c88b08423084412682848597071442642c98d4a10a2033c2cb0592123c0334ccd851607dc1444c8784c20a2222cc45912ed128e03a84a29473083c14540f19a4634bc37488b281a314fc06880f1025d205637486db0c5e22d44f484dd01a213ca403c0d706e5116647c853f190e1ebc3cf87a70fe21fcc3fa8b5108fe1f0c22c88070a7e03741b982470f32083c1128b5512e2104c32344599022333440a86d90e261c644a0897512e20c8c110869314721d8c67382850c6625cc392896b04921e5468e866d085a10dc22c896d0c1631ec2804c87990e25d46ae8d6b9ac625c26aec7bd0e1a202a643c53f0d26321c06e8d6b06e6091c4b48799041e089410e8d5d16aa25c44a0896f08261ef46b78b3f0c8d321e408880f0db21ef44b880dd1ade302c6434d7d9afe35f26c0c4c10c0d06e601f81b9026935fe38c847e9afb338c4d64d4f8e2a353a6bdc7c715ad35e626386069aef253c386894a9aeb03bc1d14d7386460cb44a14d7187aa0f4c5ca4d6f8db21c6c4b88d6d844a321a6b5c3bd048e08744a04d6991c62dfa6b3c2150c6535960c7812e9ac703746b0c22506f12f3e1e38bce9abf00fc0e281349abb07246adc32d07f535660e085f099fb1da467e84b51729355e19683f4918b35144624015850a00541444d55808a0a1a6a9c5750bd53546242848309ed353e38d89ac9a9b0cb41fc4d4b8842292a6a4c48b09ed351e25585810bd13516278848909e5231642588c50b2922fe69b885d10c622fc46585bf09b2292c27884890b29350e00e8d419086220269fcd370b7d34f638d8d3b8f7a204a69cc1b3032204ba69bc4db0ab613c269ac5b50209158626d85750b661582699c85d172a226c42184dd09e213cc24484209a63061c0c4882283a31d240e84cfd8ed21d8c2558cfc9a5f348c31b841d116534b63748b7e9a570ef45924d298e5a1f2c40f4d27818203aa692c4a50bdd348e36d86110c65348626d857509e1347e211869b0c7d347631982850c1a09243324d1b836a04ba592cb25082128e6408880f0db2) (ReplayFast.packedGroup 6 0x1f6473b4b778fc22dda5c3c61b170d2a363de8a8c8ac31fb42b04d1f8c36347a6bdc5251af5339666d8ce497071f845c14e978fc23cea747c69f1d1d35de3868e969a9f353c6bb48ef8fee23ba0cfc621033d3d6e3d387a9060a0c3436b4dbf8a9e36fa458c4db09ba27a44584f59840e09d2458c8a9116a10c4458467d8cfa0cb41424f578ae613ba7aac60f0cea3402661c79d0f52330a7a9c0e306ed3d46385880c9e9f12bc2244f4d823e053a20dc41b045a18d27a5c1a90ad2176a7a4c67b085e37ce6f985049e8f1ea43ce864080ab1aa421380551e1a19227a2c26b0fbe375a78ac3511ded2abe38d82ea94bf08dc5574a558d461f7c135843714aa19a41a8833f14bd295613586a31e2a295258ec6a916393c563db87a904d61a8c78a4dd78d3a375a7a1c70710193d062098448941b18343ca8a0d0c893b2610d8ec8872f1ee41cb851c94bf1edc64e402594be099c19f8f41004a0aa27a0c08700c2297a64ecc37193a022a79fcee300c20ab279ec3bf0b4620425ecc3bd17b13cee27281150a393ce625881cb0be13cde25885ee973719d43078b9a9e6b12c42274f338b6a1af43c885009e630e940d283a09e5f00c42144f2d8fca207a795c7851dfe1e0a794c0ef18253c9e1e089429e4b1bac11586709e470dac08d4f2192320eec4a34f1f84ce0f9c1d04f1d8552009415746cd8d9a1eea78dc2370561366e6cd850480ab0154213846c9e33085c4234f178dde2b7278ac3a1055e016c61b4f138f960f3c39a88209e230154787c23b05613c3624a84d49e171f9446a4f0981b2164427848b7916e12e2783c49908553c161f1874510693c0e3e78d71172a16e441146718c1e19c43194f018f9632e277dc36b186e3bec0454eff8d8a1d5a77ec60f0ce2194a77dc11107453be602e82b09def016c1584ef58f7a1c34551880d0f5e191a76ec1c91db93bce2e387f9106d3bc6310873d0cd93bbe1b4826f07493bb6031814e8047052c011814e9dd7002413a4ee9804e10aa773c59114893b961b4800c8487001c00582429dc70aa405482ac9dc31f945ea4b8386d62e0a76fc23b04660032343c6870ecd29a64d88b6d13290e7e534839e95fb1f0c57e4edd808a150c09a4edb860a0c241064a418e36290276cc93f043a24a2427c705109d3b5e5d687fc9dab1f9c37087fe9da71bd4768c22b1c753b3e37a8ecd84561a1471d4ecb89e61e543184ec98c5e205426d84f29d8f238c1b84ec38ae617c2758c4af0bd1365e3088d9693b327644b785851d610e9e1d88351067e30dc045810b074d3ac64ec896f1d5b14dc5eb4e398b16035c5fe4b5b8fae2d6a4ecc9d912ee19ae750821b045a38e41b980d3108e19ac37986e116fe39362bf8e4c9c731e4c56188e31c713a861bc837101a6037c3c983611586211c71cc7ff0afe164c71c4e2984561bd464cc37115931e4c3ff49d993b223e429f8c9893b327644b48ea115922504678c22b1d6d2b261d883bd068a2b2264cc9d912d23a8406b83790456086c1168941068a38a467887a50f3a0dcc1af89550756326469583dd142938a62b9859d0b2e13c427b847f09ba136c20e8e289d5715cc4084ea1997624aa2bcc5790b6617a26ddc7df1b752fde20b8bf69977038c6b04bc18dd625025adc74d07c620d24ecc9d912e63b144b7867301c63aac21f8ea106f20dcc1078225043608b41ae835f06c6238c4958eb112aa210c1e3885516b62f5c2b98bc111f206ec09a83fb012a012a5e0c3c700ba153c1d78ec31a2625e43ed8967010e07b465d4b5b8a4a14fc4b688f90fc22d6a4ecc0e313b2358449549d981c6276447c81bb0a7e0dcc1ae835f07ee25541e3826b0fbe2f041d44c0981c630224ecceab00ba1a8c07181631d8a25bc2a7837306ba0d7c7568955075e09ac3ef83a51c4e2762762c5370b0a2f5a543c3af150d04b601b812c9d633ac41fa4ec3837e0fec188833105621aac4ba4ec1812a2c8275fc3af0216053a75ec3af13a93aee0a8819902993ab61af8ead12aa0ebc13582af14ca054275cc2ef0be217ac04e819310993ade07183789d6b220c4264eb3882e14ec5684eb18f8a0fdc0d781bf1d5e213442388e31d3d3abe17882ed0ca53aae755896a9d5b0d741af895504d61f7c1d783a09d5714ec071841715a13aa629d84f29d4f1f043e387c90f8625b44aa89790a9609ac1d7810f0b963a961d287b914ad2a063eb8a809d471e5c5054ea18f2e279a74cc21b045a238c74c4e9f81a60dca74ec3710f2e18d274dc21b108d3a661b980d310853a5e34c8e929d2b038c5dc4e938c363a463de863e9d0f07947434e8f8e7a18845da4e8d8e7a18843324e8b8b3639e2744cb2f12d93a1e0ea808a9d0b1c4411c864305d63a0e016849b0851376e3de8dda9d031ef44074e7f81ae04ba73ec095012e1da273dc1e118cd39e62d1847e99370f843ed840b0812326c5784c058d32301273bc5cb106539d63a087d7106606a441a4e73812e024c2f74e719b361402737c35f100d39b61a4877c9cd707dc1b84e698fce1b943ff4e67835a103a732c35f1739398e10d837097630cc43768bb09cc310bc2834e5f918e170272ec1c70265396e128824d13fd39661c4865501de10b428c45318fa603e4298842f0712395e3cc85049b2b36540994e5584aa394e1e687cf14d9394639689749c9f)) (q (ReplayFast.packedGroup 6 0x189c3e487c50f161e3429b8fd706e6038c1b88a1d041e400c5c386471242253c20983c11eae34f2836d06d20593f5e19686931ab60dcc0d681b7039603340a480371aae33347eb509d83be0522833c7c712fa265c8339073133d419e84987c7213a419c4ce509d8f7a1f1c31387c90f861e346ad81b70396355c1b88a1d1642083c7ff82f91a3a416c4c4509b8efe4266252844881631c34058509786e6356c6ab88dd01c6061c4518875086a073c04d80430899425656088f894c30eb4840827114c1424e3e18978a0932d4430d86990f7a41241b4826f0f7614243345059875e09ac82c9092a093186c3868d770f7a2d445c3803320920032849cab1074942461d7826b073d423e13583a6a11b1a6c21b842308dd414e3fc9052a1173dac20a8b7ea113103c41b80a9210f175c045508586ae1e12841c26b074e0aba840c1eb03b2022a82ac22520a939b63508e6ca0ff1fe42e888328163186c34c8d77176a1dec3be8a8901621342547c7bd04722a3a83ec8010af6419283dc14b02a2043402b808aa0f3263474d884ca0ef0f2418e83f4a0eb077c0454cd9921a336449350738f0e284a415c7b30f620e8c4158516a0e32be44ea506f8e9a2b7a836c7f10e821a64386902720d71dec834c0b10ef9419e602870d1aee10e42289030a0cb1e1c7168d6f16fd418e1378668a0c330944b34a9184c62a42034c23b00d200d20f9c08703e5417e1e387250b5e20ea4e8c53513a123763c6837306e2006406a88dca0bb0164045505b865a3782800c95f12ca40044b1505980a20ebc135839f074a3c747138a65028d2c7634e8b1ca0af0144011814d14ca00bc1534bcf87ea2f3c14150558f12105c3478634a0a7174441b5051875609ac5c18a550d3a3cfc76f80251dc61e9464e504f8fe220ca658c7410d4232c256fc66d15be1992658ccb11ced4126558904899371fc464d4cd181de3342826c7070c8d266e3e287c7133540463c3878d06e240443ff4f1d84d63c74558504ba09626b43458990a0971a44342898ca09313943dd5047a03e0ea281bc7f7206d41162718570a087152430450398f7a167481c4ce7843a339a820c6970d1a263281fc78d205140f63a08a70a0771e341b850398e322a0a81bc74714e140d63a08e7698bb152462e50338872266c602899c9faf0a2417a8fd6a0631d0434f877aa05f0f0469e502d8d2e1a4c4c8502b8e2612f43bd502994162662813cc25106e20d42eb90258e8a022a64dcc9b14e1408e4c98a51128933662cd8cd8a04315cc0bc501f878e0fda808c20f20214076077901b849240661e3839ea02f1d04332453d8a7a3ff280ac3c114a1302e6158c0b124d404e2f8855b0b85404636c86409f2b1b647ca500f9d720fda36ac6d5041927463c5858313a1159e0bb81810ace0582806c6e70c6512fe56c8516809f013c21284bf08e52dbe06e8b6e9e7f1a7430d8edf163a3cfa805c0ab01620aba2b5c56b0f7540261c7840c86df1e341b750078ae6204a802c0a700bd400e6a789510e2226e2800c787163d3ffe4cc871b128d12162f584850bdd3ff620b8b549ff70cc41fc4ff9812e1d9a7fbc1cb1feb0cc41fd4d59896a35627f9c24901de0e7a7f8c9e911513fbe0f088ec9fdb0d1400f4ee781ba3b9a7f5c3ab073d3fa621785009fcf07dc4ff4f6d8dda3db27f2c6ed10093f8e376859310090846108876905162fa425784b510a601227f0c57318893f7e0778d7a9fbb21bc67f402182ee00840314fdb8b6a2b5a7ecc1bd0bd53e4e7c983789faf3ad41304fd581aa0dca7e9c7911a513f467b58b7e9f9f081c1394fcd837a2f127e5c0ef0a0d3f262bd8a429f8f08941454fc5820e0e927e1c78f0ca52d9e3f08b669f83012442b884c9f7f344c722c3251c893ef607283789cc7238c73188469f77105c60c4fb989fa19527dbc21d05093ed617682869f671e744064fb1844a2cb27d7c225050d3eb605b83889f570c945214fa984562b927d3c36701e60e227d2c57315313e8e2c188049f430394471438b878e355a1c1c38b0f1a0e0a7cfc7970f120e127cec0d510853e6e1e383f485cf0b9c17086d9041e18ca58acb1512713e66384871d08fd3e5e406849d101d3e563c387fe9797010c5e54a118d06095421787d50a5e284432a86570f2a20742804f9381be238a7c8c3c10e361fd44094ec981ba371c76483749f1f210c7c6c88104c13e2e2d08b51101d3e263d98f049f0f2bcc2044f858f0612543be4f838452238a7c0c68b082e14ec7654f7f8b062ff27bec22b06f13dee38188109ef3208c17c881e9eef020c47242c98c8e190424b82c89eeb1c043204f73853e1df27b8c1a102c13dbe381847e9897172c2728c4a940319dc5004f6d8b0e20127b5c2230426211a7b4c85911513d9e1d683a29ecb172c2a586048e931d240e74f6386be1f4c12a83889b97372c1d44f618e2e1c1423f4da78f6a369a7afc6850ecd3d761d88057028d3cce0208f329d0b0d247424ae98fc22ba2717c3311c5d3cee1af8b529e67150c5e54e318f9a3cca4e4c7d5139114b63ea852c9c4b14d46a34df38fa237ca02ac23b00a929561d58a549c3700247124b378fda38c258ecb1d166d2ba62a68ae8804b0eac0124cb78636386a5bdc7e9196d297e1a38a5e872f1eb41cb46758cea2dea788c6a91e213c7e3ed8f1e9cef) (q (ReplayFast.packedGroup 6 0x24d2027d09506de424c3e387c515821f0446e810f009e0fa445583af04d62e0c1d287b70f720da4574898b13de265c4bf800d12f6260429b800f00a2105c6129071011a260c257838a932f09ac1d7909307ce0fa41e38997001a0144838897493df19bc80b904a932f26fc4a0808b14be00324c5c7a50f6e09ac58e8ab091570dbc495404fa12a2374087836f21261f1c3e28ac10f124244540892d127224cc02789350d0a22ac497854112a312bc20d89479fee105c1c548ab821e3844848836f21261f042a68ae917122f843dc800d0b5e175c1d4853700a609c40458c89147e2432027c36f21262a04087909112721fc43e387c515821e343e0861b0f7a14dc027892f0d2212bc1b980e51fee0dc41c5820f082613b432385e90db216bc455404f8a9a013a46ec7c712d920ae37589f28717112422784351ed2011a1b7c82b06de0e2c84988dd07e21f245608c7d11ee25942a581ef02ce31a2415c36f0716424c46e87c715821f041f08947075a25440878ab30a9620aa4a8c38b21260f8456087c711ba0dbc4a383ad03de102c3c689e7143a3c824a3c3e107e209e447f89090b9620ec3a68a1502ce0a02480c59708fd23761b787c911ba23ee7ab895c91bb23741b7838b21261f041f083ad11f6043c7b3839f14c21ecc3dc8249207a2ba481687870f1a0dcc06680e3028e287401b82890622101c5ef8a1312a20eec49148fb8f8e0dbc4cf9073132d2376560836f11732424839890081631ef405844bb806219121b7c7c90f1a30241b784bb1416424c3f8838b04f21f243c683711db216ae1de8a508977424c1c587f116b61e343e083e1021e0eb4840908913dd0dbe1c58ac10f1a0dbc1de8a1d11e911461d68c9a86df3024849838b0fe22d6c3e48ac10f8223dc1f09037106e414c2eb847f1f2e1ef4481808b06de033407188f11d0e168c03681808717424c3e387c515821e1c3c684510a3e16ac45c85df0a96152447d88fd0d2e0e2c25d890887171fc481a8ab30716241a45cc8b912fe2374839898491bb22e42d58451158223ec2a6897b11ba41544c048dd917216ac2288ac111f615344bd851f0d2e25fc3e387c50f1a186c3de8f2706e2287446e909b041e250c45184af0e3610d47a086469173251c2d584510a3e1f1c3e287870f1a42542a68a311352262c34b84bb86e603541b888dd0ffe20047b588a3117212342bd84ed20ca10d42248ad5097528c64a38fd693ef356c6ab8ff720b638b40db8d8a928f427c3e4894717c625724a3c7bd0c36189c84987f10ff616ac228851f0f161e343e089470a9a41b41b98371143a083c4fb90030c8e2e1c209894f09de038c2b9902f124127de3c683710426088c1078a1d06e61ef43e387c51582356c6ab818701c603544fb89491316237438d88a310ea191c21a81cf08262b524fbc32d0f7a3fdc51884af20b635cc4fb4a3197d2210c4298b9500920bd414449f78c8e0be42098cc50891251e3de845115821e341b88a1d041e23d438d8d1d0aad16ae228851f21261f1c3e28ac10f1a25f447f85ab0bbe153c4c4869720aa266484b90328b571f1c3c690672051114684987c90f8e1e343e090950b5611444be89570b96312c0878a570a2a1ee43d884e3128e29dc51583e9184a05844fb898502ce279c1b98603122a0334052817893ef172c8278747207d11462d590950f921e344fb8a311416424c22885cb04f2043c52b87b1206a40ec7c68b1494631f043e49093212a27dc2d5845104f21f1c3e287870f1a28c41d9896520763b6411182131556256434b89e70a7624441b981e3019a03540a889e9100200dc45484ed086a112a555c43715562c247cc4aab8b9610dc34d8b090a26067c6d28da694631f0484984510b96043c52b85150f721ec481a8a77078e355c4ba49478e9a0f9c41e44518f8e1e344cf90290f8e1e1c3c689e71232424c3e2903b041e08741118213128e1144819837301aa211c83e445198fa2aac5188c7d15561a6c30d81e30f823e5468e86490f46108c213847f0b8e180c228866904de1e7c2b8815b00192aae34d8747033e1c246c68649084e1154006810701ce2aaa4fbc5ab212a424c3e087f11812172c41987470e9a28ac4fb8f64a07f172c5158f650b3a334a604c7c7207e424c3f887c7207608744a38a510782302448c45ab8b56427e3c6909d9c020dc2644c0e92139282e505895e8b571e1c644897f0b56284c4c245aba0ce32244bf9093212a1f244ab804f12f61fc42d58f278f1a0dcc0718915143a3c9a2d5c7c912ae043c2d5909b93061a646ed45ab8a6e1ef434b878b095e35cc409857309e223042f480cd035a16bc0a48515006e16aa6b9c6d90e3635cc3b44c898f9232244ae8be31eaf41cc4b24be38a6e186c13c90930f921e2c3c687f10f7a0dcc071891106e2083c76c871b078234f4323857317c53226833861b212a424c3c3878d0f82043c7ab804f213e32244c589a91f1a1a5c4d383730e821a646029011085a1e8c50e88010ffe145c4a484ed0db2175c653909aa13f3d5c7ebd07312ed013e087843715d22e2434d8b2f17c2067c271827104de175c006808b009e11fa7abc10f21261fc43de8f571f1a269c3a080b09f1b1f243e2878d065a1a4c6ad8373035a03340a480371aae2374666828905ea3e327abc7bd21261fc43fd810f0c36) (ReplayFast.packedGroup 6 0x218c6a2886d1c3125464fb80bb10da21ac7df89f7104a0fdc39a81cb10c51e261fc84850bde0cac687456787a216d465e8d7b0bd638640e5886b1a25128638686a50c810b7e01087e10a9a10ec16f85670f4a1ecc3dc83690a3a1e244cb83c109420e7c13a80890bb6166c40744a1878206a42ed859b1a7a12822b3c9970fc20b7c1d2802107460c2413a820b0a9a10ec3c483ed12a206a428e87a30f62114216fc0210a9a10ec3f0813f02860b7c3dc836b06d214743c4899715b20f0458e817685bf265c2b38143027e147c010854d08761f844a88789163e0b7c3d087a30f7a14742d78ad902f61e1c2b9880905761b5c392881f0f22274a16fc7e1163e0b7c1d4820b08a12c7e3d887f3163d11463dd84e319b6203216fc6030fc20e3c58a845105be2d6c1f681a9034214743c387b519492d6e18282ff1db60b8c3da86c7163f147456c878685bf08d410282df0f76204c26b857313a5159e4cb813f0042153421d8603028604fc3f089510ace1e2458ec0710019159e58a85670752022413a4b158ace06840bb4b138b6a35ea583cfdb133d2ba64bb8941159b29ec4b84021804225a2039c9d912e100860108aab00e61542560c5b504d61f7c35e881f078e1c941d087b715bd2aae1d7826b0fbe01743518a87055e083c188837107ea0d745b24073875e09ac3ef810f170642441d28073078e29fe1ae83f706e606b40668a77828e01440064a7183823cda010c969004225ba530ca5707f60fdc1958d1294af06bc0df884c94633dac4e04a1586c63a7a505c0e5108d27ce06a848b1fa20dc2010c02112f2147c4fb854d087e192c1bd812113e624c42da89ef1af610cc53f80ba93ef0f446e840bb9c32040405d837293e7147c2a6843f0c96364c4fb83fb07ee0cac1e889f293ef06dc0e589f399ee25b44f7c5b51bfd27ae2da86bd1c62316c2f487eb0fda10cc2418dc093a33b14654892293833e4c1b840218042265e76289129157125c45545ad8ae6203a010c51f0042254445c893d132a26f456685ac92a30f044bc8789925614264158789128100862a8851f004224f44ca869711f626c428489bd0b5b284c2c18c19100a1f9c3f485ad082a27dc23b45098fbe2d443de9049137620342578d72804322e428480209057088c7de45098f7a1286499892a804315440878021027e039c074800d00e71f7c7774021917200840a18551021e1f7c039862306d209bc70883c708a21eec284866d0e4a20843c9892b12024272228c00b0fe61fd47b8878680e700840a18551021e1f7c039836b09ca1144065815b08fe168c25040738042050c2a887df125601cc4a3835d0ff6147c4998a1d1056408a039c0730019251e4808933a08242743cb896b12e2089468049018c361eec2718dd9101901ce3fa87f308fe168c039818091f7089420b863511ba33cc30886131a0d237620b8b8d16d1008601088b9995225da010c551021e00843d9892b12d6147c41548ab9aee1c342148033170d20ae407880d0ae6166c36c8db11bb225c2010c7df0cb60e941d1814704e20fb404281a10041196e09e865a8f8303a40064789843a0c7c6c983f507f60f440e58ec710991e1e745817a8d0f050c32dc1df14c5180e272811501962b6474b44bf86d6139408a84bf019511463f98df086df188c831419f97b614540d1819d02ed013e02787c512e5013e3e48ac10f82424c1b7804f08a231f447b89290c06067c4b146038a96172c3a086a1206a32c44f5883b0f620c24589808a833f1f2422887c1212631f456088f7009e172c3c68759033e400482783730e9a038c51589110b423d920cfc7c908a21f048498c7d158223dc1b78929033e2564348804f0a96172c3c3878d0c361a746078a2b0cb6259429d837320221e8c40085130ae613b421690990c05196e2e5904f20723d943a3890088a3013c84987c1115609ac22885cb212a043c1d7854b1d49114602787c7158223fc75388aa809f1f24228804f11f5114646e804f21262b043c387c108a209ac32d83e107560e7c1d0810f20a21ecc4848903207a2c7c483465b88a209ac46e804f0f82196c08783af21222e0c1d287b906d2262c574899712fe26144c089d112f5196e0278ac111711146027836f0f0e24ec50989328163112c56a8046809f1f2402787c1212631f456088f706de24a40cf89590cb6258c34887f10f1202c44ab8b5b076242041c583e5153a297402b8411077a0efc49f891108a220ac4af44518f920dbc4948ac111ee0ec43c6869d0562083c7a9438b9646421c41b40b1809e1f243e0909318fa0dbc494865b12c62b0447b819f12b225741c58451078e02c44af465b8fe21d043508e7515f23e1483f8f6f0ef9114634587890a82106c56087c70f8a12bc4a340b18fe2186c34e8a8f127e26fc4b1874101610e2e3e487c1212631f456088f706de24a40cf89590a821f1c3e2878915020e2c4b1895f138225420cfc54d086e01743518b81033e11c4248847f0ba22c1a1c5ca8112c6186c34e87bd151e24fc193838b12b2150434884af19f50e2e34e854d086e0174846819f20a611fa027d0930fe20dbc3e387c1212a013c1f0903d14e20eb42288b5b0e4a0ef4840840f0622423c1ad80a9126224cc49c810f1ece38441cf814f028e1edc3d2836b001a196c2a68031005e24bc32284af0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x846d2805900a60ea4124827504160e3422a845108a625c422bc60f0ce61952229c6490c8a3e642e9845a88a325dc1c78c0b0b510e3e3de8644871b192c6d2810f0fc22ddc5bc85150f46135c2718ad908ba16a4605838d127608944d7438d87821142106c0890fc2192c1e3838d071e06a428b85150f6a003422b820d0efe0aec3ab8cd300ea2c5416884528eff0d6416086d108a5187e010864b1b4a077c3f084bf17b5077e0bf80210c9636943f084bf021e05240d681d303be022c3bf800d156209b41d48edb0f6a187c28b85af0bb611e42158d2508e51dfe0d688b912561a045c88c39128225d403883c1194e1c54175417f8042192c6d287e1097e043c0bf803700a62f6c6e88457156200340ff83a9078e06a428b84e3041e32a449589770d02333c61c828b1282336c4ba8311046a1dfc4b887251725374608787e116ee14543dc800d1e9607fc1d44bdb80a6043c3f0802117b6417422b8ab1001a09b41d483c705fe0c34229cca9125625dc3408ccf187225044ba87150efd05fe3258da50fc212fc0878149035a074c0ef808b0fc232a422987e1006600ac23984a50bde17c42d785730a2e1ed43d184e31ba209044bb8161078205fa6e8c63f092a36ac78646fd8c96369408787e1085a2ddc7098bdb0a2a1ee43d184d709c6022404281d315b23d2c0a483a9006e014c124827503fe11746d885a98dfa1186495867712e1117632286410826108c7cc84ef00f2408201ac0210c9636943f084bf021e00d401b805308c211745bb8e1317b614543dc87a309c600340c185af1e960ea412481ff0b5219bc61c86550c1e25d435289708b5310fc218866f195216a437e8db19c0224aa37ec287125516a635286470b5237644dc45a99fee380a01ac0210c9636943f084bf021e05240d681d303be022c01a8453956200341369046806b1f845ed8453085a06b4337864b001e36c431386af0eb21bf401a8071181616a45c8892a8dfb1d64313800f041e090416385a98c1e32a45728651149a1ccc20e86fd11b6235c47188410fda16a26d8c7e117b6114c2168db1006a01c46e889351722252a6e8c66f0d4a374461cc72d0fc2194432b878f0492235440f83c70b5e30e41d44db192e2083c33786a5047a36c46e8c9391722253a6d8c72d0ca21e5c1b84da5821e1f8421d8b7717b614543dc8089010a074c7a5814907523bac0314d8d89c202dc2824d8b83ee1952010c02112f135ce11882a71ab70ce41a3808a9aaf26ec683cf2512a50fb613183af04620a9c19c83ec9a0315cc75841f3833607cc1f64cfb84ce0a9a010c02112dd01a61fb83f501320c543a44055884e01a402a8af91e2133ce421888104b9337628087910f2a208c80d8654804300844b44c89996200340738c88996301440748c898286051c0e9808a95d308a44234aa98e6636d23c4c78912e625dc4fb8add180e3cb405d848d0aee1ccc5544ac798f61e264b9896b1cc225b232dc3cf013a37e45638a428c072b3c1b9414380ae077c0a340218f1200844da87890c0615344e882ad0b6a3f7c0a142ad9952267a0a1ccb1028601742a683af0cb60ab40a381d303be2a5c1e3839b14ca329415742ad80ba0ebc5de826314ce0f1c65282ad152208c45744c7983a641d232dc3af14e6196a3c4c6030f1215340778c791af625b23c4c9970f12050c301805d0a9a0ebc010851f06f604844b9896d18f61364281895112820f045c4857309e217ac0668e428f13180c2a681430a3e32243c48cb186d20dac0a1805d075e32c43e081469963050c02e854d075e00840ef81d3152e32c44b983c7194b31ec6524a97952e0e7a658c39307da0bfc1574ca58d5639444124c898a9a01741d7851f074a098c32d87898f1216d451fca3f1225196e32d8bbd028d180e01081430c06265a581c4d70f22328c28e4a799606051a53bcec5123d180e2a8810f075e180c07380e91dca1f8453c83a48c071544087843b0c060dac1b4800d075e01440a381ad03be074c0458267203e0e7a301c10f0fc20ebc1d2865b0c06098c53b4c69885e27ba625c711194e0baa607c4a70bd126d665489b498130c0c7ac49f3995226120a1c14312dd24f61fa83f706561d220a1c14313e624f4654893a97c721ac05d49f382862f8c4f94beb9ce60a2a509c8b310d202ea4f9c8b9137a2684509858317fa1e4c3f387e918b627cc4024be38a9a050c28f8be3137a2654509858317fa1e4c3f387e918320354845837097c7050c45c4bdf90da04025b2c5851889050e0a1896896b736d4326879a963f1ef47a141438286043c077896d18f635ea0a1c14312dd298650a8a311b2629822d6c28b05bf024c3a4414392f200841bd82df02861e943d9892b132e048428f8551163e10fc5b2894112da0f042d685668287050c4cb4735885e245a343c4d90b6a2b9c35e88250fd61fb439a8b5b0d0d1e2676289188d0f0fe42428789063210bc640414385be24ac2a8843f0042147c1bd8121163e25041e08b65078e0f4463d896d1af6159c2b98b890d0e0ea41d1813f02862fac0bd826d0116056466e4b898f3a1e9c40741438ae6048409f8143030205ec0388075001a02d40ad847f02021adc7ee4b6592da16d435e882512e61e443f587ed0e5a1cd46bd878916b706dc0e589d2963f25cc63d896d163b25446bd49d39bf2) (ReplayFast.packedGroup 6 0x6bc4da42578e5a3822010c02104ae25741af897f079a048458089d11ca507ce6ae870d0b4607ca4f9c61d209927461fa83f706e60bb404c81851397038c3a4438f8d3a0e3a4dacb95109a3a644e049ab8d163b4212bc25712d11e263398b928b5314dc34588dc8a1307dc12f42578f12048412b8581079a0fdc0db81cb0bc62bf4729882505ee37e212bc50906be0dcc07282568a130f342da8dfd079a14dc2da89b50b52272c4f78825039610bc17b89ab0a11095e1e685371ca637144cb8d9f02062744436825710c6072c1fc809d0be127ae0728dc68b530f342da85a913de2094567864f0709274e06a8da093a327a4424884310da040c040807d1b3e3c0c3f58cfe938f210c7228b94938b238c10b83708a5314a4341842f1ce1270e2da85291d6126d629585b5079a2bf43c987910fd61fb41c289cb0a0220942f782f70c9e239e66a87371902239c256886680ab1cb402a49ab904a208c3988e251bf1265e06a8cde92a30f04676410d821a145247dc53511f525363818ce4928f095465549339b7a0e1248fca59006611ba480c289113f00540244789804225523c3c0e51ed63b1a3bfcff108651a1e334866303fe36ca33ec09b0e910e3604c838c8b5327bc35e84330fd61fb44f588a30b0222ca284cafd104a1fac66b44578092004c11344518f36206432943ed879a2552156cf551361077e26d85c2804300844bc414d86c63f5202ac6530f1e34a201acfd30a0500864b7805513e6015401a8021029a115c1d78c83055a077c077867c83bf09ac3ef83af0a11053602a89d100aa077c641805503be00d41bd8121055a16d40a6805d0f11053602a81df055a053407784511369053602a81df006a0ebc010837b024205340a7826314ce074c1e38a6507da0abc2d48ca512e511462288b06829b2ef40a641df806a00843f081df13a1015602a89688cfb16d428187911581187e34e8edf150d0156010803500aa115c641826b0fbe0ebc4b685b515821e4428180ef0a13424453983a520ae28da22bc26b0fbe0ebc0878b83212229cc82b800c88ab1ef44b841df875e1154073867c80ab265c02a81df12e600d4284805d075e00841bd812108ae16d43438d7b07822e240778573029a033465e450992e61f844e28035075e19cc22b85b50a1210bc4b544578fc225b20efc0550fc210f401a83af0042077c02e86fd0c3e1f8422b896c8c3f26ac354846f1522109c00644578b6a1ea401a837b024225c46bd86a912a22a3c4a041f397f210a431f41df80aa25cc3f089c312da31a44b5405580aa1dfc0ef81f288a71aac25f41f383e6276448f41f392da114c48941df806a0ebc3bf810f0042187c02e814f03e6092402a81df085a115c53b41f383e60e7a3bfc0350c3e01741d780210dfa19f41d7805d0dfa25b42da8d7b01de29cc3e0814c8c3f00d41d780210876077c4e283af12da16d44b9896b193e187a02ac055132d15de762891c80ab00d4010857700aa25c233ec3af021e115453987c080ab0ebc02e86fd0d522a44006867d01d210f475d80548dfb041c073814c8d0f16d458e89408cfb2ef422a4577806a0ebc010843b03be15dc4cc89ab131a16d4295865b8cfe187e21785088aef187c38d83c10aed187e0108035075e10ec0ef837b024216a64b9896d0b6a27144a08951158d15de52888110fe61fd473c45678c3a1b5a284cfcb19b912fe2658470841b2e7c0a741df821e381a01ac03512dd067e0c78502806b00d44b441399ce60a2201ac92b1172067c08787e10272033401a8021132e03a40738ab1001a25cc70883c70a6e265c10683c103be208c2d7851717c21e8c3d88946827324ac09c819f8242320c1bd89f71b26391c63d896d10c62b5c43680ba827322e44cb8021006a04e43d987b916ee25cc21b8933202a142209cc9970fc2008425f810f006a04e44b989410782159c2bb8a7d086e2f840cf8f4b00e23844006457792661ef448045678f621fcc3fa851715b2176c0e9878688bb3a8c31a4035806a25ba22dca15146100d601a896888ab1f840878e0708aa053422d843a8417293449a417f8c1e280201ac0350416320c1bd812102fd082e010810f041500d601a864b00420dec0908537132e11740bfc92b02fe25b222ec10f1b4a11540a6845b80a62ac222ac7e1021e05340a580a714c5114e0e185b50a560fec4fb83f70bde12144e3865a88a31f942da852b180e161c2bb8f131e5a27dc3998a4303960fec1c6c09d0bdd04e618f821d17222f3c0d6894c806b25a401a81390042082e090899701d2039c006836903ea14dc066837b195225dc495868102fe25b43f0820b078e0f441e783a9049207fc103820d071a25d4396867d065a1d9c6f08efd044612d4699438d87821c5417481711021083668b89408417333c4a083c103be208c46a85af12ea145c38a87a309ae1ec471b881283bf1e4c3f1879106ea13c411285731a7a25c201ac9690a6e00d41bd8121125605fe4f785b51af6136434383d1079e159c0bf85810aea077c73989d31552290a0efc5750b021a0421785b505160a2411282230c9e207c3f58cff16fe21bc44f8e191a9505fe1e8832b17c6344a01ac03512d905062d98d52806b265c01080350dfa00843258da503be014c558861f00b205040bf87e1097e043c106864b0fc2043c01b8ca90112)) (q (ReplayFast.packedGroup 6 0x284e3898f6e917f19fc339898c817702ec5098b7d01ba22fa5bec3d1079e2ae405d4a1381762df405d81bb1bf62f8245fc0bb0f8614fc66e88bd0bbe284c3fd88be9557152421d4a138eb21f0c42840bb8f8602ea40dc97312e23a244b547499036250205dc7590176284c3a48954939707dc4fd4933830a34c43c98386831b1cc41288932831706340c58acf070d206e33786790d0a25cc40d89708e931d6405d8d3507ea0cc418e88f91a4a0ebc4e58973155622f42ef83f7035a25ac62587490a762b3c0c28ad706e625b4485c0cd0a96242a598c26b0fbe0ebc3d787b316622b7a4e5c7590176272a69acd250eb202ec1fa83270eb2214445e80e306e61e4c4ec894111aa25c44b9869d190534963ac80bb07ea0cb44954c4b87ee0fd404c8c4a938f08a44e3478b89b21e2a554c3151551337e0728f9c91bb14d446e4cbf8fbe3492645c68b197d27be3ef8cde8cef1f4c33b45218a4227ba5c0c7db20c129063518b8091f71ef464548b18f7a290224ac493092a20423c5c78b1161012e3f2804a8d1f1a3c47d438b8fb20e2a294c7d10a512c0e3c58b029a4b0eac84140558f96015212bc7cb04ad34563ed902699bf1a7482c49478fa23d22140c279050119de33b894693df1f344f74cd98fbe423a666c49d19b12e062a68b80979b013c5e6411186d604421c7c61b071d2dbe3e88b6e88a7016c22944a18f7a12825cdc7d11735322e2cd8f90975f07ac7ae4a41877a2902580c04f1601119e2a58466949f1f845274b2f8bbe322a4f9c7bd13e50dbe3ef836e951f189c8014a5986063f3a40dc61b151d098602b82a681770f344aa80bb078e214413088f9075e206c33c868512e6337c4b8481b91f2244c45e81e30b420f441e785df14b225041e0881b06ba0da41b58373001a03346c8481b91f20ebc13c83c7160e2d9c4b9881b12d9296619383fb0cfa1d9c3b487250e5a1bac4b98a5912e1206e292881a84c302ec1e883cf079a22f42ef892b0d26053413044478f7a111a130c32d07f619f416f8767199a0a24145872d04c2088c6a044fb86c60dca05dc3ed078e038c05d8a6112560ebc1b9835d0f262c1c5b3897309f625b2482c693051102ee64f8a6111e6038c1e883cf079a22f42ef8d1310d6345433c86850d2224145d78cf7120623f413580bb06e62cbc3cc850511fd345643188cb110623cc071837318f626d43cc8361149613d4279825d0afa2ebc2df805499571d8c3b38487096d329608b808a993f0cc40df83fa98f727045f18372917f012c4118d39117d2f861e88ab981ba14fc1b982470f3231ec00e84f294fb06ec73f485190a225da509cdc507ee27f45f08baa939722f42ef872d104220941fa83f70f260624198831d13960dca40dc4fb0e5a0f1c3c7881b0ca63fcc01a44fb8cf21cb426c83d1079e0f3445e85df103e13ec07280d501c6284c1988d1311c6211c30b879a9427327c1fd485190a225d24f2c525103a1ae45098ad68b7b1f9441088bd0bbe16f41fa82f1157116f6603857b0b1a1f945f6882107ea0fdc2de82f115522792428ccab10a2037429f837319221e642c6824709e638b400e8a7c90a30f34428895507a20f3c1e38add0dce329447c8ced92e625c41d78cdf93162c1a652cc070af61f946b78e2f194931ee1b08c7a89f713641b983790f2e0d841b186510ca613ec12e8d4309e533760e28ffa975f14ec4828ca1175e23f2428c85112ed012e3f587ed009522fe41088230e6222fa025c7910095335e45e85df127921464ba885119571f946038d6f0af60fd41fb8d311c5d2146428892a994b1f9445e85df0e5a19e41fd8a2d193f19f43b3485187a20f3c4288add0dba1bb46488d851f91214619683d1079e0f343f288bd0bbe1a4c56e86dd0dda0fec5168c0705be15ec33e87670e5a214461c493d927a208a647c58d0de61ff2643c7e11661320e38d8b3f151d320636c867498f7238c71e82cb1fe925fe1fa83f706620c744bf4c698b420f044084c4b83121d22165c1b3059530e66668c86986b01141444be3803a238a5f0c18513ed24f66c983f7031224f25edce2d14f92f3e1e88748951313b41bc4157951210aa088c11102ae032a5d6c6ab15f23bdc0454b9380ae0542515c14f04ce28aa5c5c7bd0d4e1c3459f863e97131b645724b798f521b5a5b7c4d9163b148c7f44a8d8e1a2cfc5464b15903a37ca583c7df17152bf617889e2917b205c1f888bc95b3007427b4ac7847a312a560c7110f09293e27281150a2d231602286970515111e2d18446809723145d64017949e04d400b804a946330d427748bd946225a229cc2f50ca512e62c28ba2888f1c64409404b8a7213dc2f88135012e354422384b90096216642c88bc955339a47d541339ce604ca543ce6914fb2ff41b9857b1ad122ae6ae88ab1aed29de20e84f694db160425585f094b31f7c1358a3c946f1e641b083631ffa210c42a804a946325bc0108c8b14b2160453681c91786281c507824716de0fec1e6827f146228da536c02111f129660108c8b191e2e8251bc79906c20d8c5aa801710862fa4434889b0842111c22185ef13de3452518c79906c20d8c7fe8b55083e210c42a8869009601f469a8e72804300844bc49f780322c0405b89f69403010c72d49c7842e271a4fbc3f507ee29b404c82ed1fcd2746698874892ff) (ReplayFast.packedGroup 6 0x20765f182468dfb365c31a45ad92ea244c5be82471282083c1158a8d12e106fe3e18821037e208a2c7c05b016506fe69c8afc80d301a453081be856b37a432041bf80d206bc0df82b50b5a2f143e1853b017624e40718bd7142a31ac75b89c515a20dcc2c7857d041e2dfc20984190f261e5c1b0838f000a26cc442867f1e261ccc12e86528b5b01a40b181bf035e2a4c1f8892b0e1a1ef45c586a719060f0c55143ed8a762f5a15ac069037e02ec0d78a9312ea1ef438686a5167e19041078eb680d302ec4ba81bf152601a448985a103e725444a0406980d20c7c54981f30bbe0fd418f896b0d2e08742d641f3817625d40348279037e23e405d81af1526177c1f8870d098e2a843528b3f1bb61dec3c284a105ae0c044878359172202344a68d93179d01a60df80bb035e2a4c034890b12ea1a9c641894080d306fc47c80bb035e2a4c15a81f312ea0fdc0d78a930bbe1f0c48985a11aba1f8c698806883e7205c1e383ed12ea1ef43868b3f1256244c5c586a7075e2fe40f984290f661fcc2608b071bd90ad60df88f9017606bc54985df0a9e21441fa88f50622207415a892112721aa402e83af15221bf4788800c90a30f3440e82b512e920764b18aa112210ad65508927121906fe4bb8da3037e25140df82b511121f943e1885111f206bc5498c070af6163456e881d07da1b643e187e50176189c4a0896d08ee152c08787e10d72207c2d78a4f156e145c58b843b0f462e1a40ec96b0d2e1f0c26c814d017606bc3138a930bbe11dc35d879b103a0d8449e832b1a26282c4ef493d829a0f3c1e883cd07f616b416f82231a8230e20dfc1bf1255222654987c311f22144444893c928b1f943e18cd6927b1f0c603857317da0fdc2d781ad179122266d182b511f22a4c0d787c310a21a942a787e50176189c60385730af6163456e888907da25b423b810f0fc21b6435b86b9103e16bc28b8cd30846369a444c7c307a20f340df885111f22a4c44484d90f860f441e688f9017606bc3138a9308ee279435d881f0f3616bc5e481ad07f60cac6898fa113bd22263e1890d13ca078c40f85af17910ad654985df056a24f20dfc977128a222413c8a930bbe1f9405d8da3037d25164a28976938b038c63d8ad0928b222454985df127b1f943e18da307ea0fdc192831513a1249e1d786a70a9e2f8402e8cdd15222be400682af020e28aa444c7c310a206bc47c83c7079a25dc15a895512820ebc3888a95111201445584889875e1a9c11c8a951e8e015c4b342b5879e0f4415a4877839e16f6072846784520de215acc070af61634554814d15ba39a41fd8d6914862dfc444808f039e000411482b4839f271442341bf8f8621da0d7c4671526177c05d81bf039e257c4d681af123a16f44d785a112a223d44a5490b9272249c5be890c91eb1f0c1fb893300d116f62ef85bc90e72a2c4ac43358af6361a0dfc7c30176119c54985df127a23d40e789ad066a24d41d781af123a078c2d08aa112a226344a5853b00d20fdc0c481851a6235ec025890b133106be3e18a93127a073c05d8467066a038c75b837307ea0fdc3c981bf035e20841788a571f06278a19ac0bb135a298448e85a112a2333c4a541cf91ea24f42338a93066a2a7c5dc81cf0176361443989449b0b0fd42ef822b062a0dc46258ace839f02ec345853b082e274c2ef81ce977302ec3e180e31d6e0dcc1fa83f7029a3acc116822b0f2606fc0d7887310420bc483c4a9f95162a7a4a2c91716fa251254fcccf017621cc4b54a8b8d1a105c22e494d87ea0c7c439c4c70a9e0fd41fb8311035a2a7c30485970b5e2094392894d0f010cd605d8974839f0fd41fb8e9d0132086c116822b17d221cc44581cf01020cd247ac93d0f8602ec2338a930bbe240c4838a8b11e216844a888f5045601a41fb83710f2634c2545ca8b15252a263558782927b119c54985df127a2a242de89ae951324f42338a930bbe2a245dc897695132a244bb4bb98f8602ec3f28a7b10ef20841fa83f705e20264698833510ee073a544c68d1512301a49ec9d91b4626ba2dec7e50f8602ec49e85bc88cf02ec2338a9311f225c44ba89d9122616844a88aa1128225ac115868b082e3a72545c0e30176241c75988fd098e29841bc88f304561aac54588f488cf2a4c2338573180e25da549c7c31179119e4b8846711f20fb43e18851177225dc1e883cd1282276448981e3179216bc549866f0ce61a344b9892b04d60ebc1a48be49527276448987e50f861ffc379881f180e15ec54489e5125625b41d78a9295130894544845c977329ec4bb446792e20fb41e783d1078e1f0c47c896b12ee1a2c29d84170fca301c4e98b7b0ffe16343708a43177211740468ad512da24ac216810f075e119c54b4bb989b2105c5dc80e51b2e1e6c1b6863488bb089422e4d77870a0e1c12d8259175135be2c684768a5b16d429648b7890a22dc2f74d0b864e24e25e2c0bb1321246e6858bc5123528ee51d857095a703745698419150d35a637c86e51169354e35c8d4b8c2a19426a1c0f91cae2e7269ac4df0a05128e26087170945349630e8f7499bb076c75f467b8e5a19ec328436f8c361a645c3863f06de31a6019800c8b5b0f3c1e88a610b5a0fea5f0c6a500a6109c6df4bdf90922f7a40ec42f16de20743284b7d8e2a31a2500c03d1401))) (q (q (ReplayFast.packedGroup 6 0x141a485c68516591dfe29284d91af6140407e877e91eb140c28080ff19ed237640f882505de37e2461c2631ae5224e3538ac08a6b105c29a868b16d6035407281bb11b922263eb86690cda1d0435a487f84d241ba40ec31f1a151bf652689708b5b064458044bf8d4a12fa2bdc1ed21020082293c7c7085e19fc32a44559eee1ce21edc70f0f090f461b58cac868f021c1a38e1a8707187423f42cb84660aa20e4c0ef160107163f88d5c837f08b474d41bb8b0215d427686fc8367088c4fd410599b63394381894e800b00140df8978800b230c00281bb000a0b2c516857b038a1ef41c181050392149c61284c9011a27644ba8913036616840f38b4a839304141658a2d0af600140e287bd07061e7c3ce87a5106e16bc485808d12ea06ce06e853f03920fd44f18eb3117a0c740d98cf6820b0b2c516804f01ba15ec00281c50f7a0e0c26c853f0ce6183c08283e907ce149c6b08975128a022c26489d912560d1c489805b03ce286a0e2c1c9038a0fd44f181b307b625d2002c93f0596001431387bf0eb227644898b7d0b590016165845512ee0374516800505961e7c090888917fa0f444f185730aaa06b466088f48af700144b6453d85da0fd2082c79f0f3a20dc41a85af0e4a1e743d285031a32194a002c105118600140ddc961134d001608282cb000a07143de83830f3e1e742e58ab3209e0c342938a610375149e50787990a7a25aa0ddc9db01de0694045808d03750e0e0e48527135907160e4881c820b230c08282cb000a26a43de89a301ba14fc3cf895d1a2a02345d085731ac2283c123822d045628dc4a489511235041600282cb0f3e1e740e485cb206a39dc41b89db0e8a0694077808b011a2c0408281bb81ba14fc6b08a0f048e04c41168a36820b172c3cf903513b603bc3ce8d990a7e04144bb87bd14fa15ea082c9650f7a257a002c4f9059607243fd853f03761efc1c1862706f6037450783f51922278c1b083630b1a06cc0e28893048e2b4400e89e910920014450886d10fe041421049db8f461e74503457b9cee1d142e5891d13b634542bd8a2f140929863d1879d18b9282e2658b4691eb1f6c61288f4940f281c28e42cb859606ee0dd89e291df1c0c4774a079556145a4b0c1c90a4d0b2e165893f918625ba165c913037e0b2c7c583c1127e25160e489bf128124fe16581bf1f160f042d6c5a1037e091c4ba85ad1baa302a488cdd91afa1c0c4d6490f8faa350a43dc19b07d50b2e1658976903b26e4293c3f5063a0fdc0d98ab88947016c23642cb8392037429f8a0f07ea1e4c1b0836307ee06cc0e2824715a21ffc449801d103a18bc5f4887b045e0c6416543d183920fdc0d683d101ba10fc4b6852719221634507879306c20d8c1238ad10ffe00743178de487a3131c2e59042820b04145a0822e87732dec3c7860f0c2a20046b787fe8707243c1e883b907050f460e483f703660f421dcc9110392131c29f83f707ea06b40d98311187a03746488ad1077215cc209893f1af2128c63685c708fd0f460e483f5187a258c18e8ab88707177c0e481bf07a210e44a28961180a0fdc1fa8b7b036607141c1895912be279606e8eb287a30f44488cc3d122125860e481210aaa25144f181ad12c22794732895893cb149c26c842f117a16bc7d2860492c339944b04945987a256a1e8c4f907a117060c885c0919f32044cc48298e1e1a943bd43d18b960f444a287e30ff21fdc414847f13da27921e8c53f07a22aca1c1c0f911320e0c2e082ed119d27962bd84c114ca1e024f1c1c907ed25160e483f112ee25b4461896f07ee0fd40d681b307b625d473b894515660c340d089f5011525163ec85cb1066244c39f857b18ea411423f48c38392281a449cb7b10a239a418a8a428af7167c6c043db879e2dec71743b990a22dec55441c9837e25e40df89e501ba013c2bd83c707e2048450584d90a4e25144f181bb039228b41bd87db06e60d743cb8ba115a2351440e889311860f6c2ca82f905ea156c6bd80ef07460ea41dc826b12de16b44b98a4f8cf2194a516c0dd145730bc1b949e3941630f429389e2941706fc4f28b51078e282c559896c941714fc50581c912dd282e61e89e381ba06fc4f1495d987a25724f2c57b12ed278e1fd82ef127a3b045e149dd93fa25924e8cc3d12c9271625a85f0908b1d9c2f7872510890c1e36883070ea126ce1108284929b248c2cf89a89137160453b457b837e15ec4bc48899b5225ba2bdc0dd0af60dec0df853f06e62ff43c9836106c61634123893d15a21ffc00e862f108600145f4889110fe226c1ed842105ea0bbc5698889045d25160c9819e927b061c6b2492796f627c22bdc57b121f30f4487457b8a7e0f1c61e80dd06e62ff43c9836106c615cc2bd858d0b2224441238ad10ffe083c00e84130c5e1b645ed8a8713e2257c4b1893f0d6e221c2518ef308fd243e6d4895c87a3277448783d11225243e2e584c10b3e20ec303874513b52436140892a92171f6c41b85af0b9e35ec04580ef1b9523d641b88350b9e40922c7caf90b1d22f63e38dfe91131a5c61a48518b1a1be440243d1945a1e4478443cf8b1a3f920dfc7c30a7e22f42ef80bb079e0fd41fb8099037606cc42880dd06320c5402581be879f0f441e788518a7e03741238a0f15a20d8400e881d1c7a0b2c1fd80951785) (ReplayFast.packedGroup 6 0x37ee3558ef8968b2d141724df586d63f1259ec6a916792e4e0f58b929be31a8c02e8cbe97e71ecc7b34ac995922872548c26b07560d4c5f98c37152137b61d881e1081d37a6782808a97cb0ec45f24dd78c361eea6c8cd9103b22bca6eac437150d37463a088329b970c741e483f89b8f1a843334dc58622103a6dfc7f30c421cf436b4dbd8d420d4c381873d0ef936ee840814e9b67188c3ef83690f7536a606b8b5e9b4b1fc43eb8da49b4f1bac7664da58e821a846d0c83510661df483581a905fe30941f54d93823206660d28199081936466c2840907ba42026c7ca9100ae30da6c3cc37081d2df61f08b7c9b0b0eb46c0c40b08220d5c61b4d7d86463eda506c10b073d0dde3cb8377041e2832681c72d0cf210bc7118d029af30ebc58342df87f6087416f4c7b960a32c24fbcc7b13ed35ce154826901152cae4e980e51b2d2c6620582fd03322c6204ac25506be013c1c48c85031e2cac7d782ef012a3f026b7c7df075135a617e82729acb16444024a4581b22912698c5b91a6217aa251c6ab0996128a681c42f0cfe1cb44a380ef2032095a5c3c74507c620ea325c64b170d2d2e3258b4a94fb192c68149db8c96276a183c64b060d25ce53e897290ff21fc4b94241848225ca551caa312e52226444897295232a444b9493f927e25ca686c64b1a1923be47789728a37146c4b94d539d7a25ca585cb0b12e50dbe1b7897296632cc44b94b07960e25ca6a5cf4512e50e3e1c78972915722ac4b9461f8c3e25ca343c68712e5336666c89729337192c4cd4a3d947a25ca4c5c98b12e5350e78e89729a8339b44b94d39a0e225ca4dbc64b136d347e84889729a3b40c44b94a41948225ca65fccbf12e527be4f7897295bf2b7c4b94c098c96302268dcf3f12e5295652a897295772aec4b94d199bae25ca689cef112e5342e7428972976b2ed44b94ce59d2625ca66ece8f12e5335e746897295032a044b94cd39cea25ca660cdbb12e532b668f8972993334744b94c939b1e25ca5facbf512e524de32589368c87190c4b94b39967225ca138c27112e509a613489728cbf197c4b9426584ca25ca137c26f12e510de21b89728e871d0c4b9474d8e9a25ca3a3c74712e51cf639e89728c47188c4b9426b84d625ca32cc65912e5198633089728faf1f5c4b947dd8fba25ca350c6a112e51a7634e89728d471a8c4b946b18c961ac23efc7df12e51a6e34d89728d3f1a7c4b94a178c96285a13ac64b04e91d46325875084ef192c13b466d8cda25ca333c66712e5199633289728cd319a44b946638cc625ca3a7c64b0e9d1d063a089728eab192c3aa465d8cba25ca310c62112e5186e30d8972887b192c21e47578c961d5a357c64b0d5d1ab632586ac8877192c21d49d593aa25ca34cc69912e51ace32586b299231c043bd490f8a7e243a641c3530d4e1e12640c40d08160d141db44b389661d9a63dc18507ed22b602288ac8267071c0994c7581b6371a5bac89901f22dd2637c0f51a3531763d3879d14b531660608a9e95432a841b94c3985be0fea61ac7630ed2061c17c867c95d31da41e5867c956716446224a579c9a38b455949c1942a295c57489c09847087471f4ab39fc62aca605c05d021e2ee45359080973f0eb420383111732042c0a38b9f073d301611e864697f70ef47a84bf98b0631525edc84d17b6290a538c4af0af2270c2da85890bde29c40d88e2b11ba1d9a09ed081027a29aa5f6c3bd1a7922be29b88ae95a30394568801d06f12f8e02e83b105612f865b58b7f083e37d25edc1bf1a452f3e0df8b7e979338ac46e8762978b0be43b34bb98a9a308a5c7c31b1bc12e2e1df8e7a970f132c04386ab0f063bfc5054b7d87560d4c64987db164642047c48b8096af014478742cb84c60b2a5a5c3530e1a1a9c3be87bd020e29ac8408c93081e1d5c5fd8c3708f6282c15a446781b6119a58bc34d07762c5a59fc3bd1de92cb6236814508d1123e191848e831b0f4c0c64b17881a3a1c3a2877d0f0220ec2d784a50ef231bc2f74b158db22bda584c08501523d3257ec41108160f7c52e4ad38b2232f255cc68d157109861d7836904c609845c04ac1875e041c1b58143170101a6002806885bf0fd4142828b030e0bd416f4ab98dea08845964ab388b62dfa487c7c50cfe10bc4874a7d8d3e1cf43be45298d2e1f1c12a842f0a52149c5f786570b6e1e5c30b86151f3e0e2417c80fd14f92aa6109836106e113ee10e8aa8819f033c27d4927829a249a555c52511792aa63778c989547186c5ab4aa1829a03940e788519cd221445bd8b7e8043013c2718513161217440104a9f8ada2e3a549c02d093610aa548c6a11e3a2c1a546c31b065e218a543c4e50212146253ecbcb14862e542538843007a113253bc0231dd929861de880c82070e241c2818f02050a9615284688d9b1fdc36688348e971fdc3a54241848207fc56f494399b6250a284c79706e509f613e8508806b1f3401a4a37808628be1978288943720d418286d6940f16bc730404180823972502c6a51bb5278e3418c3493b702a404384cb1e55243e07c890f1be6417c28349a989961e0a4d3c5b50a0d268e0c382de92c31ffc400848d1aa611da4aec7630ed21cbc33e495198b211b24a7ce69100a161c5bf49498e4e352a4a2c3050579242e373890a927f1f5c80b491b962a)) (q (ReplayFast.packedGroup 6 0xd4c6f6840f122606b44ec85eb12e215cc70840018a5a16d429587c913921af44128acf01fe03f43c887ed0fd61c941c2850104920bdc216864f0cce239c33785e90122217404188f51bf2214c4428489089e2804023800104bd02462da87c90a561af43f688250fd6272407f8acf070a0bdc3c885010c9e239c2f482490e4a10b4333866f01fa39e4739844f09122dfc27684191396211a047c08f012217ba04dc09b0bd139e603e85b50a561af44128db70f221fb43f5850111ce10cc2f488a3114a22cc470848d0ed21cda73bc4af1d6238ac244844e827316d46db81389c9307bc2074db78b6a0e32664c32b1b6d311e1d588291c92077452e840895d70eac1a98e490811212e4258cc895ab130421443658e22350206dc22301b627ea10ac8471b2e08541b28aea945f00fc5174877898e078c2a7860a8eb70f1c64246bb8d761ae473a44558fc230dc6238c9c85fb0bf413b4219885e183c20b8b6f18262e6c328867515aa11240c882f715b61d6c22a40e189de13dc26d84dd01c2313410c89f08287160c29b8e468223041c07381430222022a428c851029a21da723c14d16f6200460c880515861f9c245837115422ca218ccdd31c8e213418c8df387920fd24f7c72d1be6095c80e86568c3f27bc083861e9ceb19fc6f3463f83ce022a248c63f09221dea651c7e510022f542b984cd1946181a712c5c710452de657983ff1c491d2e17f82fb16f21d2a6e1cdc3051539c60468d769cdb181424986089ccb16744054e538a5e16d432d4e49986e07c44144e458872198a5a3c349168d38fe23c847d0e41388e65387809c2f07740f8808a9c2301b46ae4e09845638fa6e8c4c708e135fe26686088643095402288ad13c6331c10f831306422ea22ffc4cd0bfe361a648c1e90b32181a63bc6ab1c11016e02d82aa982b2be43c14b59891a1ae423b4aa58b2e27fe2ce847e915701b43de88aa8a2b153c0878c77086e14541388e22914f229c46548f18e7a3242411c7d71ba113ce0668a2a88473054406403b885e12bc70b85050a0e00ec27085b713fd0a7e392866280db39143fa87f308fe13cc6bf8423041e38440368f3d053e038c06e88f0853f2cbc25c891280db108c107898f00da0a7c13c84230f4e1ecc1d68aa5021e35fc2798e1116a201b414f827912da16d45a887cb08461f8c3d387b310460f1c1d081ff05fa1022552c3ad074a3d9c1ee81fe80db2a942798e530846083c3d9837901ba392447c85a3198201b45ac4e538fea1fcc23f8d7f084630bc1078e5306e907fe0ff82749cc313043054d85800e002c11f429f954a13cc14f4b5d9a9609ac5c1843889e70efc211820f093739241bc429f925635fc5a88423047608cc00687e30f4e1ecc3d784f301ba0a7c748849b092e2d660668e4916ba23e214fc20f0d4e0a7c730898e89e735fc708853708462d443f187a70f661ebc3de8b590f3230bc27983ab082618fc34e86a7052225d46c283a096b32d642114e618d3a0a441d283a1020e0f1c46a89069cbb1a444974d7f8fea1fcc6bf4e57895e11242278043198939462578b3888471fd43f9847f0f5e1ef438c86470846104c72883730f323aa44b54e539e7a3922728ce451ca20efc7244e518f5e1ef438c8647092e2042724c0e3122539164b48e3d80d22d426c2c3c711a928de51b8d8486ff1e5c1bf86548ad71e5c1bf85268ad315a42b5456f8ade058218bc72f062e1d9a71bc8c9118e22944598431129138c62a485129c4b173c41d4e238a9a1734045905d099211c222ec68d08b9386e2668a9c9c33181405786009c271f642e58d989c2316744084e09898e1e12703c47108de124423f4e038b9620ca700c6010c1606740f8808b15e61d0c3c14dd58a9e07bc305477f8faa1dfa6c8c6e71ac935de3e98d768cb71f2c32d4d038f96340a47ac7d511e9357e1f88d5e96970ec45a54c0b87e23fb2499c18712652c763e88b1c915b1a0c456418d8f9e06320c5c7cf03152d261d88b4893ab0ec44ea4a37875a36424d3c7d11fd11a5634a8a368a871f344d340418a8601022c7c0850b1d19ee3e5867a97cb1aac5f24b9387622e4a57ec54d1ba925be1d68c0a90530eac57e45df897a20a22bdc0870af5100e35384028aa3177c2a845578bbe155a2a9c5df0aa5169e2ef85a68b4b177c2d244d18bbe134226ac5df09a9133e2ef84ce8bb7177c2ed45d98bbe1762304c60912dd181e303896e8c0b18144b746018c0225ba305c60b12dd07b60f6896e83e307c44b741d783ae25ba0edc1db12dd07760ee896e8b8b17144b745998b3225ba2cbc59712dd17f62fe896e83df07bc4b7454b8a9625ba2a4c54912dd153e2a7896e8bf317e44b745fb8bf625ba2ffc5ff12dd130e261896e899b13344b744c9899225ba263c4c712dd17de2fb896e8beb17d44b745cd8b9a25ba2e7c5cf12dd17262e4896e8b8f171c4b745cb8b9625ba260c4c112dd167e2cf896e8b3b16744b741e383c625ba0f3c1e712dd16862d0896e8be717cc4b741e983d225ba586c73d161932b63de8719195933d63ee84370cd108be4fe8371003208ba5f2c35317c9161e75c85871c912ca65e7847688872934594844319e937f61128ea08d131b9c3448fb08f0f1e1c4ef4d8f8a7e2e825a4d08104ce2d2453549d59b1e27524fbc35f009e2eac1b989f7070d) (q (ReplayFast.packedGroup 6 0x15633c85030b6a0152099c133169115e61d78579081d16260ec8b8107c22c8a2bccebf14b9150e3e28d9a829742041d78b93160a052a283cad30a0e249412b89208a0f2b4c39a44bb8976330a281cbbd0a05130e4ce84c31341140e5b2892489873c044cc43a796ca24821cac991131a3c044ca42a18ac617620ecc3af054207641538b490726103a1c5c9b9137a264c681899e83b30a841b4836b0f661eb43d2835d0f6e07ac1d78a5d074e07641ef810b052a3afc0a38395098619141c544c380622ac21c5c7c1019a03b4018833f14ba0d4c18883f1098619e41c544fd93b2244a1c5c38b106e20d421e85cf0e4a25442a8439594ba076415083af0216051c06687ad074e0a541a283530f4a1edc0f58ab10062191427e87cb072913f64dd8d0713610e563d683a704920d4c1ae83f1072a130e5298b4f13590e564b88cb903d50a863d682a105260e9a150c057186e0ebc5a4840e83d70ebc1358cd903d60a9c028805704832ac466041eb99b20ebc0f580570542350c66041eb997e19bc30f820f04d61f7c1d783951af2321c1e383e103d608c431182410e4a37c4281804f12e2150c1d2c82117822cea0f5c26b075e0e546438d7907c21f7c1d2810709fa07ac0438cbf0cde187c1078cd913aa37c4006802f005608dc0268151094a130c392875308f611f42678b430bf605e42838761178225c22a1c99516e6254a283c991135a267474a8920898707ac1d781510c3e33644ea826b0fbe37c45988adf0c1a1e8431084c30e46133c2fd880b197e19bc30f850312e240344bb44c38aa2130a1cac36906d613f40f583af0a0e0e540a3852d805e0032283cb2309fb1f7c6608c370f6e347c085810f011621fc27e450399b227544ba44fd9a3e043c077861f19b237c41d7840f1bda07bc27e8a69124913f6589891913122db44cc44e1875e0a9c5a484df80ae361a0edc1ed03b6022a1e1c2c7078512b6264808a894f1e74244c833106e3094186887a88a31e7441b444183da132430443d38992182a192c325062a2132132c62304ca33d21bec6070c0a131c2aa4337898e182a166c4790982181c0d485dc8507153c620425f9ed62132008c4c70ef50006008800112ed04ae09584331b6a228c3f588b2825720643cd848904bd00060958ee10f9216d479685830001070614180110b6a070410f812a850700442da88991211097e35f8dc10865087e29588bd18b611042f441c19132160c484400180020f4c1ea83cd0b6a14ac3e48af70bd6026c2f486b9148e129c07c8d35148504ce19f908082571f9400083d307aa16d429587c909b2160c1be852116b614ac45e809b19ed00d62b98b14802300444958001079a25a400083c7006a04ac09988f912ea1a8462f821e827305ec014817c826714ac3e48139025600d400083d307aa0f341e385b5026636dc04d84b50ae617bc3b481c112d20a0c12f88f885070044495425f8db2244c1df8fef12821bac4b8806d1a7504e6008812b006a00041e683c70b6a14ac3e4866f0272083c1be892b11f225a41b98019043e25d43488749042e1dfa10fc3b106a628a45918d7283fb08ec59e409b813617aa09cc0010f9214ac2da837d06e1004601a800107a60f542da852b0f92004434b813919ee37fa09cc0110d2e1f24295803500020f342da8db71ce607f46da87910fda1fac2818501070210cc14188a3027222ca0fec7c90a5616d47398db700221a5c346866f00020df401a8725103207f414184d90a021e6c21981fb0d7e18644514139895a17a42b9813883fb09241c08deb0ccd04e6107821d0d261a343378d4f0272186c3de864082731a3442f898119de252a008c7c90a5604ac01a800107a60f541e685b5002204e4099c5b5026633dc47a8bef1bbe1ca47158cd5090a17a42c48a46826716d45388a471c1d004629585b5006a00041e983d503fa04cc008808311ca087c6da87911bf223d42468c0e843f1ae439b41fd8a5616d43e4812b006a00040fe813984be04e20fec5b506fa0f4c1ea83cd1ae22174445821f059a140c28080fd070207f400a8289108611140fd85e90bde1e6c52385891bf10b3642684e11ed5087e1ea83d310ba222c4298d71079a16d467b88f50a8613841c0890103fb09fc19b821f198e210a008c7c90a5616d4000837d025600d41e983d5079a04cc6b8885d0106214c44588e508a20e24143828501fa0cdc0fe88f500921e440088db50e6e1b0c16641fd8b6a020c472803d1086137c28087910f2a36d40fe86c30e6d137e2da84fd088a17a42f78a470af216246fc88b311762372228c0010b6a097e1c08d7a826716d42958db717d504ae00083d50b6a14ac3e480f906fa140c099838909c204ac06d8e5a825716d407c87c90a56141c216800106fa0e2412480350a061e446da87250cce19bc1e983d50266020c472888519ee137c3ca825f03ee11447078e77025627ea228c66f0e6e1ae43198451126a1a844d644518d3a1a6449c4035800216d429587c9006a03e41be85030a0e0e243c8864f1b6900d600085b50a561f2401a82550d021224228837d8f320df4281445188a20e22244c5b50f2a122428044519f721142244c78f0c9a36d2048c92b11f225a44ba891306a62e2a01ac001079a0f1c2da852b012200d433c838100a902462da852b125623e44b489750762) (ReplayFast.packedGroup 6 0x4de1158f5482670ebc63d405586d601545c0897880ab041c1b5896b0f8a0ebc02b813312f21f6c1d18055078e0334073837306c2250448983f707ea0c544e0413380ae041c05a83af04f20b1c099857b028e053c06680e70a3e249475b837315a23acc1b0883e82670b1c02b80b504f2015406681330c4e0de41b9853b06c22b4441f4055820e0dac1d787db00aa0e8a099c0e700f713f44b84055878e29e2026c33919f500be0288f1a80570ebc1b48263046632cc16582fb15f20d24798879d1a4a0b02014c3af0056015401482990276137a015c029075e0134015810f0fc22e0c0ec8a730a5900ae014802b0526041c099852d026600ac14981070052303401583af005e0a4c077804d03d600a4107813717ca2df403d413780562e4c1d7814b00520a4c083813318d200bc0f5843d009a0ddc52e82af0d5a11ac26a847908f6003411b82b107ba1d3c161830e826700bc01581eb087a01341d7837714ba0abc01480090402080c11981330d5604dc0a58b9307ba3c7c187874f08f610ac26a846a826f01341d7837714ba0abc09986ab005208cc118802f00560a4c077866f03d6083c09b840f078e0f844b88d5705ba2c4c4ce4133809a0ebc1bb8a5d055e00a411981eb0d5a2df4017802b052603bc107807b80f626644c484170df901ee03d8e53055901ee5898994805f00ac02683af06ee2974157802903d607bc017823300f61ab45be82951c9217742b18c37099a182a03dc3af005200ac0f781510526041c61f83af03de05442bc8829186e05cc1e9402f805200ac1d781ef02a200bc1498107001900ae02683af06ee2974157866f03d600a428f807b00560dac0838df514d607641cf8ab50f521e743d380cd01ce0f1c0998755027a153c35682390c7a0af436b82450716141c4b6413d826601341d7807b0056041c1cf83c703b20dac55a81eb12ea25b45738502826701ec015836b075e041c55a804d073e2f942a8816e80f704f402683af06ee29740148009040608c4119820502662f945be85511c9217fc0b78aeb186e0e7460d82cd00f62e2c0ba87bf0c0e15a42ee4133805208cc118813d009a0ebc1bb8a5d055e07ac356854f081e0f1c1f0897112da355c5738974805704f402683af06ee297415781eb005200346c3823b0056118c2a884cd0d590136014828d075e099c84081330732103a015c02b009904ce1339081026620a2122caa5101504ce1d78267210207641cd81331a5625da099c1d90052098c1d78395177a30fc1f083c7005e0a34148824903d609141e28b4b12f21f1409989748737099c84082630ff6302c5de83c4872b0ebc014826721020a34207437787be283216ec7c50e5a0e92149c3af05250ac63ed83e116fa0ebc367840f0bb207ba14ac1ef1c9235fc61b429394d636ea0ecc3af14d642040a3416f986e0d440148a6b21020ebc02a8147005e2bac2ff8c1b05ba05bc326405580520ebc1478057186e0e7a014c029075e138412481d903d61f14158839500aa25bc5b38991078e04ce33c863280ab0ac40f587c5005201540998619075e0a4c0a380cd029e147c27082490b1207644ce86790e5a18cc1e3840f07460a543ce84c306ee194a1cac2b103d61f140148055075e18640998293028e1384124858903b210fc33f8395133a18cc1e3840f0746130c14a84ba872b07ac1588029026618641d78293028e03340a7851f09c2098c12481d90fc2152c5b383c7177a10fc21d867f0f8a18cc3258920856316244bc40298b1225e41d781eb0266138413186190526053c0a383531bf6103c15886a708760e6c1e380cd0a3e00a41ca8551177a192c48b4029875e07ac2c481331052138413186190526053c0a3805506a6103c61b89b7078e152c2ff8bbd1836246401482cd194601ec1de899e872b10ec066851f0aa20e545de891d0c97161458184f0872b2c0c5db4055826618641d78293028e053c28f84e1049220a42c481d903d601541d3839507fe0ac4325864f132a26ec5cd8bc68c9f192c4ba86bd05260ebc099882903d607642c484e10c32051c0a7851f00aa0e9c1ca83ff186e0f1c3e884f9049217fc60d80290c9e0b345cd807b122e0ef465189928c9f0a4c1d78133105207ac0ec858909c218640a3814f0a3e01541d3839507fe0ac435386bd0c9e247235ec133075e138430c8293028e098c1338cb11775193e14983af026620a40f581d90b12138430c8147029e147c02a83a7072a0ffc1588c37078e1f4427c85ff0d4e328c60d89af005234ac326c07b059b127c166464b875e04cc30c8055074e0a4c41481eb03b216242708147029e147c1ca83ff056219bc1e387d1049225e4319c72d1f8623521cac249081e0e8c1a98295097618cc1ca898d1a0626c21cacb9b072918ce4c88b9b135912ee3ce87a909750a4e2708133075e015c1498d86874f01742a7814e80ab07ac30c84e104c604cc4148589075e0154319805d028e192c2078353177a0e9a325cc3707fe192c4ba463389f2186409983af0c6630dc02b8551029d18ce30c84e102660ebc591840f152e0a4c2a88ebe8c331384133861889c304cc41483af09c229741ff8a0c8c33042c1cc8b2301150156099858903d60ebc30c84e1081e09241318c37073201545d74619826620a42c481eb075e29741ff810b14ce0e7c1248293028e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264435988ad0726083c3068a230c820c845474771912a0954340897507071ef43868e110d4a131c3bd859d0b2e1e141c18770912b19dc4b8488b914622a44218867002633a224cc32d04aa12645178015097d1bee4f180151b9104960928123002636541778ba8824f23e412a868106be31946428f6306e603d407981250246049c6ca828707261b3c613880105de3dac30a87ff091a213446d8a2f0df50ee61af8393143a0ee2442c3671b9d18ee191894081c31a2c20b80e10c763672049c5f1148e024c670422781ca089a43fc85500922e547da8bd290bf2fb44a04829986e102205ec0fd0179209655286068d8713242aa417582ea1b0a40cc6a705691fa657d82808e1f10bc1ea44918e1e12423f0cc7312811f4e20e8c17191d1f2e69e89408f830c4418f87850e231c444a047899332256c632893085e31da417887608ca32dec4008805183232543f3848b15d90f563e287888473131c32841958d5208e45f1418b8b720f546cf818b1266065237bc5990ded1efe2638dd48f7720343ce8cd68f5b23ec4a04235846a25023c8c00512051dfe00288fe8eab1f4c72c474f80da29423a4c23912811cde3c18f8509a2402c04380ab0dfb2a6c13b46f788fe16744a646e38dde1d8a36ac5cf0c111b3e3e28fc28d87262c583419f8b6e067a360c4c70c0119460ed86088a0315cc70a412b8b6a36d432888250f261e4409585008d7f3de404d8b948a6330144a0450f9a562502286cb5d04d6346a25fc2550fa628cc5118617175100ee2178f330fa214c407c825904b600ea1a6c34d12810bfe17f883486b3280c4a04301933a23044c442d78a56030e26c84ee80ab1a943de806d0a9e376c263880b0f0a1dec2d085970b3a0c0423f81db1a4a1cfc586861d0c120b5c0618359011601542e6843c81871a9404289db0bba12fc28785110a1a05243dd80c3187d0afe15f82bd0606199235ec6d90dd62034356c3bd12811a5e1d58c9b12f119561de89768ca316cc6f744b19e7212c42ad85ee8c9f06dc0e58b948c9b064c1fb464b8aea13ba31fcc4f09dd14e617c85388c7b0bd412e463b8dee1b8c345841701c118e63ed87d912b50e7639f839d1b3118ce66987d70e821df45798da08c3301b42d0902e8c07253c3ff81cf0f2608a41b8458f83ae18fa2c4c4c715a915ee73e80468af341a4268413d8c4609bc3ef8c9302790ca61948ae08383070447f45778de21d822b4c7f3163d14b62a38ec90a0f03747c045038f5e18844068f970e4513f633c872d0f9223543c98257070e334441243a7836a0f541d341a383461762256ce170c0a182c2e784ac89d71d6452986ab0ef9138633c889489bf1b0445d44c3932e210c66f8ad913f512664e6825b07923e7a231c3cb070d106e0e589c487a7227c48243d187e627da1d3c0f5031616e40ca43a592fe327c83b83cb136906be00281ae839307240a343a38ec20bc4199427d9d6a09f214fc6d90c7618e414f8760873b20d40d485d8873716bc58e43978fce1fa45bf401380260064143436786ce3eb21cac4eb0f3502763b1809d0ec109ee434832f04f62e5408180ff07110e4e3e4868114650e2e31789fa86732dd465e43158b1a3522187c06d1d010bee34b8d54852301b414842dd963210220bac26b0d4605d2166c5471b510b2e2458487089d0b0e35a8e44813b027419942c1970e385c30342b18f7a168454142ad8ca2195417b825c852b033c67983611cd509963518264852716cc3f681411ef2026c6988a4685231ef46eb428d9c2e103a102c4cb0b1d080e1de8aae83d7103c20481e90789076631286d50f75070e2e4860682eb0eac1ef8c3714ba2fc20b9c6ab00a905be2e385970c0d057649f87410d3e04f621c866c81f716dc07d8d7a8223015c02e804f00460ebc6128111073e25ac077852f1839044613587df004613e41d78b81184a1edc1cf887f1609032e4598e5e80ab01742a78dd08067128c0198bac80470ebc4b6810f0fc229cc088813d078e008c2a68055087609ac5c18a7f190d01564b6802302ba04f41b583af1706099c06580cd04d6043c3f081730a3a16bc2a683c70222180c02a415d92da043c3f083af14e600344b6810f02ba04441d781c3196205bc0ba41c380a204f408883af0242099c1f382ff054e08ec0d7897882eb044480f813c82e725b43dc84e50fc20ebc0878a73001a321c1338cb102ba04f41e3811107ee05be0e189128047008c09e81ad078e0fdc0884023827a25b408783af029e008c02e80571562321c133826b02e6022a0aec13d12da1f8408783af0a9605745588c8704ce09ac0b78a6301160e9c0b9c1a908762ada0b7c05703da053a0aec96d0a9604f43f0810f075e008c82b81ed0726298a09ec96d0fc2043c1d78b670f7204f42a58ab10a2e008c2e681ed152d04f609e896d021e347c339860f0f8a0ebc1cf82490222189c3298b670f7219542168b770a9a25ac20b8adb1eaa0e5c2d7851f024206bc4bc841b13a6086c75985d713d2033454b8cff00ae052e72185ea827b052c4b585410279052e4b6810f075e0e7c1338b670f4a1edc02e8bb918f22ac40fe8576827b04444b6810f1a3e0ebc1cf826716ce1f841e88a7308760e5c2d78a3f027732c40064111805225a2065c3af021e139408880cb1d2e06842b6815c80df11ec24c806f1689) (ReplayFast.packedGroup 6 0x2fec4a0470b9abe2502384cc5d12811c166a089408df732044a046bf973e250233bcd0b1281190616389448c77230c4a04615912625021a3c3471281183652d89408807100c4a045ed958e25022d9d015128116b67b0894085cf0b9c4a045ab94be25022bec84f128115865ec89408a8f0b1c684452b91da2502294cb99128112fe6778940803f007c4a044b791a62502250cca7128112666368940890f2a544a0406b80d6250215cc2b912810b5616a8940856f0adc4a042db85b6250216cc2d912810b461688940869f0d3c4a0433d867a250219dc33b12810aee15d894088631c2c4a043d38e1225021e8c2c70e4501c6038894087830f044a04345868a250211fc2c7047d01e6163807886b70b1c1ad42bd858e0af21e6ca0912810ba6174894085cb0b944a0407580ea25021e2c71d12810ef638f894085c70b8c4a042eb85d625021ddc2c713f10ee616383c487271c144a043838e2e25021b3c71512810d6638d8940846f08dc4a042318462250211ec23d12810b4e169894086930d244a0434b86962502195c3bb12810c863ec8e02863314ec7dd42f7919a3592170c6f9039e0e5a158c30d0ea1076627481d8850f302c42889408197312c0c980ca84ff302c4a0427b8c12181424984d283731d3c4a0416580da16aa0a9c2f705f229ba0a7c1930b59025612a8095174d04d61708940824b008c49540fd92ae008c4964099896a1d9c04c85ec817316cc3f687c30ac234c435f8d210bd621c40b280b902a502fe3968012816f210446b86fe80ab1fac6c140398e1a38442d080550ae624541f6897a802700e400984f904f500560a780bf02a1004e009867703721a0412a801505120c8c19680fd016d00560dc80150072048412a86810f92049432b82b10ece11141e98859195504960dc832d12d206e419189410026195401c801503de0c446148124816f25044cf899912fa3ffc3de806d14c1004e0dc80150072048412a86810f9204941c9865714461e5c0c7813506322a344368013085e040c05b82868027049412a86810f92288c0c782b10cae00e4090801506320c6c42e885304fe012400989fa86330ac43b187670dda111425b885907a50ac61978ff8850f11143b3827f13f504d601c868104aa04840dc81250f92288c0c783930f2e0a24546886d026a1a0412a81b9051203f618d81251446063c197884d050e03f47b541b9877206e213dc12104aa1f241c9861706be0dc44fe82231109097e26386a50f0906e621e80150072095434087c90372267c4dc8e051326153c2638677135e1a94238825f006e26143e0828884bf149426c8e051326153c26387bf0d4a15cc51841b992ea09543e481b91caa097c4b686811c0a25aa12fc96d002a1a0412f8255070619dc4c0425f802a00e43df85730b42311448941b98372268400a82550d021f2470289950cee0e0c4d841b98372097c38a89410e1a1b6400a803904aa1a043e48e0514062634488854f0b2e171c360425f802a19dc12f82b1002a38442b982550d021f2462283830e6a195a12fc0150072095434087c90cae10bc4c6825f10ee31ac48e425f8ae61684622891c837300540dc8c6513320ac4635891883731b64386871506b2266204ac2250026025200ac2550d02288c00a852b07261e5c3e480390242150432b8431115221bc09a41258d02273a00ac2550d021f2451183930cae273c0c78617024a0f240dc852901fa13fc00a832d06560fcc42e88b6802b005414488471ce621320dcc681139e04941c986170f2e095451187c90cae00e409083c9079a063c12a86810f92097c0dc886310da04d212fc7c907a2005418c837306ce211a0dcccc9012e010c0ab88a70861055e80985ee826b040c05b89fc824b22541c986150c2e1e3c3cb860d04aa1a044e786770f9200e409089fd06e20d9c0098f6b108621a408185291c961f244fe836710d2040c0008371041e28744a083c7024a2a3c09a8157137222c44c1415782ae261458b8c6b1245055e59f84a112f504d64de8987167e26ea092c7c9024a0bbc13d41278db21c6c31d8762824b378414487630ece025c24383d30dfe227442a40f5877a28744a04083884a055a01cc8f9026a00e42a2889504aa1a043e48fa714460e4c32b89cf01de03d43068617085a1bec177888b086210fc02288ad0642083c093825f151e020c79a8413110e191c2ab87a30f7a14644cf408385de03d40928edd010504d612a868101f2288a01cc8f9037204d412a86810f923e9c51183930cae273c30b80390a8e10c445180db108500e634082550df60bbc07a84990862228c454884310ce00e40098d8889330bbc07a82550d020c8424c812501060fcc5af4499813203745af40838106223a09ac2550d0212645118393139e28bc2be80f50f1e185c30a8547008a278c4568125026a0c6c0e884bf003a113c254875f148615fc3fe41b98372097e34088f904aa28bc3e4857d1f4e288c4f188ad01ea0c6c12f457d8d02095451787c91f4e0e4c32b8a230c2e1bec21880f5063628820dcc68104aa23e429f82790f920dec3208005130a0e4c3ca86170c2a3e9c4e78a230cae0f1c07a86fb06220bbc0dc892303d213c61db840e837303640dc84f11a8a15f4521464191f2225429f87bd0ee21904708857307261e5454c4641912a23e412a868104f2)) (q (ReplayFast.packedGroup 6 0x2b6389870d014e00c43f8847f0b8e165c36086051c3226340568488823f1c4c01887f11046171c23f40a78062029c2e38ce30fe2029c2f98d5d0bf2172c08f88f90aaa1d3c09bc00501ba0de4112822b0e3e24b208fc0a70b961fc42f98d5d1506047c6d286330cde1e743d0815d0492173c2fc87410e461e04188813704560a144954137926a30ac142411f814e172c4b680a70a9e16bc5b7896a814f00c43f880a70982133426385fb12d602a405688330eda1d14541808b0f46068408f40ad8fe23574411879d15061b6433a897081531fc441b883b0f3a1db454140a780621fc4054883710761eac3a280a7011602b42fe819717ba047e2b8847e815b00c405640a78062029c056c60702de27fa053c7f1015220dc41d87450fb61e7441185fd0b1e076c05680a71aba2a0c48988f906ce1dac1da86251846240a054c969015200c400288f903da2092054c031154a1fc44118969000a23e42a7896b1aba181c2448a65105a1e041b3813712e100c63f8873f0e0600c4419879d150602a42fd82d081d71f044bd40a98e7e00c441d80a9053e2a72054c7f10062208c39f8703107620cc1828f5b0fb621ec30484c7015225ac2178523094a0fac0d2879d150615cc33f8cbd019a37dc0a440a98e7e1fc40188833060a1f6c41188f90c6e0014487897a80631fc4381873f0b9e0c8439180eb0b42076436b8acb0f421ea43db86cd101a0eec07587030fe21cfc0ec86d70c3a384c477843d06421e042e7874b011602a42f98b0f15f21ac42358e0d000e00c42d089130ae62c6c08f81490279076607585f30e7e1c0c19087810b9e1fc43a5808b01522c6c57c8af31c2607643ed83b3119a1cfc07585a1122615cc09e41d98da6173c39f870306421e0457c8af30fe21d2c3918e1308fa20d41378c090a8e19041f5800b06d208040ec426f82ba296413782bc8a8f1ef407585f30e7e1c0c19087810b9e1fc43a5808b01522be458787231c2610f4358846b1c1a002415e413d91f2291418240eb8e7e1c0c19087810b9e1fc43a5808b01462c6c57c8af30e462c3c7098d5d1ef62a0c3d0879d0dae20d432083eb0786002c004813d153e1ac40bc887701d50c862e787030fe217d42668a8301161e843ce8a1a85a31fc438187811066108c3d4879d16f21b5c54182d10b420f0a182c7f10642151c4c483050c71151e3f88321098e22243818b0f1a3a1e0433786a50d5610f418889991262183c44f85cf0e462bcc2a3897d0efe153c6e1489f8fe20c8441d842314ca0ffc44f86089113131c3f88321154a222416086c1113f25f42a7877e9113131c3f883210b9e171c23f8713122a1e042a78af30f131dfc4be43058b8e173c3f88321087e10e41828aa508fe357438984c113322a0c3bd87810e461a2c3d0831115f208ac49886b116e22222182c7f1064210fc2e78703113e357454187a10f3a1b5c41a83050116133483587810e462be415e86b1027a1e2244fc53b0ae616844f046398fe20c8441188330f3a18e446785a1113d233e3f88d5d119e2a0a48ac7130b3a1e047308bdd05fe2c6a472ceb7122623944bb490590a2242237bc1630ded1a8e3518bb4846f1c7411b8134920724a457f8934810711a423880831dd124065798e48870f06141c348fb9c4a25e2476c0011261239e6d3897491cb168443b48dd91ba25e2010c54d00ba1aac66e87dd086e008470348dd8c4e236e0d789688947128c04548d39c5225da466c0151611230e027814f1266383a0f1c1e3122522f61a286ad082122ee635832b8656244a296cc6f06be0dd463a852d1d92086c17688b71752289409848b7838e39f45e148b1842609344fd8d67179922b6470884d0e762c42453c42714811b763ee86dc8dd30d7c1b88dd320ee271a258c35f13d61a1429b89d30c6a086c0df89e909622b8c1768dd3109912c636d86e919fe18fa023c6850a6e105c29a889913a6086c0df884310aa011c0e584b11a5a2b8a44fcc6b12250ade7d186e7028509b613682b719652276421887e895312a43b346198c32244a233c1e912250bbe715812a85db054c3b182ed05de29ba14fc1f11afd073e2098cf9053d033e0678467039d22662578541089d22566088c34832b0d140ca46dd84ca2bf400640658fce1b740324787829a2dec1e78e2d0f0e2dfa449c1ef050d0a363e187e50e4a1d0c41083c70519223e6cf8e5a911733146658a46910b0c747058dca90df0d2463b486d875a1ab4287908107ba0cec2044867861a076a42cca2f1751180e0fd8d97107d0b8630586070b8a15520e7c6031cd2073c1708e4a87b713041ed484f86a61a9c1d580250519210621d8bf488c703fc231424f84b2093c49447ed800a2422341c6831bcd1f0600288fc8dfb0ae404546258dfa0aba1cec47d073900ce0428a0b094600cc783439d8fee0e7215dc62505761b5a3c8c6a71a4900c60188e0c8ee31ef438c859d150518de4ab800511ed18d6691863716d618d437481bb0c2618fa3a7c79113011c563f9871482cb05944a042c79f3225020cac195128100be0178940857f0b1c15f41eb858e07aa281c2c70a05195632a8940809b01344a0420384062502037c06f1281186630c894086cb0d944a0473599b62502391ce2312811c7e5a389408e3b356c4a0471b964a250238bc2c71b09190e32189408e2b) (ReplayFast.packedGroup 6 0x5342de800511f20dec7628067042e08744218869020235ec092406786e20d84471884310b60c941fd83f50396193c1798066817b374c05e41df87e625da001c3f3000625da05ecbab138e0b7c6f940038b5e3b144898e3d068e000c3ed80bd12ea366441b83c71d1638440f989710b7a28641fb83f511c606dc19240bd800a0d1c00188f906f6205c05e8da7137e2e5c1938ff7078e064c59082f90bca1d9c349867919da24aa05ecec5122638f405e85b312e102f600180bd0a6e0d1c71e81df0bca096c3cc84ef083e238c80783fa84b738f41a380030fb602f40ef84ab0bca1a1429b8997083616bc4f5864d04b60c741fc83c7106d096e0278bdb08ea096a0efc537132e106c3ed85af0be206dc0ef8f5f0e4a3e6c41e425b972a290c42184db0abe23620efc31d109a2b4473140bd8a6e3b14489804f068e00143ed88f91c7a15cc2ba85810bc617840aa868503be24ac01184d90b6e02f418e83311c822f6c36d836309be1d8205ec0bd07f1077e1968d4d017b0f1c4224003868e205c1f9800304b625d40ef8955029e0d1c40b8e3d1d8a244c29b80bd02aa15cc20d84c320ee2e520aac3c10f9625c205ec35f029e3b1429b8685096227ac21180bd08362b8c276838a817b0d7c29b884d172a218c42388710986232c26e80d50aea170c0aa80bc8847054c44241df8a6e369c4df8b970b7a0c9c0a68ff7032617942f186e9164221244f482f9119622843b3876503be1a44378842084b7255412d8a6f0792108a12dce3d068e16bc411825b08472eac0a785af13fa0d1c71e8ec5122603544e38422868f01a44bc41fb8c2e293a001c3611c7a16bc0278ec512260dc410b81f7078225541c283c7000625d4228860c80070d841b881f7179a053c0fd821b042e000c71e8ec5122600147fb907710c6373440b804f09b216c43cd87ef0d6e25c41e087ad088e11fa099c3c115820ebc0068051068e04ca211c3c106ce07cc211873f1d15077e62d81df09dd0fce29b85831002393c7d18c1915861f9c245859d11660dc431786510b06050c34888c1095e0fcc5e2864e8b3b393c7d183f707ea06dc5d88142863f285c17242df9e320c92131c31f05bd09861af804f15ea2e12099c04d026508c63ed83af04620da413182611e621c722cdc3490d4200ba2bcc4a518c115c62e589788a930d4c0ae45478f662efa298c35f06e2087445d40b98aea02e2291c47b08fa1692283c5790ef512b63b6876b165906060c0891286131d0c1848666894f30dc1ff84cd0f09126e2a485c50c111226265908488d7296436b4459922236b44dc4455885a14821dac59b12250df637b8912864300c44c942e18b9a022a138c3ab08a907a613886648387185c6c54139884e14c208cc7ed1309029e4ad8ee711ed00e615c86d6806300e42cb8031014d02a66158246806300c419088f90072165c05484bf1c2211e41df81e910221b6408c84c70c0e17242b68af30272103460f8aeb12e208ac495868d02b732bc5a941198072165c3fa80a9077e203c3d1879d03d2070c4088321097e11e401882e1099a1ddc09c840d0ada05640ad8c3706fa0fbc08c83b710821472190c0390fea165c05484bf1c2207bc3df83210a9610e41da83bf1022203c51b895503861b643d0879d076204fc0bd856d02b2324457987750eda103433183c708b2321449a4459940619d449743b5876a244a1ddc5c91469070e05480390b2e20442088af30eee070a1dac0390b2e02a425f8cf10072165c7088970864300e42cb8e11015212fc0f7860508f2182c266856d027225c4115849a82730efc0be813900f10bfe6178a18815300e42cb8e11015101ee36c8506807300c44bc807b05fe01a470885a1122615cc07180391b1e23e217fc07b015300c44bc82ff01510c160ed854b20f50bfe01888dc827b08ac0b7413793ca23e2054c1af130101ee0548703027a244c03d811f026e01ca03dc07b0d5a04f40cb891285a3345c49542c1985e0a7e615837084df00a40cbc197125508060718a2a83db1c0c6df8a591a2507662fd854f0f021e14358873c832f038c68b416f848e23e203dc569027a01ea0aec1ef18cd04f62d083bf1ef504de381847b0c3a1ef440c411f86a631da056c3111ccd02a623f859d14263cf4053c9131c2201ca018c031015a029c2e38ce2814f047c05382c11c3602a208fc031154902b6018813d00622a940538137015a1fc46ae82c10f7e173c579808b0f021e143a0883116461ac2056c0a7015a057409b8e1702de0b0408f85cf15e631dc495416f82ba029c09b8e1702de00c44ff415d806204f655280a7099a2a743f8813c815b029c3f88031015a133454e8aa5027b2a0c054879d0b9e37a2056c0ad014e00c409b8e1702de27fc08fc2c10c16172c2aa40ad898e029c09b8e1704f21fec056811f0be6116208fc0a700622a9416040ad814e131c09b80ad023d04de1a189a4823f022c70b86d4815b029c0188087154a12b2053c7f1014e02b409e859d0ee213045ee8e61023e24540ae8b1b0b961c943a081db0f0a23e43a78137032d0686002892c832f19bc3a780eb0c1e266c40b819712fa14cc10c41979cea1dfa0aec74505fe1e0209ec031027a11fa08fc0ad014e1fc408f413d815a029c3f885c70b2e047e3028e19094e2a0a056c0ad06ce08ac08f86d915ca))) (q (q (ReplayFast.packedGroup 6 0x24425e869f0e26122421285f31f2e1e94100812d81221a7c0188a37186e23e46b78553037a035c077812d08e516a63f987030f750c0e34f85a9097a11fc39e870301be1df418182bd069916a634f8031161a11fc38984250c061e143bd8d690cbe28dc2a9846880a7024434f803119ba10dc23f84bd0e2617cc212846d08d200dc029851f0a0f3f3447c4091915625ac04886d906ce26ac4b84091806225ac04885410566127c5eb42b3877e0ed4408424393b20efa10ac3b103c21042048c8ab00620fc42fe847b0d6e36f439e870301be141c159866f01222634497804f0a6e127c1128ba506f223f411380e301aa31341df829309de28dc20e8955042a2dfa110c17705d6090c0b04091915625c401885fd0e0611ec39e849f0eb20fc42d48b69041e024411084bf0d5a0d3417585a30f0201ac268409196da037404846038d422d322fec03108fe14dc389849f17ae17ca2fcc2eb014a13422f9c3bf0b3a204224fc5730b0a12061df881081c3120401888110ae6127c2ce85a901c2083c1a682ea8bcb1a7c4d445e3930600c44c245e1965618c22eec4591b8d176e035817c8baf209c1ba40118d3e00422c7c6cb05d5069e28c81a70b1d17562ce85c88ba30de41b880e506c227c20a8c05301d205422e7c62109b6145433685710871172e03a82ea80b7022c38e805a85631454158850c8b930ed423f45c781d21716073800c8b871e743d2896707ce022a17bced51da63a846fe8a1504360bda2dec79f0f3a0fa428641d78c0a38640eb808a83cf079c2cc86068b672be454445b187261c8a2d3c4630a050f0e392870f08b1058e0b183c28b47058c2d343b982c60ee2076c16301d901de0b1807682bf058c0af417782ee244a0bec17d122505e60bc891282f705ec48943c18782244a0ebc1d71225079e0f389128b431684489459f8b3e244a2ccc5991225074e0e9891283ab0754489406b80d6244a0b5c16b122505c60b8891282db05b4489407180e2244a074c0e9122507960f2891283c3078448943bf877e244a073c0e7122501d603a89128b3b168c489416982d2244a0acc15912250fbe40b83ee8b1f205c2ed4575902e1d5a2b3c8170ea5157e40b85dc8a7b20f44bc4515906625e2286c83712f1140e41a897889bf20ec4bc44dd8b9e25e226dc74712f112c62ea897887cb0f944bc43e387c625e21f3c3e712f10fa61f48978895717444bc44998bae25e2241c74d12f10f861f0897888eb20bc4bc44638e8a25e2230c73f12f111663a0897888af20c44bc44518fae25e2223c7f912f111063fb897888471f644bc441b8fb625e21fcc80d164e20420e8c88b03a1038629d80e087ef1e543c5418b8f9e062a1aac7cd13dd08be1af822e80670d5401942198fa20862131c00504c50fce297865a873b1f0c40f438b800a25a21bfc029109d0dde2c687d2869f01f428643478f42140a192c7c70d750c763e88e7485e7151463742df8f8a293a136c7d10d05096e348889884971f5423142398d1a24aa118c54f0471087e26d864a83e71a6c28a41cb869a25d20e2c7e5104106de3c6837e833f08d41364175875605d2015c6a7005505562a7844082971a64478413b86921852012c029004902f63f980bc8267189c22c41118d5a1c22080c06d10bd03ee1d6837681e31f7457e40df8e0636fa05ec7070acd0206407880d08622a9203ec0231a9613e421c40678b1e244a026c5c712f1012600288f8808f037c06989f08007011c001814d0b7a02f44aa4003809a011c001804912aa14dc02785eb036e265c2f4809b000a0d7c568806714de0f24327884d10c221ac0df8103043e316c241842080cf14dc0fb84c30c9e0f2429e404983be011c4aa804913f90136023898e809338f476289130ae613b40f98155096225d2023c1df068e38f40018ec5122614dc00288f900ce01f4023804d0ae617ac04d85e9132e2e8c0d684a5019a0394078892b009225d40408e8a809300142578693065a0a14145804910aa214c421824b10b903c61d78023046235ec07780f1028e099c08840f1875e2b0409d404d8a6e3b144898067000a23e403e8e3d03e605544ba86851a8e348c29a804d12560ebc0118d7b01de25ac02e80f1019a039406a81bb029503c66908be0809b001419682851f8e39cc113804910fe214c078885d1a42092c66f404783be3b14489800300ce38f402381010006077c0238ec51226019c1a38e3d0a6e15cc2f484a51d1602044ba8d470a6e24ac35b82130446013431f40818fb612641ce834f1a290136107841313e636c2023c20f00ce00141a388f91d8a244c01182311af6011c2b98cbd019a04ca023c0ef068e3b1448981f312ea001447c83af046209e41078e3d02aa08b4023896b00ba0134644407d80ce001447c837b1c7a013c76289130a6e02040db85eb090a17bc2b9857503e625d4707807d02aa040410d8225045a008c26c8dff01f6067c4218cf30c060fe4451875d149e10ca080c155044a24aa03ec1b7009e14dc0338ec5122617ac2b981f312ea383c71e857500fa001447c81550d0a03c445188550202008c495832d08ae3f1a080c1b70a6e383c2f784d91bfe067c21983f90ebe19c2033c005068e23e429b85bd029a019c0db8b910bd62e5c1fb857312ea0f1c0c781c5150235ec011893508c230ac0dd8f7c80cf) (ReplayFast.packedGroup 6 0x31243f64117815e118c00d81130ac608c401884c712d2045c24d86090a3e15cc0b3899f18c62422089cc43015f12740578083048502be05785991fc21b642b98031100a267a057c0af0036131c10482730f06044c1ab8af3028a137426f411387261b2401886d9022604b46248206825b006c263878306221b1c1c986c908a219942818249078e04b43468ccf130104b61c98031189226cc4d741138db215cc0188113025a0a3a089c01b098e127436c8573087a0a5c2a78112852f00c4402811884e708241c98031015e006c36c85730d3e1aac139828f900a24ea139c805040d045e70b83e3022d082624e847e815f12746d5401b803600c43ac8c4913260824099401b893a1b642b9803104e60a3c4c6853b00361b1423f84650b31006e24e828f0106263401885730db209cc29d86d90ae6090c4cc87c7197a1364061801b082a0a5c5b7842f0b5e14146c684df015e0f1c4af856b070a096442383970ff90a5e24e8451025a23ec281893508fe0f1c1c98ccf02cd0a3e24e828f117e1a2c8208459010604b4497428f806215cc36c8273051e21441c9428f80620a3c24e8083052e090c4c485730db209cc23f8ab30b310a5e01885730db209cc24e86c508b211fc57285590b3208b417b428f806215cc36c8273082e1b642804273932626bc345853b082e36ba121c5710846145208bc5f7022e385a104c57307da1662103ca03135d07b629f853b11f906962288502833b004c47b419b9276004c4b24199861a15d43128057028b0f941f1808a825b1a8422885150a0617d40d48c14823b020c47d847e822f118c26f40af88361452055cc3707ba0ffc26685750f05024620d83e10a19020e223844108fd014e041803308b211445a8850307ca2bcc1f1808b0bca0f841e3851500a6158c255880f08721e84336824914de2552029c03308b211445a8850307ca2bcc1f1808b00a611fc018803308a22d4422c850307ca14542ec83e115e60f8c0458053010617944558dbd0e063dec0f687810b46142c28880ab015e255420883b70292033407480e7001a0aec61589fa810700cc22c845116a2140c1f28af307c6022c1df85e5115601ca029c713098a1e02019c03300a6384402fc24312e1014e0198573077e3ab40184033812200cc21b842d006214844b6403380a61fd4019879d101e0ed43ef82008067014c23c8091140a1a7c01987a1040e198c3a1808300be045c1d88273001210ac256812d0565045e048869f00661e84331874300be42043d18053006210442058af30ede06940d482b315762d944b6405f8106024434f80330f42198c3a182070f46014c02f8353022e0a5c1478a751759045e01880910d3e2814029847900661e8433181170eda044c2a9851f040e1e8c041805f06a6013c3a187250ab210fc3ac846d1e0e2a4c0038d930a3a16bc2e9808b011a02cc0d6881f0bde12143f58d0e822f024434f8033040e014c3d187a10cc6020c02f80310566204430185730331017e3a18479140a1a7c0188273076e002c004842b022e1224408805f0ac611bc23685530ee6364c55d41178ede1db4208900508d9020e048869f00661e843318743040e1e8c0298479140a00c451b808310221dbc3b681130aa6045c08e851d033a022c03981e4823b40246c0411787320e4416e411388d23ba4238408380661e8451b88f901221a7c33187430f46014c0188573076a20242b181bd0912020c2a98b2f0a0e15e42f84083994a2aea019c0530fea024434f880f0ae60ed42b28563028a00cc089811d01062aec08b839907223e1a041c031146e23e40de880f0ae628142a98082823b024434f803104e635a41848743081a1e0c0d684a50a6e17c2089c623041100ce0a280530fea203c2b185650122281434f8031152209a4089851d023a022c01984530762154a08ec3530fea203c1da8573006204740cd841107620a5c2a9847103332cbc25285f1037a23e208ec353101e15cc5028031145210342a981ad0107020c2528b2f0be1044e1a98113023a0664045411d810a00cc1d8811c82270d4c23c8c210a9a044a0a2c0530fea203c2b18565101a11e40488a050d3e00c433387430ede1db4041814515222f942a98abb0227364c00381130856128a0a2c0530fea0244502880f076a04b649580df997625c2029c0910d3e04b4029800701be051423f84bd0e2640ac24488110c061d0c24b846d00be28dc1398207101a1ebc3d38668840f1e843ce8668828b1fcc3818fb31615037e09680910d3e051432f86610cba40ac23f870301be25cc15f834c828b024434f85a908fe024425e869f0e261dec3c2834d0c0628141818793053d04b60488a050d3e00c41fc8145086e081c2d4847f097a1c4c2f98f970912204430187850ef61e9424b834d0e4a04b414f879306be36d44ad42078d3e081c32f80df205611fa0a2c3f90c46024434f81450cce198c103879d01be3e5c23f414581221a7c00487250e7a1d0c23f84bd0e2617cc24488110c06125c61d846d00be42040a2840b078e10943c989e687f30024048869f0f3e1f8c3f9847f097a1c4c24483f90c061e143bd83430e4a0c0c234846d00be42040a2840b078e1096027882086071c940488031086e17f2029c0910d3e00c40068053060616a423f84bd0e261dec39284250fc617f66da896c884b)) (q (ReplayFast.packedGroup 6 0x2cc2cf829d05d604d4365872082c3075c3048573094a1ff43b087e30b9505761958a5d02ba01ac0f883c702c21334102855504e50586035832b14ba25c44ba86e711f217743fe85730bb60604060816108fa38fc1e64369806a0514115836908f215d41dc845c8bbb1e4c41c895488bb15d422b804d006a25c431f83e508ba05122dec66b12e115d601a814504560da423c897106561bd4767897507f33ea42ba4369806a0f84115836907f21646617880687f325c401a822b07fa0f84026814503e20f9452e82ff00d60e4c2fa859f01660a741fc847e872701ac2ed8c5903010da61d888f883bb102c20481dd15e108ae4bb803512e20da437a83930c7224a41f0822b121625d42c884df15ca11622c8c4dd15e638ec24dc66f0ce6126a1c9c39306d30da4495445d899a16f21b4c03508ba072c01a836907c216444b8436986d225c22e1c4cd009a115c2dec7e10b6211fa1b4c225131d09d608580fb04ea0da47b34207925223cc20d83e1075a07bc103459199761576233832b08190f0e66084dd0f6602421d2c04d08fd0e4e55c89708663114422084db0a050c662648dd4827f01ac0c085db01ce04fc54f81d6847307bc1d683e10772102a0d5c4dd0355081e184852909ba042c5f9809081d311043a840c3875a122201ac035006225d44b88da7047200d44b4800511f225c406189d9075e2d441e081e30b4202042de85c300ae01ac2ed863b03020304074800c818700d4018897512d225c400288f916a2030c21185710a96143430583c712fe1682061c97112d200d4018897518fa25b40618954806b25a40028035120a00d411c89710632214427c8023040d0c664b8823910a2081c1d7899f1b4e08ac4ba8319132601740b98231087a34e218cc43f1eaa0f0c21c8636843311643508782806b17f44b8823912d225dc10c854b0ae217844ba8349006a0cc42c8831912d500d6263803518ed0cc64ba86150a9615c40f186050b32092e2cf847e8187149426c868506be0e945d5814d20ee092c0df884d066215ac3178d2d0c5615740614219800a23e41c9821912ed15762ae879a843308642c8831918aa25d45e8886f12d508662f089750bca10e410c867313ae177210cc0230bc225d429286410db218cc10c896a8b7b13742de4393872625da2f2c1e30a9e17921c9c5e112ea192c339863307260e0c08e464b8bc225d40a68ed516f6190436c86f310de18cc32685250432192c4ac464d92b6192e5948baa8c83053471d88050ffe06fc2c683968bc31b9c2f043e788360f9a31fcd9112e918e657f89708c6f09ac6e343e784ce0f9a24ec04f06be2e7424e80f9078e092426f8a071b8d18ce22c8704847308e449540479c9a011a11cc0df0471188e20d85150a1a055424183e9011518562208461048518363d8824284630224118460b96a215c4121860510ce143219bc54f066d180e496800511e508e611c85fd809225a222ec68912e108e611c811308ba173e4ba8da712e1117622e892a87db188421b83ec88bb25c411c845d0d1a048411285cf12ea00c454588e51325173e1968c3888bb078c4c285a10782204436c8943009a08943028c8b0a9e25ea19ac4510882173a11cc971066a08e4769433583c625c422e83350a9e17944ba88d10bc1179626386090c161374026859f022e11fc23087228bc3242c10d822d100a1ffc1bbc58d0fce249a19ac45d12e224bc34584170a760ddc19a85d30dc22dfc74e89d3037d174e29d84170d1617847c0445d92e208941b8837908ba13b456145cb8e4a090a2e3c69f0bca151e7c2845a82370f841d580290836077470b826714d60e842a3836b012215c408d4035806a18020edc48303b512861dc8a36867b0cf4250823189ba08c22d4c53b08c9163e20d846707c20eac207835314ba137428684df0afb1ecc2208a7d160d15e62b88ab68aeb0d4c350849a8adb0d141d584068ad700144fb83fb07922ba22b2c54501ba2d4c5d285d706c20d8c2c08de48abf1b1c3628bb48a2327a436f86f111690b161de85ca846f0024162823684230c8c108450b896215b429485db02e305142064169869a1e8c3d2857d05c60bac15c816b02e205a4035807101161034629800c890316842404507809a0242282cd3317522d02280c1e10302051c0bb83b5168509ce139860a8997115c30344c58c0e00d43c044bd8e4a004c22c44ad849a27c2251c6790e5a1b8a24ec7c9154d126e22c87831f0a133422d44898e3607540f28529105112160f2808a88f307c46ee447186a20512237c1db1afe022a1f3c3e707410a8e0f78608853307bc02b8145081e0d4c52e833f05460a6426e84df1a1a1d447a384410a1911b6265878088d30f8420d850288b711440a28083072104362a584dd0219114e26e8a5c885715c4286442588c21b5a1fcc58f02690116022825a87db114426d844108d619b21eec663048610e21ccc357081d0e4622c850286130f84207430380e203a40c042fd88b6213217bc72b171d0b766358964857f002471382fd16ad0aee066842d1e52052214fc5c7028d0a5e3d184e503fa0032147c8a70db909ce08b86090f02158c2af845684e3309c4b24209875a03ec480420795fe259201ac035015d04b61ae8270822f02bc36c857315ee044e0188976815f00c400d80af08c6044c2b18231022e) (q (ReplayFast.packedGroup 6 0x13b4159879d01fe140c286840d0e4a16bc29482df013217ac0c18253148d03fe0bf808106560f940a2852900d6088204fc08102fe21b40f0827906560d9c1a68955081a12f41fe877c811f2d44040817f006a25c41cf816b00a625d4125808f11e60d1c49483e101220cc40ae85d50656204423c8734811f2cbc1958697011e15cc1da859d013e23dc23f80dd132e2e9435b889b1a422f3a04fc32b0d2e023c2ce83b516a2014c4ba84750f420d1c029897508a22d4423f835f13d60cc426d822b07ca145447e86a30541023e4aa8b5100a625d423a87a3068e0cac4088431077a1b64029897508a22d441f8847f05da087c47e836911fe136407f85af0a1623d40d6808f096a39cc1c6809e81ff0bb428a850d0e4a0f1c04e80ff160105ae01a839f165e2d44040817f065625c4307867302d6077447980dd048e083c116821b1a420a744ba86af068e205449486750c620f842348091125e104c21587250b5e2f0c2f783d5006e31fa14ec32b06ce12fc0b485f3056611fa0b5c32b0d2e05ac3ac86730c1e2cbc1a2841116a20a7447b82cf01ba091c44d8d21041e086c16288150cea18c44ac83f708262a642b9849f101e10c439a879d054a0ac214ec32b0d2e05ac3ac8673165e0d142088b5108ea1e7423e857310120b9c2d785e90bd612940d686fb028a01ac059829d05d50b9e3078b51065614542868307028a01ac173447d96a219cc19586970c1e05ac23a879d0eb2204436c83bd086219d431882b108260d1c1958345082211fc47e82a58a1612ac0f2843d0aa61354152447586561c54139cf970b92203a0b5c34516a20cac4ba810506ce12fc088827308ea0f34035816b028a1bea23ac32b068a11d4208439f81020e7c49544798a1612c424243fd87fa1ac21b4c4ab14760da223ac16908c23dca238c1d5090911b622c893b13260d4c2e3417f82fe234c4b8445d88b207540f28af30a8d115e3d98cc082ff25c40bf808100a6239a1d0c3e10741114e3d9844716ce1762205c14503aa102a208c409082207940a2442b835a06d4206831109c105fe4b8817f0279107e70488f884e72d441f185a682ff02044b88273083e05fc4bb441f8ce6107c769893a883f00a417f427392e23c944b88035010209cc20f8b6d12d5107e4ba83bf146e0bfa200c343081d09ce1e8827287ff118c1d143fd87ca0514579846c87a33b1401a43a3875a0f8420d9081073209d4045427392e23c9404081e112e219cc13982ff07c20eb41d08ed313710e861df840a84e7020413981e10746106c1f083ad07410e8e17f89708743103c579834304e909ce4b8827312e2020402e83b100520d4c3558dfb0c4a083c2318b890ef90e7e0f083b1077e102c2388214870f2af43124021804225ea15bc2b712e10da622884e3095610dc28e421f8a6e105c10f8daf0b02174a0e9c1d302b205ea1a3c0dd0a6e1a1429642cf883e08b452642c39b3e16dc56b42c193d605341b8821b037e27c46968581083a36ba115c5370d0a105c29a89d3043e096c10d81bf17d234b4429857a83e30e8c3b44021804225f20efc35f05da291c0c3838683bb0f044068ccd101d05862288390810302044b441058782203440783b5020903062118502815314dc07184b88103000c01a405f83be25a201ac971006a03045a880310102017c4ba81610d5a02a470b84011e4a0572054c0350182020402f80a912e1075e0488453061102a60b086ad006225d45a881d702c21ab41ff80a883af103c52e84dd0a1a3c94228416188f205140b041a587423c8c1cf415d8906069202fc0350182017c04080c1006a05740b0cb510816077426f85030bee0b3a0aec035028a07c4040841107c200d4160834a8103020406080310b9d02a601889750dd6058476840a5939a290a040c0c1006a02041d88b5112e21ab4054857103ae0f940a283e3080a08ac40886070862029411b89d902ab176c6938180815302a44ec815c81531ab41d88145080a27642d083931c321b0c3034081806a05541d688f9015200d41f0808100e6119a0aac3b712aa25c401a815503de2bfc040c0c116a200d4356840d0a521374286879d010105561db80c112e20554211854b0c1608ae4ec85a082ab255401a81450586055421c80c100621ad411583fd080a25c41b48451068e198c26d8c6b006216842408607092a0f42161c22b006a03045a883fd028a15c423a845705862b142d042c3806225c440787a106320b0c1b4c03104e73c944ba422b806a048406083fd080a0f8c0a28971045609cc0aa8c6b06d10fe638a847e86d321cc10342738ae2013463587351d5631c2125c9710d0a25d2115c5a1027d079e1f083ab02360c241a98a5d09ba137c2be809082c31a140b041d7884610aa0b0c49b12e905761a2855c818325dc4b88035045605744ba80c102c200d41a980730ab9058637a83f882bb0304115803512e23644342815d06220d1452e84dd09be1c94371415d9d9e1572060c5bd06d200d40a281f104560f9452e897101823b3c4ba84cd098a181c0f38461049503061b48035028a07c411583e514ba0f8c1f0832b00d6057406084cd0c2a181c08b83cc818300d411583e107ca05141f1836902ba108c195847900d607c452e897112ea1a14373816103ae12942fd87610bb6060439280c10ade14520ebc06b0c0e) (ReplayFast.packedGroup 6 0x22dc0ad8ecb043608b4316812312e200d43e180730a6e226c05c817f036a0152091c97100e6023c01a87c30a6e1a140b8821f12d624ac05c8123035e2f2471585b5013a1d8c4b68eaf14a905fe4b889d9006a06bc4b488f9011e030c091ca2b02460db406a80350f8625c403985370d0a02e40df82c11a5a18443f583951b39048e07280d5024505c64b880730a6e1a141128227024604de1b180d506e9048e0398537006a25c434280b91a4618d4070c41d0ba1020615b80738102048c070807308ce023c09b412381c200d44b881230dce2bdc3468e3509da35b2070c0e102e203fe018897481c303fc0b8897102461a3413c8073011e26e41a6855d018608940bf857306fa045c07081d90546131c4c9853b082e2e345fb417f92e2048c07f817113721efc545899281ff03fc091417180e6048c4b882251ad623e43468d23011e0cac4bb85a11022030c36c83bd086230bc6978e3513d60dd420e80d513e2156423f41698a7e25c4764879916aa18bc1234123806a06bc0918968826f1c2c4ba41239256048c0398467011e09fa091c92b00e6023c1958c4700e6119c0478111076222f44bb4111945a23e207ec7250e4503460f78029075a143c49d4055927a034402a89f081e70c844c840e1811e00d40d485f507de0c3439140338e4a0712010cc21034e144a00bc975006a06bc0478971004224ec49686ad06ce00cc1a6801701fa24bc358853501c21e1410785f8802f25d404784bf06ce1ab44798017048e03cc2ce83b5041e05a423f40fd92e200d449680330a6e0b3c04784bf0ae6265c090886d125200041af89310a9a31ac01a8929000224c43e189710a6e24b401986730c1e023c25f857302220d9c35680f30b3a0ed414987a308fe1d5435b8169049e083c4f8841d0415008601a81af0042048c07e813712e103f64b88b6d082e023c0bf86d901fa00a44aa40fd930a03f41e08eab05ad048e010808f006a06bc529897502e2048c47c8017065625541d584888247023c5298975130a25ec47c836701ba005c27583790782048a0b8c08f006a05c41d8802912ca2564019856100ba1aac1c34171806a25c4047898512f6255c07e836700ba1aac1d785b509d6354c15787250ce60924367839c804300d40d7897512e200840b8813682ff25c4345821e82e325c45b6808f013e25a2010c02106be283c47c41239022175410786d105c5008601a8001035e023c09180210762014c2cd899f0dba264a091c0350002023c0d78a5302460ec41bd808f14a619544b5805d0d560e1c204412392e219cc30780350f8606bc047898512f625f41b3805d0d561534275872507aa194c2168249123e0aaa079c71503ba1fd439a85f308fd023e4b88da7011d03665da855f19ea0c2c2b3401781b206f42c28537002d023e079808f083e25c2079c971006a29ec0798035035e178c047812312ea00c42508031027b09c449d412392ea152401883b881e73b14047c035159a023c0794113822625d2047c9750102023c0918034811f023c09e8970811f25c4090808f010225544ba897702630efc51b40f392e203cc09e4123806625da079c97512e2020417f81e100520eb449d83bf1b01020646d803480f705141f1840500d60f342918180808306d40e385e703e100d6079804100f638e401a404192e201ec0bf8081006a01040948bf912e901064b8803500f603cc040817f17f2358c2a28975008206b40ea81e5080a022c23184df0b5e17bc2528123075624aa091c1e503aa022c231834d0f020e0c2d8840509be04844aa83b708fe04c42d984ab087a25ac24e896c80830d34195840d078e0f840a2892b12aa30bc046806b160231d41028d7712d6086434584a5024601020abc32b08220d2c205852882631a8422e412986560d34208408f844a1a34047408987460ffc044846908a6137a079c3d112e201ec0bf8081006a23e41f881e1003e2fe40e540418a8a0d7c63a89fb05e603cc0988bcd1602010417a827c81e7086c07c80f3037e210c46488a302ae10d4094844c829f053c70741238a8a03340918ec303010256228862109b61992047c443012901ee1e8817f010200d44b8808f00f50306228847b09b60fb42d2853d034605ea04cc1e1065600a41d8852b12ca0f1c0a28a6f00ae09240e484b70b56171203dc0991212358c4848537065624ec1a28411075625941a38975018211b403d8632818325941af890901ba0cac5a9820f045a05c422381830df606b40ea81e5025e022c07c84630182267a0c1c3c71ce205120b8c32b0b5a0bac171806b00ea051423f86fb0572075404540998a6e0cac09081e1013e24ec11280c30d1a14d44b28993174e025411380d5189a06ec2778099137211641a685c681331a3404a845106be0894027816b013210343f183110a521e6c5e981830c2618a473e889c82d70f1c0a28a6f1602023444740c38656030a04fc32b068a0852047c09f011e03fe4b88d6311f1027e047809f010207844b88279010205fc6b080cd02d60ed42ce80ff066211fa07fc08102fe05ac2ce83b501fe20241fc40998a06143420687250b5e0c4429480991c66060c72d416b865620440c0806b05b605c20aec05312e9027e040817f03c204844b8808f0d1a09e45a8832b07e200d4307809f12ea14dc1128d111ac2293436c86bd019a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c152800112ea01e413e80d907061a4c10e8137012501e61a78ec50db21f0c29b805307e2073c19481df028229b403c84af118638ac3b04079869e24bc093821d1afa1ca409b89fb049a3412000c00102420d3c0df81710db214dc02983f101be0a9415b89751d8a0efc04d847f0ab20ed403c89890d2212bc461832905da1d84523839e80f307841d881fd00ba2afc03c808506a20fbc203407980f2022c0ac817c81373b1402989750002048429b83f101be1f7404d8691095e230c19482ed0376291c662820f0be22234224409b851e25aa022c955000201144b6409393f6039410840459172014c010838f00020d3c36c853712ea011434884af118602e417683290ec233147108e2a808b30f447e40218f8622e429b805300da037c1578021012624a44b180b9008a256c5b285b5077e351c409857313860b0c04d82ee808b14dc02989630d2602e403680df054a1f741dc8959095e011410780a9077e07844098573076a16747588ba308fe08ac2d785b9019a02dc6be832304920a2c3b487671672010c2458e2a816f1f7410c84e5021202da022c4af09f21a4c29b80df054a05bc20989d304b6112401e84351146210c1b080f50089024e09082af0a6e014c1f8806d01be0a9400080bd07062674349818d0a6202e440985730316024c4c483011cae0bf40e8841300860cbc51c816e812715cc349853701be0ae4150820f01520ed423f86b719aa024a05ec121055e1f0c29b805307e201b406f83b9039e057405e8ec5077e204c2b9899703160a4c495818d043a35f419189fb049a33f40728510817b1ab402240b785221474064865902ee0b5405e404580da037c406402191720abc29b805300da037c3fd802111ee258c06e80b9008a256c5b28cbd077e401a022c9290a6e0374674869309f205e44ac84af19ce332c0228b61198a105417882f7016d008645c82af0a6e014c0008021070607044ce80db0d26063445880dd074e33a41b6402191720abc3e1853700a60fc403680df054a1f740bc8557039e0d7c0638ec5077e204c2b983b50b3a265c010841302de083c23f8b5313f61adc47e890711e60a4c0728415095a35f2010c5370ae613bc27b897509ae037401088fd085a3d3a063c05301be05e43ee8537020215cc101820f046a08f45a988fd001a241c75884e50b5e0a440638516840714dc08085730d5a014c0e780df054a05bc2098e8309ee25d410182e901ba0c4452c8e5111f90abe03680df054a0adc15782a3041e104c1de83c51d8a0efc4098573092e0b5c115828f12b50f1606f8c5f055d0ef629b83bd11ee03742eb43bd9e7623e217ecd5905f90ee61478178870f0d641a28387068d0e7e5368e2a872b1b6456e8976871f0a9413e80d8871b21444bb4205840a0e1e74182ea82f31f74152827d086e1a1c15040a18192031c0bc8147014201e21c1c8ed12510cd61bf897685670dfc4ba426984d20aca04ac33504fa02521bfc4fb12550afe673899283770adc15281ba8383070447b4123824625d2067ce4f019d073e15f897483770abc0e781ba85c309c47008605099a0b8215fd02d1cb9005e15f801685330a6400b43759156005a14bc297002d0a3e147801680ab01542b2436f8c32005a1b6c0550a0904e609c8016826704cc00b40bd817a005a03ec07d002d0da66418016839f073c00b43678f22005a1b2c3db002d0d8e1bf8016833f067c00b423d847a005a1acc749002d05d60ba8016832b065400b4127824e005a1a7c359002d06e60dc801682cb059400b43478c86005a12fc25f002d0b1e1638016816f015405b4235846a005a080c101002d0c3e18780168643384400b402b8056005a101c203002d0a461488016861b15a400b406d80da005a17fc491002d0bce1b2801683e707cc00b42e780aa2d620a5c14b002d0b3e02a883e859312ec00b42c58c3e005a0fec1fd002d08be02a822e85832d7400b42b9995a005a15bc69d002d0ad628d8016856728f400b42b19a96005a157caa3002d0a9630d80168547339400b42a19932005a14ecd19002d09f634d801684e31a6400b424f871e005a125c677002d091e1b78016847701544b0413b8276005a119c5df002d08b6201801684570ad400b422780aa206a112c5ed002d08864f98016843f0b2400b421b9dbe005a10cce1f002d085602a84768417376400b42059006005a0f8c887002d0776243801683b31c0400b41cb87a6005a0dfc707002d06ee3228016835f08cc00b41a98476005a0d3c6a5002d069621380168347015437f418380aa10820bfc3c5002d05c638c801682df191c00b41698c92005a0adc61d002d04c6388801682471a9c00b40e18e1a005a06fc7bd002d023e35480168103111c2834073802e05d41d5834e80ab189c00b4035880e07540d2401780e6020402a801701be01540408073002e35ac0478081006a06bc0918985078201544ba83670f8625c40398537002e1a341128227026e358440881bb189a175414984ef0d6e0382091c0730102015400b80df0246056c4b880730102015400b822512ea04c40b7415b80e6020402a801702b635ac484415b811e015404089b9069a0cac091897100e6005c0f083ad080e30dc03588e90d1e264a091c95500e625c4040805518ca005a02ac03511b601cc29b89710d0a05fc06e81691136) (ReplayFast.packedGroup 6 0x96000801900520784012803d01860acc4bb403d87c20eb43ef83910732115a012c03d0032000445c89770052009415981e1075a0fc43ef82a504e2059c02d84390cc60a3413887df054a19a4331830b075a0d5c3b78cc11df61e94123405b875a00a4087854b0126021c53b403d8032000402d897704fa01e401e83e103c20eb401483f1010a0c24061833106b6050418c4085807a25d4042802587e2059c0f0832b0606009202dc9770032078400083ad1952153c0a88851004b0eb41f887df003e0cec1a58cc11df63b9200cc025023203b4000805b023e01944ba80a103da0464075806512ea1a4413c82b1085a0e2c48283cf1c5a05345bd8ad10ba22dfc4f881f910ae0dcc05884ed08260064402405b804a04640768001023e01944ba805b01431e1c301405b84fa01e402787df054a09ac15880a1085a1e246508c1310a203bc1ac812b07520fa402d412b8f4a07f4558411f80420096012897680f31f7c152848303d10096628800101da047c012812b10a2009403c811c823f00040768175023e04ae1f8816708ce243208fc175007a04764ba88f91256037445740ed81da04066d1897681db01244b488b908ce25dc14380d58092059c486409f82ce0a02012c26b056e0ac40398025075610e43d28c9d0582086c7714095834a08f40b440939c2e152c170400588a201b42cb804d0c0a076c28a400180020014018809f01ea035407689f50126134c61789e7000203d403680df0b42202c0df896908fe012402681e30c0d024e0008005013e0354049809501ea01b406f8ac50b42202c0df896908fe0124026854f03c6181204ac06d01be0d3c04a8244812703d4228803100da037c152809301da0fac4fa887b09ba145426d847f0b2e0eec303860509ce134c0fe845f001a06bc12740f580da037c0b88e6481db1144036850d06620e92050c2650141027e000800501aa00c404f40d5800200144aa80c998d602ba00ac01501d902f647c89551cde02be03680df0b420efc407409f92ea02ec4b4406588b209c405e84c70466052c08e40198db20d1a002c00518a20b72008c1310409001600080650202032400c8969000a24140f18011013e04f2008c969000a24140ac8459066e02bc0084019803204ac0e78975013e25944c2899312760d7c002832d175627dc29d837301ea0fec2b5821307920f2c06a89a30cfa2fa43b382cb11ae1ae40d1409f825625d43c3892d125224bc83b83cf16f6027a00cc977023e25d43c3811f12ea10fc02781a1125a00644944159827a05560aa84fb12e9055605b89288283059c1be4095854a136c22081cb0129042623381090c0904ae13880bc823f1164098801082130cac23384dd072614a40a2855c812b11ac04a4101819201c207ac0e50365032603280c901b3214409e40c980ca00044bb846701731c2c05c40c7849a084c14240c58832039452540c18a96173413d40b992ea028e3c3892a80cf131c1a681310f09019603280a300ce0e3405c40bd817a1e7c152845905fe020a05ec451054a11641ee40b992ee02f44ba896912d60f3c5bd80b912a902f622c82f2817341dc04fce2d0d2227dc45983cb11be38bc521873b096500661af9077175605344fe83cf16f638b4065801916fe249c452886b03ee10cc555810280cf0004051809300ce1144032804f01720ec404f8c2f10a225941b980cd060a10e414e8249070a0e241e380ef196a07aa05cc0a300ca02e46178aa112ed02e6000809300ce0cac37d838707ca05140bf81cb00d608dc23f859902a9028e0518070816f0d7c55040a380ca25dc61787e515420cac4f6838680cb013c000806508a2024c03381110a9e01741478c2f12aa25b4292826106e60aec14e40a188a20a942b88437052e38c204ccc2f15410196032807180d225a2032c00108ce01944ba8395023d01964bb8f1704fd0006010800100c73b14022c06d01be0efc1868272800325540008976807b11642e3823306ae116a000c001008a0d7c02783f10a6e160c0b38c51154201e445d89750132073c032892b115e033406e896b118200f40d684f9003e05ec0c08551014603140388063029223e201ec4af118217a40c4803c813331442c1835f0a6e2a8403c8975132e0fc40b3892b115e033407280dd02d623e40f0801f03020b6c29482d900ea0a840e9879f018211fa03fc0830a7900f601e84351152229443c88ad00fe073201ecb33179600f40e881cd04a20c6c43a8de11b720be41c2407988b209c4098834d0ef90116000809300f2259429b8851008901e60008079071a14dc0498045133e2d9404c890901ba0ce2049c451090609a203cc04f00f2024c45d407980f2013c049c35f012625d404dc08512ed024e15b845906a63e1404182b517ce0582042c6ef1f4501e629b8079070e092c36c8975010a11944bb408592ee14dc2c1827f1dae06b40f080dd118223f203cc2b7054a2ed42418977008b1194238827e80030004010c00312d1000645c805307e214dc01086d902e206fc1a78045024200044b1847f1d8a15640f0808512b60e3c4ac8691095e1da41918929076201e2042c5370f8616d42908b131a8e021434884af1c1e0ca41788185148d021609584330e52370203cc3b501be1f7414784e312b20a4434884af037606a410d80e701410006090834f0db2)) (q (ReplayFast.packedGroup 6 0xfc44758017007612bc01f800111ee23cc65b804184aa3d8c6428695008500fe0008679002e014c4b2819b12761cbc12a8f6301b622c442c403b802a0fc44c988fd12b200fc49740178002005433c87c507e2010401d8017095e0c5c035890911ee1bbc7b68e2d1c9e0ca40ef814f148501ae06789d08083000433c89770b16021471c8f6d17aa38b47278d59118223dc3c781b1014900ee02a88f9000212bc195834506b209e433c8759002a0fc401d8145011a079403582eb0db205fc3b482f10082133c19980b3036a0644513403b92aa0004257832b068a0d6413c86790eb20fc401d896d084601bc36c817f03961d84020847f0e4a16bc223853c80df000421182eb05c601ac03a830700fe12ac24c86fd08fd010600084af0cf2383c02085e880af00041a2835907620784195852b028a015c03582a7142e04d2013c02700ce01140b2806d12ea0c8403780910ac6065c19080e1008a0da424985a280df009c1008044804f019c013806f12ea00041f083ad00520222037c97500ce009c03c806f12ee019c2c58bfd10022b0c06987e706e2255449580011ed6004c47081530e7101be00080150762048c1a9806f0e6e118c840407992ea01e461781e100de30c203cc97506560784098834d025210341f2814500d60bac1128235001a039c03d406f800200541d8812306a6103c39b84610331009e013803d807a25da013c01511d6019c2ab806f004e021c03c8465010a2d8c4844087804e021c08e89b8810f0004195841b07c2005421d8131069a10340f281d508e2118c234878109be1ecc3d8844709a217640cf851900ea0454112800c80df3b140374085932638e447e4079927638e4479406f80ce25d4195812900220eda033c063117101860008015076225d4091835306b208b409882a91d060c7a013c015075625d4091835306b208b40ee82a9004e0184037842880a70fc40294011802a25d41a9801080ab00544b540498002269c3ca826c802f264c06788fc80230d644ba812300210056042801700aa02bc0b2826f010a01540578165158a000400b808503de153c02a8015015d005e02a8085010e005c0368067009202ba00bc08511f2021c000805502ca02bc06b80ff0cf21cb429f808f00da037c21f8c2312560eac03c88d51a52005c1e38cbd06aa15cc27f880b025e1b640d68dc50ec5023e6a88576810f015405e808580c6015203cc793141d015602a897680cf046c1d581d6802f000433c853f0f8a2354694893d1a6e38dc69f400583de0eb41f0823908360204184833b069614a477d8004802b023c1d8805d0506005c00a405598a225dc428805480b30c8c25140558002016402a80790d02153c23383f100ce0eb400f83110a5203ec085820c80cf255402c806700aa01e42a783f100fa059c084407d800202fc4ba407990a20654495405580aa25da039c3e10aba0cec29484dd012203a426f405580b2015423383f1013d015602c885100e601544954067834e019a039c09908ce09fc06a4059871a016202dc00107c20eb401484010745016600080590a6e0fc40ca807300b624ec4b2819b0d0232147b18153031e01e44dc80bf0e4e0f6464b8891112e031c67f84c280f31c94098834d034e1df2039c0c300b10196203833b04ea14a202dc19503c202e202cc97710a204444bb853700aa10fc2c1899711f224ac06e8ba51dae2ab418a82230426378c0c140558656023c1a2835907560aa478a8267186e11c42b640538a6e255447c803f1255010e0c78c8c807f00043e2868101b622c412a8013190a3d8c7d38153031e2ea44218847007e071c44882890b0e1ccc1ec403d819e23e2012c15b08fd0066362822a800b057c08581aa80030004012803d00a6065c002805300860004012803d0242006403680df06ea25d40e780550b42202c36c8969103a0fec13189bf112a24ba002c05300860004012803d003201b406f827d00b625a400180690a9e07cc03c80050c4613a426e8db320ba022c00684c9034a11ca02ac0430041014e0218001004a006403680df069e014c02a80e3101615cc59a8ba080ab0d3c03680df0fbe0a9413e82b9054204e4151823508262ac4006829101e2135c273847f01c6015403484db03720b4c36b4055949225f2029c019069e01b406f83c11019010e0008025007a00640218049832e0592021c01900a6000401283ad007a1f7c05783bf03c20e840248055039e14dc03680df054a25d4495821d064635f4145896b0492010c2578de116721da43988729082a1b646758d011025015600c83bf0371012605783ad03c20e84029804904fa10fc3ef82a512ea01543498d7d049219a422a822680ab00f4495404984fa0efc1d680df054a0d3c15182a10272090411a8c6900d601640738500804b01244b48001003200940b288f901ae037c03982d0804b0064000806502ca037c0398053039e02bc59788f906f6009406e821d00aa175c24784191321015610e813700aa2d4c46282fb06c20c4c7c7406580320efc15c830d0b920c3a02dc0df0fbe0dac38b82910542139c105402581be01cc495401980b6000400c8025004201944ba8977007a028a038caab0b82304a02dc02500e100f603e805d0589009600c8001004a00f44bb805b1d8a08e202dc3ad01c63dfc0f7830906960f0c294403d8202) (q (ReplayFast.packedGroup 6 0x1304045808308fe056c01c4035802204846358206806707bc1f88157065600cc0a283e302ce04fa019c03d12e900460f78123076225d40088c00804f000433f87c5085e14bc2a181b7070a149c1e387950736137a00dc009002e005401388f90076006c0f38033006a065c0574035857e24ea00dc03b004e002400b803512ea00c400d893a807723e42c88017004e23e405789d0804f314408880270eb2002400b858f06fe01cc0004027804e00540f68464804f002401d8017004e25d423383e1007a28743c987e8807b0d342ae403b8012009c13c83b7185a08040ab4027925625d400480170222006e00a83e106c500461a98015028a13341b487830036132a004c001002e0fc400486810022044c39680bf00660c8c10e8d7d05161d9c129809700aa111412b867b07ae1e3c0c98d2880230004008800904f2005c00a80270eb21acc02c8001004e02fc78583c7006f295c00081ef0d0209e400a832b12aa00f435f80e704320b22013c85118a200043f287c512ea00041a680270aba30bc619895480230024008803591f200cc6118017008900ce0b28976802300240088a570012005c0194027869a009c2ae40118012005c008821d15920dc41bc86e50df20d8402380338fca119c3f440118022005c4ba80010fca1f141a680271b461572013c131078e0f7c61b8821099a03f2008c0550012005c008807d12c500460008279069a00441e3855d09e239340d68c0715ba0b34173819c802300046428954801300043e28017002a002400880270e5a19e4019892f0a5e10bc4a3803504ad00ce0138015006614bc4b5403380020ec433c872d03de1f1400a896b085e2cdc4a3867b04ae252432b8617078e0e0431e840f11020c4425488b2804f00043e289750062009c49d812306a600a41d88e4912ca30bc1e38371041e315c1544027800225d401381ef002a00cc49b892f0a5e10bc603857315ba1b6405b8929075a0fcc2d786050c0e129426685ff089230dc1a18779082608240ff81688067048c1a983b11c920f1c00087c515ba1b64019877c804f07bc0b2802712ee000433c872d0f8a00543f2827f125e14bc21788d5128e00d632b838112520eb468140118012005c01a80111256000400a84f90a661cb447c803b008202bc4b5803f006d010600080151326259401fc3ab1a0500ee000801513fa03e406b8947015e264a008c0351e2e004201ac0110012005c4ba80310082000400b8031002a13e429987c5024600ec42888f901e6259407c867f085e0d7c48d8b9c8023000400a800909f214cc3e283f102ca00443968679006a24ec49788f3038a10bc59b8947063a252432b80f901ee185c17a825d013a220437688b2806b000400a800909f214cc00887c502ca19e4396803511f2264c217894704ae195c07780f9078e09247f58964806b00040048011002a005c39687e51a5216ec01f8e2d1fc62dfc43e8035006e000400a84f90a660eac681896a806f000447b895901ae142418e403580021f14117825903f500460008017002a002427c853312ea004401a8037125e301c56e83250afe164c10a4037802e048c01d8c6b014d002600b8009008625b401b8f17008a012c63581251251012e0148f17040201160578976806f05944bb804500021f9439687c5038a34a47268e2d1fc600da022c00102ca152c0f7832b008a034449d89650a560f1c27e40458eb207bc00a83f1003e0d2c06085288087000400486790e5a1f1400b8043008a23e406b837313fa1e4c3cb88d505be14e41bc82290529011600a80af000219e439681ed1e2e242406e804b011e2ffc1ce88d50ab6064c2df859510ca231a021c04302ca0402021c01702ca0024233804301aa24ea021c0010656119c0b2803f121214fc06e804b11aa0f1c2b689dc807f0d1423383f1003d00ee00a8363007e2baa004c009002e25d4018803b0083214449d403f800202ac0ec84a680770d4c091803112ee00043e287e510022b74734848d0db21df4392839d1042156c01bc1931095002600b8009004f07bc4ba834d00620fc4013801f1275009e0148060801300540f68001002225d400b8015004e26240048930806b00044ba8031002a264c49d80098cfe0022013c0010022005c4ba8031004e19fc00485a912750026000834d0262048c116813b06b21df41b28413094a1334227803703ba0aac1d58a17061609dc172800900ed009e00a88fd125e035c09d89fd06e613340968958802324ac1958010802f000401380670cf2005c1f0841b006a01b428684690b5e1c9401d83ad00aa15042578e0f015a1d9a01dc001002e019c01a806d08d21c9420d83e10a1a16bc06f80270cf20054475804511f206f401d8fd90ae6202c7078127125d00ee47c81bd08360f841d580d706e604bc1ae8d74806b005c0138067006a00ec762841b07c20cd401ec00103c20eb419580648077009c01a8759023a25da01ac017005200d44bb8e3911f100d60138015002e00a4475806700aa00f400083ab0052106c1f0801508760d141958407035a11c470783e704ce16bc3dc80350aae144a00bc063004e019c00b803b00aa000425783f1125632dc4aa8041000100ee02a803b0136015a01dc0010a821f14257867912ee162c7b68e2d1c9e2f546ac85f10f1e06c45218eaf1c39005e0138067002a) (ReplayFast.packedGroup 5 0x25d401c8001003225d4012802b06f61f140148013001a07d4034800f087624ac017803501e6267c29d84d9085e2c74609814d007b031401f4035905600f2007c01102620cf412f400d800200640098975004a00ac014837b0f8a00340078035087601a4017892b007a03cc4cf853b09b210bc5548b1d1826053401fc19117bd00f6000814d16f625ac29d8aa91c8e27a4423858d116a0e5c01dc7ff064a25b2017c0110a9615e2015c01102460d241d7802b005e0032012c975004a00e606f806d006700c429b83210ae62f5c0824025804a00a4019892b12aa00de4ba8131097a00dc26381a70ef500ce0148069000a000400883b3125a255c0198c6b1ec6078c577403780021d6c01d40358262069c04a403380220014000854b0a9e24b44ab897b12fa0d7c5084029800a017a012c9750262048c1a4822d004a00a4016c589027500a6008800106b20144016831f0555009600280030286261200fc00112b610bc11d401b8032112c0588229150900660908010802b00045bd8b7f110621f40a685d10386249c11780e50029005e50f8366802b14241564013800a25a2008c0050bf900266018320800b000400b80150012006c0f780110052016c3598005000207bc1d6830900b6020400a80df00da03d42348025003229f2002c97703de016c01487fb000a0acc06140118002005c00d81ef0012005421d801f00221d6400986b312aa00cc2b884230a96144c73687b50f461ec4271847f04561b141214033802a0324013c0011326066c49d899f0e4a09540134013802e002400d801f002630bc1e389e700020ec414c81ef015e00d44b2401380020ec414c80110eb207bc00a843b1646103c52e833f09ba043426f827b0e4a29f4686851f02b611ec220850d0f3a08ac14d81f11e5e051c0778c2f002a0dcc00980e3015d004e0008993128e267a008c001002a10ec07980110066004c4b2803112c5004e000825500261c9401380370ae2108c2a5860d0a2500de4cf8031133900ce4ba80311275007e00080170036002400a80330eb2224c359815503de0fc401b83e50a52007a01bc893007200dc494403998d6000433c81ef07e21574188852909ba137c3928767094a059c303403593fa03340e4403392aa00440198c27125500ce000801503de10ec019803507ca0514294803912c6170c266803d098900e66358032806b00040198015087600d401d895912c60d3401c8725007a16bc2b8895b0a5e012201ec96308c600f4559895a807b152c086846e807304c426f8781009a137401c403b80020954009872509be01342b884dd058e00ec4c88027133900ee3918039899a)))) (q (q (ReplayFast.packedGroup 4 0xebc0048107001a037c036897501c200c4001880d0642002c729897b00ba2d94008816d053d005e002800d12ea00c4001895706be005a00dc06d01c217540ad8461084a1df41a082bc801f003406f806d006625d2006c38d0002006400d837b0026000c00480b5000e25d43e28069001e003421d802f003e24ec079899f0a7613642178b1d155200f4609401f800225d4007843b005e001c00680b5125625ac29d8aa91c8e2b442c68847072e00ec493401b8026000c004801f01b2000403480b512ea1f1413c8123004a10ec428802112ca03cc4cf835f0cfe14ec2178371041e085c1148be91086214c463801b00e2104c2ac813302d1007e000801300060024003897500d2003c21d800d0042007c0138964803f00040048013000601a44ba800f08760084003800d126e1f145bd892b006e25644ad853b003e031455483771c8d0086008854b08462a1a006c02d045900264ba800d019a00840188537001100861c680010042004c001800d019a25d43e2802b00d2003c21d802f005224ec079899f0a76136465e842f163a156c03889df119100a64ba802b006a24aa010c4f3001b00144ba800d004200c200bc0df064200c476280170ba900361c6800c804b0044118802515f2045c12f402580220004263854f02e618042b8843c801b) (ReplayFast.packedGroup 3 0x25941b08011059e0074525401180460042000c5390001003e00c895d0001003600c867c80171cbc00040098cf20002003c00712ee000400c80110026001433c87c50a4a2b4400181e304f2053405d83cf16f638b44938bb3002a17441b081f7085e0dcc16f896b019a1cbc2a7805d01963f7c0a440078022008c13c89770002006400287c5185e0dcc072898f029a0f3c5bd8e2d059e2dfc0fb886b02062552002c00512ea0024003800b001a037c01880e100060c840078017125a08fc10e821f0152056c2ea4017800a003c00680df00da25d4070880d064200240058123002e058c00d40178002004400280170046)) (q (ReplayFast.packedGroup 2 0x37c1a7836f101615cc2cb80e31d6e0dcc107847f0f32088420984f4800f004c0028009009e02ec0038327137e0fec0c3800f01c631ac64f800186e62c843cb8000801f001400480130006001c4df832707f6061c193800f0dde25da003c005000e1e1c4bb40079256053413c800701c631446358eb706e6) (q (ReplayFast.packedGroup 1 0xfd41fd818701c631ac00040038026001400783270006001c03680df0012168440586d907ea0fec3b18769030e002c006400f800e004c00180f500da) (ReplayFast.packedGroup 0 0x9e001400480130176003c1938003193e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479497 : (runProg 6 (evenMask 217) (s2479497,get4 s2479497 0) p2479497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h29 h30 h33 h42 h58 h60 h64 h90 h93 h106 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479497 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),Z1635,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z314 7),Z3500,(R u7 Z314 7),(R u7 Z314 7)⟩,Z983,Z1905,(R u60 Z2656 60)⟩,⟨⟨(R Z514 u3 3),Z3953,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u71 Z1165 71),(R Z2191 u171 171),Z2780⟩,⟨⟨Z704,Z4073,Z704,Z704⟩,Z1358,(R u42 Z2340 42),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3233 u64 64) u191 191),(R u65 Z62 65),(R u65 Z62 65)⟩,Z877,(R Z1735 u33 33),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z361 71),Z3641,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1012,(R u101 Z1941 101),Z2680⟩,⟨⟨Z546,Z3976,Z546,Z546⟩,Z1194,(R u42 Z2224 42),Z2800⟩,⟨⟨(R u71 Z745 71),Z4146,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1389,Z2371,(R u121 Z2932 121)⟩⟩,⟨⟨⟨Z159,Z3318,Z159,Z159⟩,(R Z912 u90 90),Z1819,Z2589⟩,⟨⟨(R u65 Z418 65),Z3743,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1073 u69 69) u93 93),Z2051,(R u37 Z2714 37)⟩,⟨⟨Z589,(R (R Z4001 u29 29) u93 93),Z589,Z589⟩,Z1215,(R u60 Z2240 60),Z2837⟩,⟨Z773,Z1546,(R Z2406 u39 39),Z2999⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3385,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z943 u3 3),Z1860,Z2640⟩,⟨⟨(R u42 Z458 42),Z3821,(R u42 Z458 42),(R u42 Z458 42)⟩,Z1123,(R u57 Z2080 57),Z2758⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4045,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2299 u173 173),(R (R Z2880 u64 64) u184 184)⟩,⟨Z796,Z1586,Z2437,(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3201,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z851 65),(R Z1654 u128 128),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3525,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1910 37),Z2660⟩,⟨⟨Z523,Z3958,Z523,Z523⟩,(R u71 Z1172 71),Z2198,Z2786⟩,⟨⟨(R u7 Z714 7),Z4106,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1365 u28 28) u155 155),Z2344,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3252,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z881 26),(R (R Z1760 u97 97) u106 106),Z2547⟩,⟨⟨(R u71 Z366 71),Z3651,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1018,Z2023,Z2689⟩,⟨⟨Z551,Z3982,Z551,Z551⟩,Z1198,Z2228,Z2808⟩,⟨⟨(R u71 Z751 71),Z4151,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1393,(R Z2378 u106 106),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3323,(R Z163 u3 3),(R Z163 u3 3)⟩,Z917,(R Z1839 u164 164),Z2593⟩,⟨⟨(R u65 Z430 65),Z3753,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1097 u30 30) u150 150),Z2055,(R u101 Z2734 101)⟩,⟨⟨Z594,Z4010,Z594,Z594⟩,Z1221,Z2254,Z2845⟩,⟨Z777,Z1558,Z2412,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨Z284,Z3424,Z284,Z284⟩,Z950,Z1865,Z2644⟩,⟨⟨Z477,Z3854,Z477,Z477⟩,Z1127,(R (R Z2112 u97 97) u106 106),Z2765⟩,⟨⟨Z687,(R (R Z4050 u29 29) u93 93),Z687,Z687⟩,(R u121 Z1276 121),(R u101 Z2313 101),(R (R Z2885 u64 64) u184 184)⟩,⟨Z800,Z1598,(R (R Z2456 u64 64) u176 176),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3208 u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,Z865,(R Z1658 u128 128),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z338 7),Z3608,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1000,(R u101 Z1932 101),(R u60 Z2664 60)⟩,⟨⟨Z531,Z3963,Z531,Z531⟩,Z1182,Z2214,Z2792⟩,⟨⟨(R u7 Z723 7),Z4110,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1375,(R u42 Z2348 42),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3257,(R u65 Z70 65),(R u65 Z70 65)⟩,Z891,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),Z3666,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1022,Z2029,(R Z2697 u124 124)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z3991,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1202,Z2232,Z2815⟩,⟨⟨Z762,Z4157,Z762,Z762⟩,Z1437,Z2383,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z181,Z3328,Z181,Z181⟩,Z922,Z1845,(R Z2615 u179 179)⟩,⟨⟨(R u42 Z444 42),Z3767,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1104,(R Z2059 u103 103),(R u101 Z2742 101)⟩,⟨⟨Z598,Z4015,Z598,Z598⟩,Z1225,(R (R Z2270 u106 106) u124 124),(R Z2855 u103 103)⟩,⟨Z782,Z1563,Z2420,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z290,Z3443,Z290,Z290⟩,Z961,Z1869,Z2648⟩,⟨⟨Z494,Z3939,Z494,Z494⟩,(R u7 Z1139 7),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2769⟩,⟨⟨Z696,(R (R Z4059 u29 29) u93 93),Z696,Z696⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2325,Z2892⟩,⟨Z804,Z1606,(R (R Z2461 u64 64) u176 176),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3226,(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,(R u42 Z1727 42),(R Z2511 u33 33)⟩,⟨⟨(R u7 Z342 7),Z3613,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1008,(R u101 Z1937 101),Z2674⟩,⟨⟨(R Z540 u67 67),Z3972,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1187,Z2220,Z2796⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1384,Z2359,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z155,(R Z3261 u128 128),Z155,Z155⟩,Z903,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2573⟩,⟨⟨(R u1 Z392 1),Z3690,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1053,(R Z2034 u39 39),(R u37 Z2703 37)⟩,⟨⟨Z575,Z3995,Z575,Z575⟩,Z1209,(R u42 Z2236 42),(R Z2830 u39 39)⟩,⟨⟨Z769,Z4163,Z769,Z769⟩,(R (R Z1446 u90 90) u124 124),Z2392,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z185,Z3359,Z185,Z185⟩,Z932,Z1852,Z2626⟩,⟨⟨(R u42 Z453 42),Z3811,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1114,(R u57 (R u42 Z2067 42) 57),Z2753⟩,⟨⟨Z629,Z4038,Z629,Z629⟩,Z1229,Z2276,Z2859⟩,⟨Z790,(R Z1577 u29 29),(R Z2430 u103 103),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3475,(R Z296 u69 69),(R Z296 u69 69)⟩,Z970,(R u101 Z1891 101),(R u60 Z2652 60)⟩,⟨⟨Z503,(R (R Z3944 u29 29) u93 93),Z503,Z503⟩,(R u7 Z1149 7),Z2170,Z2773⟩,⟨⟨Z700,(R (R Z4064 u29 29) u93 93),Z700,Z700⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2333,Z2904⟩,⟨(R u1 Z819 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2466,(R u121 Z3143 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z845 65),Z1637,Z2483⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3501,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1906 37),Z2657⟩,⟨⟨(R Z515 u3 3),Z3954,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u71 Z1167 71),(R Z2193 u171 171),Z2781⟩,⟨⟨Z705,Z4075,Z705,Z705⟩,(R (R Z1362 u28 28) u155 155),(R u42 Z2341 42),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3234 u64 64) u191 191),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z878 26),Z1750,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z363 71),Z3644,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1015,Z1957,Z2683⟩,⟨⟨Z547,Z3978,Z547,Z547⟩,Z1195,(R u42 Z2225 42),Z2802⟩,⟨⟨(R u71 Z746 71),Z4147,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1390,Z2375,(R u121 Z2933 121)⟩⟩,⟨⟨⟨Z160,Z3319,Z160,Z160⟩,(R Z914 u90 90),Z1822,Z2590⟩,⟨⟨(R u65 Z421 65),Z3745,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1074 u69 69) u93 93),Z2052,(R u37 Z2716 37)⟩,⟨⟨Z591,Z4002,Z591,Z591⟩,Z1217,Z2241,Z2839⟩,⟨Z774,(R (R Z1547 u90 90) u93 93),(R Z2408 u39 39),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3386,(R Z190 u67 67),(R Z190 u67 67)⟩,Z945,Z1861,Z2641⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z3823,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1124,(R u121 Z2102 121),Z2760⟩,⟨⟨Z652,Z4046,Z652,Z652⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2304 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z797,Z1588,Z2439,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3205 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),(R Z1655 u128 128),(R Z2487 u128 128)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3545,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1911 37),(R u60 Z2661 60)⟩,⟨⟨Z525,Z3959,Z525,Z525⟩,(R u71 Z1174 71),Z2201,Z2788⟩,⟨⟨(R u7 Z716 7),Z4107,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1366 u28 28) u155 155),Z2345,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3253,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z882 26),(R (R Z1763 u97 97) u106 106),Z2548⟩,⟨⟨(R u71 Z367 71),Z3661,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1019,Z2025,Z2692⟩,⟨⟨Z557,(R (R Z3983 u29 29) u93 93),Z557,Z557⟩,Z1199,(R u60 Z2229 60),Z2810⟩,⟨⟨Z754,Z4153,Z754,Z754⟩,Z1425,(R Z2380 u106 106),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3324,(R Z164 u3 3),(R Z164 u3 3)⟩,Z918,(R Z1842 u164 164),Z2594⟩,⟨⟨Z436,Z3754,Z436,Z436⟩,(R (R Z1098 u30 30) u150 150),Z2056,(R u101 Z2736 101)⟩,⟨⟨Z595,Z4011,Z595,Z595⟩,Z1222,Z2256,Z2847⟩,⟨Z778,Z1559,Z2414,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z287,Z3425,Z287,Z287⟩,Z952,Z1866,Z2645⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3866,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1128,(R u42 Z2126 42),Z2766⟩,⟨⟨Z693,(R (R Z4053 u29 29) u93 93),Z693,Z693⟩,(R u121 Z1277 121),(R u101 Z2316 101),Z2886⟩,⟨Z801,(R Z1600 u93 93),(R (R Z2458 u64 64) u176 176),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3209,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z866 26),Z1712,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z339 7),Z3609,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1002,(R u101 Z1933 101),(R u60 Z2665 60)⟩,⟨⟨Z532,(R (R Z3964 u29 29) u93 93),Z532,Z532⟩,Z1183,Z2217,Z2793⟩,⟨⟨(R u7 Z725 7),Z4112,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1378,Z2349,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3258 u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z386,Z3668,Z386,Z386⟩,Z1023,Z2030,(R Z2698 u124 124)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z3992,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1203,(R u60 Z2233 60),Z2817⟩,⟨⟨Z764,Z4158,Z764,Z764⟩,(R (R Z1442 u90 90) u124 124),Z2385,(R u121 Z2941 121)⟩⟩,⟨⟨⟨Z182,Z3351,Z182,Z182⟩,Z924,Z1847,(R Z2616 u179 179)⟩,⟨⟨(R u26 Z446 26),Z3769,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1107,(R Z2060 u103 103),(R u101 Z2745 101)⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z4016,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,Z1226,(R (R Z2272 u106 106) u124 124),(R Z2856 u103 103)⟩,⟨Z785,Z1571,Z2421,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z291,Z3469,Z291,Z291⟩,(R Z964 u67 67),Z1870,(R u60 Z2649 60)⟩,⟨⟨Z496,Z3940,Z496,Z496⟩,(R u7 Z1143 7),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2770⟩,⟨⟨Z697,(R (R Z4060 u29 29) u93 93),Z697,Z697⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2329,Z2895⟩,⟨Z808,Z1614,Z2462,(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3227,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z873 26),Z1728,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z343 7),Z3632,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1009,(R u101 Z1938 101),Z2676⟩,⟨⟨(R Z541 u67 67),Z3973,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1189,Z2221,Z2797⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1385,Z2365,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩⟩,⟨⟨⟨Z156,(R Z3262 u128 128),Z156,Z156⟩,Z906,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2579⟩,⟨⟨(R u1 Z401 1),Z3691,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1056,(R Z2035 u39 39),(R u37 Z2706 37)⟩,⟨⟨Z577,Z3997,Z577,Z577⟩,Z1210,(R u60 (R u42 Z2237 42) 60),(R Z2832 u39 39)⟩,⟨⟨Z770,Z4164,Z770,Z770⟩,Z1540,Z2394,(R u121 Z2945 121)⟩⟩,⟨⟨⟨Z186,Z3375,Z186,Z186⟩,Z935,Z1853,Z2627⟩,⟨⟨(R u26 Z454 26),Z3813,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1118,(R u57 (R u42 Z2070 42) 57),Z2754⟩,⟨⟨Z632,Z4042,Z632,Z632⟩,Z1231,(R u37 Z2278 37),Z2862⟩,⟨Z791,(R Z1579 u29 29),(R Z2432 u103 103),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3488,(R Z298 u69 69),(R Z298 u69 69)⟩,Z971,(R u101 Z1892 101),Z2653⟩,⟨⟨Z506,Z3945,Z506,Z506⟩,(R u71 Z1158 71),Z2175,Z2776⟩,⟨⟨Z701,Z4067,Z701,Z701⟩,Z1341,(R u42 Z2335 42),(R Z2906 u128 128)⟩,⟨(R u1 Z821 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2472,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z847 65),Z1638,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z320 71),Z3505,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1907 37),(R u60 Z2658 60)⟩,⟨⟨(R Z519 u3 3),Z3955,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u71 Z1169 71),(R Z2194 u171 171),Z2783⟩,⟨⟨(R u7 Z710 7),Z4077,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1363 u28 28) u155 155),(R u42 Z2342 42),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3235 u64 64) u191 191),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z879 26),Z1751,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z364 71),Z3645,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1016,Z2011,Z2685⟩,⟨⟨Z548,Z3979,Z548,Z548⟩,Z1196,(R u60 (R u42 Z2226 42) 60),Z2806⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1391,(R Z2376 u106 106),(R u121 Z2934 121)⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,(R Z915 u90 90),Z1825,Z2591⟩,⟨⟨(R u65 Z424 65),Z3746,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1075 u69 69) u93 93),Z2053,(R u101 Z2729 101)⟩,⟨⟨Z592,Z4005,Z592,Z592⟩,Z1219,(R u60 Z2242 60),Z2841⟩,⟨Z775,(R (R Z1551 u90 90) u93 93),Z2409,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨Z247,Z3388,Z247,Z247⟩,Z947,Z1862,Z2642⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z3824,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1125,(R u121 Z2106 121),Z2762⟩,⟨⟨Z653,Z4048,Z653,Z653⟩,(R u57 Z1250 57),(R u101 Z2307 101),(R (R Z2883 u64 64) u184 184)⟩,⟨Z798,Z1589,Z2444,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z3206 u128 128),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z859,(R Z1656 u128 128),Z2488⟩,⟨⟨Z334,Z3548,Z334,Z334⟩,Z997,(R u37 Z1913 37),(R u60 Z2662 60)⟩,⟨⟨Z526,Z3960,Z526,Z526⟩,(R u71 Z1175 71),Z2207,Z2790⟩,⟨⟨(R u7 Z720 7),Z4108,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1368,(R u42 Z2346 42),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3255,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z884 26),Z1765,Z2551⟩,⟨⟨(R u71 Z368 71),Z3663,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1020,Z2026,(R Z2694 u124 124)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z3984,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1200,Z2230,Z2811⟩,⟨⟨Z758,Z4154,Z758,Z758⟩,Z1426,(R Z2381 u106 106),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z179,Z3325,Z179,Z179⟩,Z919,(R Z1843 u164 164),Z2606⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,(R (R Z1101 u30 30) u150 150),Z2057,(R u101 Z2738 101)⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,Z1223,Z2258,Z2850⟩,⟨Z779,Z1560,Z2415,(R u57 Z3011 57)⟩⟩,⟨⟨⟨Z288,Z3427,Z288,Z288⟩,Z954,Z1867,Z2646⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3868,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R u7 Z1135 7),(R u42 Z2135 42),Z2767⟩,⟨⟨Z694,(R (R Z4057 u29 29) u93 93),Z694,Z694⟩,(R u26 Z1296 26),(R u101 Z2317 101),Z2888⟩,⟨Z802,(R Z1603 u93 93),(R (R Z2459 u64 64) u176 176),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3210 u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,(R u42 Z1723 42),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z340 7),Z3610,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1003,(R u101 Z1934 101),Z2666⟩,⟨⟨Z535,Z3965,Z535,Z535⟩,Z1184,Z2218,Z2794⟩,⟨⟨(R Z728 u143 143),Z4113,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1379,Z2353,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z87,(R Z3259 u128 128),Z87,Z87⟩,Z897,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z387,Z3670,Z387,Z387⟩,(R (R Z1049 u5 5) u29 29),Z2031,(R Z2699 u124 124)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z3993,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1205,(R u42 Z2234 42),Z2824⟩,⟨⟨Z765,Z4160,Z765,Z765⟩,(R (R Z1443 u90 90) u124 124),Z2388,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z183,Z3352,Z183,Z183⟩,Z926,Z1848,(R Z2618 u179 179)⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3774,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,Z1108,(R Z2061 u103 103),(R u101 Z2746 101)⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R (R Z4034 u29 29) u93 93),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,Z1227,(R (R Z2273 u106 106) u124 124),(R Z2857 u103 103)⟩,⟨Z787,Z1572,Z2424,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z293,Z3470,Z293,Z293⟩,(R Z966 u67 67),(R u37 Z1885 37),Z2650⟩,⟨⟨Z499,Z3941,Z499,Z499⟩,(R u7 Z1146 7),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2771⟩,⟨⟨Z698,(R (R Z4061 u29 29) u93 93),Z698,Z698⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u42 Z2330 42),Z2897⟩,⟨Z811,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2463,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3231,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z875 26),(R u42 Z1729 42),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z344 7),Z3633,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1010,(R u101 Z1939 101),Z2677⟩,⟨⟨(R Z544 u67 67),Z3974,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1191,Z2222,Z2798⟩,⟨⟨(R u71 Z740 71),Z4143,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1386,Z2369,(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z157,Z3263,Z157,Z157⟩,Z909,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2580⟩,⟨⟨(R Z410 u137 137),Z3696,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1070 u69 69) u93 93),Z2049,(R u37 Z2710 37)⟩,⟨⟨Z579,Z3998,Z579,Z579⟩,Z1212,(R u42 Z2238 42),Z2833⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,Z1541,Z2401,(R u121 Z2977 121)⟩⟩,⟨⟨⟨Z187,Z3382,Z187,Z187⟩,(R Z938 u3 3),Z1854,Z2636⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z3816,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,Z1119,(R u57 (R u42 Z2074 42) 57),Z2755⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4043,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z1235,(R u37 Z2284 37),Z2869⟩,⟨Z794,Z1584,(R Z2434 u103 103),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3491,(R u7 Z304 7),(R u7 Z304 7)⟩,Z973,(R u101 Z1901 101),Z2654⟩,⟨⟨Z509,Z3948,Z509,Z509⟩,(R u71 Z1161 71),Z2185,Z2777⟩,⟨⟨Z702,Z4071,Z702,Z702⟩,Z1353,(R u42 Z2336 42),(R Z2907 u128 128)⟩,⟨(R Z833 u145 145),Z1633,Z2474,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3193,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1653,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z321 71),Z3506,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1908 37),Z2659⟩,⟨⟨Z522,Z3956,Z522,Z522⟩,(R u71 Z1171 71),(R Z2195 u171 171),Z2784⟩,⟨⟨(R u7 Z713 7),Z4078,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1364 u28 28) u155 155),Z2343,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3236 u64 64) u191 191),(R u65 Z65 65),(R u65 Z65 65)⟩,Z880,Z1754,Z2541⟩,⟨⟨(R u71 Z365 71),Z3647,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1017,Z2022,Z2686⟩,⟨⟨Z550,Z3980,Z550,Z550⟩,Z1197,(R u42 Z2227 42),Z2807⟩,⟨⟨(R u71 Z749 71),Z4149,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1392,(R Z2377 u106 106),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3322,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z916 u90 90),Z1831,Z2592⟩,⟨⟨(R u65 Z427 65),Z3752,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1076,Z2054,(R u101 Z2732 101)⟩,⟨⟨Z593,Z4009,Z593,Z593⟩,Z1220,(R u60 Z2243 60),Z2843⟩,⟨Z776,Z1553,Z2411,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3390,(R Z269 u5 5),(R Z269 u5 5)⟩,Z948,Z1863,Z2643⟩,⟨⟨Z467,Z3825,Z467,Z467⟩,Z1126,(R u121 Z2109 121),Z2764⟩,⟨⟨Z685,Z4049,Z685,Z685⟩,(R u57 Z1251 57),(R u101 Z2311 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z799,Z1597,Z2450,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3207 u128 128),Z35,Z35⟩,Z864,(R Z1657 u128 128),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z336 7),Z3550,(R u7 Z336 7),(R u7 Z336 7)⟩,Z999,(R u37 Z1915 37),Z2663⟩,⟨⟨Z529,Z3961,Z529,Z529⟩,Z1177,Z2213,Z2791⟩,⟨⟨(R u7 Z722 7),Z4109,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1372,(R u42 Z2347 42),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3256,(R u65 Z69 65),(R u65 Z69 65)⟩,Z887,Z1773,Z2560⟩,⟨⟨(R u71 Z369 71),Z3665,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1021,Z2028,(R Z2695 u124 124)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z3987,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1201,(R u60 Z2231 60),Z2813⟩,⟨⟨Z761,Z4156,Z761,Z761⟩,Z1428,Z2382,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z180,Z3327,Z180,Z180⟩,Z921,(R Z1844 u164 164),Z2613⟩,⟨⟨(R u26 Z443 26),Z3757,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R Z1102 u30 30) u150 150),(R Z2058 u103 103),(R u101 Z2740 101)⟩,⟨⟨Z597,Z4013,Z597,Z597⟩,Z1224,Z2267,(R Z2853 u103 103)⟩,⟨Z780,Z1562,Z2418,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z289,Z3430,Z289,Z289⟩,Z958,Z1868,Z2647⟩,⟨⟨Z493,Z3870,Z493,Z493⟩,(R u7 Z1137 7),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2768⟩,⟨⟨Z695,(R (R Z4058 u29 29) u93 93),Z695,Z695⟩,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),(R u101 Z2322 101),Z2889⟩,⟨Z803,(R Z1605 u93 93),(R (R Z2460 u64 64) u176 176),(R Z3129 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3211,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z869 26),(R u42 Z1726 42),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z341 7),Z3612,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1004,(R u101 Z1936 101),(R u60 Z2667 60)⟩,⟨⟨Z538,Z3968,Z538,Z538⟩,Z1186,Z2219,Z2795⟩,⟨⟨(R u71 Z733 71),Z4140,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1381,Z2358,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z141,(R Z3260 u128 128),Z141,Z141⟩,Z902,Z1799,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z389 1),Z3689,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1050,(R Z2033 u39 39),Z2700⟩,⟨⟨Z573,Z3994,Z573,Z573⟩,Z1206,(R u60 (R u42 Z2235 42) 60),(R Z2829 u39 39)⟩,⟨⟨Z768,Z4161,Z768,Z768⟩,(R (R Z1444 u90 90) u124 124),Z2389,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z184,Z3353,Z184,Z184⟩,Z928,Z1851,(R Z2619 u179 179)⟩,⟨⟨(R u26 Z452 26),Z3810,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1113,Z2064,Z2748⟩,⟨⟨Z626,Z4035,Z626,Z626⟩,Z1228,(R (R Z2275 u106 106) u124 124),(R Z2858 u103 103)⟩,⟨Z788,(R Z1574 u29 29),Z2427,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3472,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z969 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2651⟩,⟨⟨Z500,Z3943,Z500,Z500⟩,(R u7 Z1148 7),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2772⟩,⟨⟨Z699,(R (R Z4063 u29 29) u93 93),Z699,Z699⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2332,Z2901⟩,⟨(R u1 Z814 1),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2465,(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R (R Z3232 u64 64) u191 191),(R Z61 u130 130),(R Z61 u130 130)⟩,Z876,(R u42 Z1732 42),(R u121 Z2523 121)⟩,⟨⟨(R Z360 u136 136),Z3635,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1011,(R u101 Z1940 101),Z2679⟩,⟨⟨(R Z545 u67 67),Z3975,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1193,Z2223,Z2799⟩,⟨⟨(R u71 Z742 71),Z4145,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1388,Z2370,(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z158,Z3317,Z158,Z158⟩,(R Z911 u90 90),Z1818,Z2588⟩,⟨⟨(R u65 Z415 65),Z3742,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1072 u69 69),Z2050,(R u37 Z2712 37)⟩,⟨⟨Z588,Z4000,Z588,Z588⟩,Z1213,(R u60 (R u42 Z2239 42) 60),Z2834⟩,⟨Z772,Z1542,(R Z2404 u39 39),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3384,(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z940 u3 3),Z1855,Z2639⟩,⟨⟨(R u26 Z457 26),Z3820,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1121,(R u57 Z2076 57),Z2757⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4044,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2290 37),Z2875⟩,⟨Z795,Z1585,Z2435,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3495,(R u7 Z305 7),(R u7 Z305 7)⟩,Z982,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z2655 60)⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,(R u71 Z1163 71),Z2188,Z2778⟩,⟨⟨Z703,Z4072,Z703,Z703⟩,Z1355,Z2339,Z2908⟩,⟨(R u65 Z840 65),Z1634,Z2479,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479497 ok2479497)
