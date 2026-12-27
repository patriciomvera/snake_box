import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2327657 : Store4 := (node (node (node (node (node (lf 286725) (lf 29140078370853) (lf 114912455614661) (lf 1859795)) (node (lf 1187857) (lf 32438747504683) (lf 6376071239) (lf 3293455)) (node (lf 2080563219) (lf 97318524526761) (lf 53332690051153) (lf 3342661)) (node (lf 4228128799) (lf 1126002723126591642) (lf 15906726115) (lf 3408255))) (node (node (lf 11074084997) (lf 99517413531813) (lf 1679437) (lf 16980598971)) (node (lf 7674638256168252833928) (lf 1053944579064430763) (lf 123159866572952) (lf 3440925)) (node (lf 119307817394327) (lf 12282405043) (lf 6778806307) (lf 3359063)) (node (lf 18144022470681) (lf 96111964126363120197550110) (lf 8389500973) (lf 1835104))) (node (node (lf 9740061028098951421956) (lf 1368103) (lf 8707854109071898083468) (lf 140754468831452)) (node (lf 15944596496403) (lf 1062944631225090188) (lf 68725987057693) (lf 3309867)) (node (lf 87421711769747) (lf 99517816152213) (lf 128108474179749) (lf 3539297)) (node (lf 106113677910173) (lf 175926222913568) (lf 1135037413930401964) (lf 106113677910173))) (node (node (lf 42333143965709) (lf 26940786663461) (lf 679955) (lf 3293443)) (node (lf 10537345173) (lf 1450033) (lf 16980353229) (lf 3522871)) (node (lf 51129505521685) (lf 1107989974220161190) (lf 1108016365385072806) (lf 3359091)) (node (lf 2617548835) (lf 125907571875973) (lf 1657385142991847472) (lf 2617548835)))) (node (node (node (lf 1335443) (lf 55528894308389) (lf 119311039013063) (lf 2023607)) (node (lf 5435957261) (lf 10994736881380318601250) (lf 1540282755513466902) (lf 3358995)) (node (lf 100615582834835) (lf 97318390276241) (lf 12986944728738332016672) (lf 3424585)) (node (lf 6375596055) (lf 35738356244527) (lf 16040943787) (lf 1245208))) (node (node (lf 11074183301) (lf 125906229469349) (lf 5167947789) (lf 1711436586065690716)) (node (lf 5570207763) (lf 11068532859376786292772) (lf 6376087579) (lf 3178789)) (node (lf 972865490711134356) (lf 12550856883) (lf 15369789603) (lf 3539287)) (node (lf 18143888220177) (lf 106115691372719) (lf 59930162339885) (lf 18143888220177))) (node (node (lf 110510650499205) (lf 1324087980348203042) (lf 5436448785) (lf 210014908956734)) (node (lf 29139004497941) (lf 7449485359) (lf 15101305051) (lf 3457325)) (node (lf 120409073885339) (lf 99517749035156) (lf 1044961022799544484) (lf 3391845)) (node (lf 88521223381137) (lf 140750441922720) (lf 909359) (lf 88521223381137))) (node (node (lf 9887797112474236461060) (lf 10920940888539839889416) (lf 14832836819) (lf 3482023)) (node (lf 99516339626117) (lf 3288719401) (lf 1826911) (lf 3522875)) (node (lf 10478164982626875817996) (lf 9076653868811560468630) (lf 57731139051561) (lf 3449251)) (node (lf 3422904355) (lf 1026932878649892996) (lf 1007667) (lf 3422904355)))) (node (node (node (lf 1409359877) (lf 55528894275589) (lf 8560226109437932765320) (lf 8389615707)) (node (lf 5436088337) (lf 102815948431523) (lf 6510288969) (lf 3424537)) (node (lf 1253401) (lf 3691421747) (lf 141302345441489) (lf 3195211)) (node (lf 12819112095) (lf 4362592311) (lf 8389501035) (lf 102266124582956))) (node (node (lf 1122313) (lf 125905692565637) (lf 14832771277) (lf 1711436586065690716)) (node (lf 10403094675) (lf 130303739125901) (lf 14967070875) (lf 3375401)) (node (lf 1269787) (lf 12550824083) (lf 1876069) (lf 3277149)) (node (lf 53328528777233) (lf 864796144299262110) (lf 139104127639725) (lf 53328528777233))) (node (node (lf 92919001391241) (lf 100617059377319) (lf 6510223377) (lf 17249042624)) (node (lf 86321931657363) (lf 16040468655) (lf 14832853149) (lf 3424565)) (node (lf 120409073868947) (lf 1396149973036711974) (lf 16577847529) (lf 3285391)) (node (lf 123705863938193) (lf 55530505183301) (lf 7449976881) (lf 123705863938193))) (node (node (lf 95118293049477) (lf 128104447385737) (lf 14832836805) (lf 3326217)) (node (lf 6641530511650192507012) (lf 3288703017) (lf 6510338079) (lf 3408193)) (node (lf 121506840682651) (lf 11585104751532957909018) (lf 15638012073) (lf 3391869)) (node (lf 11476983971) (lf 1646665) (lf 1666398938913718322) (lf 11476983971)))) (node (node (node (lf 2483200005) (lf 125905424130211) (lf 1794253) (lf 1007675)) (node (lf 11879456909) (lf 129205167055019) (lf 15101272265) (lf 3244315)) (node (lf 10330573015638421438472) (lf 3959873587) (lf 9445746397716005126304) (lf 3342667)) (node (lf 12819095703) (lf 4228341807) (lf 8389501029) (lf 1523770))) (node (node (lf 22541666230281) (lf 8412490009117514285188) (lf 13758931085) (lf 1153060609606910172)) (node (lf 12013723795) (lf 792728653582860428) (lf 53332555816989) (lf 3506473)) (node (lf 50029859659795) (lf 169328347856916) (lf 13134550210374361710628) (lf 3440993)) (node (lf 53330676293657) (lf 175926223028272) (lf 139104127393965) (lf 53330676293657))) (node (node (lf 756688309946753156) (lf 12282290339) (lf 123159329734856) (lf 3195139)) (node (lf 10537312403) (lf 12819226791) (lf 15101304989) (lf 3359031)) (node (lf 18143888236565) (lf 105015642841239) (lf 1108016365787955366) (lf 3457393)) (node (lf 123708011454617) (lf 13758963909) (lf 7315529777) (lf 123708011454617))) (node (node (lf 148437157003280) (lf 1044928033423917192) (lf 120960776290452) (lf 3162383)) (node (lf 30238650343447) (lf 35737416572945) (lf 123710025195679) (lf 3522881)) (node (lf 990878240020267148) (lf 855786745484361882) (lf 7449976939) (lf 3506557)) (node (lf 29139809902627) (lf 44535120437257) (lf 2023603) (lf 29139809902627))))) (node (node (node (node (lf 141839281831940) (lf 24741763391493) (lf 119310502125765) (lf 1859763)) (node (lf 1140957193) (lf 32438613270563) (lf 6376022039) (lf 3326223)) (node (lf 3691175955) (lf 106114751783085) (lf 12986944728738600517712) (lf 3227975)) (node (lf 6375612447) (lf 9224227823600260169882) (lf 16846266603) (lf 3441023))) (node (node (lf 13221568645) (lf 95119098552453) (lf 5436448837) (lf 16846250171)) (node (lf 1204243) (lf 1053944579064422562) (lf 1794139) (lf 3522845)) (node (lf 119307280507017) (lf 12550840499) (lf 1594332548917125154) (lf 3408215)) (node (lf 35736342749213) (lf 106115691405495) (lf 7315497005) (lf 1867876))) (node (node (lf 9740205143287027277828) (lf 30239321546787) (lf 1712209) (lf 7449862207)) (node (lf 29138736029715) (lf 1062946280693858444) (lf 68725718491165) (lf 3326251)) (node (lf 102815008792731) (lf 12148162724) (lf 130307497435301) (lf 3309923)) (node (lf 123705863954589) (lf 141300197744801) (lf 1135037413527748780) (lf 123705863954589))) (node (node (lf 24740957888517) (lf 22542605918217) (lf 1794259) (lf 3326211)) (node (lf 99516071190661) (lf 35737416622125) (lf 14832738461) (lf 3359035)) (node (lf 51129237020685) (lf 1107989974220161174) (lf 1908841) (lf 3391859)) (node (lf 2885984291) (lf 15369609413) (lf 1657384043480219696) (lf 2885984291)))) (node (node (node (lf 10872832132) (lf 55528088969221) (lf 128107668906183) (lf 2056315)) (node (lf 2214731785) (lf 96218878664867) (lf 1540279456575832086) (lf 3178773)) (node (lf 100615985504407) (lf 106114751766673) (lf 12986944727638820388896) (lf 3490121)) (node (lf 6375858207) (lf 35738356244511) (lf 9224444023324234498218) (lf 1277980))) (node (node (lf 13221666949) (lf 125905424130181) (lf 7315628109) (lf 208915598884972)) (node (lf 1812127763) (lf 11068532859376786292748) (lf 104576584825608357357961242) (lf 3211559)) (node (lf 972861642219094152) (lf 12282388643) (lf 1925347) (lf 3359067)) (node (lf 35736342732825) (lf 106115691372703) (lf 68726792233005) (lf 35736342732825))) (node (node (lf 92919001325701) (lf 96218610196643) (lf 6510223433) (lf 210014103650366)) (node (lf 29138736029701) (lf 7449468971) (lf 139103322218715) (lf 3522861)) (node (lf 102815008776339) (lf 12148048020) (lf 1062975421309026468) (lf 3424613)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 16040943791) (lf 106113677893785))) (node (node (lf 9887797121271134789636) (lf 10920940892388331929608) (lf 14564352197) (lf 3547567)) (node (lf 10537312389) (lf 4362477615) (lf 6510338139) (lf 3277119)) (node (lf 10478164982626875768844) (lf 1531963) (lf 7047028777) (lf 3187075)) (node (lf 11208532131) (lf 1630279) (lf 811091) (lf 11208532131)))) (node (node (node (lf 2483101701) (lf 88255274378863047984037892) (lf 8560262142083443753096) (lf 8389615675)) (node (lf 82209907429036952849055752) (lf 129204227498147) (lf 6510288921) (lf 3473689)) (node (lf 10330573015638421454868) (lf 3959857203) (lf 141302345441441) (lf 3244363)) (node (lf 10671579287) (lf 4362592303) (lf 68726792478821) (lf 1409068))) (node (node (lf 22541666164741) (lf 125906229436549) (lf 15906513101) (lf 208915598770268)) (node (lf 12013707411) (lf 97318390243469) (lf 9224371956933029675162) (lf 3408169)) (node (lf 32437673631771) (lf 1482805) (lf 59930162520101) (lf 3318163)) (node (lf 53330676293661) (lf 864796144030826654) (lf 139104127590605) (lf 53330676293661))) (node (node (lf 110511187435657) (lf 11745435815) (lf 12396644407632368042000) (lf 17248813248)) (node (lf 99516071190675) (lf 11745452199) (lf 139103053766813) (lf 3473717)) (node (lf 981871590655615122) (lf 1396149973036711958) (lf 16040927399) (lf 3375473)) (node (lf 123708011454621) (lf 55530236715013) (lf 7449944145) (lf 123708011454621))) (node (node (lf 112711552966797) (lf 792726454291169416) (lf 14564237461) (lf 3178765)) (node (lf 1237015) (lf 35737416605713) (lf 778331) (lf 3440961)) (node (lf 720662262378037388) (lf 11585104751532957843482) (lf 128108474212521) (lf 3416479)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 2056439) (lf 8338730055520019054755)))) (node (node (node (lf 4630683653) (lf 99517413499043) (lf 1925325) (lf 8255135803)) (node (lf 11879456905) (lf 129205167022243) (lf 15101272217) (lf 3326235)) (node (lf 88520954929301) (lf 3691405347) (lf 9445746396616225063072) (lf 3440973)) (node (lf 14966579351) (lf 4228341791) (lf 7315693645) (lf 1572928))) (node (node (lf 40133852274697) (lf 8412526037914533249156) (lf 15906611405) (lf 140754468946156)) (node (lf 14161207443) (lf 1062946280693907620) (lf 68725718605853) (lf 3522857)) (node (lf 50031738707987) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 3473761)) (node (lf 53330676293649) (lf 175926223028256) (lf 1135037413930598604) (lf 53330676293649))) (node (node (lf 900803498022609028) (lf 12282355879) (lf 114912656949392) (lf 3227907)) (node (lf 12147925139) (lf 16040452263) (lf 139103322218701) (lf 3408183)) (node (lf 51129505521691) (lf 105015642742935) (lf 1071984269831225510) (lf 3482023)) (node (lf 123708011454609) (lf 125907840344261) (lf 1657385143260479568) (lf 123708011454609))) (node (node (lf 1302673) (lf 1044931881915957384) (lf 118761350267028) (lf 3211535)) (node (lf 2080579607) (lf 4362477609) (lf 15034212510) (lf 3547567)) (node (lf 990879889489035404) (lf 1126004372998078634) (lf 7315742763) (lf 3539325)) (node (lf 55528088969251) (lf 99135754491495030974873608) (lf 2056419) (lf 55528088969251))))) (node (node (node (node (lf 1204357) (lf 55528357437477) (lf 128106595147973) (lf 1728691)) (node (lf 2214731789) (lf 58827831877675) (lf 6375923735) (lf 3457297)) (node (lf 3691241495) (lf 106114751783081) (lf 12986944728738600517664) (lf 3375433)) (node (lf 2080595991) (lf 1564735) (lf 15906726059) (lf 3506559))) (node (node (lf 11074117765) (lf 125905692598437) (lf 6241787981) (lf 16846119099)) (node (lf 1543675923) (lf 1417261) (lf 6376104027) (lf 3440927)) (node (lf 720660063086346376) (lf 12148170915) (lf 1876195) (lf 3424599)) (node (lf 53328528793629) (lf 106115691405487) (lf 68726792429645) (lf 2064508))) (node (node (lf 84122371432581) (lf 30239724216359) (lf 5436448841) (lf 210014909087838)) (node (lf 29139004465171) (lf 3288719399) (lf 12839366271999406604316) (lf 3391789)) (node (lf 102814874558611) (lf 12148162708) (lf 1062977070778040516) (lf 3342691)) (node (lf 106113677910169) (lf 106115624206496) (lf 1957999) (lf 106113677910169))) (node (node (lf 42334217805837) (lf 10920688686960707141640) (lf 1728659) (lf 3350935)) (node (lf 10268876933) (lf 3288719405) (lf 16980353181) (lf 3391803)) (node (lf 10477894764999764770828) (lf 1107986125593821334) (lf 7047258185) (lf 3539315)) (node (lf 2886000675) (lf 13758931077) (lf 1007715) (lf 2886000675)))) (node (node (node (lf 1089541) (lf 29140078338053) (lf 128106595131529) (lf 1024123)) (node (lf 5435957257) (lf 102816082665643) (lf 1540282755513368598) (lf 3375385)) (node (lf 86871620378770) (lf 106114751733905) (lf 141302345490649) (lf 3539273)) (node (lf 86441664369572614550798358) (lf 4362592315) (lf 1941613) (lf 125355600674856))) (node (node (lf 13221798021) (lf 99517413499013) (lf 100344827939109294114897932) (lf 208915598884956)) (node (lf 82814444134824463330082835) (lf 11068532859376786243596) (lf 16846135515) (lf 3227943)) (node (lf 972865490711134344) (lf 12282388627) (lf 1859747) (lf 3539291)) (node (lf 53328528777241) (lf 105015911309487) (lf 139104127639781) (lf 53328528777241))) (node (node (lf 110511187370117) (lf 100616656707747) (lf 53331750363153) (lf 141304224555201)) (node (lf 29139004465157) (lf 7449468967) (lf 123709890977949) (lf 3375413)) (node (lf 120407194820755) (lf 1499191) (lf 1062977070777794724) (lf 3457381)) (node (lf 123705863938201) (lf 140750441808032) (lf 16040935598) (lf 123705863938201))) (node (node (lf 86321394720901) (lf 10920940892388331913224) (lf 14832787653) (lf 3383707)) (node (lf 12147990677) (lf 35737416605737) (lf 6510338139) (lf 3350935)) (node (lf 88521223397525) (lf 34638576050203) (lf 15638241481) (lf 3219847)) (node (lf 11476967587) (lf 21878079559) (lf 811059) (lf 11476967587)))) (node (node (node (lf 1409392645) (lf 95119098552483) (lf 876621) (lf 1007723)) (node (lf 9731940489) (lf 129205167038635) (lf 5973286937) (lf 3490073)) (node (lf 10330573011789929414664) (lf 3557187619) (lf 8302034753247350751392) (lf 3260747)) (node (lf 12819095707) (lf 4362592287) (lf 59930565189677) (lf 1474612))) (node (node (lf 40133852209157) (lf 6641602578041397330052) (lf 14832738501) (lf 141304224768237)) (node (lf 14161191059) (lf 130304007577741) (lf 1810525) (lf 3424553)) (node (lf 32437539397651) (lf 1387137825643986964) (lf 55531981545509) (lf 3375457)) (node (lf 35736342700049) (lf 1581121) (lf 139104127590573) (lf 35736342700049))) (node (node (lf 110512261177481) (lf 12282306727) (lf 123709085556937) (lf 3162371)) (node (lf 10268876947) (lf 12819226795) (lf 15101305037) (lf 3506485)) (node (lf 981886983952621714) (lf 1396146124410372118) (lf 15235342503) (lf 3408241)) (node (lf 106113677861009) (lf 55530505150469) (lf 7449944113) (lf 106113677861009))) (node (node (lf 918820095555379332) (lf 1044931881915957412) (lf 14832672917) (lf 3195149)) (node (lf 30238247673875) (lf 4362477613) (lf 6376087583) (lf 3473729)) (node (lf 990879889489084564) (lf 11585104749883086422042) (lf 128108407095464) (lf 3441021)) (node (lf 1351717) (lf 40136939708425) (lf 2023651) (lf 1351717)))) (node (node (node (lf 9463472261) (lf 125905692565667) (lf 1925339) (lf 16980599019)) (node (lf 14026940553) (lf 837765199746654370) (lf 14564270233) (lf 3375389)) (node (lf 84122774184073) (lf 3691405331) (lf 1859683) (lf 3178833)) (node (lf 14966841503) (lf 4228309039) (lf 7315693613) (lf 125357748158536))) (node (node (lf 40134926016521) (lf 8412526040113556504708) (lf 14832738445) (lf 140754468946140)) (node (lf 7748434236364146507923) (lf 8707655931444491223180) (lf 68725987057741) (lf 3195179)) (node (lf 10404368998033204142098) (lf 1387137825643986964) (lf 13134568226422339960868) (lf 3490145)) (node (lf 87045020344130017658339344) (lf 1441187619047604256) (lf 1135037413930598572) (lf 87045020344130017658339344))) (node (node (lf 1155085) (lf 819750800968704162) (lf 1728595) (lf 3252619)) (node (lf 86321931657349) (lf 16040583343) (lf 123709890863261) (lf 3424567)) (node (lf 15944730714125) (lf 135802505322663) (lf 1108013066850189478) (lf 3506545)) (node (lf 8265006124671624741008) (lf 15369576645) (lf 1657385143260479536) (lf 8265006124671624741008))) (node (node (lf 1433745) (lf 1044931881915941000) (lf 120960373522580) (lf 3244303)) (node (lf 3691192343) (lf 3288670225) (lf 14967062686) (lf 3178821)) (node (lf 2214846491) (lf 1126004372998078618) (lf 7449960491) (lf 3359103)) (node (lf 29140078338083) (lf 99135754527523827993837576) (lf 2056403) (lf 29140078338083))))) (node (node (node (node (lf 1335429) (lf 29139809902597) (lf 110514274869385) (lf 1126035161941164210)) (node (lf 3288473613) (lf 10994736874783114616866) (lf 1540282755513466950) (lf 3490065)) (node (lf 87421443301523) (lf 106114751766697) (lf 12986944728738600452128) (lf 3408201)) (node (lf 6375596059) (lf 35738356244535) (lf 16846282987) (lf 3539327))) (node (node (lf 13221601413) (lf 99517145063557) (lf 5436448781) (lf 2072701)) (node (lf 1812111379) (lf 11068262641749675245580) (lf 6241869907) (lf 3178785)) (node (lf 7969714099905612644488) (lf 12148170899) (lf 15772459235) (lf 3490135)) (node (lf 35736342749209) (lf 106115691405471) (lf 68726792429613) (lf 35736342749209))) (node (node (lf 92918464454789) (lf 1324083581899038754) (lf 6510223437) (lf 210014909087806)) (node (lf 15944596496389) (lf 4228259887) (lf 12839492374438441861148) (lf 3440941)) (node (lf 120407060603027) (lf 99517749035156) (lf 1062977070778040484) (lf 3375461)) (node (lf 123705863954585) (lf 140750441922736) (lf 909419) (lf 123705863954585))) (node (node (lf 9887652997286160605188) (lf 10920940892388331929636) (lf 14698569875) (lf 3449251)) (node (lf 12147957909) (lf 35737416622121) (lf 139103053652125) (lf 3440955)) (node (lf 10478164982626875818004) (lf 1107989974220062870) (lf 7047258153) (lf 3252619)) (node (lf 6644097059) (lf 15369543813) (lf 1007699) (lf 6644097059)))) (node (node (node (lf 872488965) (lf 55528894341157) (lf 128107668971721) (lf 8389615723)) (node (lf 3288604689) (lf 129204361732267) (lf 1777753) (lf 3408153)) (node (lf 100066162565266) (lf 1466419) (lf 141302345490593) (lf 3162443)) (node (lf 10805829783) (lf 35738356211759) (lf 7315742821) (lf 1376296))) (node (node (lf 7231862348606289805445) (lf 125906229502117) (lf 14027432133) (lf 1711436586065690716)) (node (lf 10134659219) (lf 130304007577771) (lf 14832853147) (lf 3309863)) (node (lf 972865490711117960) (lf 12550824099) (lf 15772442787) (lf 3195229)) (node (lf 35736342732817) (lf 105015911309471) (lf 130307900350637) (lf 35736342732817))) (node (node (lf 110512261111941) (lf 11342766243) (lf 5436416017) (lf 17249042656)) (node (lf 10182728842672787832836) (lf 12819243183) (lf 16980353243) (lf 3391797)) (node (lf 120409073901723) (lf 34638307581975) (lf 15638225063) (lf 3506533)) (node (lf 106113677893777) (lf 1613893) (lf 7449976913) (lf 106113677893777))) (node (node (lf 95118293082253) (lf 92919941079177) (lf 14832787605) (lf 3227913)) (node (lf 12147925125) (lf 26941055115281) (lf 794719) (lf 3375425)) (node (lf 88521223397517) (lf 11585104751532957909034) (lf 15638241449) (lf 3375485)) (node (lf 12013838499) (lf 1638599) (lf 679987) (lf 12013838499)))) (node (node (node (lf 4630618117) (lf 99517145063587) (lf 181426532859980) (lf 1007707)) (node (lf 10805715085) (lf 102816082649251) (lf 53332287234073) (lf 3522841)) (node (lf 10330573015638421454856) (lf 3557187603) (lf 9445746397716005191840) (lf 3293515)) (node (lf 14966579355) (lf 4228341815) (lf 68726792478765) (lf 1490998))) (node (node (lf 40134925950981) (lf 8412526040113757855906) (lf 15906480325) (lf 141304224653533)) (node (lf 10403111059) (lf 130303739076749) (lf 68725987057755) (lf 3457321)) (node (lf 50031738724379) (lf 169328347856932) (lf 13134568226422340206628) (lf 3408225)) (node (lf 53328528744465) (lf 1441187619047604256) (lf 130307497500845) (lf 53328528744465))) (node (node (lf 110512261243017) (lf 100617059360931) (lf 123709085524113) (lf 3187075)) (node (lf 99516339626131) (lf 16040452267) (lf 16980386013) (lf 3522869)) (node (lf 1286173) (lf 1396149973036613654) (lf 1108016365787955398) (lf 3441009)) (node (lf 123705863905425) (lf 1459208065542299652) (lf 7449747505) (lf 123705863905425))) (node (node (lf 918828891648401540) (lf 8560081976655523119240) (lf 120960776290500) (lf 3244301)) (node (lf 1677910035) (lf 3288702993) (lf 778271) (lf 3506497)) (node (lf 990879889489084556) (lf 105015911211163) (lf 1925227) (lf 3473789)) (node (lf 24741763391523) (lf 44535120453641) (lf 2023635) (lf 24741763391523)))) (node (node (node (lf 10000343173) (lf 125906229436579) (lf 15705260236) (lf 16980599003)) (node (lf 11879587985) (lf 1053937981860438178) (lf 123709622395033) (lf 3391773)) (node (lf 119307280507029) (lf 3959840803) (lf 7181475939) (lf 3342673)) (node (lf 1318945) (lf 4228309023) (lf 8389501005) (lf 1638472))) (node (node (lf 40134926082057) (lf 8412526040113757855876) (lf 15906480269) (lf 139105000063196)) (node (lf 1220629) (lf 1062946280693907596) (lf 53332555702301) (lf 3244331)) (node (lf 10404369013426501148690) (lf 169328347742228) (lf 130307766132933) (lf 3514795)) (node (lf 87046200935750735069642768) (lf 1441187619047604256) (lf 1067481769849749676) (lf 87046200935750735069642768))) (node (node (lf 24740957921293) (lf 1384489) (lf 745555) (lf 3285391)) (node (lf 99516339658901) (lf 8781505959783715651750) (lf 139103322218653) (lf 3506487)) (node (lf 51129237069845) (lf 855784546461073558) (lf 1108016365787725990) (lf 3539313)) (node (lf 1335331) (lf 13490495621) (lf 1657385143260282928) (lf 1335331))) (node (node (lf 11678236816) (lf 1400875) (lf 120960776175764) (lf 3260687)) (node (lf 30238650327059) (lf 4362477585) (lf 1843297) (lf 3227973)) (node (lf 2214846487) (lf 1126004372998013082) (lf 16040960235) (lf 3383707)) (node (lf 55528894275619) (lf 99135754527527676485861384) (lf 2056371) (lf 55528894275619))))))
set_option maxRecDepth 524288 in
private def p2327657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198c3768744924b0a441bd49238c460dea490c10708ce02f248fc29303e510f621d843d057d24763ed833e9237015c09749198c0217f42c5491786522456311829506f5244e27b84f3101d1a9e3538078922302fc09341bd80f206f4353c6790ed61a9a487c60d0c5919fe079812886ff19fc03c437986fe17fc1bc490d895a12bc1be490b86761adc133485f86c60d84085885e8da318343684909870a1714323490787560ea403f490586221f8241dc30d1075240e05f833891170144050468b809e1a2a368c6d1111618b2480c29103e523fe02a827a91fb0c4c19e44eb88be13ac24348fb8c1a192247cc06f039205ea32ac76b0caa000a37fc7670dfd23de07e811491eb015c13d466f8ece19ba479c52d0c0d23c6250847e8e331c6420b48ef86460d22476c2090ace09b2475c11711660f02474c11911cf1b3c19c48e58b1a18fa471c31106a92386272847891bf133c25948dd89b2126423f419186ca0d8c16c819084df0d7c137834691b718141a448d9868e1f2e302847a881b008c206805a876f1d3429b4387870e0c641db87cb119d235e188833681f303e407a865c91ab082441ec31106751ade41e86b691a718ac3ff85e291a3093440648cf81fa0d4a425c30b060601fa3a6c84b0e991a4634887690e72142e24b850a9177125c45d48cd8b3218aa34bc7690d2119ae33586968cf719ec03c48cb8f6a1c1a19ac31304120cd4464c6cf0231231e07383448f6f03b41a24197832e0552336c66d01fa1eda334c6690d6d1c7603c871d0ed619e2462c25506c110ce21984310c811f163e2826c8d6b1da435a48c3845e0d223e2c7c50d69142e225850a8e271c4c20b48c183560eea45fc1190d6e1d6c34948b7816e22da45ec38506c122ee0d6803f023122e62b785468e6309341b0471587c6152a101c20304d9197e39884170cbe1c5245bc19302a91a5639f8694916b0f842a448b38f8a1a42458c3130fc12286292856f11411f960e387e4915f1f441dc48058a6e179431547eb8bd21faa3e6c3110f990e0e303838308c6064c0a94751837220143154721899e22ba375c77f0e4108fe19483a306f908de11b8007047d19fe33f87510dd51a2e1158278819f000c06786550ed61a2a457c46308f922b629283dd0ada1522455c22b07ce1522454c10b00fd229e1c883b88fd31fa437148a58fb62242451c46308ed228610c8546913f161c303489d8a4e151244dc0e508f522661ec84768e1f027c168807e8caf195c3878416912f0c4c19b489588a2178a449c57107dd2246306862a911f0c4c19e888d8fb618aa445c7690ee922262bf85cd05ba0b5c1bd48878c320dba442c5e90c9114e62f285e90a721f063e0833691071e5410487a290db0c1c4364881872e0d4a43fc5e90c5921f6438887b80fe21e60a183af06f921c6146887090ef0f742a248758bf618fa40dc145103521ce29485468e231c4420b4871875a0dea437c321068921b610a827290d70a441c043a7874a0e9a434c4ef0c91219e12883ad06bd219615382ad0af60a22431c3dd08fd2186300847890bf094403f485d8a4a151242dc21b069121662da85468d3f1dcc34f485787822156413833e90a7095413c48518c1a169c315484f88ca11ea426c6130c591b2615686c90c55212e3ad877690930f742a4424b842a0c041258276874f0e9c03f484184a221041d488478bf20d9a422c24d06560d7a421c2cf0323064403f484187520d7a41fc2190a9120f633486d28d4719ac35146c98eee1d6c364483b860a01fa41cc7550e931dcc3a4423d84fa09ec0f5823c906f085c1a14835864a0d0a419c32504360d0a418c46308f105ae260816a903b1804294881d08f520be37886c58ee61b12416c6d10ed21b1a415c32701a60d123e9c7d30e9120a62da863a904f1ed43784825893a035409546bd8eda1af227cc4f90965208e2ff863e90430c8c1a1481f893e1e8240ec0d50015206e23280bc8e971da43a547eb8fd60ee240cc645102f1fe439a4815864e0d12409c7c90d6120461cb8648901f01e420b867b0eda1c42406c36106ca066408646d9901a1b62235c60108d61522406c66d0dde0eea405c4d908f12026310880789ca18f2402c7d107811f361c887cd0771200e37b873d8e7e1cf2400c5050ee31dc43b987368fff1f3c3aa47fd8ff21d4a3fdc32701b60d123f5c6470efb1fac3be46e18cd61b823fcc77f0ef91fde31086068feb14942b785588fe713bc28247f183560f023f7c4e50c7d1fb63c186dd8ed21b72392c7830ed21c923f5c77f0ddd1b5e33586d68d9f1b3c3b9868e8fd31dfc3b747e781aa119423c47e583ae01fa3b0c7610be11a0e07683488ccb01e433286828fc7130428247e184020cda3efc20f066d1f7610483368fb7199c3ba47d986260ce23ebc2c3057e07b415147d58fa20eea3e9c7730de11f4637887cf8ee61dc23e6c3510f971bbc3e4c77f0db11f1e002800904711f163b486f28cbb000c03c86590eda19ea32dc0030cba196a3e1c5370f831b4c3dfc75b0e991ef618883388df319ac37c47bb8006105c32d87670e25199e33386d08f73184c31547b78db20d4a3dac7730d9d0dde1bb82be838707440e1807e8f6707b400547b1891217bc1a947af888e12fc28547ad897213ac28247ab87ba11da3d4c7990f260e1c3d3c2f50771) (ReplayFast.packedGroup 6 0x1bac3fc8a218912179c4344a1f87d6123250ec803077d286e2ce85dc8fbb0c443ee4791926e1e4250cc44b142b178c50a875e942f10742df46b78d6e254a50ac6bb12a5284e3b086cc94230bec45349638912258c0894a0f8a52087c4244a0d835a044a505c2fb12a518be1a388d9064e0c943174a098a4a15723e2c7c50781281e3028478940b11f42a1863e8fff127423d462f87ce002a2efc62f0ffe177a169c2f50b420ef43e8862a8027032c42b83c1002624420f8c2d303e12496197892494070cc40a2837c83e307c414f4a0186220e441a949ff844220824fec22112bd27ee190836093f3126c30289f789b2038423c49f588ee11e401583e8817302e4087472f8e5e10d444749f38066031c08c48a98bd2191a2cac90706c20d8c12d88a8871716541c544f589161234230865b09e927c614d81f293df0cac4f6c32d001513d638984f50cc127ae07d80f70cb927a618d831d0cb1279e1ee85490c0211ea3fec6450ffa176a4f2c8910ffe17724f1c6970e710b6e16d85a713c31efc3bb862a92eb166410489698c561f6c19b469b8dd61fe424389750c8915ee3ed884c85b7169c4b4425d85b60972055c371015604f61b783710af604f434d871893bf168417888d29033206428149dd86420d1a3f8c2fb0fe1276e1938325001525361cb894c93b3119c193860693af10e40bd438b8a3e25a20bec38b02fa0eea342c31f0a421a120bec17d06e1275638985210cb5274e098817485cf0b9c1c983b893a301c40bd49cf8d7a19ea4e6c6090a5a09642ac49cb8af2203a4e4c3970c8d271e17c81b50781197e2e38646898b197c2624185830a0dc24e2c59f0c5107ee29081fa9387270432d82038066080a4e0c1f70486099a498c35112620d4a4dfc1b50cc126f6294854a841700cc105826c937709b40f0826a937315f414349b7849209aa38ec71d08a526d60dc83ba93670e344a449b18c3a187c20f41a9807206a408c49af81e60d8a4d6c39f073a19ea0fdc1fb0a6d26ae0d983ba93531cf428449a78cb21aaa4d2c1a707160eea1c4c2e707120ee24d1c5b50c7d268630c899f0226262e30c81891315267e0c081830c91267630c84f11315266e30c83990b92191a43ac8750a952666116834a932f06e44cac38d12d61df41dd499389de19124c8c6ad0491263e34386d28b1f163c28f8536931b171c2c785dc93170e6c32443db87b615b42a249898e92147429b49878ffa17724c2c61d0b5a18fa4c1c827066d26061c6893892ff0e344604657855a0aa403482850cae19ca4bec3cd07920eac425497b8fb21ed43788979871a0eea4bbc6b704d925d61f585c50aad25ce100885692e30e4c1ca8660917f22fc476496f8b6616b420f496d8dde1fe44b5c619071a21a24b4c2050a6d259e1b0836503322596057810c92c71bac34649618e7a1d724afc321068525762ab895b8aba1c0e16d85cc87db198438183ec92b31c243ab4957926e1e4a4aac4ed09e2203a4a9c03f0ad609b207cc119022600e407c495185de017c156494f81fa1d924a6c3190c32233c36e878310d103a612285c906a21fb432340d781d2035c005494b8de21ed43f0494985f60ee24a3c4e90a2d251619380d70689250e223880e928315f449fc0030d820a1a49ec61910d124ee17d83be92730bb41dc49378c7a190430e861f0b72107a498c245126124d60d5838692670a0432e4931848603e2497c0fd022a1a343e48880922b0bc42f142838506221a488c8b30231237e0c980b7021d223e2fe84788cff090433f835490cf03cc488477f86520a4410a824d03e617d41b2836102160eb403f8051061209ca3b9c0d50212041c092886700a201fa3b5c3a3078a212c085876a8edb0c1c1e2476b865218241b147698522248c20f47678662245420f476586221c9c19c87b50db51d8e31284b28eb7149c30346a986621aa23acc315062e196a21ec743087a0afc21c847c8e8710ec21b847c89f3189438d837c808f011c050414f88c618940a784c909f11cfe181830b0e7d041e1988465020e052c05e473f874e01fc0a183788e670cbc1c0472f8bfa11ea396c10f02491cae302847c8e4f0c441a9455f86220d422adc55b0bea157a38dc15100151c5e27788fa8d530cbc00542138caa196c35487130b4a084a388c613111d1bb630f88de8cc71bb433146c38dda1b0a34dc6ed0d3519c63768670882f1ccc20b40798e6601e2001c73300051ab63b386ac8e071d9c381470b8eda1c4232cc76d0cb11bee3b6872e8ceb1db433a46798ed619e235dc6fb0d751b2e37d86ca8e131da438446858ee61a12372c7730dc919f639f867c8d4b1cfc39346898e7e1c2a049c75b01251a1e3ad875889571dfc25540ad8efe02b22f8c7650be11a163b185f08a471d0c29144ab8e5612aa340c72d095510b638d842c882f1c5c20b418d8d4a0632056c6890159024e34280928cfb1a1c04940798d0201e233cc67900f1198633e80788007198400146638cc6000a496c57f0b9921f6194887c91bf118c46f4871865221c2433c32910cd216e192885a91030c6444043a1862e0c54103865a86ff191c2ee82e90c8a17740c582fd06fe0e8232cc659000524ae023827290871b943b987808dd31bec37446e38efe1b8a04fc09f108524a629481f2924f17b429b47618efe1d823a2c0030a46)) (q (ReplayFast.packedGroup 6 0x1c435807305b21da2480c24f12012cd63d185990f492cce26c851496631bcc4a44b278ff21c5a3cec21d0e660b0204dc195013e0b3c03f809b025d1c5610e85b70e291e363ce85650f191cce2d78b2687670bec59042d98522001c435832f00e601bc20f83a70a5e1ccc311819510fa0ecc16c82dd056e162a597c00710d618842728b2d8c7e2cae2dc85b1083d2ca610d8682964f16dc20f479d8ace15ac3ce4b258b3214f2591c0c90356215a4c1c3111306229a590c3b9104e1f7258fc63b087618f2411c82306912c760ba8179012e01da58dc39706a12c661918344962f03343ac46cf8d9e0cfa58ac5b50c3e18fa435c1490c4a1aa44354b1385fa0ba44aa4b11887e18fa587c6ab04910e961d28378961b0f9c3954b0b845e1a0a584c75914e12ace3338ab2960f229419f4b058b4e08143644b03843e0d22580c1b70072045a57fc3a505320dea57ec6bb04d92bee2d3820f15f51cce311873295f7184c47e87db0c612be614682b895ef18940a4837c924716144914a53839e01b40bd49b5936a294c3774af58c1a291c448862d0b4a12dc40742d595960d840f982d507611a9e10381f90cb506fe35381be92030cbc296821512011d8e0a4876295e718042a249f180a20492349c0390d25170e29789f08b7b16f420d85c28d2711443494a2389de288a56bc60115ad1da6197876889f3189427c492b861224aa4f8c32f13e10f6e29283da88b7126c22d410781aa041a578c5f30bea0b5416e858a8be3233c37085f0806303cc01880bf02552bbe0718227068d2bb614a838095d700440674ae987ba11ea573c5b10c752ac607e849314191b6636c855e93ef08e41a4498f931e178a4f6c07b00a2043c09648e7892a239c089445b8bee27da217c42f08b50a7e1d2838103da0a7a27cc15106620024002841d09f22ac41c0468b8d1627b41b04ae587de2b8e12a860914112b86075800a9257088c495468b8ae61a2a44ec3dd0ae62272504c56f14112b7e3068599097a12dc52a87fc95472a8c02d827895bb0ca412883ad06c12b6e310863e95b3009c0bd4ad788ee11e401580af00152b562778a3891a300244684ad388ca11f2226c44d0a112b460a28178959f00b43954acd87a20f4c3dd4acb86ca06641b04ac9841e0cf246dc46511b62b1e10b822700152afe45583e7157e149c2718ac589a2107a21ac47b08f210d41f44ac383ea0d1a560c275004209ea468c32b11a11cc61958730957f22ac075860108f92af623280af08f9064e2d08890816f02dc0c945cf8b9e264a41bc325106d2aee1cb893c957320e429b4a9d8c422a7251aca350d992ade23c8ab581b6002a559c77510a12ac616a829e955f26b433d84f10c91176630684ef0bb2264c2eb85d10ee117663c087850f9e1cf431485d90a0509f602b827c8327064c086440b8ab2102c2b04aad81c2127423f4035819600d408c4aab86562aa612c8364954f04a400f812c924f249c19e4aa589fa145211dc005001208ea551c275013609e2550c1b309de18342608800913f227c2e6422b84562a7e10c800a953b0c8c1be48478c1a16642b289870b8e17243158a450ede111422787f9122619221afc84706bd2a6e2f38644953316cc20f4a97807e125c08c42d985aa0b640f94835843e20d2259c467016212ca4eac44b0a05147e28f89d486cf0c34182890700fe042c1b3482582122092539c4bb14e5278619f8337018a03342f4831510fe196c31584bb0986278237ec5e90c5513b625c84ed0a05165630485948cab195437e83d6952b042c0964a93825e063c0954a918d5a1982547c1ff04221d6432c8a8d818a0ce2545c2090a792a260e781c100fd0236046808b0a11183e30785970c552a1e0dc83c0950b16644484a838ede22423b2c3110c1a03f446787650db61b7406487cf0f06224431688fb0c8e1294215857909892a062e6807d00b529fe27b88fa8d2706dc17e81170bc61a1c3494a7d848a090c32e4a65867229943164a7b8c92205c2824a798c8e1fb41ab4a7781da202a4c3c9870c8d204e135881306ad25662f1895907fd29be07688db101529a618886f90dae1b8453783b88c231f3c35944eb8c2213ac534862c94eb12dc539c6110c5929c6316862b085612dc3894a6f86a2098419b4a6d870a067c1e24a6b8c1a166417d862b0fa2229a534c7cf0e45299e06481ab1193232419f4a65817e12d423c4a63867e0cdc065875894c319ec33086590eb2030c19c4a5f924e0cda4f0c5930e2514e6104853d0a72278252ec5670412099a52dc393072a203a52cc3cf08f9295e2c8860f0c5529562e485c7101d0e8619f83a106712006400862c94a71fe447d4a518dae0cda527c52b0b9922ce1dd88b3022d293600f802904f1292e011802d04f11f8e0d687e294930b741d84a478b262242522c5990aca234a521c1f514151dc631487710a052906073822f0c5d28fe25a862c947b130448747d591220e443ea4a3b8656182412c83689473112c2844a378e821be41e048038dbe1b743528783144119e640185088ce7039c43740698cf219cc0344a358ff2264a517c615145d28ce30b899294630e4c17583be945f185c4074a2d85f61e1c37c83b8945714ac3034a29899e11e2513c3df1135250e2288942944b03f424988cf0bde122245dc0c91175288e24989b50dde) (q (ReplayFast.packedGroup 6 0x2ef419f49d7840218344eb86f10f6a1f3c51683369757080442a8938974f21f4546cba7062e2a3243ec2e717520eec5d583c08f5b10943d6880e85df0bbc5d9472f90fa245c312872f083d2efe272888f0c7d2ef600a8864977713944478ba495d70bb410087e104da0cfc18a831715d52ee65548978976f006406741c980a207240924a139426225a4cac9950f3128fe1768a3e976b0ee41dd82f9037d2ece046826c8117022c0df43898c320c4c4bc838902fa06fc1c6808f07712ec62da89bc975f0b742ac4bad85da0f024e7c9cf050d113627782550c1221a432283850b8a0d843018558836306c42264bab85f225c25d4c1a3035e19825d3c6a7162f2c5c19b4ba58ca618f2555c60915552c9e3048b5d04b2002a584cadf068901b6339806c95bf034c071800a8c77188431d4a218e9a14f2036c609091e01b412a87a10f3612741f7879f09de282456f878b036628e439a86eb0ff225ac3cc832916ba0d84079838514412b7e07085d98f461e84277879b0ca6112c2b28b090c1a29142cc82ff0bb2224456f876f072a2c9a584c7a502ae2d8440389370c8217f430e87430b7d2aa64138896947f0ee437786f10ff21ed444287e0946f183438b83bb0f02067c3e78a3f02f528b63078b0893af080417682e707720f041ca81bb0cc21d644e9c33712db199c3ba819280db1e84277879b0f1e123c036878b0366127451b879e917b0e34404c96d1355034617d83c080db01b408f80d080db1e543cd878f0f4201b43d284e5030a1e6430c8313071a25ac3c386f90dd225e41b8819f13a50616329880880db12743cf83ef00da048e3cc838d145a25aa036c60d103622f400583290c1201b4090812313ae06143c9807117490616176820115521e8c29281850c0e0094234817a955308042b48aa8830b14941f3854b005e163402e86c880db0ca4304818513ae21ec0368ba582f611a427184d10c0e14ac20f48bd865218242968259003615843c985c505da22f45a4481b8652042440d4aa985b6169c2f68b7e93af17f43118625083e138c4eb847c81a3182406880dd13de2aa24b9c2ed12e521ee43d860904b60eb41b44aa99552002a0c2c1c9032102ae0c280aa844f0d1c113843496d320dc1a28b9f068528ae30e8a2a940b28144c28b68971f14b45c74b7d80122df25d1c0db01de002a5c3c255170e27bc1b24ba184aa0d7a44dc3e711350d9e12a8366973f00a40054b9d8b4601941564b9b84aa0d9c13d479d93de1e740054b9987ce08c42a54b9783aa071403f4b9580a604b242cc22510b10e3e1c782eb07712a9e1b2835f154e27ba5c9c73106c2002c3028a4d07be11ea5c8c4d5083d16de2a585b70b5e107c26488a2971f09642ae4b8d893a2de23adc75b17050116022812e9713014c5c44b8b80a601fa5c4c1c9025d2e1e025825506be0d945608a4d013e0492553c04b154e04ac04f802904e52da630f8b828d1709541b0832d0e621a2c5b445598ac2224c2ac4ae181b22b82560c255158227ba5c2c58d0b42151c201c2250f25063e23c840308f9025e0ba8179031e025c0ee4b8387c6107a5c0c5290c0d0f9627183e4963f18f458f84cf083d2dfe4c8833684931abc1244b7d84b220325bdc3df08fd2de62b6852510ee25bc23184cf0f552dde05f83cf16e12dd629282250a912dce17a8a8696e312d423f4679837219e41dd4b6f8c0216342a347c38f860cda1f2c0eb07ca11fa486c90d083d2db6495800a96d716942624b698ade2da2015c477005611e25b4c525045622ac55142d785ae1732368c6d1066d2d9e2b3853696cb24dc26d84cb083e18745734b638c42268a5b0c78b09ca1e92212c505084a14225afc4cf09c2107a5aec32906c9200e2778802907320e42ed4b5b805a0fa2561c5610ac61474561853696b3078432e44498892178a5abc59f098618ca14fc29f06f92d560e583c4962f2c5c19f4b53952209225a8c1b9146f0bec51b8a38969f087c1198b4d88ca002a5a5c3230f6d25862f1896114712d263f5894b07712d1e18b87eb00222c3e32c85c9161d2d161c889b49687080419f4b41845e23ba58dc319163529b6277886914da141259fc62106f52cf605283549677229c3e8c7d111212ce618e80f506a92cde37286da965f2b2c56e807e96530ee43e888509643209c3de49918da6199c3df8775100921ae304879d84b20d823b4c7750bda1d2c29b440585a2173216cc4050ac10b064c8897080372cbc3d2829105b22c8415f858d000e21ac1978b29120214b43b481f303ea0b043c7879d070a1e8c3ca8567166e1e6c1d183a70f2e02040e7860d16721b6c3c0855f0e4e19240c48b3b0c521dec3ba86d70e962354545801b014a29f259dc4b502f6038407e878896731ed43e788d50c5202fc25a817a96430cbc148852d0ed207cc0fa82c1070a240416c878f165e001c435879d0e7e2c843d1879b166a2cde2b389490de21d243e7880496432cbc3d2476985820e1448082d90f1e0cbc594800710d60a443ce81eb04b20ae4170873f0f2a1e8c3cb8b210f350b0648082d90f1e0cbc594800710d60a443ce89250ed217f459b81eb04b20ae416082e10e8602fc3ca82410f46220c3cb83110ace242a59bcb2f0f4a0cbc5948795124a001c435829105b21e743d1860b0be624043c7832f06c225d4188879685b3) (ReplayFast.packedGroup 6 0x25241e08395037d2c5e26e817a95fb0bec0c9820115fa1dea584c01f04e52ae61a38ab904e52b7e010812e9573012c4ed449f80a204ba167c05704aa15c413d86090ab22734301800b06c22934167849e9567095413d82e10c1a1664448876f0ef61fe437c8647077a17140cf89cd025e2934005421b845a086c005449f893e1f94094812f02162e2a53cc833161129a612a88c58f320ca4304836090e72b1c3c741d790be01440eb812e8f2318244624467836a19ea05ec21f10e5025e0a2809715a202f403985fd08ce2c8206bc0d70f1519c63c986710f151d4616282c914f11c9639288848ce3006c06b44e789ce19c238fc71f1539003e00780688e3f0c8458c80b116d119de31e86210f2119c62d9863e8a0319c438f40938c4218f2046c08d022d01ae30681b914c60cfc33b89710196271c17c80390dde1bc437a87510ff21f3c4878a71097a183c2bc806b0c8a14040494a2d9572176a514c5b1052a0aea404c5270a8d1fd627387ad8b7218fa3bec60904aa1fd236cc5fd0c4a188c516454d80321c9c052854c8d330f7446c8b4f08f5185e072881c8bb300f453e454d87720eec2af808f058a2d62203c3b907760e3c047822783462a3a0d9c215049e09da0cac32701a60d1a000c0010f4105a655987de81a3118c51440018f36034456f800080c308a4317400180c200043ca81110f2e0e440ca87a4827f039c2038465068e08a41134061974e29a41c885d909de15340d9880913561b6437786f10f921fe434f87b5140221a43258103020a185430b82cd0efa1ef40f080cd0cb2196c33d86990e2604fc25f806102d11766534848f093a1e7c2ec83911726041427787ac8bb3123c24e879f0c4e1e2c5b080e1146e1762547c67b0cc22a3c58b4377896a27520cac311032a1c5c3c386d70dc21ef419b835106ee28023d6c1b313561b6437786f70ff21cf4434864b0362185416687ac974f03445b8c79515bf20dc56f834b068a0c9c56348298ca620a257cca93021e04aa180c30115f12cc654686671661034606887a093ab13bc24889d481a303443cd4a1187de156a1bbc1e102062eda04dc01b01c218142fe846308ca250c00583e500e2107c14a838101360ddc15c858d005a2dc43144943803618142fe846308ca002c1bd83e5052a107a0a9c37b02a60e0249dc015019d1fde21b85be8c1714b419787f681a30004508878f14d20e4430580d10f1620243cc80d10f1606cc27783910c4224ec37786f70f921cf45d287f9096a2d7c43488850a0e15dc30b835306a204141228942832b06cc0ca454d81a21e2a1f0c3e10a992e4e401872696f3295451786469333192c324861714a906561dd86f10f9e28f20a9c19502a5038e07189988fdb186458d87ed0c912c86198814515da107a577c8a906a12bae59083ba958b2c643cc4a1d83920d22305c7a10f361e3c000849d0c161e2c3cb879f091e06cc1c884ef05f6287451c4a6980021e5a305c7a10f3600043058a118f1e1e5c1c887a50e2e1e1c37c8a108c1729a4305878e94d313943db85ff1749182e000879709ca1e541c88ba50c1621a45348786946f2e944c285fd0c3e28b65c1847c804f009c1f4494b85da2ca2470c94b127109762ae855703d60972449c5c50e1f09042ad444d828a280c2fe80bc839308cc10f800a813f083c19f406d8a4a18241958259043a07cc2b0828b05261732000c06d0002027c190844d0392101a226c0570096039c1a3821704522d3421a440781ce0d1c57782170015072606981090255027e3d0809f000201b43d2860d0c120954553810b089a1e043e78891121e28f425a878b01c211fc43085590392224c1f7840704f61c3c09741c994122cd208ec0e1025604a40e4804b13de064204fc79b11c201b4000860904aa1e54553878b021213bc0d9811d09221e7c02b85711726214c13d838503ea0b8404f83bd025e1bbc37880bf0ff21ed4442833c823b13bc3048255154e04240798a2d0dde1cd428284b5023a0d843ce86050055047628284b50c120954553810b070a0ef41708a3700a2047403f8861175d28de12a827b0ae228e43cf4a2d89de1bac3fc84890bce1132115c56f0456214a470c06d0002182412a862702ae2a9c0858b6101c223840c288610c0a1564524836091c30384470463b8f2618ec2d88b1e942703940054389912e1b3433386e30de60e22042c60d05da21442d386c916521dec1ca83930df20f0404281be93af0c4c50947c38bd217943e148f993aa058451c486588c627d23bec3bb0dde1bc43fc87b5110a0cda397c3ad00fd10960708bbe80031e84000879a81a303845dd40018ce61e3c036879500021e2c0d984250f4a03444ca4425947a06ee3bd81238df21b5c5d340d189de1e540d980d10dee1cf437887b50dde1fe4310836b151a048c3c981bb070a245c3298b1e837713bc3ca8869110a185430b83370e26220c2128b7909221e7a091c6bf0f6a1b141768201147e1f841c98971062a017c43240018f2a048c070815700da04441b5881b030a1e9427780010f26006c005807103760e1438b877d146d06ee070881b0036002c1f2872f122e2b1447c40018c1a28fc1ca839313ae003400580010dde1bc437987f90f6a1ad43228aeb0b8a158c4e6400184020bb45d681bb0cf61af4000877b0325000600086d70d96)))) (q (q (ReplayFast.packedGroup 6 0x1e2c08e879711ae1ed4047411d8002136424d80e108fe21844fc81cd08b604740eb812f02120d6c025805100162cbc16a8219004e05ea53cc8c50f4a1834030879514f21e5c18888d70da21b3433384bb09861f243fc86f30eea157c50088fb0c8e0eec44882cd031215e455c4a7994f22b94045409b89360dac04d4a79918a1e9430680610f2a1e8c53c87970622235c36886cd0cce12ec26187c90ff21bcc3ba855f140223ec32383bb148e0b340c48ab9835e203a53cc7a514ca01843ca808b07de1e8c462825f0f3e1e94306876f0eea1fe4384874b0c8e171412a855b0ac60102532cb3511212906072847e918b0e14045838d0f320e443cb83fb86521e42162c49b03ae17dc23c42518f120e443cb838d0f320e141da80010936026e128809b1189094612688c4813709443f2877307f6002a045c7a50c1a01843ca8789076a000424d84ff0f1e022c16287a312ea1e2c1c48b9301c213643cc88910c5a11fc405842b07c6118c20f809b0aee1e4c26284f3147d25d630681230ef61e1c448862d14e6191c215857916621c4a162c78f0f4a01840dfc6110f29022e045879e805b00b4005408b871a1e641c8879706520e4c1ca838500c21e3c3d2860d0f2a1e241da8001093613fc1db82fb0ad61e8c045877b1122295c0c9862d0b3e1e4c25a8975037e1e2c0708b16837f29cc407803d035e1f12045c393072a1be435d812301160f02047c6f10db61e0445383bb0abe023c16281be939f006c3c942c187260b024bac5fd0c46189443fcb8308ed1f4e312841e8c5f1e9c41388d68bb30bb417c89ce8baf00dc2ec448185f608241dc8b4f0de21bcc3c387b50d6a0cdc19f88ed04ce0c5418b88850fd600dc01e82cd019e13dc54743fb8096039409740418c1a23ec323884709ee13cc2e485d705fe2de433083d10cde2c94108804107f612041ff404581ca0112308c209076d109e188860d0d9a1dbc46b8a65112207d45b743b387220eca007c56b05f618342d0820113be2bf43648445001d0ede306856712ea16642f683b711210fe63088890877b086c1a443518ace08142ce89390fa614f2169c4e309a22c82030c3b50ce61e243cb80e7000213fc24d80610f4a2ec426b8b190f161f9c23c87990c0a236c1a38a790f1e07243c987a305da159c45383f9084d01863c483b50ce61e5c000849b0722039c1a8878f00c20ed4000849b01ce1e3c46d8479096a18345e2812f0c5a067c3f2877b0df20ef4170878f0c1a0b4c3c9825304422ae21a8c78901ce18341da86730f2e000424d8391178e1e8c3178a4103921e4c23287e7127211ec25a86ef0de20f742a087c90ff21f3c323887f0b8a0d441208a10978f19cc535ca6b0f2d2f1602b804b08690fe62ce82050de21bcc37a87490d6a1a1c29e826d07f2178a5d9c023025d2ec607684e508f218141a246738ce60c845b68ba3068904f6215813c8117022c1364baf899a086a5cdc60904aa0da24b9c7950f1e25cc3c94b7190e60d2a454c7c90ff222a4467471f870a0e3438f879891df188426f8af709ce261420f45e9843623ba1a9c7f90f920ee41dd82ff037f05fc0df417d8f2e1e645b8897907720e3c047817c82ff05fc4cf85e906a52e3e3e486e317521ab45c3c3190c322ebc58d4aef8ff21f242e4824515dd168e27c81c8882b10542d1806505120aaa5b8c78f16e21e2242cc56f10b105f61dd817d0f31127e24f807e82fb06fc5c3861906261924421817c970f0eec1dc808f17652df63048b9a96a3125c5a84b758c122dd2597c329165d2db63048b6c90f708745d842d586560b52275c4b709d51fb6194887a8d17182434540e9873a03a2041c3970fd9003e041800e8f3b18243ce4b758ade2e1a5a4c2ed16911136198844c86cf18241b34b6d86562df243cc32910f1206e06c881a944f12745134b158ade2dd2435c32b10d5134e2698b1493e307544f847158a521c523c6c609171d10e61f8878c804f10e401348598a4a21625aec77f065209543048b5d165e04245b6477d8f4e0bd437887b5067e0ce4107877d0fd52f0e18b833897831e443c74bbf92de18fa5dec1af07811df63d185c50ef92eee1c88797176f0ca41c28790836b06d417f83be962f006c57b837b14060a3414a800b0386107c0388b168bab1dbc3bd87f90df2191c2ea83b8976b0bd4457819296b301c400549f78f2a1e4c3cc867116811d461dd8647034e06d452a44538b4e114a280c391044e1c72233c1a708cd089e37c86d707720eec17f82eb044d114e3ea81a70ea1109e10282ed071a159c2ce89390de21bcc37a86c50d6a1a1c4a882ad04da178c031842700861404229468986460e040a98005001202c44fb43fd8d120ff25a7c2fb0df21aec0918b4f007a23b23a8c0fd0722183459488510ea20bcc3b786610f921ab446783570636091a59dc6b304d11216386878707fa121447d481381fa00fc17689391676204c5ac86ef0b56165c12287c90dd6244c3d8422d845a23ba5d9c183037d26fe0d389be936f26ec4db4b938ede1dec3fc86f9172623ea5d7c36f03ca091a5d3c1c302ed1c76306876f0ef61fe437c864711f60ee41dd85c903060bfc0df44cd828a13340ba44dd807200fc38e44cd899a1374590cb210c46107a5c9c2e70776060c5da4b8b8b422cea5acc1b5007623aa5a7c2fb05ce) (ReplayFast.packedGroup 6 0x1e3c02b809b0f462cd444880370ae2214c3cb409b87ba15cc424861713cd01b6020803103ea1e240308795076a000424d88830402026c1ee8793011e20742db4041808201b40d1878f10b201843ca804100da068c3c78789076a000424d84d7021614a40e381d70f2e1e641c681df00621e4c3d4820d0dde1f2437187f91102266c08e41c783461e3c020878900c21e541da8001093601b426b810b0a5200c40fa8b63065e1e4c17a8ae50f2e1f3412085c303e60a5c2e6856f1421068e3c480610f2a0ed4000849b008201b426b810b03be00c410087930b6a2d8c21287990f160e3430c831313661bbc37187f9110e0dc44cd86470afa0a1c09a86a70d7d01b6020803103ea0ed43c480010f4a01b40d18799071a071c0d18799071a01b412f80610f2a1e940208789076a000424d84ff021614a40eb87970ade109c5c287f911221f544cd8b8f0e39075e01881f5076a093430482d4834701b43d28041006207d41da878900022eec0d181c78992135420f85270ade151c39981bb976a1e4a0d1c04100da2eec3d28789076a000424d810b176a05f648087928217023c3f3800a80db0ed432880610f2a1e943c4800109361e3c04d806d0f320e344d989750dde1e2c3fc81cd128e23ea036c789008201843ca83b50002126c3c7809b0fce023c005803104021e4c3d2801b0f1625d41c8806d0f2d026e03087950f4a0ed43c48001096a136448781bb0f1501b60308795006208043c980410f120ed4000849b011e1f9c00583ef00d9010601881f50f1201843ca83b50002126c3d18883041e08440ff878f0f26010426b87e7010a10943c58adb0f320e3404d8797044e1e1c4cd810b0f921b8c440811d970e040c4d3410b8d9a1bbc203409b87de182412a8aa702160474003804b12562b5c139807f05a21562042c5b90b62219420f404180c21e5401887a3041e1e4c441878f0f3e15943c483b5000213fc3d28b3511221dbc3ba87f90e121d2c01b879716ba1e641c68040806f14043bd403180c21e54018825f006e1e5c1c883b50f12000427f817d00c21e5401b87970722068c31787930f120ed4000808509ae126c3f3809b0116002c4808030834700c404281a3035f21643c941a380c21e5401b879705ea260a04dc79f0f4601843ca803104be00dc3cb8391076a1e2400084ff0aca026c0bec799112e2ee436686670ff21bcc4cd8b8f02f9026e042862100c21e54018825f006e1e5c1c883b50f12000426b84ff11ae1b3436986670f921efc379855f071e0eec1a98ba90d5a18fc2c6824703ce14da018c789010a00c404d8b8d0f45026e3c780370f2e01841d98794806300dc1da80610f1e1e5c3ca87890002126c3cf839105f615ac4a486ef0de21bcc3e487b50d6a280419f803104d900de04280370136060e3c48057076a000426b849b0fce022c0d18183059e29243ce41a3838e2a520c1c789076a000426b849b0fce022c005824d13de18243058add15962cbc23187e508ae2a9204dc03707de2b8c04280370f120ed4000849b07de135c3f3809b0c120954553810b023a001c02580e500562b5c09786050ac21f9416e8790823b002c3ce852d07620b742b0409b8f1200dc1da8001010a135c24d832901360b141d783ad0fca127a04dc3290f3e1e8c2b28085006e04743c483b50002126c1f784d70fce0394005824d0efe1e4c2ce82f50c1214b43058b270ac22b2c231811b0b8a13f44c385150bca110c51640378f120ed4000808509ae126c01b809b0f5617f4095c463177d026e04d8037069a1e3c3d1856705f601843ca8789076a000404284d709361f9c045800b03be252437886f30f6a1ad419f833714ba2d1c136409b810a0e1401b83b50f12000426b849b0fce1e74045c0e516f500de04d878900c21e541da8001010a135c24d87e70116023c00581df0f3e1e3c17d856b12921bbc37886f30ff21ed435a833704ce09b418b88850fd60b3401b803d09ee197204dc3b50f12000404284d70116126c3f3808f00160e14435408f87ce2902045c08501161e8c3cf878f0ad201843ca83b50f12000427f848081170ed43c48001070a0e343cc832909ae126c3f386090f3a0d84072825b08fe1f945d9408580c21e541da8789000213fc3d2860d010a1e5c1c8831111ae1b4436686670f6a1f243fc86f30eea023c2af8647077622440d781a314e6130c16689ca810b1e24045808500ae1e9430680610f2a0ed4000849b030609441ee85730826115c04d8799062604ac448862d0b1a12d457987aa8137026c1d7872e8307021404580610f2a1e943d1811d03ae060c08e878900ae0ed4000849b075a1f943b985711565075e3d28085023a01843ca83fb03071e641898a6502571e24042808b00ae1e9430680610f2a0ed4000849b0ede1dec3fc86d70c8e0cf42e280bf02560424167411d870a0e345344085811601843ca87a5076a1e2400084ff0f1e04743c5838901c21e6446e881b07ba0f7c3d1800b010a273a08ec0610f1e022c3d2860d0f2a1e241da80010936055c091877b0f0e22443168a730b1a10ac25a811d0f4625d41ee87ab070a0e343f3847f0c0218142fb85fd0f3203942a5800b03d607b41c18368823b291c4f086670de60b9c08e8a5b101e23ec0c183ba823b0be45de408b80c21e541da8789000213fc04588c514f2)) (q (ReplayFast.packedGroup 6 0x26fc1d086cd0cce1b8c3fc8775110e23ec323884d112215f4215891283770c84585415f800212541c6803f0c1a06ac46088b30dde1bc437980f70dc61fe43e7869711f6191c4f9811909e61834448890f085615e40af871906e60dc40f4866282c70e3430682ed13021bbc37886f30ff21b143e786970d6a25ac47d864709e617140c881631122243c307842b0989003e3c787a50f3e003c0fb879512ea1e2c1948001007e12540eb87a109b206ec3c9801b15c20a9c0cf81c311660eb430489ae854f006c0bd84cd16b106ee49c88e1147e2eac3788315062e13cc06587cf0cc606ec44841f78f3e000424a833306d600fc07981f70f2627dc5a081ab017e24441dd41f78f3e000424a83ef007e1e9430682ed12721bbc37886f30ff21b143e786970d6a23ec32384f30b8a06440b181d196961e2a0b1c2ed035627cc475811901ee198c0dd86330986058c38c857d055506ee2d585970e3106460fb89bb04ca158c387400f8f4a1e3c0dd879500020fe43bd890f096a04440798393072a0e14194879f007e125416e878b001e1e4c00d838315c20f8c039847d02f205ec47885f7016e07440c8400f80021e943ca879f0f1e00fc24a82dd001d06ee07983850f3e0004166879305da06ec3d081b9092e2a1c37b873d15aa1e7a0ddc0f3070a0b343c98329054e06ec3c542cd968203bc06d891700161c543e98924854f1364076868315ee07242268abd1406188c5c141bb85da1e7c0008495007e1e940d588eb078203dc37886f30d8a1f3c34b86b5023227cc448890f0c1e29cc2d581630e32198c0fb826503ca0a9a079c7a5000203cc3d081bb04a21e5a0ddc7a503761e641c6800101e6075c3d041bb837603cc3d087a503ae00020ddcbb70375047608e838283771e3c00087a50f4603cc3d082cd0f3d047600d84e300e60f9429c40f38f461e9400084ff01e61e641c6811d0f2e060e18c88cf071a183436d87c90dba1b943e786ef0f060dc45238891121e25fc47d84a916d504763d280f30f320e343d1879f0002047417c8794823b1e8c0798799023a1e941c6800102220ed40c181ba849b0c840e341838f3e060c1708846838f1fec5b44183864208841a380ef01b6002c468824d0bea09cc0f9805b051601ec1d88965108904763cf87a509fe03cc3cc878f023a1e8c0e38a6a823b1e8c2b48001071a18343ca8883027a0c4c08e8425112e060c4d282e707722dfc36689d70b261b8c29085d906dd071e0798799071a1e8c3d2800112961e4c3cf832103da071c00041ed833e06ac3c5868309b203b410d817b08ca14020e3c495007e0e3430683bb11661bbc37887f90f9e23ec523890f094a120c342848481e713fc3d28001038e03cc3cb81ed03461e520f6c0010f2e097c3d287a3064607b424f8b350fa907b6229800081e7071c3d1800103da1e543d2879f01e60be617c821103fe0d4a171c851041e2ca43b782e307121fe453f43838652245c57b841e84270e0c16a40f38002097c24a832902220e141db8793173603cc05b82130f16136448b8af706f2107c1468073174d084e0d580c902261a3c3da8213067d14e600580d915a10ede1c9839510a2083c3bd83890df21b5c1e08a63137d07b65db83290f4a1834000811107de27fc3c985a710a21dbc3ba87f90e96191c2e2860904aa259c561855a83cf1ed41d041c78f3e00043c7803f09fe1e8c3d2849503ce1e5c1c880fd03461e54000894b0f26071c459878b0ce2067c5d7834a83cf1e7c3d287a303ce1e5444183b683cf0ca400081e703da1e2c0fa86828a03009c23e4485892a00fc2b483bb11661be407b8acd0909127e3c9819f03561e2c3388baf0d0504f6212813c89031894303445b8c4a2e0a035c82700d5109e19487b6884b06ac064897a827b0c4c1c6860d0dde1bc437187f90f6a1f3c1b888fb0fb2224442681870952030c09e440785ea2e2a1fcc6f90dae271c4b883a194c61a9c06183a085bb06ac0648a6711d2046410382dc876706ac0648aea875f03ac0bd42d1870a0e341688798871f0e541c98a6087132144179877b0cc21b5c531421383fe08441078212870707fc108820f035603241dd86f104271ed43e783391122291c539831704250d4e306859906a622443b7877b0ff21b5c32386490b9213dc530435b872627ac4b8875911cd0d4e17f844f14890be62cc856511221da45bf42dd8d2e1d64379887c85a3250c16841239646048c17c877b14e6296a16ac1ab019221541dd42d180360b12167c02b156d0b3627781b9092a15a42cc82fb08962582162c4d9101600ac06c800a84a313bc5a2424b872203f4511422781da236c53b41ed8b320fe450541e78b321f443f841c78356183445988eb022e0be434787cf038e18aa0ebc4ef1369071e5238a730b4a296a0d1c3910ec9060e2f78b7f0da2164c25384c4823b15a41e885a50a7101b6076834a80c303f43e488a911260d5a020c4c9172100de01383e9086e0af2018c0d51425000601881f50f1201843ca83b50002126c020803709ae1f9c045800b00da1e3c02b809b0f46083c0c187930f2e04743cc85710366092c17087e5114e1bbc37887c90f6a220443387bc823b0ed4000849b09ae022c3f38901001501b63ca888304020f7443d8792806f010401881f50f1201843ca83b50002126c27f87a500da) (q (ReplayFast.packedGroup 6 0x9343c741e98f4a071c3c981e705f622bc54241e7800612641c2838d0f32245c02081e7124a17f4312813a83cf0b3c2328ba30bd1071e3d281c7080e1e5a0e3c7a510a21dec37c8003093200040e3894b07761e3c0d582270f15071e19087a510a21dec37c860d00020e145e082ed160a0f0402e819f03561e2c07684d902f502f605e81c907c2002a0ddc385071a0e0c3cc408787260e540dc8086832303f42498190834f0c441c8860d0b3223343ea876f0ef617540d387c90df21b5c5bf854d0f7906d622189a8832313bc0f6416b950e20bc154413b88ee048e1ec841e81ef159c07b41138c0214b416740f78dde1bcc37a87c90ff222a457786b50d0e233c2e3820b0636221418e865b09e613dc33087130b361122043ca3d019202b43bd821103fe1be436b86a314c22a1c043816a815b28f4064891c810b265c3cc4067862618342cc88cd0ede175437187f900ce2dfa01ac891148e00d2033c8870c8e07fc4dc40618c1a23343bd86d70df206ac10983c114620e5417f8a8e806b1694091401394ae1fc453986f103ce1c4a007c619026613c4442837080071e7c007800100c2004c3cc80670f2a265c3d08003006a1e4c26b878b0b6a2d9426989851346107c5c181f700e614442204035819206ac1898619071a125416a88c10dde1bcc37187f90d2e0dbc32380350232044c16581e3007627aa001c00300261e641c6806107de00043d386ef03762b8c3cb400380261e640338795062618641c683ef0f3e00043c7803f13020bb41008bab16921bbc37980c3019617143e486e30d6a0644467836f04ca000c140824880cf004c3cc8061001e189c1da80670f4222f43c58b6101da28da033c00f00c2135c03387930b6a08bc4d1882310ea11cc0fb406780c2004c3cc838d07de1e7c00082f507721bbc37986b500ce1e2c07680850376071a042c78f14860d2a033c2f500261e640008067126a071c3c7406780261e641c68619000206ac1dd86ef0ff2191c2e286f30d6a1a5c3cf849507de00fc17689f3032222cc1c380f700061abc4cd856b136d004e3cf8001092a003c31383b50c42004c3d081b909de2e9425a8b5f16c214143a086f9135600040dc84ef0a0a1d0435186f9070a0e443cb8329122e0df43c9813102ce0f0406482ed0f2a08843c74013801e188403080670f2a135c5b1863d0c7e1e4c4b78463002602143d3878b0dde1bc43b187f90f6a13a4286888512060342009c00f00c2135c5b1879300ce1e543cf8001070a0e443cb832911de004c3c540858f2a000406481ab0f2601841f7897307761bbc0dd877d0f2d004e06481ab092a0bd459183c1002607f437b835b0076113c02f867c80cf003c310806109ae2d8c31f896f09f2072441040618002019c3d081b9132a019c3d084ef00021e7c24a8061059a1e82030c001001e18840308111070a0e443cb832904d5019e3d181e90f2a00043cf800f0c4e13fc0428799071a1864189816500ce1bbc37886e30ff21ed41b7899b0c8e1f6444b85c70186032c0ff893e80cf059421283130c320e3424a81b5134a0ee4175867b0cca19d437d82dd042207fc53089eb0cb2019c36686d50cce030c23080ad02761bac3fc8695022a1d842458751098e14cc29a83f708590b762b28619071a225c36686d30ff21efc32386490b1e1744279871907a214f20b2c38d041e2aa43d3408583d21e54000800f0c42135c31e863f02ca1e5c1c883110766233c3c587c90dde1e9c3c980850036144c57082a682cb1e7c3d1800f00c207a43ca85650c42135c31f858d0c7a00041f7832911120b741738793010a16c42dc88710a261444286841f0dda053c0a88131029201fc3c58309035603241dd86f10d3e0594480800b00ba011a173c20f0f4e182437882551312158216ec329001e0184310800102220e14135c37d016e2e6a0f4c0610f3e000424a81e90f4208862778001049a1e5c1c880fd03db200c4678725144907a600784d703d21e641c68061000209343cb8319119e1f2437788c10f521e2c1108b6501da29bc341851313b62b6439541c7838e0c843cb41e980c20c8c0e3406180c21e8427780010f1e2d443cf406180c21e6430c838d001e135c3d1879f0f1e15a4000803f07de15d417d81e90f2a09ac49c88c1077e1e4c3c5819f03da03b40bd80270e5509ae37786f30ff21ad4323889304d5018600784d70f461e7c3c78569000212543108061110618fc2c682fb14161ac435986b50dd61d243ab853d03f6163c2ee85e307a60f441f985c9089e27ac27a4061801e188426b87a30f3e1e3c2b48001007e0fbc191863f111215d417d855b048209ac16e86b10f2e0e4403042dd8c121e342ab8ba30c020d2c23e874316b50b362258678855716141c041f78bfa187430f887e83d308242b489770347082444b416381922322079c2f5041e2c8a007c00f0f2e0e4400087a501e61e7c1f780fd14461e840d1879502c608a4203879303761bbc1dd819f03561e2c26c80ed0d0627444ed41bb8ade01820b1c0010f4a1e5c1c880fd1446068c3ca84950f1e00fc45981ab0f16058c3c9822f00d9058e24a839112721bbc03085631025003e0798ae5001d057e10681fd071d003e3d2800f0f320e343cf80010f1e00fc079860d07de12540b1879302be1e2c0dd8795027a0c4c4bc89c705ce) (ReplayFast.packedGroup 6 0x1eaa020c00100561e5c1c880130082135c030404180561e5c1c88001008201860c887a0808300ac3cb83910002004c0018499009218fc020879500c21e4c2d885b9083e034405f894e80c3083c31740418026000c024863f093201043c985b10b72107c2318833059d0106001849900561e5c1c8800105ea229c37787c9022603f445480f700820d5c2e2878f0f1609042ac85f714ed010600081ab00561e5c17a88a70de21b1437787f90f920e4407e83871152233c07b83570b8e172418d8885048e13cc35586bd082a1c2a015c0130006000408883b500560104035879300c213844d8882880d700040888003002600ac02087a10372189c152806b0f2a01842678b5f16c225bc064889d12e501ae00081110006004c01580410f4206e4126878f05da0f0437b873d00d601861da80010222000c009802b00821e845d28621010901061ee84d7093201043d5847f0c0a17dc232846312de152c014800b005f07ac4b3402b80561e2c01787a1002600041da8185010900be009862700562d843c580030932012401787950c7e021c3c982d100c21fd42d88799083e186418980d1017e1f6436686e30ff20dc4324813109d21bb2043c01300060124313802b16c21e8c3c5802f0f2a18fc2c680010932044417a820f02ca18243cc8879010e067c04b846508c6043427e87ed08ae2cca04bc60b0589021e1e088570de202fc3da874911ba0cdc1e785ed0a7500be001801300921264313802b16c21e2c19080ed14ee1a0c31f88dd10c217dc23283d907be0ef400585bf03d615fc16c89cc80571e8c00081ab005600bc3ca80c912f61e64009862100020ed432980f30c7501ae25a806789261fca017c013076a194c01780358f2624dc2708b5f13622b9a017c7a1006a0d3400183f1000216741268b730f1e1bbc37886f30dea08142b387f90d8a1d2435a868712a205ac156853d04ce080c4c685dd0596079403289550582266432a8101144500ae00180130092126426b80010356055c3d18111005e1e5406480f312f61e4c3cc832915b621c45b285b10b72107c23180d1029e00ac078807f096602c422b850f06fa0e041c282b1055e0b54050888300aa1e3a017c02f006b0bec17a878f13fa1e4a017c3210006004c024849909ae00bc3c9863f0b6216e420f8463059e1824479402f800206ac3d1802f077e1bc436280030026012424c84d700ce00d43cc40678f4616741528157049a1e3c102835105520f3c13f847708c61a2201ac001035600bc1df86ef0ff20c8400180130092126426b84ff0c32266c32386490c121714089860708ca13dc01a89cd17462dec00540498932135c2fe8899136100d62ce81ab07761bd434385630ae2178c3c7820506a21f1421184dc805f0c840098001070a0e340f3871f0f321e4c3c7862105ea167410287f106f61bc413f86c50551004e00080130f42025c3d2800100261e840eb804900d6000c01783dd0f4a000400987a1037218341c2838d0f3200d43c5811d0f26019c3c78573092613bc40084b50f56057c23f406b8f2a1e94017800100261e840dc860d0006123c27781d7030620043c584b500d61e3c1fc87410ef61e1c28485cf112101ae1ee8573157e01ac10c8ae115a6002a035c3dd08d6212423e852915c1019e00087a500261e843ca818303ae06e45d6820100d501263d280130f4200040d381d6806b004c3d087a503060002017c00100261e843d287a303ae00bc00087a5006a1e540e3879300261e841288797070a0e340438799023a1e2a017c0010f4a00d43ca81c70f26004c3d082510f2e06e4306800302220ed424784ef03ae2a844cb8801072a0e4c3c58799096a006c0dd832915c2019c1ec8073001605e40bd800d02860774040804915ea25c4017877b0eb207d452840358002004c3d080970f4a004c3d0800103ae06fc3c980350f4a000400987a1070a0e343cc811d032506fe3d280130f4221443b787f90e2e069e00087a500261e841c68799084e064e3c5818389262a8201ac0130f42000401a809784961e5a01ac48f00261e843d28aa10f1603b419080350f261a0c10d806780261e843d28aa10f1613bc00081b90c1a04441da8801132e12d404b8798806b123c00987a10f4a2a843c588510ede1fe4213896b0f31004e00981830f29004e001803500820f7424c80010026019c3c985b7046208740fa800b05aa1194162878a80cf004c5da87a48027000c01a804107ba126403380130f261e3c11285b6830700d40018499027b22b434c80db0391010624c86010a4e01043d5401380061264033879305a21e2c3d2800107f21dec448890f0856004a033c003006a0f7424c800100ce1dec37c86d707f21e3c2b9813d0f16136446e87ab02bf2b84300883e827b00040d580c907820cfc179815e80cf064c3d240358f4a00043d181830f2a00d40d38796806b00043d187a503061e540e387930006126401a81bf04261e2c0308799000204f41dc83bb038e0bac23386bd00cd06fe3d187a5030606fa030c4d9023a006c1d68ae103860a9a01ac0010f461e940c18795038e1e4c0018499070a0e343cc811d0f1600d400080610f1500d63ca87a30002220c1fc877b0069071e1db82e283071e8c0f487970722071c3c984ff0f4a00040f681830f3107b619187fb04360d0a0f4c7a303d2))))) (q (q (q (ReplayFast.packedGroup 6 0x127409740918122140a21ac9e3147110b610380cb1079052e1988309029601fa137cb97025d05c60b8819281a7034c084826e85b70e8431c40fb890e123422f80fb14a908ae5ba81090455089e1d3837a81131fe4371860d0b3a0814178856713be0b6c582838b03f6084c29e89e50bda17ac044899b002e060452a8069044e10ac25d8643095510ae09a81370f7510a61f78556884b106420e85ba802b184c2ce820f0e2229143648015088a113c03440a9882e1eec29180a88847118c1de87aa882b032421044078642182430343d787ae1bfc389436380021e6a11ac005001208d20fbc36302121e7208fc61f0c3a17ec5c1811f1532152a08fc61d0c3e2e0c2fe81f71362138423e811f02c7087c55a411f82c61e54000811f0f3507de30f861d0bfa00a420f84e108f9058e30e861f170617ec2b78406823f07dc30e861f170610542128163023d07de30e861f170617ec211878b0c3a187c5c185fd16be11f407081f7082a109405f81f50f1e1e24570887b0f260bc435b833e83ef1e2c30e861f170617f45af847d0bf607dc211c96f0a9507de10c8ae0823f108c3c486210f32187430f8b830bfa17ec5af896f03ee11f42a5811f017e00c40fa8aab067e1e5c213c6cd0ff22aea0b1c42302c61e3a211c61d0c3e0e841cd841f0b6619020b1c61d0c3e2e0c2fd81ad0846152c0fa8162884b15b43cf44238c3e25ba210c2f104021adc5a144158c3e18742fd840795321512200c73d0a1504a60ec812887fb0e6409e43fb8ada149443b413b82760abe1d0863c830f184c15741858c3206120c0c619030d05fe0c0817e859f1064167428383960a0a01dc497007504ee1cc813a8117127404543f989fe193a1fbc4ff09410fce27f845887cb13fc27d43e18a2a1e821edc5190f410f2628b87a08783146c3d041db83b61e821dfc4cb0f410ef626487a083b307643d043bb8a221e821dcc4570f410ede26a87a08767136c3d043b188aa1e821d7c4d90f4107360e687a0875b137c3d043a589361e821d0c4d70f41074e0e987a0873719343d0439989321e821cac5ad10ed0e4e2d983da827717f430e861f02750e4624980fd09190e3e18783130c0e18943cc438d8aae25742bf885c87131024200847a870f0f7424e881c845b03bc11642dd8f9e0b721c1c73f05710dd61f583fc844b089412842c787460fea079c145058d02961898613109a03cc368876f0f921b8c3fc80a486e709640f9436b83aa1652137c321108227c45cb890704de04921adc57100ae2df21a9c20105e2254c35987b50f9e1bf43f04351914a0cda1a1c66d0edd0cce292860682772d7c09d431f8092089a18dc6050bee11a4237831b025e0144483885e863717dc3028b9703aa0ea442f409b893a026a186c52d06190c5e58d8881048e03d44d3430d8c120cac3034309874e0df20f3c2f103cd0bfe12c89cd12120d82078c02901e10bee1668249038a212a0a9c0090522006c0a9408d89de13fc0c880fd073a0e7c2468489011a0fb422e83f1094211da17cc60906d10bd63958a53034d0bce5cb888b074e1db2176c24f0ab50bae278899f0a090ba60648a0c85cf03243de40038c1a000a0dbc161022d02360db808c816302c40cb42e384920f2418683a685bb29cc52b8b570f6a2a3438942d98c32029216ac33703c318640f042d387460ca41bd42d188a20bf42f141a58a16278c45d4165889613b44ea84ef097e14240d881a514aa05942f04121972e048442042cf82922c720b6c16d03250b361e683c906160e9a165c4c113a906e60dc8336858f0b4c0ba415f87462d52009c31306e9000e0af80030196004a0b1c497007e058a162c61910210b060d68a7a857b0f341e483ab1075003e1cd800e855f0dc43f4862a855701c41d742a7930a0f9c14dc721083d0a0e070817a84f31ccc4de414f8f9e1d24102814e842f0c9410b868284d7138c1ec8aac84cf030c5e1426580ae15c413c42518a4a22e20cbc4b1032d092e10082f1067a20b41564249879a0f1c0ea83a6844f18641b88887026604d449941c3886a11ec00281c283c3061400c888706e2191c2be81e3014e24fa052c18500320e5c4408b1b110e191c05281e11281026e04d857311562a7a0f5c23703d61562110c3d705121b0c38042138b520ab4214853c8417201c32085fd0c3e1874101c743083d07a630c89c883cf08041334169862205a201dc03b036e045a0f2c0c9156106e633381b883bb0e140c841d78c46116a0e3c44b13bd070e0118af8837f0bf4174880e8377168431941b98eea28f20c3c39b06e2061c32441ab86261f7a0d3c3a71245064e544828d0749062614d837a830b0e641b782cb0c8d060e19e874b0bda2d9a0b5c419142d021e178808682cb191432582c7145d057e3078a70829f169c402412b83d607bc1b0411d83121c9a054c0a90ec1044e12a87910c061572086c5af101104065738b1e81ef02fc52c40f3909a1f6c3ec40a188761702001c7590672030c00140978fae01bc03f40878ace08141334085883e1084407406b8e661e4a030c57f0b120af2024c31f0505010631182aa8057188c5764013841a0cfa001c65b0eb207f419b4001800601043d180130002133c5af896f0a4e15b443b4001800601043d18013000201243d0400180561e5c1c881910001012624c80490256) (ReplayFast.packedGroup 6 0x1e4c00e8099823e1fbc27384e50f2a25bc076844908c61c844ed8a050d05020e24b8788803b007421c844b0f2a013c3c487a305e208142ce8a14803b13943ca8217050900163cd827309ca0fc406180050fde17f408f888f08fa009c00e400587e206742728635013200144c282a7163a05545c1853f0a86118c16781470016057c14183ef00ee01f415085cd02261e64387879709de020a089c113065604541ae892882bf13941f88099000a26140aa8b8307ee03420aac4e5130a0a6a04cc4e5086e10fc23f801d85060fda002c3f102d613942df800508fa11fc23283f70506072c0ba801d00ee01ec04c809502aa057c396401d839605d40b582f5003a22dc092400587e2067431a84e5004e0fa40bd8179050600140e08a8902aa2bfc1fb8a06833b139410540c381b203ac00582730f26030c15184e50f461e6408f84e7130a0cbc20f84630ec62bdc0ce83e4854703ac07080bf0f461e24151811f08961fbc2c682b9001a0af64a6879685730804178898f067d0a8e2b183f10f4615ac3c7824f04322a8a061c1df01c2030c3cc856503561b4c34387bf0d9a1fe437187c90b3a0a8c1e983130f12061422585e305e2003418b87968187077c07080bf0c421fbc2c6844b0aca0ae436686d50da61bac34a87bf0d0e0a8c2f185db07a20f4c17b82e50f12125c06142b9841e0cec41e85ed0a6e1d2c3ab85e305e20abe00687968547083c29e427384e61e6a142c0ed08fa1cac2328ac70d0509ee22785e284e70e6c0e980fb08c217f430e861f083e139432084330e8610fc1ed80d9032e05da0c4c623065e0622138c45505c509be12988f484d30e6c1d0861d0c7903e64f980f882770e6c09d425581ce014c137424d8a4a22b443b81f50b1a0d42115c399084503de46a80f71515085e076821706962514016420388fa1d0c5ad834883d70abc32085fd0c3a1fdc23b401985b2225a008c011003209a20c7c31d167904ce08f863c8253047c199411b8aea10a208ac32b1701044e272828301c22d5404c82a700ed03ee1cd82ae8187171c48980fb07ea27ac08a40bb88ce11fa044c8d50daa1a540f24085899e228a040ca850ede1dec3ba86cb0e960222030c3a50251015618c831e809f1e3c3fd883710e62e8c1a5401587ee11da006c3630f1e04cc02a800d0f3e2b9400a804f0c120954030857f0b021562030c5bd16be16fc21b806106ca2af4406406193de1cac0148b08809f182412a883b060a2b2c301892d0ab1003602a8793058e1e6430482550ae201844fd879102261e54301830f0c0a27bc5608559001a013c5268a4b05c21714040868b0f4502063c4820f07d60e240c78413096a123c1cc808116c2032419e861914690206107859d0c262bec31980c90ef6177c27586cb08a2111c32b40618756241c41d88fe802b1e3c099860904aa021400a832112ce277200ac0550f260fc457282c70f1201843d287990f2a1e8c10783130b3a0052030c7a30f2a083c04087910bfe18fc3d18795041e0b1c3cc831300c102163c7813307e22b9402a8793058e182412a878903ea02144fd87910e620c3c302832d13de00b4014847d00c31e643d1859d00c21e9400ac0151505018625a862701760e845b086d5035a100200ac7f90dc61e643ca87a30aca16743d2806113222b240c2818105ee032400a408583ea1e3c09983f115ca01543c98789049a02061638799120e02041c287a30aca16743ca831300c202ec04286cc817706ac3ca40858c321b8c3fc836f06e206140c086470c9209fc14281310b8a13a425486ed010a187404bc52b0b1501863d187950f320c4c3d2822b11220d64290876f0196030c37187f90cb606140c0866080ab09541838061120e1e444f7822304e600741618061120e1e444f7830704aa088c139801d003e0154206856f0c0a025c21282b90b0a080a04bc79113de0c1c12a822304e6007c3908b2a80c30b1c12a8609125627bc1b0838506ca01ec03e80550ade15c42b183070f1223440058967017601841398097113e156204bc1f50f321e7c24a86190a3a17ec29582a303d608ac08d80970c7e13bc3c584b5058108ae3d187a5166a14dc3a687b883d710f41f4841f0e4216ea030c07d060e09c404a80610ab214ac15182b880c301842e64055860e182412a8ac104f60d8448383a900aa0fbc2ae8a4f0ab504ce3c7804706c5048609b8133101d046e1cd863907660efc20f404784aa0d9c023827300960144069c9ef0b29011e1b3804700a209c45608594808f011c0698ac6808f046c0ea807d045607d43048121008e085429681eb0b9a15fc2c3831b057a08ac16383f9074a04bc05f83598f2a1e643d28b350e210c6e3048a2b063618fa023c255024218241b281090236075403e836706b600b40058029004a011c09783590b9a106c1f983a486b3075409782550c120d6c2ac835907e60eec15e43598c0210c423e412186560cb408d81d502420d645cf81248243046c0ea83670789046e1b38595120e1814196832b174200b41e2811b024211ea04ec47f085e0274097446788ca0f7c00544618c420aba22dc3a507421f9a22cc81f1235115e3538660837b11840818488812302440de850488ab0c145cb44538a4a15bc45582ed0015113624e87aa889303bc1534091812214121a7c241069e287c2ad444580ae)) (q (ReplayFast.packedGroup 6 0x118c05e86070f2a0c3c126401d811a0eec00085630ace1e8c1ee8525115a0fec08f8395052e25bc5af801d08c61c842268607016702cc1a080f0811b0eec2b1808d053d028626084ef092603f403381910fc6031c060839f0e6a1d043e4866b0225006e3c587970f2a220c14280f300361e62046c609115a0fec0fa858d011a0ff4115896f07661e92046c3fb115a0f7430487970bee17d405087a5072a0a5c4b78b5f0e42113405f8789129a02343cc8b43054a1e52050c3fb115a0f7430487970bee17e431383d9031e078c10f8789174625340c8847d0f320e1449180a087b316340fa83b2877f13bc249869a877715ac3cf40f384e61e2c14280f30f310ece3cb8795114a235a1b7c7110f29095624e825486430ca424042eb89a21e2a16dc96f05b50116304804700462e5c0ea825b0b2a180c302855d113615d2011c0e5008a04bc2ca80230f95006618880190fb10a1e1b78371050e04dc175428187de0bb2090c36f06e20a0409042178402085a180c20113a5088e111830081db03b43c54255864209542ca427987ba08ac13c42eb882e1b020bfc11d02fe28e20e6c40504e902be0e6878a81230bac048405180a202bc4f643af8d9a1b5436987f907571cf434381648173237c1c08379033202e21d4c9d5102e2aea1c6c2c307990e2625a84c108fe0386070878a82cf047c0b3409b87ba026c06a84650ffd0e1e1d7878a867317bc2f3888d067102c605883da85170c4c309821684af095c145892887070bc41008b9c83a7074c3c541a383461e621bec39b05b50dee4de8291065e075c113828d0575063e1ee849d01ce213c0c7425580fa09521bbc28d078902d6292811f12be21bc20380b50391053e4a9814f0d650cee3da87490f9e0cec5458b770c51046624b869102310dae354837c864f1664466874d16cd0bd617a832906d509e610e827881df03bc1ab8603062d036e19380db062d0226064808886cf1ca439186d70f9e000a1b0c52f0526162a1aec50b13c62a5a033c1ad00ce278c55840bb817611e21a8c437087611da0cac3510329006e00d879281e703cc3c942a5854a168a0f5c2a503d500161528004803b0a9400e435b8f5a1e4a1abcb990f250bee17d879281c7038c3c9422d845a1e4a0a9c1530f250bce1798792846b0a9411a4225844a1e4a1aacb150f2506ce0d98792859b0b343c940a1854a02821a8c2a50f8d0cce596879284e309c43c9410182021e4a180c3010f250c765958792821b04343c941ed83da1e4a015c02b0f2500de01b87928437086c3c9431b94521e4a18bc8c30f250c2e492879286131c543c943078ece1e4a181c76d0f250bde425879285eb1dac3c942ef922e1e4a172c86d0f250b8e42d8792847b0a9411e406f80de1e4a147c28f0f250ac6158879285170a2c3c942b5856a1e4a159c2b30f250b661818792852b0a543c9429385261e4a167c2a50b810ade15b8792859316c43c942c7854a16fa038c0710f250a46148879285870c1c3c94239854a08e203bc2a500ed0a76152829c857f0afc3c9407380e61e4a11bc2a5046d0aee15d8792852f16d43c9422384461e4a10ac2150f2508c61188792851b0c2c3c941139602044a138c52f123d09261468792842318841978297044d07fe1388248831707fc108893e823b062c08e410f8c2a197a03dc8df021e01ec18440af825a02bc09742c18c02289c1c3427984f21e4a0c7c0e703922362008c011031e033a15cc32516050aae39e8376854f0bc450d42338b3a2452117c907078d078e1178792832708cc2b688b482e30e643d5416d90661e4a0b3c9a30f25004e03c880f0d8212e409b861b02ce1a7435086e30cce004c19f81e3050d00b62f182c90bb5006e00d8171039e2a240c9816d051a05140b78383005a1cac23e85fd044d0a8e4a68ac4854309cc142429f8ace1e8a079c01b15c20aac079800a850b225c05284b701550a0e3068319072e220459b837084e70c440dc40ab8cce1dd436686e30f920c443068397109a1ee444084bd015509ae4a68798842f16844b440bd883202f410b8548843b08743c94217845e1702105c1c9069502f64ec80bc83e315ec44b41dd8832149424e83fb1092118c2e08ae9043a00c20d5c52d001506760f280c90d9d062612d807e82d712f44e2415f86320e5c443415592fa1e4a08ac5250719044e53e835706aa27a44d640c3870a0f1a04fc0c9013d012630c8371009210aa04cc6d70e92249a043c2f7112901b62fe861d0c3e048c23e401d800a01b43cd879f003a1e2409d84e5010e047c1ee88ad09ce26140aa841f15c2118c0f7830d0f2e25343cc8149053d021e3c987a3041e1e2409d84e5010e1e6404c86210fde106c1ec80c302260dec1be888903e2045405b80bf05f21e5c046883c822b0f6423f87430c0217dc205408d89261b3436a86eb0d2a1cf40464113865e2b8439540c3870a0e8c0c88796813304ec27289b10fde16fc2c282d30f2e07741bd81890132181457083df08f9021e24984ef0b3a083c189894d03561e5c36686d50da6003437187f90e7a19a43df8567030a060404381fb05de2d4a04cc6a906f501b627287950f6e01b44ed80ed159d007607084e5000a1e6c3cf8283093a09ac0458b8900ed00163cd8005003a02641f880e109ca0a0c013872b118e1e5200ec00504e6) (q (ReplayFast.packedGroup 6 0x4bc0ea859502ee034a02ac4ef062618643d1856705e208142ce80eb11fa092c37387570d8e1e0c36b806300ca017c007831f131a0aa44cd880f06da12e422f868080871e8c2b382f1040a1674482831100860b5415286d3019a031436386690706270432a40438f46167410282f101d61b1c1568063055225441c186e70ace2414188890b0f860a9436686d3048a090c3e486690f7e23b41c5805505121afc36086bd0cde196c03c8417135a010c07f8139034204740c640eb8cce060a06bc04f0f4a00043cd813b002e1e543d1820f055e06743c782af0f2a15c418887a3041e0034000879b0f12127402b826f017e03540728031067a08f412786cd107609943fc81c50f662aec096879911be06641bc4017802e1e8c06b80810f3218440e8879481af005c157804f01631e8c0b48794802f00043cd801703a61e941cd821701f218f404989b1076201a621f80b0802f00043cd801701da21bc3cb80d704be00841518788802f1e8c3ca820f00021e6c2ce8b6105b2097c1788567046e055c3e182d50eae1b1c3c18193031e0b444c682a9055a111c2e4827f00ba25543248385002e1e5c03480bd02f207040e780b700fe096c1af406981d603644f781ab06e6002a00bc7a306220e7c152801700d1055e24e80e102ae11fc1a0879685b31e54000879b0f461e3c157831105821f7c2b8828c85831e3c3c481cb06cd035e3c7883701ad0a3611a86cc809b013414641e989860f44510863080930c641cb815f009207a206bc0d7102a2dc2123c3cd078e073c1d3405580aa1e8a07acabb0f3101262be804880772ce407a824700762a420abc0e1039612740ab812f051b014c069427d8696086e3fd821a82df05bc1bc417381d6002a0a5c28d05ee0b640a1814b06b605ca10ac215006108e62b8827c81bf0b0c16040258f1228643cf40218396037c1a28b1906960c9411c8021004a049405e8173095e22da1b7c62706dd09be02b8571093a1114549883b04dd0dbe5b0863c80a3011c0ea805086cf0384222402b866200aa1aec3f713e90d6e038800a82ef181451340b1842e02f4058817686a31e3c3ca84150f3d076e0ed83a500a10d3e1278ba2836f03f41268495036d027e04f878881331ca404c872286830f3c18882a4867700fc1264339839e07041d382f7078d0a161c383a501c20a12195c42d1261095e1978256854f05241538177074e0c3e158837884db175c13640f9842e1902060c6bb0cd627044e180c101f108be0f78073017905560aa81c1039e0bdc1174075857e0aec012807485ff11b41f389ef0eb50b6e3d185650f3d037603880dd017909be1378b96830306140c08a60850b0b6c14242f381c2034419942038bfe17f410142db804e02f202ac39700aa0f5409042d58cce1d2c52f414d883e0534490401f87be107c208801f0e410a7612d829c8583072c1e6419b816e1bb40cd83e4854f01bc0bb42a584121f04545429f877a20c2145c2eb10610a16070838708fd095e148815302920e02126c49511ed08d63fc86eb01fa13bc24982350912171454d42358dd61f2407e84ef03220d3c4714233892e00fc1048567019206b445d88bf06ba1a3c34b84bf0e921ce42c78b131471087e41c853c805705140154157809a0374097407582ae01d20b9c1730f1505de0bb878a82f305e43c54217875a1e2a0e0c1c10f1501be037878a80e301c43c540dd81ba1e2a075c0eb0f15073e0e7878a8397072c3c5421189ca1e2a06cc0d90f15037e06f878a80e701cc3c541ef89c61e2a0a4c1490f15050e0a1878a828305043c5416f82de1e2a0a3c1470f1505160a2878a83d7082419d41e386560bfa0c5c20f031504ce09981ea83bb0b0c17941a7823e0b6a0cfc21d06f5064e2b38232831f159c15340978c46025a0bdc21d04ad054e197815282eb149c1ca416380fa084209ecba30e85026e160809a822b13841ad4113819a03143dd40f18ff21b8c18982d50fb102ce0f780310165025e14a8096800b0324002878a81c7118c1d283bd08f1031e005804d15f102f60bd878a813f038c415816d0015025604a8124811b1684583405982ea1e2a00ecaff0295000e000879b0776158c001839900b200741d883b9083e159c29587a3115a0fec09e806b072a07d43ca87a50516183406381a70f310166115829e8053027c3ca401d805200741dd80030732158c12f85670f460f7445683fb027a01ac20982350042002c02c89cd00fa24b2014c3bb00060e643cb85670f460fec09e8028803b00743cb80030776159c3d183fb031e08ac014c96f0f2a01ac3d283110601007600180010f3607641dd83990ac6008c4f785950772014c20983dd053d000e00e87a5011a0eec2b185670f460f7445683fb022a07d42c683eb000617f42c180bd0f1200a420c8625095a0b3c3cc847d03c602fc1b74029892613bc2c6806b083e1d0c05f802902c61e5419c8367090d02f61fd849d03ba0d4420f40038776159c3d18563011a0f7427783fb0b1a22b400e87a50c1a097c05e806b00061e240c7849d07121e5411a88910ede1dec3bc87f90dae1cf44c989050b8a174c3cb89cd0a0e002c018819f15bd000e45685250c1a031c303845d08ca0efc0e486cd0ede000c3ca40c78a4a0c3c063819313b5031e10b8794816707bc57080b2817b14941ee87a5083a) (ReplayFast.packedGroup 6 0xf3c152406d802e18240078087001a097c108863f0bf617f430e861f136201cc03c806d024600b423b844104b2103c204855c802f00640438017001e0af4057c2110f3219dc3108adb04ae0c7401682a702920f0c1878178810f1e9404387a3001e018c3ca8611001a021e3d280870f2d02ae034822f05d6107a043c0870f461664007804f0f2a00643c780af0f320e5c05287b9096e1dbc05580f0815f003c161801907f2091a043c7a5001e021c3ca809981da09f2048c1c1039e0bdc1d3807f049205bc15f40878f46082400c800f0f2e0a843cc83f906720b3201bc37110862aea00bc017010e1e2200bc017001e00641fc8154802f00dc00b40878422003c0e580e1017a021c013872108fa17f4199408781c2084424e806d05e500de3cb87890422003c04f879500321e8c0e580e1017a0374034822f0f3226c431f8abb0b1a0c7415882b7056a1e1c3c084630e4200dc36b87490582014e2b380f6802f005c3c4800f00321e3c1fc80de80370bac23e4017801e1e9400c8797013e1e543d1820905421e6400b848f09221e2400780190396006c07081ef05d61e7c20f862300aa0a541fc814b01720f2c0938053074d005e3d2800f0032027c3ca87a3062213bc3068567010e1664074844b0ee21ff425b84bd0b8e1c2c01e8017101e26b43c38785020a1b8435287b0807b1e8c2b3801905fa0b4401e875f0d7623b200dc019001e006a043c7a30ace003c04f8795062218342cc80e90f121e7c306800f013e1e5418883b500321e8c24e801b03d612d439b878101210206355867b00720bf44db40798aea046c1f7895a80d302f402c807300e205140a4841f00aa002a015c02b001501861618238803300641b14057835226844074019801e015c03180190f29015e3d18057001e166400c8795013e1e5c034806080ef1e641cb8319007e125407e892f119e1b6c36f86e50d2a0dc40ac811680d3003c00c81ed0f29018e437816d174501863cc831900bf0e5c1a187b880331e8c00c861100af003c02440558c46054a023c2f902820622021c2fd04f500a606a810900c100864478257008500663c7802100320d8c02b800f03b211640148030808702f402c8071028a002a010c36300320b6c1d2800f0f460764021802100aa2cd4157879f0f4a1e54188860d150a1dbc3ba86e30ff21d2c0238799072e057c4cd8187021e04d409b818b06b207a429b80cd0a3d011e00781d9008e0c0c0ed83a680ab0e6c1c640198002003c00c879b00931e941cd83a112ad00663cd804f003100b606c817280331e5400787a3150a1dbc3bd86d700320abc3c487bd05ce02fc1c381d3017a08bc02c806f0292050c1d3807f005a107a00cc7950f921fe4371800f0f3200641574043815e0a12017c14906d500a612782e48043011c09f80e70c0a070a007c7a3001e0b6c0108029040a0bc40408799005e1e5419188c70f3e053c3c4402f80421e8c3088029809e00a4010402d860a094c14c85cb05bd0086007879f00021e6c3d2802d00420e6c1d0804304d2118431e864102660b1c3cc85ff0bfa17cc101848f074a04f405f8789007e24bc3cb802f12bd010e000879b0f4a008402183a1073600b412f800f06a21e241d28132804301543ca80210ce61e5a010c0010f3601543ca87a3001e1e7c16d802d040a167422582f10bc61d543a4853d07a60f443a987f90dc6097c01280e700422c64024879880ab1e8c2ce800f0f3e112c16d802d05e2178c3aa87490ebe1b5c3a9825f0aea08145b389050a3a17942f587970c1213bc248869a805b1e94007879f05b600043cd87a30b3a1e3c157804f0f2a00b41078311008601543c480c9066e026436a86d30d2a1efc29e85370bd6125407e824d07ea122a02ac3a100021e6c1cd831103b20e940ff83c107921e64274804b067a02fc04e404b8d9a1fe416240438736074c07c836f08c226c42198068805b003c3cf82af05b61e8c2ce8795041e00b4021804b0a7a14dc2c783d107a61484277849100aa12e428f8113013206f202ac7a3041e16744ea82d50e71012e3cf82db0e8e1d3c3a587f90e7a1d5c2488164807721a440b89d4805b1e8c2258311041e167424b833705aa1f0c36686d50da61ce43ab87830f921a543df8087005a05fc29e8537155e0f4c290803b0cb1010e3d2821100021e6c006878f001e1e240e580e100b202f446f802713e2049423e804b0bfa2c4403b4017935a23ea007c01707e21e8c2ce800f0c1a23343bd87750eee1b2c3a58687008608141788567010207ec0c78b0505520e2c29e82130b92018c1104043809e003c014c0b1055d003e000879b001e00a43cb886f04aa2db45d1402980021e6c3d2800f02761e8c06b856705e2005c1f8859d00521e6419188c70f1213bc24980fd035a0644349839d073e19841f680c10e520e42014c0010f361e9409d8029129a1e22014c34d001e035c12f80e7032a12744638325018d003e3d280010f3604ec1f8801701ae1e5402187970f46159c17882050f4a00043cd859d001e1e6431082d304fe0aa436386c50e9603ac3aa81fb151603340628193088e1952007c2f10f461e541f880170086159c102859d062601543c480c90052242c16a824b0da61b9c3c1805f0f7e003c4cd81fb16a501561f8801700861e5c000879b093a013402a8065817e)))) (q (q (ReplayFast.packedGroup 6 0x1e7c00980bb01f2015c00583cf023a01fe3c4803f06220fe4041844b01220ffc3cc87050e1a0e5c15086e30ff21b5c0f087bc80b7027c05d80c500f2016c005406f828e050403782b304ba021c03f8af1078904761c381d300b202f40a3814100de021c17b807f051e0aea048c0910599019605d808f00ee021c032800b05d6051c06c805905160fdc0e940ef818a0a0454081b280b7036407780c5011e021c16180bb00f20bac0a380590382073c02d807f04a609da009c0130ce61e52004c2ff0011046e0d38008822f2c340044115941e0022089c19f0011036e06d80088137026c00440b5816a0022007c00f0e89043e13c8008821b05ec004410b84620022084c4030011041614b8008820306bc004406b80d6002207fc225001103e61ab800881ef087400440f582e20022078c167001103be1aa800881d704a400440e787f6002206ec11f0011035e115800881a3114c00440a9801e02a2066c1750011031e1c98008818b15bc00440c184a2002205dc525001102de42e80088163228400440af94120022050c56d0011027e4568008813b218c00440998db2002204bc1d70011023e08680088117042c0044089811e0022043cb8300110206184800880f725bc00440799156002203bc549001101d629f800880e70864004407187c60022036c5430011019e2a0800880cb0f9c00440638a8a0022030c5470011015e2a5800880a70f74004404784e200f62e685608073266c48787b914e6130c2c880570e160584040898b022d00ce0e98059017a02dc038806f120e28ec005832d008d0086231832080271e540098789003f039c004882b04150066004852506ae067c04b81d7169a1544303401783b20e94070838700b21f9c0108197013a0f82009c7a506c6004c3ca8009002e006400f88351745007e00483fd0f3e00fc3068797003e0bc4019895303ea0d24191807680671acc35c87cf0d2a06dc0dd401f80120ae406d8317001603bc58683bd00d500660508796802f00240768797002e0e1c0e98059026203f414187990646051450e40178f2e026408885a104d6002404c82f101da0ae40018323069207d40e4802508ca05141fd813d00820b3a009c009022214943ca878f0ade22ac11489db115a0d1c1a78aa2801f14c4004c7a3001e0d8c00480630f2a0034104825f002e0064009878905ea1e64189801f0f4a159c27780330f3e124401c833d007a1e1439e88f8807b0fbc2ba861906c6182400c800f132624f42e283850236156c301825b0b2a2e5c1bb4039803212441d780168067003c1b180630f2a1e8c17a879906260034104849d009a00cc3c386d700ca0cf2019c00f093a00cc18e8363009a209400c82f50f3218644c9893d0b8a0e143ce808b0046289c5af8b97051e2462019c61f08c603441868030803f003c1b1800900c61e543d1801700261e2417a8799062618640068209003228f43b7877b0eee1b8c3fc86d70d0e06144ce833d019a03142b383270b321484168865c802700243d1800f00c61e540068209002e006405687a504661e7c24984ef002600cc00f831c8027002400687a30ace006400780630f2a005c06481ad0412068c3cc86cd0daa1b4c18983350dc61fe439e87bf007206144ce87af0b1e004a019c00f06c60ca41d1862115b60bbc08a890c803f044400c8017001e018c3ca800d0f4608242b380c9035a128c30f84cf033618fc2c6801f03461e6436a86d306260cd439e87bf054a00cc3d7858f07ad007e00783630c3e133c31f858d08c60c3420e8419003218243d180630f2a00341048329064208fc1b2851d0e3615542a78b67003e06d43a7400980121e5a013c1ad034900260368795004e00643d180090346109c3cc400980c21e2401387a300da1e5403987a50ace0064104825f002e00243cf849100a61fe401e80bf11aa1b541d586d280a71b3446b403d8032124400780730f4a112c277862102021e8c2b382090ff200f44ea87370e76014c3a4868716be18dc2c780970b8a192c51985db0bc20e7c2cd81be80a71cdc3a487410dae003c3d18adb0b1a0c742318052807b1fe43e480190896003c31081150f46159c1048017096a12fc25c8adb0b1a0b2401e829b079e2a2c10f874f14aa1cf40bf40098c42003c1b1849d00ce00240b18291065e01ec5cb8b95044d019e24e8363001e00c406380bb0476041c5af82f7063501860368795004e005c00c80890f45009e0368795002e009c3cc83970c320c4400c878f00ce1e242778abb0f0e1e14374873d06e201843cf803b0922056c51c406186c6003c137821500c1019e00c826b004f0d8c007806d0f2a01cc00b80190f1e1e94161817d0c4204540338789006209bc1f980270e420c7420f8295017227c403a402786c6003c01383e904460772033c00f00da1e5403987a50c42045400c878f002e04440d680c9092613bc0f280fd00ce1a344b184b5046a11742b8835c80e71e8c00b80190c1a130451e876f0ef61de43fc86d70e7a1f7417387890f1e03d41b1800f058600640be803104de1e7c2488a6c80db003c3cb809f003201b43d2894d03221e641c2822d0c420c8c54e8b3f022a0c2c38d8295083d01b6007809f009e0064050801786c6003c043801700c600343d185670422255c3ca80af062601b42c6831d0c6a118c186802d0e42) (ReplayFast.packedGroup 6 0x61c38886c9014e057449d4015801a000c306800113be110c225879f00a61274050804d0825003e00080070c1202ec00783a50052076401189ef01a6002c03e810f04b203dc13883ef0079003e3d2800700021834304800f07f21dbc3bc81550ff21cf426089d50f3e028404f804d03c6042c412800a801f0fe451e8154800b118c5a6808104b203dc138841e8003003c304834d002a1e24157800106c6004405a879f0f2a006400284208033189c08280f10092005c25a8026802f0374108863e802b003c1a680130f4a0abc1b187890c1a005410080170032163404682f1017e0324364838703a6017405e4019869a0abc073879f0b420d4a00bc34d055e0804001860d0002005c2c688910ede1dec3bb87f90dae1aec34388b1066e099c19f83150196079c587837e802f0d34157800301ce071c3cf4015801e0d34157800300261e243d286090176006400a858d00d6118c06b8021071e1e7c3cc87b90ede1dec3bb86e30ff21b5c34388970086081c0fc8180802b1e24073879f092a1e24007834d055e039c3cf803f017603e44f787a500260d8c00c80030c1200540fa80f7169a002c00b8799112e07c436686d50da6199c25a87f90d2a19a43ba8039005a00ca00bc607069a0abc00180210746025c18383b708fa2af4016836905ba090459d40158f12003c1a682af01ce1e7c01f80bb01f227bc3d2801306c6006400180170f32005406482dd0fb21a3c35987810cce1dd401c40158176015c1e780f9070e00cc05f80d90fb200541ba86d480330d3415780030c1202ec00c858d00d600843cc87b90ede1dec3bb87f90dae1a1c4cd899d112e099c168845680330d3415780030c1a0d8c30480bb01ce03e43cf89ef092e00fc225801903ea03dc5a68607015a00b400d847d01320f3c3cc83ff1196225a00dc4b5095a07bc0f8841f0c461e6200cc0e70f3e112c1a682af000602ec02b83cf07fe1c1438687070dae1f3c0b580170f320c4c44b87d914ae29d410381f90151005e05d805700e2018407c89ef0c12008400c841e802b182405d800b021a0964023401180a6039c04f807b08c61c8405980ea801f001c06e836301f6001c3c4879700220374007804f00060bc400a879f002e07d4012895311ca0aac35c4017809e00543cf803f092e13bc4a6879906460d2405f80ed049a06b421a401580a6039c050811500f62e8c390400f800e1e2400087970022003c3ca80150f3e001400d80c5002e07d4146833e80371e543c480dd0f1e0d44001820105e22d844728024802f125c06e80bb018a030403c807b046a03f40c8894d0d1a0ba41c2802f0f3100563ca87890f2e014c07380a1013e01ec0fa8721046a02fc366833e8023003c082810101ce004410d8014802302ec08280f901ce04040078057002200563ca83630f1201243c7879f01e200fc25a8211035a032408c4011820a037406d863f001611d4171400f8c4e001e1b187a5000e1e5c00881d9074a004c18880bb001e168418089d311221e3c0fa876f0ef6031404d80c10f921b5c03b87bd00e202fc167867f0afe2842007c3a50622005400781f501ee1b4425a808a801f0c4430680170f1e03a400780bf00621ef40ef86cd0cce1b8c3ba889114ae2d5c2c681130f320e5c143400f874a02ec071806b001e03e402b8087003612d4052879900aa0064198800a803702ec0458a07111e0a4c0f9855306c1005e05d80c50586003c13a80e3049e00c200ac3a501c20e1c04e801680231e5c0038013062200440fa827313a60a8407081cb01ee042c3cc802b015500461fc80130622044405d809f0f3e00442d0830113a622443c781fd041a1dec3bc80c500f2030436b873d00ee1ef403882cf0afe0a0400580a30596033a008c0110982029417d87988023037c3c78003013e1e7c22583110c1a044400a889111a61dbc3bd87c90dae1aec19b87bd03f2098400840158f1e027c3cf844b017616342c88057079e12440018311022200543b7877b0eea1f2436b86bb0e120cdc3de83ff03f2098c008401583960384306890f14e212d407980690d4e1e64081839710062202007c077011e021a003c7a5000e004c00781f50f2e0c444e9400f800e004c3cb8789001e25b4173400f8026001c3cb8311013e1e2405d85a1060222443c7876f018a01e4060807700e20b3c2bf82810016016c3cc814506620102003c7a500261e5c3c48311000e07d408480f702161e3c5a6800f03720b74368868f096a03d43cf803f036d003e07b810b169a00b400a806d001d005607b810b169a00b400a800b021207d43cb80130176006c1c381d308fa016405e83ef00ce01ba00dc3f9054202443cc401580a6039c007c47d05d601aa003c0130f2e1e2404f879f000e0b9c06486d50cce1a543ba88910b1a03fc19d878e800f027c3cf87890f2e004c00d80070f1e000c007858d00d6118c175805f00ca0f3c00a405f80d60bac2c6831103a60a9c02f879880cb1e2401f831107f2020c22583ff12b21c1438682e105fa1f2436b80c30655003e04f80070f1e000c0ef879f00260c443c4860d0176015c08983cf0f3201fc1cb80a500b61b343b7842d04ce1ee452b800f0b3e131425385f080b70e5c3364007800e0314161808f01dd006e04f8797005a019402d806b00ea118c00d405b80b61e3c001802d013e)) (q (ReplayFast.packedGroup 4 0x2e00f8000800700543cf80070f2a00143cb80dd000601ec005878f0c7e12d44ea87410dae2412005c00706c601ec00b80150f2a0c443cf8005018a02dc0438577002613bc24887990c320e5c55d803b0f0e1e1425f86e90e7a06c40904003800e00543ca879f08961e5c00280dd099e002c3c7800305e2003447285e2801b0bc4100849109de1d4c3af875d0f921bac3fc86bb0e7a06f40bf826d03cd002e00a83ef083a002c2fc80af0e060032005c0bb018a01e400a83ef083a001c3ca83110002002c127807305da0b5c0f9400b883a1064018800b029a0f94376813102a21e6430c8397006d00762c5829d0ac1006e30480dd0002118c267830d01d60cb400580e5022d0066062841d00160344127807303990056003800100a6127405080c7019a021420f40138176031403c80dd000202c431f8063099e11c4005808700a20cc400e4005800e02ec08280f9002618244f7800501d5004e1b18007020a039c06e80f106fa12d43cb879f00260ea43cc4013800e03c427084cf020a037401a80bb01f20004089800b01aa041c183841f05ee0e9c1e18295057e02e404a400f93de07da006c0c50002026c05d8428800f0d8c003800102221e9400680130c1a003c1008015074a00a40ec80230f3a002c1c283a303be1e6418985a105e2) (q (ReplayFast.packedGroup 2 0x186400584b500122d7c40c803b00ae17141c2812b0039002e00380dd0006006c03d863e8003001c0018609002203741f7801b00f6000419483a301d6003c31f84690089000e00080070016000c1d083a5011200543ca845b000a1e5c1b1839b03b2046c04983c9053e0fbc3cc84e9017e00643c7804b1685) (ReplayFast.packedGroup 1 0x701ba000c00d807b00020df41b14001800e000c30480110f3e001406e83ef003601ec225849101760d8c27780010f32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2327657 : (runProg 6 (evenMask 217) (s2327657,get4 s2327657 0) p2327657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u115 := (R (R (R Z4159 u51 51) u60 60) u124 124)
  have good : Claims4 f s2327657 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z875,Z1845,(R u121 Z2942 121)⟩,⟨Z334,Z1025,(R u43 Z2175 43),Z3388⟩,⟨(R u43 Z506 43),Z1209,Z2437,Z3641⟩,⟨(R u7 Z713 7),(R Z1498 u94 94),(R u101 Z2732 101),Z3882⟩⟩,⟨⟨(R u65 Z64 65),Z901,Z1905,(R u121 Z3138 121)⟩,⟨Z386,(R Z1073 u69 69),(R (R Z2274 u107 107) u124 124),Z3454⟩,⟨Z579,(R u121 Z1265 121),(R u57 Z2497 57),Z3716⟩,⟨Z759,Z1574,(R u56 Z2768 56),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R Z162 u3 3),Z917,Z1957,(R (R Z3210 u94 94) u122 122)⟩,⟨Z441,(R Z1127 u94 94),Z2345,Z3524⟩,⟨Z626,Z1322,Z2583,Z3764⟩,⟨Z787,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2803 u120 120),Z787⟩⟩,⟨⟨Z262,Z971,(R u57 (R u43 Z2080 43) 57),Z3325⟩,⟨(R u106 Z479 106),Z1182,(R u106 Z2372 106),Z3579⟩,⟨Z665,(R Z1389 u92 92),(R u115 Z2646 115),Z3833⟩,⟨(R u1 Z814 1),Z1754,(R (R u56 Z2884 56) u64 64),(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z879,Z1849,(R u121 (R u115 Z3040 115) 121)⟩,⟨(R u7 Z338 7),(R Z1049 u5 5),(R (R u43 Z2193 43) u59 59),Z3401⟩,⟨Z522,Z1220,(R Z2460 u64 64),Z3654⟩,⟨(R u7 Z723 7),Z1555,(R u101 Z2742 101),(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z69 65),Z905,(R u37 Z1912 37),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z396 1),(R Z1098 u30 30),(R u37 Z2291 37),Z3488⟩,⟨(R Z595 u92 92),(R u121 Z1274 121),(R u121 Z2523 121),Z3724⟩,⟨Z769,Z1584,Z2772,Z769⟩⟩,⟨⟨Z180,(R (R Z943 u3 3) u51 51),(R u56 Z2027 56),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z452,(R u7 Z1139 7),(R u106 Z2356 106),Z3531⟩,⟨Z635,(R (R Z1339 u94 94) u122 122),(R Z2591 u122 122),Z3776⟩,⟨Z795,(R (R Z1655 u92 92) u94 94),(R u63 (R u56 Z2815 56) 63),Z795⟩⟩,⟨⟨(R Z269 u5 5),(R Z994 u28 28),(R u106 Z2144 106),Z3335⟩,⟨Z483,(R u56 Z1189 56),Z2382,Z3596⟩,⟨(R Z676 u30 30),Z1393,Z2663,Z3861⟩,⟨(R u1 Z828 1),(R Z1761 u97 97),(R u57 Z2925 57),(R u1 Z828 1)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z884,Z1867,(R u57 Z3111 57)⟩,⟨(R u7 Z343 7),Z1054,(R u43 Z2228 43),Z3434⟩,⟨Z546,(R u57 Z1239 57),Z2478,Z3663⟩,⟨(R u71 Z739 71),(R u63 Z1560 63),(R u56 Z2755 56),Z4001⟩⟩,⟨⟨Z141,Z909,(R u101 Z1933 101),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u65 Z418 65),Z1112,(R u101 Z2317 101),Z3508⟩,⟨Z599,(R u121 Z1280 121),Z2541,Z3746⟩,⟨Z773,(R Z1603 u127 127),Z2788,Z773⟩⟩,⟨⟨Z184,Z948,(R u56 Z2031 56),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨Z467,(R u71 Z1165 71),(R u106 Z2362 106),Z3566⟩,⟨Z644,(R (R Z1363 u28 28) u59 59),(R u115 Z2625 115),Z3823⟩,⟨Z799,Z1724,(R u56 Z2863 56),Z799⟩⟩,⟨⟨Z290,Z1012,(R u106 Z2154 106),Z3359⟩,⟨Z487,(R u56 Z1195 56),(R u63 Z2392 63),Z3615⟩,⟨Z682,(R Z1470 u30 30),(R u115 Z2683 115),Z3874⟩,⟨(R u65 Z849 65),Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z894,(R u101 Z1891 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u71 Z363 71),Z1064,(R u106 Z2260 106),Z3445⟩,⟨(R Z572 u28 28),(R u57 Z1248 57),Z2485,Z3670⟩,⟨(R u71 Z748 71),(R u63 Z1568 63),(R u56 Z2764 56),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z158,Z913,(R u101 Z1938 101),(R Z3205 u122 122)⟩,⟨(R u65 Z427 65),(R Z1123 u94 94),Z2333,Z3514⟩,⟨Z612,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2565 u58 58),Z3760⟩,⟨Z777,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2799,Z777⟩⟩,⟨⟨(R Z188 u67 67),(R u115 Z958 115),(R (R Z2058 u103 103) u120 120),Z3319⟩,⟨(R u106 Z473 106),(R u71 Z1172 71),(R u106 Z2368 106),Z3572⟩,⟨Z653,Z1379,(R u115 Z2642 115),Z3829⟩,⟨Z803,(R u106 Z1749 106),(R u56 Z2875 56),Z803⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1020 u92 92),(R (R u106 Z2166 106) u122 122),Z3382⟩,⟨Z499,Z1199,Z2412,Z3619⟩,⟨(R Z703 u94 94),(R Z1494 u94 94),(R u37 Z2703 37),Z3878⟩,⟨Z866,Z1831,(R u121 Z2938 121),Z866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z876,Z1846,(R u121 Z2943 121)⟩,⟨(R u7 Z335 7),Z1028,(R u43 Z2183 43),Z3390⟩,⟨(R u43 Z509 43),Z1210,(R Z2456 u64 64),Z3645⟩,⟨(R u7 Z714 7),Z1499,(R u101 Z2734 101),Z3883⟩⟩,⟨⟨(R u65 Z65 65),Z902,(R u37 Z1906 37),(R u121 Z3149 121)⟩,⟨Z387,(R Z1075 u69 69),Z2276,Z3458⟩,⟨Z581,(R u121 Z1268 121),(R (R Z2511 u33 33) u51 51),Z3718⟩,⟨Z761,Z1580,(R u56 Z2769 56),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R Z163 u3 3),Z919,Z2011,(R u63 Z3231 63)⟩,⟨Z443,(R Z1128 u94 94),Z2349,Z3525⟩,⟨Z628,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2586,Z3773⟩,⟨Z788,Z1642,(R Z2805 u120 120),Z788⟩⟩,⟨⟨Z264,Z973,(R u121 (R u106 Z2096 106) 121),Z3327⟩,⟨Z480,Z1184,(R u106 Z2373 106),Z3589⟩,⟨Z670,(R Z1390 u92 92),Z2647,Z3835⟩,⟨(R u1 Z817 1),(R u106 Z1755 106),(R (R u56 Z2885 56) u64 64),(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z880,Z1852,Z3105⟩,⟨(R u7 Z339 7),Z1050,(R (R u43 Z2194 43) u59 59),Z3412⟩,⟨Z525,Z1222,(R Z2461 u64 64),Z3658⟩,⟨(R u7 Z725 7),Z1556,Z2748,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z70 65),Z906,(R u37 Z1913 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u1 Z398 1),(R Z1100 u30 30),Z2299,Z3500⟩,⟨(R Z596 u92 92),(R u121 Z1276 121),(R u121 (R u115 Z2525 115) 121),Z3733⟩,⟨Z770,Z1585,Z2773,Z770⟩⟩,⟨⟨Z181,Z944,(R u56 Z2028 56),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z454,(R u7 Z1145 7),Z2358,Z3534⟩,⟨Z637,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2592 u122 122),Z3778⟩,⟨Z796,(R Z1656 u94 94),(R u115 Z2845 115),Z796⟩⟩,⟨⟨(R Z272 u5 5),(R Z995 u28 28),(R u106 Z2145 106),Z3339⟩,⟨(R u106 Z484 106),(R u56 Z1191 56),(R u43 Z2383 43),Z3610⟩,⟨(R Z678 u30 30),Z1447,(R u56 Z2666 56),Z3866⟩,⟨(R u65 Z840 65),Z1765,(R u57 Z2926 57),(R u65 Z840 65)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z887,Z1870,(R u57 Z3112 57)⟩,⟨Z360,Z1056,(R u43 Z2230 43),Z3436⟩,⟨(R Z569 u28 28),(R u57 Z1242 57),Z2480,Z3665⟩,⟨(R u71 Z742 71),(R u63 Z1562 63),Z2758,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨Z155,Z910,(R u101 Z1934 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z421 65),Z1114,Z2325,Z3509⟩,⟨Z602,Z1288,Z2548,Z3756⟩,⟨Z774,(R Z1604 u127 127),Z2796,Z774⟩⟩,⟨⟨Z185,(R u115 Z950 115),(R Z2033 u39 39),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨Z469,(R u71 Z1167 71),Z2365,Z3568⟩,⟨(R Z647 u69 69),(R (R Z1364 u28 28) u59 59),(R u115 Z2627 115),Z3826⟩,⟨Z800,Z1728,(R u56 Z2865 56),Z800⟩⟩,⟨⟨Z293,(R Z1017 u92 92),(R u106 Z2158 106),Z3372⟩,⟨Z493,Z1196,(R u63 (R u43 Z2394 43) 63),Z3616⟩,⟨(R Z699 u94 94),(R Z1471 u30 30),Z2689,Z3875⟩,⟨Z859,Z1819,(R u121 Z2935 121),Z859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z895,(R u101 Z1892 101),(R u57 Z3124 57)⟩,⟨(R u71 Z366 71),Z1067,(R u106 Z2262 106),Z3449⟩,⟨Z573,(R u57 Z1250 57),Z2487,Z3674⟩,⟨(R u71 Z749 71),(R u63 Z1569 63),(R u56 Z2765 56),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨Z159,Z914,(R u101 Z1939 101),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u65 Z428 65),(R Z1124 u94 94),Z2339,Z3515⟩,⟨Z618,(R (R Z1312 u28 28) u58 58),(R Z2566 u58 58),Z3761⟩,⟨Z778,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2800 u120 120),Z778⟩⟩,⟨⟨(R Z189 u67 67),(R u115 Z961 115),(R (R Z2060 u103 103) u120 120),Z3321⟩,⟨(R u106 Z476 106),(R u71 Z1174 71),Z2369,Z3574⟩,⟨Z656,Z1384,(R u115 Z2643 115),Z3830⟩,⟨Z804,Z1750,(R (R u56 Z2880 56) u64 64),Z804⟩⟩,⟨⟨(R u71 Z320 71),(R Z1021 u92 92),(R (R u106 Z2167 106) u122 122),Z3384⟩,⟨(R u43 Z500 43),(R u56 Z1200 56),(R (R (R Z2433 u103 103) u107 107) u127 127),Z3620⟩,⟨(R Z704 u94 94),(R Z1495 u94 94),(R u37 Z2710 37),Z3879⟩,⟨Z868,Z1841,(R u121 Z2939 121),Z868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z877,Z1847,(R u121 Z2944 121)⟩,⟨(R u7 Z336 7),Z1032,(R u43 Z2188 43),Z3395⟩,⟨(R u43 Z512 43),Z1213,(R Z2458 u64 64),Z3652⟩,⟨(R u7 Z716 7),Z1553,(R u101 Z2736 101),Z3885⟩⟩,⟨⟨(R u65 Z67 65),Z903,(R u37 Z1907 37),(R u121 Z3150 121)⟩,⟨(R u1 Z389 1),Z1076,(R u37 Z2278 37),Z3463⟩,⟨(R Z593 u92 92),(R u121 Z1270 121),(R u121 (R u115 Z2516 115) 121),Z3719⟩,⟨Z762,Z1581,Z2770,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z178,Z922,(R u56 Z2023 56),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z446,(R u7 Z1135 7),(R Z2351 u42 42),Z3528⟩,⟨Z631,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2588 u122 122),Z3774⟩,⟨Z790,(R (R Z1653 u92 92) u94 94),Z2806,Z790⟩⟩,⟨⟨Z267,(R Z991 u28 28),(R u121 (R u106 Z2100 106) 121),Z3328⟩,⟨(R u106 Z481 106),(R u56 Z1186 56),(R u106 Z2374 106),Z3591⟩,⟨(R Z673 u30 30),(R Z1391 u92 92),(R u56 Z2659 56),Z3841⟩,⟨(R u1 Z823 1),(R u106 Z1756 106),(R u57 Z2923 57),(R u1 Z823 1)⟩⟩⟩,⟨⟨⟨Z35,Z881,Z1860,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u7 Z341 7),Z1051,(R (R u43 Z2195 43) u59 59),Z3432⟩,⟨(R (R Z541 u67 67) u107 107),Z1225,Z2467,Z3660⟩,⟨Z728,(R u63 Z1557 63),Z2753,Z3993⟩⟩,⟨⟨(R u65 Z71 65),Z907,Z1931,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z410,(R Z1102 u30 30),(R u101 Z2310 101),Z3501⟩,⟨(R Z597 u92 92),(R u121 Z1277 121),(R u121 (R u115 Z2529 115) 121),Z3741⟩,⟨Z771,Z1590,Z2784,Z771⟩⟩,⟨⟨Z182,Z945,Z2029,Z3306⟩,⟨Z457,(R u7 Z1148 7),Z2359,Z3563⟩,⟨Z638,Z1341,(R Z2593 u122 122),Z3780⟩,⟨Z797,(R (R Z1658 u92 92) u94 94),(R (R (R Z2856 u103 103) u120 120) u127 127),Z797⟩⟩,⟨⟨Z284,(R Z996 u28 28),(R u106 Z2148 106),Z3341⟩,⟨(R u106 Z485 106),Z1193,(R u63 Z2385 63),Z3613⟩,⟨Z679,Z1461,(R u115 Z2676 115),Z3868⟩,⟨(R u65 Z843 65),(R (R (R (R Z1788 u3 3) u33 33) u39 39) u51 51),(R u57 Z2927 57),(R u65 Z843 65)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z891,(R u37 Z1876 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z361 71),Z1058,(R u43 Z2232 43),Z3437⟩,⟨(R Z570 u28 28),(R u57 Z1244 57),Z2483,Z3666⟩,⟨(R u71 Z745 71),(R u63 Z1563 63),Z2760,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z156,Z911,(R u101 Z1936 101),Z3186⟩,⟨(R u65 Z422 65),Z1118,Z2329,Z3510⟩,⟨Z605,(R (R Z1309 u28 28) u30 30),Z2551,Z3758⟩,⟨Z775,Z1606,Z2797,Z775⟩⟩,⟨⟨Z186,(R u115 Z952 115),Z2048,Z3317⟩,⟨(R u106 Z470 106),(R u71 Z1169 71),(R u106 Z2366 106),Z3569⟩,⟨(R Z651 u69 69),(R (R Z1365 u28 28) u59 59),(R u115 Z2636 115),Z3827⟩,⟨Z801,Z1731,(R u56 Z2866 56),Z801⟩⟩,⟨⟨(R Z295 u69 69),(R Z1018 u92 92),(R u106 Z2161 106),Z3373⟩,⟨Z496,(R u56 Z1197 56),(R u43 Z2395 43),Z3617⟩,⟨(R Z701 u94 94),(R Z1472 u30 30),(R (R Z2699 u120 120) u124 124),Z3876⟩,⟨Z864,Z1822,(R u121 Z2936 121),Z864⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z897,(R u101 Z1901 101),(R u121 Z3136 121)⟩,⟨(R u71 Z367 71),(R Z1070 u69 69),(R u106 Z2264 106),Z3451⟩,⟨Z574,(R u57 Z1251 57),Z2488,Z3689⟩,⟨(R u71 Z751 71),(R u63 Z1571 63),(R u56 Z2766 56),Z4108⟩⟩,⟨⟨Z160,Z915,(R u101 Z1940 101),(R (R Z3207 u94 94) u122 122)⟩,⟨Z436,Z1125,Z2343,Z3519⟩,⟨(R Z621 u5 5),(R (R Z1313 u30 30) u58 58),(R Z2567 u58 58),Z3762⟩,⟨Z779,(R (R Z1630 u30 30) u64 64),(R Z2801 u120 120),Z779⟩⟩,⟨⟨Z247,(R Z964 u67 67),Z2064,Z3322⟩,⟨Z477,(R u71 Z1175 71),Z2370,Z3575⟩,⟨Z657,Z1385,(R u115 Z2644 115),Z3831⟩,⟨Z809,(R u106 Z1752 106),(R (R u56 Z2881 56) u64 64),Z809⟩⟩,⟨⟨(R u71 Z321 71),(R Z1022 u92 92),(R (R u106 Z2168 106) u122 122),Z3385⟩,⟨(R u43 Z503 43),(R u56 Z1201 56),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3632⟩,⟨(R u7 Z707 7),(R Z1496 u94 94),(R u37 Z2716 37),Z3880⟩,⟨Z869,Z1842,(R u121 Z2940 121),Z869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z878,Z1848,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z337 7),(R Z1046 u5 5),(R (R u43 Z2191 43) u59 59),Z3397⟩,⟨Z520,Z1219,(R Z2459 u64 64),Z3653⟩,⟨(R u7 Z720 7),Z1554,(R u101 Z2740 101),Z3886⟩⟩,⟨⟨(R u65 Z68 65),Z904,(R u37 Z1909 37),Z3158⟩,⟨(R u1 Z392 1),(R Z1097 u30 30),(R u37 Z2281 37),Z3469⟩,⟨Z594,(R u121 Z1271 121),(R u121 Z2519 121),Z3722⟩,⟨Z764,Z1582,Z2771,Z764⟩⟩,⟨⟨Z179,(R (R Z940 u3 3) u51 51),(R u56 Z2025 56),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z451,(R u7 Z1137 7),(R Z2352 u42 42),Z3530⟩,⟨Z632,(R (R Z1338 u92 92) u122 122),(R Z2589 u122 122),Z3775⟩,⟨Z791,(R (R Z1654 u92 92) u94 94),(R u63 (R u56 Z2808 56) 63),Z791⟩⟩,⟨⟨(R Z268 u5 5),(R Z992 u28 28),(R u121 Z2109 121),Z3333⟩,⟨(R u106 Z482 106),Z1187,Z2375,Z3593⟩,⟨(R Z675 u30 30),(R Z1392 u92 92),(R u56 Z2660 56),Z3854⟩,⟨(R u1 Z827 1),(R u106 Z1758 106),(R u57 Z2924 57),(R u1 Z827 1)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z882,Z1861,(R u57 Z3110 57)⟩,⟨(R u7 Z342 7),Z1053,Z2223,Z3433⟩,⟨(R (R Z545 u67 67) u107 107),Z1235,Z2471,Z3661⟩,⟨(R u71 Z736 71),Z1558,(R u56 Z2754 56),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z87,Z908,(R u101 Z1932 101),(R (R Z3182 u30 30) u64 64)⟩,⟨(R u65 Z415 65),Z1106,(R u101 Z2311 101),Z3505⟩,⟨(R Z598 u92 92),(R u121 Z1279 121),(R u121 Z2532 121),Z3743⟩,⟨Z772,Z1591,Z2786,Z772⟩⟩,⟨⟨Z183,(R u115 Z947 115),(R u56 Z2030 56),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨(R Z462 u42 42),(R u71 Z1163 71),(R u106 Z2361 106),Z3564⟩,⟨Z641,Z1358,(R u115 Z2624 115),Z3782⟩,⟨Z798,Z1712,(R u56 Z2862 56),Z798⟩⟩,⟨⟨Z287,Z999,(R u106 Z2150 106),Z3353⟩,⟨(R u106 Z486 106),Z1194,(R u63 (R u43 Z2388 43) 63),Z3614⟩,⟨Z680,(R Z1469 u30 30),(R u115 Z2677 115),Z3873⟩,⟨(R u65 Z845 65),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u57 Z2928 57),(R u65 Z845 65)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z892,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u71 Z362 71),Z1060,Z2241,Z3439⟩,⟨(R Z571 u28 28),(R u57 Z1245 57),Z2484,Z3668⟩,⟨(R u71 Z746 71),(R u63 Z1566 63),Z2762,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z157,Z912,(R u101 Z1937 101),Z3198⟩,⟨(R u65 Z424 65),Z1121,Z2332,Z3512⟩,⟨Z609,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2563 u58 58),Z3759⟩,⟨Z776,(R (R Z1627 u28 28) u30 30),Z2798,Z776⟩⟩,⟨⟨Z187,Z954,Z2055,Z3318⟩,⟨Z472,(R u71 Z1171 71),(R u106 Z2367 106),Z3570⟩,⟨Z652,(R (R Z1366 u28 28) u59 59),(R u115 Z2641 115),Z3828⟩,⟨Z802,(R (R Z1734 u33 33) u42 42),(R u56 Z2869 56),Z802⟩⟩,⟨⟨(R Z296 u69 69),Z1019,(R (R u106 Z2164 106) u122 122),Z3375⟩,⟨(R u43 Z497 43),(R u56 Z1198 56),(R u63 (R u43 Z2401 43) 63),Z3618⟩,⟨(R Z702 u94 94),Z1487,Z2700,Z3877⟩,⟨Z865,Z1825,(R u121 Z2937 121),Z865⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z899,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3137 121)⟩,⟨(R u71 Z368 71),(R Z1072 u69 69),Z2267,Z3452⟩,⟨Z576,(R u57 Z1253 57),(R u57 Z2493 57),Z3696⟩,⟨Z758,(R u63 Z1572 63),(R u56 Z2767 56),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨Z161,Z916,(R u101 Z1941 101),(R (R Z3209 u94 94) u122 122)⟩,⟨Z440,(R Z1126 u94 94),Z2344,Z3521⟩,⟨(R Z625 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2579,Z3763⟩,⟨Z780,(R (R Z1631 u28 28) u64 64),(R Z2802 u120 120),Z780⟩⟩,⟨⟨Z261,Z970,(R u57 (R u43 Z2076 43) 57),Z3324⟩,⟨Z478,Z1177,Z2371,Z3578⟩,⟨Z659,(R Z1388 u92 92),(R u115 Z2645 115),Z3832⟩,⟨Z811,(R u106 Z1753 106),(R (R u56 Z2883 56) u64 64),Z811⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1023,(R (R u106 Z2169 106) u122 122),Z3386⟩,⟨Z505,(R u56 Z1202 56),Z2435,Z3635⟩,⟨(R u7 Z710 7),(R Z1497 u94 94),(R u101 Z2729 101),Z3881⟩,⟨Z873,Z1844,(R u121 Z2941 121),Z873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2327657 ok2327657)
