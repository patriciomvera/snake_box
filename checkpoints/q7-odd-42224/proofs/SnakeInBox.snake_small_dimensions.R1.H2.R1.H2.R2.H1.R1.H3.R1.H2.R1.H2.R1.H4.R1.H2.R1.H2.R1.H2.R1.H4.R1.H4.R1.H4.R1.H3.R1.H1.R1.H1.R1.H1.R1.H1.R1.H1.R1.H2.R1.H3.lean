import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1662489 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 3422871587) (lf 55531042021381) (lf 59930162520101)) (node (node (lf 2214731785) (lf 1572928) (lf 2214731785) (lf 2214731785)) (lf 127555161342088) (lf 3984911095072614285324) (lf 59930565189677)) (node (lf 1237015) (lf 3691421747) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 121506572230797) (lf 16980091037) (lf 139103053717709) (lf 3244303))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 55528894341157) (lf 1026937276964839556) (lf 1044961022799544484)) (node (node (lf 1543675923) (lf 139652204838996) (lf 1543675923) (lf 1543675923)) (lf 59926672416805) (lf 1513262256791027728) (lf 1067481769849749676)) (node (lf 118208171548823) (lf 3557179412) (lf 1008925627771322520) (lf 141304224522429)) (node (lf 10805829787) (lf 69823350956063) (lf 69825498701855) (lf 3260709))) (node (node (node (lf 9731907717) (lf 116559775957036) (lf 9731907717) (lf 9731907717)) (lf 125906229502117) (lf 57729796874249) (lf 9076870068535266394278)) (node (node (lf 29139004465171) (lf 1884262) (lf 29139004465171) (lf 29139004465171)) (lf 8707709974640019669132) (lf 14698602707) (lf 1007699)) (node (lf 119307280507029) (lf 34088551759894) (lf 1810525) (lf 9445881521099734106302)) (node (lf 53328528777241) (lf 17114325175) (lf 53332690051105) (lf 3178821))) (node (node (node (lf 112710479093893) (lf 1474612) (lf 112710479093893) (lf 112710479093893)) (lf 15503646887) (lf 745549) (lf 7449976939)) (node (lf 117108257235091) (lf 12819226791) (lf 990910679573217476) (lf 1126035161941164210)) (node (lf 10671579283) (lf 12013887643) (lf 68725718491165) (lf 3227907)) (node (lf 88521223381137) (lf 141300197744801) (lf 9445746396616225063072) (lf 3293523)))) (node (node (node (node (lf 1335429) (lf 94568200896536) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 117111747322053) (lf 486445941139456068)) (node (node (lf 5436088337) (lf 123158724870216) (lf 5436088337) (lf 5436088337)) (lf 1342130966160039970) (lf 14832738501) (lf 59930162339885)) (node (lf 47830836387863) (lf 3691405331) (lf 9076798001593970114710) (lf 2089211)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 9298167940976811344076) (lf 3178773))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 11611185315) (lf 179227241021511) (lf 61029942616135)) (node (node (lf 5570224147) (lf 1753174) (lf 5570224147) (lf 5570224147)) (lf 486413501586505740) (lf 123159329734800) (lf 69826438324327)) (node (lf 118209782210711) (lf 103915996881045) (lf 8255152219) (lf 1139548160517701820)) (node (lf 10671579287) (lf 11732696719070564040734) (lf 12913288357932669026334) (lf 3260711))) (node (node (node (lf 10268844169) (lf 126455380754476) (lf 10268844169) (lf 10268844169)) (lf 1368103) (lf 468418346611146760) (lf 9076870067985174806694)) (node (lf 29138736029701) (lf 4228259887) (lf 46734814781461) (lf 679987)) (node (lf 720660063086346376) (lf 135801968320663) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 35736342700049) (lf 140200551833759) (lf 53332622835744) (lf 3227975))) (node (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 15637733541) (lf 1794253) (lf 8255299691)) (node (lf 86321931657349) (lf 35737416622125) (lf 990910679573102740) (lf 16577781975)) (node (lf 1286173) (lf 1126004373065121946) (lf 123709890978005) (lf 3293443)) (node (lf 123705863938193) (lf 1153027620231151792) (lf 6778806307) (lf 3277149)))) (node (node (node (node (lf 872488965) (lf 109961363914776) (lf 872488965) (lf 872488965)) (lf 15235080355) (lf 117111478853765) (lf 486445941139210276)) (node (node (lf 10805715085) (lf 138551887888456) (lf 10805715085) (lf 10805715085)) (lf 11745452195) (lf 15906480269) (lf 130307900350637)) (node (lf 47832447049751) (lf 12148170899) (lf 123709622509721) (lf 68727732019293)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 9298154428528259072156) (lf 3211543))) (node (node (node (lf 13221798021) (lf 126454307012636) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 15436677319) (lf 495453140528414790)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 103915460059301) (lf 5704933395) (lf 1648386740300103726)) (node (lf 18143619768341) (lf 846776247694688404) (lf 14832853203) (lf 69827243663423)) (node (lf 14966579351) (lf 17114341567) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (lf 1324087980348203042) (lf 128107668906181) (lf 7047274569)) (node (lf 46731190509573) (lf 7449468967) (lf 46734747664404) (lf 2023635)) (node (lf 972865490711134344) (lf 1107986125593821334) (lf 68725987057749) (lf 141304224555201)) (node (lf 87045020344130017658339344) (lf 4362584112) (lf 123710025179297) (lf 3195211))) (node (node (node (lf 148437157003280) (lf 138550679928886) (lf 148437157003280) (lf 148437157003280)) (lf 11879620745) (lf 1679437) (lf 16846266603)) (node (lf 117108257235077) (lf 106114751783085) (lf 52232641372183) (lf 2056315)) (node (lf 414348759850500116) (lf 12953559213) (lf 121510733455517) (lf 3211529)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 15504023779) (lf 3318163)))) (node (node (node (node (lf 2483134469) (lf 125354526933016) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 125908377182341) (lf 125909316706469)) (node (node (lf 11879587985) (lf 125358553464916) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 53331750395921) (lf 130307497500845)) (node (lf 87421443301523) (lf 1466531) (lf 119311307448473) (lf 68727664902236)) (node (lf 4228112411) (lf 35738356211759) (lf 69825498701915) (lf 3277083))) (node (node (node (lf 40133852274697) (lf 98967589650476) (lf 40133852274697) (lf 40133852274697)) (lf 12148056197) (lf 40136939708425) (lf 495452590436827174)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 130303739076749) (lf 12470404365078758055954) (lf 131407344877742)) (node (lf 17593863946248) (lf 34638307581975) (lf 14967070875) (lf 69827176415294)) (node (lf 35736342749213) (lf 140200686117039) (lf 1008928926708973726) (lf 3244351))) (node (node (node (lf 86321394720901) (lf 117659824472116) (lf 86321394720901) (lf 86321394720901)) (lf 12282290339) (lf 8560226109437932765320) (lf 15638257865)) (node (lf 83418980732527781374738436) (lf 16040468655) (lf 121510330785941) (lf 2056371)) (node (lf 87421711769747) (lf 16845889725) (lf 68725987057693) (lf 141304157438144)) (node (lf 123705863954589) (lf 4362469408) (lf 9445746397716005191888) (lf 3342667))) (node (node (node (lf 11678236816) (lf 117660629778496) (lf 11678236816) (lf 11678236816)) (lf 96768164659336) (lf 5436448781) (lf 15772442795)) (node (lf 117110136348821) (lf 106114751766673) (lf 51682885550102) (lf 8523833451)) (node (lf 103914654638235) (lf 12685058205) (lf 123709890928797) (lf 3195149)) (node (lf 2617548835) (lf 55531042054213) (lf 15504007331) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (lf 3422904355) (lf 11953868503918762827780) (lf 59930430971941)) (node (node (lf 3288473609) (lf 138551351017536) (lf 3288473609) (lf 3288473609)) (lf 127555161325704) (lf 14027432133) (lf 68726792478765)) (node (lf 30238247673875) (lf 3557187619) (lf 9076798002144061571222) (lf 2072827)) (node (lf 103914654638229) (lf 106115557138589) (lf 121510330736797) (lf 3260687))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 55528357404677) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 3422724115) (lf 123159664394326) (lf 3422724115) (lf 3422724115)) (lf 216197523944275980) (lf 123709085524113) (lf 1135037413930401964)) (node (lf 118209782161559) (lf 29140413874196) (lf 1794139) (lf 1153060609606910172)) (node (lf 10805829783) (lf 69823216672815) (lf 69825364451415) (lf 3309861))) (node (node (node (lf 10268778629) (lf 117659287601196) (lf 10268778629) (lf 10268778629)) (lf 125905692565637) (lf 468418346611163204) (lf 8781695141208057757862)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488437388) (lf 14430134419) (lf 1007667)) (node (lf 88520954929289) (lf 105015642742935) (lf 53332555817045) (lf 9445881521099733975230)) (node (lf 35736342732817) (lf 17114325167) (lf 53332689952801) (lf 3227973))) (node (node (node (lf 112711552835717) (lf 138550545711156) (lf 112711552835717) (lf 112711552835717)) (lf 127005875298467) (lf 876621) (lf 7315742819)) (node (lf 99516339626131) (lf 16040583343) (lf 990910679573217428) (lf 17114783975)) (node (lf 14698143899) (lf 855787295240175770) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 106113677893785) (lf 141300197728433) (lf 1859683) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 98966247473176) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 125907840344261) (lf 486445941139456036)) (node (node (lf 5436219409) (lf 125357748158536) (lf 5436219409) (lf 5436219409)) (lf 11745468587) (lf 15906480325) (lf 68726792233005)) (node (lf 47832447000599) (lf 12282405043) (lf 123709622509781) (lf 2056427)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 8265136760400524181660) (lf 3195157))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (lf 12148056227) (lf 179227241136199) (lf 61029808365639)) (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 486415151055273996) (lf 1728595) (lf 69826438324271)) (node (lf 963857191877664914) (lf 103366241173668) (lf 6376087635) (lf 1153060608667254972)) (node (lf 12819095707) (lf 12953575607) (lf 12913288357382577635358) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 1409068) (lf 110511187435657) (lf 110511187435657)) (lf 30239724199971) (lf 119310502125765) (lf 1908841)) (node (lf 46730922074117) (lf 7449485359) (lf 51132995510293) (lf 67076786634802)) (node (lf 7969714099905612644488) (lf 855784546461073558) (lf 51133398294557) (lf 141304359002337)) (node (lf 53328528744465) (lf 9371810785588483047582) (lf 53332488618016) (lf 3260743))) (node (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879637129) (lf 1925325) (lf 7449960491)) (node (lf 99516339658901) (lf 35737416605713) (lf 1761367) (lf 16577781943)) (node (lf 18143888187405) (lf 1126003272882405530) (lf 139103322218715) (lf 3326211)) (node (lf 123708011454621) (lf 1153027620231151776) (lf 7181492323) (lf 3162463)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 15235113123) (lf 125907571875973) (lf 130307766132963)) (node (node (lf 10805715081) (lf 139651399532616) (lf 10805715081) (lf 10805715081)) (lf 15772016811) (lf 8707854109071898083468) (lf 139104127639725)) (node (lf 10256632915856673923090) (lf 1499315) (lf 119311441666201) (lf 68727664902236)) (node (lf 2214846487) (lf 139100905906333) (lf 9298167940976408625308) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 1277980) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12148121765) (lf 15436792007) (lf 495453140528414758)) (node (node (lf 10403111059) (lf 1835104) (lf 10403111059) (lf 10403111059)) (lf 95119232770189) (lf 6107619411) (lf 140203773485287)) (node (lf 18143619751945) (lf 103366241058964) (lf 16846135515) (lf 69826438225983)) (node (lf 14966841503) (lf 106115691372719) (lf 140202833862871) (lf 3260721))) (node (node (node (lf 42334217805837) (lf 105565196386356) (lf 42334217805837) (lf 42334217805837)) (lf 1324114368627269666) (lf 128107668971721) (lf 7047258185)) (node (lf 46732801187861) (lf 7449600047) (lf 50583239688212) (lf 2023603)) (node (lf 972865490711117960) (lf 1107989974220062870) (lf 53332555767837) (lf 141304291885280)) (node (lf 87046200935750735069642768) (lf 4362584096) (lf 141302345474257) (lf 3244363))) (node (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 15637815461) (lf 5436448837) (lf 15906726059)) (node (lf 117110136316053) (lf 12953460911) (lf 51682885648454) (lf 8523849851)) (node (lf 414348759850500108) (lf 12953559197) (lf 139103053766813) (lf 3227913)) (node (lf 123708011454609) (lf 1613893) (lf 15772459235) (lf 3342687)))) (node (node (node (node (lf 2483200005) (lf 1245208) (lf 2483200005) (lf 2483200005)) (lf 55528357404707) (lf 1026937276964864197) (lf 130307766132933)) (node (node (lf 14027071633) (lf 126458065109076) (lf 14027071633) (lf 14027071633)) (lf 26941055131685) (lf 53331750363153) (lf 139104127393965)) (node (lf 100615582834835) (lf 1466515) (lf 123709622395033) (lf 8389492828)) (node (lf 4228112407) (lf 35738356211743) (lf 53332690034719) (lf 3178785))) (node (node (node (lf 1188963496839159812) (lf 100067101294636) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15369412773) (lf 44535120453641) (lf 131407277777123)) (node (node (lf 15944596496403) (lf 1867876) (lf 15944596496403) (lf 15944596496403)) (lf 6936768500368374268044) (lf 14430150867) (lf 139654017663150)) (node (lf 17593863929864) (lf 34088551858214) (lf 14698569883) (lf 69826371108926)) (node (lf 35736342749209) (lf 140200686117023) (lf 1144037465621479582) (lf 3277119))) (node (node (node (lf 95117487743109) (lf 123157382692916) (lf 95117487743109) (lf 95117487743109)) (lf 15503515811) (lf 8560262138234951729288) (lf 15638241481)) (node (lf 83418980840614172431630340) (lf 11745452199) (lf 121510599237829) (lf 1859795)) (node (lf 10671595675) (lf 12684976283) (lf 68725718556749) (lf 3162371)) (node (lf 106113677910169) (lf 106115691421873) (lf 8302034753247350751392) (lf 3178833))) (node (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 127555161342116) (lf 6241755205) (lf 9224444023324234498218)) (node (lf 117110136283269) (lf 12953460881) (lf 122610110882003) (lf 8523833435)) (node (lf 121506840682651) (lf 16980091061) (lf 139103322218701) (lf 3326221)) (node (lf 3422855203) (lf 46734143692805) (lf 15772442787) (lf 3285391))))) (node (node (node (node (node (lf 141839281831940) (lf 3219847) (lf 141839281831940) (lf 141839281831940)) (lf 3615787041520735256611) (lf 11953940561512800755716) (lf 57731139018789)) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 14832771277) (lf 68726792429645)) (node (lf 47830433718291) (lf 3557187603) (lf 9076770979996205891734) (lf 17114816747)) (node (lf 121508719763613) (lf 139101174472885) (lf 139103053717661) (lf 3293455))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 55528894275589) (lf 56630687899719) (lf 1062977070777794724)) (node (node (lf 5570207763) (lf 125358687682646) (lf 5570207763) (lf 5570207763)) (lf 486415151055323172) (lf 123159329734856) (lf 1135037413527748780)) (node (lf 100615985488019) (lf 29140413874196) (lf 6376104027) (lf 1153060609606910140)) (node (lf 12819112095) (lf 69823216672799) (lf 69825364418591) (lf 3211559))) (node (node (node (lf 110511187370117) (lf 123156845821996) (lf 110511187370117) (lf 110511187370117)) (lf 125906229436549) (lf 468414498119122952) (lf 9076843046387410583718)) (node (node (lf 29139004497941) (lf 2064508) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 981902380739747986) (lf 811091)) (node (lf 119307817394327) (lf 135802505322663) (lf 68725987057755) (lf 9445881521099197104318)) (node (lf 53328528777233) (lf 17114325151) (lf 53332622934096) (lf 3342661))) (node (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 11879637157) (lf 876635) (lf 7315742763)) (node (lf 117108525670547) (lf 8781505959783715651750) (lf 972894631594852500) (lf 17114783959)) (node (lf 14698111123) (lf 1126004373065187498) (lf 105181121531399715726917660) (lf 3260675)) (node (lf 123705863938201) (lf 141300197630113) (lf 6913040483) (lf 3195229)))) (node (node (node (node (lf 10872832132) (lf 100065759117336) (lf 10872832132) (lf 10872832132)) (lf 15235063971) (lf 112713432342661) (lf 468429893160960036)) (node (node (lf 2951695242168969035784) (lf 126457259802696) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11611234467) (lf 15906611405) (lf 13429720636300764741676)) (node (lf 30238650327059) (lf 1482931) (lf 119311441764553) (lf 2056411)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 9298167940976811344028) (lf 3227925))) (node (node (node (lf 11074183301) (lf 123155772080156) (lf 11074183301) (lf 11074183301)) (lf 15369281699) (lf 127008023060679) (lf 61029808365607)) (node (node (lf 10134659219) (lf 139652339056726) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 5839167571) (lf 69826438291503)) (node (lf 963870386419851410) (lf 103366241173652) (lf 8255168603) (lf 2089087)) (node (lf 14966579355) (lf 12953575599) (lf 123710025195735) (lf 3326247))) (node (node (node (lf 13490069641) (lf 138550008840236) (lf 13490069641) (lf 13490069641)) (lf 56628540137507) (lf 128107668906183) (lf 7047274597)) (node (lf 46732801155093) (lf 4228243499) (lf 50583239802948) (lf 2056439)) (node (lf 972865490711134356) (lf 1107989974220161190) (lf 68725718605853) (lf 141304359002305)) (node (lf 53330676293657) (lf 1581121) (lf 141302345490653) (lf 3342663))) (node (node (node (lf 253969) (lf 125356540198966) (lf 253969) (lf 253969)) (lf 15637815463) (lf 1925339) (lf 4501501009324950700074)) (node (lf 117108525703317) (lf 1369121227842879504) (lf 52232641470487) (lf 16577650871)) (node (lf 51129505521685) (lf 1126004372394033306) (lf 123709890977949) (lf 3350935)) (node (lf 106113677861009) (lf 9445602264933595480224) (lf 6913024035) (lf 3211615)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 8338730055520019054755) (lf 125908377247941) (lf 128108474425541)) (node (node (lf 11879456905) (lf 117661971955796) (lf 11879456905) (lf 11879456905)) (lf 15771984035) (lf 1712209) (lf 139104127590605)) (node (lf 10256777031044749778962) (lf 12282388643) (lf 123709622493385) (lf 8389607532)) (node (lf 4228128799) (lf 9298023808193998979228) (lf 1826911) (lf 3277079))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 11611185285) (lf 1646665) (lf 468430992672604198)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 130303739125925) (lf 5839151123) (lf 140203773452463)) (node (lf 144128933447761928) (lf 1499191) (lf 14832853147) (lf 69827176546398)) (node (lf 1318945) (lf 106115691372703) (lf 140202833862815) (lf 3309873))) (node (node (node (lf 9887797112474236461060) (lf 109963242962996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1324114369164197927) (lf 8560262142083443769540) (lf 128108608659657)) (node (lf 46732801122309) (lf 11879702699) (lf 121510599237843) (lf 2056419)) (node (lf 1269787) (lf 9076653868811560468630) (lf 68725987057741) (lf 141304291885248)) (node (lf 88521357631641) (lf 35738289045536) (lf 123709890896033) (lf 3260747))) (node (node (node (lf 1433745) (lf 109964048269376) (lf 1433745) (lf 1433745)) (lf 15637717129) (lf 6241787981) (lf 16846282987)) (node (lf 99516339626117) (lf 12953460909) (lf 51682885648406) (lf 8389615723)) (node (lf 88521223397525) (lf 16980123837) (lf 123709890928845) (lf 3326217)) (node (lf 8265006124671624773776) (lf 46734412161093) (lf 15369789603) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 954875284611965060) (lf 1062977070778040516)) (node (node (lf 7674638256168252833928) (lf 1736788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926672416811) (lf 1513254010118275088) (lf 1135037413930598604)) (node (lf 118207768879251) (lf 1482805) (lf 1008925627905638600) (lf 141304224653533)) (node (lf 6375596055) (lf 69823350956087) (lf 69825498701911) (lf 3277089))) (node (node (node (lf 1188989885118226436) (lf 105564659515436) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 15369281669) (lf 44535120437257) (lf 131407143526567)) (node (node (lf 29138736029715) (lf 138553766936676) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486564) (lf 14698586323) (lf 139654017630382)) (node (lf 88520954929301) (lf 34088551858198) (lf 16846119067) (lf 141304358756543)) (node (lf 53330676293663) (lf 12819292335) (lf 1144036915530088606) (lf 3309887))) (node (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 12282355879) (lf 8560262142083443769480) (lf 128108541542600)) (node (lf 86321931657363) (lf 12819226795) (lf 119311307415701) (lf 1859763)) (node (lf 10537361555) (lf 12819259547) (lf 51132995575837) (lf 3187075)) (node (lf 123705863954585) (lf 141300197744829) (lf 9445746397716005191840) (lf 3244369))) (node (node (node (lf 2214731789) (lf 125357211287616) (lf 2214731789) (lf 2214731789)) (lf 1044931881714614408) (lf 7315497029) (lf 1941613)) (node (lf 7822230218758660702340) (lf 864788446912544912) (lf 122609976631447) (lf 17114833147)) (node (lf 103914386186389) (lf 12684992669) (lf 123709890863261) (lf 3162383)) (node (lf 6644080675) (lf 55530236715013) (lf 1053968771944571042) (lf 3309935))))) (node (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 11953940565911115702276) (lf 59930162274341)) (node (node (lf 3288604689) (lf 117661166649416) (lf 3288604689) (lf 3288604689)) (lf 58826892337187) (lf 15906513101) (lf 68726792429613)) (node (lf 30238650343447) (lf 3691405347) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 121506572181645) (lf 106115557073053) (lf 139103053652125) (lf 3326223))) (node (node (node (lf 10000375941) (lf 109961632350236) (lf 10000375941) (lf 10000375941)) (lf 10773348923200854310916) (lf 179226167279687) (lf 1892455)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 486415151055323148) (lf 114912656949392) (lf 1957999)) (node (lf 118209782145171) (lf 3557064724) (lf 6241869907) (lf 1153060609606779068)) (node (lf 14966595743) (lf 11732417495893667069982) (lf 12913153249393756520478) (lf 3227943))) (node (node (node (lf 13490004101) (lf 125355869110316) (lf 13490004101) (lf 13490004101)) (lf 8412526040113556504708) (lf 468418346611163144) (lf 9076870068535266164902)) (node (node (lf 46731190542357) (lf 2080894) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 1744981) (lf 811059)) (node (lf 119307280507017) (lf 135802505322647) (lf 53332555816989) (lf 9445881518900173848766)) (node (lf 53330676293661) (lf 140200551833775) (lf 53332622934048) (lf 3211591))) (node (node (node (lf 918820095555379332) (lf 116560447045686) (lf 918820095555379332) (lf 918820095555379332)) (lf 11208532105) (lf 181426532859980) (lf 7449960547)) (node (lf 117110136283283) (lf 1450033) (lf 990909030104334484) (lf 17114783927)) (node (lf 981871590655615122) (lf 1126004373065187482) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 106113677893777) (lf 869299194305052832) (lf 7181475939) (lf 3244381)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 125908377215173) (lf 486444291670442020)) (node (node (lf 9731940489) (lf 1638472) (lf 9731940489) (lf 9731940489)) (lf 15772000427) (lf 14832738445) (lf 139104127639781)) (node (lf 47832446984211) (lf 12148170915) (lf 119311441764505) (lf 2072701)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 9298167940976811278492) (lf 3326229))) (node (node (node (lf 13221666949) (lf 125354795368476) (lf 13221666949) (lf 13221666949)) (lf 99517413499043) (lf 14362935495) (lf 61029808136231)) (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 130304007577771) (lf 6107603027) (lf 1648378493627318318)) (node (lf 1253401) (lf 99517749035156) (lf 14967087323) (lf 69827243663455)) (node (lf 12819095703) (lf 12953575583) (lf 140202833862875) (lf 3195179))) (node (node (node (lf 13490135177) (lf 139649520484396) (lf 13490135177) (lf 13490135177)) (lf 56628540203047) (lf 128107132035269) (lf 57731273498697)) (node (lf 29139004465157) (lf 4228243495) (lf 50583239802900) (lf 2023651)) (node (lf 972861642219094152) (lf 1107989974220161174) (lf 53332555767885) (lf 141304358772929)) (node (lf 53330676293649) (lf 35738356162593) (lf 141302345490649) (lf 3162443))) (node (node (node (lf 385055) (lf 1490998) (lf 385055) (lf 385055)) (lf 15637733513) (lf 15705260236) (lf 16040960235)) (node (lf 99516071190661) (lf 11879702701) (lf 47834326425623) (lf 1144050110474928310)) (node (lf 144131132739452940) (lf 12953559221) (lf 139103053766869) (lf 3178761)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 7181459491) (lf 3277151)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 117111747289221) (lf 130307497681093)) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (lf 1053937981860438178) (lf 53331750395977) (lf 139104127590573)) (node (lf 10256777044239291965458) (lf 12282388627) (lf 123709622493337) (lf 8389607516)) (node (lf 6375612447) (lf 1564735) (lf 53332690034775) (lf 3195163))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 15369347237) (lf 44535120453701) (lf 495453140528185382)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125901) (lf 6107586579) (lf 139654017663206)) (node (lf 17593863946260) (lf 34638307680279) (lf 14967070931) (lf 69827176546366)) (node (lf 18144022470681) (lf 140200686117047) (lf 140202699612375) (lf 3326257))) (node (node (node (lf 9887797121270329483268) (lf 116560312827956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419427) (lf 7969930299079227113608) (lf 15638257893)) (node (lf 83417800140907063963435012) (lf 12819243183) (lf 119311307530437) (lf 2056403)) (node (lf 1270064574955216914) (lf 12819341483) (lf 53332555702301) (lf 141304291655872)) (node (lf 106113677910173) (lf 35738289045536) (lf 141302345441489) (lf 3293515))) (node (node (node (lf 1433759) (lf 116561118134336) (lf 1433759) (lf 1433759)) (lf 15637815433) (lf 7315529805) (lf 16040943787)) (node (lf 117108525670533) (lf 11879686289) (lf 47834259308566) (lf 8389615707)) (node (lf 88521223397517) (lf 12685058221) (lf 139103322218709) (lf 3178765)) (node (lf 1335331) (lf 55530505183301) (lf 15772475619) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (lf 29140078338053) (lf 1026932878649892996) (lf 1062977070778040484)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 26941055082509) (lf 1513262256791060496) (lf 1135037413930598572)) (node (lf 100615985504407) (lf 3557179428) (lf 1008925627905540248) (lf 141304224653501)) (node (lf 6375858207) (lf 69823350956079) (lf 53332690001951) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 109962706092076) (lf 84122371432581) (lf 84122371432581)) (lf 99517413499013) (lf 57729259970569) (lf 9076870068535266394310)) (node (node (lf 46730922074131) (lf 139653278580836) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486540) (lf 14295916691) (lf 1007715)) (node (lf 84122774184073) (lf 30239925518358) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 35736342732825) (lf 12819292319) (lf 1843297) (lf 3350935))) (node (node (node (lf 95118293049477) (lf 126455917625396) (lf 95118293049477) (lf 95118293049477)) (lf 15503581351) (lf 8560262142083443753096) (lf 1925227)) (node (lf 99516071190675) (lf 16040452267) (lf 121510330671253) (lf 1728691)) (node (lf 14698127515) (lf 12819194011) (lf 68725718556701) (lf 3195139)) (node (lf 123708011454623) (lf 141300197744817) (lf 9445746397716005126304) (lf 3342673))) (node (node (node (lf 5435957261) (lf 126456722931776) (lf 5435957261) (lf 5435957261)) (lf 127554490237064) (lf 7315628109) (lf 68726792478821)) (node (lf 7822230220957683957892) (lf 1466419) (lf 9076798002144061571270) (lf 16980599019)) (node (lf 121506572230805) (lf 16980091053) (lf 139103322218653) (lf 3211535)) (node (lf 2886000675) (lf 55531042086981) (lf 1876069) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p1662489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcea56bc261009e0a0256ac10109ed1dce400877295a71b8c2fc86e094731b5c39387250a6228e2568c5050a0e13042dd4acf81a62b3654b83209597161427384e90976147a564c5590e2d1f663ec8466958f0c341bb8330958b19f438d4ac386022b060668320957f0c0419f4abd8da2138255dc58509c52ae60628320956f15bc29f4ab58936111a4bcc351069e0b844bc4ab38e1628ea558c30b065d2abe37b86f511d92ab61c183329557033409d4aa981d22a9e06e800c954b0fe42684aa38da60de41954aa18bd617b44764a9f8aa2133a54ec6c1099d2a6e08381030ec529be1fc8a6e95330c8c54bc6c9099d2a56385870d08dd2a4e085833c9523109431a4a8f85f20bc403c4a8d8382172a3bfc77f00e12a2e1c28a8981e60cb2543c0f906592a1611089849507127403887db10061df2540c11d016d29fe34d8a4c94fb071c1ec4a7b871e239253cc4ad099d29de11d832a94eb090419847d38fa6119a539c1bf07a529c625684cc94df17943044a6d82461412535c0cd14d3073409b4a6781a6298a4b1c9630c1929961fc896894c7154c530c3f909a5297e1cb834c94bb04041a74a5b80ca064252cc12706a1295e06684d094ab048c1a74a53828609e2528c69b0e55293e12c834c8fab1fa43b3c4670ece1f52526c0650585292e35f860a94930dfc14782c0943717c432b8a1a948b288c11e8a44948f0c2c1a84a4584fe187c310848b004a107248ec1dd1239290e09183509483195c13d4a3f8c161afc38a4a298ade28a251ec0cd064d28ee18983ab06cd28e6246867308dd28de29a8166946b07b417d83ee94670dbc4ab4a3180e20ea43ddc7830ff61eea517c23d04fd28b60d38a2b813201e23c4c00501b21d6c4018788945312f42734a27870a1c9a512c5f1081e19543104a23847a10643104a218b5a130427f4a1f823e01e250ec1b507a5286e116861e943317cc30e4a1781e2139250ac0450822116a3e7c3f312d11d763ae87cf08cd284e2f2860a94230cf419d810f049e09343b14a0f900a1d7a506c4330cb210ba505c3670a721d22504c6f30e291aee33786bb05c60b7c1b24a07810602041eb4a058cc2199c3044a03835a14e42dd4a01895a13d24ffc445010a110a4fec0cd13f70c8436484d093f31b0c39c49f785de09e24fac6a90e6927ce361871693e3278403c89ef82b60efc1b349e1851627824f6c28b13a127ae207861c93d31b5439449e78dda0d3a4a1c74d128527960ae895093c71f4423349e1877a0d924efc3bf00f1277632c887e93b70c2c19649d98dce0d3a47ac3c311e9275e3a589d58b661b943a149d3862a24aa4e8c15b00f1273e146836a939b03b42c284bb09c52646189815b077e26424c0c3ad1301272e2ce8738939306844d7c36706d606944d749c785de01e24e2c3810e4d19961e0834e855709741de834a85130a8c15586650511270e36d84e29383038c19649bf8b0a0e2c39349bd87720eec03c49bb8502081c14149b987560d3a4dbc25d00f126d614682bc9367146c0f2815093630c6c18c800c935f0b7403c49ad845a09fa4d5c5f10c3926a634b861e934f08bc4d049a58be218824d1c26104fd26861c7832a933f1bf439147cb8ff61f2a4cec0df065d266e384836c933310b43748504932f1bcc3438714932b1b0438b49938d9e187a4c8c34f131f1b341b3498d881e18824c5c259062a0d424c4c95f0505261e12c8278930b1794326860c93070c2c1954981875e01e24bbc25d12ee0ecc4bfc6d306a525f6006897b84b20c541a542d785ae25e60d2807892ef0ecc1a5497585e60974140493185e601e2466c931119925ce115832a92e30ec41b3496f861e0caa4b6c4bd09c525ae36d85f512a613924b4c4ad09a1259e2af871a92cb1b942814797900a1e5a4b1c6c509a1258618880df0659257e42582f51101257634b872492b71464070814e92b3154c26947af900a1eba4abc30d06552556207861d0db613824a9c0e10019254625f80b6929f08ec199462d8c5a1cda3d4c7fb0f5125360d68166929701c4233877f100a1f424a4c8dd065d135e36d84d70c41251e2bc84e2928b161439349438dfa1c924a0c39d07a124fe25d8504927b0c44073832c9277154c49cc1c70b8d24de185834e926b1c0c37049338be2195c3204931862224be187800c925b06fc1ec492b862e0032494c5850e51249e2be856d08dd249625d84fe924719f438a492181c212fc271491f8abe1c5a48ec1ef00f1246e25586ca923312b448bc55f099d2456038803d0efa200c3b7491381f20cc2488c5410e35243e2a08712921b017416147878f9a1db6038876d0f0d242e2ac85c69213088418f490783be07cc03c49058cfa1c62481c1cd07a5240611d832e91ff071c1e94763800a01c43af88050efd1d8600287630ec123f6069832091f70c0418f48f986020c8247bc56f0b0211ba47ac3c500f123ce180832291e315ac2bd846e91df0dec39348ed800a119c3b088010fa51dae002876d0ed523ae04388e980e20bb43be88030f61239e1bf872491cb08cc19548e386fa0d7c15f48e183d2076403c48df870e07ac1f648dd845608e400648db8412003246cc6c70675235e088859f0736235627a86c90679234e2a385970b8d234620784e0919f22ec32688c0919b0cac19688cb81be03bc464c22b0019) (q (ReplayFast.packedGroup 6 0x1d825afc70d02c628ea5aec48d0916139a5adc70d0fe20d9a5acc31307822d5e384836496ab010404e49718e1225c2178c37105e20be45a9498f8da6263a0b0c31b097e04640b080b696a7260403c815b06c52ade38d87150a9a158437a87d28c8f14d4386864713e30c641b549e38dae1392402c1530292143c09648038dbe139a400c30106791fee180833a8c8f1c3400687f106360daa321c6430d9e191a3f8c16500191fae147846e8fcb2b6c3b0879f0fa61a1411347e186fa27c23dfc701156d1ede3df87b68f5b1efc3d6478f8f7e1e3a3bdc7bf0ef51dd63df877489731fc425c44678fe2119a038c7f100e100163f880048ecb1fec3b247a18ff61e823d3c8010f4d1e4e40087928f1b20043c647c990021f223ebc80513c50d7e402835e8f1720143f24785900a1e2a3bcc8050ef11df6401877c8f03200c3f544b98fc212e2233c7d708cd01c63c280708efb1df403847698f0201c2002c76900091d963b2800493e30c4c4f84a0b8e1a282a581c3ab16052bce3718af2956f12f455b4a158a322852524c6931491284e3268a1293c30c4c4f042ab86260aaa3ddc3c10f75269e18789a695d70b7c5754b218e9e2c825a8ca9d0e2d1ece2d985dc81fb22041b8890501fa2c444118b1101fa1ecc5618806969f1ba4216863e969b12b408584f48f6722041b8890501fa22041b88b1110460c041f3839713020cec19e80490492040413c87b302912d1e3ca87838f0601c2507c005141e1e423ddc6e70e121d221d3c7bb074d269632b89a493db1b3c311475f8be2187a1afc75f000903f65a38881070e0604263831d06be27b407e823504520acc006815d06c50d7e1c3835f13012d1e4408387168e0f9a5a5c5510e252d1e4408181070e260402e8add01ba03a45a34b498aa22a625a3cae700190b5e04c82d6938f0bdc4e34b438d8e182a59fc127069d27b65a18b3f13d92d16066855f15dd0d7e02e835f01fb06440c6802d02ba03f23adc005044e1d6c401879e9623157c5884b3f86fa019459f49ed86fa27b40c8818d0576057c0ae867301fa11bc010848701392d0e1be82bd149a0b0c146828f00be003423789b102ba1c341b34b41851a0d9259fc05f056e26c41b1836502be2c724f6c37d031a27b415d4b358e160d92599c4a30bb51f4623386af0fa220143fb47b381722cca1afc37d031a0d7c15d479d8f661fec3ce4b2d80860542094c6ed02520d3a299c5330a5e1d0a58fcb090e86097436c834c9623034c5774927801e1d82482c3ab07cd237e189859186fa16422c9c3130b231c2c147836486d31bcc38c41878e1619bc33981870e8106062c9818110950afe0248148830f1b4c1b241818a82061c2c88369120a2cf41c38541057e20440668b1f124e0a3c3858181165a0aea15fc2f5070e249c15f870b166a1d3c46f4905830e150459b880e830f1644447888106d2150456781871065141e2d285a31295061e17a83710e1e131c588850706e2061c38784c716222cd448283e6857f249c147870b03020afa482c371120a260259ac5410cfa1c4c36086f3099a0fe44938691117d132626484cc83030df40c043698b260da44254b2b967e01c22c6c5c5086e13ca1b4c88105ea220438784c70b1a0e1c0c38b3506d2079c02e8b2b031216240ae8ae7091a293411a800c83a301c40e88b3f8efa200c3cd490580ba238c0c445918b262204482884b0a82164459ecacf1065164617a8590963f0be4178838700f226040ad8363051e249a2c8c4c70e1e15b40f58591070e26041f34591894601342c845078e9e2c7a280c5010da2141a59dc6e9085a141a59cc101029924162c98881120a212a59bc0cd15dd241617a8b35120a1c3c263858d070e079c17c805d009a061c0c4809d0a6a12142c44b3593021c3c263858d070e079c17c805d030e062429a8589091a238a3ddc7bb00e11e0e3fd8782965b085c54c49058e1e131c2c68387030e0da62c68387165a05ec0eb807905160d8e1b486d906c5061e2a080b9030e2a6426782170d8224141614b33842e23ca598c21704f92cb62c68b2b165a2cbe2468588965b16345958589091e06244f682be965714d459381891653017c4d84b278a6614d41b34b2580ba06222c8c09d091e01742c84b23819a201a590c371163f0ec41f649d181a623e246fc38707620a3c46f836905e20be44e84b1d8e1611ba58dc05f046a0b020c0c05f030226c41b544c98d8a13243064b19823a140a58bc54115e12c561a7834d023e26da589c25d06992c460f181f10b192c3e01680fe8a6314c429784fe88ab12242428454961b013c0a94b0b876a0ecc03c493185f624c2584c6e70e8a1d0c36c8675069a098435c43c9878e0f2403c4b07824605423a3c04901391d163a386cd0e892c160698a7891fb23f44124aaf8be6187a2c9c541155e164a581c31306e60d9a557c219043e1c5c38d8aef0d16030c5574b0187e62bfe38b8afd8d82133257dcaf70e352be625684f695ef1a1c45d45938a82164a57ac46d0b112bce12f86b50c81164e4f9831e8b1b164c234858c945f011c5174af18de61c5a577c9f306412bb608085950a052bae33b829695d308f430f4ae784520a3415d4ae5851a0852571c15d03152b86259859709e52b7e379873895bb01740f0819095b7200c3ad80048f8720043e14ad9858e) (ReplayFast.packedGroup 6 0x33de1a881af069933d6379873499e712fc46e86df065d33a6511841919d217cc678c5830ae211ba677c4e509c6122420f4cb98ab21c6a17ec27b19720bf21e3c25d078e0d32676c27b00460a02675c315149d33a651180f719cf1b6c2734beb97d613da22cc04708261162666c26106a1330610c876096a702cc6604ab386260eac1b9834f069a097412c8ccd05ea0bec03c8b5303522acc14b4ce5873e1ab439b4ce3808e338611e828299bf121c2544cdd8aa6171a66dc1c7100d336633e8a0899af24f446e497393823344006830f861e25ca668c0f519a133561bc832c99a71c0c186837b06cd334611c8332999f1a9c3214ccd86e6075c1f34ccb885a116a664c2dd052d331e1d583e8998b2f643bf8cc38b421ce21c6c38d066533060d4812a889b19042268648997f03b428c84e8806f032401b813a997b16bc383874284c70c54131835099770a4410a4cb984f6025413f4cb78de62b2252cc31714b125fe11e822d00190d2e4bf834a996b10942ce86310d7e1cd2515c1a114550b8616e82e1042925be118896e99672a743894cb18dea19fc38a4caf89a21b143044cad860224222a3c5470b32171a3fac5e70fe932ae36b84e686a70bec1798b0b00f2047c1a94ca98236256a49fc1230dda143c49f4ca795de087411280c10fc932962ac80c515dd319e2a68c6698a70c9c18f80c1019e1b0c18189f30ec21c542a6856118a5328e110868719430c7c3618714993f2b6c3e08402993b154c5674c9b810628c264cc11f02a1068e0a981a3029d325e23e8402992b0b242e585c70116067c3b44c9385960b1c3194c9184c2323e375834c991b034c1fc89fa9917013c1414c89843a08945b0835f190f03041904c85863e1b1c3064c83843a1d82640c22105d9075e0f381d700f131fe0c58189091e01a263ec1e307e131ee04280810b912ae61808ab898f3086462b4c7387320e6c3b6877d0f6231cc2a285550fb231de1768c758dea1a0c38a4c738efa1ec438b871b0dea1bdc4a5868b05d931c60e683d8932b15444ca8a9e98df109427c4c5d8642317438b494781f2251a636c0bf01960d7a635c1e301da0532634c54518cf1bdc38b4c658e2e1c5423f85450fa5318e0da83e698c30f441ec8c1b0732073c4a54c5f839e0f622cfc1b50291165e2cf85971295317605c8c5b8a82138a62cc327063e03245b04c578efe1da41af8b61017a0c8262acb43063d1c6638c860898a719fc3e94c51873e313e1d0894a80430084016827e989b0704485473d8142044a280c12314da140436f873d069d312e3c981128e331afc38c4c498b3a167c5184ad187e61822282c5010a0a2b4436f81b30251311e3be877700a930f637c8c3c988b12b42794c4393f20cea620c3fd16c130fe25d84e0987b1bec4a54c3b81d60cb261cc6c50c6130de2fb86e0986b03c42728025029d30ce2b784e29863104450b4c2f82162a4c36484f4985b13d436089ca985710943184c2983ce0bec1f84c2784420c9a612c38514ed308e0e08136984317c43224c1f820216545b24c1d86da0d941b9816698370e6c60cc1bd07a5304e16d8c12982f08941914b4186322d0260ac31b02ba0d9a609c20f052d3046180839d0679303e119830d06ee0caa606c30b069926e618989b89817109c604c7c90fa5301e0fc8632980b1b0c39b4109852a0852082c109020a1d8a601c30706120d7a600c40f0c421b6c2724bff873a1ce25fec59d0e692fee2a48716848b09140064bf9903e27040064bf797a2208a5fac6670d952fce2af8af097e312c42684bef832606742e34bed85961f425f5c6c50c691fd63e985e90ec11a3634684670fe91f5635587368ac71f542b149d9876e27625f4cbd310592f9e0e4876897cb17d43114be380be00ca5f0c1bb07a52f7e2ca873897b72f6c45d4bdd8d3611ba5edc69508dd2f661d283a30efd2f5e5b087d297ab066c09b4bb7976e133c3f1cbc30fc52f4e0718bd181ea00325e7c385072220925e6c8c717971d2c4594bc988ea11cc2694bc78d2e22ea5e2c47d09a52f0e267847b09a11f8e3b387e90ac9169e5db877d0f061f8c3f785a7095a25a4267847b0ac92f063a888b2977f22045dec74d118d2eee34b872897731fb42d34bb7895e14942674bb58b3a045a5d9ca0f022d2ec60ca81970e7127a64f48622975f19f43914bad872e0f9a5d5c101026d2ea62578543099d2e9e37f868f0e512e961c887269747168408b4ba1873e0e843b44b9f8d2a1a3c2374b9d8cde1ae25cdc1cd037e20b25ccc0c7172f154c2674b9587f218325c9c5430a9e1f625c8c49b092e2e2a5c7c7690f9210a25c6c5e50c692e2e2cc85a112952e2625884ce970f01c43fe86ae970b03d40c849c1862227025c1c21706552e0636d84fe96ff16543a147878f0e10aa20ec6210c3e122c20e463f8dc61acc31f4b7d835202cc0964b7b8dae138a59cc24916720cfa486c37d12192de63798adf07a60f4438b81970a4a169c0438b778eda1fca5bac313051a08a412c82150d9e0d441a6811f077a01e402482f704f12dce070811b02c205241558b71809201e25b7c3ab06e22db617a83e68d3b1064018869d05852dae1468b3508dd2da625f84e096cf1c3429f4b658a02140c374843096c717cc370499b86260f044cd4a8181c22a02581c15f0e1a2c0a5b0c303060a))) (q (ReplayFast.packedGroup 6 0x1862c38061032113261fc84c914c138f61fd84cc9c7706f42e34e398e061c9271bc59d1c6b1a9449d88349b3b22946ce882e9c6735343e887349c5b05147164e3181d200324f2c31302362792717c1910066161c20d4e2d83c225e2715c4c3024e02dc5018d049c530cbc11c8cee986f1bfc61b40e781ce03ec0064e27843a0d7a712c15d016d388e22289ff007530d6091850f186a0032517c6dd04c228bc4e94621805e1882710c0e9007e07840a5402184c200844e98350942f106450b4e1f8086013c6774e1d8e12305270dc4890b113866130834a9c2f01240a84e1583da076c03c4e13872e0f4a708c04317c703a45f149a9846e26a24e6c50f13992dc60a6815302422dc2707cc830ed13836261800c9c17078403c4e098d6a1902703c7071be50f261e48b14935b09644d64e05847a01640194e0396c637ca025c04b199d33b60258078999f07840a94021808609841a5835119da008416b8148945f195c5174bed80862cb40a782d7005a09e2506c66117d919261248423199d19063248a0d0c813806347862299db098467689d29bff1c145b1444b89c6112c2734dfd8cae17c451189d30dc137ee45d8653111d37e61e0831306a937de1c083669beb12742e24df3882a11ba4dfc74d137d1a6620a86990c4937c6208800c9bab160c6ea4665862619926f7c74b118937b620884e89bd71c2418986e09bd30e4c5dd4de7912e15fc4144de58592315a6f1c2491bc30e5c1a54ddf87e611226eec39713a9376e0e681389bb31fcc2d54dd7843e31e26e5c4bb1b95332e023840d1995375607b841709d1374e30783f309d129064bf8a409ba308743f249f1870227c26e7c4e1005e138a6e6c3e1069d372e28688d09b9315b42608b669b8f34dc4624dc58b8e11d42e44cf1913e33c441a4dc38202370618983509b7f0dfc3944da38722368a52ac6ed062629526dec24902020d2a6ddc1e316d936e605e80c90ed536de21c86309b6b0bd407e4db3861a24026d8c42509e536be0fc87629b5b017c0c74dab8056139a5adcb5b06cd345e1a68d17069536a60f183e69b4f16745004d619ac20c9a6d2cc6d0b4d368e07589da9b431c0c3944d9f897e00326cec59d1275366e1868a86955b03ac5564d99872230ea6cbc5250e2d365608084f89b271bb452a4d9184662b1a6c7c39d11fd3636045894a9b170dec1964d899742317e1758c5e848309045634b81970219226c3c75d0f620bb26c2c1cf0ed9360e1fc8afe9b03085c1994d4f846a353a6bfc4ef0c69348e69187889afb143c4924d7b87f218426bcc4ab09cd35de050833e9aeb0bac6394d7385d6252a6b8c301073a0cea6b7c7d705d235b6175877e9ad708845094d6986f60caa6b3c587185315cc2374aed817223e2171c2e30d792b9e1b98c2913023422160ccf70573343c03c428d86fa0ae4573837d051a0ae416083191ace056c1b1836b05ae2a54246818c948b2bb439c49cf81860d7a160c37d051a0ae411482c0857300244e7837d00ca0ae45224ae584b62b926b3c9c715cd27c6381894485c30c0454942b9851a00244e7837d0632019402e846f130223d42fd89f10e1606ac3f083cb05c20b8c15c867a9acb1c94246872680d3062c0c7809100d12bd62358af49ac70c341964d61819e2d826afc3930d2e1c0439449cf86fa057c38689b1139d357606684ce9ab702fc5c44b5787622d5a6acc3ad06c5355e2bf8d549817302c3184d558e061c9a6a9c21f16c1354614a89f0995f0fe46574d4f80be0b0a6a6c73905a61cd26a5c0710ff927c638589f09a930a2c15d4d478e1a35160af8366966b19cc59a4d4383ce350602c81909a7f15cc3934b1989862c62436c8bf073a21b269ec5550e3534ee0758cd496572cac0e94ae5863217e41148ae49a730df41b34d0b82be063a5fdc70b0ce60db25b3c15f16cd187636d861c922f031c48b469d882e1a72084c5fb02111a962a88af08d3f1a7c23586a48d3b00ac34e4459847a11625b5c6db1a15291618c8b6a945f28bc5224a6f8dee2fea0b2c70d02c9193e3278a6e99c7196c67143c78dce0f1a536c6ed14d9042618c81089503130c54049c997ba212a039c073139129663768a589a0b1bb46824bdd8d262f7269bcbc7109518fe2fb863e82c303840b04d358d9a1b4c60a88db06c934ce1be81910316017c0ae800c9a630e0c4b94d2f836a0532696c6cf083934ae0778239065d34a6147836a9a4f042c6114d258d821c52691c3fd044a1832690c01b01b1332624184a689271794327860a8563016c003803100460ac415682b506ce0274249817b02cd30761b681a9183906ce0d985370b752d6e1d6836b04120a5a0b2c1650636002c003846d16b633241b54cdf875a0a5a61ccc3909ed116632d841308b2337c3124d1f84c21bac6104d1d8d2e0b0a552c0cd1549346e1d58d1986260d3268bc6ed16a5302e2ce8599181528be32d8a2e9a2b103c50cc65b1431344e20c862313d217cc47b4c218cae3082688cb0b025201e2687c31304ba0ef41a64d0d87021ca2685c4e109c600bc056800c9a130fa41f582f303ad341e1bd830e971b193c5c64bdf97be1422682c4c3024e14225cac64f0bca2e52681c49b039e172a680c49b0b9133fe1be815d031d2a4632785e5152133f66588c6499f70fdc1fe88ec99f316744e586c109e5) (q (ReplayFast.packedGroup 6 0x217c42a8c6f10b11e363c688c30de62bc467a8a091a9a393a3c6c9e509ea13e436486c1096a109439a88910d52319418f83210f1a34824f2c8ab110e1bcc5788cf519ca30642aa85450d52252c0e78d008aaf02640bf8d2308623a4428e89df0b3a155c45580ed15e217041e9839713ca39624efc9df198228744618cb7106128761558335025e069c65a8c191d5e39343c98a1d01720c8436186c917fa13cc354842518ca224250eca1d072e25ec0068043029206d42e483d901162e824efc0ed1d360aac4f289df1cb33a6c4bd89b703aa3962748ce911d6102660bf8d2301320404091811b023e051c707851d0e063aa4660859d114e2164443882b0ca2071c6438a7d05ce0f4c3998927174201ec175807910860dfc4f049279ac2085c13c824904b218cc00685ed124d3306759885f111a229c41881c7190e0f6427a8c1907a60714364839f174201c4190831f0f6a033c66082ec9d673abc27a84f90d8212cc73d87390e6a33940e383a10d520f642e48dc51b193abe443882b038e071460c83d3073e313a04cc17f0132383e28c889c93eb0e7c0458c3d13ea252a04cc17f1a46026475785578b3a166475888a710b2221c4158651038e321c1e98397073e1ccc1a582490c661b1c2f583211722033c2e585571541026669188c102fe3abc758851d034e0aac65a8099017203c4707897d872e25f2707c9f9064132d619a812f013e2dcc0b081b500f201ec2e48dc507a60e841cf8c4f0eda2e843ef8793093a044c6374c4f9b8a20ac61e876d0a8e1cd435487d8834f21544108859084a19440e38cb50d521ab467c8ae1038a3714627409986260cd40978a1d072e0e841cf897b069e1b44006800f008605240da85c70b9237142a084e707e6106420b80311c1e02640fa81a703421efc1ec846f0116197c3c1876d0fb21e542598e4d09e9026603d80990efa0a0c3b787db0c9600ec755849c9c1f221c41588a50936321c7078984943b28741558043009201e41df897c9d63143c41481c707a60e5c52a4eaf9a4610c47488ea90a393ab62128cf89d5710942224ea98e060e043ab89449d3701240f081489d231bb44c58aa91d2138ae35288c282ff05fc71585131d463a942ce8e9b1d4f04045004ea58d4a22aa751ce43193a3a8635288629d37013c1558e9b15523a7e0a48e9d83aa382a74dc97b072e2b7c462417f9c5605fc2898e9982021cf274bc7251aca2cd42374e77870237dc1b2815f05220a4c2378061001938b66d388a68e7b3a5c39e4427884e18da39eca01115105fe7168e2b009e144c2638d23066a04bc0bf8e751d2a1674256873d0742361c0da81cf038e052441080b917420c843c98305022613d26c3c4c71cea16746c38cdd1041361e256859d09ea171c73b854106fe39ca39ec4ad0b3a361c0de81cf09ea1ce439d86ad0e79361e256859d0b8e17242a98d871cdf022c1eb417f9c5a38ac0278e6f072e05fa2cfc0b90b3d05fe1a58381132226dc0f0817f02913a4e2a083811c8139be715804f1cde052405c8e2d0a260e047498e978b3a22a20bfc3810d9a1b4c1a28df702fe39ca749c6cd0e721b0426785411c8139be0f081d5055601e2716ce2b062638b24dbc9b7069538b6289804f098e0d4412c8e2d1cea167449d88329b0f167441084f50e721cec1eb8dc51cde1be437d86ad1b0d38b67168aa9029138ae18984c71a463a4c71580b90a3a048c376834f072e10c45ef84cf0aa6208419083d30b8227e25efc4ab0d822f7a715c313098e147409186ed069e0d4412c83971a4610c4715800d0086287650e81489d2b217c64e88309d27131c28e81231d26037407483130dda0d4412c800c9d27131c28e84311d230c4c747c1230dda0d447168e2b04b23962746c5c107a53a2e185837b065a0cac0a08a47040e398a473c70311cd3a2604481d09d0f20a465b889e9897312c5d04e858d9a1f82741c7d70f223932740cc3d0d9539fe68185c70b8a1ce439d81bd092e1ab461e4e7d83aa062273dc8311cf310944134e77993a20c4737881e9ceb21644158c9d112939ce3668e408e7b30f43c18bc30f2a1cf2737cc191c9a1e543c98d891cdd39c617583d89cdf306439d83d30d5a073c3c14e6d877a0d2c16d8364964b05745928078841f0d5410783649cd715cc0c54d238dd6348c1308a47023623743758261148e05045584e6986f6276a733c8ab1b4e227a732c3d3038e390c4144e6386f6276c730c0df1cbf03bc0064b058aa62c126e1ce5d0d82370c27a4d23910222cc43088c70dd609846918e5b838e34661e983971a31348e52f8e5b0a3a131c6914e5d8b3a098437589cb0e6a0e5c353834d0dba1902691c6eb04c2297c2178c21025e0c4c6e0834d028e0e5c6fd83d105ce09e410b831f064e1b0c3638303060a272c4438d231149297e13086eb009e19644d18281042e0b9c18f83d105fe297a72dc2610dd6048c52c8e1906a2098c1cb82ff07a60c840da80b91cb3052472bc043001907160e28d009cab06e40e18768990f0c146434e5386fe2eea728c5c71b8a150c3eb4e4f8a8a155433087d098330e8460c4e4d8e7a044c05383209c9716746224da18d363682724c59d139633e453885c50df21bec21484731811391e18281129c8b3274721c6a5106935866b0831e9c831d5c3934e3f8b761422131c6eb04c5) (ReplayFast.packedGroup 6 0x25ec4db892782c20032209c6d1142e104c08d8349001a08b413c4413829e25ec4a941a38126012c376843301320cd40978e751cb228740d1804f0cb6116c4d68413001a046c0a881b51b0e234c41441a39cea39644698d948127012c36880991576068c04983bd0b3a013c6168c34877b1bb445440938dda1b3404c83bd1136229c44683f91c5a25a40808381132202e404943bd945a16744938101077a30d2516c6ed145a1b3404c8887112a0ef41fc8eb3150a0a345548cce8347012c67180990da22aec37686cd0346167404c804f1d661b3c1c08c3502020d1c500898f1132057c32d8b9f15d226b40064ce38132012c3688ce3157703b455d4ce380961bb43668ce31136229c446859d1d263812671cce3077b012436686d3070227bc03c82ab077a046c09f81431ced338e37686cd034616744938101186b02640a881e10d9a1b4c1c089ef1cda01e2493ca0109f2109444244598d9a1b4c4f781511cda382a0d1c8a5070203fe72085730b0e11bc34787570e49012e04c80ff08b2013c02581a3124e10cc0278c35114e20c42ce81c706260f4c2e48397092a33ac1a78457023637c261ac64d0bca30d4627c8d3106530d64158c19038e29f41e98c9306260e5c1a68b15049201ec3198733189d249e73a859d1cb2234c4148a01062604040a8834f0c3306d470941a38096048c04c8459009e370412480ff1316186428284231cb2179432686348097116402780991d663ac449380ed0096068c15c4927924e167402783131a1e1c0c1c089ef00f207840a88c2d8202280444e4927809e22541898d0f0e060e044f7807903c23a640a84459813210c4282892701fe026421885051d521162542c8a7150a210a22cc459145b217c42a88590c9a10942ce89e488b30c4c6878703070227bc03c804903c23acc0a98151017203a40808e85001a33ac1cb84590b3a30b222cc887114e2254421865107f208844b140ff8132116475680ff086628b445cc8b9105e234c4524a2d809e196c4d6845d08b6104c00689d30236054404d897881ff013c04c8123008a262c07f882f0c32217464e88988c33048c25d895b186903fe027812302a2186416b80ff19c6256c7264619809e048c0a8834f06961b7c4e9825d0a0628b467140ff8cb6013c091815106261c0c52a897905ae026c671828308be03fc30c80b10dc13ab604c84310a0a249e7568926834f16740d3885e9d5b0c4c2ce8cc102020d3c1cb8cf911fe39ea493c859110e229c415865114fa071c64382e707a63abc18983970e662c541a7807b0092046c4938ba088b30264756804f1d66116475883131a1e1c0c1c089ef00f2012c0f080ed02a23a6444c4eb1824601144c58e3088b3013c759865b135a003475880e908661162759c11b01ba053a758caa900893ab604c84310a0a3a3c74fc8a51172222c74ac59d1d23194421289e49d1f1d5c38183810e4e1c942b98b9e9b2b20a473d8e4a93cb36544f24e8b895613ca282c1230a093a16146800c9cff0c2c09189f504c6398273ec19b09e939be29d84c49c5738ac44d4e599d2a226a702c4ad0b1a29c20d9c1b306cd333e3f08e05199d393e0ad8e7c808b1bb4091850513ea053c02284309c9b0c4c37681230976370400682111269383e65b882a808b01144e940938626053c0a68e6d012601e2702c7e1051a00fc00649f58dda048c0a7814d012625e2469c1c70b3a0f6460c83d30b92371446989f49bc71bcc2ce8af10aaa15146728cf518321aa44a581cf07b2378604585c89b3b10440194d2395be0f4c0e388349a431a944414d059cde172266eca95135d32d63eb87f70d612e5e25a80a109ed026604c88c6971710944474a1d9b3a226204cc099116525461e983d1010e0ba459544598826381422c417f9d3605fa06dc35f0f4a094204cc0990616036c08d81411291036e06d8d2310fe02644a888790b3a287428c8877095a2e2c05c80eb172e20925c5c51910ee013c2ce8149036a32d466e8824943b21e418588750a3a1094079832f047621f42798b8d0d8209246f0873892a3348c18586ed0a1e144c1a78877086221d41cb8a1d104a154c5ef84cf099a02e41fc890110f9036e04c80db02360504185894881b7026406d8b8b12a2167428c8895196a20ac2a9815516e72bc445549518a3232d40aa8e351d0d05561bd89db061e398206dc09917160c2c18e8d23025e147426380f3065a0cbc10b822b046608e411d8cb51a022dcc2cc859d110e210c00688a51056027c25f8951038e05544c2849307e60fdc1fe868109ce1f642a0878f01b605c2680c8491172265c1bd88c296e702645c5851d061603cc197823b047208ac10b832d06f634041cb834f001a1b445b981b50b8e150427383f3130a22ea680cadf11223ab44554cb5861634ea5c5c30b1a461bb4287851313160d3c2188a1d1716165468288dd001a31de077832e97170e5c5c5889b110a20a473f85591d16227a5c5cb8b0e721bcc74588c297173a2c56f8891106a154c73f4a1d861603ac74749e589e61b0436287391bc618d204cc0991101155e02180e91d3d05fe0ea8078813305fc691812f0132383c2ab810102460c4c3c6859d1156229c379871515e232dc23f85c110560f641e98ce5072e279403d82eb162a3a1442149e58b4201c45c587b518ed1e3666081690f1a)))) (q (q (ReplayFast.packedGroup 6 0x1e25f6c14502fe273e1778d48936f2144436c37b061a0c3c4db486581be003207fc865193a208c60c8703070216241cf80ff10da088418f832706060c1406a864786be317c3bf458998320f441e982e905d61da43bf85890a9e170461e87388b132b3406a89cf05672d8410c831e831306240c580650566191c2c44a45948a20022fdc5fb175d2cee1b28b3b06d52f8e2fc8baf863224d23ffc59d073a2ffc36186c10df21bec19d88d709e61cec2e482d10c5e126635787d10ffe12643b64b89867a307c56f49df933210b44ef4b878de60e745788e8d17fd23f61c088fc970312b4258811496e7030c5c44b4386021b2c6b8824f18792cee0d581668c931fec72586490e750696381838101ba0c6c0ae8c1506d60a3c14581a50312062c0328c2895fb0c6c0ae8d2908dd090e3818381177615cc2c3805f048629242374abb81d60c3466a49798a8215444bc4a858b42291c541c2c70596301419d4a47811623a24dac22f136928b617583d6943b1be43978c0a94071b0c363830706122d0c39b860d0cc233ea4efc10113bd091611f83308003340c000877f067a300c3648e3c846308c412249df8dd20d0419e82490d8627e439b85950d4e2e020d9cb3b1332280c36f81b2938703a46d643bd81ba0ef24dbce611b1526b605c8888932306f46c2497d95fa1cda2f3c9850bcd25e64418953870225263818e409257171c74485c4877b0c6c1de4889861a362a1dec11d07790f2e18d83bc834b06941e540019a062fbc3bf876911121e4c000811491b3057c73548d3861a24d2464c0871bc1179e1fc86110992183423f85430d7e179c2f488d90fa61cdc16887a704a522e672589cb08521be437d8e490f8e153c3eb48a780be38ba44dcbff0e761be45c3453580be06440c480330a6a386a444c35f180612c419e80a1099d217e42383f9107d20c636587310c651e360ae8c150dae02da22cc867088b1a9443843bd898638921abccef00621392160c221190907d600d81f90f11011602288c68133090c5f1404b86160d1c0c182b8808b2204025830b01320114024834703ea1bac13082c0868f013c02180f3065e08ac11d8d9f19dd07d6022804900960c2c04c83bd0da20d1c06f811b016e053419681a102f207d21a3c6ed009e010c01a8459088a3a7c1858357068e226c006822b061e0cbc68080eb14f638da1a3c59d1d220d1a1abc895110e23741ab832e88b31bb4027830b04760cbc07588b311521674155889b127620c21dec0450092012c1858099077a037c08d897902990ef602283bd0095111645888971112228c457864d084a0fe422243bd80860c2c006898b027e2522022c04b061602640c182b9008a0ef432c88dd13450ef6459830b0dd6098473f8a4702020d340c184130572217c44a888711ba229413c82d702a60d5e05c80eb14c620aa15cc0f3065e34ac46440458132012c02286ed116622a444e859d140204040a780eb02aa38d2022c0990096060c02288b3115222742ce8a010d4a0404462898b1cc5011609182b900890d1e2ce830b110a24ec69d89528573262c72f42ab9d2a223a0d3c25919d617d41ab82148307037c08d814e8127038445c404b9166220402580990126069c1de81830dd603b450e810110be098437588ab15e234642a085c1138633d4131c6a70c81060e28281830202217a0c1c2610dd63864131835117da24aa049c04b0132024c0c189ad1d4604bc155859d0572013c4ef81010f190ae6155859d1322348c1cf83a1135a0ae4080811f198213d421a86c9064202e40a981b503ea17246e2807b15050ae60a780f101c225f469142ab9c1e22aa0c1c04b0126026415c86d1030603b427184e50a8215c41558043009e33bc6f9834702360d2400683bf845a04221a3c9df0b3a2dca155c6d101da138c0a78153068e06140bd898e8307012c0498099025e060c024804f08b20404155807903aa0efc0a6897b1551060e02580930a0a060c08089b71c551166282859d0f1a38b474888d283070ae404c814f02a2060c22c42b98096024c04c88a7143a047c5168049057128b650e811f01da054c0f082b8943b03b40a7814d1d36010c4e98978914f14142ce8e2b1d22234c02788a7020226de6f18e6691a7224435288848a0b3a9444a409381321bb409180450a0a024c4c58431009e234c4d6c9691323208465b886292d33914743404b809622024adc98b029e234e4ad88b981e20032453ceb3131638c40a7485f8b3a13d43608e5c8827195c4bf89a2877b0ef413086eb1cb620aa1dec59d01321bac0d382611b85012e04c804b034e098437588a90b3a370a0d3c2610dd6048c52c8e1913162fb400641a39132217464e882e8127011406e8eb08097068c049804b0dda10cc3668099077a1674209885f1042069c2f2864d038e013c2e485c7092a150422b83f30eae2ebc30444138b3a313c41881c70b9230641ec83d301160e7c5d0877d1ac21ec464043bd877a012a0e2c04f0825068e049804b0dda10cc04c81a3038a013c45c8413881e196c22d41c58dda07140d38858838b1bb419a812f0826229c44688310b3a07140e38cc1190e306462583d28827104c2ce88d312a7209c73d865113c9104e37686d10da61b3c452882b142e071c53e83d305ce0e5c209804912a6046c08f8349001a01e41168cba92a7) (q (ReplayFast.packedGroup 6 0x3522125c3ff0d121202040c081110106ce0fc8252810321b407f839d010206cc1e981c7070220820d9c0ff025e04542a1854f073a0f4c0de81cf0b822ffc6b8873b0df20b444a5411588360c0419080d504950206040886081af0e740d981a50676035c0e383d7022a172a20dc39d0b3a106c62140d78676035c19e41a58b4238ea08ac2c7148d04361e88c1b05d60ba45a38114810303fc1ce8001008a04bc6088d71020202042c4841b108639d414681a50f420434554800d0496010c11a805f0a82052c524818f036a057c1eb846f05ce29fa20dc39d0b3a1ffc0d188d71c961cec0e7842505df0b4444d408189d603fc1ce8001008a04bc04087a1021a092c2a08e731c821b5c3788a4484970e746b88c1116e62fbc08a87650f2a092c3c181b3839e0f5c04585ca821b03544ee88f2810313ac07f8c1102020e746b88301000204bc0408435009e0bbc50788470e0606cc424864d0bca093420d8765018612c40868bc316861b2c0e78a1d1a09106e06a8c1681030e746b88c110102283c423885f107e194c43f85e7044a10aa040c39d0b123012000c0ff0102000443b8857073a05fe268839111fe20a2000c0810002214c2688bcf0aa605fc28e8879009e16742568a01099e171c080859e82ff144c43a837b0c9220942a9841b10fa194c53180b91b021322000c00101fe02040bf851d086a068c42c832384660e3c4d3832282ff00040bf8233071e255a0bfc0ff073a000414c808102fe20840e3855312760f5c54285ca82ff144c040885501fe0e7400080450726114442e83f90bce085c4bc804301d2229c0a2817e800303fc04080010a3a10d41ce81a310b21e1447f882a8587237419941a3873a167445c8e4b0e7627e4317833a800303fc0408513073a068c000886d05851346187895704720c34432832c800313ac1ce812f000213443c2c3910c930c3461d44d19072215442e83f90bce086c1118765096202842684001873a04bc19e82ff1b320e741a0833d0d861cdc16889f90b42166418386c71072215442e86490ca600041fc8609140a153c1508c608c93215442e86531405068e1ce81a305860dec20dc23b061e0c8e7308332858723fc41041a389d604bc0b481a3058615041c08e4106461c045cf42c3873a2fbc16180d706761b241838309099a133c00e87648587073c68183d705d620fa06bc0d7099e1b045c087370f2a0b443c140d7814204543c887950f0a1e0c06b82d1003a25f20d1c39d09d60d0419e82ff0d861b2418389f90e6e1684168812f0e060e0472085410002133c42a80b91b15020607f80450102068c43b839d182235c447f837f02020924414828d034a2aa40068043046a017c1218033149205fc289841b081a1ffc23781b511b105fe11a804300be00cc0bf88a68347020407f8045025e068c161851d10f2013c2ce8b051c962804412864902220e4c1d1892b0a820a340d2800d046a03a402f89c3006629240af840d08dd0b0e14c8301008a04bc275851310ea0c7c10b87cb10fa0fe4533821d044a20941c9887f000a1d943d58801067e0e8c129828d034a193c006867d00be257c161487f81862fc23b2c76b0eca0d7c3ca811500de01b45f78cc50df22e4a3e5c6970eae239a228c3930d2e0c8c2b9858708de1bfc3ab895c8347068c28e804f086a03fc1ce8301010201146b8824905de1f2c47989dd08a2106e18e8e7508360a3455447cb9ae209241ce8435060202e406a841b08a31ffc45c88d7039e284220dc04f063a39d414681a5001a08d402f803308a209fa177c65b166105fe0bf841b05de29fa0d1c51309d603fc0408045025e32746088d71020209243d088fb13ba068c41383930f960a340d28e308347085c6b88c1105320c74097887f013e030c25884d107e60fe40d1828d1c2200324eec31d001e08940d18979851a0694006487f83f210ac00286530f46089a3e5c827051a06940068043046a229c4fb817e8f6f08d413e442b873a10ac037806d0b4206f45f78bff07ae1be417687b7172510ae08a87910f2a1e4c1af87cb049609342158769140e2ad23d0cd7118220a6418085ff11f607e41908c1b01aa030c08a82270f421e52191c7570e55020607f8301025e020443b8841073a0c8460888ff11f6028410c821f0f11020607f8301025e212c60f80810a3a21e421a859d160a392c5008111021e21fc43e82210646035432483a31256153c2a184cb0fea261430784290d023022324c59d0ff61cec324862f13b921fe2ce8a0102222c144128e4b0cb619241d18979125519262ce87fb0e761924317887e8103144c43a808110fa088432983f911e635ec30684c901aa030c34485430fe90206625870307460e941808c2d193a0c8418f833f104a0354061821704320e044bc80050ec239043d587690ae6161c129849b08de19442e585f31c0202046ef4c4b860230b44004c3587f2179a616c4eb025e3274190831f104a035406182190eca1e5408a897917dd307e1ce8588941f0e7418083d3064206f406a80c3182223ec08a8219141d302e32b88c096630e746b883d111f609241738b30980b3274747881e91b30e0446c45e78ca6179a07fc04510ce03fc4db4add81be130c08e814f009e2d9207fc045193a03fc411883b07260a340d2800d046a03a402f8a491ace064456e81d5139e) (ReplayFast.packedGroup 6 0x2e843bf87930f4e045c5348139019631b448a843d172210ec22084cd050e17bc31886c904aa0812282c5050d2a1e643ba479f861629ea3ccc1cd0b961e6404583d88f3307341cf83a111d20f623bac9030d291d9608a88608e03240c42d46958002206a324c39119b60f4a323c3910c5b0c3c5e94115822a220230cc2cf0c65134e34a8728807b134c2e5813b010a2f2421e849d007a1dd43ef45e78e0627122e0cc751ae5168663d81388b1f31d42c7459f97e620b22c7caef064215245eb45898f86100a258c7271aca12c22a3cac11aa628f2276c693051e0af2258cb270b1511e61ff84d288b3161c222c69b0e5104560008115088a204c44b889f039a2e1c1ec8e8708b20b9c1898c191206282423c867d0542085c420837d057a2934486828b0fd601e438689ee888b04540008445102e22d40668321166e1b2418183050a92156c1938a571412007c3038b6115b61f4c3cf8c75044d111615880cd088a153c56642b18d4a207208ac001022a205c44b80cd06420c9c56686c914ae007c5b082b117360f4c1ec813b01062e82228c6c10df22eda08ac001183204542a084511026073448183d9073e11e44a98829018a0c8409d83030903020c00a8c5688f30e740e6831f064e3164181830501922e841af808311921e445da813888a3000464e854f088a0ac44034445839a2aac4818ac114d60e7425884ec85630e0428241158002306408a82b1102620a40e68903190e0f642a3839f00ad0ac664e8b23159904560008c19022a204c0e689030e060e041ec85cb072e0e741cf82e7192a022c24a8867062637dc0af82b11082375c62c411580022b345b980b9019a035423c85891012111408a880c888b0e04222828d0e060c4c4f789e108a21864240458984321d842c4447980022b3406680d507021c0c18f8b610b1211e440445899b121622282c541129113b63648303060a295c00b835f15b61e443e08405087a10e42e48e4b174512c63648303060a2a9452b840106be1dc43c8803d00da2ed463d448186261c0c46f8df702be368423742b186261c0c4f789e100f20a3446f8c1506ca11bc006869b0562243223cc4451c811146592819100be0032222c28d0e06161c2b98afd08de0034349828f16350ef660d83bc871b03ac1c643bd9ade3182000c001118d0bbe60d8c751ae6318204cc04308320262022c01b10020284022426381e225aa0b9c2190c8d01161e883d3088a1fea000c045000221ec17788b5077a098c42d817311461bcc435839d15be1cdc2d285a3073a2bc44a083d31412021c165847f0cc2252a131c3bd00020bbc45a887b008a21ac228847911620c04379839d10022b7c0808481114613b436585e304c61b4462e4481897626645c444798de60e7423c880115be33942768b78877b0004177887b008a0ef44354263873a35c439b824904c511e6180839d0d9618b46b843bd912e22d4379839d025e2fcc39b894107a6021c1658bb116550bbe00083bd000221ec022886b05de3aa44168301073a23ec4008d7107a20f4c19080a103f20b1c0dc8087019e1d8a228c301073a143c45188011ae2043c088832107a20f4c47d801b088b0b1c0438dae88371b045e18c3c85df000417783bd90da216a188c31113390d1e2f98e0085df000443d8897008a21ac1ce812f060220046b883d107a60c8416380870326034c59542b9921220f20bfc4bd1865035e1688c3c8003000444040678d260dfc1478a49057a0bdc03340018002011406b817f02e60ae45c388ab0ffe071c55d8834857321c43798ac91576208a0b9c0f30a1e12ec27284e302e6122417781850b1e14bc56e830d05710bbe66b833283eb03cc15c84bf065e08ec714417381e6054c0a68043068e047449740d781ae01144db8d8f0002035c0b9882103ab03cc4444173800205fc1c8875702e505fe06b886082e7161407689450e561b5c38086ff02e32d7423740d7825e000426380d7073a0c041908d71182223fc47d80a103e903fe3bf87691912358202bc5cb192a022c6b087830efa1e643bb815702e205cc0678479053e015a06bc04510dd0006022800101ae219c43b8b87113d035e06b8001008a348407f86a510e2218c1ce83d3038e04361bc883481ff1a94438896906fa05fa06bc001008a348407f84451b1e111406b841b1d49035e2758445025e0bbc14c810d1d4208cc1de8333009e02e42288a9f0aa21b2406b410d873a3994608810d0202010c074805f046a38840ea853485df05fc1778ea1009e1a94228c83501d60ccc0a7822b0472068e08e800c81ff03fc2228d8f13a2068a215c39d07a50f5e05c833281ff03fc69041a389a2214a07fc44501fe068c28982ee877b3a8411983330172037c07580ef001a20d4413896f0aa2298441742ef9c863a8407583331d4208ec10b839d0d4a224461a88bc81ff390c0bf81a3021a010c074805f046a2fb407f41a38a3a10d40d1850481ff390c0bf80ff021905fe1ce86a50b122132086c3bd1d0903fe11a85348103057c2b989c28003020443b80ff073a05fc07f8001010221dc086859d073a215c40087ff0222073c6b88cf90e7618bc177410d873a05fc44a839d025e215c1808c1111fe04044148381077a0f5c420810d01420c821ebc28d001a2aa4021823500be38840a581d5836a07541eb807905ce))) (q (ReplayFast.packedGroup 6 0xc4c4478a55192222a41fa88c093eb223c646886093df1cb41e680010022204a4f3c115113922363eb8bb91c65093e189864d0ca63244446424d86760cf4127824d15352796381837b0e5127762ce8c2e938b1aa439b422f801a08bc42549c3937e20841be8838937f0de41bb881e926b2f8c49a49b79a0e039c4444935926a0c6c00649b598260d524d3ca0915e211fc2928a0c92270c34489499d99ca23a24becc7918b1192618986488f2b03343ca49798d161a0c3ec45498e162d8a257c549095e133a489c379122525ce3be87db093d25be3868df28bd719842f5863092d703dc0c8496989c6373c072800c92bb0c341bc8a8692af21844a3883292a712cc27a49498a4a12cc2794945881e196c131c98d04c630024a0c7031b7d24be3818e52923b03c46f64915821237ca47ec41901e213a2475c031001918de10c88ec87eb10941fa863691b3039407b800c917b160c2b8872e917314444fa48b18ca219344454183802205540898182914f22ac091881c91371bac1308354912f1bac666412793ce0cac196830f024e056233cc679042617f205fc37b061a02fa43fc0b51cdd0f2e09383ca90f7064c5d886c30679065e1e983d1010e065a0b9c21f02e5069e11681a680431bac01043c98dce0f2243cc6fd137d015e1648056822f1bcc08b487586ea23f20d3c315034d019e2358066841f0c54107486786fa2c9232bc6eb1bf9008632b802090cb0a3469945018dda1402040c37d01011e3618d878c90bf196466540b7862e02da22cc39308b113b61bf84ec909b0c4c4f748498a3230c241ec37713691cbe1be872e905f1c0c6fb482d8dce37aa413c5731abd0afe0f682be902f1b9c6fc46658dce1992406c5ff1b8d20261c2830e8fff192c4678ad71bf51f8e02482788eab030c39ac3050641168e02783130e060dfc4f08367123a168c64c80af02ce01e451b853916651aae6b0876306411696601833c822b0454462458f80be00cc0c883f30fc50a1e60883d311f21aac47d41158ffe21845048af10ab6045406683210d920c0c182832714ae181c00f858f0eb504562d286f3123e20cc008881b03ca1ffc4308af10a92156c2a08a090e5a0f343aa8397073a0e842e0886f11520c4c64888c110121cd42ca85dd0a36223c1438dbd0229202639986611d0628022e0c397073a295443745a58de61cdc00885bf0b4a0f441658b788b4b2bc42a4855b0de62b7c39b83d107a6169416585c111d51ffe0088bf3106615b442589970d2a22ea3afc6570ebd10ee119843a822f1be437d86c1022d1fae2be8a5a8fc7150453847cb8ada212a3d4c6ed14851e8617088a88f330dfc42547958b1e0fec4fe4505837614123c9c57b14a11e462bf85e6832f065c595477583762f9a2b6c30d06f20a342b64765952a35142374763803e2d822b6cbd3158e08fc006815d0ada33fc0c5806500ba26bc386872e8adb15b42be872f963a2bf2355c19300891a56186864986f20cac19689c112de0566016800c824b15f40c840b7824a056405b46478092054a31bc5e5084a12b419a86cb0c6e2e3467283030f2a1ea412843f58d7e0fd44f24637895a0cd44f286cb15f2169472345a38a3624740a68153023e33b2283c23b0561060e1858011118a368c53d85070a36013c0c188a9095a1cdc67287390d52168c2d288dd10960cbc05c8bc3106617bc4a545079116221c413883f095a1cdc67287390d5217bc283855d07fe13322f7c1c31459111e0458083088d055618585110dda048c4fa898b1cc1044e328830b066a0554748842502261afc1fac72f0c61044e2d285a3084a12b427b80110b7e1cdc67286a9084a12b46958113065e02e42f78bb682271944115800d013e0fd408945ef895a02e406f8a651786003445e894b134e070c516884682ab055445543f58f221e543eb878307ea27fa1c6c233071911462568db0850f3a4432884250e6630e208ace910ca21094399863680230a1c008872d079a131c08a845110b5167e17485c088a30dec1bc845080230a1c1e6872d098e045442d8011050e1cb41e684c7022a216c4b9859e802322d40088217056114160e4877e88a3167c45a4287850e1cb41e684c70ec90a1e2288903050d134e33387d0850f11443528287042e1cb41e68001103a192419983cd0e5a000422886a5103a23fc323880688a31a94143872d079a00041ce8397042e131c158845110390ac61868d68850f1cb41e684c7000204540088ea1050e0e5c1ce82b10d4a1146438830b08a222ac733859d020238d41a78379154634d4016832c88a30c2c376834f19d604040938a69001a02e40638239106a0de4199443b86660a345e9428792060ac206bc58709a500463b2837b0d2a1d9400881bf061a0f4c1cb80bf99a6222419580af11b9004600886950eca1c3c143886b073a10ec0e481bb017e035c39b87390b4e0b44355833b0d922eda06bc6c30d82114419d8bc301ae1cea05fc0cb017e04c419e83410d860c1c39b82d10ec510ee215886a850f0c2c1878be90659045e3f18a9c80231d941bd87750d2a1d9428281170a9e154c2a0839f07420e5c0e68c7105d61df43bb843b02760044143443b872e032c02a82878e060c341b28729050a19f415440118022311a08bc5050d2a1dd40e68e71039a171c399859d0b96356c1cf83a1073a) (q (ReplayFast.packedGroup 6 0x345a127c20f01960e5c1cc8011036a06fc0e681c90376212c419830d00ca26fc60a8d4706ca0a3c5a082a517d2093c159420f819607240dd81bf0022083c385870d08de11c42a383990efe29bc63a87d6841f032c1e781cd039206ec0df839700220a145378c7507ea0a7451882c5059a083c1bc883710461f5c3f685a907f728040808664841f0fd463a8a6f039206fc008820f10e60fec41b420f839a06fc419812f09d60c341b38b5306ca0a640da870f098e30540ad84a110d601e4373820f0ab91286186836702b6305409784eb16a60d9414c81b510de106e373820f0a0d0a1606581bf0836152c06583cf039206fc186839700220d9414284a110e620dc5378c7507ea0fee3ec877b07f60152250c54b01960f3c0e681c9037606fc0da801110660c341cb836506ce0a640978c1502b6128443488a316a61b9c518820f058a141e575800d00f21eec3a080f500b217340c844a1861a0e5c1b28285094221ac5378c7507ea1f643bd80550d0e141a2aec29717d2003457a8d4089431b941868d4706ca0a142d987490cee11bc2388a6f18ea1f643bd84a100a9152e06581c903760e6421fca6f18ea252c1fac55b040901964df87090e161c3445b884f106e11bc146857d00ca21940c680af17a10e3e45b884f106e2d041478d47182a0a96237800d0afa01945c24055854e0a9400c805486471b9c67542cb8cee304a065c32301950a76008839b169a09562d487d70fd90816345871a81970e3c1ec82cb00220bac1fa8a6f18ea032c38b871b0d7e1a2c34382a1053a28c457f819b027204dc6ad84670fa6004c10287ab0ffa1f0c20282550d6210fc6db40cb8a8e0e5c518819b0195151e37887090e2a21cc41b83fb8d0e151a065c1370ab629bc05c80cb18ea106c1fd84a10e29151e32488be8a0f192445744a195ee20cc324886e87f71c443ae877700aa0fea20dc37910650fee1868365050a0aa410b833087eb0e6c5378c7507ea2bfc38d847d0b3d0fd6175855b12950b2e19182ca871f0b241ec4323923e1b0448b424f94de32c4127894a859726fc607830f17f2334440f420594de27cc10288ec85670c344258a751175093e2ad83ff15fd092e3b18a3c82ab05540e4894a82ab167c1ec411781c60b0a043c7f50c19004608a8117002205541e883d3010e06ec430884b0a8e05ae174876882ab004408b839f10c2212c2a38ba10eea39c2008c1170e1e00442df829902d621840668a3d15822b344fd801f16c211ec3f385650a462f740aa416b837e031c1e983d902760e841cf808311d1045e38780110b7e04bc0b5824b1066212c2bf89e5049e0f441e982e9010e06ec4d681170b4e1ce2127c30d06f61c0c1cb839d19a60d9459a886f1826345a125c1bf07a60e5c05f416b85321e7c437856d073a05ac419421584ae0852117c2d10e6d070e0c7818b00ca017466e40e381c61e320dcccff00ca1cba0aac1551065060e00689c71a9d05562bf89408227044c02881150372223c0aa850710c105560698acf190e27440aa818313f60c842ae854b042e1f4c1f983fb0d861b1c18189a5000a23043d5865119ca1aa412886328373206c4f78051022a044c32d851b0bfe08bc2838861037234dc42589a9128217cc47841b982260f4c1e881c303720ba40c18768845f013c1cb839d0b8221bc4548313017e3244430843301a61f3c22d41138226045402889ef1066212c2bf892e8227045440d805113de16fc11783d107a6044c174886f032e254439c8193022e280405c88a9062622e2117c397073a21bc3818313106615fc1c081d381ae2e9c3b2418381a61aac4fd416d81aa087c19340d185661d82028c89d00a222ea037c28d13ed0146068806f00a227bc2df818307a20f4c043816d10f61b0c56c8b2a83070344037805113de16fc089c3d310f62542068c11500de206c068884b0646074a068c051022a01bc40d89ef0b7e060c46080d1111e044c0e9c9d110c1044e02786590a360f441e982e7036a0a0c465815281a30f441e9811301a1060e143886107a20f4c2d181b5111e146c027815301be2374158416d810e1cdc5d882cb049d05ae1e883d3038606e454188e880df21bc03788ba82ab034c19340d18372070c1fc86530b460ba472a87870ee6110c711897301a22f22089c3f914ca05b4538406f80a227bc08a881b0e1e16fc089886102aa05ac460875514be37ec44783f907a20f4c6428087043a08941108adb0f361ec40e9806f05d905ae4f7883303ca16fc0b5851b009e26cc0a98101024602e445484ad1402045c4e28bb682d7193431389ef111e10c41fa88a90dda14440918a6d13162cb4706415590c2034c1e883d313ea0c9c19081c30372297c11086c3133a2302089c70f0b7e0c2c6d18833045e17bc1e883d302aa0b9c174811311820984734889701be04fc46e8278822706e43be87db0226060c250841b187a05ac0b6824a845f212c1c789a1047e258411745a38c9e0a845ca424f85da1e740e94051913a0e7443788bb13de0e5c4f3881b017e093c2d1886106261c0c1cb883303ca15fc1c0836513fa0a14110831f064e1d5418180b901aa1d840c88ba100a20bac15145a3872e281c06981690a360c9c11085a31095281e1cb8a03817e2182127c397049e21824fec8331096079460a8b4113ef38c4432424f849e) (ReplayFast.packedGroup 6 0x141c230868b1a4a049a283c82b1296042c37b84b31b2e13d2093c82b02161e0c09384f48837141c0da81bf083615e441945078a0e0f4a183c1cd07b20bac174890318ea28c40e6819f032a37142e38307019202f42a286368a0f1c246ee4505852e266a265c1cd07b20bac6398902882f0dfc47387270ade2f72008c37d046a017c4e784170b0600444018191096301cc03c44938ae2342a023c05f008d11e61be805f00661a7414782ba88831a44557443f99d20032205c40b08dd10ee18b8b3e8837142c3d94047808e36721fdc233158e2b94073438f818a349a1aac22d04f50d36675800c8683001444e41d38dfa0e0418983c103a50cae3e986f718c90b365b082cc860f0c7c62c86c30fa6151438b42cd864202f406842c78bea2baa127c5411b95092e6ba8c70844f0884249418991f6086447d821f18ad04361128c82810f153c2a184cb010d02460c78091031502561e1836505be1d22008c041046a00ca002c227000a06fc0864005800a004412782c70496025406681890bce0042163c8330f2200420c4c541159902560088005031202543a58700812b0624163809510b50b1e0c480110f222082125cb9b021906260c4824a849f240c5e5424b800a091648188b2841f2e7c45d418980221d2c1c7883280232314008800510c2033456083d10d860c0c18283d30376072451e89fb0e2a092c00f86070eb5049e3f785a8824b0494437410d800a0f4a02ec3c106990046008810d063a00141e981bb041e270a008c0110616017441a89c111ba0caa02ec011000a01741e983d10376049c40f830b11c9017631689da802301740088871021600145008a9306820f4c1e88307058e06ec0e481cd1b4a1412008c05d000a00441e983d114de06ec0e481cd0312049c41d843b104506260858b4d068216a41638b7680bb1c24002824500ba19f41668189049e21ba166c3c3000a0b3441a88ab06aa240c45a43558dca23842d9873f1b9219bc2378487091a177a166c86f0cfa093e00283d307a229bc38d8715037607242ad86c30dea0cec163894a80bb0174122418987a607346f788b4812b0014481405d9066231400283d105ce0f4c0e681bb036a0c34263824f024e23d4422828d012a01744868be911c60622127c00507a20f4c0e481bb0f96092e53783f518ea0ba44a5424590660c3460a8245168202540064245800a0f4c1e881bb0392073442582e9087e091445a420f87a2049e1fa8a6f0b3d00161138127019a001410784ad049e06fc0e682cd06422b344fd8bc304961f9c2b2852507f50b3609380cd058b0c84180886e841f083c3818127019a0e5c097824f037e0b143a589d710562b0c190886905fe1b9c65e874107020d941b3867716a611bc1aa879318250b1612781cd11650ace02f8459053b11bc11a8a48849f0a7409380cd00220b32107c709000a049c1598335083620d412784ad041e06fc008892d05920b1220dc2b302d2093c09380cd000a12b41078335072e00441908acd0d8e0c0c1828a3d13f62f0c00f824b15b61ee43f387c107520b4c16782c907b207342b285251402040470c88c30c6611443028404849f0cd40028127019a004412788b5039a0b361ec82c9032a0b1664d8aaa849f00144558397049d0ace0028871053b2b0c093c127058a218414e82b30dce1c0c1cb841b059a1d0a20dc4ad17962e6441942b387220acc1cb829d1166110453480b913b50a7620d84ad072e2f2c43781cd1732042c09b883301720e44186829c88371c0c1cb847908361b4c2838703098e0dec2584507974a0e443928b351acd106e38183970e861d042ca8b4d0e0621ac20d893b1045128633b82df0d7111e623c8703094215ac47744a18da61c0c1cb837b1d2d11e638183970e8616545a6886e88830c2c3738a5c88370e445d287250cde359a1c7c3911aad0b362ca8ea7126d0b1600288c485671d2c6ab424f9bde2752093c397000a093c462886111520dec1868126849f0e5c0028245118a2184437839907360c341bd8cd31166093c05c80c7066220cc152ce1d11b9093e0e683d9002204ec5d480830f061dfc3f785ab1276171c72888330a82197c0af89e5049e2f6a14ece1d050b2374198424f849e153c23c424f839a00441ec813b1752020c3c1877d129623a43f787db0d0216ac2e4849d088232ba122c7091bde275445442278022231a032c1ad0a7216e2002c065019a0c8457786c306060c142ad8a3d13f61c5400f8607000a2b6c3d187c1080a1e54113420f833e39f20cac19517a90196032886082ab29bc47641259586218207acc7502a9032e29c894c812b03d41224065861a0e5c00880cb036a06fc0e6820f137e01941b2838f061a0e5c00880cb036a06fc0e6820f00ca26fc1b381c9037604bc1278a31058a02542758b53024a19944114125861a01944df83651a8e30540928b41051e199414e4125861a0d9c0ad8c1506ca211420d883a812b06d40df81cd0022019418689bf06ca131c09780951736207c411882b051e0a9204ac30d00ca26fc1b283670e1e351c60a828516820a3c14e87e100ba04945f4800d032208fc5978535012a2432092c065061a26fc6a38c1516820d94147829d0fc20174006846f01ea0492152c5b30f76324435c429d90d611bc5fb87ea850b0c34422884310761b942d987490596))))) (q (q (q (ReplayFast.packedGroup 6 0x144471f42e38c4e0b8a33cc6270cf1128631384a08afb15f446042a5854a2302093c12711811d7e3af88c08b9b189c2e6464f8c9e2302457c62717390fee1fd88c0914724d4460489b9136230244bcc91118121ee68f88c08827104c4604873986e2302438c933118121ae51788c08caf195c460402180422302320c6411181217e42f88c090d32904460485b95ca2302226c44d1181214661088c0909f2d3c460484793562302422c9a3118118fe31f88c090872bcc460483b95a6230241cca1b118120ae51288c0904b2664460425f84be230212dc25b118110b621688c08d6b1ad446046b38d6623022fcc5f91181098613088c08dc71b8c46046e98dd2230232cc65911811bae37588c08cab195446046b98c4e1ae2321c6431181191632288c08d6f189c35b48238c4e233a31dc63b118118f631e88c08bfb189c2fe45f78bee23022f8c5f1118110ce31384328cbb189c32e44318c4e10c2377c6270ddd1dde1d887090eed207e186836f12e1064e0c983d28feb15dc6aa47eb81e6358a3f3c36f1b35168620784e68397072c2d047e38192305a3eac74d144d1ede05084f4808301043db45b786ea070c1f582fb130103563aa85b681870c8406a80c30b6d18de6588c6711f223ec06780c10c6e08742b088ec8f9f23f4490800c8f9724c41f647c1818a19fc342869106420c9c181822511da1e562a68aee8dfb013c091879512ee385235ec6e70dfa0edc3a687428cf70e243818b6f13c2385226fce1516dd136e26d84df02a50b8e2368b3b0dba19ec17186bd06c601dc51b47b987560c4c1b247b3872624a2192c407003a007c19247b1845a261a0a2ce15028a25da0e2c51903891e8e1c48bba80d3057c034479f81aa27ec00f8326835306a449845b781a216da3cec8f31c4e2f623cdc10d0fa51e562898b068f2705d429f42f987e20fac17c89808f2314644a2478d871631f23c3c375198d1e0e1b983ab1b511e060218ce086ab09641aa47658976143c27144c9859a1322131c40f0a32098a3aecc1300b91c4e1908303064e073409b813b07a60f640cd8083002a379202bc559190e319c02b443d8aa21c6a202c6f70a8a1c4a0dbc91304621a7a04ac5b90129041e1868b56810b041c0db8136802f154c063813b026e25645d48a9d0b8e1d9421e8085020e005c23984050f821e043be875d0b560e8c3ea477b85e60fa2200c40100791dde3728740847324f4187800d047203ec19947658aa62a32156c2ad05aa0a5a3b1c3f107d60ed4498474b8abe2d4239fc30b0e7e0cba259c4b311fd1cfe075831711b91cde18a82590fc60f2218bc11b062e3a6c1e4473580be25aa388c37d0a7e0632380c4c70227001408946ab881e161465f4481974e1064514846e873f06fc0628a7306420f641d0839f06060c9c240813a850f0e74143469d821a316220dc31b02ba106a348c0bd0e6905563aa81548c9f013c32c827e8c93149c36546378e361a1c38b86f518ce329a316c04f0a1e1bb4091895a8b6f31d41fa8a6f0fa5000626084ff144216dc00041c387e20fa40f68980831f057c0c78b2903851876204846e8c0f05fc23743518dbe12ac56a83508c0b085c11089888bdf0de441245eb8e1625ba2f3c6f50cfe1c4a2e6c70906ca12843a045c18e161b822d4c327063e02e43638dd28b4f1bcc56f8737134e0f422c1c59d09f115f61898c8e80bb1b9c02e456d8e2a1c5c23f85eb0d1915961ba8e388abb1614686454f98ea152e38d85550fa5151e4c08b348a7f0df40eb828b1ab10b1e3738b59078220b41638a0a8a6b339c31142478616240208cc70b1675037e003800b0232091c06f81488a0f13d42798111171d132e30e84e6899331d463244b3839a156463882c918ce1c6c38b8c4d0b9611dc37a819f1b19021e1fc865312c6030c06a808709910aa63438a3e854b097c704424b89ce37fc70386e0848b32c463a8846837712f42b887070a7d062621286510c69049e25d850d13bd014e437884b00a61cb425985bf0375014e029884a81eb11ec30440538682049c1e680530eb102ee6a586b080a7142c25d85b312ca040412584610a0e014c0c4886080a7251c02981bf1065014e18e850708c2092c09c813712ae004c05d877f0eda319c601835f01ea25e419f81ff03f2014c1544127918a049c1a0872d048a20ec435830710a2240c63882e905d607341cb872d1462067c48582a510450916093872d048a12cc42188450216073429a44b38a0e118412584cb0965141e1cd8be08967141c451424b839239c2122c1270dca0914259854f0732092c2a585468a9f118448183d30a97216c1668774848b049c1a086e5096609141cb8547054a2e6a2a3c3d91aea22ca259c845120631c41cb8c7311921c245bf4127824e231220dc091135d0a961bc82a51225049e1a0841b024e12cc41d883910860c04085832101920b8419f88fb07320e6c0fc8c57039214d2259c5bf0e5a21bc0ddc5470376072425988a8859b0b3410f8c588967042c23084b2824f0d0420d884b0b7e1cb42a5886f039206ec0df81268a9721bc2a3c46107b20f4c175839b0a0e22a229ac13907b20f4c0418399073623a2093c5bf0e5a25740934507821612ce3c1876d0fde141c38b871512f212cc29284f48a0f1b0437b85a909e9049e093846187320ba41e8412798ea) (q (ReplayFast.packedGroup 6 0x27243dc886f004a32b4430402b89761ba43704025927a2a1c59d400f918e19f4440800f004a19c43dc886f00560dac1b1830d072e0eb44c083af10c202744628aed007e22cc01c881b194a20cc1b481750a82041201cc007007100fe430886f0dbe001c483803f0206142c3d041039b9e15041b4409d804a19c4007802b06d60c3443082ff013900e670a8038813b11b41078909139100ae440800f004a11b4003802b013a040c0b381a10232041c05c82ff061a0c84430413791662f043fa410786ba200c38e83ea8207161407b8104813b11b401589c9041e001c33e83f30062104408189130139040e2368119061a02764308221111e194c308402b813a1064018802b0d3e0bd415d409d8cfa19c43dc886f118a02744308aed118e1bcc0038103121e04164018d430a8d040e462846d02322c5c4014025801e22040128094813b0024003830d01ce0cc4118823f0d3d0096003870311ee35543dc886f004a26041d783e1020e350c444883310c22ae401fc81b007300fc40240258e061ee4083870306ca1b7c1b188f709ce2d7420c8031005611bc3508163151e0aea007c009118e220433980950e0623dc6aa8bc10ea200e418983ab147606dc430810308de2d7c25e8b031b9e20cc007848109ce1a84015802508220a2c157867b094a147c03c881b013a1bb40e080c517563732007c3ab062619cc00780090cfa02e4078881b038204dc08081910d2e2f1c145807900f6225c68b89b91046284c2f282490dda087431988a90d5a04120c8c977052d040e3398009000e11a434d8c13052e01dc16a8167016736a468b40398ce623dc3818009000e19f401c84690922122c34d820f1392304c575829700ee0b74081816706ce334c40180b310c1040e6aa875101ee37540c884e703c61b6c3688acb111211346b58860807319cc47b846f097a00e441980f71b56124a01cc67311ee11bc25e886f1aaa1d445e0800f0cfa041c24084e711761a841f980310056104414582af158e223c6fd84a510c2182435f85e90206206c0628038820738543a3898116d900e60e081370276040c01c879d153608bc3fd42c7858a218215ac56f08dd06de073832c820f02cc07d886081672bb44374095918e336446240658cfa220438483b1016621bc26f80fd00ca1d343a788c51166041c04a83670dbe0c6418d800d036e32e441941b78ce603dc5ae846f0d460adc24940958ce622cc1d88361056a38746a3815b08de1234248848b012a00341468291036e075c4308aed032102561d88d470e1203dc6a1807909ce1b4425d8094856b20cc46285591589041e3a688c507621c2433e8b5706c61b4c36f83190636003415a87490cde041c1638832820f057c08342b596ae0c6c18c800d07620d8c462867d035a032c07b81751222200a0bac0f7083200c4012869f151e11e2032c0fd11020ec4384818700ca2d5c1b186d30dbe0c6418d8743001a032c29c810781ee05c2032c88107621c2403287450e861284371406591020ec407e8107030e14e40d6846f091a122c0328b6909d2032c0ba87ca80cb22041d88107035a01942e887ca80cb22041d880fd020e14e42ca83610e1222cc03286e509761ddc2e682df056a20ec57542b597ba0abc46283ed036a075c4858832820f0ec40c38709131e0d9c40f8741020e0c6443082df1aaa2bac46283d7055e0adc45983ed0e2238544198ca51035041e246853308dd03f644083b10e1203f4430830d166a041c3ea848d03032c9c2374107861a041c15a818107af0abc1458734856b2314083830d113a19f4459855103020ad41eb8cb2830329dc34f40fd913a22041d887090cfa1af44198e1d118223140c088c31682003402f871102b62a3c46588b30aa22d2c07e86c103c6357440d48cb83d62c82461c8c5076219f421e88b30e9e07ac0c383ed0d461244243818d0bbe06b449848c187621d340c38d551173123461446bd91020ec405989d110dd186e4e8889c89bf22041ba88c506de21841b9883306e2212c1d880b310de19f41adc8fb11f22adc10f80c101a10b1e3a78cb9116502ce4408313058e0d6c23680b317f50d6e1ba83710dce1a8c23480b30c36266a059c3130e120d6c0598c1d0cc902ce0598664858f1c244408a3b11720a6416388c50d7a14e44e442c791022d6445c82af0e12278439a88b309be0b1c4304735920e2c8226fcb59110222e415787091682278426f881b06262cd46528833160638740eb846f001a03f42468735113922e65ac8313166a1b9c30dcc131a35137e189805d166a2d6460982db09bd0b1e373831306de041c6068b3518260ad44c140698e4e07dc1638bc1177a1d34394820f097a22ec51486170dc2103c447861b08d212045e380690d7620cc062881b0eca22a4217859d11723a4437748b984b6190a3b8ce910dd50b1e394820f0e4e22ec5e38d3711021dc44b6888108d2120425e80691066321c06280cf06be206c3b28517115222cc3ab8a7d058e0ba4175886f11ae1dfa3b8c729041e12f445d8a290c2e1b8469b840f111e0fcc2348481178e0c841628327060a1bac16386ed043e01a41af8651118e22a44198771073e10947114069870201a21a3c8bb113a0fcc2038a29068e11c423748b7818a308a45accb10d22328c4f987170e360c7c3f186f71ba1189e3768a6d0246) (ReplayFast.packedGroup 6 0x114457c8a910c6227fc0ce82d1140a02ea2ddc5530e3514c61b784d0890710d41ab8ac908f110762dd841c816f046c06e8e9b016e01e200fc01f003a0c9a23ec37915c511763aa8a6f0e2e2bfc38d89f30dea11f418f80c307ad116e233872288271174241845a8043008408d84128a431944615450993020d921ddc595127212c2156c6ed0a7214bc26085310a12048c29041a184460ff4306410f884a19342f286870c121c5465886c10dee33ec08784f680e70c341f483eb126201cc0d0870b06c628cc18782ac83e70eec4de893103e60fc22efcb0b03e61d8a0efc3e907d6077c49845dd842e28fa2edc3bb126113fe25884fe8bb31ba421685308baf077c0f9807882bf2f2c0af45d58d0e284a2e9c6e509621d0a2e8c7090fc1173e0868601060a1b2c05283208b731bac2dc45cd8ff21aba2d6c47f0cc21a320afc5ad0e4d0246386815f012116fe25e853311a116ee1868c7686670e1419945b984c221c229ec3851305084636686d9042114ee29d853d0dc116d611d83108ad307c40a645378a5e14dc270409b8ad6026c2b445b382fe138c2bd846684b717e412d82ec802f070400b45b1879a36d201cc1ed007116be28c891c8b5b119c6f345a78b7e1d4a28ec5bf0a3914862df85208b1716fc2c5451f8b7e147a2bfc5bf0ead15f62df8758895316fc25444a58b7e12922bdc5bf0b7515e62df85b88aef176c45945758bbe22ca2b5c5dd116515a62ec88b28a97178445941ef83de22ca0f9c1f3116507660ec88b283bb077445941df83be22ca2a3c5ad116514e62b588b28a6715a445941f183e222ca285c50b1165144628888b28a37146c45945178ba622ca28ac5d5116513ee2eb88b28947128c45944f18b6a22ca26fc5b11165135e2d788b2896316cc45944918aea22ca246c57b1165122e2bc88b283cb079445941e983d222ca244c57f116512062e788b288f3145c45944678aee22ca226c74f116507ae0f588b2883f145445942ed8dd210b432242cd846e1d7a126c519049901b60e683d9120601b438d87170b96325445a86f708ee0b34346406d839a1c4c064869107b2240c16485550a8a0cac3b3846711da2a841668c590fde1ed43fe81f905da1ac40368083119218e409c84f10b55101e658854a87db057c69c43a7892e15542e5413b8d2222dc06281c1064204ec19388f90d860c0c00a83ed176616744e58c7b1a9a0e9a1f6c19519850f860e683d905d61c4c064897c87af1e6c346404d86e201321d7c6e30e850bc61b882f105750eb670a825d14a625da1b0c3130e120f1c2584091812226bc0c5433d86260f0437385cc808b0c0447d8321008a0cf20aac8fb043a006c65886370f121c6c2ad815486bb046c3324353818a0c8436187c10e290cc61ce85a685f31bac68d42df818e157c65942dd84b6193a16ac1ed0c8d0ade0248282855f101c71140d58f3e035202ec6bf0c6a0924189805c852f0b4c35842918912121422f424d881e25140e2822d047a10cc00684bb01c2139211fc40f1802135c27342318d1e302c423422f8e060dd43c383ab14760fac1798a2a842b098432b84bf10d1084e1f3872107dd08465858b14811f0964675835307662c2c4dd8e15011e025c3a3420d9c2a05420e1c5f90dd60c5437041b7817228a20c9c62d086224fa0c8c5f70dc61a3c605875f108e20e457488eb097e228a0b1c63b0dc61b84505836706ca18f435a8163055e0106020807882eb16140e9416596b219e4416412793020d9a08cc3750385041e58583ee820b0f7c4988103823e0d2a07ac3e706ce056c498409589f63882022c193008901a612f8078809b0be40e181db151d00fe18c8291042900e617d8746804b019404a800f91020194007802513621c0c35d88c7007201a401f81030bf224f4006403f80d217fc36d85e311ee355409b8703136219f4430804d001a17f404f80f506d628ec1b3886f072e00fc4548a811036049c3fd888f1bf6182466f8bdd056e148c3df87110b2a20cc062873911e607e437c8cfa81eb00343f880af02e101362ff820d0422084c2fc836513020f7c13d8279009a1972034c8bb178e083c2fa8165001900e603288c71102003c01288f7026e26c438186bb007222ec5e3820f02ca12f400686e101ea21840348105066a1ee45af86ed052222a403c859d064201ec36186c90e72353427a819b074d041638182c500d302e403440f59362309201cc8f7026e1c0c4d885ff0072206c07a8861020600ac454859d020e21bc4ee810b020a0e8c1d284f90396122c20f8435171d041e38187b9036e08244c141058b3a16fc4ee810b07460e9427c84f503962e3c25584350a3e1382081c9b10cfa2e0c50940f590361c0c4d880f5053202741cb8981075601ec437830105c21f8c454824d005503d647b8137103617fc381867d10961a84110848b142600ac454859d01ea21bc1d58a3b0f721bac5a989b481eb23cc08580b91af213d201cc8f7026e1c0c4d8867d1516218401c88a901ea21bc1d587b90cf602746098221142615f207ac67d060200fc1cb8909013b26c43818367109627245a087f0807312ec01c86e0807f167440081110ff6272c39d82490d7e1b0437d86f905a213cc211862f0c8612643e8864b01ea171201cc5ff0a1e1ba455e88230bca2b42012c9b108da19c43398095041e))) (q (ReplayFast.packedGroup 6 0x1b6c26084bb09860034427889d10be001423780510d66231a0e5c5f716d61764216845508dd06ce0a5809301f6216a0c6c6df109226c207dc24d10450366400811112a102261078cad139101ce28d8b0c80071674039830100d204bc04484c701f633d465b8003073a0e941d1892b0aaa151418f83211412006c33087d90f1e036405287b681f702d44624089816a2314352889c80d301cc00183a3074a16740c68cf50d4e01a404488130216072c55f84f509f201c412486c5084618bc3d587fd061e190a044c6a5031901a60c68cb70b3a33d427581b300d210d428f84d280d301cc0c68cb7050a000c0d9859d19ea1bcc180881101f602242a0806905721364365881909561682034c59d03660a144088003031a33d465b80fb011215041ce880f100e01ec0e885450de60e8c1d2865900d107462118e8b089501a61b986a70c8607442e481b50316056c03441d186d2126207dc3a3074a0e742ce80fb03a22b846e28336850b06cc2ce818d19ea32dc00184eb02160cec27a8435092e12ac28f8c5a83672bb4039418d80e602d400183a3074a1674275881d02162d341c781cb157e13d427c889f00e212ac36087ab0ffa2ff419d862f086a147c0c684e3017206cc479418d99e2197c35740e386de29da039c59d050a2d34001818d073a0cb42a480b5072e311450080730202220c41a881d01c623745564285865a063405a8003073a0ce41718285021601cc2c142e38a922aec3f58828850b204c4ae880680e7167467a800305c61bcc0c6807301f602242aa8545067e13bc36582850cce3024214433f867e18bc21487c70fae0da633087148677167408581cb01f613e219cc883106a1f9c44f432d831a02d4001839d06760ce42ac8883113e0c341b7832d017203cc693881c8673063419d80b500060e742ce85c703820ce467a8883103a227c186836f15110ce600183a50b3a06341d180890efa1f6c2e381c10b8a0cec2758073073a03ec2c184f315c20ce4362849d08c611dc24c83690866173431a40fb8b3a0b8c1d183a5171e0ae4314862f01f50cee2ce800305c60e8c1d284ad0aa6311426a84cd0112171414284731d0101ce03986a50b1a0cea039c073016a000c1ce859d11060dbc19d85531c09178e21b85c48b1b01cc05a8003073a0dbc65b88828677227403980b500060e7449e8cb70675134e2ce800305c61cc41d184970a8215142aa84e3095636c426986ca80e71cb405a85a700060e744408549072e01ca2a4c36f0bdd063605a8863000632dc410839d10a61cb40c6449780060e8c1d2839d0b3a0da42e380890b8a19840e884970216254c4a5450785e6385226cc59d00060b8c15c864d01f60ce431784f8866f16743be876d12961f6c3e686a9093a10a42e48583021607420c6c5a715cd02d6001839d1102000c1cb839d016a0cdc40d83a3074a16743818375031a171404480710ffa135444e80250e5223dc32f86af17fa1b0461e84970a0d135604484ad099a1634283418d86ea1c0c2a0818d1066154c44e80250e5106360f183e71262178c0ad89b10316009c0c640898112171a228c5f10c3d0dee2b385c6866f167408584f90846000c171833f049202d427a86c117fa1a9c32183a3074a072c03887fd0f561b14187c25303f2192c35786610c16302c45d40b58006167405a810b05c613d427c833f0d8218bc5fe42e38d920cdc27a40fb81f60cfa15cc59d0d8a0a1427940fb9afe20c205ac0fb095a1cb419a84eb0dde000c1ce83970b3a2804725845102020cdc14286cb0de20ae4430837b061a29dc05a42b9960a21d4440881b111e20cc02781e302920f9c07489b10bc50a1635f862b17f903ee19a8003073a0e5c07d83010e061cb427586ef0866167414282b911020dd440d889d004a0714394888f11ee36c42558548857322041ba889d004a26c411e8d12850b1cb437782b9050a22ec18d83750e061cb444e80250e5224a447b82e3051e242442542b9857221f2142c28510350ae6381857f10ee105c15c42858e060dd41b28367113a009433c8b7d0e521b842a084d909aa34bc2e340fb80060e74396833509d61bbc1cb830f0bfe218405ac70306f60c3466983650cf21b8405a887f01f60a12187c86106f60ac4444830f0476039c44c45cd8ca219342e6882304760ac451988828b9b215c4058855038a21721c8c04f0a32054a07dc0f301f60034404880e8677220c46e8a3280ff23141c88860800727742ce88d513961cec4fc81110d821bec37c86a7067613cc12482d1084618bc32184990c96171403f877d00e2141c61e876f0f5611ec224803b0006094a03fc59d13961bec39d86f911aa04444fc833b05a21b04279862f0932171412486a70846190c32585cd18f6112423d87d080fb01f403f85c8811302242e245cd8b3a272c39d86c10df213cc21487c90b99177e5e085de8657328433f831f190a310419542f984c20be20bdc17b0a7d18e638a86c30d7e1bd437b83210c121c6c4b380c108f633ec64f46378d0a19fc6338c8707ad05563f2815485fb013c44940b3875602cc51d42d98cb6263210ac6eb04c2195c2dc8c0b042a21ac67b84bf05b2271c4bf82fc8a431bd438a86630cc214822efc5df03bd18463768b0b162634422fec36f047117a62a088d08bc724c417d815b024d178621285e507f2) (q (ReplayFast.packedGroup 6 0x10941a8404780c2011444e88bb1bf6328c42580471066122c0f280ed10c90186022889d00c20794076807280c301844378067008a22740108ca311750086027862d038a10cc010406780c221bc4198045113a212c0318047117608dc3c8404798a6089410e804680c7192c07d804f108a32a411a8229001901860008045113a018403184b1118e265c578824f1175018e1e6870f063a000414c8395008a22740318287118e1b8c0c6870900ce0c04037406180020f34387831d05320e541808045113a018414388c700c61b8c0c6870900ce01be48488ba80cf11e432a85bf105617c44f586e10cfa12fc38d8b3b0a8216bc46d40638002011444e8ca30866071445d4061808a227423c84bb00c21b944638ca315e217a445d4061808a227425d83cd0e1e0c7414c839508f22c642818121194622ec46885bf142e124451b846f1aa20032022c045118a0354000886f008a045446388c508ba1544332800110de212c02288c5000a206c08d8b1108ba20cc2a081e500dd0116002881b0e06018c38088c7179a3274419804510960004437839301ba1f8414683c10626237c0f0800d00ea11bc0748060808b011445d870300c61c045e68c9d1066231c14c8cad121221bc17f83c107020d943ae804511761c0c0318701179a32b44378c9d10660e04426890905fe231c1e0836502da2d843ee875506061dac11080870cbe019c33b829317260b043dd807907fe165403d8df4808b1c0c0318701179a327441988c7000a206c263804502da1d541c080d701160c7c47d82ff10de01d437383c116b221342378e1d105e19dc14a82931bfe1eec006807910fe13f404a408b84321d840458c1b037a21bc1e983d903a6150464a408b8e060e0406b80051036131c02f83d107b20e5c0e78e1d0ed20e6443786e703a60c4c52a857308de13146ff40458e06018c3808bcd193a20cc022884a80c71c040318c9d10660e0438088c700c63274419808b0e4a1c9c33e857311722e7c044820f10de08840338c548117212c1c9808b13921c92045c84b072634fa03ac3c11a8d018e46380ff0116018c26b80750106034c1c0883280eb083c4cf4063811603fc46380051036026c45480d90e861d1437386e30e4621bc04488af0002274465680751066018c45d40d9872e03641e0886e81b3001400089d101b1026e28885d3013623d207fc727011715042448b3c8107309c3cc4081891a14e423740678dce192c4118dfb0c7e17dc3598261085a1902031c53909ae11a4031889d000a206c0f285750ad6146c25340638a72135c0dd817d02f228a42ba840f1991017e175816a8083192c5cf84510c3e189432885f30816223a000c041113a27444198005103600044258045118a23e405c845d0a8215440f28864808b0a34381824308b2209c397800c80830c0447d8321042e02e4020884b008a0a1c1cb8011118d016e1be828d08821a6421f846f063622f40484041803600042ff883301821d6c02081f91ae2231a020c833042e00044258041118a2034497837f1a26019c47b4041800217fc3ad8ab9103600cc10b8791111e17fc425867d059a10c4633865103fa07e40c48633115216b437283bb1af900ce38d8ab70a8215643b0847903ee1f3a000c84b060222ec0008033118a0a1c47c831f008a231c05c8217043a08941cb8041113a004441980478c6e18e2008c709051a0df470e800d00be0044249846f051e0aec1b1815b138d0106180831f044a087447c8cb1000a29bc3aa81548067212c381803310660a34020889d000a206c02888c701ba003404082b280830a34381837f0f661614044803591b2063a019c00100661c0c425837f11760c044e88ab911f20c7c022889d103602e410b8397073a0e641cd8bcd01fe29f41738083011613b447b8445128211bc04e8a290b5e0fcc224888e80671c0c42580331066274420b889c8067212c1bf828d13e22274002881b00a2231c06e800d0102017c4e4872b0b0e0a72003c1011001000601a8001115237ec411864b1176212c180833510b6018c40d804f008e20cc4e888f9063e227405c80c1042e04340208007001a05844e3827d0492097c03c807b157e1fec08883990ed1001e32580070b5e1044148803308be278c02d84a90a66145423781b3051e2df409681af06d9011e40d804f066a0df40238051118e0374006823501d2017c72789cf025a3a740a540dd8e120df406e8c1511ea0f0c1e281e110cd011e020804680c7212c002889d00822ae4419804786fa0c0447c831f0172085c023800d117a02440dc40418dbe26c42088aed09c900d600088a91bf6208c325884b00c6146420f881b00d2042c17081cd118e0e5c55f88b702721c2442d8249106600d413f8041046a26c2031c001115237ec411864b1096227400289d110360144419804f118e1b8c0e582a51d3a216c1be81d10e1226c403141d1846a03a42c7406386fa013c0e8839707da30542c880628397212c36a86dd0bf217dc0e581d18ff60924027804111ea0bdc140404186fa34e460a836502b6003414589c70081072e027839706fa0fb460a806388de00342068063046a03a401940019bf60004289850d0682206a000c64b104637ec12d842d0dd20f340e8882502020a142fb81cb113a001440d804f0002104c237428585da092455f41d184b6) (ReplayFast.packedGroup 6 0x3584425800d10de017c1ae8c19118d006e0098045113a098c10b88fb004221ba00cc01300222314022889d0c960064447801f103603ec00d401f8026011444e8019111e103c32585ff0022231438980b9018a28a4419820f0b0a132a00dc40f0bfe20ac1188847042e2f6c0db832680330064275864b0026011444e8011118a10d4328842f0be221ec511886f058a02d447d80b9118e085c3718191008226c447b84bd049500663258011118a004c3818045113a22a425d8019111e19442f886e90dc2288c4d840199152103c6e588f70d1e2862009c8bb00222314022889d079a004c14c8221121232b417f86c706060c144378703003220cc1c089f10aba15fc33e83c118aa183c59a8653003e1a842388c9e803322ec0098cad10de242418283030d8e0bfc6138221008a29f447f80cf018a0b9c16483970ed6206c06d87c50ffe295444b82c10c1622a45488c968027011444e8011118a0f34425800110de004c47f83970e060dfc1898367082e164c2bf88f70dce1ca44e4809d097a14ec505816502c5004e000886f00222314022889d079a20cc2c2884b07263554381855d0626272403a857e8023011444e8019002622ec00d8ca30d861bcc4258001063e0c84463886f042e02e41e080111066156400ec6370e35006e00c80131176006c4478045113a328c67e87170e2a212c00087c30aaa21bc00e802b0c06018c62c881a8057173c642401d803e100a00dc7170ca6155438a867f0656173c63240138032011444e801b008e1b0c181830500ae223c38b85410ab20c9c38a80b90cfa024402e8651006e206c3c48765003a004c015403780ae223c022889d0032011c36187170a821c5433e801b064e02e4048805d0ca21514182830306021b1c2ff8903039a00dc63884c9059216b406d863280af011c180886f0d86011444e80190cb6103c010881b0e2e15043898715017219f42654047863e006e00d8217008a2274023888f0cb6103c4918624808f085c0238833008a22742ff80190e2e15042a285550e2a19f43af865100ae206c0768765115214842128c650d1a1f0c3b9821f055d015e38a80190e2e15542a284c90e261a4406485ad0eb62a84603401b842e015c00d888e80af1bd43798019008a22743c8882b00da206a00dc6c30642006c05c86f3118e1bdc36086f1042e011c41983cd0e1e00642be8045113a015c0e681bd10360184425821900b61e241e880a1072e019c45484f5172e165421283ae80cf143c25d87650dca285c27285711362380a030c09901ba3a1202dc2a11a7a167a02bc6c3064202e437988c70dee1b0400c8045113a0f641e983a7072e0b24008884b0b3e0bbc183819b033e21bc40d84f514aa22a2023c019038e0f6447f8057033e242a015ceab1151006602d802b008a227400c88330916011c030871514121b0c37b86f5118e0c8418f871b0172085c2b1847508f6019c447843108861094454850b09761b9427f40678cb608fa030c48b0c961944674888f083e234403386db045a0b62023c05b0056011444e80191066122c33e80470c961944447841f12a9011e33e8045113a016c2ff802b003220cc245804710361a440308321063e02e40648091012a1d6c345808a812b122c0fb85ed03f2019c31a841f0a16223c21288a88117011c40d8045003200ac02d869100c20c84064831f0bfe36e43ad87610f9a1f143ef897905420c9437b83d907a21c5c0e48775026204cc2938525093e0b4c16784f50892109a030c67d113a20cc24582ff06020c0c4f9886f08fe022c030884b0d06158c2918091012a08b412c891517c90256245800d00ce0f2c20f88a917162522048c23d083214d2030c28d06fa0244030408b8cfa02e407b80e5064e003410b8259051a2f94084884b082a11bc10f86830a4623b202dc045113a0064419848b008e206c45d8ca31096000443786910d3a32c4146805a80cf367c4b4402b808a227400c88330916011c40d8691005622ec34e8cb11946212c000885b10de016e02d867d0d0a1f4c29188d900c30df443281b903b2060a02dca090e2a231c36185d1064207a405c8864805720cc387889d181617c4674805d0cfa282438d8715118e1b0c37886f70dea0c7c19085631362085c05c8471005620ac02d86a3085e18fa02ecc0b10721d7c423800d042e12fc47d886f0bd6195a00cc047103603140df801914e60f6455c8691064e0c841cb886f03f60bfc361889b0e2a04043e082a1026a00543ad4019808e206c1a988bb018a011444e8327042e0064328888f083e16fc16c86db0be611bc24888d08033031419086c70d860c9c0fd869115720d4c0df83d90e2a0a84577875b192629cc63385ad002a0064319813502de09440cd87a50f2e055a023c045113a011c030847900ba23f44908067001a02e40768833058a07dc2ff888f062a09643d488a9085e21ec5778c870642194421285610a9a1b0c2b6807b864e31d410f88ec80bb011c030888f008a22741e685410922122c299846f00f621bc0458651032622a42128af10e2e0174463408b842a19d42dc407b8cbe20cc000830111f60c841ad821f043203043458c6711d9019e022889d008e01844478479079a23f449084e916f6138c4b68765001a37cc454806710de0c041df8257167201be0f781dd00f1019e368821504b2)))) (q (q (ReplayFast.packedGroup 6 0x13c0248611110d0186013805704ba3854189806102a2012430888a880c3048c454405f9c2a0b5450f814c80af0c4c0828279008601245858b150d9e0d2c08d811f00f200fc0064035911e2314015ce951781009e0a2803500ae144423c8bc109f600ac1f38b0b00921d1c13c82590686052405c8027118a22a4553889d123220ca020c9191cf100ae02b8bc10a3614440a28313126204141ef811f04d6052401580b9008101663108d2c8083231444788a91232010202bc1450626015c02c893105f6041408f861104b209ac0a480930a39016617c8057086200d40a2831307ce2c2c1da83b70092169c13c828304b20d0c1a2865d02921c0c02c800d01621b84309861513d2038428e82ad0c4d0166017802716aa1294243848513d1015e37e8519009e0514189805912620bcc17d8105023e0f2412c81491152169c29e811f00ae155c5534059806a05144824035828a0c4c1f183dd1b2600d402785190a36322c229827904b201741e489d90e8e046c0a0805900be22a202cc0590019017e44e832f008d01762d383850716016e4548057913a011e4198b0510c100d618983dd1b2600d4263851d089a2f0444780459b2623144638af10abe22a4020c2f9084a2be4419810112ee0d3c4bd85570da202dc006403587c60be401a8041028e1974141404186260f746c980410a3a2f04015404187ba25ec04983dd12f625dc0a28149057e010c006816100f100d61ee83e3062600d413d835505061e0412e804900f22c544938d2c806b0c4c1ee8d93028a00d4020834f069600ac4f6826f1782052426e851c808300d418983dd1b260f8c0a282f90236047c0a3814104f21ec412e8349113a11e402084db0c46011410986d50be6169c35c8748808b14bc2bc40418122003201dc101114e224401bc42503121b1427b403586260f746c983e305f21c7c309802b023e051c0a0827904ba0d24457889d08f2169c01a86d70e0a1c1c0b840358dc21d2425e8578805727642d384791139008628d865c803f02e44ca8aa91156218c5828834803709e41d68049020d00662748cc9012e054a008c375026d0006022889d002223140098703003e006c22d8bcd050e004c00888c50e06011444e801f0036116c5e68019106621bc00088a900420e7c40d402188ce12ec27186ed187e1c0c49f81230126140c0e185fb0a8e1874218400190de0c4c00888c500261c0c022889d003e006c2338729003220cc01080b9018a138c274881b0da212fc1f9800111fa069c00640018002004c45d8221058226146fd87ff112e0b5c039402190de004c00888c50e06011444e801f0036116c5e684670e5200644198001190e0e7c190881b0d861b1c1818083064e22ec10b821f0ebe0084672888f01b6062200fc019106600040098045113a11e440d80c5073e24b453988f905d20bac0ca8a30803700444628703008a22740098467003622ec10785bf097a05fc44784e11b9e02e430b89b10dc20b1400083350dd620b437688c711520c8436186c706060c146728189064e087c06d401b808a227400888c50026119c000867d044216a200cc011118a1c0c0008045113a004c2338381125219f400c820f173e08842d4841f1bf6315200cc01300222314022889d13e22f34381838102d2057c49480010532119c234846d097a2d9c35085950902151c29b84df0b6616fc4b488a90c2e02e44478baf0ee20b12000c0011036212c022889d0022231400984670e060dfc20b8941179a27241cf8833051a00d2000c013008a227423c800110de212c00888c508ce1c0c1bf8941088a1a4c3038b750125004e00888c5008a22740098703003200ac40d801b003e212c000880d10de1ecc4198a7d11fe0b2432d8c0b111e064c454803b084a111c474401f8056206c01b8a7d003e20ca01bc045113a00ac40d80130036302c32d888f0022231401b8193008222a447f8e95106605d44634037808a2274015881b0032004c00d8c0b0cb6223c01d805f05d210c400888c510de0b1447d80b902e600dc06088a9139a20ca020c045113a00ac40d80130036302c32d888f00760bac1748335032622a474a8a308077306c0de886f07a6064c0cd819f18de22a2015c011118a004c3818045113a07341e9871307b20b2406288330b0a00ac6f4884b07c2017a00dc019002223140098703008a22741e6812f003620cc2c289cd0d5603b46f488a9085e223c425801f05d200ac02f803711f621bc0ba857f13e100de3d387730f8617fc10b8219043e1d845b083470642388c050842510f6094c55f886e8057306460d8036803f006400888c500261c0c022889d0b0a37a442589cd11521aac447842f01da04bc2ff83d907a206f40e7801f00561da45d08399006f231c0ba886e803f0f4400988fb063e007c43786c7059e062443d402b8ee61f0c10b8219043e1d845b08347007612d419084490142170c27a401f87b206f40e780710f7a0f4400988fb10de0ea46248e9110f5006e47f839714fa0b9c0098011118a007c00d884b000220344d4886f13261b7415b8b148037006c447802b003e321c53e82e711fe0bac10c821f0ec2017c5d08c1b118e21bc1ae87371cae0a0a015cc8711fe0e5c53e82c911f60c7c193886f05fe1b1c18180cf14aa225c06d81891151007e53e8013042e08dc11e822d11f6) (q (ReplayFast.packedGroup 6 0x1ee418983e503ae0b6c05940358e9a0dd46b240239262008a018c6310c6a0b44128402f842e1142016c00b0bea08b412c8109105a0b6401f8817097610bc095887b03621ae43dd40298bee1702013c4790ad1008e22685d707dd00861f383e90b4e175a00fc3891a39006e17f832080130be400d8009009e008411688b105f20024027801f0202048c09f801b04e2050c0248b0b07de00841058229045a099c02c8079078e09d404786d1028e0d5c011820905ca1a9c10b802700c62e544524027987210940364023912a226445080351081008600d8009003e046c011800c8013006c018800902461bb452c802f13160562004c01b004200ec08d800902b20024010803b0236006c013823d0019009e01082d50422054c0f181b5003600ec08d800911d6009c01682f9086600c402c89310502197422b8495095211a40b3802900ce1d342e585530aa220d2014c313024e172c1ba8553006d0026016802105f210cc01880591262009c263801b00120824105822d007200a402f82d507660f1c17286b708d610842548456805300c402c89310502006c1168229004e00b4010803b0202192c10b813d00520edc39e88c68073006c116803100b224c40208280805b0084016802700620164498801b03e2054c01d811b098e08ac3c18b0e805b006c01081f102a600b401d811b0019008601880450042046c01c4045803608b411481450062016449882810c96009c17c82170cba146c1d5802986960fbc080804480430514018805912620a04325802705f2006c10b800d047a00b411a802f020200a4585802107de011642588a911760aa46d38bbd118900a611e802908a6197201cc3ab069500c601c801b04ba00c412c811b02b2017a01cc01b04ca097470a803106860fbc091811f00f2096408d8349004e0114023844d178200e2023c4c70036099412e8e1507ce0fbc02e801b04ba385412c82f9008e15e40b38b6f13360b2c3dd404788da1c1c00686b90e9208d40658504808b00c41a48ab280730fbc00d85a709f60034014c02916a900c61d5831313b2006c017825d1c2a09941f38329007200c4430403984b22aa441940379c8620da018c01b005e097470a826507de02e401382170062011c5e080451122157c54c4031842e154c54c4027804e227403589751c2a006c17c819300ae00c44758039047a00b40148235005e0184080811f126201e41408b5504920d0c1a48a35006e1294234846b090a15e435c8cab0e9100de454803700db20fc4458893006b265c01a406b8036081c4dd893100b30ed4081403980ae0032018c2f9032610cc02b89751c2a146450a8c99001a24c44dd402785f2006c13980590dfa10cc018889d0a3232a401c8457004e01ac036800d075607b451a83e719d6169c3908abc80db2c2c254800d090a2af4675402785f21bf4219851908ae32a40f884a31616009c28b8abd069901ae1db86e7069900e665485190dfa006c134827311d6274c2278409041208a40368039076e0c8a01ccca905f200e40f68e1504222c2c4bb82e50d6e11b460e40398a320e44076806b00722c2c01383e706ea169a036c2f903e2018464c84db01da152c2bb806b089a16f401c846d161601e435b82e4806310cc018802d113a14642d7806105aa115c24284a880b3016444e40678dce0edc58f83ef0af207c202cc06700ae0164006406785f2006c11e865c80c307c423c815280b3006c116804080af046c070802e8083197417c403b92ee0832017c9771c2a052200fc01b04ce0124585834a8037006c00f86fd111d007e00f88a88037007c45482f9008200ec0308057029202e40a8801b04b20c4c0c986ed0a22364c1cb889d155210d421888330aa62f7c267401f85f20c4c00f803b0036018402b814902a200bc0238479075609241f7834f04da01644478a9111750166367805880af006c01d801f009209ac0834047809e146c0a8402f80c2006c12c803b005e015c027815102921464463889d0d4a2314554853d008d018600d825d003e018200dc01f00761d8c00d893107b6040a030c11f068628d403c405780820aac17c4041805e231a01dc5070759009e01383ee805f007c18983c9076e28d2013cc991261007e17c8313004e015c12e8e15008210cc017801f007622b2020c1231c2e184201dc5011151007e017802700ae097402f80b91c2a0964189803b0082046c00f800d112603c4226874d110a2654448401f804e015c12e805f06263854017803b008204fc08f893106860f9c03c811b05f213ac12c8061089a1d34049800d01de007c44e406189d610cc033800c8083276417e8150807700bc17c802700ae097402f8e1504b2092418984350ca200dc08089d902a22cb4024826f001a2c2c58a80e1114234b42f088be805f0be4013805704ba017c124806100da040408f813f12620a0c325802f084a2faa017c05704ba01b4013805f0236096400680f1004e015c12e805f00da04fc08f89310506192c70a834307ce01e408d82f900c213ac219872d04b2092401d8885005e003201dc11b020202e40978beb1402369c53c8595178215042bb84a3001a00ec074804080db009c02b825d1c2a0544027888f00ae097470a802702a2012458580610e5a0be402f8259062600ac02280931139019e078802f805e115c02e84a280c7) (ReplayFast.packedGroup 6 0x17fc023814d02a60404021804f1bf6223c1fc807f10de0024440801300f901fe1fc807d0002220404382211096257c4008387175901f6430838d109601f42a886870e3101f6430807f1199011e26385ff03c63a744408013008e2184463838d109601f4437805b012301fc4b082c280fb0c2c1e3407586e60f34425895f00ea0f9a03cc809070a24f407388dd066501de607884a801716142b7858108ce1c0c1ba807700160c6403e846e80ef12ec287809305aa01dc4c08079009e21240d1814e80ef01dc0ed8b7080f3143c2bd807900ee12ec5b2811d146e0d8c149846e80bb017408c402b8e9a00aa00ecca30ab20074629408f82a202b40a9408d861a234c33c836a81171134045401f86ea007a045c1f303bd020e12083771682039a03ec295167500d61ba89430e060ec43a68035030e0ad46aa4075851a05ec0f381d70a7e1e4c145815d02ee0bc4475880309ce1b5c2844071977a000c5e0406d83e211341f7405b887a1a2c3418c6907790156634846105de1554102402389e2008a028c8f50e861d040d684a106d900ae0158e1507721dea015c3eb0bb60fc200fc5df00120c4c11783ab05f21c0c05f87b9147600dc68b8055003e304c235846d0d1e2e9c2f9858b00a234544198bbd079a218402d802b0276205202dc13b1021015600483ab0e0608bc01b80bf00aa212c40d8833117621840628c2680ab08bc1d5870305f202fc2ef87b90cf2014401b83cd0b26016c47b800f128101461d583130e0628ec11780370dda04a421d853b02cd007e3d182f5046e007c2478313075613b40c040318062194c2f2805115220f6417588c50d0e28fc10d810f00e100c601885a307b100c61e988a9006210d421880550dca12c444e850b124901564638397132e000450188c480a3194c0d0403180aa23fc03e82e900aa071c329806d07fa0fdc2f280310106306460d819f0332172421b8b8d0c62014450986810fae1fdc14b405184360a7c12880db02de1e9405180a500a21f5a018c6530bca0234018807481071794329806d07fa01f417482eb0ed21e9c3bf8055038e020c04b876d0fe60fdc4a586811426086c14f82510ec202441ce85ab0b9210dc3188051014a02ac0b740838bca194c03e82eb05d21db43f98055038e01b45c68a910c6610dc04185c90e6616aa03eca7d00a901d621b863080ab194c02a82e90bca01d202ac06d07ee0fe42f2865300aa18c4319843701161e9403e85cb011a023c2b387e90ece1a04509821b04a201f41ec8c1b1ad9023e3438a3f05de086c128408b8ca601b42f280550c6210e421b8633011e0ff41fb83f9012a026c3d587a70f5a0264365820106be0c14053808b0fb202340de81cf0ed1023604685ca81171a040454099813212e43eb80a501521a04613808b9426085c63a8ddb0115026e32985e500da0fe41fb808f00aa18c421b80950c660ff404b86cb01321f5c340866d044e284c14d821718ea31c404540958f1602543eb86f50df2159c2e585c5037a26446ec40998a56149c2e240978402300c12840958a5a14a42e2405580da0fdc04a808f07fa0fe402a8465010606f40e781cd00fa02ec62387af0b321bec39c83cf012e085c110808a812f179414482a3040607fc3658b8d0a4e178a041c06d07a600c6329809708ca179404c87a7010602ec3998731073a171c2e48527086e1b2c5c682010061020e32985e50b36020c2e385c90a52149c21b86cb04022e3204cc7f917421ac204bcd030936023629285c88107067c1cd85c9086e00c203ec1bd039e1dfa02ac06d07ee02541fc80830d02194c2f2806d07f20fdc04a80830cd61aa404783fd1426086c03e87790f16159c6818055011a06f404b85c6811b340c1af86a90eda1da43f987a70b56171c2e283cf086e00c460185a50152014203ec7a50fda02642d5877f00fa0bac0e7849b18f6023204cc1bd183600c421b85c9012f067c1e940838fae1d9c04187f70fd20bac3588567034a252a04ac2990bfe1a1c4cb8405048a32d2047c06d07ee17943298425152218c457082d1011e1a1c1778a13080e086c3d38030811f194c54885e5084a18c41688ae100da0ff41fb83f9011e0bac04881f914261a043b387d90b2e1fa44c8837a8123109431882d115c201c446b83bd0efe0d7c60184b500a101c6212863105a200c406d87ab096a01c427b819d1b61023e3298a910bca109431882d115c201b41fe83f707f2020c340866b14260a9c10d808f01b612d402880a709ed023e46b83d9039e311a041c7d70ece1f643fb87e913221ac42b383d51a063142036c5e50ca6183430482170442088c10d82a10d0e1a04344806d038e073404187d706be12dc047808b084a2b82047c5430999022e40d808b106a20840ea88288117022c44f878510ad022e045891310c5022e4e6878510b1020e0e781bd0efe01d61e882d30c3101b62f286530c12183415083d880d7153c38a80d10d86087c18f40678e06019a01bc03707560c4c07a4067801e1572031c1c10aa6033418080170fc600f202fc7030dbe13042618a391675017628385b680b31bcc504867f0d0a0c7c57885cf0c0219243e940578976142c27140518cd22fd2023c00500a101160248980800f001c0a440198032152a020c6f50dee1f4a01fc3091aed00ee498827101bd00e62ad8bc4806f))) (q (ReplayFast.packedGroup 6 0x640064023861a000c695881a8043000c40d809f0b6a22ec0038833002a1754111821b0ec22ada00cc30d04560cbc00a80031036001c41980f312ce227200ac0031036001c419867d002a21841868c0f10962bdc2da823b1b6634ac079800d113a2f942af8b00802b000c40d80011102001c4198013118e0ec400a8687003a257c036401580022204001881b001221bc1808321000e20cc001881b0cfa00044408013118e22ec05c80d3113a093400a888f019e03041d8800910de0c0418f8c67042e1c5c37a80190042212c4af868d06e2318c1d340218d160344020401987621c24001881b006e0184226806d1362012449882771326014200ac5410ab211e40f8844d0031004e001881b00022204004886f0602001c41986f311f2274405c80c1019e22746338af1196e15042b0847909c62a8448d4003800e20cc00188c5002a22ec0098861018a309c01080591412314c18286850cfe1e541eb4021802621840008881000e20cc00188c5002a22ec0628c2710960dc465288c7089a0cf40104013802a22ec2f288230006231400388330046220400281bf00260ddc42585d500622bdc1118609156e1c6c23d85888047005400188c514660dbc003883311ba08cc49e884b113a2bdc16f4021800e20cc00dc0c5058900560038833002a0c3401181bf0059005600188c5000e20cc43080010036212c4af8015168a227200ac23710c200044408371118a001c41980c5194a009415e828b058a0eac18980150041006e003883310c2031400d8003118a001c4198861018a329401a88c715e20c84643854d0ac20c0c03d4035800222040038833018a00541624023861a008c016c0e31101008e00188c5000a227401180e71b22091c43780530856231a011c005113a000c4628007106604bc1ec83d3072e00b436680350046231a01acc6705ce2bc450483a10ac219f42cf883d109500b61cb8005113a0c34462802d118e0e74527886e805b04bc3848023805a020c0294017918e220401a803e80071c0c01d8881003e0dd4437803d113a000c4308889061a309453d82b1007e237405780b1011a0dac5ad86ef0ce613ac2b280171781000e01e889d0076220400f886f06ea001c419803f118e000c5e080231aaa14e4044403f91020dd407e89428007000c031403d807622041ba80071066004400780790aca218409d8bbc807700040028861136e227201bc04300c1008e392872b0dfe020200bc0071066154c06381c1002e10044ac4015889a0edc1e380231611004e00282391139001e003881b002622040008005007e2182009c0131a622182009c013118a0e2c003881b079a019c44e80cd0026231400f82c480272b9c00a889d00261c3c003881b0b4e122c0f5803b01720dcc01b818b10de056c49883e7072e015c3d0403b858a0dcc01bc0370d9a2aca00ac0130e1e2b9c2d381eb0b6203544254013800e206c0098015113a0014440803b10c20334573872d177a11344628551152e01f201dc0071036005444e8005008d005600a8881000201144304015800e206c43c88c515ce25741b983b10e1200dc226886100ea00ec4374013800e206c0da8013118a01ac4308001110207ac00a889d03ae0ee41b9807f00e900560668b490aa22aac00a803c80ff001c40d806b10c2000444081eb002623140f3803b06c221ba035c045008f34c44404045800e206c002803f92ba2272009c0130e5a22045df81d707160ee4684403b86020c7c6348321043202f46dc897900d5004e00980071036001444e800110c203e42c287031226237420d847c804f2bdc504401380020de44304007800e03ac43080b90002220400482c4800f011c44081e3002623141c58007178212243c683eb031606ac4984007802623140238881071600ac463800910de021c0f180b51152009c14c800707ce24c417d82f30242155c0ad8c7e800f0024003886e804f011c440800910de004c04388c50716078c4258dbb000f0e5c02280068027011c440800910de078c009870f0076218401f884b12be0e1c6dd8c7d072e001c2d88147009222744de85a7004d00fe0238881001221bc01d88610602004c097816900fe030c162889d0a32143c484831f111e10bc45488bb043e08640018789118e00fc5cb8249084a1b8c428407f807621840238881001221bc18081e3002611e403f403b808e22040f1838d07062ab4425894f11ba22ec01d8da918fa0244045809281231c3c1d885a6808f0004430838d1096021c023809100ab015443740918002021c430838d1096024411d88dd11760c5c049c997118d02460008ab110c1011e00080870e1e21840098479113a011c08a886f0e7e231a043c09110c1011e0098479113a144445484ad000221841c6884b025e05a43878115118e118453783f518ea011c27a81011d360de447a8116808f065c0cf82548027004c45d80470d2a2182023c0011102078c16a814d008e054a03fc89d00fb030c2d8884a808f0004440804306e60004440800910de04040f18801072e01f41f381a918fd004e00981e5029a040402380011102002403f886e808f2aec43040138bfe011c44e801310c233cc27284e31c3e136c0c28d9a8027011c44e801310de00044408c6b020201fe400839700fa32b4425407d870e36ea009c009009622040098860808f) (q (ReplayFast.packedGroup 5 0x32cc186836f010a246401c84af153a29dc04588bb118e179c44640058012206c001800111020be443780071066001455c8860800b00042fe88808003002c46280091036000c1e68001000a218444e830d001e21bc44b8015181e08e41ac88c710960854013400f8012206c002889d0002218400588c500060cd40078331118d003e1fd8052801b002c46280091036001c419800d09662202006c0071066002c462800910363294430830d06de29dc60782391096227457b85ba8017001c419800d10c2000c005888105f2002400d881a801b0034001800b11020be443783750e0600241868a7b0562222400b88dd00d202bc05888a916b61ba4439400d801622041ba87030006001c5e0800d11521ba402f800f061a289c4398080801f002440d80030016220417c8011024a2272006c0091036000c005888105f2004444e80071066031c5e0870314f2150451382c68017002401d881a8013000c0048861061a21b4462800b1102004c44e8113118e0054437800f111e303c425805b0a36003200ac3c1112d004e007888f00162204004886110da231428c8c0f0096003402a884a801f0024430886d118a001c419830d086a003c44e80f3181e0cbc6d98cf31096085c45d8dfb09062bdc525400f886a0024430886d118a001c4198003098e157c6c188bb0be2302c11d841c801b0024430800b1102003c463886d118a0c342688c0f1a56212c00a86db001a004c2da831111762bdc6fd85dc80270024430830d0006002c440800f118e1b8c009889d10da2314003883311ba0cbc05c874a801b002443080030cb2013c421806f00e6023c19482dd001900560048861181e212c186886d118a001c41980030016220400788c70dc6004c44e855f0e121b842f88afa80270c34079847919e613940fa84e3005214cc30e400f8012218443688c5022a227460780f3109636cc013400b801214c443040098002002c462800f00ca2204004886f0602000c18f82170ebe001c419800b118a0004440800910de319c180831f11f2033c64388bb002632b410e8cb10fca18e2007c8c700022204004886f0602003a009c64b000222ec6fd804f0c09003e37980030e2a016433e88bb181600bc18f40038006206c00988c5001e21b4430400f80262314001881b0017001c41980011102007c437861b1102007c437805d00e222a41ba802b0e06003c00587288027000c40d801910c20004440800910de0054003883306b6000c40d801910c20004440800910de001c41980151096013400988f90182033c06980331139004e00c886100022204003883311760074009844d118d006603b80210046) (ReplayFast.packedGroup 1 0x71066000c004881b00162314006800111020be44378005113a031c2af88f910c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1662489 : (runProg 6 (evenMask 217) (s1662489,get4 s1662489 0) p1662489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1662489 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z825 1),Z1732,Z2548⟩,⟨⟨(R u7 Z339 7),(R (R Z4075 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u84 Z1021 84) u92 92),(R Z1931 u166 166),Z2760⟩,⟨Z493,(R u57 Z1239 57),Z2218,(R u121 Z3137 121)⟩,⟨Z687,(R u93 Z1536 93),Z2372,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3962,(R u65 Z63 65),(R u65 Z63 65)⟩,Z882,(R Z1763 u97 97),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z389 1),Z4139,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1089,(R (R Z2036 u39 39) u56 56),(R Z2802 u120 120)⟩,⟨Z526,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2275 u124 124),Z3200⟩,⟨(R u71 Z733 71),Z1563,Z2392,Z3493⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4008,(R u84 Z179 84),(R u84 Z179 84)⟩,Z908,Z1837,Z2642⟩,⟨⟨Z446,(R (R Z4158 u56 56) u120 120),Z446,Z446⟩,Z1127,(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨Z576,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2329,Z3259⟩,⟨Z771,(R u93 Z1592 93),Z2439,Z3632⟩⟩,⟨⟨⟨Z291,(R (R Z4030 u56 56) u120 120),Z291,Z291⟩,(R u84 Z952 84),(R u37 Z1875 37),(R u37 Z2703 37)⟩,⟨Z470,(R u71 Z1172 71),(R Z2164 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u93 Z637 93),(R u93 Z1490 93),Z2349,Z3321⟩,⟨Z795,Z1642,Z2487,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3941,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),Z1749,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z343 7),Z4107,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1049 u5 5) u29 29),(R u101 Z1936 101),Z2772⟩,⟨Z500,(R u57 Z1251 57),Z2222,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z699,Z1541,Z2376,Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z891 84),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2600⟩,⟨⟨(R u1 Z402 1),(R (R Z4143 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1101 u30 30) u150 150),(R (R Z2061 u103 103) u120 120),Z2817⟩,⟨Z538,Z1331,(R u37 Z2284 37),(R Z3209 u122 122)⟩,⟨(R u71 Z742 71),(R Z1579 u29 29),(R Z2406 u39 39),Z3503⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4012,(R u84 Z184 84),(R u84 Z184 84)⟩,Z917,(R (R Z1844 u44 44) u164 164),Z2646⟩,⟨Z454,(R u7 Z1137 7),Z2126,(R u57 Z2928 57)⟩,⟨(R Z593 u92 92),Z1387,Z2335,Z3263⟩,⟨Z775,Z1598,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1000 84),(R u101 Z1891 101),(R u37 Z2714 37)⟩,⟨Z477,Z1184,(R Z2169 u122 122),(R u121 Z3039 121)⟩,⟨Z652,(R u93 Z1497 93),Z2356,Z3325⟩,⟨Z799,(R Z1654 u92 92),(R u57 Z2497 57),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3948,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z853 65),Z1753,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 Z362 71),Z4112,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u93 Z1060 93),(R u101 Z1941 101),Z2786⟩,⟨Z512,(R u121 Z1271 121),Z2256,Z3166⟩,⟨Z704,Z1545,Z2380,Z3424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3975,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u65 Z422 65),Z4148,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1107,(R u57 Z2074 57),(R (R Z2830 u39 39) u56 56)⟩,⟨Z547,(R Z1339 u122 122),(R u101 Z2307 101),Z3226⟩,⟨(R u71 Z749 71),(R u93 Z1583 93),Z2412,Z3545⟩⟩,⟨⟨⟨Z247,Z4017,Z247,Z247⟩,(R (R Z938 u3 3) u20 20),Z1858,(R u60 Z2655 60)⟩,⟨Z458,(R u7 Z1148 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R Z597 u92 92),(R Z1391 u92 92),Z2341,Z3306⟩,⟨Z779,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2468,Z3663⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4048,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z1008 84),Z1905,(R u101 Z2734 101)⟩,⟨Z481,Z1210,Z2188,Z3105⟩,⟨(R (R Z675 u30 30) u142 142),(R u93 Z1528 93),Z2362,Z3352⟩,⟨Z803,(R Z1658 u92 92),(R u121 Z2516 121),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3954,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1758,Z2577⟩,⟨⟨(R u71 Z368 71),Z4134,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,Z2026,Z2798⟩,⟨Z520,(R u121 (R u93 Z1279 93) 121),Z2264,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z719 7),Z1558,Z2385,Z3446⟩⟩,⟨⟨⟨Z159,Z3999,Z159,Z159⟩,(R u84 Z904 84),Z1822,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z440,Z4153,Z440,Z440⟩,Z1121,(R Z2086 u33 33),(R (R Z2855 u103 103) u120 120)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1358,(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z761,Z1588,(R Z2430 u103 103),Z3609⟩⟩,⟨⟨⟨Z284,Z4026,Z284,Z284⟩,(R u84 Z945 84),Z1867,(R u84 Z2683 84)⟩,⟨Z462,(R u71 Z1165 71),Z2150,(R u121 Z2941 121)⟩,⟨Z626,(R u93 Z1477 93),Z2345,(R (R Z3316 u120 120) u124 124)⟩,⟨Z788,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2482,Z3670⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4071,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1909 37),(R u101 Z2745 101)⟩,⟨Z485,Z1222,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3116 57)⟩,⟨Z681,(R u93 Z1532 93),Z2368,Z3373⟩,⟨(R u1 Z814 1),Z1726,(R u121 Z2529 121),Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z828 1),(R Z1734 u33 33),Z2554⟩,⟨⟨(R u7 Z340 7),Z4077,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1932 101),Z2762⟩,⟨Z496,(R u57 Z1244 57),Z2219,(R u121 (R u93 Z3138 93) 121)⟩,⟨Z690,Z1538,Z2373,Z3386⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,Z1765,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z395 1),Z4140,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1097 u30 30) u150 150),Z2055,(R Z2803 u120 120)⟩,⟨Z529,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,(R Z3205 u122 122)⟩,⟨(R u71 Z736 71),Z1571,Z2394,Z3495⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4009,(R u84 Z181 84),(R u84 Z181 84)⟩,Z909,(R (R Z1839 u44 44) u164 164),Z2643⟩,⟨⟨Z450,Z4160,Z450,Z450⟩,Z1128,(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨Z577,Z1384,Z2330,Z3260⟩,⟨Z772,(R u93 Z1594 93),Z2444,Z3635⟩⟩,⟨⟨⟨Z292,Z4032,Z292,Z292⟩,Z958,(R u37 Z1876 37),(R u37 Z2706 37)⟩,⟨Z472,(R u71 Z1175 71),(R Z2166 u122 122),(R u121 Z3036 121)⟩,⟨(R u93 Z641 93),(R u93 Z1494 93),Z2351,Z3322⟩,⟨Z796,Z1647,Z2488,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),Z1750,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z344 7),Z4108,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u93 Z1051 93),(R u101 Z1937 101),Z2773⟩,⟨Z503,(R u121 Z1265 121),Z2250,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z701,Z1542,Z2377,Z3413⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3972,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z892 84),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2606⟩,⟨⟨(R u1 Z405 1),Z4145,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1102 u30 30) u150 150),Z2064,Z2821⟩,⟨(R Z541 u67 67),(R (R Z1336 u92 92) u122 122),(R u37 Z2287 37),(R Z3210 u122 122)⟩,⟨(R u71 Z745 71),(R u93 Z1580 93),(R Z2408 u39 39),Z3505⟩⟩,⟨⟨⟨Z185,(R (R Z4013 u56 56) u120 120),Z185,Z185⟩,Z928,Z1846,Z2647⟩,⟨Z455,(R u7 Z1139 7),Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z594,(R Z1388 u92 92),Z2336,Z3293⟩,⟨Z776,Z1604,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4043,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1002 84),(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨Z478,Z1196,Z2170,(R u121 Z3040 121)⟩,⟨Z663,(R u93 Z1498 93),Z2358,Z3327⟩,⟨Z800,(R Z1655 u92 92),(R u57 Z2499 57),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z856 65),Z1754,Z2568⟩,⟨⟨(R u71 Z365 71),Z4113,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u93 Z1064 93),Z1957,Z2788⟩,⟨(R Z514 u3 3),(R u121 (R u93 Z1274 93) 121),Z2258,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z710 7),Z1546,Z2381,Z3425⟩⟩,⟨⟨⟨Z87,(R (R Z3976 u56 56) u120 120),Z87,Z87⟩,(R u84 Z901 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u65 Z424 65),(R (R Z4149 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1108,(R u57 Z2076 57),Z2843⟩,⟨Z557,(R (R Z1340 u92 92) u122 122),(R u101 Z2310 101),Z3231⟩,⟨(R u71 Z751 71),Z1584,Z2414,Z3548⟩⟩,⟨⟨⟨Z267,Z4019,Z267,Z267⟩,(R (R Z940 u3 3) u20 20),Z1861,(R u60 Z2661 60)⟩,⟨Z459,(R u7 Z1149 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨(R Z598 u92 92),(R Z1392 u92 92),Z2342,(R (R Z3311 u120 120) u124 124)⟩,⟨Z780,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2475,Z3665⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4049,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1009 84),(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨Z482,(R u84 Z1213 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R (R Z676 u30 30) u142 142),(R u93 Z1529 93),Z2365,Z3353⟩,⟨Z804,Z1712,(R u121 Z2519 121),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3956 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z871,(R Z1759 u97 97),Z2579⟩,⟨⟨(R u71 Z369 71),Z4135,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1077,Z2029,Z2799⟩,⟨Z522,(R u121 (R u93 Z1280 93) 121),Z2267,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z722 7),Z1559,Z2386,Z3469⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4000,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z905 84),Z1825,Z2621⟩,⟨⟨Z441,(R (R Z4154 u56 56) u120 120),Z441,Z441⟩,Z1123,(R u121 Z2093 121),(R (R Z2856 u103 103) u120 120)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2320 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z764,Z1589,(R Z2432 u103 103),Z3610⟩⟩,⟨⟨⟨Z285,Z4027,Z285,Z285⟩,(R u84 Z947 84),Z1868,(R u84 Z2689 84)⟩,⟨Z464,(R u71 Z1167 71),Z2154,(R u121 Z2942 121)⟩,⟨(R u93 Z628 93),(R u93 Z1481 93),Z2346,Z3317⟩,⟨Z790,Z1634,Z2483,Z3689⟩⟩,⟨⟨⟨Z334,Z4072,Z334,Z334⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1910 37),Z2748⟩,⟨Z486,(R u84 Z1225 84),Z2197,(R u57 Z3117 57)⟩,⟨Z682,(R u93 Z1533 93),Z2369,Z3380⟩,⟨(R u1 Z819 1),Z1727,(R u121 Z2532 121),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3868,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z833 u145 145),(R Z1735 u33 33),Z2557⟩,⟨⟨(R u7 Z341 7),Z4105,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,(R u101 Z1933 101),Z2770⟩,⟨Z497,(R u57 Z1245 57),Z2220,(R u121 Z3142 121)⟩,⟨Z694,Z1539,Z2374,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,Z884,Z1773,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z396 1),Z4141,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1098 u30 30) u150 150),(R (R Z2058 u103 103) u120 120),(R Z2805 u120 120)⟩,⟨Z531,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2278 37),(R Z3206 u122 122)⟩,⟨(R u71 Z739 71),Z1572,Z2401,Z3500⟩⟩,⟨⟨⟨Z182,Z4010,Z182,Z182⟩,Z910,(R (R Z1842 u44 44) u164 164),Z2644⟩,⟨⟨Z452,(R (R Z4163 u56 56) u120 120),Z452,Z452⟩,Z1129,(R Z2112 u97 97),(R u57 Z2926 57)⟩,⟨Z579,Z1385,Z2332,Z3261⟩,⟨Z773,(R u93 Z1595 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨Z293,Z4035,Z293,Z293⟩,(R u84 Z997 84),(R u37 Z1885 37),(R u37 Z2710 37)⟩,⟨Z473,Z1177,(R Z2167 u122 122),(R u121 Z3037 121)⟩,⟨(R u93 Z644 93),(R u93 Z1495 93),Z2353,Z3323⟩,⟨Z797,Z1652,(R u57 Z2490 57),Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3943,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z847 65),Z1751,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R Z360 u136 136),Z4109,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u93 Z1054 93),(R u101 Z1939 101),(R Z2776 u56 56)⟩,⟨Z505,(R u121 (R u93 Z1268 93) 121),Z2251,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z702,Z1543,Z2378,Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3973,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z894 84),Z1799,Z2607⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,(R u57 Z2067 57),Z2824⟩,⟨(R Z545 u67 67),(R (R Z1337 u92 92) u122 122),(R u37 Z2290 37),Z3211⟩,⟨(R u71 Z746 71),(R u93 Z1581 93),Z2409,Z3506⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4015,(R u84 Z186 84),(R u84 Z186 84)⟩,Z932,Z1852,(R u60 Z2649 60)⟩,⟨Z456,(R u7 Z1143 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R Z595 u92 92),(R Z1389 u92 92),Z2339,Z3294⟩,⟨Z777,Z1606,Z2464,Z3651⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4044,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z1003 84),(R u101 Z1901 101),(R Z2722 u181 181)⟩,⟨Z479,(R (R Z1205 u20 20) u56 56),Z2183,(R u121 Z3041 121)⟩,⟨Z665,(R u93 Z1499 93),Z2359,Z3328⟩,⟨Z801,Z1656,(R u57 Z2503 57),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z859,Z1755,Z2570⟩,⟨⟨(R u71 Z366 71),Z4132,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u93 Z1067 93),Z2011,Z2796⟩,⟨(R Z515 u3 3),(R u121 Z1276 121),Z2260,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z713 7),Z1552,Z2382,Z3427⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R u84 Z902 84),Z1818,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z431 65),Z4151,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1109,(R u57 Z2080 57),Z2850⟩,⟨(R (R Z567 u28 28) u140 140),Z1341,(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z758,Z1585,Z2418,Z3550⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4022,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z942 u3 3) u20 20),Z1865,Z2676⟩,⟨Z460,(R u71 Z1158 71),Z2144,(R u121 Z2939 121)⟩,⟨Z599,Z1393,Z2343,(R (R Z3312 u120 120) u124 124)⟩,⟨Z785,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2476,Z3666⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4067,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1012 84),(R u37 Z1907 37),(R u101 Z2740 101)⟩,⟨Z483,(R u84 Z1219 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨Z679,(R u93 Z1530 93),Z2366,Z3359⟩,⟨Z808,Z1723,(R u121 Z2523 121),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,(R Z1760 u97 97),(R Z2588 u122 122)⟩,⟨⟨Z386,(R (R Z4136 u56 56) u120 120),Z386,Z386⟩,Z1080,(R (R Z2034 u39 39) u56 56),(R Z2800 u120 120)⟩,⟨Z523,Z1288,(R Z2270 u124 124),Z3198⟩,⟨(R u7 Z723 7),Z1560,Z2388,Z3472⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4002,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z906 84),Z1831,Z2633⟩,⟨⟨Z443,Z4156,Z443,Z443⟩,Z1124,(R u121 Z2096 121),(R (R Z2857 u103 103) u120 120)⟩,⟨Z573,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3247⟩,⟨Z768,(R u93 Z1590 93),(R Z2434 u103 103),Z3611⟩⟩,⟨⟨⟨Z287,Z4028,Z287,Z287⟩,(R u84 Z948 84),Z1869,(R (R Z2694 u120 120) u124 124)⟩,⟨Z467,(R u71 Z1169 71),Z2158,(R u121 Z2943 121)⟩,⟨(R u93 Z631 93),(R u93 Z1485 93),Z2347,Z3318⟩,⟨Z791,Z1636,Z2484,Z3691⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4073,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1019 84),(R u37 Z1911 37),Z2753⟩,⟨Z490,(R Z1232 u120 120),Z2209,(R u121 Z3132 121)⟩,⟨Z684,(R u93 Z1534 93),Z2370,Z3382⟩,⟨(R u1 Z821 1),Z1728,(R Z2537 u97 97),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3939,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R Z1737 u33 33),Z2560⟩,⟨⟨(R u7 Z342 7),Z4106,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1030,(R u101 Z1934 101),Z2771⟩,⟨Z499,(R u57 Z1250 57),Z2221,(R u121 Z3143 121)⟩,⟨Z696,Z1540,Z2375,Z3390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3968,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z887 u20 20),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2594⟩,⟨⟨(R u1 Z401 1),Z4142,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2060 u103 103) u120 120),Z2806⟩,⟨Z535,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),(R Z3207 u122 122)⟩,⟨(R u71 Z740 71),(R Z1574 u29 29),(R Z2404 u39 39),Z3501⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4011,(R u84 Z183 84),(R u84 Z183 84)⟩,Z915,(R (R Z1843 u44 44) u164 164),Z2645⟩,⟨⟨Z453,(R (R Z4164 u56 56) u120 120),Z453,Z453⟩,(R u7 Z1135 7),Z2117,(R u57 Z2927 57)⟩,⟨Z581,Z1386,Z2333,Z3262⟩,⟨Z774,Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4041,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z999 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2712 37)⟩,⟨Z476,Z1182,(R Z2168 u122 122),(R u121 Z3038 121)⟩,⟨(R Z647 u69 69),(R u93 Z1496 93),Z2354,Z3324⟩,⟨Z798,(R Z1653 u92 92),(R u57 Z2493 57),Z3745⟩⟩⟩,⟨⟨⟨⟨Z35,Z3945,Z35,Z35⟩,(R u65 Z849 65),Z1752,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 Z361 71),(R (R Z4110 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u93 Z1058 93),(R u101 Z1940 101),Z2784⟩,⟨Z509,(R u121 Z1270 121),Z2253,Z3158⟩,⟨Z703,Z1544,Z2379,Z3420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3974,(R u65 Z70 65),(R u65 Z70 65)⟩,Z895,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2613⟩,⟨⟨(R u65 Z418 65),Z4147,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1106,(R u57 Z2070 57),(R (R Z2829 u39 39) u56 56)⟩,⟨Z546,(R (R Z1338 u92 92) u122 122),(R u101 Z2304 101),Z3225⟩,⟨(R u71 Z748 71),(R u93 Z1582 93),Z2411,Z3519⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4016,(R u84 Z187 84),(R u84 Z187 84)⟩,Z935,Z1856,Z2650⟩,⟨Z457,(R u7 Z1146 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨(R Z596 u92 92),(R Z1390 u92 92),Z2340,Z3300⟩,⟨Z778,Z1614,Z2467,Z3661⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4046 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1006 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u101 Z2729 101)⟩,⟨Z480,(R u84 Z1209 84),Z2185,(R Z3050 u124 124)⟩,⟨(R (R Z673 u30 30) u142 142),(R u93 Z1527 93),Z2361,Z3351⟩,⟨Z802,(R Z1657 u92 92),(R u57 Z2506 57),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,Z1756,Z2573⟩,⟨⟨(R u71 Z367 71),Z4133,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1072 u69 69),Z2022,Z2797⟩,⟨(R Z519 u3 3),(R u121 Z1277 121),Z2262,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z714 7),Z1553,Z2383,Z3443⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,(R u84 Z903 84),Z1819,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z436,Z4152,Z436,Z436⟩,Z1112,(R u57 Z2083 57),(R (R Z2853 u103 103) u120 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1353,(R u101 Z2313 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z759,Z1586,Z2420,Z3551⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4025,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z944 84),Z1866,(R u84 Z2677 84)⟩,⟨Z461,(R u71 Z1163 71),Z2145,(R u121 Z2940 121)⟩,⟨(R (R Z625 u5 5) u29 29),(R u93 Z1475 93),Z2344,(R (R Z3315 u120 120) u124 124)⟩,⟨Z787,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2478,Z3668⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4070,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1015 84),(R u37 Z1908 37),(R u101 Z2742 101)⟩,⟨Z484,(R u84 Z1220 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨Z680,(R u93 Z1531 93),Z2367,Z3372⟩,⟨Z811,Z1724,(R u121 Z2525 121),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3961,(R u1 Z45 1),(R u1 Z45 1)⟩,Z881,(R Z1761 u97 97),(R Z2589 u122 122)⟩,⟨⟨Z387,Z4138,Z387,Z387⟩,Z1088,(R (R Z2035 u39 39) u56 56),(R Z2801 u120 120)⟩,⟨Z525,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2274 u124 124),Z3199⟩,⟨(R u7 Z725 7),Z1562,Z2389,Z3488⟩⟩,⟨⟨⟨Z178,Z4005,Z178,Z178⟩,Z907,Z1834,Z2641⟩,⟨⟨Z444,Z4157,Z444,Z444⟩,Z1126,(R u121 Z2100 121),(R u57 Z2923 57)⟩,⟨Z574,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2325,Z3258⟩,⟨Z770,(R u93 Z1591 93),Z2435,Z3613⟩⟩,⟨⟨⟨Z290,Z4029,Z290,Z290⟩,(R u84 Z950 84),Z1870,Z2700⟩,⟨Z469,(R u71 Z1171 71),Z2161,(R u121 Z2944 121)⟩,⟨(R u93 Z635 93),(R u93 Z1487 93),Z2348,Z3319⟩,⟨Z794,Z1641,Z2485,Z3696⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4074,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1913 37),Z2758⟩,⟨Z491,Z1235,Z2217,(R u121 Z3136 121)⟩,⟨Z685,(R u93 Z1535 93),Z2371,Z3384⟩,⟨(R u1 Z823 1),Z1729,Z2541,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1662489 ok1662489)
