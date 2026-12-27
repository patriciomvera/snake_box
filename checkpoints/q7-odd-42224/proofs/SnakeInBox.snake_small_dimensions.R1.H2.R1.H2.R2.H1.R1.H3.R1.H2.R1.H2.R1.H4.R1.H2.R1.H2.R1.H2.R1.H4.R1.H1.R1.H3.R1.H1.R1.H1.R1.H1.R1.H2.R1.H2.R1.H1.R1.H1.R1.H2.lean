import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228676692) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 119310502125705) (lf 572024230268092478)) (node (lf 7379454313395251101828) (lf 92919941079177) (lf 990910679573102740) (lf 3178821)) (node (lf 86321931657349) (lf 1532087) (lf 69825498701855) (lf 15033171975)) (node (lf 33537319477269) (lf 9371810785588751483038) (lf 7047274569) (lf 13422362668))) (node (node (node (lf 872488965) (lf 13422592072) (lf 872488965) (lf 872488965)) (lf 441375855776923683) (lf 1794255) (lf 3187075)) (node (lf 1187975) (lf 26941055131685) (lf 119311441764505) (lf 3178845)) (node (lf 47830836387863) (lf 104465886920854) (lf 53332690051153) (lf 13087473688)) (node (lf 1302559) (lf 1153027620231053472) (lf 69826438324327) (lf 1695924))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 1958095) (lf 3211535)) (node (lf 5436088337) (lf 7449468971) (lf 8255152219) (lf 3342703)) (node (lf 6715326495144419672198) (lf 1564735) (lf 9445746396616225063072) (lf 10469531676)) (node (lf 12819095703) (lf 55531042086981) (lf 2105553) (lf 123157516910646))) (node (node (lf 22541666230281) (lf 127005875298467) (lf 5839151123) (lf 3178785)) (node (lf 10134659219) (lf 26941055115281) (lf 12839366271999406604316) (lf 12482723847)) (node (lf 972865490711134356) (lf 69823216672799) (lf 61029808136231) (lf 13087604776)) (node (lf 35736342700049) (lf 8486430125394151096454) (lf 8523800631) (lf 12885450816)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 8560262138234951729288) (lf 140754602934462)) (node (lf 42334217805837) (lf 1044931881915957412) (lf 531476438915366934) (lf 3227975)) (node (lf 117108257235077) (lf 1532051) (lf 105785658223678075989245982) (lf 15435874311)) (node (lf 51131384569877) (lf 35738356260897) (lf 7047258153) (lf 14362001452))) (node (node (node (lf 1409392645) (lf 14228774996) (lf 1409392645) (lf 1409392645)) (lf 1351717) (lf 6241787981) (lf 3260675)) (node (lf 1433735) (lf 33538393350181) (lf 123709622493385) (lf 3342685)) (node (lf 47832447049751) (lf 549473243426676762) (lf 53332622934096) (lf 116558433779736)) (node (lf 6375612447) (lf 565315) (lf 13503584176538449985582) (lf 1474660))) (node (node (node (lf 73735) (lf 123159664394326) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 53331750363153) (lf 3326223)) (node (lf 10805715081) (lf 11879702699) (lf 4501428942933745877018) (lf 10200743943)) (node (lf 18143619768341) (lf 69823350956091) (lf 7181492323) (lf 116558702215196)) (node (lf 18144022470681) (lf 97926681079912863791333380) (lf 974947) (lf 105565599039546))) (node (node (lf 79790579942186610048679940) (lf 26940786663461) (lf 46734814781461) (lf 3309863)) (node (lf 46731190509587) (lf 11215908654132681342992) (lf 121510733455517) (lf 1597447)) (node (lf 1269787) (lf 106115691372719) (lf 4353927054535982366758) (lf 116559507521576)) (node (lf 87045020344130017658339344) (lf 40136939708425) (lf 8523833451) (lf 13893107776)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 8265006124671624773776) (lf 630851) (lf 17249067233)) (node (lf 10470137988) (lf 1044931881915941000) (lf 122060287959238) (lf 3244363)) (node (lf 117110136348821) (lf 34638307581975) (lf 123710025162911) (lf 85772107743256)) (node (lf 3394471141484863324172) (lf 292768064666468384) (lf 15638257833) (lf 17046683692))) (node (node (node (lf 4630814725) (lf 15034081376) (lf 4630814725) (lf 4630814725)) (lf 24741763391493) (lf 1695823) (lf 3350935)) (node (lf 927837191354318982) (lf 216197523944275980) (lf 1008925627905638600) (lf 3277151)) (node (lf 87421443301523) (lf 35738222026797) (lf 53332488618016) (lf 126454038577176)) (node (lf 6375596055) (lf 1614019) (lf 1144045712428351662) (lf 105565330604086))) (node (node (node (lf 1122439) (lf 15033204832) (lf 1122439) (lf 1122439)) (lf 88858040197222780681601030) (lf 123709085524113) (lf 3211543)) (node (lf 14027202705) (lf 12819226791) (lf 1810525) (lf 11274616839)) (node (lf 13745371906056) (lf 69823350956079) (lf 57181383442468) (lf 126454307012636)) (node (lf 53328528793625) (lf 116561454579844) (lf 811091) (lf 12482895930))) (node (node (lf 92919001325701) (lf 57727649128485) (lf 46734747664404) (lf 3178801)) (node (lf 46731190509573) (lf 106114751733905) (lf 14832803997) (lf 13422878792)) (node (lf 10404368998033204142098) (lf 140200686117023) (lf 1071984270166769830) (lf 126455112319016)) (node (lf 123705863954589) (lf 468418346611163204) (lf 8255135803) (lf 12885721152)))) (node (node (node (node (lf 1597587) (lf 13893173320) (lf 1597587) (lf 1597587)) (lf 2885984291) (lf 745539) (lf 141304358772929)) (node (lf 385055) (lf 58827831861283) (lf 999917878962077846) (lf 3211601)) (node (lf 17044108140563) (lf 64874877337622) (lf 9371954918371161129118) (lf 100065759117336)) (node (lf 990879889489084564) (lf 141300197744801) (lf 8255299691) (lf 1474627))) (node (node (node (lf 13221568645) (lf 15436734566) (lf 13221568645) (lf 13221568645)) (lf 99517145063587) (lf 909391) (lf 3326217)) (node (lf 2214731785) (lf 1433647) (lf 1008925627771322520) (lf 3211631)) (node (lf 118208171548823) (lf 1423172670715281452) (lf 9445746397716005191888) (lf 12080873500)) (node (lf 10805829783) (lf 42336097181701) (lf 1958065) (lf 12214460470))) (node (node (node (lf 1122313) (lf 17046683748) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 5839167571) (lf 3162395)) (node (lf 5570207763) (lf 26941189365801) (lf 53332555767885) (lf 1474567)) (node (lf 88520954929289) (lf 69823216705591) (lf 1892455) (lf 100066832859176)) (node (lf 53328528777241) (lf 98531217785703672605851654) (lf 974935) (lf 123157785346106))) (node (node (lf 110512261177481) (lf 468396903785332744) (lf 120960776315076) (lf 3244349)) (node (lf 99516071190675) (lf 1499317) (lf 69825498701915) (lf 14227767303)) (node (lf 837756402579759250) (lf 140200551866527) (lf 1908841) (lf 12482723884)) (node (lf 88521223381137) (lf 468418346611146760) (lf 69826438225983) (lf 13423370312))))) (node (node (node (node (node (lf 286725) (lf 14362001475) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 128107668906181) (lf 572022031244836926)) (node (lf 1155085) (lf 97318121808009) (lf 1761367) (lf 3195205)) (node (lf 99516339658901) (lf 1499299) (lf 69825364451415) (lf 15033491552)) (node (lf 51129505521685) (lf 9371806279240076607646) (lf 7047274537) (lf 647212))) (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 1794243) (lf 3195139)) (node (lf 1302673) (lf 33538393350187) (lf 123709622509769) (lf 3195229)) (node (lf 47832447000599) (lf 1531963) (lf 53332690051105) (lf 109961363914776)) (node (lf 2214846491) (lf 1153027620231053472) (lf 69826438324271) (lf 14228553812))) (node (node (node (lf 13221666949) (lf 14227898452) (lf 13221666949) (lf 13221666949)) (lf 30239321546787) (lf 1712209) (lf 3244303)) (node (lf 5436219409) (lf 4228243495) (lf 6376087635) (lf 3252619)) (node (lf 7895918115861830975622) (lf 35738356244535) (lf 6913040483) (lf 13087506460)) (node (lf 14966579351) (lf 46734412128261) (lf 1712305) (lf 12214632502))) (node (node (lf 40133852274697) (lf 6715398561535624495238) (lf 102157552558725185994768402) (lf 3277089)) (node (lf 10403111059) (lf 35737416605713) (lf 12839352759550854397980) (lf 12483354682)) (node (lf 972861642219094152) (lf 106115691405487) (lf 4353927054535982596166) (lf 109962437656616)) (node (lf 53328528744465) (lf 8486466157489704943750) (lf 7986798679) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 819267) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 8560262142083443769480) (lf 1153061708313116862)) (node (lf 9887797112474236461060) (lf 8560081976655523119240) (lf 531472590289027094) (lf 3342663)) (node (lf 117110136316053) (lf 12148056213) (lf 123710025195735) (lf 15436144742)) (node (lf 2213753419977885646860) (lf 35738356162593) (lf 57731139051561) (lf 15033172012))) (node (node (node (lf 2483134469) (lf 14362001487) (lf 2483134469) (lf 2483134469)) (lf 24741763391523) (lf 6241755205) (lf 3285391)) (node (lf 1433759) (lf 26941055082509) (lf 123709622493337) (lf 3162463)) (node (lf 84022336846697872777953286) (lf 549472143847800858) (lf 436900847076114464) (lf 117657945423896)) (node (lf 2080595991) (lf 581699) (lf 17114718439) (lf 15436513382))) (node (node (node (lf 188423) (lf 14362116182) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 12396576851988690042896) (lf 3195157)) (node (lf 14026940553) (lf 11879702695) (lf 14967087323) (lf 10201653272)) (node (lf 18143619768329) (lf 35738356211759) (lf 6913024035) (lf 117658213859356)) (node (lf 35736342749213) (lf 97926681115943859833552900) (lf 974931) (lf 12482797626))) (node (node (lf 79791760533807327459983364) (lf 22542605918217) (lf 51132995510293) (lf 3326247)) (node (lf 15944596496389) (lf 106114751783081) (lf 14832853149) (lf 1105987)) (node (lf 32437673631771) (lf 106115691372703) (lf 128108608413863) (lf 117659019165736)) (node (lf 87046200935750735069642768) (lf 44535120453641) (lf 8523833435) (lf 116561118134336)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 8265006124671624741008) (lf 876621) (lf 17249067201)) (node (lf 253969) (lf 32438747504683) (lf 999917878962077846) (lf 3260747)) (node (lf 117110136283269) (lf 34088551759894) (lf 140202833862815) (lf 92369177608216)) (node (lf 3394471143134332092428) (lf 35738289045536) (lf 128108608430249) (lf 12215287862))) (node (node (node (lf 2508919334607006007301) (lf 819279) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 55528357437477) (lf 663631) (lf 3178761)) (node (lf 1187857) (lf 270242368941539340) (lf 1008925627905638552) (lf 3318163)) (node (lf 100615582834835) (lf 35738222026781) (lf 123710025212065) (lf 139648178307096)) (node (lf 6375858207) (lf 1630403) (lf 1958121) (lf 12214362166))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 14027399313) (lf 3227927)) (node (lf 7674638256168252833928) (lf 16040452263) (lf 53332555817045) (lf 11275395112)) (node (lf 17593863946248) (lf 69823350956063) (lf 468429893160960036) (lf 139648446742556)) (node (lf 53330676293663) (lf 1630279) (lf 67078128943186) (lf 13893058618))) (node (node (lf 110511187370117) (lf 57727649128457) (lf 414377900465750036) (lf 3309873)) (node (lf 10182728842672787832836) (lf 12953460905) (lf 1008927827197329564) (lf 1695751)) (node (lf 10404369013426501148690) (lf 105015911309487) (lf 127558852591782) (lf 139649252048936)) (node (lf 106113677910169) (lf 360328107062231048) (lf 2097372) (lf 126456722931776)))) (node (node (node (node (lf 1597603) (lf 116561655005256) (lf 1597603) (lf 1597603)) (lf 6644080675) (lf 876611) (lf 2105569)) (node (lf 647199) (lf 10994736874783114616866) (lf 122060220711062) (lf 3244369)) (node (lf 30238247673875) (lf 12819292327) (lf 9371954918370892693662) (lf 102264782405656)) (node (lf 990879889489084556) (lf 106115624206496) (lf 7449960491) (lf 1597620))) (node (node (node (lf 10000375941) (lf 17046683727) (lf 10000375941) (lf 10000375941)) (lf 99517145063557) (lf 1712335) (lf 3178765)) (node (lf 3288473609) (lf 3288719399) (lf 1794139) (lf 3244399)) (node (lf 118209782161559) (lf 1423172670715281436) (lf 9445746397716005191840) (lf 100066027552796)) (node (lf 12819112095) (lf 55531042054213) (lf 17248936145) (lf 13893025846))) (node (node (node (lf 22541666164741) (lf 139653412798566) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 6107603027) (lf 3195163)) (node (lf 1812127763) (lf 35737416622125) (lf 53332555767837) (lf 1474695)) (node (lf 88520954912905) (lf 69823216705583) (lf 57731273252903) (lf 102265856147496)) (node (lf 35736342732817) (lf 98531217821735768159698950) (lf 974903) (lf 12483067962))) (node (node (lf 110512261243017) (lf 468400752277372936) (lf 120960776315028) (lf 3277117)) (node (lf 117108257235091) (lf 1532085) (lf 53332690034719) (lf 14228185172)) (node (lf 981886983952621714) (lf 140200551833775) (lf 7047274597) (lf 12885426220)) (node (lf 106113677893785) (lf 114912455614661) (lf 572024230805094494) (lf 1695811))))) (node (node (node (node (node (lf 286727) (lf 14362894422) (lf 286727) (lf 286727)) (lf 106113677861009) (lf 8560262142083443769540) (lf 140754603065566)) (node (lf 24740957921293) (lf 128104984289445) (lf 47834326425623) (lf 3227973)) (node (lf 117108525703317) (lf 1499283) (lf 69825364418591) (lf 819207)) (node (lf 51129505521677) (lf 1581121) (lf 57731273269289) (lf 1695788))) (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 1351843) (lf 14631420098) (lf 3227907)) (node (lf 1433745) (lf 26941055131661) (lf 123709622509721) (lf 3244381)) (node (lf 30238650327059) (lf 34638710399019) (lf 53332689952801) (lf 10201194520)) (node (lf 2214846487) (lf 140750441808032) (lf 69826438291503) (lf 14362771542))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 56627600613411) (lf 53331750395977) (lf 3260687)) (node (lf 2951695242168969035784) (lf 7449468967) (lf 8255168603) (lf 3187075)) (node (lf 7896026205551422750854) (lf 35738356244527) (lf 7181475939) (lf 109961632350236)) (node (lf 14966841503) (lf 55531042021381) (lf 1153052362061512880) (lf 126456051843126))) (node (node (lf 40134926016521) (lf 8486322024707295297670) (lf 1744981) (lf 3211559)) (node (lf 1220629) (lf 35737416572945) (lf 15101305051) (lf 12885426183)) (node (lf 972865490711134344) (lf 106115691405471) (lf 4353927054535982596134) (lf 11274936360)) (node (lf 53330676293657) (lf 1646665) (lf 7986798647) (lf 109964048269376)))) (node (node (node (node (lf 1204357) (lf 1597540) (lf 1204357) (lf 1204357)) (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 140203706269886)) (node (lf 9887797121270329483268) (lf 1044928033423917192) (lf 531476438915268630) (lf 3162443)) (node (lf 99516339626117) (lf 12148048020) (lf 140202833862875) (lf 17046683655)) (node (lf 3394471143134332141588) (lf 35738289143856) (lf 7047028777) (lf 819244))) (node (node (node (lf 2483200005) (lf 14362992726) (lf 2483200005) (lf 2483200005)) (lf 55528088969251) (lf 5167947789) (lf 3293443)) (node (lf 1695903) (lf 33538124849165) (lf 119311307448473) (lf 3211615)) (node (lf 84023517438318590189256710) (lf 549473243359428634) (lf 53332622934048) (lf 123155503644696)) (node (lf 4228112411) (lf 680003) (lf 16040911023) (lf 17047126142))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 12396644407632502292496) (lf 3227925)) (node (lf 11879587985) (lf 12819243183) (lf 14832853147) (lf 10469212167)) (node (lf 18143619751945) (lf 35738356211743) (lf 106993846205060452603936802) (lf 123155772080156)) (node (lf 53328528793629) (lf 117111478853765) (lf 1007715) (lf 13087752250))) (node (node (lf 79791760605864921497911300) (lf 26940786663433) (lf 50583239802948) (lf 3195179)) (node (lf 46731190542357) (lf 11879702697) (lf 15101305045) (lf 1597575)) (node (lf 32437539397651) (lf 140200686117047) (lf 130857454854342) (lf 123156577386536)) (node (lf 88521357631641) (lf 44535120437257) (lf 8523833403) (lf 117660629778496)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 745551) (lf 17249067233)) (node (lf 385041) (lf 32438613270563) (lf 122060287959190) (lf 3342667)) (node (lf 7822122132367603810436) (lf 64875347238950) (lf 140202699612375) (lf 10200907800)) (node (lf 121506840682645) (lf 35738154827808) (lf 15638012073) (lf 12483723322))) (node (node (node (lf 10000343173) (lf 1695844) (lf 10000343173) (lf 10000343173)) (lf 55528088969221) (lf 647239) (lf 3211529)) (node (lf 2214731789) (lf 270240719472721932) (lf 977398781112287384) (lf 3342687)) (node (lf 118207768879251) (lf 33539064438813) (lf 123709890961617) (lf 92369446043676)) (node (lf 3468267126628559306774) (lf 1613893) (lf 2105583) (lf 13087719478))) (node (node (node (lf 1368199) (lf 139653010145376) (lf 1368199) (lf 1368199)) (lf 96218610196643) (lf 15101206673) (lf 3277079)) (node (lf 1543675923) (lf 16040583343) (lf 53332555816989) (lf 360455)) (node (lf 17593863929864) (lf 34638576148527) (lf 55531914428452) (lf 11274649640)) (node (lf 18143888220177) (lf 56630687899719) (lf 1040503) (lf 116560715481146))) (node (node (lf 110512261111941) (lf 216195324652584968) (lf 50583239688212) (lf 3178813)) (node (lf 10182981044251920580612) (lf 11879653521) (lf 1826911) (lf 1105999)) (node (lf 102815008792731) (lf 140200551866551) (lf 1071984270166769830) (lf 1474604)) (node (lf 123705863954585) (lf 468414498119122952) (lf 2089087) (lf 139650862661696)))) (node (node (node (node (lf 873787397950718084) (lf 117661166649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 2886000675) (lf 876635) (lf 2105537)) (node (lf 647215) (lf 10994736881380318601250) (lf 123709622509781) (lf 3342673)) (node (lf 47830433718291) (lf 12282290327) (lf 9371950412022486253726) (lf 105563317338136)) (node (lf 990878240020267148) (lf 140750441922736) (lf 549499634860179498) (lf 13423247432))) (node (node (node (lf 11074117765) (lf 17047347326) (lf 11074117765) (lf 11074117765)) (lf 92370051022980) (lf 1695943) (lf 3195149)) (node (lf 5435957257) (lf 4228259887) (lf 6376104027) (lf 3285391)) (node (lf 118209782145171) (lf 1423171021246398492) (lf 9445746397716005126304) (lf 102265050841116)) (node (lf 14966595743) (lf 46734143692805) (lf 2105577) (lf 116560447045686))) (node (node (lf 40133852209157) (lf 127005338443943) (lf 5704933395) (lf 3244315)) (node (lf 5570224147) (lf 35737416622121) (lf 53332555702301) (lf 12214255623)) (node (lf 720660063086346376) (lf 69823216705567) (lf 61029808365639) (lf 105564391079976)) (node (lf 53328528777233) (lf 127008023060679) (lf 8523800679) (lf 126456320278586))) (node (node (lf 6198790635083801870468) (lf 468400752277356552) (lf 118761551593620) (lf 3326269)) (node (lf 99516339626131) (lf 1482915) (lf 69825498701911) (lf 14362001415)) (node (lf 1286173) (lf 140200551833759) (lf 57731273498697) (lf 548908)) (node (lf 123705863938201) (lf 119311039013063) (lf 572024230805094462) (lf 1597519))))) (node (node (node (node (node (lf 286739) (lf 15033172035) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 8560226109437932765320) (lf 140754603065534)) (node (lf 24740957888517) (lf 792726454291169416) (lf 531476438915366982) (lf 3211591)) (node (lf 99516071190661) (lf 1532067) (lf 105784551419033653416149022) (lf 1106020)) (node (lf 51131384602653) (lf 35738356260913) (lf 7047258185) (lf 14227767340))) (node (node (node (lf 4630585349) (lf 14227767375) (lf 4630585349) (lf 4630585349)) (lf 1368227) (lf 5436448837) (lf 3252619)) (node (lf 1302663) (lf 33538124898341) (lf 119311441666201) (lf 3277149)) (node (lf 47832446984211) (lf 549473243426676778) (lf 53332555735073) (lf 13892780056)) (node (lf 4228128799) (lf 1597507) (lf 13503516619794991923246) (lf 15033860192))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 53331750395921) (lf 3293455)) (node (lf 10805715085) (lf 7449600047) (lf 6376087579) (lf 3219847)) (node (lf 1253401) (lf 35738356244511) (lf 6778806307) (lf 13892812828)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 1007735) (lf 139650191573046))) (node (node (lf 40134926082057) (lf 1384489) (lf 51132995624981) (lf 3227943)) (node (lf 46730922074131) (lf 11215841098488869093392) (lf 14832853205) (lf 12886007872)) (node (lf 972865490711117960) (lf 140200686117051) (lf 4353900032388126785574) (lf 13892911144)) (node (lf 53330676293649) (lf 44535120453701) (lf 7986667575) (lf 12885549120)))) (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 8264866511433774596240) (lf 647245) (lf 2105599)) (node (lf 9664831620) (lf 1044931881915957384) (lf 119311441649815) (lf 3195211)) (node (lf 117108525670533) (lf 1499191) (lf 140202833862871) (lf 17046757502)) (node (lf 3394471143134332141580) (lf 35738289143840) (lf 15638257865) (lf 15435874348))) (node (node (node (lf 4630683653) (lf 15033172047) (lf 4630683653) (lf 4630683653)) (lf 55528357404707) (lf 414375151351136268) (lf 3326211)) (node (lf 1695919) (lf 270242368941539364) (lf 123709622395033) (lf 3244383)) (node (lf 84023517546408279781031942) (lf 104466155389082) (lf 53332622835744) (lf 10201366552)) (node (lf 4228112407) (lf 811075) (lf 17114718383) (lf 102266795671606))) (node (node (node (lf 581639) (lf 139652339056726) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 15101206729) (lf 3277077)) (node (lf 14027071633) (lf 16040468655) (lf 122060556427418) (lf 10470088732)) (node (lf 17593863946260) (lf 69823350956087) (lf 57181383442500) (lf 10469802012)) (node (lf 35736342749209) (lf 109964384813188) (lf 1007699) (lf 109963645616186))) (node (node (lf 92918464454789) (lf 26940786647049) (lf 50583239802900) (lf 3309867)) (node (lf 46730922074117) (lf 12953460911) (lf 15101304989) (lf 13422362631)) (node (lf 50031738724379) (lf 140200686117039) (lf 130857454854310) (lf 11275108392)) (node (lf 106113677910173) (lf 57729796874249) (lf 8255266875) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 13422420040) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 876623) (lf 17249067201)) (node (lf 647185) (lf 58827831877675) (lf 118761685827734) (lf 3178833)) (node (lf 1237015) (lf 64875347238934) (lf 8265145767599913156766) (lf 12080840728)) (node (lf 720662262378037388) (lf 106115691323553) (lf 7449960547) (lf 12886376512))) (node (node (node (lf 11074084997) (lf 15435874383) (lf 11074084997) (lf 11074084997)) (lf 55528357404677) (lf 778319) (lf 3227913)) (node (lf 5435957261) (lf 270242368941490188) (lf 1008925627905540248) (lf 3195235)) (node (lf 100615985504407) (lf 35738221912093) (lf 123709622460577) (lf 10469343260)) (node (lf 10805829787) (lf 55530505183301) (lf 1958097) (lf 109963377180726))) (node (node (node (lf 1630343) (lf 15435874404) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 1008921229322158224) (lf 3326231)) (node (lf 1812111379) (lf 1450033) (lf 51133398294557) (lf 1105964)) (node (lf 88520954929301) (lf 34638576148511) (lf 57181383196708) (lf 12080971816)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 974951) (lf 117660227125306))) (node (node (lf 92919001391241) (lf 468400752277372964) (lf 121510599237781) (lf 3195197)) (node (lf 86321931657363) (lf 12953460881) (lf 53332690034775) (lf 1695879)) (node (lf 120409073885339) (lf 140200551866543) (lf 130857387475110) (lf 12214255660)) (node (lf 123708011454623) (lf 468418346611163144) (lf 69827243663423) (lf 13422362691)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 6644097059) (lf 12175328519692063703106) (lf 17248821441)) (node (lf 9961593105864873607174) (lf 11678343330) (lf 119311441764553) (lf 3277139)) (node (lf 30238650343447) (lf 105015642742935) (lf 1843297) (lf 10201096216)) (node (lf 990879889489035404) (lf 140750441922720) (lf 1957999) (lf 1474639))) (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 98967120789636) (lf 1827023) (lf 3162383)) (node (lf 3288604689) (lf 7449485359) (lf 6241869907) (lf 3309935)) (node (lf 118209782210711) (lf 1423172670715166748) (lf 9445746397715736690848) (lf 105563585773596)) (node (lf 10671579287) (lf 55530236715013) (lf 1908913) (lf 117659958689846))) (node (node (lf 40134925950981) (lf 127005875314855) (lf 6107619411) (lf 3277083)) (node (lf 5570256915) (lf 35737416605737) (lf 51132995575837) (lf 12214919222)) (node (lf 7969714099905612644488) (lf 69823216672815) (lf 61029808365607) (lf 11274838056)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 8523800663) (lf 139650460008506))) (node (node (lf 7379382255801213173892) (lf 97318121824421) (lf 120960574849172) (lf 3350935)) (node (lf 117110136283283) (lf 1482899) (lf 53332690001951) (lf 14362402902)) (node (lf 18143888236565) (lf 7084410014100092207262) (lf 57731273498665) (lf 1597484)) (node (lf 106113677893777) (lf 128107668906183) (lf 572024230804963390) (lf 14227767363))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c32646898d861a222a6c6c70a991a7e36388de8c471b1c31146838d8e1a8a33bc6c70d05196636386768c971b1c325463d8d8e18f231fc6c50c7d191e36286588c871b14355454d8d6e1532231c69f08c5027e323809e8c7f18fc04f462d8c86027a004c62d001118a631480088c5f18bc004496b92d625ca4a2c04b128921762f3885c883f10e420f4949875e25224d0c57f10f121c6024887092c316544b048fb895a23ea4cfc57b11ed23ce1d988f284a30134128412b809604aa129c04d04a5118e1d684628a9b0ebc2a645a9887216a2225c43308950f261d483c88b4f10e42d34509886e1422283c4370a0d0f2e1d483ca878f0ea41e3406d809201b2035c04900d501a6024806887b7013c1ed43d9809e0f621ebc04f07ad1136219844c825f012c097412d809604b2167c441059d240621f890081030144040407d80a201f203fc05100fd115e21d84568287014c0a1414580a605120a0c0530281098e02a826284cb01541324519887e14621e7c3b1079d147621f851c8a2f10fc28b451b887e146a1f1c3b307c50f7e1d983de8b6311042d843e187660f82443c053110d26761b686170745266e2a1856493330f742b6499788b2048c244494b87ba252a322c645013d23d6096800911ea1942311c6230011265603782869327092c13c499187760fc245bc0cd116d1a3e22784a30a7118960b880090c4a197220fc41f0b4e1a3c36386b8812301dc4b68167007602424c7c4cb0c1126362c487f092c71f4c4b1498b8a0a140c44a498988d211b24c3c4f50a511986330809e930b14a41f3848693071bfc27a849283d3027c0f486618c7e1b143304981814a028c1c1449987ba1262322c6bd0c8924b62ea892c92e725cc21243d187620f424bfc58f0b5617124bec059081525ee22c846c88d31744234855292f304d424a4977899612424bac36b06d202c24b9c3b107661012458c2f1116125c61bd837d016125be09d816492db01dc069496b888210ec2e249698b9e11b24b3c4590915259608b849492c71b8c058496185ea01e4147495f88be13dc24346858d861a124aec2bb0629256e03d828e8c6f1b0c31b49598b5615b24abc343071d1a5634a841e92ab0d0c4a04953893e0d924a8c49f08f5253e27384ce929b11241fb494b80f610224a4c5490a9621a24a3c5cf08dd251608f811b10e924a61dd8928928709142b34941824624fe2f38316927b0f542b3493b83b214c2320c641013d24e616f8394926f077c1ca493584fe24d2499c93308dd24d61d2839d03760b441c149338ba21542498c45908dd24be076891892570ccc495492d8bb61f1a348c691083d24ae0eb838e9253150c2a749278276125a492c523029d248e120827682f707940a740e381c605ea490c4db1235247e2a985d108e124761dd88aa92370eec23a491983b2245e0338154922b05641434693846209f2315c33107190d5620f862b0d2506fe1238355062905ee0df817a9227019c0a84911822e053a43fc1f510fd243e2f2824b06292436091884e9217012c0268318921315fc1258276920f092c2c28278920b139c23f4903840a0bc41d14901837a033405848ff838e0e3a47ec10908f923ee03983cd08111d1e3a38743084923e617b82ef01611a3622980b0859f033416780b08c431884346841e91ef150c2a848f58d8e188a479c3e30b260f7a478c0bb01720e4a477c5970a9d180e22c84888c030fd405e83f08b8f180c2e3860091db17b419348eb8c362102474c5af05da1712473c2d3059e0a3a472c5e106b20c5a471c3370ea923861ee849a91bf1a3c20f48898fc61b9c444437786ee0de405848dd8c22236e287860891b30cc43ba48d7820a0d96278847a86c70d8c1b248d58c3a0e72469c4fd0bfd234619b8774919f13bc0fe88cd889e12bc2a048cb86de0dc405848c9851e088c14848c785da0a3a462c25f0519230e2d5860691830f7424b425584aa0a1a45fc36d0c0d22f600e83b1076610221b2c365016122ee12d8369064122e637887f9111122de16681bb016122d617680b091670bac12d828e91630bac05848af8c3a17ca456c2f3052122ae22c84709153136c23a465b8d8e196a453c4ad01f6058a336c6c70cd922962a185549003200400e48a3889e102a450c6fb105202c23e6c7cd0dc6007244fc7f50c221fba44dc59511352276257820902c9226e179828e91330bcc2e2489786b217fa44ac09f083e1904363868e912713c42f9489189da11ea447c34f0719223626d888b83be14b2444c2ff05fa0072443c1bf01c60502442c4fd0a59220e1258564910303ec23d487f840e02c243ec2f303e60e8a438c09f00da18fc362863290df179418c46498d1618c604f86310c91219e0fb820b0161217e0f2838e86cf21c430286090be620643fc885f0e8a219c3c08337066a1f941b387ce90cf1fe440c886f103e217c3a285ab104616bc37885b30b721e04410887d0fca0dc41b680b110f21d8c1d280c910cd21f61a0887b83be0e3a43cc54310ef08cc2a848758012027c31186c70c81189e00486258c4e1892439c117062d21c630285ab10da208a437c4e5084921b62bd882090d7028c052837e90d3002420f86250d861a42433c28f0522088c1324865840207c405848638b22097c14748618246122a42fc4eb08492176094834d062d) (ReplayFast.packedGroup 6 0x152c2b3469b809601240a943c38efa1b543c6817b940a190208cca2303ca05ec1ca82df0785036e06d8119137e0d1208cc11906891a16309861f10a90d16307861b10a909ce214842708e905ee19883c282330a6408c85c90b9611c4455817b144607441a282728787183c3c84273868e07441c9891702aa286413782730a5e112c34d85510d0a0f2214cc60f107505ee08c85cb115617644f98a23053205ea1a2c05b02a90a66307870c82f7079448b83450c7e191434b86b108961424297411993e628ac4f5817b0136074448b814f02aa06bc0d881190356016c297852d09b2112c34d86990c4e1a7c2f78299065905ee51181e502f60d1616e8345072505ee0f286a102aa016c48b817b13d60f0a350c433086e14ba1e1c9f3145618fc32086450d02195435088ab078617bc34f46a188b211740978343134d0f0e4f98a2b08e222ac34f87b50791036e2ea85ed141a27ac50f8a2b01b60d242ff85fd143624ac50b83c30c8e16942d186a10a0e1ab432d869f1156117451048ab88de10ac23846a194561164455846f085619761aa86a709c1191e50b863f0c8a1a84358850708b222ac237842b09c10f0e1a48a1b1456287c4f585ed141a079450a815500b626a206dc0db137e0f0a06dc0db0787187410cc61b0fdd036e2ea8a2b143e27ac2f68a0d0432245c0a7815500b626a41e1835b0bfa276416085a3065a27cc51580db025e194432d869f02e2136445484270a610f0e2f68a0d0c5a1a24322865513e60f0c097845909fa121c2e985fb0aba0f621e1c6411456001c22e8a1108e2174c1e0833f8a8a1a7a10cc5d513e628ac50f89eb0bda28340ec821906b617fc2fe85230b4a0b042d182bf08ea11bc22e89af064e05c432e865f0c8e0d5433a83c3085a0cfc313822b056108662ea8a1f0bda28344f586450caa190432d863f0cea07644f98a2b145e174422c845d02e228c4097815100b6188c30e898d043215443f84a318bda28341ac890f135d28be4f98a2b141a11bc2e984d90a461a7c2cb85fa8993116c0b784d7142e1322516ca170a0d28ae1d683a908e1281e503860f0f5928a60e78347071d289e30d882e944b0b741a2838c9447187430787f4944305c44d74a1f8bda06a41ae814e940f281c50ec3490c561dd250dc2e503c20e4a50cc1cf0362053a50bc45b097a11ba50ac3490bda28340f289e302f6245c0aa839300b60b743228655025e001c22e80db1422174c2a189ae940b28143114a138c3a1fc2195c45b09a613e426442198456086419f832a941f131c507435d8bda06c41ae4a118c7e1904340862308ba11bc238842b079106a60d381a90bfd283e06d8624941b10e421b85fa94170eb41d785d2941317b4280835c940f18743cb4a05845a151c23485d29407186c3c54a018c3a1dea35bc7670d6d27fe2cf856e93fb0cc43aa49fb869217fa35bc0110036006435b49f9854223b24fbc2690aa527d61b588f893e7116c269846e86bb0d742ff49f184ee09042b7477f80221dfa4f7c349125526ce3f489b293db11644ed49eb809601240a849e986a20d4c31649e78896188434b49e58fa626924f1c5ed0692234a4f0c8770ee926d63d089b493bf07940eb874c93bb1eec00d801100321d0a4edc0ed09b611ba4ecc5ed11a5275e42582330f11275646987be93a70eec2a949d18c5e273e26984d90d29273622484451381272e119871491a7177c46949c98c5a1a241ec49c78bca092c2bf89c58a86159a4e1c58b0776247a4d2c0111349270627c8501112926fe03081e302a926f60aa814f00c225124ddc2950a960882042c2e1010a0ada4d6c785002226b24dcc0190d8526de22e846e936b006c00c80110ded26ce00d801900221bea4d8c4d90a6126be2f685fd065a0b042cd866f813e1afc2d3429b8b360024337829a935b006400d86b293571e2c315c2df0c5526a61ac85e111ca269e4798314934b006c00c87cc8eff006c3bf49a3852e107a479c24711e5265e27a852c92e70a4c43a48f38486251246fc3bd08e92056121822b04f1192621a864907b52046406873706621cf2406c333066e1de2404c23304f920162f08314900321442c4876c8ffb201c417870110e91fe61d386a310e91f8e184830708451ed62a285d28f3713e427e869506aa118c31785470ba51dfe00c86e88ec30ec423f47038bce265a00ec70300391c8636587208e871b7c3bf46fb8dce1d8237bc6db0e851ba637d88008d9f1bfc37446c78e161b1a362c6cf0d891b0e38386c28d7b1c3c35e46b78da61ada359c6d70d651aae37886aa8ddb10f447944258dee1092351c6f50d4519fe023867e8767015c1d943a78dd60e9a1f1c43d07c50f7e21e83de87c310f41f043db886a0f6a1ecc43507b10f5e21a83d687b70eac1ed43d987560f621ebc3ab07ad109637684248037006c21240118022109200cc01908490076404801c8e431c8400e477f8f6a00723b0c7e300391d0e3cd801c8dd3201400e46c790220072362c74300391b0e406801c8d7b205400e46b78ec20072359c77f00391aae3fc801c8d471ff400e467f8dd20072211c42300390ece1d9801c874f0e9c00e43b187620072317c67f0c5d19f633f867c8cd719fc33546578cfe195a31cc67f0c71027e359809e80131acc00446298d7a18a2333c6c30ccd194e36186528c9b)) (q (ReplayFast.packedGroup 6 0x2702494c5e313291a36307868c8afb15f44944a498c2e2b82195c5eb065519260278648913f044452440db8206036a342c685113d2b3e02a8ace8803015c2004aab85f62aaa376c0570dd90f8e02b83e287c3015c1f04a8b907a00445454a67895e299a544c2330f21274e2a1857d13a5051654488ad028929e60918a78951720f400d80190d792656545848a85e30bc44ca43ff89360ffc24a431d863a126a1efc05707bd01be178806f05212c160768920960709642b749c58afa2712580c2970b392bfe1e7847e827b04f424d4afd8892079c2984afb889214ba49ec57d0a8624f257cc44907f12bde1db83bf10d12bd627e88d30b9e121a579c5b10b892ba63a7810d15d1050e182814295e313a40084aef879e11f2576c289006e0a3a51fca3f09150d462ee83510b4a17f2575c23904761af2574c6c301fa1d3a573c4d10be52b961e8840695c711ec23c80ff07612b861b78adf8b5e181a56ec5e1067e190428085fe95b7110421f860495b301ec1484ad780f20a4256ac1e5122d224624e889095a714343044ad182c200d40b24acf8ad60f8201cc03907a12b3618183b2880310041ef4acb8baa0d3c2ff48998c3a226254ac49d152915d62c983dd0ae92b2605680af07052b1e19a8328958b014c24d4ac388e217442a749a58fa6269226ac4d509f214b251ec54514792b0617882eb12ea02c455fc13706412af609d84a1092d2ace30e83a29207187448149eb89aa13e429448c38b121542346cab9118623e41b7868c926b04dc0b248ad82ce06e40b146e38c1e230a0f7c1ff03dd09fe1798288842b09fc3ed85890eb6204410a879484ff27ac3ad827f0fba15ec3ed427f8f922acc3ca857904fe0c345558035115909fe12f825d0fa61b8c13f87db0b0e1f3c30e868d12692ace2bc8795157a2aca10ac215157b0bfc53b41ef83de02c2346c97f15721a32550c36d073e0e7455082ce8797009c1e54abb8a1e185630a8604957316ac30281c50c0d2ade05e80b90a5d2ad651f848695670c3454e8aaa95630b5c1474aaf87da153a43ac247048621d2556c50f09212aae17e82ff0f99269628a89a495530544553c0e701de188a552c42711292a8e1c6839514e60d2c0f3889494bf13d452f4aa1837a182254fc35106a6225254ec03500820a3254dc039008a0a32095c0d502552a661da854e952f16f42f94a9589da2992549c4970922070c07081408c7718fc31d808a951f17a45474a9188b2121a547c5eb11292a3608b8492951717442b14a89821211f401c8162950f139c23d48fd879a23f2542c3d30919172e2e58a109507139c2f94a8183ca0e4a53fc59f0c0929f61dd855694f71f4c27589a494c30b7c5304a7983b2053a53bc23b04721f3252fca5f0c0929d608b84f5092929ce1a68a7183a60e3a537c319062a18a40d7865502590b4e16882d30c0d29b6311868707ad22d617a88b494d71a243484a6983720502533c44f0819299623c847b14c7010c1e7412180b603ac0aa411d8242047443a4a618466242252fc59f0ac529762ef84fd0bf5296e169826294b3153c2e8846c949f1d440868a4e94af1cec086874294ab165c2e94a5386b22762519c82f1465294640f83dd1091293e3a880fd0d8d29362a28876949706940d8852c83470d1c0d1838e9493043407e86e8948f11742e94a45858a0afc13b41a383460ca2521c2bf083d29062a2854e86af047c1ab4a3f8ba2159a51ec6910a8e189a51dc2dd06a20e3210ac30d05fe0bf410a4a39878a08d448f4a3786b217f251ac3590659168e2d185fc94671c04403889494631d3407e810d003928be21984370a51287e17f874294330eb41d4846c9217242c36e42198a8e08624fec83310161c1444a4083810627f43ad4a1786820e3a4fec5f30e26187430d860f0eba1db43b981e5069227f41c749f5874a27d41cf4693942a189c02d8692942b08ac121827694230c54479831686af0d5c18b4083810628442f94a1389ea17fa508c7d50c1e211c3c381190c3a1faa3bfc8290efd020e04185f2941b0b8413e41d580c207540aa49b9906a006c00889b8940f17643014a0583ca0e520a6c5db0f25020e041814d0c3a1f2219fc36106be190210cc22d0aa1085608687cc829b1e5438d8219067e039407680e701de1cf40cf89eb01ca0c3438d803d04521f443e586e1011e1de411e80b305be08540a6862713d10cfe30d87d9067e27ae2c487da867f07944f5833f14070b7c3bc433f93e61f44370839306a20d4c32087d10f961de43ed8233123e0f0419f855093d701840f081548433183c3ef40838106086430e871c8433086408c8714935f0ccc43d498d942e11bc32ec8ab0cb90866307873282e309dc012827a81b703f408687208107281c06d8083068a187450181190431053613e814d072504661a4862a8107039408c85d5141205c40418061135e26342c48a12935f0b84500498d84fa05ee114830c810718744c680ef0baa17b4506861d0dca039c0bd8082864b0afc2fe42b180ce09e20bdc7e10dca1dec16c817b0fe1020e07680e50e7e06640b4819f01060c3411485d50bda28343bd82b1056e1fc4192899f135d0f0e269852c82e317542f68a0d1412039c076834903ca17fc50d83930c5613e416e869b0c82196c0b883c30b0626ba1e1c5ed141a03bc07383c2934f) (q (ReplayFast.packedGroup 6 0x1e52376c4fd04be17ec2cf86ec891f123c3cb4afb83ba2bea5c7c6a90d82138c20e85a6891f123c3d34b898396076c316448f8ab20c3c0a3848f07ca129c25686d90f321e7c3d687570f4a1e8c27e8459171a281c1ec86870d161a2432b8b8f1722074c0f38b89147627225c8c52d105a134c34f4b8f8bd2295452e4b8d89fa2a424e4c43513912e2e1d589c1100529ae27e88d3138225ec29485e90bd60f642138a6a971311640e983890256234c4f988ab0bd21a425c3c2df0ee92e163a589e30e79123e24787570e721dd45c1c33705be24da5c0c4db1242262407480f1045a189a4f4c62d13d20b741c9448f8f5a123c18087950f4612844f187a496ff1da4250851b0d6e2df60bb894e96eb04145ba4a1d943a1d5a247c7ad091e2dee07b810116f30c0c37b4a1d943a1e524c4c3bb1312246a5bbc1d30a59123e23284b102760c0424788d991b21e52247c7570f3a1194258858d0f2a17b41a485ff071e13d429281c7091e126a040c0a30376057401b808096372c6c20f85fa96eb03dc08086e896e700dc022840686cb04441b24b2996521eb2247c3d3091e0fdc02c815c96e30fd4300806896df1bec5a9c00b16a52d6e008801b16b52db627289dc96d714545a24b698b222d44566849696cf097c1904b658c920fda5b1c45312fd25d612f897496c308140f980b096bf07141bf4b5d8942235a5adc0190e41218e45a886284c309842b94b59814a08425abc3410b3e13d43054b5589d62a2a5a9c59116a301c412f832116962a7445b815c969f01c45688163116e010414346ed8aee1bb42b74b4d8b2216ac2b84b4b84be15cc5768acc9693096c0584acd860a2b325a3c0110032006c3674b458032004400d801c968716342c488209683109459fc01900360ec259ec1d902a92cee00c801b00221b1a59cc61311252cde2738a8a966b114c4b54b2f8b562aea58ac60f0be52c2e00d86aa9543014c02b8496917f2a8445f4af580a601541904adb908213bc3a44ac9835e054a560c24106820c8254ac5ab0add202635a8508815b02b440448b1815a22c24fac0ad162925d60568ac083df02b40f7468d815a1a3245ac0ad116925c605689f4802302b40084019815a006200dc0ad003523e60568974916f02b445b48cb815a25c21bbc0ad06ed21fe05688ca90cf02b447c4865815a21fa41ec0ad10cd0d8e0568362816302b40584839815a219241ac4eb136520c627589ac81a313943a3404388f2010c23d40cb81960344147482d8a5a10a4297482989e2139c3a3481986621fee1a1838c8fd301141e747d38c5e1a2a3ddc23b0f091e861da8556831306240c0852c8f0b041c1864767838e020a393c3d5090d1bce08b848c88832a9c320443f868626ba21ec1e70c6110ee12583128863188c19f85ca884312142b3411d8b421a7a056c7a1015a20d408e87e90f0a08cc41a8579087a110416f899f107209dc1208576823b20d43d085bd0af202b43fd8431084210ec21f89ad04661eec3b3883d10f220e42c7881914fa20a43798b2f152a13b43a3882d0a7214f425581c70e4e019c2c581530242086416c82e102391bce11988190baa29f441487fb0de610f42208831149a21dc2ab85d1076e15dc120827704f20b64170806707d226543938487157a20b23ddc835046615e43dd8adb107a2bd43e988190b1e2b223e9c83514fa1f4c4144af58bb608cc2bc843d087e1104418899f1072163c43b8557103217342e8857715ea09044168319022e126a3e9c4ed0fa52bd627e88d30912121c18883e904f12b2643c88388fa710ec21f85390a7a127425581c7105a2c2c3934767887e11043b347a1815a1f4c30e8835087611042e282d70f0a08cc59a88350b121e823e9c0ad0fd220d42c4878504660b7c4cf88390f43248c57a476786da182a057c0d5063102b63b387d3015a1874307883d0baa090459e883d0fd21eec1a78314815b02b43f482f3166e2b22056c7d3106a1e143d080af070a164441c8b37015a0be43dd40af887a02bc22082f905fa15b413247d38fa61e12599c69f05b60b8c32047d3966620e421089b9166e1f4c59c87e9167a1eec05687bb06860cc43078b3a95b7183c56d4b3d85f21e82056c7d30fd20cc405780ad087e1104187834306fe182c59dc83d0bda0c9c1c682a1133d2ce630e82f315931e841ce82f915b62b2259bc2fb0f412cd64cf88389667164457a4b3182360c62597c61f040613bc29e4b2d8f5216243ab4b2b835e053a594c5df0f4917262e48314964f035443a4b0b82462c2a4eac9d50f812536032894c818f06640ce80c7011d20161ac8804964b139c4ee4a3981de28e24dbc0e7136d2c8e27785f294af0c3417e8a569643161c58fc3bb1585066e0bb819a963b18741cf4a1f85fa287a58dc5ff058e17ea58cc1e300c2054a58bc09f0d7d2c561d2839f05ee232a589c61d1623277427585f2961f13ac4ee4b0d8c8a19540974b0b80ce054a578c06b0c721a2a330c66103d5202623d8af115dd162e2c5880893ff09044ff4b0982ee0672583c177099d1e6e505879a931b28ac4c64af780aa015c2b84af5887a11042b8479b886e1e6a323c4370c8d263621b898c95c30ea457b49cd886e27324e0c5df15e921d602688748b970eb42e5411d809604724c5c437131513262f884c88ff319fc3fc4995886e) (ReplayFast.packedGroup 6 0x12b40828c1b0f4a13f459687a9159617344f04c218b9a154260fc03f079d306e3db858d0f861ddc4ee8233180f1e844824bd197a226ae3f780730f821db41a787a705f626aa41ac8350be52f460398bd10eba301c3b187691836040c18682290ede30762c38a7c98372f443ab4c078eb20d3c3b483e5094e1dac5778a6a97a301cc5e887b1180e30361ac87c905f61e5a5dcc52d177214a2603cbd10fd601cc3d88c0d180e1f9425387ed13b2306617d87c8980f16343f0890f180d2f460398bd1069e30564938bf985f61e4a5e8c073181a2fe45e884a707ca051c6078bfb85f61f5c315878897a32f445fcc2fb17f52f465e882fb121e2fe25e8c2fb0f5e18ac5e84c0d981a30543d184a7182d1f4e3e983d8982f0f942ac8a6b0f4930563d18b430f3a01cc60687930ab2304e3cc87a918061dd2327c3bb1312246c236822d046a1174314864f01e53046213846c981f04ac5354c0d80e61e4c48787aa97e32bf452586410c5a2fc432980010259302e1e08556973b05dc5ce4a5b8ae615b41118a5a935726ac3ec4bdf817e2f7a604c23314f9301e3f88c058ef6300e1dd8233149a26242a984d909a617342e48b590bf930064e683f097ff0c5418b812710e928be517846e97fb167c120857094d7120c5c58b8d11a610d41ec85e90bd629ac34384d90d3d2fee3ea862b0f0d2fe64858bd097df0bf417f8a1f15560ecc2f6849b09ea2b2a485c62b05be0e4c0f381d31686242c3d787cf0fb61f443e5831504662e5c123866e97a32d0c59387810eee1de418a8bef0bda09ac1348acb17a20fe2337cacb0b8e17a448584390cdd2fde1e2855297eb0eec1f883f50a4a14841c9826f13112fce5a18781164e2fbc1f883f50a4a09bc1c94bf19432188c22e831701aa11ba5f7cb430f1a1b543c1877d0f022c9c5cb85530b9a2b2a593c78d07761e02517ca2f0a5a0c5418b81d303ce2c9a5e8c52507252e5e28084f90776154c4c485cd0a8a136429185fd0d3e0e4c52282e50c812da62f485eb09b2171c18a8b59848e107a57ac5d30bee1592577c4fd0eb21da41a78a1d862a2e342b085c6825713f45d788d31382173c487848902561ef24fdc34f121d249e1a783490f5d229e577804508f9123e4e9885880e72f4417c80730f4d0e064538109076501ce3cb8073091e28741c089270f4a13f418089fb0f29249e09d8b688de701440b140f7940e12341ea881a80e7287424786f300f601cc07b83e30f4a1ce427e81df0a5e110c2ca840a81ef2874039813b091e1bcc03d816501ee09043d4892707a61eac2a1857b0acd03de1808b59064101ce50e86f300f6123c07b8073172d1bce3d4848f07c2249c3d5879d0f4a15ec1ea84fd0de501ce0398927060604041d94381814e02a457a8301070103de09980f702c52b062c083d50de71bcc5604bed82162fae23d8be989ce26ca5f3cab704f52f96468838e97c711644c2897a97bb11945ee847a90f321e44284a1d943a2f5617c8796943b0c0450e4acd85f21e8a50ec2f9143901ce09d8bd5092e058c0398acc97c30cdc49c4bdf818614ba5eec8290e912f6e4d087a8878713e41e14bd9959a249a5ebc99f0edd2f561f08926891f123c5e84bd38b2a22d44644bd185f21eb25acc1bb16b20e02247c2f9091d2f3e11c823b00392f3607c81070039123e24787a697970e3c1c680bf05b619825e4c6230cca0942247c2f9091d2f1e11c823b0d852f1611c823b0dd12e9e11c823b0d9d2e8e11d83d090db21b4411858710ad21b62c0886c891f123c3cb4ac1890e173c2e885ff1582159a5ccc07102022d240ae81ed0161169618087d4891f123c2d284fd0f4a12843d145a5891e16945cb4b4980ee07e40ae45a589420c044fd87d4891f169408b848f094e2dbc3d245a5891e129c18085a50f4a13f44468b848b4b0c0c1828ba700f616945cc815c8b4b2e9c03d81f903da285c2ca85a4942f2bd45a483208b4b0c0418d8381059a0a3a247c465096204ec2478ba7142e1694072830117460f843ce8bc508de11c426d83bb0e9d2f162e78a13093516962478ba7142e1194258813b07c20c141818301093613d42d284db0e712f0e2fe83510b4226525bdc57d0e9d285e5bd8465096204ec1f08bc1060a0c0c180849b09ea285c4fd87cc942f002c038815d038e07e40f680b104b6285c19045a5978616944fd87ce97871f744fdc5ed13f5169650c852d145e071c0ae80710cfe1f341a485a497830c0446c4bbf85be1e225d3c2f9174d2ef62f98bbb89d62d125dcc0c103d12ede1c6838f05ca19825dacab704f90eb61d583ad100613f42434bb3951e174a2d2cafd0a5a14a42ff85c703a611142d28a8e974f2e9c3cb4bb1817219825d3cba70f592ebe025804f091904ae21a83ab08b213f446985c70bd217ac2d2812b175b10d41c9882d17520b741ea841e8257074c0f38a8f0c8a22ac32a812a975703dc5cc4ba9872620b429782e513cd2e9e1808a1c974b24e43ba4ba386921e52376c6ed17431dd45cfc3370e712e762758198891f0be42474b9b81f2041c37d4b6f89fa281a5a9c76b13c61d6a376c38d071e0b7c0ef8736891f2d4c3f787f5091e2dbc3f683010f9217b43764b6f82760c141818b6e96a71e9c24787ad16a62e5a5ccc1010ded2d4e09d830506062d4c37b4b978f4a2e564f18b938602)))) (q (q (ReplayFast.packedGroup 6 0x1e4c17d892714ae077c3d785ed0bfe13f43df84f506660e444bc874305ae287c567c07105220a1c2488595159d1ece039877700e61ec43d986dd023a1e4c52b81df09b60cdc17d89270f5e17b42ff84fd0f7e129c3db87c30b0e0eec2fe839111de14c416d89cc94af295c17f8743847208ec3a14ab583be0cdc1c74a5785fe295a4d5c6530259047608e89aa8ce70bec3ec412b8b0a0f5455a411d825619cc08e8bed0f2d2bbe17e83b093c313f41a78acb0b9e17a42f5831510ba121c2e3852f058a1584223c5a7083e1b04223863092431efc4f189e08ce704ac08e86730eae042c23d86ed89ce1ada339c07302560474339834f1242235c4d7832b0dda2a9617d87789243235c39c810b17b919ce46b8b7f0e75126622c845d025907362f984eb0efd04ae08e812b0eba19cc03987b1181a1fac0be80730f621b943f087e7039a13d427e87ed154a1fcc24c8920954b092c2c1843b0b922da20e6c4db0bfe14b429485cf0bd217ac18a81dd039a11b41238aa48ce704ac039875d0f6204746068672945f092c4cd46738fd601cc3d887e1028e1fc42c48a2f09ea13f43f68b810fe612643394a2f8b121fac37287e10fce17fc2e685e9062a0c5c11a8247048628bc09381290c5e273c5dc4a2f8fd60c5c08b890f0fe616243f087ed118219ce60287e484db092c402412b80e604ac0ef826d0eca1b443ac8769069e136c1c9838f111a14c419b850112ba148e06182e7813e19cc173426d8256077c1368be10f0d09b608e812b145e0d3c0ef814709b62f444718393111a1a8429882dd09ea140427e863113f61a74324852310ae09b424c884a84db136c0ef88e3111a14c45e886a107260b74318869d0c92148c4108b4304d9148e2c48bf50a4528be0398b7e8a47112c0bac3c114b104ae0ba834f00e6148c09587690ed613f4577877114d60f945f185c7062a0f7c268859f048217cc2de85708257148c0958a2f107e278c17d87d4945f148c095817500e60d3c0a38a2f09fa2fea517c34f171617fc48785c70b9a173c2f485eb062a091c5b2884b0b1208d45d68a2e96cb171c2ff85eb0bd2303c5d68be28a4704ac0ba8523069e04745d484f516c92efe0f382e307252ea61a785ff0bda0bec3ad4b818a8615fc125843b16d3045c24983d30acd08d611a8bf68a4704ac0ba8523069e047417d87d514eb17b44728a750bfd2d964b283168c9f09ec0b8806a8a4705d44fd812b069e047429182fb0c9e13d45b2849990e612625b2c9fb0fba242e4b288e48c9f0d3c56585ed062e2ea43ee4523869e148c17d87cf0c561e02291cb4300e6051c24189fb05f6148c280834f04db0c5421b8247048609b43274523869e2b2c2f6890b0ef109b6291852107260b941368b648c9f2f445f8831682571d5c3d18175069e2e045e88b8b00e6051c5df8b430f3a1e943d4864f09fa234c0958b68977f0d3c039814707ca305c60789fb10992eb626c841e97031d5c0ba834f023a27ec5c087ab062e2ea608b88c097031e8c0ba89fb0f3a2d0c1a78c1282eb01cc5c0892705f605d25c0c0730eb205d403982fb0f5e18ac3bb4b598452267a4f0c2fb0f5d05d60398792823b01cc0ba811d0f821db43a687ef069e2d62337c4e716890666162866e823b047425084ad02ea01cc0cc87e70fc21b943d8875d0e7e1fb43f28c0d09fa2bec49f88d30b8e27840948315058a13745474199823a12b4250817500e606645c087650ebe1b443ac876b0ec613f41a781df15960c5442e839315f620b415d8a8e970301cc08e84a102ea06645bf81df175213f41a78acb0b9e17a42f58b8b17012ea61a7832b0f112e062438bad0b8d2dfe0ef8be10eed066639d87350e821d2c1a784fd121e21744e088d30b8e17a42f581990629047608e87ef0eda01cc3e0834f02ea1d345acc32b0f15238e17281db07250cae16f8337071904760ba88e30eba01cc3f5873f09b61ec437287e10fce2d641b0835f16fe1f9425387ed09fa11644bd8b8d0a5a14a4237842703ba05fc547833f13920cac08e85fa96ff01cc3d88b5906be0d843f5873f0dca1f843f3858d170207745bf4b818b1a1fac39f84db0dca1f843f3853108922dfe3168b810fe12d6603987eb0e7e136c3d887e10fce248425387ed09fa11644bd852d08de00bc0ee81cd17fd248603987eb0e7e136c3d887e10fca163449089e10a4a1fc41dd898907f209ac18a49e18bfe243c2e385290bd217ac18a844516b124863f587e516fe136c3f087e70a5a14c428084490fe2248407489e096ff03c41de88a893c321d418a48e382ea01cc4f0873503be1d641a788e3071d10f60e9843c96a708cc4c449e182ea27841a78073028e2d4c24184fd09620f9460787ff104e1d240ef834f159617a42f58ba896a705d44f0834f16a61d2c0ef8bbf072525a64b485fc96a727841a784a716a6077c1c982e505ba0b7c5bf4bd1809601341894b7f869e1e1c446850113f619245f94b5393c227ec25387450b1a278439b87490e820d3c601874e93c301cc36e87b30f721ef439d81df09b6223428084fd0f7e129c3db858d15fa27a45c087c282eb05d45e8810518361e9a0bacbd102ea041460d87968333091c33781e7175905d65e88105094211942788c1b13c22d4c5bf81ed02ea066260dc4f1061a0bf423f8045047927860398bd10942) (ReplayFast.packedGroup 6 0x17444a149d583ca27541c949e39016267c2d349d585be27524f0ca4702aa054c13c812f01de23ca4eac78d1313163453e42618f4e026413081e513121ce407689d189b622a40aa80270c7126263d3809904c207944c488c30eae1e743d389d109a21ea44cf8a6b0f4a16544cf85f30f5616d44cc49d18f4e0e3c3cf86d916ee14b427a89d10f2a17b419883b893a326d44d5c4eb160d26263d3879f0f321b644c487a90776161c2a9891f0a8e151407780e713a126260cc87a884c31e9c04c826111870d3c1a48b930f2509865c38a80813301cc38b872d0132230c13087131312039423785cf08b21cbc2fe872b0332267c2cf87230e6215d4120825f062a1c62461c0731185263611c823b0e41230e389871712d208e411d82ff0e41026604c80730e5a1c5c461898989b6036e38882fd01b5230e072846f0ba2230c397409980e61c5c130809892f30bec38d4261869e0be438c409984ce01cc39686c90e3e1c94186872f0b12026426884db0e2225e4391899f0e6229ac2c7872b07ba098401e8b73033a067c22981b7042525e61dd8b970aa617342ff409980e61cbc2c482670e5a0c344c48723133e1cc4535858f0e560f7404c826194b60984182872081332dcc38a8443156a04642988b5b0e22026438d4969861a1c5a4a5c2c30ac918e623a853102aa02f413983ed089601b431c869c92432adc0a9419b89d6066a46bc3c108e923462f988a789d62d6a3fec6230c6a01b21dcc5230bf90cce2e785e913190a962f584f90bfd087e5398b331545024e08582ff061a0bf445388fd0d7901ce04987ad00e6068e17e82ff15d61e1435e407381261dcc04980730f8e1fd40d187ad0f220b7c3fd81448347024c3fa87ad02ff1e44198814585f61f7a08ec06510e903365438a8a812701cc04987c1023a1e9c3f7821f02fe033408582ff05fa0074038814482ff234417d810b10221e2c3a687d9069e1284256884907be207c0bf88530bda16444028bfd0bf905fe2f6834f0e02201c417880511ca23b456381a306a217f41c6838f049a045c093859b054a0a840b7817f05c6071c0ae87fd112a01641dc8032843f024c42087ef00e61f041a7811d0f4e0bec3ec821f0b2a01ec468874d066620141c6824115612346081856b85fe157e5e7830c843f1f0417d87d90bda0d3c3808807105e099c2b5880511ca2b2c2fe848308b2049c12085030b3e0b141ef85d30abe087c2cb885304a615c433285790d3e188c2a688ab005a302a43dc5430ba515ae42487c1069e1c0441781470bda201447285fd022e0d741628b810e9a0ccc1c78329171205b44d54093812621ec2b5810b00e61ec417d87c906b22fac25089d90fd921ee2b587968e87161c4774629858a2a3a2b5c87b0126042c08e862900e623443a1834f0ad601ec47f81668ad721ec049811d05f618a4066807311a21d0c4a589691709033608588d708fa11ec273892113aa25e417e8491092a2a841d88159047623f4066828707c215ac14849d5837a1462490c10b02ce05840288071026a2bba3a1c2fb124e1ebc2f689d50e8623f450f4743821611f417d87af0bda295c0be89270bfe13d44bc8743079e01c40668ace90f701cc049862911a21e4c1a7892110f61ce2490c0930c52235a468c8d105f6235c40848d191ae2e82314c09300e61284314892111a225a60ef834f071d2346490811d01260ccc468810b061a08ec555492181261284490873905f62e12490c11d012612b4490894b89e204144a549218126041408e84a100e618a41a7892116fd252e186823b15fd248636c87990f3e27844f181c70f2a1ece5ce89b48ca30bec3eb462992421e4a066c167115a03341084093823a2fb408e809317b906662c3898881271ecc0498073023a0d3c1338147062e18a408b84db0ca2120c5c581988ca30bfc17e86510d8a1d2c11d8ba88ca32e0456e4629869e2da45e8894b16ee2fbc3148ab50ca1252e0cc83a912f5024e3d9896900e61e640cc80930f4919461a78bef16ee0c5431481df072628742984199869e066418a4093869e1dd45df879f0f321b6408e81470ca22fcc26c87a9062a0c5c04980d508ba049423883b517661eac2c9894a9767150c1278bb28127045c24187750f3e1e6436c88c10f56093404983c5046e22925f9c483069e1dd45df8ab50db2051c5bb8629862a18a418b4b778a022dda291c3930a620afc2914a1d8576148a0ccc34f16d22f4427e89e1143a21745c685c703ce0f540cc4bf189b2107c2e34bef83ce0e4c061853092d304744b48bed8f462f8e17e82ff0dd22f143c24969823a25a45eec79717730bf417f87bb0df52eb611d830c92d31ecc08e896909620f941a78a1d16ff1e943c48add156a1d2a56ec10305fe2e9c1864a1d869e13f450e8a6a92d31ecc2538651869e04740398add0ca225a408b8b7f17530c340838bee95bb120c1a7814712d2045c56e8b8182060c345bfc23b17dd2b765b48bd10f321dd43ce87a90776307411782370126117406a847092d30d3c18b46558b0e0eec2a746518eea2ad439c462996d218a423785cf093217f432a82c50c8918a65b480d5025a194432a864b0c8a03cc162802f12d102660e38b9c812718bc31486230caa04b404c809314962b742f489ce96d310e421b85c696cb28f42aa47b380e61ec43de811d0f66)) (q (ReplayFast.packedGroup 6 0x17c08e4a0b822603fc390404f809e01342b3466b8bfa169c2cd88ec843b201447685fd058a166c10e85a70cd61b023e5c7cb0bda282a50fc103143b0bfc06d830c93ff295c3c949f994ee0c324fac2fb0ead06960d28316843b17b410e8804835706ac18b49e981ca2e7232ac0eb0ca915fe2f2857e93c7179c5ff4655877e1952223c439088d278611d8ace8257178c09548658c36219240ec61b103903de2f180f6875f0ebc51e4081838202024eac00b169d273e0058b50839b224c0e649cb80162e622bfc57f145d27262ef8b8c8c2f185c4fa43b98bc60ee24d5c04f139123f625688fc9317178c49e496982062eaa337c4ed0cdd250e17c8a1e88e71744239465d8bd217ac2e7865c924f01245d841e1839e0782478c4ef0ecd230e00c8011161522ae5b685f291472c8c5d048658be613944dc481d8be613945ad4699880a00e601c840a843b0c9c10e82528cf70ea41d7854e8cbf019c13d4655810e08dc02e80328c53165445a8ad7016107ae03d84af0b2a0f0c53383e3174604e62ca807b095e0a3414882cb116a219409c8164812b02540f543518fee1bbc410881d0e8a1e0422c85fd06a217fc2d084671316148e26f83c108d9119e19b81db05c60e421e1c59511450eae1d583af0ac50ee622c8726825f1cd411d86c481b71d5411c823b0d65026606d85f5070a11943d3812f077202641e182f90fb21f0419889f90ff50f0e06d82fb0f4d0ee606d87a7069219ca0f0c1e10c810b9640289ff0bf904be06d878a81cf0c043c940db870a17d403980db0e2e0ee407382e50ee9039e46180db877211ac06d862903ca1a6c1c7852301da039c0778b6905ca0f0c09784d908ce273c2e9877d147a1e32291c1e5071e2da41728a2b0a450b960f2885f05520e4a097c12f05ca14c2291c1e507260554478865509b6136434c85ff0a02148a32ac947025d18a61dc846b01b608a418680e503ca2a04137815481b70ee4114830d070a17d4039846b0c52036c1c285f500e61b241dc822903be136c55a812f12d203944a34629870a17d403983b913961cba1dcc5f5070a119404c433380962c32097c5ff086e04ba130c0670b1a09f2097cb7707710266097809904c20ccc4f78672866704bc04c8701100e20bc130865505f21f041a7865f03c2073c33d83330bfa17fc32382c506290cce2e78333062a22ac31485c68cf7052418b465f8f820d3c1c783310ce511c62e784708cbb19744a34655825e1e2a291cb691439148617f86b2825f04bc130846b85f60fce17c8926854716243c6412f813207941e1839316d21a6c1c782a307e60cdc16d82e305be1d04097874f133e14842f485450bfe1544280858708d5148626c899517e104be09781990e9d0fce04c81e50d360a8c1f984db0e6d0fce0f283c316d228641f98b770a622fbc07688a904e605541f6865e87e7079429684fd0a622ddc50c8bef07860e4c5b4838f05ca17f429182bf13d21a2432983f300ce16344e6859713c10fce5b486411432197c2098427088e0f5c4a142e59432173c608869885470b9415184d90132079434d826702fa0e3c5b4839307e619545df833105b6148427a850113c617f433d8a6b132919ee2cb89ab08d7155423583c510e20552290c5ff0cf61734290465583ca0e4c5b484d309b21a6c13389cf0bfe17f428082bf05ce23c40aa80ef01ce11ac3be8b650f190fce04c81e507262da41c7826105ca0a8c26984d90d36099c0be807307ca12e41f98bbf06620b6c4ea850113c61954535c3af0a4119562fe850109ea2da444a85970caa26aa510c5870a9d278e2e68521151d275626984d90b8e17fc2e685e90a42107c17d899f0fb514861d4855510150fce0f2839316d20e3c26c869b139e17fc46985fd09ea140429082bf05ce23c40aa815308d6045c1fc83f30b0e0f4c249884a939f1df434c42a381320b944e781e50d36099c097cbef03ca0e4c42f852d09fa14c45bb83c316d226dc50c865f0826109c139846d01de173c2e885fd057e148c316844710e20a8c329862702a60884126812e939f02640f2869b05ca14c4222852d09ea2bf45bb8b6904ce05f41c781990726286450e833113571f6c4d589b885cb02640f282e5071e0e4c1e189cf13aa278a50ec699064b0c9417349e387861d7c368876516ee14c45f7865f084e11b42e885550edd273e04c81e505ca0f0c1c9838f139e27564f184f513aa1d524f1c4d90ebe171c2ff82bf0bd22f5c20f49cf8ebe1b443b2817d0a5a14c427a8445139e2756198875b13561ada4e7cb770a4617f434cc5ed0bd217ac19e867d0d2919ee350852f0bfe112c2f48b910d31197e22586990d2e1a7c31f85e90b45106e16f858a85cb02640f286a10d3605f442f839305be0b7417289d509b2287453585010c8a18c433d89cf067a079434d85fd03ca1a84280809f0d7e197c20d89e28cbf17f40f286a10a02191432f83c3132a2f0c2cb8a47144129ae350852f08961a6434b86590c7e282419e4a1d813227540f2839305be217c350817d143a1484033858d15aa11ac1fc4a1d943a17fc2f6833c943b19f42ff89cf8bd21df44e749d583ca0e4c17282dd05be217c1e186a10d3605f45bb852d0a6218b4322863f0c8213f4344867b0d2e0cf42f689d508960f5c2088413084e250c22385fc9287160c23a846d154e) (q (ReplayFast.packedGroup 6 0x27720e7c1cf068609ac3d282f90f7d0afe3088b2284d7073c15f834104d50c9622d846e857f0d041a182f9057d0b7646e898f09e50afe46e87c10c1e0794122c60915ce265a0f0c22b048a26ea0e7c1cf0682078418081ea839f078415f87d10dc2183c0e780ed0e7a29ec2f942bf8682078417d826b8c1e182428a89b484d3079435041e18ca21e920e7c341039e07840f5c60f134a18220f0c34108ca07843078609162a145458784f283c30d341a582fb0f4e1ea40f084d911ad07860f28083072a05544f980bb0c8a18fc35886970a1214bc22583ef163d073e30888db162a13945a34149834e2caa08cc82b023104e62ec8a908233200c37e889481170acc157802b011502fe3a9874d0ea22cbc3a540838272175404c851f03d6020c0a48795069217b45148b69071a0e3c2fe86d90f321dd405f82bf02320b9c2204149810607ac4f78794810707ac1f9808317a20be436e4083827217540f5808304d20fcc1c6809904ce0e3c05f81cf0a3e09ac16d8b6903c21a0c16e8149064a104420c84e114310c96553831705ce0be43d742e7852a23b216ecb6914560462135cb690ef21b542f6832484d307ac09c81d707e60e3a0f5c1390baa026417d826903d60e341c780bf038e073c3ba82db16d2147c36c87990e72046407287b283d70bec0f5426985f604e40eb838f03d70c041a787928233175432e86470bfd020e09c85d5013211940f5814704d2046439a875b09de0d2447f8082823309ac1a48119071e23c439b426b8e7a1de42778767127109a60eb89ef072a280c3ad41eb8baa026417d861b03d62c8c39c40d18c3617cc59180d083d70bec3ab81d7174a04e62ea809902720cdc30d8b068273175404c81390c362d0209cc5d514ee026204ac0090e5204e400487870012210c04a8acb1562147c13487a305f21ef204ac0090e52025409cc7a3024b2f8c3b4409580122b2c1958786801300244328ab0801304e45658ab1103a0024092809503d61dd450f82fb102107ae198861b0396228c0edc2ff16660bec08189f8839727d43ad4095824a02545658ab10a3e17545e88b69071a0e3c05f81a512ba1982092c125066e20340c0c2fb0ee9049604a8acb027200240ed8095159604e4004881d1562147c0f58181024a072c2ca826a84e71eac1ee87a484d7113c257861b05b9072e0e581830f39072e2ea85ed0439060e17d87ce824b186c0be838d071e119c16b82db038e072c09284af089e165413941258baa15ec5b48bd10f3a1fdc09285ff06a213d425289e1117106061dd818117a22da40c141eb8c36147c3b286d10ebe07ac3b184af089e09ac2bc82dd871a0e3c16b81c704e72334272896a84d717541c6838f08ce0b6c0e381cb0a7e049450941eb8da21d941dd818103070e3c0c1827283b72da45e885d5071a0e3c0ed81cb12ba0b9a092c5cd151e0f042a74095959604e4004881d15621d644ff85d517f21ebc2f685fd17f21ebc2f68777066e1e4c36e87b90baa119c1c6838f057e072c04f86bf0cd61b7c2ac857d03d61eda004c5d51562147c2c48009024a2f4422682690efa02542fe85c70b9a17ac2f68317062a08d4121833d036219e433a86270c86049c28340958baa2ac4004851f024a09a43be89fb089a02542f485ed062a091c2d386b90cb20cf204ac5d50bfe13d4558851f00122074092826904d617542c4844d04d20d745b48bd113f60eec04a88ef05b90d76123831485bb169c35d86b90d821a2432c83db067a1804472835d0c6109a65b485890baa08cc16f8277072609f412381a5124d049630d88aa80132ac440e85d50b122da428f832b11c61ddc5e889fb001217f42e385cd0bd60c5c18a82350362091c32286b10a0e19ec4f1400985ba17542c48bd111c62da42e685e9062e0c5411a82470486169c36086bf0c62072c0928393001209a41d4855285bb17545e882dd065617fc27a826b8c361e04257844f15de14e204ac5d50b120eec2fe88ef0bfe27ec04a897b181610a42a783f904d6172204acb690a0614141aa8a43083e198c04a8392889b2f445b485d514760e3c0d28bb685bb17542c488e30776060416e844d0b9a27dc18a444d8baa16245b485fd0bfe23bc2d386c10c6206c418b4139827207d617c87a882732b745658ab10a3e04e417c873903fa233c3ce87750b0e0eec0fa88d9136a27a456141f58db22da42ea838f179606a42f68b9282732c3417c87570db611343ce84af0b2a01ec09c81f514ce2f4c022823e889b0eec0c08be507761b645b485d50a3e071c0ed81cb03061e9413984a502760b9c0b082bf01ca11c42fe42738396076c1dd85870afa0b6c5c486490c6e0fc45b8844d01e209ca586c589161a0be439c88cf0f3a30243ba4b4181a217ca599c2fb0e792c361958b0b85f21dd20c1c3bb123a060c4bd4181871a0e4c0c0818708e92c1e2f98aef89ca26b256ec2f90e2d2b5e2ca85c4959f004c00587208b4b0d3c3de83490b492b2e1a78c1506920be45c948cf8c36233a40ec81d156317542fa838500e602643944aa3862a0c5c127824d128929f633785f28087010c5a0847894ef186c5914a6b89ce26d2443c49b110e133a51ecc1f08fd113631f869708990b962f082e4945f010c57148c5861a0bf444f41f583ea24d21e1c045076104e6257807b0786231409c83e2823b) (ReplayFast.packedGroup 6 0x1274098420581f21fcc17c87c506862244426820512821cc2102c4ed095611ea04cc0f90fe60be43e287dd068626bc07c87f30a3e0be43e287dd0bb61d441cc88450132216c1028b1487331d442788399162a216a1ccc0f90fe60be43e284f10d1e08a440e885714a621341b2849f08fe21b43d042c98bda225a10ec0a50156083a102c4eb167507be08f8149127d072608f81c9029d03e642b878f115e03e417d87dd09a2081416482f90f8a0d0441b880f0e161c2459d84eb09ce1d4442281d9066a03b4590882305fe0bf4211801f03de216c1b7887f04ca02cc10e89610ee108762ed8a1083df176c2f681ef037e0872164c85304aa0ae62728b3a84ab187c2f942058e620bfc07c834105f21f14102885304120952102c2ff01f20d0410282f90f8a09562ed825505fa1b1a12ac107061a00dc439815c840b215c17c87c50f1e0bfc07c8341106e203c3858709038e0e6445b81fb040a2d843fb875110fe0ae43ee885b066a095442288b902161dc4186823305fa1b1c1e1801f11fa11fc466816b10461344224853084ab0cd417c87c50bb6203c38484db03df17b42ff850109f223b42fe8531052e111a07cc0f910ad056e26d85db01da05540a788a913e6251c29682c907da02f408f8027084e0f2434086430c7e1884284835f0b4503e646782f301f21cc44678267106a211458e81c70e16056c0f7883d0ea2214c07684db08ea0f1431c415b873a056c07c8b1d0d1e09520adc15b119d095605580a50c3e083a07cc8cf163a1c2c5b082eb01f2056e11d823905fe1b1a07cc30d020e03e40ad82550d8d233e467878e886328e413e827700c2090c21848cf8ee220d44228b1d038e0be43e28837101e1c2c467873111aa214c41e820305721d4407682330b12247c1e28219137923563b888cf0e6208cc30e8835108a0be43e28b1d038e20dc407870b073a0b5c17781ef0ea2162407682771152091c12183c51379233e58e870b16c20bbc46a48cd8a8e090c14a8220906b187441a48b985fe0bf4363823b1157044c18642c989b624ea14fc2c9053d228e30f84ed0be5221e1d2839f06d622c2432c13301f201ec45d8b6102b920e60418008906b17cc2738b3a903b0444081884501061cc2347c17d061a0bf4527413182621c2c532861b0d1e142c3e946c1889214a22d8c2d50b6115262eb858107aa1b021fbc1e300c214c4061827c868b19241258332825716342ec824b07aa04ac1a2895f0ad213fc2a585490b920c64163812707ed0e0603d84a102762af4181838102c500fe01f83d0901b16445a54135826a125a1fbc94d112a1904222862300be0fda3fbc3a5073a08141b1416b8bda0ca4476816b02da25ca3f4c9a10f0d06be10283a482af0c6418a81af025903860ab80e114d11f4e1e68b3e8f9f1d743f989a10fe110b615b842d0aad1ece41485f28ecf0d6453a46fd8bda28da379c3b517d211fa370c12308b2122c38183191282090c1258247036626ac1ec806115521a1a077c0ef11bd1b7e41a873e8cbf161432f46dd84960c62360c123128224a45ab848c8d43114c2e2467985fa28ba33ac4fd091919ae088819e8cc7077c330c33707290d6e2738b5a864f03b453c42c186b60c9c16085fc8cbb288c449423f8b222a52098c49d08f1005e0068017026208fc07c815c8c8f116430085030d2221a430ac689024e0f64245460188b2281c24381270fa517ee2448487025226aa2e5c5fb0b8e0af454745078b222562282c0530de511c60888471061913863f8877b04661d72238c7e90899119e1a1890e889b044423f44418d8e15ec3614419899611fa208c20716c201ca1a2c5d907aa16042b341cf834e2b220bfc439162e16a2068c4e9161102fe12f8b4c8107020c06887ad01a202fc041817e81fb043407e86bc81a302fc0688811017e034458a84eb135a0cc453d40d186020d140e781d701a2277a0e7c411068a02fc0e7844108320e4a220c1cf0f161cdc3c1877709b603b40aa89db08ea2fbc01385cb0c71106616b833705521d343078b1509a21d3c298899f0332110c3a8897f0e89104605f86110be613944d6833701a10afe15f860f17790d1617d8b1509d626d2122c2db048902fe04180bf0832104442a81d70ea60d14591442981620ddc56f40bf817e075c20843ef916e0324147417989ca109209ec13d02f102fe30780bf07de1e9c20cc1e50823073c1c743f38a2a221a1f7c0bf0e7213bc36d89b50a1a18542d785b7107214f205fc1cf017e0fbc4ef838e87df02fc30785f309d6073c42f8b4487b706ec1bf40bf85f2020c3088b230e76176c28f83db0e9602fc55d859f0e9e150c2bd856307a62ab4251857d0e890f6e0e7894086bb25242b2859b044101e603c840686a3018c02e8aa2869703b4498426b96aa17ca0e7c1cf01061eb417c8083039e1f1c1a187df05f61eb2122c0bb05be21c20f5c60911ba2daa09cc435086e04e20e7c1eb039e2e840f58341039e0e2415f82450f4d07ae13581ea85bb0b742f941eb83d60d040e787a511ba1e9c1c482458c1e09120f5c1cf03d60cc41a182f90eed07ae1a082fb03d61f5a0e7c1cf04d60d2c3d381e50c1e0d04122434b839e09ac1a0861115a626d219ec4f50657183c304426b85f2183c13583410c1213d438187c11622223439d426b8682182456984f50e06))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c383815d0c2613cc0af898f09961b4c1cb86050b660a3a0f1c0150026002c2d1805700a6126c27a82c90d7a0a2c28a84f282bf168c2ed83f5073600540058013003a2aac1f9808f03c6052c37484db02fa051c0af86eb0dea0eec1e083c50b121bc425386ff1262052407280e905160c34279822909760d1434843f580162aac0f180150026052c374808f02be168c2ed85ef0e0e0eec2a286f10ba6129c31043f3802a004c005814b0dd200741cd84db02fa023c05380a100a2014c37d8211111a13d41f9846f01ca05721f9c05700a6116424d86fe83c70054009800b02961ba400e839b09b6023c02b805100a625ec37f88a901ca05740e381e28737002c00980150d8a023c4b485a30736005400580130df6023c05480a701420fcc0e386d707ea0d0c20c43f5871e0e4c19882df0db6076c36943f3811e0144029815c8737002c00980150d8a023c0fd8051002a014c4b4815c817709dc05d8278868b168c37580470c6e189c121827704f202ec035414b8db6023c0af84ad014e028402880530216052c0ae821109e211c20a5c00b00260054047815f09421bfc00e85a30bb62aac0a486bd0e62139c212414989fa0b22047c6db002a002c009801d159e168c2ed808f0dd2020c373814b02921bfc17d87cd0736134414582c909ea0d121cdc52d09ea0d4637f834580ae2b12145c0150016004c3b8408f8db6023c0a486ff02960a2c053805700a6126c58a8518851700540058013003a052437f805700a613440f1c52d09ea126a0cdc0671325023e27381490dfe057c24f86f10296168c2ed8015159e002c009801d014e028437586f503c61bec109839b062a0e3c18b83930576046c08f828b0d8e023c56a8067143621d41a2802f07e9023e05480a701420054005801301b62ad4198808f0d8a066c4b1428b802a004c00586fb0b462b3c2ed814b07260b5c0a486ff02be127c37883f30b46015402886eb0dea0d44033870b0da6164414543f3802a002c0a486ff02be127c567815501ca2bfa1cdc5a3061e015c00a800b00260d3c1f986bc83c7052437f815f093e002c05380a103c6083c0888afe83c700542d185db159e052437f815f093e1bc40a5805500a21bac37a81e301ca245c0aa86d305e60e6c14783410b220d4400441e380162bfa0a5c015159e057c0058013003a02840e381d90d8a1b6c0a584b9084a13a4047866a8297005456784030296168c08d800b002600740f286e703a2078c0a486ff0bb6057c37586f5093e1ba422086d30a0a12dc3838a39045a21d45088945057a09ea25bc5a30dd61bd413c88f314721c1a220c05500a2226a201c5a30bb60c5c00a800b00260074567834103ca1b9c0e380a9014e0284201841992c60bec36d4403802a004c00585a311ca1af430986070b720e820a4c5a30bb60054567815f0016004c00e8483024612dc25986430d7a05240728a79029e1b140f28b390dcd0b0e09185db12820c64161824b1355052600a85a3159e250400a800b002600742d185db159e048c0af8483096e12cc0a4848909ea190c35e834108061c2c2d5860c880700540058013003a168c2ed8acf0246057c24184b70966052424484f50c861af420187070dba1b4c2a183410b2a2a6402b8051080e18242dd860c8807156400a800b002611020a4c5a30bb600540058013003a190c35e83e50246120c230894106320d040a484ff0832078c0a980bd0a62100c22084d10ba211fc1da87508807100c0af44198586168c37586f5008e18fc3198419029e054c011887500d9106600a800b00261af40f281d90e061b9a0a4c5a30bb625040918319058611842e880150016004c00e86430d7a0f94241848d0832156c125824d0e1205243fc87a102a200b4017878e8f430094013878f8aa61c1a0a4c6eb008e05240e780230ff91c260f1892088330d040af870b080716ac053860d15ee145c20184188c870f942d1812309fa250433a848906be0d842e7831914ba15842cf870b13562bdc58c85930da5057e3218709002a057c567800b0026007436d878f0dfe168c187805715251e3e07285a3002a002c0098a791262227c36246438c862a8437f470396721b12321c0a10152029c32188a1150e1092321c01502be2b3c2d1800b0026007419386c50c86005400580130e06168a384c0150016004c00e815f159e168c55086ff0e120394268847b0dd21c0e04187030dce13f43b8c5f30c261af23a8c54f0e0d1c2626885a30152029c05080150016004c53c87090d8a228423d889f0db51cc630985f28e131c0c09189248a0b1624383415f802a004c00587090dd20074028805302be059428281c703f6039436284db00ae014c49889830a59057e00a801300161c24374801d00ae014402986fb0e62057c07289690d8a223426d84f51262124c37f4731802a029c050821112d21412384c68f0db51b1e2c387068d1f042c282464389d61092310c4590dfd168e36d800b128513b600a800b00260f2641c86e88733187c59142b980f604ec15c88bb16c10ae6253896e840b13d4164413189ce26b207cc453014a165457940d185e626745248b60818f128423d40098f560bec004409981a205dc01e80c6801303e43f987dd0132214c09888450106002442d82b9162904c607c87f305f21f142768343040a042c3988941109a) (ReplayFast.packedGroup 6 0x14fc00e453d8a7a007229dc53b003914e629c801c8a83150400e4207840e0072105c20b003907c60f8801c83ef07dc00e450b8a160072272c4e500390826104801c893b127400e44a5894a0072251c4a3003912be257801c8a6b14d400e45378a6e007222ac45500391146228801c889f113c00e45338a660072288c5110039144e289801c8a1b143400e450f8a1e00720fec1fd00390806100801c89df13bc00e44ab8956007230dc61b00391846308801c8c33186400e42038406007230fc61f003912a6254801c8db7139c36946d79072209a369c01b0032004435146cb8c3a0bcc2d846c782be014a349c6930e491ac621a843307e11abe2c389908d1b1a342a188328d27020c413468f85e6256a346c4350872158a172c35905c919e62fc852c8ce7229448383e9138d191e2d5825b122a22ea1f0c99f07c118de2ca8ad88ad71a4c13d80610c5910c611c817901de09fa05fc0bf07ba01ec1ef4369878611f2178c1c5073d00761788bbb0f4e1e2c00e8672864b0da412ec1f30a0d007600e876d04ba160c43c425d8ad600743b685db0e9a0bc4268863710821e9c3808807105e21444008233064a0f9412e884908b224c4078846d149a0bec1e087d9119a191a192cb53103d0976241876d0e9a13444208701100e20bc40f825d10a2200425382330e5a03b4237891f03aa07244db8325149a10c41e082d914650bc617888af0fdd097612e897709e515ae00e876d05e21fbc30e863710aa19e442889a10ad519e617887ef0e62215231bca7d0c6e0bc6178878a826b057c09a42f18f4e0bc4339c2f90f8115ae27984cb0abf011c30242f18f4e19cc00e876d068618aa00ec01d0f4e0bf417f86790abd087624f8204803b1e9c17e821d0fde1cb40418841003a1e9a10ec7a705fa15ac518817d0cf2187417983a5073a08740dd80b105fe1e9c17e856b0cf228c40be801d05f204545e7806f05e202840774679979a1e9a2b5c56b0f4d007617f801d179e22aa0b5c2e702d519ae2d5816487030e040098abc82830504322c1c103720e821b4c575073a0da42d546438ade0e8a31bc61d0fdd031e08580c68c530f542f189668017002c44342b980160ae2068c00b01a1188600588648823002c2084617801619e22ddc00b0fa50f0e00583c28b63002c3fb43ef80160fba214c00b085116b6005862887c7002c1f145ab80162d821eec00b07b9168e00588be8b27002c45845918016185a2c7c00b15c5097e005825e8aef002c45a4575801625c22b9c00b0fc50ec600583b08847002c2114571801622f22b7c00b11f115b600588b68ab7002c465437780160dda2acc00b10fd0b3e00582ce8a0f002c4334505801624021b1c00b06c502c600580b085970b2c131416b866a05aa276c233183913261eb89a6898f1ec4589873a835314040d4852c896f127c24843c98016108c0618721099200740c686f7128610fc282418d80161194362882916ea1d82039c00b01861c841c284230bea175403984c90791030e0c680e50185063600580830dd21bdc3b08aab01061ba433788290dee10fc4a140c38d46020c37485070dee12dc33781e509a214b42ac838f036619fc1ca82bd0a62030c32286b11052063426384ed0a1112de35e82fb096d156604186e910520cdc35945078016020c37486f7084615643b085071051156600580830846227c362850793de141617d89e489db1bdc17d87cd12aa250a264c51f0956010e3378042896f002c3e686f70e621bec04186e90ec2227c3628943068624aa03cc59508a601e2238c0ef0292014a220c5590b6103e62ac80f88013141c00444258ab21f3a20cc80d001108fe11f800888072a5400440bf817e0022172c2e500110fd6581800887e7296c00443e392ea00221f0cb6300110f76431800887372d9c0044399939e00221cbc8e100110d462ba8008868b2664004428b8dc60022132cab90011097e346800884bb2944004425993e2002212ac95900110816460800883c70974004417984b200220afc3dd0011052e2d680088293097c00440ef8b220022054c5930011029e2c7800881431564132408f8aee002202bc571001101562b7800880a715cc00440518ada0022023c5ab001100562ac83e2802715641f0400b8db6028405480a70026228402a800b0d9612ac347400b8b46011c00a86ff001625545554047814202a405380131142015445186e6802b028405480a70026228402a849d1541004e02a805700a6119402886ff0026020c36584a50926143c276870e8027015437380150016004c047804700162aaa023c0510dfe01542d185db00ae014c07782c909ea011c2528492808f168c2ed805500a203bc37f851f002a002c0098acf0292128c37880470d6503be37f80150016004c35e850f06a1011e19a80ed0992168c1ab86eb0dea011c1ac88e50dfa0b2447682e7023628b42cd86af0d5a189c34f84df01dd05262d1805700a62ab424982050e1d014623280150016004c02886fb10720054009800b00aa1af430881790be5014602a80150016004c028808f87321b12028c08f0d960144383408f88b20154076846f09a20952028c05500a2014c104815d113a039448e86f080ab1b6c2d185db07e60054009800b02961ba400e839b09b605f4047805500a2014c55581e30dfe24c40a480e50d7a)) (q (ReplayFast.packedGroup 6 0x2c54092855e819f005c07782f308820e941ce80a50146032406782fb07ba1714023838281ef1dfc3c380f705c20b6434888430466162400b86f90ffe12ec2f984d1099613ac2af8749108e07642ea8c21035229342ab8531084e14ca07bc6910f0e210c11985890ffe1dfc25d85f309a213ac3a481d904c229342ab83f70a62109c31f40ab8c7e14c200bc65d01561fac0e68769002e03dc40d83e108a6110422740ab8156005c394878701f21a440f2838f06820f84221852f09ea16dc30543e18ed2210c2eb857b039a03dc40d85950a8617142cf899f0aca08a41208288839b02ac3b480170e5203dc40d878705ae15dc17987eb01f20e540e381e503ae113c289851f0a7903e619b81cc81571da400b8729108e0be43de80f905ae0bcc3f5834f150202aa07cc76905f21ef4423878707c203e43f5834f156a073207cc01707c203dc40d80f908830e94357839d0376083a1f0c0f71036211c2ca844f015617143f5844103ed03e617a80f881570e1432085f2802f02ac07b881b002e210c2e18b590c6d005e0a380f71036005c42380950fd619743b4859500f60bcc3478ad9119217145e288e70c42028200bc017015719743b4401787c202ac07b881b108615ec2a185d70b2a01ec2a48017051a090417c80a1001e159c1e98ae4802f0bcc3f582d700f61e1c5e28017038e07b433087488a931a8c31b43e181ee206c421865d0ed2165403d85770a920a44058822907c115262ca88e8824b132c3bf40f78cba1da45f1869105f21ef4394884301ee1fac32e876905e61e1c3ff83a50d5e0e743a483410376195410780b30bb903de07b883f07ca004c421857b0a86049439485f309a2152434881e5155e14c2092c84305f21ef43c38a610249152639486910efe12e40f284cb151a054a274c4f51116143a07bc2f901ed0cbe27e84e881ef210c3de832f0ed2152442386d707aa0f942bd8123128224a42fc80f68a93210c3de832f0ed2152436b4553846e0efc2a946d797c61ca2197c24b13150a7e1ce839f0b2606dc19782fd053d1b4e1b885590b26082c1d246b18ade082c00546af918a1a8e17f8bc482df05b40b7863a83ef0e741cf81f70b251a7e2d780b0868f0d1c538469582be25da349c1f7041602c2348c8eb013a17ca346c44f081519763f48842803b115400e46438496019c0cd865f102a08c416c82e1082d07360e687488a6f115429b86428c8313941ae409d89ca1dfa01cc44f014e128c0af80390139179e30f820b03ee179a04cc7ad0ad6211c08888930cba186c18681e50f222a2c16f8099072a0cc43ef456b8106288c3c885f309a2216454589a1099613ac272875303b224bc07688251262213c48883968087010c2b5416b808605aa0adc04302b504ae021812a8b97010c2e5463f8086279a003c043000d091602182448c77010c43445dd80861772318c043153d0476021811c843f010c10f433380860cca316c043151d0ebe02183ae887b010c21e41e9808607a2300c04315c117ee02188748b77010c31d433f80860cfa299c04311290d5602183548a17010c34f44b780861a52249c0430c6112460218640813f010c04f447b808618fa228c04311e510e60218690886f010c3164433808626a220bc043128910560218870881f20144728a53048623d21b2c2090a750d764d983258032006c008807284d30c942ba420d8e2a020c3bd41b98c2604e6179839c82331144105801c813b057c25184048137057c25b40978a76033c29c4043813a026c2fd87e7012e06e4287883b0dae026c04b81b90a1604e408c8479076a010c40b85810d6106e604d8a27027217ec04b81190f3e14ec29c80cf089e004c24981b904d20d9423d810b041909a604d8a27027214e42278432827317ec3f3809b012e129424e8692813b0d7404dc09b04d21c9204dc79f01360bf417f87bb0d45026e3b281190f06268441940979056046409c8119082e1054207809d0136025c2bd89fc886b19bc29c844f14c90bc62a1857b0a9d0a662f984e50a660bc428e41398bc61a3408cc11902721b6c2f9413982720a6208cc1190867205c20b8415081e027404d8097104e27f421a84330d5d04e63cf843905f20bec3dc853f0fa104663cf8119086e17ec3f38139104e180454385ba886f046409c88270bf61f9c08980ff05fa01ca09cc5fb0fce119441c41198bf61f9c21b882701061c9408c84a7027220aa08cc437104e20ec20b8415081e027404d8097027204640af84910a2a1b4a21bc6e70bf61f9c300810b086e10cc23d84d10a5219ba373c83b0e4a09a43088a7c84d317ec13487e68b7716ec23e4601895a12a413487248bf710dc2fd84330c3a17cc26885288bf718741ae85f28bcf02c4283814b0b890d7627286d2800f001c1ae416b866a05aa0adc1d902b517962f386008bbb179455145858bc229d2274c5dd15810b062f385fa834f17b416041a5834e06920cdc5850335026627480988dc708bc466404d809a2f220d5c5e10355010e25480428ceb178c39345df8bbe19d236ec267143d1a3e2ca868e826b129c09a453f8bc21bf2164c5e10591104605284108a3f19bc56d44b18a3e12c225cc51f097112ce28f84b2841f147c10742118a3e0842109c51f042513ce28f84f288af147c22b45198a3e146228bc51f0a2d146e28f851a803b) (q (ReplayFast.packedGroup 6 0x840e5800306820d3c1ac80290042017c5ee800306820d3c1ac80290042017c3658032804b009422c846d130a0b0202fc71d0e361c4c30e829f0e2d00ce3ad87c90c3a04e2018c4d70f290096239852c804300a4149800306be0d841ac834f09fa176c5d780210b121634012833f08f6027c4d582c10d061a5c35f8a9112be173c52e85a70826166c075844b0a5214bc0c3818500620ad43c6403184e200c2012c0210b1a176c24183ad0526000c1af835909fa0f8455b802514ba173c2f585e90912121c18883d904ea1a1c336850b105a02d402f40258bb613f455b83e1004216342c4857900060a4c2cf85f7006609d4035845f004901ae24385d307b2086c2cb854d0d0d009627e8ab707c2176c00182930af2167c019827506be0d640128413105a169c05a86b90cda017e151803104560a72012c4fd07c2176c00182930bee120c1d683591636166c01280b7006100ce1208311150a015a018c58905460acc10a802b85f61ea2012c45909fa0f842c4800306b20d3c297803303ba02d4354867d06760acc3c64021804213f42ed8baf09060eb4014829300060d7c1b08359069e00942138ab70622090c5038489091a173c230845f14ba00ac34386b907b2169c57d86c115f2104c5c780310c5d00ae55b865b0cb21a0c3118173006208c4016802b06722be41ec86890d76169c2098033018214b40c584e2806714a429781dd09c5009627e8baf09060eb41af836106b20d3c19f847b0ce2017c0128489090e049c188803302e209ec31183eb043614a429785d303d213743164025813e1afc23d86710d06196432d843709fa173c22c846108be297401981730b4e104c2cd80eb004a09ec2fd8031046200b401583f9067201aa012c4610cb6117c0b984590cb2192c33b863d023a009418c862301ea04ac2428a1507960ce404683f100d70644293818a80bf0d841af847b0ce218cc19f834f09fa26ac16085df08c20c44327803384de0ba411888150c4500862ed84fd00062ebc014829306be0d841a78087067e11ec04f86830c6619c434b86bf00660c6413c8277024e0ba402f89ab058201ac548895f0b9e008452e85a70826166c075844b042e0ad202fc4fd175e027c35f8483075a017c3118189090e173c2e88a5d0442166c2d3418989fa2ebc24183ad090a0fac294852f03d227ac26e862d0a1629542e5403380060d7c1b084fd0bb62ebc043809f0d7e120c1d6802905260c445038489091a173c230845f14ba26ac2d384130b3600ca043c4fd07c22ed2019c00306be0d841a784fd023a09f41f0833f08f617ec341867105d203ac04382b5031200cc1f382178a52061c29740eb83d2138c29640298526000c1af836106b20d3c27e84830bb6048c1d68baf0912123438483190b9e11841e9833f135611ec04f824114ba196433886bf0b3e015c2bc821700ce17ec48980eb005a00a42d3833b04fa166c15a82e8842f13f409185db091a0f4c001831904820a4c24485cf14ba167c02b835f06c22ebc384809f0cd2174412982170af21544077876e852713f42ed82930246122424683190b9e158452e42938006176c149824b0b06137c210831889bf13f42e88537090d10862108af485270a4c22c800306b20d3c27e85db140e2724188853715ea15ec26f87da8a6f17342ae8a5c86b70d6c2f9429380060d3c1ac829309bf0bec26bc7170eae1b2c3cb42938f2a1f5438d810b05fe0a4a220c1db12f110ae03d84ad02cd0a4e17d89f90eb501a614b82930a65000e4a084fd0906176c5e883ad127e234c2e38129024e173c2f585e90b3e0c542438241058a0f4c2b08057088e15e4294844108f6027c160862d0c6619a421583f9023a01a40018252888313f42ed88d30bd62f4424183ad0b8e17a449f8129062a0b142e784870ac2111c29482410b3e0f4c02b857908822adc1fc842b083d132605a80b70a5d11ce0608528888313f446985c70b9e17a424383d90d121aec2d3442789fa0f845f343f78c3e08241d143e189fa2f7a135c2f304d6187c1ce426b8c3e1ac2132c123023e10dc20b8689099108d618b83150236090c311420181e20f1423982348257189c1d7822d04860882066c3c10c75026642c826b0f5a03f43b9861b10261c341008847019a209404c873305f22d743e3884f07be04ac3d680fd0ee6162451185bd0b6a1e4402b826185be08cc49140cd8f5a044407e877301321ccc25680cc84031eb407e877315120804412826b0f5a03f43b9858905f224b43e388130e1a16f42da899f0aa2155c10c8a8b0ba215141e083c509760d1421c863b0c2a213a100cc1d0f5a03f4544877281fb0be407e41a38c3e14da07ec0fd108e0bfc17e8aeb11561af207ec1a30e66020c3fa80fd03461ccc0418a2281fb17cc07e81a305e62a2c1d2839d09ca06ec17d8981041d03f617f82fd15d603f418641cd83c6231a0b5c5870776153c58f8557148217442a3802d01d211b431784d709be12da092c1170c5103e6236847508b611740788469045e18ea07bc0170f45033e10080b0810b157c1328516802f033c39488430f0e005c42380950fd62f8c2f9876904d20bfc11987bd0efe13ac3a486f90ffe0bec3ea82fd06b20cd43748085003e05aa00bc0170249033e348814701ee1da406787eb03ca1e1c07c8017024a211c2d2838e824b) (ReplayFast.packedGroup 6 0x49e2b18567058a0942092c131162902060548080820b0ed445240fb89ca26b207ac2ff02261aca069c9ad01a3139c53240cb89ce11e205fc8390f0d02de30f83a480e3165405b40418ff624dc39e403f8a1a139429e403b8806011c05383df011d003600680cb040e01dc051814700e202543d680210f46120c05f857708aa0054069803f00f21e7401d812502b900ee01d80408197032c0a38071012a1eb4006855b0c0e1824289869e8197051c03880950f5a003430840978c3629f2038c071021203ec5bc4071812e0034038807b095619bc1e78480812f003425588ad02ce081c05880970cde2a5a05bc07b095e1a32006c021001a2e543d6409784b615dc147400d812e003409b81330042120c07a80cb0162096c18186f700e2042454d88e708fe02dc06840cb81ea00840068137090602fc03b87a90042025c006813309060054065879d1316090417a828e819701dc25688fb08161bdc12b80ca81eb165401085d90af21ea40068137022e120c3ce80bf0aee262c1ea8241125212342cf84f501a201dc075cb59050d03462ad860c812f003409983030dee025c0528147001a1e8c01080950f5a1ea409b8483017e00542be879d018301e402285ac812f051c04a87ad0ab600842ec87a3001a045c0a380950f5a0cf4301400d801a0c0c190825b01820084006839b0bc60c8412080d1012e03d407587a30f5215ec2a185650b3e183427a888c812f025c07ac0e501a21e8c26d89310041025e0068a1701a200841cd85e30642090404b81bd012218342cf87a90af6266a04bc0210906025a068c30301a2003a075c07708220572068c021001a0e6c2f18321048201c40848163095a1e7449e87a881831ce44e5800e812f05840ae807b0961003618d800d00830c0c007c3050ded003601080410ab60df44ea8483001a2584258400d8bb2003c4ea8071001a120c25681090f3a05742b683ef050e15e41e187a908fe02dc11f83d50a86158c3078a7e8083275403883410042120c59480910f5a04240ae81bb082202c41b981390f290086010813b060603d4253804100260c1404b83b280830c1402040918f4620e43d6404181a2008409d849b038a03d425080eb060602443748423020a146436280410ab50246010813b01d603040388127139602440e381df02ba041c39c4127804203d425080d10182051c1bd82f9012a1eb2048c0c101a20d04048410581d6136c060802101ea128441c813b0936041427487ac820b13a407e40f581a203d40e3834101820246048838e81eb008409d8ad117b103ae01084a517b2008425280d102760c6c4ea40d1804204ec06884a517b212545688511040e285a068c02102760e6c190825b04820c1417c80c1060607d42a185d70af6159c1e9831d09ea034444686f713961ce2068c02102760e6c17c83810f4503060058bd4812f03bc1cc4091801602445dc809100161e5a048c2f9178101064b48b4880430be43d2401d85f21e72005c00b024e0084141815900ee15bc559400b8042025c00580f5003a0ae409d8305002604a409583210606126c02084a506da108c28c401d81d605cc048801d025604cc08b800b012e0084114868f01a2030411d810482e7002c07a8593051e1654010809701a208e4048801d01d604ac08b8229020b1e94082832f091d04165b78824803b03ac00580f50b260824068801d07ee187c28e84cb0ade11542a040eb80160244232868f096209aa005c25b0b561874005409181222b3408288b3004203ac0208129026e164c058828f063e240a082c021044623242c980f586d62afa075c2f3020a05e4255828f048205cc04b83810d9e1aac07a8117025203440754179820a05cc04b8381116616ac0958935022e164c464828f0d561b3c12080f4820b025c1c0801502e622cc2d584ad11f624d42b88593119102462ca8021050a025c0bc8091060a0414020803d0252034409d8847107e0cbc10483f702ce15bc0d1896c820b008411286e8812305cc0c38091020a034435e4105804208e406887ac8123025c0098abd02f215e40108229012223dc4254091831212ac0c281050121007610483f70c3e00742b740918412008414283f70ade11540484189865e025a0c3c09700262af40bc80210476010406881850f4a0cbc3d64185841212ac0b341798042206c0b981790d5608ec3ce4179804208e43ce4173826603ec094413993b212aa095c8bb0cd504a645d85ab02b9049e010828100ee15bc190411d81fa1eb2010c61d0016008432340f587aa16042eb8a3e81d7004c55e80fb01831b3c355832f0d7902de2658516812f0f8c20c408d894a07ac3028097011a14ea05ac6050c1202362ad837705aa0f6a043c2e305b610da040c1790d8d00ce30f839e803f000c00f873f0c3e00cc2f9401f803e1c4400180830a3e01ae30d85f2803f000c0a3873900d61cfc00f82fd010e04bc0408094810f0bfc3c28072803f01ac39f87390bb6007a040c4ab0cde220200fc34f0d9a1d0417e82fb05fe0c5c18a873d00e604a40938247048617b431582c90a7e007c2818625053628d2035c739000617d418782090c3e0bfc1cf83a5059a017c133806b020e0bf4362406b85f60c341c181c1010212bc0b0405f85fe0bf4362812f0f0900ce272874680531a2421c402185d616aa001c00306b2)))) (q (q (ReplayFast.packedGroup 6 0x199435681850726049c24885090321049e0d9834d0a5e0f9c093418583a6079c24841738b420ea402786830c46138c57e81730712074c21e84370d6a199c28481a30a5105ce29683930366124c404408b8bae161c2a1804f02c60ea41dd83b702e6166c2d08181077e267c11781890c7a1a0c2718afd011606c40e981850a5906c657e804f0752188c2d08493086e1ad433385090a5a14a41c581a387ce049c18b80dd01a906262eb804f0cca1ab40c485090922132417181e70323112455b80c48313175c0e98a73024e0f9c297818583660e3a0b9c50b06aa05cc35c86a705c616a42718b770a6506062eb85871316150c1ea8563058a257c0b183b707760ea40278189149a175c2c38543009e058c1d483bb076e0f542b1895f13160b140c4899f045e0efc0c884ff030a0b142488afd09c61a940c0862683230f542eb8675091a1184311804d10ba0c445df84908313142c1aa84b70d721a9c21e85a909c619e44e041878552267a04fc5d707aa158c162895f009e027c42e821f092206160c08622813f175c1ea8563058a013c093804d0cd2118404f848b03621c9a0c0c46101a905ce2858355096e1ae4353843d0b52138c1c8816795fa18c20b1c543144101060b7816700821c644478162808305cc39c873b05f601020b9cbed16ba1efc3d287fb03b505be3b587130e6a2d743b4416780422b720b1c7290e661c443078892827727fc3ac4139858e252a098c543009e27142b182c5132a16a40bf86b909f6142a092c3350bda2b1c173816e819f07c406740fb8e66000c39540f585f21ec206dc9a10ead034e30e8016817f1e4c00187a480c717b4172402583461cdc01280630f0e1dd409c871501da061c07d4025804a1dd205cc4f70bc900965858777004a1dec05c80bf0f120c34114878d01a600dc06d871502ce000c3c8899f04bd036e05c80db0eaa0bec3bc8b0b0eee02fc3c483e50bb61df436a86e10f0e04c409d40db84ce287205cc0bf0f1200943bd8b0b0eee039405c826703121c5407d80030f22184c0c28a790e6d02e606d80e5017e1e241f28b0b0eee1d5407a8715024607bc0a7815101720b0a07ac0e502160494081878704521cdc0c0878c81b7039405f8789004a1dec58587770efa036c3aa80f50e2a042c08187870e6e24c426884db0e62187c14c84af06c903d62ed812303de122c0a7815108c202e402d85fb0631036e05f878916161ddc2ed826705fa03d43c384590312218438a40bf83462c2c3bb80bf094e1c5424f87870946120c1f2877d0daa1cdc26d80ed03b2036c3c8815b011a053c0aa88a90a5a14c408b802709ea02f41cb8173082a0d7c2ee40db817e127c3c384a70e2a1cdc0768b0b0eee128c012877b0efa184c16e878d0682156405988a9078a177412f40bf82c606440d180bf0e2a1e1c39b80ed01f617cc0ec84f3029e132c4b240bf96161ddc05f8775024a0bfc06d8267121e2c2c0af80a707e502fe1a081a302c60644585877705ba1e441ac80be834706140c8c0251401062617f80db02490466251850f03d604642ac408d83a20d840464187964e22a20c2c8310be503ee012877b0c3e03ec2f9418183021e1c58587770bb600943bd82ff024a036c3c68589045204e4104861f073e0e9416b8341095e09f402c887302c906062c484db1265059e257820902cd04e6092878d045230743c04125861a041c069406380c61dd4092813882f3076409081738b12176c125857f138e2cc41eb8687046a188c163822d063202ec132416382721dd2092cb0b0eee12a424f8789000604943c8413981a604b61e6811308f903ce1b7860680c704c403140d58b322952012c025017f06043bc408d823e06ac28081b4805b042c215402596161ddc046843f0e6e0094016871509e202fc09d8788817f1dd408884f112a6018e0318780805b1dd408884f1005900965858777011a10fc01283430bb61b543c38083062e0c5415d802f09a2025409c402f81062fbc52584370c9a194c24c846d08de00bc06a80f2811b03ec0468791012e02fa046c6110f1a26b4286808d0f0e018c21a84a90f0102362af8b0b0eee0e14106808d002a15f43c0846700e21d52012cb0b0eee0d0c19187fb072623644088025022213c40b980630f0212a40b1402596161ddc1a183850bb61b543c38083041a1b743aa80bf0f220afc0e981e7037e0c5c23384370ca6009458a860f0abe13444c340258932149c292802508de0354096417389e22c2c3bb834306461fec1c988d903ca044438a802d805a1e04256816388fa0bf417f83cd0d6505665ce81010ae5018e3ba8aa516161ddc01687150bb61e34232877d0daa0d5c3ba813b0f122c543c885ed100a239429f82c90ece046c24e816300c60ed41df83b708fe1e6c0728111022603fc2d087370d6610c448c875480c70b142c38743139a0fe41f8806302b1058e016871516161ddc2ed878d0eea04ec3c483e50ece1274402853f058a0b241ac83570b0e1df436a877b12561cdc088847f076a307c3a1819f033a27340db821307e202cc0acc5610c9104ee58587770246255447287910e621dea069c2fd0a4100b6016878907ca2c2c3bb80d3000604e658a879081a712ac069402d87ca12845324023804600b413c41378bb6160c44141338b1a0ac2095c61f14f904a6120899b0291) (q (ReplayFast.packedGroup 6 0x46e119858906ae046c02d8a390bf5017e30e873500be03bc1798aed051e0e941ce80c900fe06ec10781668267013409941a3809a119441c87530267183c2af81a5162901360d1873f009a20440d1873f01060c8c099844117420132099c04d03461cfc099873b004a0be45cf41338e6a243c0d1873f0496160c026838704ee01bc3a7404d83461cfc23288390ea604cc30781b10e6a012c2cf81ab009a0e320d8c1b103461cfc09980830686110439c41b183461cfc1c681a30e7e020c38882d7036218dc5bd8744836308a44cf874e83471ce417d873905f2068c3a7873505e618744cf857d04521d1439c82fd0b2a09fc1ce82d10141017e02f8738834718740d1875302421cec025859f121e06ae1a08606834b132c3a341a38e7a09b4099c73b02430be439c411d8242211c2b5811d0ee5048609080990ea607640eb868514f9048601288590f5a03f43b9856b108e02643a982330b12155c1da812102662094545890501960be4072849f0f8e24340a7413381fa1dcc119858900b6204c033813302a6114417c87c6832b0bf41e14191832216c417b836283230e7c12e85b083131c8c041881a8183028c03c80c107a1036606c846282a3006c0a8418788ba03a423741718f621ef4041871881ab035442141518032004409bc0c30e41047e0858a0a810b150c04240d581aa1fc205dc12302a1018623785d110ed016e0308a0c8087176c12585831662012c09b804304f202ec522805b04ca0c62021c24b166208c411586230d0e010c2e483130ace048c1eb40438456092c5988231058e0c6408f841705c2010a09bc24b00ce066c321865f102a08c421d82e105b2189c0e784368233186408c40f38662009204fc4e50a1a027a025c57f0f5215fc025885904da03ea025c90f068215fc02580f30fe20d0c07dc2fb0fb503ce309839f073a16ac0f982cf01e5012e07d804b0afe186c1258137030e2014015c02b0fb5012e12585830bb62cc4487886f075604dc2b4804b0246047c2a58171057a06440c483d683231a1c34586230926008c4df4189849621bc3218024830f092c2ed854310b2172418c8341024607ac42541718cbe05c4536418589261a7207dc57f0e5d00d65ad88af0c3a0bec38d84cb006a06142af8732806b1cbc2f984e70996009417d871b01f61ccc30285b3134200d4389416f8c3205ba0bfc17f0e2506160c080fb8c3a234403585f515ba1c6407d861d0be613cc265890b00d612e456e871906b217b42fa80fb0bc223942fe81170b3e0ffc1cb849b04da0ff444c8712830318741ad417f85fa0bfc505898d061905ce04b871c82df1b4c0fb4167889e029c2f3406b80d613945ad41638c22143c2af413b814e0d1209cc02f062d025e04a8097027204ec38d83490e2e058c38884f1022227641c7872b038e254c51e819e82c704ec38d8349135e025a09dc2fb0e2d04e6012833112f21c5a04bc097012904c6254866f15fd04be2808361149606ac0d281b4824f132c2f940e1914e1c4206fc01b002200641d940d581061cba062c4ef0e8d027e22786110a71022e1ac88ec810b178c1ea8a5f077101be1198024809b0b7c012403585fa013401a830d04760bfc1d98254809b184c02685a305fa06e42ac836f01420fba01ac613009a168c0708731032a0c2c042806f153a00d42ac82d305221414304408586160bfc309808b0e620bf42118115076619bc23b8497010a2924050827e811701342d5836f05d60e72019c2090065019613382fd05fe04bc45586c4809b0e7c1d283710b2501062c385528043008455a806505b6008419b81df0bae161c5f08163077e0edc1d485430082027c53981b3035a14bc1f389c50ac6267c11782ab04a201340c5866501b2035428540418bae161c2a1808b02e6010204fc5430b0e175c027816307520efc03282db05c610dc333802103be2f8406284930d6a0cdc1db8533133e08bc15582510c4e027c1a785090a5e0f9c2b180d501b2037c0c540c58a86161c2eb804f00ca0b8c16d84930d6a00840ef8163138a262c2b283e7031214bc2fc850880cb198c010404187ce158a010c58700820b6c0108233049209da010c5d70b0e058c1da83bb0302010416d854302720e4c0f2816f00ca008409d824f0629019639487170e2213c4226404182c6150c2c385d7009e01942b1856507ce0fa420d80410cca06144cf822f04a204c40c382ad072603140938490826306141ca8a7305c61242045c1670a6101062eb85870a86013c0b183a907760edc0c080650ac60f9c04583e90836174c098850b0b3a267c15382a1140a0102045c6830116142c2f484e30a6214a40e9843d101104c626184bf0a51022e26284c10a5101960b183bf076e0ea42a185870bae013c0458233149a0b7c13b858b0ac201941f681310a5e074c0bf85330b7617ac2ff8389056d022e2eb858702c606041dd8543009e022c20e818903a6079c0f2817f09f217ac2ff8389071601020c4c1730726061c1c741738bae161c0b9841d0a86013c0c8817f0bf217dc0c4852c8323175c2a184fb0a5a13040c4c4bf0ba505ce57e844902cf12f4297408b8bae161c0b183a9076e0eec2a1804f0116061c0b9850b06aa1ae40c286a70b520e4c271816682e7058c1dd81810bae161c1db808b030e0efc2a1804f0b42267c11782ad02e6) (ReplayFast.packedGroup 6 0x3dc09e84db024203c407680e90012187407b8a1900de1ea438282f90e5e1f0c0c880b7021101be0378198827b187409bc07f0be50486004861d01ee136c2ea892f123611d45158947030e1ea438282f90e5e0ef40d487c30322042620787da80c3208440d810902421d8c5a1861d004a17cc26880608213206c07381090ec6048607f879c821f048c1d240ff85e6187417c82fb074a0e7407f81bb023904263778821097618745a180250be608cc268807f08d2061c10085510a460eba073c61d136a005c4dc88c30776161c561855701ca05ea042c0e709ce0d3c00480030f4a021453284a1156a0c1c0908309027a04dc0878904810b1ea400480030f4a127c06583b505e2139c18087930012021400187a512a2127c54981090ae503ce079885e828b17b41968a0f0bfd00562538014827b307c531812e8237070c08d41398aee2b5a09ac17d041d04ce0be8210826305f4279401f832e007a097c19d003d043e087801e821b043400f412b83fe007a091c1fb003d040e081801e824305dc00f411d8bea0e0a08dc5f50a31019630280648233182403241178c0e019208ac60b00c9044e1bc806482230dc4032410586de0192080c37b00c903461be8064819f145403240c586da019205dc5af00c9011e02380648173183c03240078c260192002c005000d01a619a8068816f178409740b58bde2c02056c2f50171025607781cc812320e405a4087816a1faa026c627010d003601280b5012a1e5446c83470122020c38b86d90f3202dc26984d90f5202b40f380bb001a05343c987fb0686087c0438317009a194c24c40bb8f521b643cc8757165a28945268532816f23643ca87a9068e020c38b86d90f3202b40ef81e7016e00343ab8b2d05be08cc3158a25149a10b41a085330516116c2f885d710f502de36c814d0f261fec1a182db027102b6041871712ae24e43c9800d0ead025605a8083015a007c44684f5012a01940128ab506820caa056c0b5010602b438b40b5816a019430780f6816b02d43ea82fb0f4502d607983490012217c04a40a3893e029c04d815f040a13d408b852f02a6110c4be402b81460cc401540a385be1fec015409f833e007a02bc14b05a2015a04ec185089501a615b82af011201a2042c793000609ca03fc4eb003d01c6526863a80d70d642c2406781da1e8a02ec0db0f5100e62f685ff09ea253c0b4832880270a5414b863a8013186c00484e50be50026004806500260d72019c5450aa1004e0088013006600e435b80ef05e602dc0b38693041601fc0e64039801201942ea801300d6004400d8019006600ec4ee89b90cfe0e9c0128233136a01743bf8c1d0dc2230c01c8b4680bb006c008866f0b1e12a424e813111862d1c0728067017500ee17c89b48067004400c8013137200944cf89a104521adc4da82f3061a02dc101812b0229004e1048011003600641d9800900ca186c0198575074a06444ee85b90b7e0b3417989e50d6e098c13680568013186c2f98025001213944dc801300d61394337809d018a13440b786b7069613b408081191185004e00482090b21002608880090076009400989a100ba01c400d80110032230c1e4857d0dd101c630d850d01a203dc2be836680bb027c00d80110032054435b83b300e100ee4dc84e516290026012861b0abe058c28689b31372006c00880190766095401d80090af20172009c0130a1e143401289b31372006c008801902a20ecc25784ab11861dfc2c38113001200ec02ec2610d6d004e0098535162900fe0a889b28027186c304861b016a029401f81050a7a071c10380cf0236007c035861b0abe1f84059834108ca03b4009837502e2053c0aa81230fda128c3f2805d0bb9004e232861b0abe0414051886b004a26cc04284a3002604f42674085814a005425a80c1084900fe05a861b0abe0474041806b095e129410383670a7a00fc0808581010a26e208ec61b023502d630d80b5023729f407b40b58c36157c088808300d612bc1b380b509ca044e2be89b8816b186c05a853c82232c54082c4e5136504062728b46815b0bec18483070dee02b40ac801081ff052c07f40ad820207e40f680ad0c1e10a2080c2fb03f61e5a056c1fd03da04040a38065012a23f405684a10a362df400840ff83c603bc02a40fd8222007a066c16b0edd030e0b0840102b9026607281031262136c00f405f894e017a032c7ad004a03f43b9885904660264032898910490266423811d0e660bfc08582fd061a0f0c59b847e81272f84012406580ca026404988468133026400f8859018600943fa82f90f8e047439980fd0ee608cc2c488130e1a18740c885f30fbe134454584bb0dc6061c5268201019a155a049c4ad0125030e01280fd0ee60b7c17c87c710320512032c11d0e65007e032861d003e1ecc3a440b98b2a1a82054c2290209019639c802500ca1cd439f82fb0e7a2044054834305f21cea054c2df0719020608580ff0226030c5054065803e01943a4405f815201ec04081350ae1016605c863a803f007c17d8738809b17bc3da401f809a068c39f873d02661d4c01281210e761d3c00f874b0c3a17543a086cd11ca201408b824100be16240df8233149a046c38881a5074a0b5c13e805902ba059407284a713861d120d2c3590baa071c1048a09054a14fc22389b1083d))) (q (ReplayFast.packedGroup 6 0x267c1ca838f046e0aac16d82e30086134426e804f0a9e0f1c1da868108fe11ec07281ad0315010e2eb857b0a860cdc0ef838f133e08bc11b82ab031e064c027867b035a035c026402d81720cdc0ef808309b61c7c364838f068201142bd809a802b02e42ca807b002a021c085802d095a2a1c4568577166a04ca00ac4db00f602e42ca80430aee00540238045038a019200ac57b14b20ed429884430029010e03d80b90b2a0a3c31b8229133e011c0a48043008a025404b4043808e011404a80ad008500fe0e081bb02b900562068015080d0036004805f001900be01780b90be601fc01f402f809600bc5dc802f0f2d01e602280d107b900be012804b001201e408181db05f20bf418682ff0662295c11d84230cfe176c1a1818d0efe02e42f983170ff6134416d802e80f30024047800c803b00743db404b80960024015802500f202e404940798eba1b443af8087017217cc26886b700fe132c04d857b00f1026e19b81df126e0b6c171816b14b2014c1e0888d0a6206cc04e409796be0192049ca830d6d012e004802b0096009404980831706023c04340938f2e288c4d989a1008e01140328341019e1fb44a080f480b32a0c4d940338b1208cc076891f0782136c49781d903aa27cc01980aa809700240258025170600ac012823300960b7c02c808f905200e202cc589010e02e42f984d100fe06644cf88c3014e011c12c404b8e3a1e5c0258087021613840158589180e26ca025c02b001201643bd84e100962f543d8404b89b616243f086e502d608040c385891342012c2ab405994461b7a025c3c10b1229343f287e10dca086402c87ed009604ea044c1430641020602380ef0b89010e08980b080571ea4004808105f21f0c04782fd00561dbc5d682ff0d8500ae01587f10c3a009400d880b0e0a0224021826d0e5e06443ed408f85fa2ba2044c02b0fe218742f989b909960be43e1801b10161c140258043022a1cbc042c11100a2141c0d7408180561fc430e801b10161c1417c82ff05fa0bec2f987c30d861f6c4dc84e710860204001826d02b61dbc3dd872e810300ac3f8861d0be626e426582f90f860bf417f801b00ca02ec2d9804b01421dbc5e3827e8097167c0258046805703ec015802505f21f0c1a18052805700941c282f9010200ac3b7408185fa0bfc3618385175a040c07e80d48047160c12580af004602041eb85670a9629ba040c68b0cae055a03ec0c5022d01e6023806480e71114044405f817202da022c047022d00e605c85f2800300042ea8091070a00941ae80850f2a23641a480388003000402f8091105203f423f83cf008a0c32030c8ef180219242ae854e80bf11ac0128053956a0022000c0530001015641480fd12a1014e04882fd05fe02045d680728003002402f8055012e0f9404884650baa0e140f2869b0002120c27e8885075a14bc41684d106ba009425d805301fa138c186847f0d4e08a41da83550a8a1552029c663156a0f8416d83530139000602a809700c202440008651093e185c34a809a8003017c02a80910002025c0f2876b00a601a65ac830c80a7024c07e4001812e07941f2849f00a6039407e8155029e00943318ab505c60b6c1a9834f06660004122405f80aa025c048800900be212c24f812d155601861a480f280bf002400182f90f85015604884ad02162a1c1924053861a02a423e402b8f8600ac3f84051822204140584049818a046200dc61d0022011c03281270c3a00440238117020a031406f801b00a2023c077826280770fec1fe80ca803325dc09840118c3a00ec1d2839d0376004417d801902960be408e40198c3a018401d83a5038e17cc26880a70012014c2e240118c3a002403080cd002200642f9807f00760e941ce815f014e01241348add0ade12cc0338453019210343d183b511510126030801902be02fc004403b802218742f9807f09a20094030801902be12ec06680a700120b5c17982ef0a0e16e401d807903420154113826306022b740ec806700be1e8c4988531009202f4401876b13ae01a43eb407985f20bf413180548077141c17780110c3a018400c815f001209a42d5839f0382030c05f810705fe0bf421140198022033403080a70c3a17cc268807f0996006401d822700fa01e41cb813f063e141c1ce4079801218741348add03b217cc26884b300f101f6030861d014e002413182cb00ae052c1d085c5038e014a01dc019002218742f984cb019a018405381e30076126c03e80c1016101f6179861d00fa06ec1d2407d85e618742f984d1001221f41d084b3038e01e634c8053888614c201dc2f301821914058401980c2029c029401180360064008803a80bf2b740338b3c8077018430e80a707660ec403e813b0d8e052c01d826300f20bcc02f80b10282126c0e281bd074101f60668061014e002430e8b4700062774134847109661014204845300f9033603080090c3a2a0c2f9809b168e000c59282f9016d026e10e811b0135018630e80611506187403080b7004a00244dc88c30032004400d85f30baa0e9c33f882905f22c94555833506b214fc164808b034e0a9414b89cd0112107a05bca6b0be5022626e8089076e10ba037c2f3021d018630e80f700de0184073861d026e002426d8a19016e1b640b587a8816f03fc36880cc80df0184073861d0012) (q (ReplayFast.packedGroup 6 0x1400580030002034c0038011134200aa003c6ed115d000e00b800b000e0004002814705f20bcc30e800e8003002c002800101ea001400087e10026021c003801703b2002c2ea802b00061fb400680a30fca01cc60c833500290036002802b00061fb437287e1010e150c00c87e5008201cc60c83350019006624f812d1111005e0058013002e006400f801d000a006c008401f83021ca200ec0130c3a03dc541826913b9006e002802b0006007438982ff003500762bd802080371da43b5810b09420bf41b4830c8033002c00980050002021c0b980f5000a000c3f684a105f601ac3e440178016004c00286d704ce0bf40bf87bb05fe047c4a183b1061a000c23e84a1174d0056164808b0a7e13e40d389a2801b0d64045800d0a7d004e009800709b600ac50c80330031004e00a800b006a0054003800b003e00ac30e801b04d20644034802b09b600142ea857b030e150c027801d0f96039404c88a913e60f1400987590f5e078403840138056136c00285d50af6061c2a1804f003a004c3ad8233149a005a009c3350026022a00fc02b0f760bcc30e82fd05fe0e941ce867f074e108c2d5816b11860b443474015800a119404887e1000e00ac00a801f00661d7200fc007002a099c00cc0ed03b2274200ac00b000a1194048802b0baa001c3f086e502d61f9426d8173177213843ae8589003a293407c83b505f21ec400180170fda029c0af84a7003210142e085f2800f008c003861d0f6603da003c023000a0044005800702f6007a003c00b005615ec00285d50a86001c027801d000203940868a2b13e6267c117823705f2131c04680151555008e00580050002001c01182f9098d008e011808701fa20a417f830d032a11fa011c0230eba00ac2c4800509c2016c3f08a3908663062011c0050056023400187ed0dca1f840a38023010e03f4414805508fe1f941da8c1f0b0e04bc04f81b7042602cc17d87c9059214fc40282c500c1008e002802301de0bec03187c880470014015808d0dca1f842ea85430af6007400f822f046e0bec3e48359054a005200fc99f005500562f68359148e23940098144800f0054003861d01c217ca003c00b002a18740378006802b0014000800b02e60be42638003002a1fb200bc9d3138e008c1eb89f30051005600b808700562ee43ae858909c2267c2ab84ed076a00543f240179052031a00ac0a702be04ec25385b70809003e1d2839d05f606ec08e80a50269002e0058008801b166c092400b800a00043cb801b002e002c38b800d0f260174015800500021e5c00d85d503b213542a187990db20c043ca85ed001e05ac039832f002a168405a40158a860d542e9846301b203740a7400f800a00043cb82f30f3a00542ca822905220a2403a8257001d0036005871700560014000879700361e6436c8017000600343ab8233033605e2006c02b000a00043cb801b04ce267c002802b00021e5c00b800b0e2e187411b800d03b2136c0768638802b00ac0028001002a1e5a005c02b000a00043cb801b003e1e4c00580da803f051c015800500021e5c00d857b0006007c3ab80218466092c4e38909114a19cc13c83d705c2009c578401f800a051c01580010f2e006c2bd85d50f321b6400b8267006217b419a83590116069c40282c90a7e0a9419482e70b3609042b0816d0d1e1e743008c00803b13640ba4017800a00043cb861d004100564cf801a800b001401240078246040c17d830d05fa08f401b803d02ba027c00f84cd01c50016003801b0009001e0168015000a002401589a1000e0be42f984d1005e00d40ec80390ebe1b443ac86b70976139c4cf8017045e08dc07689ed160a07240aa89b7003900e600382f905fa0bcc1d2839d00a2041406480a101d500be00385f300fe1adc17983a5073a04ac028402d97b6001401580150eae0bcc00385d70af600b4062807d00920e8c2cf81bd0252022406789b4805b00ac0048005002a00b43c9871703b21e6436c8007133e08bc11b80b701ee019c26d8b05064e061c4f9815503920076311801c805b001c010c5f300fe26d200ac005000e02141ce825d073d003605b87a2800b0034015802f000a1f9400a80090e3a2c1404380b900b1005600680b9002a011c03289b3099600e200ac00d000a1f940158015010e1e5c08585870a861bcc2a74015801a00143f287e10dca00bc0b5802a800b003402580150e3a001402380b9008a02b40328341038a02c408082d10f620d444a087ec800b003405c800500b2021a002c04b001a00ac012802f07ca0054004879704ce0be438e80ed09b6175c2bd81d90fc21b944f688a90f620f041e281550392061c4f9801d0c46142c117824d0009007631a86ad00da142405e852a802b012c2ca800d00f6005400e804705f202541fa8b9b01720bec022803f06fd007600a82f900960054015807b0b2a267c1148637051a0bb417e80a0802b1e5c006c00d002a0024015802f004a007405c802f004a01141a08052803b00840c484650085003600a8009005600340178025066e077c02580b9003a011c022806505f607142bb808108ae01dc03c886a803b00840c1895700390056004802b001a00bc012804b07ca077c00a802d010e010c05c8595008e011403280ad038a02c409d813900ae00ec28b4043866e077c2a1857b0bae) (ReplayFast.packedGroup 0 0x1280090026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h44 h58 h60 h64 h89 h92 h94 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4086,(R u1 Z5 1),(R u1 Z5 1)⟩,Z799,Z1853,(R (R Z3235 u64 64) u191 191)⟩,⟨Z190,Z999,(R Z2169 u122 122),Z3632⟩,⟨Z477,(R u121 (R u89 Z1274 89) 121),Z2392,Z3925⟩,⟨Z664,Z1603,(R u60 Z2655 60),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z833 u25 25) u145 145),(R u101 Z1895 101),Z3318⟩,⟨(R u71 Z319 71),Z1077,Z2253,Z3742⟩,⟨Z500,(R (R Z1392 u92 92) u123 123),Z2437,Z3947⟩,⟨Z705,(R Z1656 u94 94),Z2817,(R Z4024 u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u101 (R u71 Z2000 71) 101),Z3384⟩,⟨(R u7 Z343 7),(R u7 Z1145 7),(R u37 Z2284 37),Z3825⟩,⟨Z540,Z1553,Z2487,Z3966⟩,⟨(R u71 Z748 71),Z1729,(R u120 (R u118 Z2899 118) 120),Z4043⟩⟩,⟨⟨Z158,Z958,(R u57 Z2080 57),Z3469⟩,⟨(R u65 Z415 65),Z1194,(R Z2353 u62 62),Z3907⟩,⟨(R Z595 u92 92),Z1572,Z2613,Z3986⟩,⟨Z775,Z1814,(R u57 Z3012 57),Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,Z1868,(R (R Z3260 u123 123) u125 125)⟩,⟨Z267,(R Z1018 u92 92),(R (R Z2193 u44 44) u171 171),Z3645⟩,⟨Z481,(R u121 (R u89 Z1280 89) 121),Z2408,Z3929⟩,⟨Z671,Z1609,(R u60 Z2662 60),(R Z4009 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4115,(R u1 Z40 1),(R u1 Z40 1)⟩,Z864,(R u37 Z1907 37),Z3323⟩,⟨(R u71 Z328 71),Z1087,Z2260,Z3749⟩,⟨Z512,(R (R Z1470 u25 25) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3951⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R Z2830 u56 56),(R (R Z4028 u26 26) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4140,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,Z2029,Z3390⟩,⟨(R u71 Z365 71),(R u71 Z1158 71),(R Z2299 u173 173),Z3895⟩,⟨Z547,Z1557,(R u57 Z2499 57),Z3971⟩,⟨Z759,Z1735,(R u57 Z2920 57),Z4050⟩⟩,⟨⟨Z162,Z971,Z2126,Z3505⟩,⟨Z447,(R Z1206 u56 56),Z2362,Z3912⟩,⟨Z599,Z1584,(R Z2619 u179 179),Z3990⟩,⟨Z779,Z1822,(R u57 Z3116 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z808,(R u37 Z1874 37),(R u126 Z3293 126)⟩,⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R Z1022 u92 92),(R (R Z2217 u105 105) u123 123),Z3665⟩,⟨Z485,Z1358,Z2415,Z3939⟩,⟨(R Z677 u142 142),(R (R Z1630 u64 64) u160 160),(R u120 Z2680 120),(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4119,(R u1 Z45 1),(R u1 Z45 1)⟩,Z876,Z1958,Z3328⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1099 u54 54) u150 150),(R Z2270 u124 124),Z3754⟩,⟨Z520,Z1502,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3955⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),(R Z2858 u117 117),Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z938,Z2055,Z3424⟩,⟨(R u71 Z370 71),(R u71 Z1172 71),Z2329,Z3899⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1562,(R (R (R Z2563 u54 54) u58 58) u178 178),Z3975⟩,⟨Z765,(R (R Z1763 u102 102) u114 114),(R u57 Z2926 57),Z4054⟩⟩,⟨⟨Z181,Z983,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3545⟩,⟨Z458,Z1225,(R u126 Z2374 126),Z3916⟩,⟨(R Z621 u5 5),Z1589,(R Z2643 u113 113),Z3994⟩,⟨Z788,(R (R Z1839 u44 44) u164 164),(R u57 Z3124 57),(R Z4073 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z817 1),(R u37 Z1882 37),Z3300⟩,⟨(R u7 Z314 7),Z1041,(R Z2221 u123 123),Z3690⟩,⟨Z494,(R (R (R Z1365 u25 25) u28 28) u155 155),Z2432,Z3943⟩,⟨(R Z701 u94 94),Z1642,(R u37 Z2714 37),(R Z4020 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,Z892,(R u37 (R u7 Z1974 7) 37),Z3359⟩,⟨(R u7 Z339 7),Z1129,(R Z2275 u124 124),Z3820⟩,⟨Z526,(R (R Z1522 u26 26) u62 62),Z2482,(R Z3962 u26 26)⟩,⟨(R u71 Z736 71),Z1725,(R u120 (R u118 Z2889 118) 120),Z4039⟩⟩,⟨⟨⟨Z141,(R Z4157 u114 114),Z141,Z141⟩,Z947,(R u57 Z2067 57),Z3441⟩,⟨(R u1 Z396 1),Z1183,Z2340,(R Z3903 u26 26)⟩,⟨Z577,Z1566,Z2594,Z3982⟩,⟨Z771,Z1788,(R u60 (R u57 Z3002 57) 60),Z4058⟩⟩,⟨⟨Z186,(R (R Z994 u28 28) u148 148),(R (R Z2164 u105 105) u122 122),Z3601⟩,⟨Z469,(R u121 (R u89 Z1265 89) 121),Z2385,Z3921⟩,⟨(R Z646 u69 69),Z1595,Z2647,(R Z4001 u86 86)⟩,⟨Z795,(R (R Z1844 u44 44) u164 164),Z3231,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4087,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,Z1858,(R (R Z3236 u64 64) u191 191)⟩,⟨Z247,Z1008,Z2170,Z3633⟩,⟨Z478,(R u121 (R u89 Z1276 89) 121),Z2394,Z3926⟩,⟨Z665,Z1605,(R u60 Z2656 60),(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4109,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),(R u101 Z1898 101),Z3319⟩,⟨(R u71 Z320 71),Z1078,Z2254,Z3743⟩,⟨Z503,Z1447,Z2439,Z3948⟩,⟨(R u7 Z707 7),(R Z1657 u92 92),Z2821,(R Z4025 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4134 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z919,Z2011,Z3385⟩,⟨(R u7 Z344 7),(R u7 Z1146 7),(R u37 Z2287 37),Z3854⟩,⟨Z541,Z1554,(R u57 Z2490 57),Z3967⟩,⟨(R u71 Z749 71),Z1730,(R u120 (R u118 Z2901 118) 120),(R Z4044 u114 114)⟩⟩,⟨⟨Z159,Z964,Z2086,Z3472⟩,⟨(R u65 Z424 65),Z1196,(R Z2354 u62 62),Z3908⟩,⟨(R Z596 u92 92),Z1581,(R Z2615 u179 179),Z3987⟩,⟨Z776,Z1817,(R u57 Z3013 57),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4091 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1869,(R Z3262 u123 123)⟩,⟨(R Z269 u5 5),Z1019,(R (R Z2194 u44 44) u171 171),Z3651⟩,⟨Z482,(R u89 Z1322 89),Z2409,Z3930⟩,⟨(R Z673 u142 142),Z1614,Z2663,(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4116,(R u1 Z41 1),(R u1 Z41 1)⟩,Z865,(R u37 Z1910 37),Z3324⟩,⟨(R u71 Z330 71),Z1088,Z2262,Z3750⟩,⟨Z514,(R (R Z1472 u25 25) u157 157),(R (R Z2457 u44 44) u176 176),Z3952⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),(R Z4029 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4141 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,(R Z2034 u56 56),Z3413⟩,⟨(R u71 Z367 71),(R u71 Z1161 71),(R u101 Z2304 101),Z3896⟩,⟨Z551,Z1558,(R u57 Z2503 57),Z3972⟩,⟨Z761,Z1737,(R u57 Z2921 57),Z4051⟩⟩,⟨⟨Z163,Z973,Z2135,Z3506⟩,⟨Z451,Z1213,(R u126 Z2365 126),Z3913⟩,⟨Z602,Z1585,Z2630,Z3991⟩,⟨Z780,Z1825,(R u57 Z3117 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,(R u37 Z1876 37),(R u126 Z3294 126)⟩,⟨(R u7 Z304 7),Z1025,(R Z2218 u105 105),Z3666⟩,⟨Z486,(R (R (R Z1362 u25 25) u28 28) u155 155),Z2418,Z3940⟩,⟨(R Z678 u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2683,(R Z4017 u26 26)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4120 u114 114),(R Z61 u130 130),(R Z61 u130 130)⟩,Z877,(R u37 (R u7 Z1962 7) 37),Z3351⟩,⟨Z334,(R (R Z1100 u54 54) u150 150),(R Z2272 u124 124),Z3756⟩,⟨Z522,Z1503,Z2465,Z3959⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),(R u120 (R u118 Z2886 118) 120),Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,(R u120 Z2056 120),Z3425⟩,⟨Z386,(R u71 Z1174 71),Z2330,Z3900⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1563,(R (R Z2565 u58 58) u178 178),Z3979⟩,⟨Z768,Z1765,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4055⟩⟩,⟨⟨Z182,Z989,(R (R Z2142 u58 58) u170 170),Z3550⟩,⟨(R Z461 u26 26),(R u120 Z1226 120),(R Z2377 u102 102),Z3918⟩,⟨(R Z625 u5 5),Z1590,(R (R Z2644 u113 113) u123 123),Z3998⟩,⟨Z790,(R (R Z1840 u44 44) u164 164),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4105,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z821 1),(R u37 Z1883 37),(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u7 Z315 7),(R Z1046 u5 5),(R (R Z2222 u105 105) u123 123),Z3691⟩,⟨Z496,(R u89 Z1378 89),Z2433,Z3944⟩,⟨(R Z702 u94 94),(R (R Z1653 u92 92) u94 94),(R u37 Z2716 37),(R Z4021 u26 26)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,Z904,(R u101 (R u71 Z1988 71) 101),Z3372⟩,⟨(R u7 Z340 7),(R u7 Z1135 7),Z2276,Z3821⟩,⟨Z529,(R (R Z1523 u26 26) u62 62),Z2484,Z3963⟩,⟨(R u71 Z739 71),Z1726,(R u120 Z2893 120),Z4040⟩⟩,⟨⟨⟨Z155,Z4161,Z155,Z155⟩,Z948,(R u57 Z2070 57),Z3443⟩,⟨(R u1 Z398 1),Z1184,Z2342,(R Z3904 u26 26)⟩,⟨Z583,Z1568,Z2604,Z3983⟩,⟨Z772,Z1791,(R u60 (R u57 Z3003 57) 60),(R Z4059 u114 114)⟩⟩,⟨⟨Z187,(R (R Z995 u28 28) u148 148),(R (R Z2166 u105 105) u122 122),Z3602⟩,⟨Z470,(R u121 (R u89 Z1268 89) 121),Z2386,Z3922⟩,⟨(R Z651 u69 69),Z1597,(R u60 Z2649 60),(R Z4002 u86 86)⟩,⟨Z796,Z1845,(R (R Z3232 u64 64) u191 191),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4088,(R u1 Z10 1),(R u1 Z10 1)⟩,Z801,Z1865,(R (R Z3258 u123 123) u125 125)⟩,⟨Z261,Z1009,Z2185,Z3635⟩,⟨Z479,(R u121 (R u89 Z1277 89) 121),Z2401,(R Z3927 u114 114)⟩,⟨Z667,Z1606,Z2657,(R Z4007 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u89 (R u65 Z845 65) 89),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3321⟩,⟨(R u71 Z321 71),Z1079,Z2256,Z3745⟩,⟨Z505,Z1449,Z2444,Z3949⟩,⟨(R u7 Z710 7),(R (R Z1658 u92 92) u94 94),Z2824,(R Z4026 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,Z921,Z2022,Z3386⟩,⟨(R Z360 u136 136),(R u7 Z1148 7),(R u37 Z2290 37),Z3866⟩,⟨Z545,Z1555,(R u57 Z2493 57),Z3968⟩,⟨(R u71 Z751 71),Z1732,(R u120 Z2910 120),Z4045⟩⟩,⟨⟨Z160,Z969,Z2117,Z3500⟩,⟨Z440,Z1199,(R u126 Z2358 126),Z3909⟩,⟨(R Z597 u92 92),Z1582,(R Z2616 u179 179),Z3988⟩,⟨Z777,Z1818,(R u57 Z3014 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4092 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,Z805,Z1870,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z270 u5 5),(R Z1020 u92 92),(R (R Z2195 u44 44) u171 171),Z3661⟩,⟨Z483,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2411,Z3937⟩,⟨(R Z675 u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2667 60),(R (R Z4011 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4117,(R u1 Z43 1),(R u1 Z43 1)⟩,Z868,(R u37 Z1912 37),Z3325⟩,⟨(R u71 Z331 71),Z1093,Z2264,Z3752⟩,⟨Z515,(R (R Z1473 u25 25) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),(R Z4033 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4142,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,(R Z2035 u56 56),Z3415⟩,⟨(R u71 Z368 71),(R u71 Z1163 71),(R u101 Z2311 101),Z3897⟩,⟨Z557,Z1559,Z2511,Z3973⟩,⟨Z762,Z1753,(R u57 Z2923 57),Z4052⟩⟩,⟨⟨Z164,Z976,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3519⟩,⟨Z453,(R u120 Z1215 120),(R u126 Z2367 126),Z3914⟩,⟨Z605,Z1586,(R (R Z2641 u113 113) u123 123),Z3992⟩,⟨Z785,Z1831,(R u57 Z3118 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,(R u37 Z1879 37),(R u120 Z3298 120)⟩,⟨(R u7 Z305 7),Z1028,(R (R Z2219 u105 105) u123 123),Z3670⟩,⟨Z488,(R (R (R Z1363 u25 25) u28 28) u155 155),Z2420,(R Z3941 u86 86)⟩,⟨Z691,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2692 120),(R Z4018 u26 26)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4121 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z880,(R u37 (R u7 Z1971 7) 37),Z3352⟩,⟨(R u7 Z336 7),(R (R Z1101 u54 54) u150 150),(R Z2273 u124 124),Z3757⟩,⟨Z523,Z1508,Z2472,Z3960⟩,⟨(R Z728 u143 143),Z1712,(R u120 (R u118 Z2887 118) 120),Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z944,(R u120 Z2057 120),Z3427⟩,⟨(R u1 Z389 1),(R u71 Z1175 71),Z2333,(R Z3901 u86 86)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1564,(R (R (R Z2566 u54 54) u58 58) u178 178),(R Z3980 u86 86)⟩,⟨Z769,Z1773,(R u60 (R u57 Z3000 57) 60),Z4056⟩⟩,⟨⟨Z183,(R (R Z991 u28 28) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3598⟩,⟨(R Z464 u26 26),(R u120 Z1227 120),Z2382,Z3919⟩,⟨Z628,Z1592,(R Z2645 u123 123),(R (R Z3999 u26 26) u86 86)⟩,⟨Z791,(R (R Z1842 u44 44) u164 164),Z3211,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4106,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z823 1),(R u37 Z1885 37),(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u7 Z316 7),(R Z1049 u5 5),Z2250,Z3696⟩,⟨Z497,(R u89 Z1381 89),Z2434,Z3945⟩,⟨(R Z703 u94 94),(R (R Z1654 u92 92) u94 94),(R (R Z2722 u54 54) u181 181),(R Z4022 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z913 u86 86) u114 114),(R u101 (R u71 Z1997 71) 101),Z3373⟩,⟨(R u7 Z341 7),(R u7 Z1137 7),(R u37 Z2278 37),Z3823⟩,⟨Z535,(R (R Z1525 u26 26) u62 62),Z2485,Z3964⟩,⟨(R u71 Z740 71),Z1727,(R u120 (R u118 Z2896 118) 120),Z4041⟩⟩,⟨⟨Z156,Z950,(R u57 Z2074 57),Z3445⟩,⟨(R u1 Z402 1),Z1187,Z2344,Z3905⟩,⟨(R Z593 u92 92),Z1569,Z2606,Z3984⟩,⟨Z773,Z1799,(R u57 Z3010 57),Z4060⟩⟩,⟨⟨Z188,(R (R Z996 u28 28) u148 148),(R (R Z2167 u105 105) u122 122),Z3604⟩,⟨Z472,(R u121 (R u89 Z1270 89) 121),Z2388,Z3923⟩,⟨Z652,Z1598,Z2650,(R Z4003 u86 86)⟩,⟨Z797,Z1849,(R (R Z3233 u64 64) u191 191),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4089,(R u1 Z15 1),(R u1 Z15 1)⟩,Z802,Z1867,(R (R Z3259 u123 123) u125 125)⟩,⟨Z264,(R Z1017 u92 92),(R (R Z2191 u44 44) u171 171),Z3644⟩,⟨Z480,(R u121 (R u89 Z1279 89) 121),Z2404,(R Z3928 u114 114)⟩,⟨Z668,Z1608,(R u60 Z2661 60),(R Z4008 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u89 (R u65 Z851 65) 89),(R u37 Z1906 37),Z3322⟩,⟨(R u71 Z327 71),Z1081,Z2258,Z3746⟩,⟨Z509,(R (R Z1469 u25 25) u157 157),Z2450,Z3950⟩,⟨(R u7 Z713 7),Z1659,(R Z2829 u56 56),(R Z4027 u26 26)⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z922,Z2026,Z3388⟩,⟨(R u71 Z362 71),(R u7 Z1149 7),(R u37 Z2291 37),Z3868⟩,⟨Z546,Z1556,(R u57 Z2497 57),Z3970⟩,⟨Z758,Z1734,(R u57 Z2919 57),Z4049⟩⟩,⟨⟨Z161,Z970,Z2124,Z3501⟩,⟨Z444,(R Z1205 u56 56),(R u126 Z2361 126),Z3910⟩,⟨(R Z598 u92 92),Z1583,(R Z2618 u179 179),Z3989⟩,⟨Z778,Z1819,(R u57 Z3015 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z806,(R u37 Z1873 37),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z1021 u92 92),Z2205,Z3663⟩,⟨Z484,Z1341,Z2414,Z3938⟩,⟨(R Z676 u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2679 120),(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4118,(R u1 Z44 1),(R u1 Z44 1)⟩,Z871,(R (R Z1931 u54 54) u166 166),Z3327⟩,⟨(R u71 Z332 71),(R (R Z1098 u54 54) u150 150),Z2267,Z3753⟩,⟨Z519,(R (R Z1497 u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3954 u114 114)⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4146,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,(R u120 Z2054 120),Z3417⟩,⟨(R u71 Z369 71),(R u71 Z1165 71),(R (R Z2325 u105 105) u125 125),Z3898⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1560,(R (R (R Z2562 u54 54) u58 58) u178 178),(R Z3974 u114 114)⟩,⟨Z764,(R (R Z1761 u102 102) u114 114),(R u57 Z2924 57),Z4053⟩⟩,⟨⟨Z179,Z982,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3524⟩,⟨Z455,(R u120 Z1217 120),(R u126 Z2371 126),Z3915⟩,⟨Z609,Z1588,(R (R Z2642 u113 113) u123 123),(R Z3993 u114 114)⟩,⟨Z787,Z1837,(R u57 Z3123 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),(R u37 Z1880 37),(R u120 Z3299 120)⟩,⟨(R u7 Z306 7),Z1032,(R (R Z2220 u105 105) u123 123),Z3689⟩,⟨Z493,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2430,(R Z3942 u26 26)⟩,⟨(R Z699 u94 94),Z1640,(R u37 Z2712 37),(R Z4019 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,(R u37 (R u7 Z1973 7) 37),Z3353⟩,⟨(R u7 Z338 7),(R (R Z1102 u54 54) u150 150),(R Z2274 u124 124),Z3767⟩,⟨Z525,Z1514,Z2479,(R Z3961 u86 86)⟩,⟨(R u71 Z733 71),Z1724,(R u120 (R u118 Z2888 118) 120),Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4153 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,(R Z2059 u102 102),Z3430⟩,⟨(R u1 Z392 1),Z1182,Z2336,(R Z3902 u86 86)⟩,⟨Z573,Z1565,(R (R (R Z2567 u54 54) u58 58) u178 178),(R Z3981 u26 26)⟩,⟨Z770,Z1787,(R u60 (R u57 Z3001 57) 60),Z4057⟩⟩,⟨⟨Z184,(R (R Z992 u28 28) u148 148),Z2156,Z3599⟩,⟨Z467,(R u120 Z1228 120),Z2383,Z3920⟩,⟨Z635,Z1594,(R (R Z2646 u113 113) u123 123),(R Z4000 u86 86)⟩,⟨Z794,(R (R Z1843 u44 44) u164 164),Z3226,Z4079⟩⟩⟩,⟨⟨⟨⟨Z35,Z4107,Z35,Z35⟩,(R u1 Z827 1),(R u37 (R Z1888 u5 5) 37),(R u126 Z3306 126)⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1072 u69 69) u86 86) u117 117),Z2251,Z3703⟩,⟨Z499,Z1384,Z2435,Z3946⟩,⟨(R Z704 u94 94),(R (R Z1655 u92 92) u94 94),Z2806,(R Z4023 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z915 u86 86) u114 114),(R u101 (R u71 Z1999 71) 101),Z3382⟩,⟨(R u7 Z342 7),(R u7 Z1139 7),(R u37 Z2281 37),Z3824⟩,⟨Z538,(R (R Z1526 u26 26) u62 62),Z2486,Z3965⟩,⟨(R u71 Z742 71),Z1728,(R u120 (R u118 Z2898 118) 120),Z4042⟩⟩,⟨⟨Z157,Z952,(R u57 Z2076 57),Z3446⟩,⟨(R u1 Z405 1),Z1193,Z2347,Z3906⟩,⟨Z594,Z1571,Z2607,Z3985⟩,⟨Z774,Z1813,(R u57 Z3011 57),Z4064⟩⟩,⟨⟨Z189,Z997,(R (R Z2168 u105 105) u122 122),Z3613⟩,⟨Z476,(R u121 (R u89 Z1271 89) 121),Z2389,Z3924⟩,⟨Z653,Z1600,Z2651,(R Z4004 u86 86)⟩,⟨Z798,Z1852,(R (R Z3234 u64 64) u191 191),Z4085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
