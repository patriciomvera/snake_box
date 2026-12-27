import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2072113 : Store4 := (node (node (node (node (node (lf 155653) (lf 1499191) (lf 53332555735073) (lf 3359091)) (node (lf 117110136316053) (lf 16980091061) (lf 62129856946257) (lf 109963242962996)) (node (lf 12819095703) (lf 8560262142083443769540) (lf 14093884496544902529118) (lf 12819095703)) (node (lf 129754989985965) (lf 16711885001) (lf 3178801) (lf 129754989985965))) (node (node (lf 110511187435657) (lf 136901614297269) (lf 1612353545167503398) (lf 3441021)) (node (lf 18143619751945) (lf 140200551833775) (lf 1007735) (lf 139650191573046)) (node (lf 15100813471) (lf 15906480325) (lf 3293443) (lf 15100813471)) (node (lf 26941189365801) (lf 14967087323) (lf 3391803) (lf 26941189365801))) (node (node (lf 11678236816) (lf 136901614182553) (lf 132506789159081) (lf 116558433779736)) (node (lf 7969822190145161560200) (lf 106115557105825) (lf 25233924214) (lf 123158724870216)) (node (lf 29139809902597) (lf 123709085524113) (lf 3457297) (lf 29139809902597)) (node (lf 106114751783085) (lf 15101305051) (lf 3424585) (lf 106114751783085))) (node (node (lf 3422724115) (lf 106115557187757) (lf 139104396091565) (lf 136350717116456)) (node (lf 990895282853200012) (lf 1638599) (lf 8255266875) (lf 139653010145376)) (node (lf 10920940892388331913224) (lf 120960776315028) (lf 3326235) (lf 10920940892388331913224)) (node (lf 3959857203) (lf 69825498701855) (lf 3342687) (lf 3959857203)))) (node (node (node (lf 1409392645) (lf 1396180759362289686) (lf 1585320401457250336) (lf 3375481)) (node (lf 30238247673875) (lf 106115691405471) (lf 13577312605488510992464) (lf 131953475846196)) (node (lf 35736342749209) (lf 1794253) (lf 1720444884563640414) (lf 35736342749209)) (node (lf 1433647) (lf 123709622493337) (lf 3391797) (lf 1433647))) (node (node (lf 109962438246537) (lf 101717107875993) (lf 8121098345) (lf 3359103)) (node (lf 1261025489527668744) (lf 9371810785588751548574) (lf 1007667) (lf 123157785346106)) (node (lf 10805780625) (lf 8707854109071898083468) (lf 3449251) (lf 10805780625)) (node (lf 35737416605737) (lf 1810525) (lf 3375425) (lf 35737416605737))) (node (node (lf 3288604689) (lf 9150449853405299277976) (lf 7449976939) (lf 138548666662936)) (node (lf 12550660251) (lf 869299194305052832) (lf 16712007864) (lf 138551887888456)) (node (lf 30239724216359) (lf 1080978823225868432) (lf 3211543) (lf 30239724216359)) (node (lf 132504104607919) (lf 123709890928845) (lf 3244363) (lf 132504104607919))) (node (node (lf 1220629) (lf 12685107381) (lf 1957999) (lf 100067101294636)) (node (lf 2214846487) (lf 12101532530700077006856) (lf 208915598884972) (lf 2080894)) (node (lf 1044936280432255112) (lf 14899937478) (lf 3178789) (lf 1044936280432255112)) (node (lf 3959840787) (lf 15101321435) (lf 3514795) (lf 3959840787)))) (node (node (node (lf 1122313) (lf 104465954168982) (lf 1013431976714764496) (lf 3473785)) (node (lf 100615985504407) (lf 140200686117047) (lf 13577312604388730732592) (lf 102266795671606)) (node (lf 53328528744465) (lf 7315497029) (lf 140203706269886) (lf 53328528744465)) (node (lf 3154468903) (lf 136904298930377) (lf 3522869) (lf 3154468903))) (node (node (lf 13758734477) (lf 106115288703129) (lf 8121032745) (lf 3539327)) (node (lf 101715631349911) (lf 21475369008) (lf 991351) (lf 139650460008506)) (node (lf 15100813457) (lf 53331750363153) (lf 3383707) (lf 15100813457)) (node (lf 62126769446957) (lf 53332555767885) (lf 3506497) (lf 62126769446957))) (node (node (lf 14026940557) (lf 1414197357163397146) (lf 1941613) (lf 100066832859176)) (node (lf 10805797005) (lf 46734412161093) (lf 136904768684216) (lf 131955623329876)) (node (lf 1384489) (lf 51132995625029) (lf 3375385) (lf 1384489)) (node (lf 132504104607917) (lf 15101305037) (lf 3178833) (lf 132504104607917))) (node (node (lf 29138736029701) (lf 16980091067) (lf 8523735147) (lf 1409068)) (node (lf 6375596055) (lf 110514274869385) (lf 208915598770268) (lf 138555109113976)) (node (lf 1342130966160048171) (lf 14899789974) (lf 3375401) (lf 1342130966160048171)) (node (lf 1387137825643986964) (lf 140202833862815) (lf 3359083) (lf 1387137825643986964)))) (node (node (node (lf 22541666230281) (lf 12752183446) (lf 1013430876934635680) (lf 3219847)) (node (lf 100066162573463) (lf 105015911309471) (lf 8892402629997261095088) (lf 1490998)) (node (lf 10625756950164884619280) (lf 14832771277) (lf 3227907) (lf 10625756950164884619280)) (node (lf 16040468655) (lf 6376104027) (lf 3473719) (lf 16040468655))) (node (node (lf 148437157003280) (lf 136901614280857) (lf 62129453998121) (lf 100065759117336)) (node (lf 6789122479188201341064) (lf 106115691421881) (lf 974903) (lf 1572928)) (node (lf 123708011454617) (lf 132506252353741) (lf 3244303) (lf 123708011454617)) (node (lf 62126769446929) (lf 12839366271999406669900) (lf 3195205) (lf 62126769446929))) (node (node (lf 14027071633) (lf 104466222637210) (lf 68727060930605) (lf 116559507521576)) (node (lf 14832279693) (lf 13691846853) (lf 8389615675) (lf 1835104)) (node (lf 10920688686960707141640) (lf 1531270608053633044) (lf 3522841) (lf 10920688686960707141640)) (node (lf 132503030800529) (lf 16980353229) (lf 3277149) (lf 132503030800529))) (node (node (lf 10182836929063844724740) (lf 12953559213) (lf 140203907735727) (lf 139649520484396)) (node (lf 14966595743) (lf 128106595147913) (lf 139104060407996) (lf 14966595743)) (node (lf 59926403964965) (lf 14564368537) (lf 3522857) (lf 59926403964965)) (node (lf 12617973941) (lf 1843297) (lf 3441009) (lf 12617973941))))) (node (node (node (node (lf 17314234372) (lf 30239992635415) (lf 1585320401457348688) (lf 3391859)) (node (lf 14295670933) (lf 16980091053) (lf 62129856946225) (lf 116560312827956)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 1720444884832141422) (lf 14966579351)) (node (lf 1062952877965025420) (lf 14564270233) (lf 3211569) (lf 1062952877965025420))) (node (node (lf 110512261177481) (lf 106115288719529) (lf 1612353544764571686) (lf 3473789)) (node (lf 1261025489527685140) (lf 140200551833759) (lf 974931) (lf 105565599039546)) (node (lf 106113677910169) (lf 13758931085) (lf 3326211) (lf 106113677910169)) (node (lf 35737416622125) (lf 14832853147) (lf 3440955) (lf 35737416622125))) (node (node (lf 1187857) (lf 7084382990303170461848) (lf 136904835670185) (lf 1245208)) (node (lf 1269787) (lf 7121298999747529801888) (lf 206716307161192) (lf 1638472)) (node (lf 29140078338053) (lf 132505178546321) (lf 3490065) (lf 29140078338053)) (node (lf 132503030849709) (lf 139103053766869) (lf 3490121) (lf 132503030849709))) (node (node (lf 5570207763) (lf 12953559227) (lf 132507057627309) (lf 138549740404776)) (node (lf 990895282853150860) (lf 1646665) (lf 8255135803) (lf 1966192)) (node (lf 128104984289417) (lf 118761551593620) (lf 3522847) (lf 128104984289417)) (node (lf 3557187603) (lf 69825364451359) (lf 3408225) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 11437512780695877238806) (lf 1585320401323032608) (lf 3408249)) (node (lf 30238650343447) (lf 140200686117051) (lf 13577312605488510992432) (lf 136351522422836)) (node (lf 53328528793625) (lf 1786060) (lf 17114710238) (lf 53328528793625)) (node (lf 3288719403) (lf 136903762026697) (lf 3424565) (lf 3288719403))) (node (node (lf 1207006484530044932) (lf 136901614297257) (lf 7584161865) (lf 3383707)) (node (lf 88520954929301) (lf 9371810785588483047582) (lf 679987) (lf 1523770)) (node (lf 12953329817) (lf 1712209) (lf 3482023) (lf 12953329817)) (node (lf 26941055115281) (lf 53332555817045) (lf 3408193) (lf 26941055115281))) (node (node (lf 5436088337) (lf 1531963) (lf 7315742763) (lf 139648178307096)) (node (lf 14698373275) (lf 869299194036617376) (lf 16711876792) (lf 139651399532616)) (node (lf 3154452519) (lf 6107603027) (lf 3227927) (lf 3154452519)) (node (lf 106114751766697) (lf 139103322218709) (lf 3260747) (lf 106114751766697))) (node (node (lf 29138736029715) (lf 139100906021045) (lf 69826572574827) (lf 102266124582956)) (node (lf 6375612447) (lf 114912455614661) (lf 208915598884956) (lf 136355548954736)) (node (lf 32438747504683) (lf 122060287819926) (lf 3227941) (lf 32438747504683)) (node (lf 1482805) (lf 140202833862875) (lf 3359079) (lf 1482805)))) (node (node (node (lf 22541129293829) (lf 12752191671) (lf 1013431976714764448) (lf 3506553)) (node (lf 10671562903) (lf 140200686117039) (lf 132507192107241) (lf 109963377180726)) (node (lf 53330676293657) (lf 7315628109) (lf 3162371) (lf 53330676293657)) (node (lf 7449468971) (lf 123709622395033) (lf 3359031) (lf 7449468971))) (node (node (lf 253969) (lf 136902151184565) (lf 7047028777) (lf 92369177608216)) (node (lf 119309428007061) (lf 21475368992) (lf 8121147447) (lf 109964048269376)) (node (lf 15101075617) (lf 62128917192721) (lf 3244301) (lf 15101075617)) (node (lf 35737416572945) (lf 68725987057749) (lf 3522881) (lf 35737416572945))) (node (node (lf 10805715081) (lf 11585104749883086422042) (lf 68727060930667) (lf 102265856147496)) (node (lf 12684894363) (lf 46734143692805) (lf 8523849851) (lf 136353669906516)) (node (lf 26940786663461) (lf 51132995624981) (lf 3408153) (lf 26940786663461)) (node (lf 132503030833297) (lf 16980386013) (lf 3391829) (lf 132503030833297))) (node (node (lf 46730922074117) (lf 106115557138605) (lf 7449960495) (lf 131952938975276)) (node (lf 10551960966121102983190) (lf 128107132035271) (lf 16980476124) (lf 139654620758136)) (node (lf 1417261) (lf 15101272277) (lf 3408169) (lf 1417261)) (node (lf 169328347742228) (lf 17114587355) (lf 3309933) (lf 169328347742228)))) (node (node (node (lf 40133852274697) (lf 106115288719541) (lf 7449944103) (lf 3375485)) (node (lf 1253401) (lf 140200551866551) (lf 1085498367919390896) (lf 131953610063926)) (node (lf 10625756967207516225552) (lf 15906513101) (lf 3252619) (lf 10625756967207516225552)) (node (lf 16040583343) (lf 6241869851) (lf 3506487) (lf 16040583343))) (node (node (lf 1302673) (lf 106115288604825) (lf 66527500509225) (lf 102264782405656)) (node (lf 7969714099905612644488) (lf 106115691421873) (lf 2039929) (lf 136352327729216)) (node (lf 123708011454609) (lf 123709085556881) (lf 3260687) (lf 123708011454609)) (node (lf 91882494582086001678942224) (lf 12839492374438441861196) (lf 3211591) (lf 91882494582086001678942224))) (node (node (lf 7674638256168252833928) (lf 104466222637210) (lf 68726792233005) (lf 123156577386536)) (node (lf 846764701211852940) (lf 14228750533) (lf 8523833451) (lf 131956428636256)) (node (lf 10920940892388331929636) (lf 1531274456545656852) (lf 3195163) (lf 10920940892388331929636)) (node (lf 132504104607889) (lf 9298167940976811344076) (lf 3211615) (lf 132504104607889))) (node (node (lf 10182981044251920580612) (lf 139101174472877) (lf 16108085422) (lf 100067638165556)) (node (lf 10671579287) (lf 128107132035269) (lf 139104060407996) (lf 10671579287)) (node (lf 59926403915789) (lf 15101272265) (lf 3195179) (lf 59926403915789)) (node (lf 103366442524820) (lf 53332690051153) (lf 3457393) (lf 103366442524820))))) (node (node (node (node (lf 1409359877) (lf 1396146124410372118) (lf 1585320401457348640) (lf 3539315)) (node (lf 116560313385109) (lf 106115691405495) (lf 62129856913457) (lf 123157382692916)) (node (lf 14966841503) (lf 8560262142083443753096) (lf 1720444884832141406) (lf 14966841503)) (node (lf 129754989961356) (lf 16711884953) (lf 3309873) (lf 129754989961356))) (node (node (lf 110512261243017) (lf 106115288719513) (lf 1612353545167224870) (lf 3506557)) (node (lf 1261021641035644936) (lf 7084410014100092207262) (lf 974899) (lf 109963645616186)) (node (lf 123705863954585) (lf 15906611405) (lf 3350935) (lf 123705863954585)) (node (lf 35737416622121) (lf 14967070875) (lf 3522875) (lf 35737416622121))) (node (node (lf 2214731785) (lf 9150418326558640242840) (lf 131957033337000) (lf 131951596797976)) (node (lf 50031738707987) (lf 869299194305118384) (lf 25233924200) (lf 131954818023496)) (node (lf 1315075283132653572) (lf 132506252353681) (lf 3178773) (lf 1315075283132653572)) (node (lf 106114751783081) (lf 14832853205) (lf 3162443) (lf 106114751783081))) (node (node (lf 1812127763) (lf 139101174472891) (lf 139104127393965) (lf 139649252048936)) (node (lf 1302559) (lf 12101424440460528091144) (lf 2072701) (lf 2031736)) (node (lf 101166882300040) (lf 120960574849172) (lf 3178785) (lf 101166882300040)) (node (lf 3959873587) (lf 1576312652513886238) (lf 3440993) (lf 3959873587)))) (node (node (node (lf 4630683653) (lf 1396180759362191382) (lf 123710025212121) (lf 3424633)) (node (lf 1252017190694215698) (lf 106115691372719) (lf 13577312605488510795824) (lf 138550545711156)) (node (lf 53330676293663) (lf 7315529805) (lf 17114710206) (lf 53330676293663)) (node (lf 3288719399) (lf 119311307448473) (lf 3473717) (lf 3288719399))) (node (node (lf 11611021453) (lf 136901614297241) (lf 7584161833) (lf 3408255)) (node (lf 101715094462613) (lf 1581121) (lf 1666398940255895602) (lf 131953878499386)) (node (lf 15100813465) (lf 53331750395977) (lf 3514795) (lf 15100813465)) (node (lf 62125695672361) (lf 68725987057755) (lf 3440961) (lf 62125695672361))) (node (node (lf 5436219409) (lf 1414197357163462698) (lf 7449960491) (lf 94569274638376)) (node (lf 119859250970779) (lf 869298094524989600) (lf 136904768684216) (lf 123159530176596)) (node (lf 3691323431) (lf 5704933395) (lf 3277079) (lf 3691323431)) (node (lf 97318390276241) (lf 15101305045) (lf 3293515) (lf 97318390276241))) (node (node (lf 46730922074131) (lf 12685107373) (lf 8523751535) (lf 116559775957036)) (node (lf 2080595991) (lf 119310502125765) (lf 1711436586065690716) (lf 138554572243056)) (node (lf 58827831877675) (lf 14899937430) (lf 3260709) (lf 58827831877675)) (node (lf 169328347856932) (lf 17114603743) (lf 3408231) (lf 169328347856932)))) (node (node (node (lf 22541666164741) (lf 104465954168982) (lf 1013431976714698912) (lf 3539321)) (node (lf 12282175639) (lf 140200686117023) (lf 132507192107217) (lf 116560447045686)) (node (lf 53330676293649) (lf 7315496973) (lf 3187075) (lf 53330676293649)) (node (lf 7449468967) (lf 136904298930329) (lf 3408183) (lf 7449468967))) (node (node (lf 385041) (lf 101716973658265) (lf 66528037642313) (lf 94568200896536)) (node (lf 101715631349897) (lf 175926222913568) (lf 1040503) (lf 116561118134336)) (node (lf 106113677861009) (lf 12396716473473078755344) (lf 3162383) (lf 106113677861009)) (node (lf 62126769446953) (lf 68725987057741) (lf 3547567) (lf 62126769446953))) (node (node (lf 11879456905) (lf 11585104749883086422042) (lf 68726792478765) (lf 105564391079976)) (node (lf 14832328853) (lf 1459208065542299652) (lf 8389615723) (lf 138552693194836)) (node (lf 22542605918217) (lf 1531274456545771588) (lf 3424537) (lf 22542605918217)) (node (lf 106114751733905) (lf 14832804045) (lf 3424597) (lf 106114751733905))) (node (node (lf 46732801155093) (lf 12953559221) (lf 69826438324271) (lf 136350985551916)) (node (lf 10805829783) (lf 114912455614601) (lf 16980476092) (lf 139654889193596)) (node (lf 26941055131685) (lf 14564368585) (lf 3424553) (lf 26941055131685)) (node (lf 103916265447573) (lf 17114587295) (lf 3285391) (lf 103916265447573)))) (node (node (node (lf 40134926082057) (lf 101717107974313) (lf 7047012391) (lf 3391869)) (node (lf 18143619768341) (lf 140200551866543) (lf 1085498367650955440) (lf 136351656640566)) (node (lf 10805829785) (lf 14027432077) (lf 3260675) (lf 10805829785)) (node (lf 130854635831471) (lf 6376087579) (lf 3522871) (lf 130854635831471))) (node (node (lf 1433745) (lf 136902151184553) (lf 136905372803273) (lf 105563317338136)) (node (lf 7969822190145161576596) (lf 106115691389105) (lf 206716307161192) (lf 138551351017536)) (node (lf 29140078370853) (lf 132505178579089) (lf 3293455) (lf 29140078370853)) (node (lf 91882494649641645491191824) (lf 123709890978005) (lf 3227975) (lf 91882494649641645491191824))) (node (node (lf 1543675923) (lf 12617998490) (lf 13429734148749316948012) (lf 1376296)) (node (lf 990879889287708812) (lf 1630279) (lf 8523833435) (lf 136354475212896)) (node (lf 10920940888539839889416) (lf 120960776315076) (lf 3244315) (lf 10920940888539839889416)) (node (lf 8855301943827497287824) (lf 1826911) (lf 3277151) (lf 8855301943827497287824))) (node (node (lf 12147957909) (lf 16980123837) (lf 1974385) (lf 102266661453876)) (node (lf 12819095707) (lf 128106595131529) (lf 139104060407996) (lf 12819095707)) (node (lf 130304812884109) (lf 16711950553) (lf 3260715) (lf 130304812884109)) (node (lf 12349513876) (lf 53332690051105) (lf 3482023) (lf 12349513876))))) (node (node (node (node (lf 2483101701) (lf 1396180759362289702) (lf 12986944728738600452128) (lf 3252619)) (node (lf 1237015) (lf 106115691405487) (lf 62129722695729) (lf 1474612)) (node (lf 1318945) (lf 181426532859980) (lf 1720444884832075870) (lf 1318945)) (node (lf 1062952877965025420) (lf 123709622493385) (lf 3375413) (lf 1062952877965025420))) (node (node (lf 92369178460297) (lf 136902151184567) (lf 1908841) (lf 3539325)) (node (lf 1261025489527685128) (lf 9371810785588751548590) (lf 1007699) (lf 116560715481146)) (node (lf 123708011454623) (lf 14832738445) (lf 3416479) (lf 123708011454623)) (node (lf 62126769446959) (lf 122060556427418) (lf 3350935) (lf 62126769446959))) (node (node (lf 3288473609) (lf 9150449853405433495704) (lf 136355079848104) (lf 136349643374616)) (node (lf 1270064574955216914) (lf 869299194305118368) (lf 16712007896) (lf 136352864600136)) (node (lf 1315079681447600132) (lf 1008921229187940496) (lf 3195157) (lf 1315079681447600132)) (node (lf 132503030849705) (lf 16980353243) (lf 3195211) (lf 132503030849705))) (node (node (lf 3422740499) (lf 103916399665325) (lf 131957301805228) (lf 98967589650476)) (node (lf 2214846491) (lf 12101532530700077023240) (lf 1711436586065690716) (lf 2064508)) (node (lf 1044936280432255112) (lf 14967054487) (lf 3211553) (lf 1044936280432255112)) (node (lf 3691405331) (lf 1576329145188302878) (lf 3490145) (lf 3691405331)))) (node (node (node (lf 4630814725) (lf 105015777091735) (lf 123709890961617) (lf 3449251)) (node (lf 1252030385236402194) (lf 106115691372703) (lf 13577312605488242360368) (lf 139650057355316)) (node (lf 35736342700049) (lf 6241755205) (lf 17114579134) (lf 35736342700049)) (node (lf 7449485359) (lf 136903762026649) (lf 3506485) (lf 7449485359))) (node (node (lf 13758505101) (lf 106115288703145) (lf 8121032777) (lf 3441023)) (node (lf 88520954929289) (lf 175926222913568) (lf 8523817079) (lf 138550948364346)) (node (lf 12953329809) (lf 62128917192777) (lf 3547567) (lf 12953329809)) (node (lf 35737416605713) (lf 68725718605909) (lf 3473729) (lf 35737416605713))) (node (node (lf 82209907429036952849055752) (lf 1414197357163462682) (lf 13355992209000642732074) (lf 98967321215016)) (node (lf 10805797013) (lf 1613893) (lf 136904768684216) (lf 1736788)) (node (lf 3691372583) (lf 1744981) (lf 3326231) (lf 3691372583)) (node (lf 106114751766673) (lf 139103322218701) (lf 3342667) (lf 106114751766673))) (node (node (lf 46732801122323) (lf 139100906021037) (lf 69826572574767) (lf 123156845821996)) (node (lf 6375596059) (lf 128106595147973) (lf 1711436586065690716) (lf 139654083887216)) (node (lf 1342104577880981547) (lf 14497136790) (lf 3309861) (lf 1342104577880981547)) (node (lf 169328347856916) (lf 15101321375) (lf 3424615) (lf 169328347856916)))) (node (node (node (lf 40133852209157) (lf 12349530262) (lf 1013431976446263456) (lf 3187075)) (node (lf 12282224791) (lf 105015911309487) (lf 1085498367919587504) (lf 123157516910646)) (node (lf 10625612834976808763408) (lf 14027432133) (lf 3195139) (lf 10625612834976808763408)) (node (lf 12819243183) (lf 136903761928345) (lf 3424567) (lf 12819243183))) (node (node (lf 385055) (lf 136901614280873) (lf 66528037642281) (lf 98966247473176)) (node (lf 119309428072601) (lf 175926222913568) (lf 8523800631) (lf 123158187999296)) (node (lf 123705863905425) (lf 132505178579145) (lf 3211535) (lf 123705863905425)) (node (lf 62125695639569) (lf 68725718556749) (lf 3178821) (lf 62125695639569))) (node (node (lf 11879587985) (lf 12752224443) (lf 68727060930637) (lf 109962437656616)) (node (lf 12684845197) (lf 117111747322053) (lf 8389615707) (lf 139652204838996)) (node (lf 26940786647049) (lf 1531274456545771540) (lf 3490073) (lf 26940786647049)) (node (lf 132504104607913) (lf 16980353237) (lf 3490133) (lf 132504104607913))) (node (node (lf 46732801122309) (lf 139101174472885) (lf 8523735087) (lf 138550008840236)) (node (lf 12819112095) (lf 119310502125705) (lf 16980345020) (lf 12819112095)) (node (lf 59926672416811) (lf 16711885013) (lf 3457321) (lf 59926672416811)) (node (lf 103366442524820) (lf 1144037465621479582) (lf 3408241) (lf 103366442524820)))) (node (node (node (lf 92919001391241) (lf 101717107974297) (lf 1612353545167503430) (lf 3416479)) (node (lf 13745439023113) (lf 140200551866527) (lf 1085497268139327664) (lf 138550679928886)) (node (lf 12953329823) (lf 14832738501) (lf 3285391) (lf 12953329823)) (node (lf 1450033) (lf 6107586587) (lf 3359035) (lf 1450033))) (node (node (lf 1433759) (lf 136902151184537) (lf 136905372803241) (lf 109961363914776)) (node (lf 7969822190145161576584) (lf 106115691389089) (lf 206716307161192) (lf 139650862661696)) (node (lf 24741763391493) (lf 132506252353737) (lf 3326223) (lf 24741763391493)) (node (lf 97318524526761) (lf 139103322218715) (lf 3342663) (lf 97318524526761))) (node (node (lf 1812111379) (lf 106115557187765) (lf 139104396091597) (lf 131952670539816)) (node (lf 990895282853200020) (lf 21878079559) (lf 8523833403) (lf 138553498501216)) (node (lf 10920940892388331929608) (lf 990910679573102740) (lf 3277083) (lf 10920940892388331929608)) (node (lf 3691421747) (lf 69825498701915) (lf 3318163) (lf 3691421747))) (node (node (lf 14295441557) (lf 12685058221) (lf 62129856946281) (lf 105565196386356)) (node (lf 14966579355) (lf 128107668971721) (lf 2089087) (lf 14966579355)) (node (lf 103365905588364) (lf 15101272217) (lf 3309867) (lf 103365905588364)) (node (lf 12617949332) (lf 53332689952801) (lf 3539313) (lf 12617949332))))))
set_option maxRecDepth 524288 in
private def p2072113 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187445dc61f0c16131245cc4590dc522de19784909147228c3ad85890b16187c307860b0c42130425084ea916b10dc25f48b38f7e1f12458c23b0522084a457c091042922b625284a3111d22ae26984af11531efc275489d8956128c39247a3810e0db22ebc3a900ea175c0f784a509561e8c1ab45d7875201d42c785e90bae0d5c2c5860f0c42128c44e48a791461c940f784a1114b162c40a84ea914712943df88049143021c44fc3dd06d92276402872491371884273489989a6141244bc02d0252038a44ac6170a26000a449c089014908461118210912312e4350488f83de1d8e3b1835689a310fc26845cf8b9e0c1a446c26703fd222e11082148aaf02a42ab85e90b1e07ba444c37506c11efe3df861c85ef0db417b8370910f01a4054488583521cb22f2c5e50c19220e03a80a891030ecc1ab487f887a0e44267487d894e0d5a43dc08b01121ca243cc1f110ef12ac1ab47b787ba0dc22bbc7b70aed2026404835690eb0df426548738ef612422acc1cf038201022aac60f0aa914be29785588a6f14dc01c47678ece02a2438c23f0e8521be120874290db20a4261486b8e1220e2434c0ff0199219e2d68597106d219601881848f8f1f1c2bb452b8a5615da431c73f09851cb639684c48aeb183c2ba472b8e5615d2430c32f0815217e25986a08b931724183485d812a0dba42dc113014521660da82b690af025410a4855847e214e1c284ca90a30074054484f845a21361ca84ca909701d41ac4849896210bc26147258e4a1302057c0af02c9211e39284c4908b04fc0b045cb8bb2147e183851f0b95210e0a4820681f703ec066483f803a131441f80a490831314051883f8c2620f62f4855690771cac2aa483983c21d6a41bc4b9029a081a41ac1b108b220c2419c4b309851f5e26c84b70fae13a2418c4d9105f13a43a482b08f3312a42528798905b0534219815c9057044c3c284e890531c240f6482780ea07ca412c28504b1151638584e880f7000c03d85130c2e1512411c4af0981208608382b28ecb1d942cf46298c5218ac2c3481f8e6a186a0e3c1c7008120760ed81c90081206e22f830a8b8b12bc25f419980ae066402045158a2a171418348198c32145a40bc4d309d120563078620902712dc236842d0df9204607f83a507ed142603a81ef09560d62283c5090942141a407c4df0499203625284a90a09202e21d84c4901318842eac60f0ba9201e25b8208900b12a4275480381920a6412c4801847e132a3ffc46d0911171e2e383068ffb079412747fb84ce09623fcc28103f51fde14e829f00811fd61f6850e8a6314c42cf824e8a4f149c2c447f380fe1f32144c4a509810a1e1438288837f06fc02047f1846a1fbe03e81fa8fdb0f5c3f5c27109ed1fa63b080408fcf0a7412b47b184821ec23f2c43d098d1f8e1e984f68fc30f4c3efc28109ed1e8622187a08dff110c37f47dd84fa13da3edc5ad0a5314a430687d88a4f149c30587d887270cfc1c984188fb312cc26047d78a0a1ddc30d47d585260a5402047d38766102a3e8c62109e11f3e14d82148f9b0f5c1b044fd88c213f23e5c321063e13ca3e4c1f30e4f1c9c2c447c78a5618423e2c4d909d51f0e25384ea8f8316243dfc5270c1613023dec38b09991eee148850c85130a2402047b9832e03dc0204211851a08423dbc52b0b191ed60e280408f471e8c26047b38516143a3d8c3970f5f110c26647ad8b5a14a430684c08bcb102c29485e48eaf118427a472d8e5a0ad22d9c2b50eae16ca3d5c5490ab718642ad47a987520d823d3c5810b551e9630c857a8f471c6c30547a187221bfa3cfc241046a1a2a3cec429097d04e609c86d88afb157c2fa857c8f370fb428547998ef20ac23cbc22109951e5611c84ca8f271cd42b84791863e0b623c7c377099515462c9862b0aa11e3601c83070a6e18642e3478b879a0d823c4c3d709ed1e1e1ee850e8f0b1d2415b47838b62179e2f485e68f030e3c266477f880a1df630e861f0bc51dee3a385f68ef3140c3b6c76d0c511676297859c8eef18ac31445ef8bde1dd6307862e8ee7183c306477181960e9a3b7c62f0b2f183c2cb476d8c5616a23b5c3d107820c2a3b4c52f0b211d9e2c4861f0aa51d96315861a8ec714b42c746018c0212b23b0c0c904b11d7e04181fe8ebb09a40ff453f875213c2292c0390a4a14fa3adc13d03d91d6622884ee8eaf130c29786148eab08f4399475382260aca3a8c7130c4114b629685d68e7b10fc39e474f83c207ba3a6c74905651d2e08982b309d61d262d587478c3e18723a2c22d0e870e3c2654741868a105239fc7350c111cf611b84c88e7718ac2f54739897206a40a682af040e1cde2d487358c56164a399c43f09911cc6261872f85661cb6306872b8c1e16b2394c0030072145c30c85368e4f149c2d582ae8a37000c28cc51b0a311c9630585270b1207ba391c1e103d91c860ef81ec8e3f077c0f7471d8a5e16ca38dc61f0ba51c6601d803d05491c5e00183070a32181c2e44715879613ca389c5290b151c4626c84e88a47000c29285228e1f13a4386c4bf0e17187430f860a8e13182c2c0c61f0b1106ee01c81bb0a6a185c2c0470784da060a382c13102420102381c27902660b22380c4790a191bfe11b84cc8dfb053421046fb878e0f6418546f988521b8a37bc1b10561) (ReplayFast.packedGroup 6 0x24ae11981f88c7b079441b461f8c3e18f43ee86a292530f7c1f0878c9247006408880a8923f007421c81608c7b187c31e891f0fba248a493c37d11c9249640d86729247079435a88f3121124861a68356923f1f743ef867e8c7b1f7431e491589c2093230fc61f03be245436a86490d5e01d4479874e923b0df4263491b835224662c089178b560ac248ac1df10b2245447989090eb619b2479c8f30b0d245631a89118c1e243e2d585810eb5242603a81ee8afb031c2be81708c3f187c37349058702131a477c777113f227c282461f8c3e216614184f686d70b741b5483f889a000e001857f02e118ae06680e08c3f187c3ef867c8c3f079427b82810cce219c3074619818e1eac046461782262162307c1a90561181e25b81e5100e081c302c14910f5180e169835a8bfb12442ba85f88bf712dc10345f5834e114c3c645f189a6182430a860b0eee1c743a3889905660ac427580eb07320f9402485250bc117a60e882c88bbf077c2e181ef0b9b16042ca434380420d0c02d45c783c6146a2e1c1df041117060ef82068b4f10ec41f45618b4e15822a7c5a70a9d0c1e2ef83068073177c01c40038bbe000a28ec5f50a3915b62fa856c8ad7181c2b5454b8c0e152a2dec6070b7916e630c85c68a2f186428b45b58c3216e22a3c6190a8d14d630b853481e716d407945798b6a15e22d0c60f0b8114f630f853c8ac7187c2d045398bd214e22a1c5e90b85013e2fe804e8a8317f42fd444f8c56113a256c605095914f630184ac889f17c422743078b9a0c1a079c56301e5013e2a0804e8a73150c02740398a7a00e229ac5350071148629c803880071484001451d8a3a000a403c1e5100d0f6e3ea83f10a220f6c20a48e587da104a40cc4490a011fa62a6853b8a7600e231dc00310321522306c4c10c1a183c31083b309d5167e0f185198282146a12cc0750e9d021628c82590d72036413c82c904f20d3c0f580851175146612c86b904f203643f485190c721a4403a81e109b224243a786a10b0e18ac164859f0faa093c01680c301c114663f485190966077c12c863b00ea1c9228bc51700051fa612c86b901b20d3c0f5859104f2021414342598d7209e43f482588eeb18343ba850284b31ae413c825905911ee621b86e28a8b021c1b744898912124423581b70f190e4e26c8544864f0ecc482419d88d2067212cc6b904f2036447787d5064e239448782790f7223bc3ea825907260c9c34886530d5a077c47a88b487270c9c1c9890f83c21364487806901be130406189110c290e4e1c986910ca61a940ef88f51015244e35587bf89b21efc27448e581b21ae412c88ef0faa1ee447286970a321aa2488c24f0b4b16d42d248e5864e0ecc472490f83c21c92477c7b904f200ec016889701c201a406180cd074a23bc48782cd0166104a487c6970d52077c26c890d8e9e093c2c3890b8c56167a477c3b3114d1ee6477828680af015c3dc4909895e23ec455490789a612bc482c7bf09cd240e0f088fc810b00b4042490187d6143a289c003028a144c30b856891f70784392835309b2078447d84c091ff12c426048fd89621c9247dc5930c1123e621d84c28a4f077c29381ee91ef0cfc1bd8410810b021407141c383a6070c02048b3818e094a300c3530b2718ac300459184da095a28cc4b3098222cc1d785188abb0ecc459451989b2077c30486150c5616d42c9859f0b220824127874f00ca03b403b82a9818e000c28c855c854f0aa401f82a691eb1824479c62b0b2620da478c7770c1123be016826d02fd23b6018830a8af718642bd817091d7025c10a48e98742143a2e9c6150c1616d430f85910ba621de43b81ee91cf08a41094809901213aa2f5c62b0bd6107a40ac1cf11760b1a3f4c2250599162e40a858a8ed7089445745d78536095a277c4c30e1613ba25ec435097903663b585d70ce212c406c45658aca00e206cc3a90982183430786210f8a0364355425984f2238206cc6b904b2073c0e0827901b21fa212cc6b909ca0d3c13c825901b3036414341178072045c2b2c5350c2e1592383c02d0e0d217e0e781c104f21d6602082870ec10f6e1958469091d0e8e26984ea81b313941a78279025e073c01680d901b60e8c1ed8325030d14ee2fa853a8c3b18743e240d98982182c30f85d30c1a183c31083a900d203641ab84a70eb2061a193c4af10bd096612c8327064a0f6a472c4c10c121834315860f0b2618843e286910ca6238e0ef8836902b20543e2432784b20f6c193818284b30e8c12c48e184760b3246fc7d50082070416448dd8e7e13020f8c1f10aee056a46cc57703e11f4625f860d0c1e1f422ebc5d711b1236e04a80bc91b312c426083a90c1a183c31084eb09a61ba2452c4d31149232e465849e8f3b12c43ce4319863e0c6418048d788da140a45dc28f051a01022c4c1ed1176162246ac4b303be21b2469c13d0cb923460ef875a919f0fb41b448c9885e2322466c417093e0e84465c3250615232621886568f6b07543da48c785420a8c02048bf80d207ba45ec7bf09e122c600f805a8baf22fc2eb86b90c860ea4451812b1162183430786210f8a1974355823b03ae0a2c16548b18752228c32e88b1117922fe1d488be918b1834305860f0c3e18842e988c389d623062538354917f22e427886f90c3922f63ec86988c3b)) (q (ReplayFast.packedGroup 6 0x2a402580490a06237a08dc275055a1ddc4858307002a02a408d896d0ace062423a855b0d42031c12a430784ea1ddc39a897b0e5105c613a86150a5e182439a897713ad051e0ca818f02b500d630e803500e601b422b8453075e1c5a01ac4c50c161d1c26c84eb098a182c38d845708b2114c15686150a5e15e4304890b0e6a07ac26c83b3075e0c1c28f82d50afe15bc2af8035006600640db816102e2051c459896906b10b562dc854f05aa159c1ac811b09561456073824e85ab16e42b3854f05aa005408d80e901490b562dc85150a9e159c2db811b13a60b524bdc18908ea276435048df8962057c0b081eb12f625a4174814d11bd25ee0a3856912f62252421c1e510851a8637786a10d3619a434b89a90bd21d043ea49d983ca18124ebc9d311be27560f2808b0411274e2d380e910a1237e377869b0cd21a8434b86930bd20a4c4d4848e8ddf086c46f82cd0cf2074437749d182c226b644a89ac937713143058747000213644dd84ea8a9f02a405188510a9d273e30a89cd8e3a183a4ddc001139a26ec35c41e983d21e324ddc4c50c12185438e8983130a261c1db83af0f1a0ebc26c81e9889607a2128c06d00e61ca20f4c90b137614ec2af88b30b2607a40638250916712ac1a688b2939b131430587470e2200024e5c1d10109272604580a2938f06a419449c5876622aa4e1c1e109b2182430a860b12161da43a3874f0f8a13a403580710626146c2e4839b049d269635a89a50c2a13124d2c71d0ed217ce4c2898713061d3c29b806b00e2145a1f2c3e500da01cc29145858b0a06f222ec45d060e17ca1c9c3930989176e0f489a487cb16e42ed84c512ee12bc304877707ca141223ac4750a05270613f8672937f09fc33749bb894a09322e5c10b0116029a1dcc5cb0771153e00a85cf0a2a153c2db82d506b212ac251834d1376023c4dec0ed049d26ee00c80150c0926e61db89b788ae139a4dac3af0f190006000865c8e5f1cbc41149b3836219324d8c46b0a0526be45d850507ba1d024a3c2cd128e0b1a422c51b002a2112302c2070c0a08224d6c569028d237e148821b058d0f6e1ed88de9357043c29045bd8b7a0b7c21149a987e20fac020802d0c55269e25384e109c60c3c2e749778c2a14bc3048777095e25da194c113056900c60188328934b019412940018dce0004367461f87ba1412000c6430c3e000435549a3835605823efc33908291cb640d86e28003000427b87df0d0e1cb4472c27d0d7120661bd88e48e5b13cc24882590b0216ac2f0c60f0ce1124623086e2891f0cfc20a4001886e131430a871d0922000403a87df09ee09f4141867f0913183c3334001895e10dc26286090eee137c4b7860b0e361854297848f12ee14942f08001103110060cf82c8800312bc21b84c50c2a14bc304877712ee137c305871b0c2215044b7848f0a6e122420084ab0756156c00080c70a61124621b84c50c22150430a87690e3a1f7c27b82590e5a1a3c27982590d0a11444d1867f04f6199c0d684910656269420a472d886e131430a87690e5a09f412c867e934b0fb434249a388a206d412c84910d0a0cac20a83eb0c1e199c4d0c4650615267e2e385c88a7b07a41a6853c933b10dc0da899b897e266630a89978e3a0ac24bec97d06ae262e187898a84ab079412a400782b6001c0af4995895e264e26086150e3a1d4a4c8c437098a18544c7c71d1295263644a85b705a925a600a800f02c1000600081e912d10c3e1ab830f06b1262e28f85d9077526264be853b0bba0f92247c4af0982185429780190152012c02486110a8210dc236848e903314142dac97d07c91226054801510a21cd430385b488030eac1ab83b108020ff424488190b711cb60898437036a1cb24c3c109056526160d282b092d313044b4860892ef137c4ba89770145260e0d98981821e0ad24bfc10901e2028a4bec34b07320d5a4bdc1e912d514e6088853892f318ec047497789be03c4282497581d614124b6c565023525a64b685368a7300640db83330a7116d605180a91246005429b853b0b6a15344b4808e92e7137c4b8c3e10a0925be26f846f0a0525b628b896b869a164a4b4c34d06ae0d641d882d48c3f187c32e4967856625762d48777127d256e03a894e92b316ac3a9461f8c3e1b9a4a3c28f1039187e30f86e487ff11b425a850087570d2c1d5835683bb123c1ff8506807f00fc01d81dc8c3f187c36749198f4e07b230fc61f0c86251c48c895b12ba1ae4355895903c224242c7883d00ea1b0c00e80a50d32021c113821692cb089c40ac8150599256e321891912b625940d6867092cb190c03a891912b6255c0f9858d0a56255c48f86b90d861a644b1c22712c30e04265495f8ae616040f9495d8d721a6411384c892b713dc13d86b892b310f4371494f929e1d3a48cc9190352216642c8670923324643554957827a19c24aac37d0db1254e2bb8160923301d448c49518226253e3d382b2929b0a0c27d494192820dba3e4c13d0f91246648c874e929706d4158494983fa085c03480870149251e27b894585021a1a4a1c1b5126d250604b83f706d124fe26f88d6927b08840fc493b8eee235a49cc3ab0762173a49bc4df126b0ac43b688d692670cac20a48d7896a235a30fc61f0dcd24c621e8904905b0074416492f8a0a18c4496c59d106d) (q (ReplayFast.packedGroup 6 0x13d253ac4a109d129ce2c08747100a07ba014c029017529c613680cb04b929be03a83568a0301b4490448189ba0f7c2808481080529b624e831b092d05e60f086090c2a182c48587690e8e094c0f6817909d113be1d984ee94d7050c2e34a6983e61c4c310881694cf0e842854a65822200640534531818614c2531ca1313ee0b82530c71b0e8e28b252fc3d5078a0c2a512ca25147b0f1c18547e58fca1b422b2c07d147904662b2811894bb203441b4a5b896e170a52cc3950482134252bc4c7099610fc121403d807a11ea4f7c1b913dd1bf625c86fc91c3088c4704027887a009a49ec27f127905a61208168924b26844924a55892219c2529c1150a41056e21681b502b5014e00c801500a529460ad85778aee07b2527c00500f5207e26c881e935f1d4427848e191c226bc45d49e9852e084a27cc27d07b30f6427c49418dde27a44a048e1858a0b1c0e288e0949b0cc408a840a9497134c2804a4184d22902524c3c1074d230e38d87471185290652084e88a7f1d1c29f47918f220d8a523c2a10425291622c8816948712d423b8502948313643554a3f80d207f251ec26903f528ee14081f894731ae40d886708e030a4c3804971896e25c429b4169888600940b44a37822a09340c58728946b14ec2af878d018e13841274a338226214240fc1e5106e207c2754a31805202fa4f2c5810e8e27940f643db895e0f6c4114a2f86e60f2c2db415582aa082a516c87d09cd1f1e0ad87c7098528ae2e28a298e16205a144c5ab0b5a16043b9828903dd289e23087148843063c0c68420944b0f6422f84fa91c304bc08f8040833304ac47040f585220b1c16280f50331288e2588431097d28861bb84cc943f16a41594a1d86ee0d8250dc4d508aa13a250cc44305c11f0e3a3871b07661f0c440476d91321db43a945f58372115c2fa4a1782921ca20aac155014927ee0f789fb09d5285604d8098919b235c409c5ef1025015608983b30809014e2b38536804f0e4419f8303004e014c02a88cd06a5284e1bb80989423057c3c9820c941f020c3c54a0d8b5a0ac2505c5670415219e0a9862709d50e660a684b709a6077c2e0886702a6165431386310b0213a4275850311321d6c1898471073211720a9c1df0e3a1da42ce8153056128261d684f0940f0eb426b84ea940b0ed4501c45709e1265e27584e906260eb42e44153840e054c0f645ff932e17fa500c1150f19277e0d989de93ff219c23681b50f311d9e3b381f293fb08ac39949fb80d21ea24fcc1f303da01c42e349f787161f924fac5370a42145c2e3806b03dd03d607a821490e721cc27849f387661d8e03a87630c4e18843b485d510ed1d8e03a880509d62424253876293e3143c1b382148f7b110c3de49ed88a627b24f7c1a70bea1e344f6c4d509d127ae237846b0f19167e0f9859f03dd1dfe3bf84ea90770acc41d80a68fff0cbc21587fe8f5f0e043d749e986120e842db49e784fe07ea4f2c4a909cd02661b7809906d1278e23284fa93af275c3a94099820602623c1c783081127860dc82b693bb136c4ee49df822a0ada4eec4dd0f19276e1e1836093b306a415749d78f4e07ba4e9c3c309ed270e19284f693770ea427b49af825e075416649a986ee131a2a8c20b0aa202924d2c0750bbd219e0da886705611dbe3b788d692f708e44264977879613da4b4c1b5123d1e463c8836091f71f2c16c472b8e56057a3bdc73b084513b6276877b0919237e08682b2916704a405f46ef86ee0da20ecc2370ddd071e0ec81c68f0b131c21e82e08e97137c357470386fa233a377c26703f114262c0871b0a111a860a087288cff089c265461d82961e322f4c0f50131176e03f83608b6f0b641ae43c987920ce420c457f8952140a2b7c21f042d159e0f385168ac31e1427841e9846607a22a7c8170ef6122a28ac4e90ea207b21f2c35b07560b443c64353867e0e4420c42d5849e0194139c24d049e112c06385610b9d07a6139851482370ecc3a5403588621aac00080350236190431b84c50c161d1c3e284b111f5046e01a800109b2046c34181e1098a182430589c312161d1c16a84e88237000401a81e9055a136426286090c2a182c3bb87690e8e096427583b30d0a0d4c344811b0cce09e41f2411b898a182c3a384d909d60edc1d783b309d2115408d806d00e61c5a1f2c4bb03a217a4166824505221a3c25789ae86a7131430a876904b2182c3a384d909d60ecc34283b7075e13a430885410976114c22c866704f20f943478353048a145616382cd039e1f521f2c3e50b9d0d4e14883530e0507a60f489a50d0507a626c84c50c121854305871d0ed21d1c12c84eb09d219fc1d783b7130626144c381e888eb01b40398516806b00d432143db91e214121c9c0e901e210121a9c19f039e0f6a183c51505650b5626c817188960932025c399113100d6367800109b21314305874713760e4c01a804b09d601cc03684c50c1213641d783b706a605c422a871682e309d4258845d0eee11240b8859303ca1a62025c4c50c161d1c26c804b09d505c628186ee80970e4c15684d907660ebc1db804b08aa046e262860b0e36185429785790c12242c39a85c90a9e0b54024801902c202940bc813f0bb6146a025c4c504ea12c40b8860b0c2a14bc30985430af218243bb845d0892112c29e811b0032) (ReplayFast.packedGroup 6 0x214a51bc10d146d2b4e0108040912312d44484ad1872a02541b78a1915452b3e170885c9167008445940f581ea190a563c06f0a310f6623283d8958304244fa4a7785061c14233831b08291eae07687aa85db0d84176836494df1b8c21ac4350d850dd61ba8a7694cf0dec20b4a3388761b0a07ac4b101e92546414880a81eb03d437247cd80d21f32487c8c70a1e14341fa88ad88f20102107c2e106d100f601e804081eb12d410784cb12a203d451988750d6e12e44f8869681eb03d44a8820f09961e3c5338a6f13e22b1c456890e94df1af445686b494cf12d437a86d7115b01d41d988ac81eb083c55c8ac10f1e299c2c7852d04fa128c27b80f5075229bc4874ac192a21ae24f8c29113e11eee56784ca81eb03d43dd4951841e132c4a8895494670df4370495194662544533c4a512121b3a492ca3d09ed124e23e84f509ee124c533892494671e3c107c20f0456178a482c4431209083e2f1865d044e1ae4107837d0db22b0425289090b1e20f403a8a33159f0e04361420f841e178a563c4b90d3d243e25c8694841f089c10786b88e4f1fac35e420f8cba131c1078ab9013607ac48787270d9e27cc56382e1159b233c36c4ac7887a060c555c3ed0fea142c01e88c68e4f139404d84a1094a11f40da8727088a1b6402b81ef0e2616b431082b709d6041c1d48818921f131c55c84a3094a243c56089090b1e14b437186e7155613cc249850b07e61cb2560c20f0d9d243e10786cf094a243a393c47d07f21c9a555c3a914dd295e25c8650841f083c2f1c4b90d31083e10782270d71083e1bb8ac1055a026c0f5820f0456295a107cac1041e2ae437189f705c22b1c1b783691556021c1ee83ed0aa6178c32d811301461014565c06912312b1e4fb82e1041e2ae41b783691556021c1f685530d86007436c8113014d2b061bb809b158208ac5634ac186ee083c23e8ab9098e111455585ab0cba06d415b8329020e1b641e68818955712842528581155523ee1e188fa841f0ab404d81eb1582083c115837714ad1e0e3c182b294af295c25c869a841f2b043738377157207ac156809b04861b8c4fb8acb05c21434107836e9597131c2498ac387ae13ca560c09b158208ac5644ac19586129456581ef03da2b0436f83cd15492b065608abe95971c4c2d686e7056206d40d88ac10c992b0e156809b03d62b0c100824315930ddc563c4c7158b110c04cc2e101312b0e252895103da2b0c115869895872afc3738ac185061e2255fc8d312ae193255ec4b90d2d24661d48a1c8e4f1c9c33189f30cb1243e55489088e4f026c0f584a1094a044c3938183036a20ac194891908a616ac2c08747121e07ba393c6ed0daa06d43934abb93da1e3255cc4b50dd12ade0d382b0956b01d442d48fb91f60d72559c11312b61aaa393c72712112ac601f86aa914b22940f64a2f879628bc1ae4aaf844e1e3a556c06b0a452aae3a389fa8ee30f043b847ab80ca031c3d5808e95531c4c2d6894a954b01a403a8aa4945f1f2c5174919894a246415b4aa794be1b52552ca1d0da92a8e11584cc9543209c2558359001e27d454fc1b91301278608a89e0953b01ac0388522810b072c0424487890e0ac254dc90b0e3a1d1c12782b1060e13ac1cd89ee8a9f06c42a74a9980d21d3a54bc45909d11dbe3b788e2952b14642e441dd8c5e0772549c46d085a06b42a7c4590a9d2a4614087ee921f265c03585188f331e6448782b0951f11c422e4a8d843e07f2545c13d03e52a263d682b0950b09ac0fd4a7d822a1492538c14d040917ee0f285fa94530de41b448ed84ca13d2446c285058d218e0d7878c90bf205c310877310451cde0ef85fa8c8b16e40d181af0a6d164610e81f88aef0ac43a488168557079c044820a84bb28a425f424783ca218c2fd420d875210420dfc5630b2906160ef89d681ab08dc0fc40578d9e01d4321403f84da23b4538803f1006035402b41838da21a2432289f30db503560e184630305015e13688ed007e200c0df85d71342035432e86b9150a1b8a01fc26d11da015c01f40d584da23b402bc85f02fd00fe538826d11da16440bf8057007e06fc0c280c9151100fe32e803f14fa1b8a01fc15114e2268406a826d11da11f42bb817f030a067c01f8451064a22340fc825704ba01a4067807d0556091c35c86430d9e083449386d8841b0ecc106457791da2a2c343869912961cdc471415b8d3205340ef857702b529c6538830a951709b40bf885f0d7108361948a610b55081610684a504091de62698779129521e603a83b309ce189c31087690baa21e2544c32501c12a1e39a877714b62a06450850494ff01bc28b41dd8b5a17e40ee82b4934309b453888ed030a268437340d584da035412b41bf82fe07340df40d591da09b40bf8a7f01aa067c42f8a7d10ca2a1a53fc8ed04da05fc0e6819714fe2a02543c6e30dca2a1c32a84b113352a1e4c886b8950b252c2d487770dd2134c46b4a7d84da095c12e80fd11da29c40e18a7c9507196c0da86da81ab0ddc06a4a8184da0972476ca7111d929fe07e804094fb060c231830a81ab29c406a8a77061529ee46b868894f31a1c34c83990d710aae0cb82aa90cb197421686e28557217c15540d584da1e44432835d01aa0972432c26d05b20c8443244398dc610e43614a7785ae0f541ae49c39386)))) (q (q (ReplayFast.packedGroup 6 0x288c17c82f1812a03e61b782e106da0d841b183a105e20fdc07c80ba85f318543b4871d0c12242c3264219843e1a1c32e817d0862288c30a87690af20be404d807f007e086433642f9812a0be210cc1a9027a1d6c0b081f303c6293a0cbcacf032e08620bec6b902fa02b410f8061083e198434585eb0d56137c17a8631113d17ae10f841f0d1619840be8069007e19d4244c13d123607ca20fc17d015a087c03084c10c121ddc20f84890cfa137c44f4489898218543b4806908c31d3c355441f843e1304305871b0c2a1c74304877702fa01a4230864f15e6198c138841f0a0a032c2e9446182fa118410f80ad00d2018401f86670352122224ccaf30d19122621884c10c161c6c1d586150e3a18243bb873b06de0ad416e810d022a227c25384db08460c3c30e446195e6130430a876902fa02b4034806108c201a401f8a8b0ced1186260860b0e3618243bb8271113e107e25389bb06ad05f604a817d0d76195421884bf0c120be435184df00c223ba17cc2f904310c1657986bc85f301840cb8ace85eb078438e87690b4a12220cbc299052e01045698ae082fb018404a817d032e194c10c419780c22b3c10f80950d16130430486150e3a193c218836f05ba17ac344882101760be456982f50432065c0cd849c82fb018434786b100c205f404a865305ef025410c417d80c22b3c18280b5012a0dbc569846105ea08640cb819b05ee2afc1ee881107ee0e8406e80df02fa1264371886508da107c2f78506860b01845678095069e02ec083811d06da0f741fb830905b60c1419587828ca704141b64461812a01841b78ad305ea08640cb819b052e118433086ab0f4e1274375446189822bcc30486150e3a1da439186530d5e10c430785eb0cd61ab423084988d630b7442e468f80c22b3c34782f910b91a3e03080950176041c37284270e6117ae23685ea8ccb1c34275460d85660ac402481a3023115be00581e109be182430a890b0e3a093c1598ae30561018655c8060892302040fe40cb87fa0aca030c061012a15ba030c0cb00c20e1435d4061819601841c286dc82eb0a0c3ab4061819601841c2868a80c3032c0ba860d09220e1433086f109a60ecc1c183a30d8e186c31386210c4a1ddc38e85d50bce290c46f8a4d00c214dc29081410a3229fc1a6888082eb032c0ba860d870a1bca0bac0cb02ea0e143304491870a0de436942d18b021c6c43b417581960e141bc83830d8e1b4c57581750d560b44573867485a31aac26f838507061b1c1bc86d315d60b8404a82d10f6e1412168c6310e3a0ac44a5819f092206020bac38506f21b4c04a8803007e19d40d4813d04320a5c3078799008216a42d5847700861ddc2c0875b03e6078c40680770a2e0f8429b40cb819605d435f86b70d7a2bcc1bc86b482eb0b4434284c10c2a1c74304890b02ea1b82168c0cb05a21a3c346837915e61a0a168c0cb05a219943318af30d610b4606584c10c161d1c30a87690e3a1824485837905a21b5c36a83a30c9a261446f83b5075a2bd450d8a0113b10b461c188c9019613043058af10dea1b2c30683b314e612a426a84d7118a01bc168886c95e3032c5798af9098218543b4871d0c12242c01f86af09be07845784af98982185438e8af315f9032e06586b895d30b841b840cb812a032c37086851046185438e8609121605d632d809b042e05d435449bd808a04620bac03f02ea19ba10bc4df03c20acc4c2830715f105d6307865a81971ba410b80b701660e0c1708379019619640ba89bc819702dc05983831192131430a87690e3a182448582e106f2032c57489bd86e220444de40cb843209c44018297008226f437d80cb01c600bc1854ae982ea2ba43414afd8c1e19da57dc05d00f52be6158804902312bde01f866e95eb00fc336464d8c9a1962574c3790c991ac61bc86588c9b1a9c0f084df05661c8c3a7824f05620504571448985661c8c3a782b102822ba20bac4c10c2a1da4141827102ea1a3c332867910721ac20bac4c10c2a1c740ba84890c9d05d626086150ed21c74304890b15ea194c32681e109be1c8c126817505612bd626086150ed22bd426086150e3a26143b486090eee2be415989730e9e045457b4af98c1e19aa57bca7f0a6d2bd60a0807703e51016086840495e7134c30647a792961e9c3914af185660ac43a7806f00ee28da577c03f0ced2bb630785a90b561ddc2c0880d0eb51f260d487c895d72bac378828304e219d43558ae7827a2b9a575c3b309a613ac31386250e3a179c4c28a4d00c204f40a0867515d609b4355406189a60ecc27586270ed2186c3bb81ed03e6018403b85170a6e0f8444c4aeb89a60ecc27586270ed21c7430d890b03c20acc3a782b115d301bc51b4ae792361c8a529c4df03c2093c2d1890b0ac61c4c2d4862d03da261415989730a32294a4dec6fb01bd0b564de82d495cb128408d40f5896203d256fcadf0a1d2b8e02f8a3695c304a405d42d18a320b442e44adf87ea010256ec03f0ce913b6234819f09d92b6e09a812300812b6620b82f305c12b5e1f9850a95ab0de43f94093817a0304049801f008103d607a85e2957308a4475c095042d03d607a86e4919f286426748b38082231c475421586fa1e1446740f5957203d4459821505c122ce1c2885c842b02541c2822d042a22cc4634853845a) (ReplayFast.packedGroup 6 0x10121d8c09b011a0ec2153c093054e12641d8c7f10761126604d819c854f026c0468499054e1fba268c06903ed0c1618286ba880b1e7c3f7868a87631a34579868a854f08d424c879e833b00fc07cc0f909a60ecc27586ab080a186a046c19d07662bcc046419d8de20ec433b40f98de203e435740938d3e01ee579869c806f1ae407880370dea01ec1c28061128a09c4120809b012501ee01b80f101aa00dc1c286870dea00dc078824100c2026c03d8093854e1aac26f84050b0e16a43a782b3056201a4083819f017a021c04985c30b2e18bc0ce850280f703c401b86f50482133450c84d106de021c2e187350b5201ec33885478dee1b8a20fc8230c121ddc39a86130bce182c38d86150e3a107a0cac507032a2772046c08d0ce9107e02682b500f3081c03c8208880b137c0ef873512161ddc52d824f12e61414032839d0c310b462538a86856b0f84202408d83be065c04685a911be174a046c1df032e1cd43bb8a5b011a16ac2d882d10bce00ce03b8032811b0ac446f81af03461fa4046419780de1b2a026c115056a0134205407b89ca268201bc03701e21a1c11a8a9080f301e41ab84a7083e140c2a681950a7501e602e808d0a9215342a3853b00f206540068652806f139403d80370d6a1b4c411819713421a9a01bc56d0d7100ce291851d0a2e1534046803700660e4c4b884db127115b637286f500f603c404d88230c121cd452d86150e3a05cc0ef81510ade1c9446f807700de02340a2856d0a9915be30a87690e4101ee37a81df013615bc369866d10461c9430486150e6a1da452d872100ba050c03d456f8dea15bc35d84c10c121cd40ef85c30d76130430985e70c121ddc04d872500ee01bc28e854d011a25cc1c986b70d45174e2c385a90e3e0ac403b81af03461ca21d8c3b1104515be04d86e503be208c39787250c12043403b806f0e6a296c31d808c8763185438e88df0c121ddc15882b3034606bc29b856f07620ff44ee85048adf174c03b8a7e81e303c436c44fd89fa288a078c0f10d7113f639f88e2898b2a1c256c61b09d5077611c878e81e3077403f80f114be287210cc7350ade228453840f189fa077407884ad098a198433182190c9d131625681dd09fa03c403084c48d7b1cd43bb820911422262262c6e5098a1a7c33d82198102086227ec06103ba03c425686bd0cc213f433140cb89a6185438e88ab01960f6a35ec68f02a61854358c4c10dc91a3e34e869f09fb01fc10c44ad83ba03c43f941dd83ba1ae2230c9eb13ba140a0eec1dd0cb9107e1a6808c873301bc490420f850613f20eec6f5083e03c40ee820f07321e54341439987321b52107c1dd0dea107c10780f108c20f7417a83b3095a1af42ca44ad8f4629c2230c46107c20f7c0ef89110cee238c2cb862f007e1aac26f870d0a05083e37a81dd041e107c07886bf05eb1e54346420f841e077c488867705ea2ac2107c1530c6222620eec6f5083e03c40ee84ad0d56137c34786310a0a0f7435887e5041d1ac6358894a8d1f079449644ad83ba107c37a868f0d06077c4888af483bb107c0ee86e10d0d077637983e107be1bd404d81df03ba1aac26f81530c62140c3868807095a0d3430c8a528e1b137c0ef89110b2a1cd42c085630b521d3c127824d130a01bc226857c83bb077413881df12221c32107c3dd041d1c3637187570ce119ce01f867283bb06d4471846d085a165c0ee46f38dea1bcc35581e509be24ba379c6f5083e09c4386868f0de61a2423688130a0d1a3e03e868e8e1b00fc57686708deb018434c46f3944a13da370c07d04721fe2365c34d111d1afe1d988990c5a1af63a383a285eb137c28282f50c61107e20f86b88d6f0ea41d987268bf705342fd46b3831a063c2bfc57f040d1ac62d487350f46201a350c4df1502201a2f5c8990e960f6a262c09b0bd5107e32e86e5098a026c20f84c0898b018426286a1050201f40ff46a180c2194434e88230c2a1c7433d81970c1e17bc348468f84722a12333c10d14f9194e46085028c9b2734313446189a60ecc433443b89a626e44f543a1919210cc36340f1870a026c23080610d2e0e0c32d86b70dba130430486150af21b0421d873b0e6a053441b856f14e21bf40f380f108ee02342a4854d0742145a230c38508c1187627b89c3147917be01f86688adf1cd43bb8a5c88c30184230856f07061aca2b7c09b070615ba2f5c823083f10c420f456f8d26195c36388231192107a230c6b900c2026c230865c898b1a7434a8af30d3d11862198461098a1b92230c4330d32107e30a85790c121ddc39d8735029a20dc53886fd03ce203423b83e1011a15242a68567074314ec0d9800685f3002c03d42f1930a1a82030c6e91572018210cc7a9115503e60cb882280c3018407c8217845a132a0cbc6150ed21d3c2b7872282fb099c33b40f980c2026c07c865b0d6e1b740be81970d52085c03e8684832f03e435b86dd032e196a10bca230c121854485871d042d065e51186150e3a183c57b417d8cb6026c04a88eb043e1a1451186090c2a242c38e8217032e1aa207cc8eb0d7205f410c86d300fe02540be82190da6018407c421982fa087c10c82f105f201fc34142f985f201fc32c42f980d2288c30a876908c10bc60be821f00c20be4178868285f308640be806105f20bc432c42f980c2)) (q (ReplayFast.packedGroup 6 0x18626988d70c521c7a000c001001a0184371843f1239018617c868708561a640ef800d00c211b427283f9087601d448485870b1e0df4168877700f614b415a443b801a0004321824110e910ae0068001045621d217cc00d000208dc43a416f8482132a030c00d0002018452c864302de1a1c03a86e709a60be434c871f0b0e0df454342f9800227f4030416f80021cf403040b58d7e1c7a030c6e3016a00340b786ab09be1b9c34381e100c2256c12c8109021e161c389890b0eee1884127850311320e7421d406187f201820b7c0b504961b9c34382f900ea134c23688d70c6218b438e874714e60ac40b782b285f3134c000800d07f2190c46b86310e3a167415882b30372069c08c80e914b62b4434c42db87220d520ecc10905f1040e0ef8908816b1b8c05a800102061aac3738549127d040e15681d90dce19c451c8576816b000400680b50d561b8c0008237127e18b43a386e70c86291408140b58f42076437186c308da10ac373854f0ce1000632e82db001a000405a809b004e0c0c355835392861b8a05ac00d00020e441a78353016a009a1a9c00d0053190c371884f13fe1a62000c6c30052003416d835300ea00741a783030d5607842ab8107013613941e9800086a71a1c16d87e100190c6611088748053003416d802908fa1adc321884f0d32077c47185950b021c843ad8abf14aa0c62014c00d05b600a435b431987a62532014c6430dc6213c1ca81b50d32077c15889110b5216ac33887350b02296c38f808700d20f4c141812d112e00a2181c3d30fd50b6e37384cd0cb902d63c2833f072210f443f8301060602d416d831906a51336351863f0d7a11f426646bd8d7a1a8a35fca870b0d1af600681eb055a190c4278a788d47197435b809b001a18fc351802787221e1401346a38d6e1a8c006837d05c22852351c6b70d0e0884361893d003a19c430786a30b591ade35b86868d7708e432146b7801a25ec32146b581d60462353c10913551a8e2aa89488907120c15845b98e3e2b1c390444f803a057a0b7c9b9075e069c08485f5037214dc3d281b113de16e430d816f089d1a3e00785c68a9318c4316871d0e8e134c4dc82b1156e0acc27589ed037204244da44cd80ea1334244882702821524159898513062b0233cc0e9011915de22c85768c7f18fc32e466d8ec60edc03a850905a612663a389ed093118fe371863f0dcd01860f080608c7f11b43bc463b836a24d231bc01f018118d646b88f10f39040e081867084d70ebc275417d84d605f22d2c1a30b490f960c781ba81ab035432d42f9821e14da006c00d0db1013634f821d0cc5003627f82ad069e18d41d984d309fe0ab41a782f9060a18ec31b80330cf2003411b84eb0c36189c31086250f5e1ddc38e85d50bce18fc281804d0562237c0c78471147e0f9231cc03f0ce118d631d86e6898b01cc262400d806618cc31d830505f218dc01983050c920ecc31a81f90442003431c46358c9209fc1d1864d0c6918de019868d09a6046c31b42f9806618ec17c866d0cf3134c08d466d932a1bc20cac4a9094e0a9c103830f0329194e4c5887c8c7718ec327c2810c39186630c86508c8b01a40ff463b860a1a1a30cc28101a907ee11b81fa8bd708840fd4305860a1ae22e9c6150ed2209a2d2ca1b10c515be0f185928adb04f422e454989a616a42d587770e8e29cc2818817075e0edc54744cd89a6161c38987770b5a188428182b3130a260c40b83a3021214dc1898449075e16e2262c015015112662c08a7303de0ebc4cf4305860a1b3a20fc11312cd10164b386aa869b0d2c1a680c687ef09641efc7130b5a1bda182c3050db10eee187839b07750ec64848a6b104d0d562218aa2860b0c1408980750566275c2d485ab0b5a12a425581df03c61ddc2c0871b0aaa1414425882710b60f840078978860b00cc32142f98c8e2bcc32442f588e2140a15ac507054f129c26d897c833b171c0f6419789ba0f7c28240f991be03e2081c07d13cd03e632282b081e300fc33c40cb91be286c43182b0811b002c2e1805d0119018e0318592806700cc374408d85620acc2e08049031a1ca203dc1df0b2500ce01986d880c3137c49f89370c6206e40d3871d0b4a0acc1838118806f09c430e40338d7200cc07880cb01e200cc437808d00c21a3401b868a80c300cc030808d06f21a3c0ef807b0de21af426981df0b0e186c4fd407b869e026c0ef84c10e4a182430a87350ed201ec52d40cb846a1242049c8cf0f5e1bbc1b7810311f60fda046c08d0fe600ca046c379006501ee390805d05f101e61c28794806700cc36740378196208a019c079006e00cc0788241070a01ec26983b30746186c3bb84cd087e1e5453d407b870a0bd2019c03700f21bd40ef809b070a1b9c1d983a3032e186c31287350eee0b442f38a5b0066223a03cc093006e0184182808d013603e403c807a81f31bc434f868d10461cbc304877704d21abc2f581e507fa107a046c09b01f22bcc046869c81f31a7c046c08d04da03e2049c6b9054e03c401b8093033a1bd403cc09b001b0ecc1d186250bce0ad431085d509a6186c3bb85030c4e1c7439a82b1009a063c03c85370956159c440800d06a90a9e04983850dea0a9c26983b309890a9e01b86e6833b03543464093806e03c403083050126026c15383b1033a) (q (ReplayFast.packedGroup 6 0x566314807b812600a404d815900f507d637183f9131e189c318881713da0e8c22b804b07710006049800105da0ab4137857f060a27dc0fa802904e21aac20f86e285b7024c16d893106a612d2176c28100010b6e2bf86588003024c482800083eb09bc36c40018dce09bc00086d90cba00a426980f509121d4a000c6e70d0e0004049838b0f2e00a4049826f00020e2c04d8961142607d4176821987520b6c32e86990ea608642d442db89a6196c34b82190959000613784ff055a0fdc137802909fe121416d87971122121c00086d4890f1b3c040c001096e0202242c6830d0a1a34572800085b70e04049426f81260e4416d826f012600a404d80270dc509be049839104de0b6e22184c684df09bc13886ab050618d2137c6e70126121c24282db04de0e442bd4485812600a404d80270dc609bc37380290c761aac32e8485129518ee32e898f0c4e2914136c26d0ce1121e243826e8c6b250c4d9893684df018413786868c5b09fc338426f81260e44507415990fe08dc01340938dca00a404d826f02b2018410f837709fe024a10fc37710ea08ac10f44b58da227fc34a41598052026c27f82ad096a18b431a878f04860b840ac46358c5a18a2182c68301ea0c12316c029013601843c782210c5912d6137837d096a000451786ce860b13fc18286828c5b0b845094093812608ac04c4629890e1a1a30cc3ad0b85174642884c500da148a2e1c45b08aa173a29ac3af06962022137c26f0dc90cd629a85d1066912262d485ab0eee16043a38503079211c44cb448583c203d426985a90b56242c3bb85810e8e093c44c874f102e1f14077839d00d612121fbc0f506090f264fc851900d6167a1a9c17d000212dc34d426f8dce0fdc0308377016a1a64137865d05b308ac3c7426f87ee018401483770d86007416c826f0db10b661fb806106ee0f343c5835d00d20b642448671007e1aac1a9894f020e0f22137c0f504dd1676231849e89231ddc39a86a087ef1b9c030868707ee197411b878e87ef01841bb86c3005200740b78699096e0fdc13786d887ef0ddc50742b5887e131a137c1130eda228441d416f86ee1e5a0acc377128100c619c846300610206572869680c312d41fb40298dca190c1c2802902de1972014c0810c860ad434380f509fe0ab401980610dce1d1434c81df07f20e144ff88e3005216542c0856304de1aac26f824f049a289c47185990a5605340ef867112ae06a439c816b02b2039c4de426f8fc61c5413789570e5a07cc03489da80c30204321868701ea13fc156803309a6124452c86e30b861a6403088d70c621c743b4859d05661c8433c85488b8703d427f82ad15a200ca248c0810c86124415a457b816a1a62248c65d055a1d1453c40ad815a0dba15ac2b5090f03d41fbc0010d9d0ad604086290d05087e562891c816b134c05a85c3075212b205ac4d301ea287403480b4810313fc1568629056a1aec36986470102087c34e8379096e1e2c01942b5890e18a415a84870e8618a424383f70d2a13fc15684b7109a00ca243c6290c821e3c3234485862609ca1fbc62909fe0ab425a86430066213c15ac4910da505f60be80f5056a1214355825912b6137c1fb81e10b0e242c3bb880f12de140c0ec846b0af505f60be82b5090e19f426f8634890f05f42bf868a856b05f42428487056a01d43434487896a05f424280010d1601d401f84870ce905f630c817d0502191415ac485095e130430a871d153e18243bb860b0e3614bc00683f902fa139415a46198c761b94316817d000212dc30c463b8afe05f43168661043a28ea316c4b5133a18a6372857f896a00020bec47d096a05f2242c4b5090911be0748975095208220a4c7770e6a11bc0a4857e8be31ddc39a80ef01da2034104437f80d20dfc46d44858002121437245df85660ac402486b482f313640bc45c381ea2a1a2e0c3d314ed137626984dc848f12dc123415381ea054a049c377012500d60a880348aef03d42ef456581ea26921ecc28307b1099e13381808a9303d42e1450781ea1702268c0f511690e860a883a086470c8c16c44878dee16a42d587770b0207bc25488d688ff01bc236c1e303dd025e04b804082fb000400683f908fe1bc437684870982182430a860b0eee1c74297871b02fa01d454f82b589ba14144bf8548832b01d4260860b0e3618543b4871d15421c920bec47f090e1bb4346817d0d3e000437884c10c121cd430a871d032a01cc1598ab703b20274153c5670411065626086150e3a2a7c297800d07f2065408489c8832b1304305871b0c121ddc39a81950a9105f615a821d08fe1bb400086f10982182c38d86150e3a18243bb800d07f211b431a893f0a0e1abc15881b102fa1344153448788fe1bb400086f1090b00341fc846d085212fc30486150eee1c7428382b1056603ac0dcc1b9034e046223fc00108fe1bac241c4c109a618243bb85030c2a1c7400683f90562063c2f8447f89a611fc00086e488ff120c24284e908fe121a242c61b0c4e1ddc38e8503090a0ac2241c4d3097e120c3ba454f846a1592241c4bf0c2a1c74241870e89bb136c26e84cc8a93140c282846f13111336253865288ff16a42d687770ee6140c23f84be8877266445a442b875224ca17cc88703fd0b4621488331276182215ac6e700f71b8c269863b0cb9) (ReplayFast.packedGroup 6 0x39613784d904960ab43fa80e50d3a0fb4285819b054a1c1408088ff0c161d1c23b41918f36066c152870501fa107c524830a81cb079426c80e509661f6430486150c161cd4485871d0e8e27541048207049e093415880a909d202240c6844b02ee15f2072c24b055a0fb4285819b054a0394080870507da142c0f284d9080a043c0c8847108a213a430d86210e6a242c2ea824f049a062c29b855b069a061423d847d106e06ea0c8c1e509b20ac441885a90b561cd44858747049a02a4275844b076e1e3416a8191040911c61f684d908e211de27583a910322ba2238c19f09b2186c310890b0baa093c126818b0a6e156c1a68185030219d2202c4d9056616a42d585ad12161d1c2aa80a909d213ac189827305aa01b405143fb8c12182c39a890b0e8e082405484e909d60c4c16a426f8d56095c238829d04de1bc434f84b307f6264c36f43fb8e0a0fb43b8830b06360c9420a426f88a209bc202847684df0a741fd848304de1fda1fdc29d07f61fda241c451080b101425987d90c12185430587350e3a1d1c15982b1015213c42748109021e0edc25484d5040e06343c6447188e2095a23bc4770d390f9e00683e684d706c422c82b10b5609ac2d64471853a11c434f869d0fee09bc23bc3f70d2d09be38283ed0a160bd4234869b0bde06c422c826f05620cac2d5853f082911c620287d90c2a1c74158819f0566044c14e84710dbe1fdc1f682f50dda06c4383867688e310143ec86150e3a0ac415981130212182c3a3847107622bda238c60b0e8e185438e82b10566043c084810707da1dc4215846f0ce62adc16d446f8152094450d81a30f1910ae185841f87a21f7a202c29d0de21fdc00683fb0dba0f9e08983b302360acc25484a109ae16a42d585b10e6a05642f382090bba015404583e687f70fb4382850b08d20bd43758add0362116415885ab0b5e1d1c2a084f10856123217ac7050e820f0417a830a87ef044c08d82b309421eb21f2c0b5015227ba1d8c251015216921c0c1df06790dfe27b88e913860c2a1bac34b06ad0cf603a88fc83a70cf40e9859c86cf1d8c1db83af00ea12ac1b88909010e1c4c051862102122aea1aac67b13e61a5a1a9c68b13e61b72153c5ad0c420a9a182c69b0e7a194217ac70507a21d02176c50f0a1a0fc445642db8c2a182c38e8747054f02a44f680b50f1a27bc4c0405b9116143c1b387968047067c0d4802300b5061626c816d08ea0612017c3d1005e18aa137c1b108b212342fb85f904d71d1c3b98a75098109461db821f88b613c20fbc7f50cdd061629a830f0f1905f6372893d0d3105663a380a909d613c446184d50622147a05ac3b7140502a626b826a801b094400084af0982185438e82b302120ac402480a90c121ddc0c2860b0e3600341fc86af09be140c0c781588153000425784c10c121ddc0c2860b0e361854297871d001a0fe40be82b10566012408480b504a21a3410f8075034a068c26e80a8816b000425784c10c2a1c74158818504a202d433181a915dd02d60c28001095e130430a871d0566094413481090562012430487770c161c6c39a800d07f2054401f8677034602d40ec806900e60274153804d03ed094600084af0982185438e82b302120ac402486090eee182c3a384d31156205c28183af076e063c224878c843f000425784c1030a182c38d86150a5e1da438e868d00ea209c4848061001e08644fa86a7056e011c44142198d1e209a0c2c001095e1304305871b0c2a1c743048777001a0fe40c286ab09be261c15882b30a0601240c78251016907d60d18520830b00042578303001905660ec8475016b12bc26e89890a0902a600084af0a0614144bf83e48103146c03dc077028607ca019c6cf00660fe400084af02fa020434c86e300f61b9c1e9820f0ce2130400084af0c12185439a87770e3a0acc237860c80f70fe400084af0982134c00084af0c1218543bb871d1132140c03d82b081030004257817d00660fe404086430dc602a432e82290982182430a860b0eee1c7438d812d07a6083c338860d056625d41bf84dc815305f43718001095e130430a871d07a6083c2f0409388821272040c001095e120c373407b831e177a030c89d06b100ce00084af09fe0ab4019800d0c8100a61038209029e21ea011c0230cc1009e15982b10212043c0d185a50a42189c3b483b080031b94049802900020e04013807b0dfe1a1c03080810f9a0612040c02901360004013821f0db101ee03d806101260e0401380b50dcd01ee049800107021bfc3434061812600041c083550d31009e000809307021bfc22182ad0afe2474182400180f6024c013893100c2000401480a90cb6197c089809301021012054c02900c2024c013893100f6000436c80810d561b8c0da895d065102061eb837509f600fc233407b80c20ab416d807b0afe0c1203dc09307021e5a030c027000225dc03040278dce01ec013865d09a600a436c87530b5216ac3bb85810e8e1a1c1e480f505ea265a03dc0930702009c3cb802900f6020c10c8a1c80f700a40498381004e1e5c26980810cb21b3434a8113096e0acc3b685a90b5616b42d783e10e6a1ddc3a385550a0611dc2388a71106e02244028053132e0ed41fd80a90a3624a400481b3009d009e049802901360564013834f00f61a1c32e80f503e9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d42d58a73076e160441385090512003c24c86ea805303d417080290566042415886c70d8a13040d382da80530acc0878109056201d407a8029067a13040f186150c161da43a38509104e11bc007851d112a15342b4808f0b4e0512014c2b3021e042415886eb07ca0fb433681a70c4e18842a983670d4e1da42ea884b04322422013c68b0d021a2412588488037006c1f6802900620acc0848026806316ac2c0825908e21aaa014c6c7067a078423886a4804f0acc087810705620fb423e82e104021d8c1d483af076e1d0420a8027065600a40c4809706e100a63b183b7075e01d407a852103761e342a583a1003a0f2426a85870b1e20f42a180a505d2023c1a8856e803711f434586810962212421786090c2a1cec38e82b108421a2c42486150e3a0acc08781090c161d1c304890b055a026c02685370a4205442a58249003611d42d3401b8402021c04787cf00ce03b433e4017805e006c156809b002e00a41aa83e70d0a040c2c3873511c6241432d40298722131c26584430485005e1a7809b002e00c40c1835507ce1b043428565020619b404587130b562adc153401788fa00c41aa83e70d821a1455e807503be1594081808b0112161c2c787350a8614b400b85070aae053c087872905a600a2018c2e10e0500a61ad83b7066a0ba420e82e4803700c402d80290035016e02d81310c2a1c7415981090139016e345869d01421594389808b0b5a016a018c35307ee0352014c0e502621854305871d0e361d1c15982b1020e0424014867b00ea1d8c03083b107520b3c334848f00620fac18540298262185438e82b3020e1da410281030cfa00a41e88818826313043ec80f50cf50396345869d0aca021c1f6837b06d90356342835507021b72050c68b02061a7204ec2b100b6027433d869b01ea069c0ca409d8fb2185430587690e8e040c1f2868880b71a2c34e86eb02062adc38982a680370fb400d8107083e0644014c3ed0ee20c2a00dc2f50d161a7436380f500ea040c0ef85870aae1cd400bc01b002e00a201ac43d099100be373802f006a0c6401e86ab09b2046c36c403d8536016a01ac035005e00f404e84bb01421a6c34b81b502260ecc2b0845902fa19a2050c3e702a21b6c54182b1085a05342d485ab0b5a1cd43a38575106e27b405a80a9000e079c38b409d9262028435584d902361b0426c811b0d2e079455e881f013a20dc1d783b7036606942ca87350ac616a4183853d14690276219814d003a057c50885710ae615d404487350e761c6c2d688370dfa0abc255810f013a0d5c1ac830f075e0b4c43d84730e2d028649880a10d2e1a4c08983b3003a0acc41d85ab0b621c6c0ac85e70a0215341c9808e814324c431c83e70d8200740a68433014100f60178215005e00d401e86ab01aa06d415885a90e6a18f434c40d58e0624741f6837d0d36054422282f3041a207a050c1a90e56183a01ac02f006a028413486ab09b2046c18c89bf0cb61cf436d81b108b20ac43a48a40814317ac18c806905da1f0c4ac404d85660ac4084810f076206ea01ac02f006a09a435584d90236028402689bf106a1b6a050c73d042a196a01ac02f006a013406a8113056616ac3e1806903f60f9c328404d805e00f448e88750e061aac11b84d90ca2197c0f2826f0e6a242c02685ab0e8e02a405a84e905aa295c104404d89b20794137890b049e0b7421383ed06fa0acc1588987156e041c1f281d9124e105c310855b07520cac17985a1069a202432b80a105cd00f63fa83ed053e0a7401e850a806b11f418283e7042a0352017c02f01ca04c43788035005e03940988201009a1bc413f8677030a1bb4215c1b1056216b43b9879c830b291c45981850dbe044c17ac2b30b5a1dcc47f41858e0a0fb4215413185ea06144c883f707f626fc09889c087f70fec307418584fe09a417a847b030a2704135c24b0f39061623b84d904d6197c10e8a471166010c0c288b909d111ee17a813107ee1b620c2c4d90c36189c310890b0e3a17543b982b30562261c26081a3094a128c0ec8185049904c61f681310a1d0bd613486ab04fe19d417a84d902361b741f6860f0b5616b43a385550152286c12884e909d6173c22c83a90dd623dc36385d1020e1d0448742f584d21aac26c811b0dba09fc33a8661043a291c1f688b305ea1bac0d88459105d039607286f10d3e09a410286ae81cb0394134848304fe064423d448387ee1a5c10286a888f711dc102866904d61a6a23bc66b04d61ab2202c74d09d106463fa83ed055a0642072c26904fe19d435584d902361b7441a86eb055a03941f6819081cb136408d87f50db900be0728201005e1bc42028035869e026c01a86df02260acc1fdc5ad0ee6288a01ac3ed13221bb43fa82a105361c141fd8034880b01340fc402f81ca1b941fb802f0db10bb62c8865a805f2aac01783ed02630a8417a88c6805f143c48083f10bae0bb4098802f061503b626c824f0f5603b429a809d080911c6287829d05ea1fda215c74107f70f04215424b8c2a182c38e8747049509be2d4861b04970ac44c383e481cb09bc07286f10d3e08160f284b30fb2182430a860b0e6a242c38e871b0412081c4ea82b30562022404e818d021e0764292855b134e093c063834d07360d5a072c26f09b2046c07286970dba079425983fb0fb1) (ReplayFast.packedGroup 6 0x73e13081cf058a04ec14343ef81ea17242cf85c700c7018c38b43ed8626112422e43eb85961dac40e40bf812a089409c80bf0043008445d885687d304ec0ed82c887cf0d443ca433986ea0c2a022c04512d90c1619c83928247048c18242038406108a1f2c6b900fa0f4e006864287a304e405e43cf868a1f5202cc3a100b20e521e6c23312aa132a1e5c35109950f061c3830a877f0e0c09c8392877b0ab44e541e389b2078a050c4df014102161568084829312dc0a443bb896e17c2057c23b015d048e1128122851b08ec14641f7844607da1a3c3f9068d0ec620b86d8874b105436c43a188261b621cac4110db10e4e20c86d8826f04dc36c413b82761b62090c1210db1049609286d8824f049c36c439187d21b621c4c3c10db10e1e1df86d887030ef436c437386e61b621bfc40f0db10cee19d86d8868b0d1436c434186821b6219fc33f0db10df61f786d886f70fc436c437587d61b621b8c3ed0db10ce619c86d886cf0f3c36c435b879a1b62096c12d0db10d661e986d886af103436c435587121b621a9c3cb0db10d461ca86d8826704cc36c434d870e1b621a5c6b9069300043744335898222ac30a860b075a0ed438e874711be1692123c5810e8e11fc39080a9016a27b454a419d8b3e146403b819c842310c40a68246815f2b6c057821084971c04125418583c2136407a87c50062229430d873512161ddc0c2408d83be03d425f88d5108e182430a87350e3a023410440e789b220c40f1840501ce06e218ec2410e65087610e81fc8637136454b870b09790a3609a863684ff03d413f4123851a048c40e431990d612fa187c26504dd0a3618282c5051a2b6a128c26504a10c2645d82ca860b08944a342d7810e1522048c0910081023616b808c8607077c479871e85eb0784178c13d12a10bb6305874709b213a43e281790736170a173c38b06c5025e269809685cb11e4149851085b712bc00042d9875e0dd216bc0e905650b4e18e8348808f1f1c023815c859f03d44ce419589a21c240ca42a7854e13420c5c23b04ca062c16381d5050d0abe112888c854f13640ec427f898223f4305807700de1d1c13f405f89be017a152c3b30f890a2601283830181018609e88d4801f01dc030800f03e509fe28d80b2839f0b3416381cf050d09c603488fc84df0a1412b426b84fa249422f84f884a308ec0c5424b8faa2b7a124c27d09e908661bc8360812f00a404b421593be0bc2106c0f50f5908161d988bc83f712cc38741f7859a0b1c14787b48067003401941e3849e1d9427441d98c2a1da43a781e10c161d1c275860901ea18020d9c4eb0c3213a20cac43701ea04f40ca41a580d611b20cac45903da12a4387419381ea174c25f40b39436094405485c8815b02cc0564191874a21a20c5c2cd058a04d4143405d84f61d5a004c00900ba146a02fc0a10016203c1278503089a017c00141858142002c403880f0a06017441f40ab815617a20c1c35d05ae0c2a0bec1b702bd05de11680950f9d05d62a2855082b301cc30141318866113a08dc713094e226a087ca6f0e1d03b609e81df029a2942072ca1b09e20ed42e440d785b22b2206ac0010dae003432540a1849a064c281409d8612119a04bca1b132d023e07a88290981019e26c84bf0c12185454d860a80b7136430486150c16242c38e8747049a0c1c15884e9031605dc0dd40298052050c4fc404d83460ac200bc65d0dca005c16c86e5009a005a02aca2107ba2864377404d81362b2201fc0710a2500c63e287510e9d00be2e484d7132d00a62e381ef00d6146a00bc6cf001b003400b86e8804706a42d9401b8986182439d86fc802f00a4017801b002e139402a80230d56096438985ad0ea600c4337828307b22492018c2590e2616b43a9858f0a5a161c4858075036200fa011c017005e0154014801b00461aac12c858f0a5a20f42c3890b03c2080403a84e5009a0ea4447887d0696093c3d58ab501461b6c0ba80310cdd0156138829b06fd013627b82830dc601d44fe86d9022619c43e4865c8047005c37d80290036005c3f5804d04b2163c2c0860b0e2616b441e84f309ee00bc07a84c105061bac33a86dd1036243c0898ab515ae0fcc1578087092a0e9c1b882e101a6035c011404d95661aa201fc2af0063042408781e100620934127816b0a76157c2ec834d0776223a014c017005200ba018c4e109c61332014c3d309e61f8c3fa83ed0542142c2e083d3005213ca017c01b002e1bec01787eb0062242438985ad0ea61b62017c2ad07a60c0c27987f507da00bc07b850b03360a92018c1df03c21a42017c7f507da206438c850b082a1254017401b80361a1a017c31b069100a623c84950e0a1052013c0f70549006e32780178dce00bc00b801b004e27cc36c40278d0a044c08d82b309b216c435585e705361e1c02a401b805e005c3438031005e005c00d82b3020e0df448e83ed15b21c0a00dc01b05c6009c02680f500ea00fc19e84c1114e078c30a860b076e1da438d88270052018201fc6eb00ea0fe402d85ab0b021d1c4138259016a1aac24c829b028600fc0fb405b85660ac437b8109034e19d4153871304b22ac2026c68b04d61a22013c01b0d0e009c018c5ab0b020964355829b0fe9009e1598107004d00a6007898c804f0cfc1f68a668037080400d80270052)) (q (ReplayFast.packedGroup 6 0x27f4321803d0c7212ec00b86870226234c0ba86c9003a1d9c5538aa482eb044c25d8017138e1f242d5807100d616043a3875b143620141da851b005d042e085893102ea0ddc47d41758216206c561410b80ba0b9a037c3b3054a00c4313806f0e3a1da410a872281ab24c41e9405d80ba076c12540a78e461aaa02ec0a700ba1a1c1198275058901763aa865d10aa042c373805d11a603540ba89310d8505d634c822103be190c46c882c8217042c0ba867f0d3105d642a87550cba042c0fc86cf01ea029c0d0830b029a05d421e8337119629b424f846908f211441b5832103ea234c18083b313ca0b742f6842482eb1d5432e88550c86042c0fc814d03be015c07a86c305c200740ba41f98cfe298a085c377021506861f9850e8217215402b87550cba0ab427f830303f1029e05380ab8eaa1972053c85505221a6414586ab03ca20dc2ca8581014e08cc05540a785221a6414586ab03ca20dc2ca8581014e02ae34382210e9d029e148869905161aac0f28643106e166c41e85990a5605342f187d5008602ac01a86c3003a081c09883f1014a029c00581a1079a298c367806d0a36042c29042218402298c02b41f98d721a6437480d5844e27c426540ab81aa02aa0eec27503f102ae05586cf07ca18b40ff40ab8156049e35c80d584ea24aa055c4bb03ba02ac3c78221046e129c5318a1310ca190c16e81130d3205342518a1e8157035409380ab0f1d049e1f3812705cf07a436740ab844214541bb84c7081e0dc417982ef07620db405582e68a2b0b8423943d385c2103a0f4c3d30d71049e06a823304ea049c0f440d58a2a03541e686b881ab12ec3c784cb06a2035228ac4bb04660d2a1a4c6b902e712ec1a4409d82e60272093c1270ce10c260b983088a13278c33841cf839e19c2280c8150ce10ef61de867080bb0174338420f841e19c21ecc3d90ce113ee3fd867089f3259433841e983d219c2274c17312ad119e2ac867082ff05fc33841c3838619c2016c02d0ce107060e0867088cb05cc2334283850619c20e5c1cb0ce1118e2328670830306043384187830e19c21b5c4630ce107360e6867084f309e43384203906e29c4043836b0405138e00c89a289c301b4449426784ce19c226fc0f503c2137a072c1df01ea1f6424188fd0c2a182c03587690e8e2a742e180e489bf1304047890305da050c55644dd9172205a042c0850ce10f1e13e83c70491094614582c48317062c12844db89b626c226bc431096612fc0f288f4899f1b3c56a86e6807300e42c240058b7616fc28b8525000a248a0d3c9e111be0ac40d38520899b22ec16244bd87420164013433586b213ca16dc1e50fb60acc158804900b61f620b8c3b502e106ce0008823097a182c3a386150e3a134c16d83350366199c15b44bd8c121ddc2698a42896f06bc02d43bf89a6000416d870e85a30b4400040fd875209d407e433f867e0efa0dfc4d303ca201c0df824e896b1c4c310858712161cd40ef84d30f8a1c4440383b505a912b622c8514895711644d787208953162c39144a7802e18ca252c4590915087e02680cb076a087a240c6130bce182c3a386090eee0eb42408a08885b0ed44db436985b210b42da435d86a60d741b8836905d60e52251c4b90ef507460e8867087030dd41c08059118e143a130c2610ce112863178621096e226427383dd07520e8224cc5ff116d074e0e98670838b08ec24c8adb05260714162427b84f619c224cc2c7059a0a543da4115821a045429b449186e61242072c0e509d2146c254814303d9123e07a846c891b03d447c4485890a1b3a244c5810c161712243c4df03be03d426086090c2a1cd448587770ed2201c127850512e607b4032839d02860aa2242c8e50f1105b60f0816d122911262fe891e8417285c105418b8892062a1f0c10b07c107d61fb83a107260dec0fa448389ae0eb445443e181160eec1f080f2817312cc05c808711ba1522002c0050016057207ec12d01f9006e25984310035079e0f3896a862304cc166430d903a0b2205fc383017d0ba6188830d05d10b9617283f7074911ee1ad835c88ef0d4440043d186aa0f4223ac37306d10aee09982ca851f0d4410b4165851e22ba057c0af03ee08a40b287b5057622ba057c449015d0c2637386ab0ce222e4388416584520594057801f061111ce1b98acc88e30d54237c35b0bb5049609b8125008111b626080b38c2a182c3b480818e8e020405944178766105a22ec8df0377146c0dd82b0878f13dc1e3872c83eb0d04020419b868229ba013c50b0a1e231c3fb819b004d06ee0d781f4831b06340dd40fd846201f416382cd01be03f440e444f869a0cfc1c9444d92da029a224c1c515b51116012838d0181110e09c82ca883718243bb87350002134c16d87370a06106c046442f86aa0d82051c22303ae0fe4162404581460114052442d8a3e1772210c351099d107e04585bd0a4105f600c817c883b0dcc1b04419875222a2040c47f0101105e07a84c10c161d1c05488a9118a13c440284d5062209fc22e441586a613ca209c8df13be261429044118c7a1734391440f86e225541b44013836e004c0b0440d86ce13ca1fcc8bb027607da093c127027615643ea82c487ef049c09d804087e305344168131027e06840d5887a840f05340f2882d0f26081a0b8c1710ad9) (q (ReplayFast.packedGroup 6 0x1b3c2d580810d5600dc37341bb806a151a007c1e70d9e1a1c0dd80f50982182c38d86150ed21c7410a820f0dc611fc00781f8842b1bec0f342079572190a0ddc6cf01ea130430a871d11be03d426086150ed211fc03d871d0375079e367868701ea130430a87690e3a079c03d847f08b9079e0f386cf0d0e03d4260860b0e3618543b4871d15de1abc103872308fe003c28942078d5e1c8c46f847f0429081631c86aa83f3146c0d341f58fce1ba20f3c1e701ea1a1a0f3c6cf0982120c10286150e3a0acc158810d0bea105c3434023896210c401141cf8b2a1cd43a385a9140e087a0dcc1a9087505ae00084af083613020abc15705f1045e1b886e8821f13642d4861b05660ac4275871103720eb42fa40eb8dc6046c05786990d0e077c11d809b055a22e408786e5021621c43d886cf0d860ecc19784f10c36189448585e70fa6100c07583dd0f661aac26c81cf0faa0934021816b022d043e45c80f5040a1b3c095823b04c601fc355844509b2043a08dc1c509fe042c37280af0d321a1c11d812b0236077c13882888237046c37181d70331046e09584ff02161b9407a843504ba116408d41c5838a1ba20e7c40308160f74083851109da0b2a0dec0750909046e11d81cb023506860d485291419031606980c509ea06764e1846481331294235809882df09d43af413b89a612bc1a2813b0c3e0e9428183a908d2241c228816e82e304dc0b882630d5505c609b817104fa1b9a0b8c1e102e21b3c4e2813882e3015c47e4139826e1b3c09c8170831f0b341178687091e021207ec0d30dce134c09b86cf095e04e40b8868701fa19920bcc45914d105d6269813d095905ce21c80350dc905c61de80b3104505be1a281db0935034e0b783870fba009e013817102de0e1c1c883a70742034c27b41718dd20dcc09b416f8616117c19a41378d7200ce01986ce815710c432e4027866a117c19c80ab004e0b941e7850e81570cd422f83c0804f02ac20680268157117c013c02706160dd41c384bc804f009c1ba881b004e0d5c2794027804e0dfc285849509e5009e35c802701560034321813706b20e92055c0ab0d9d009e1ac8027074905760d8891701031604040414b88b20ecc32684f081f303d426086150c261c742f384030dce0cb424180f8828f12ec11984a70ca9050626084910c1104c625981e50fb220d425b8a88824b207422141198896000a085c3850215031613d80c5078213da05fc101047e1ebc32e83e70d0e046405f8698823709e4166411989a61dba085c8010691040601a86e281e30ea403f835e802b08f400a40b9871a0c8a00fc01f0171024609280c1017a007c04840d583c2136425640c7836a0ca42d585810e8e0f244f68a05005d01763a3805c818b0d9c28440b58c161d1c30a87690e461f14176817902860ee40628522815711cc1b9835d05c102960d8899a80530464014852081330ebc3a384d3137217240f3884480f3135422984ee80bb11fc05480b513da06742e440158396073a002c1d1055a12cc26086150af214bc304873b0e6a11f400d8015000a011a00ac469029a054401a847d05c6007409884470b96063c01c849d14da010c1a3400589661304304873b09ae10c400d81d10dd2185439a803500ba07ac2bc852f029a0aac21180150b96057c0c7800505bd00560a682ab002a26b2023c431029a12cc0a3815d008e1f1c00a81bd083e282c2c1405d8402054404d82450d560984128403d83c21c4426c87c502e21c8a01ac05d00f200d41138a63006a08cc34386cf013202944f980c7007a23b4373403d88a200f437380c704c6117c492403d8d9e0264052803504661a1c03a822701561a6406a83b3007a234408d888e807b026436783b3014a00d4119868700ea031c01e822701561a6406a80f501e2134c43c8a61028216542a989230c09031e01e8079013200d411382330d0e02ac367869901aa1aac063864b04d619241d98185027a2292063c6ab013200d411382330d0e02ac367869901aa03d403a81030b0e163c39a890b107a14b442189d512460eac29b85250ab6269c0808807049e022406340d583be1a6204bc7690e8e025a04cc931006a0174113895500f2026201ac035014b01e43214035806a042c06a86b90f1e1b3c4f981dd0d0d00d60b984c9006a035435c8427087e197400e816f014a0f3434340a580ea234c3b388270b1e163441e852b014a057427180e9029625b201ac0350d8505ce3c786ce82df035435c81d104f20c42085c6e708fa03541e386b8820300f437440d5807a05ca03cc85500b900ee01d81011461017625d834b007b00f402e80790d0d017602e80d50cb9017601e805d03be02b6429869880bb02b402e86b9122218e2056c03d070a02b206ac31d007902b635580ad007a035415a8217098e197434c84110c7a13a42ca8747054a1b9c1418492815b1b3c01e838f12620b843a180ad0f2100f602e82e714c605bc32180d500ba1ae408989fd09761a1c253803d0d560784498810b02ea1b9c361801d0aae01ac0d085870b521c8c46f82148343044c36181e1003a155c0358433121613640898753080a093c2d6839d01de1684174827282eb042c34380d500ba1ae44fe84bb094e00f435589310226078437384d90d8600743bf8acb0aad00f61a7810b1262035402e86b914c6) (ReplayFast.packedGroup 6 0x3435c8127045e197410d869903d609d403680030266004c367804500fa01ce26b86aa8027020c0f7835b06ca0d340924003801a1ae413a806d0dc6049c117865d04361a6402d86e500f2030c03980030d56032423382c9019e07fa001c4b3116a182c3a384d3085a120430481490c2a0f842bc852f0eee242c39a880704aa022426d84610006248c005801280e7003435c827500da1b8c03e80730d5501f613a81f500fa119c020812f059101e6036807909f61aaa03cc00d0d7209d403986e280db1b8c00686b9024e08bc32e81ad00b61b9410d8699096622d430885411172122c234806d03cd01ce0ff805b0dca003435c8127045e197410d8699096622d4305874709b210b430487351086275438d86150a5e01a404189230d9e01e416c878c80db134c00686b9024e016c372821b0d3222e40fd4053801a1ae4093822f0cba016c372821b0d321b8c0f58099008b12cc45a860b0e8e134c4dc86150c12027c0a485790a5e1ddc39a84b3008a01b403980f300a604c422640538032014c10540f38eee25d41dd80f309b60f8c38b4045808a25d4420409f89a612cc45a860b0e8e26e4304871b0eee022c04f889909b60da204fc08b011212cc45a86090292134c30a857900e6027c09885370ace18044544131836e274204cc4b30982182c3a384d31172139c30885410c2a15e430486e30f7206b404c4127801a077435c41138d56016c37284b300b61efc372410d8a02047c09784670999042e16282c703820fda02dc00d024d008e213838b0d860cbc224400d821a061c321810b0cba04c402d800d0045016e098810d0216197415681870c860b9c02d841d022622241194131855a061c17381310dce0a043c44131855a016c098875d0d5504c6156818705ce016c098835b083904c626c86e5006a043445c810b0cba06a40c3882b0c85042e156805b043a0544156818700b6043434c81fd03fe042c13482810dca1aac09886e6830f0ab402d8187046a07f20c3c10d055a016c32e81870dca2a340d04187855a016c11c81fc822b135c34c410d855a18b402d81fe81731a6426b82da80fb069c122405b80fa020c1734049940e044c321810d020e12cc02d83a907660ed436785a513de130403f86e300921a1c316836506c202e4071405b940e04340cf84eb09e213642fa86ab00b6116c2d2405b8dc609b412b826d006a1b940898643020e016c34c84b3022a069c0d78041005a0d0c26080490d0e153c03e865d01c6031c1d487d108a2061a08ac3a309a60ff408a405b84da0a640a38297008200cc1d1802d00fe0ea4071403d8c161d1c50386150ed2182448581e1007a016a024c6150e3a11f446f82b1056601240c6424584da1d82121c26d04ad063630a871d0c121cd40a98507031a0ac211bc1bb03d1003600686cf02260d6a02fc7771216017a119ca33110908864e784be843f114413341ef810607ba092c32301c5042611281090249068634c81a10d71085608b8474841f0c941c4830a834706940d1804082e305c4343420d895e1794260420586e6080e08b836c83f3045c1d040e1805a0382014c0f5116a00a430541f3878a0d820f7c35b06c1048603f835b06bd01661d0805902420102049c1c7012507a628786e883cf143437441bb86f61ba20d7c29d0dd1069e14f86e8834b0a5437441a385261ba20c1c2a10dd105de15186e882e70fd4374416d85161ba20b2c2910dd1053e23c86e8828f0a6c374414589b2128207bc4b9040500ee07b803a812308a4048413d89a6140a08ac3db0001043e160826e821708dc0a34109844a0592074c1770215031e519817280a3014416940a984820f2a04dc1df002e03d437b85a90b561cd42c0808104122bec38f406583be005c07a84d900ca16a408782b3060e03a42d185970411019626c81df01ea1cd4485809b041201943fe40a787be1c8204ec7210e2618842c3890b0e6a077c07a84d909521ff438882090736115c16a409b906a144a01bc1eb006d01ee1d982a50c4a179c43086210baa0e64313871d0c36242c26c81e1006201dc51b82b080bb078438e8769034e07bc0f6856b00160512014c58100b9009e46f80a9140a27bc158401780521b9406382ad0136029c0138029001a1b3c20a807b013a005c1a9813d06ee04242c6852b12d2060c3614109855a00a400b80a7013600343678377004e105403d809d06a62a2c034835f0f960c2a063c09b014e0ab401386e2814f044c014809b00f6005c4ec85ab0b0204f400686cf07ae1fac053409b8dce026c01480170dca00d406386e28137042401480010dd2005c0a8800d0d9e026c0f582ad02da0ddc08a830b063e0c5c1b88394821300a40a7800d0d9e0424372414f82da00d40a786e282db00a4372414f80521b9400686cf06ee00a40348017029e04f40b6874f040905b600686cf0e2616b430b847a829f00a400b8069155207ca084c37706c500fe1ba86e8805303d44c9803f029e068c0d780f5041a0acc08487c10051053e07a8a88807f03d426086150e3a1da40d286390d561d3c2f9803f0e4501ee00686cf00f60f0c42c411586ee1e3c1c0824280f70f6418540378d9e1a1c0ef82ad037616a42d585b1121616042f3807b08fe07b428b85230a0e00dc0b68939029e04540f480350dc6218434388d30f621b0a01bc6870376)))) (q (q (ReplayFast.packedGroup 6 0x4c1ad807f02420e841c984c705f600de191819101b9004e0018687002e190c1a880350dc6002437386cf0026005600b84d903c2005404e80e700ca115c03b874f0aee00c42c383af12160b5200dc6ab04f204cc00d837706b60e8401b82c906fa119a01bc6ab00360ddc099835b07420e4c13c84f90d32002437380030d0e136401a86e3020a119c166823d0cba00dc3b781a2806f0d6c19d83410b6d006e3678279026613e434c80030d0e006c08582c9047e08f423386430cba040c2c3837d0e6a17ec0f4401b8d9e09e409984f90d32002437380030d0e13640f0801b006e190c02b81030aca00c42c387130112022c1d783b712aa242c1398144806f0024373800302360d4411f80bf059a00ec233401b84f204cc27c869900061a1c0d28467059a08fc3218565010e2554101400d8dca000c343826d001a005c0008643006e006c34c814704ad00de1a8846e803700340018687002e190c00486e7006a1b8c36780150152197200ac94b048e16aa006c6b900121b9c01a86e304da04cc00684d309f21a6400a88cd0cb900360b681e9059206ec233400980121ae4001801b001a003c1a784e50d0e005c2678642801b002435c86e500061a1c00b8643015a002435c801b0dca00d4371800d0362000c34380170c86077c15889110b52197439a886f006d006e06986e3003610a400486b900061a1c00d800d01a61b8c07a80a48037002435c800d01a61b8c0018687002e190c37280a9051e1974469815a8027085c34c400d85061872004c00904fa00344708698801b003415680030d0e077c0098643037a23f2009c0390036003400980030d0e00240c58045890e1aaa01cc00d00061a1c0ef827d001209240e5846303320c2c32189d3067a1b3a00dc01b0d9e09f43c4401b801a000c343801b0c8601d401c8699061e240c35540398036190c001868700ea149c006401b801209f40e2401384fa0312006c27d04921b9401a819d001900260018687001a234c0048643002602ac0c986cf0b1207843f686aa8027197400186870012190c00688d3055a1b9401a86e3035a004c34c867f00361b3c1c586c3123e06f44af401b844e00d437181ad00061a1c413858d0a56247c3dd4013801a1b94004801904fa004a00cc03510c9004e32e80350dc606b4001868711a6004c3c486ce8027000c34381df0cba190c03a814d03e100260018687001a197407a80090156004c13283190d55004e32e80090156000c343800d01ea004c34c8225003204d445d84bf058a18543b48839021e1aaa00cc22500061a1c15782c70d56059424488388027000c0308686801b09ec30e400990aa1b92003c23d0f1d000e00686b900061b9c13b861c800b0d541c180c701f9000e00686b904ea000c32182310fdd000e02d86e5001a1ae4093822f0156003435c812700060afc15c8005000e002402980130d9d002602d86e5000e003435c812704361a6400185c50c121ddc002822f0cba04ec14382110d55001e0028127001a1ae400182bf057a08bc32e821b0d32016c37281a3022e001c371807d068a0e94107849a800f003435c812704361a6402d86e5000605b435581e50346010c00284b3045e197445a86090c2a1cd429789d5108608243028087040a1b3c4b684c4800b000c02d86e5001a1ae4093821b0d3208bc32e800502da01ca002c05b0dca003435c812704361a643ec860b0e8e185429786090eee184c259822f0cba134c1f0813d032e001437184db085a27ac2e4892314ca002429c400580b61b9400686b9024e086c34c84b309a6000c3ec86090eee14141ee813d08d21cec39a82bd045e197400286cf064e114424d8497088e0bfc07b4005801a05bc35c4003801a1ae4093822f0cba086c34c805b0dca000c00c80450fb2001430486150e6a14bc027800700360ea41d9804711121b3a00dc05b0dca003435c812704361a64001822f0cba006402280050fb2182439a801b000e181c35581d1043e241a003c00d024e1ae410d869900b61b94259800308fa0064022822f0cba00143ec86150c120f8439a8777003600e42bc814d000d006e027800d0d72049c10d8699008a000c117865d0032044400d404f824e003435c805b0dca086c34c80450fb2182c38d86150af214bc30487770e6a000c117865d003200141f0847d09661b0c00e816f0d9e0ecc0ac84e1009e0444198820c809f285c01c815e808f01a431c8923008d00e63598038808f181c355401b85c6016c37287d90c2a15e429786090e761cd400686b904ea11f425981eb0036053402382ab02ae001c4d64045801a1ae4001801903a209d4164800d02661ae200cc04f08aa116c00c80450d55013e00686b9024e086c34c801902250116093805b0dca003435c821b0d3212cc26186150af214bc304822f0cba13640228609121607942c9839f049d011639a884313aa07943c685c909c606ac422813f0112018c0aa401980320114001401980b61b94093800d0d72086c34c822f0cba000c04185c50c26179c30a857900da115422d861104be026422882c9020e04bc08f804103120064195807d09350066204892909c606ac00c817b009d02660e481db0eb1020e02d86e503ce01f6234801a80f30324099830c80db016c51586e4808b003435c825f02660fa416481c90eb1000e02d86e50dc6) (ReplayFast.packedGroup 6 0x1ae2006c6cf00061a1c34c81df00121b9c005800d04fe1b92006c6b900061a1c00486e7001600d4371800d076603ac46984aa801b00d437186b9047e04ac0058351084203042138011001a0a340b181a30575003600186870cba234c46881ad12a5002e00186870016005c321800d00121b9c07a800f000200cc009816b0d322ae41bc809506da197421883dd097e0efc304860b0eee1d1c52583a3140e0fb2009c0030d0e005c32180130d3200e44c880008027002437384d305a1003e00186870016005c32180130dca18e43558031004e23ac00186870016005c321802d00261b94006800f003601fc05b83608063000c343800b002e190c018803b11d500b631c86ab00061a1c00580170c86004c372802d007a23ac013403d805a000c343800b002e190c4758030805b18e435580030d0e002c00b864300261b9401d802705ee000c343800b002e190c00986e5001a18e4355803b004e08a432e86e300121b9c0bb818303860104021802d007a0d0c40586c28077004c37280030d0e002c00b8643006208a4167865c806318e4355800b0006003400986e50d0e00243738699022a1f6c158805d0566189c0244027801202e4373401b80121b9c31c86ab09b2000c00986e50d0e03d420c401380061a1c00580170c86004c367807f071e07cc01d80030d0e002c00b85db0c85004e00486e700361aac26c80030d0e07840098107006a1b8c00580170c86003403d82a50d86186c313890b0e3a0c1c15b806f033e05a432e401b80061a1c00580170c86004c094811d008209b40fa401380061a1c00580170c86004c03f838f03e618e4355801b0f0202f406080fb00760d7c06e82fd0645006e00486e709b2000c34381e1006a1b8c00580170c86003411682410d3219744a581b502a616a441886270e6a242c22b8a0705aa1522009c0350dc6000c343800b002e190c00680090dce1b3c1d980130c721aac0f084d900f60a9401886c30c36189c034839712161c740608307004a01bc32e4013806a1b8c0018687002e190c00486e7045a090434c865d048e16ac20980270c4e1da42dc400b8026000c34380f500161aac0f0801b0dca208c04788fd00be182200dc04700161aac35c80130036003400486e700061a1c0278699030a0eb425a8a991439013e13c82270219011e52f801a80171ae4005812f023e119c13c828704b603440bf400b80121b9c00984d30d7209e4001868701ea18e435581e10016190c02386e51046182430588ab11fa242c3bb8747075201a403580710142205c06f80c30232094a023c6390d56002437380030d0e0784009801b0d7209e400684f90d3206141d483ad096a22fc50e400b80061a1c0f0801300361ae413c800d10e201fc37288fd00060024373868710e21b9400581230d3206141d4821880770f54185400b80121b9c001868709b2078437180f5023619743dc84d10e1e182430a860b08ae114c3b4874703da281c00583ee8057046c32140138d7200ec08f846700121b9c001868700261aac13c80f500561b94260860b0e8e1c44228818080571ae401d812f023e01040c482790346119c162812b0c86002437380030d0e004c355800d01ea00d4113823d0dc61a6432e8019005600c43a783b5075a161c2c687130e6a14ac31089d513da1e340a6817c80571ae413c803b025e068c08f8467058a089c34c80090dce000c34380130d5604ac006823d0032197401a86e3003601040c4864300d22464038806b01ea1f14254861b0c4e189428c87350ed214cc4ea89f5066606dc29c8873062a00aa01dc03b0d7209e4164846702e607a201dc6b904f2002437380030d0e004c35584d903c206940d1802d007601a4018874f0752161c29880e08077006c35c827901c6036c1e280cc8027004c35c401b801a1b3c00d803b00122714373403b8dca0024373800d0d9e1ae4001868710aa00ea00dc6cf0d72003400486e700061a1c07a801b0dca004c2ae86aa802705b4009401b80121b9c00686cf00061a1c00d803b93e6190a00dc279025608fc16682c7034a119a009c27904ad003600186870026005c32184710019005603f842e801b002437380030d0e004c367800d002e190c15681370036090c35580150d3200ec15386e302a204b425d81e703d2053c0dd803f0082070c185802d03a60d0c223403b80061a1c00b864300732ae432e401b855a04dc36780030d0e005c321812d001a0024373801b0d56136400a869902ee060c020802d00721b8c1a281c311620d0c32e86c303b2123201cc0090dce1364001868703c203d423e86f911520edc03340158d9e0034001868700121b9c10080150171006e156813700061a1c00b8643025a00340d381af028e010434c802d09fa023432e81cd11620d140cd4013801a000c34386b904f204cc31c86ab03c2006c367835b00260b240e881cb08ce0704371865d086e211c03480df01c603fc1d28059069a0142009c00d0d7204cc31c86ab00361b3c1ad80030d0e078413c80130d320fe445d865d005a038c0348431108d004e00686b9026618e4355801b0d9e0d6c00980030d0e03d40a0401b8d72002437380030d0e0ef404286e3054e1972009c0090dce000c34384d903c209e40d1802d01c2038c06180691219003637280030d0e0034355801b0d72005c321812d06a2)) (q (ReplayFast.packedGroup 6 0x197436182f103c21aac14282128023002c32e80090dce001c01a8a930dc5001600580030d0e234c32e8007001a0024373800f0266004437281950dc60014321848f0d9e0d6c22784310d86171417a801d0c2a1aac2bc8263050a10040b040058016002437380030d0e19740ca86e30266003409c800502460d6c227807f02420e841318036802304cc003800d0016000c34380090dce00d43718aaf02f2035402b86ab04c60aba007c65d000e000c343800b0d72000405580f50441001e006800b00121b9c00186870022003c367801302ca02bc1118643000e1b9426f86ab13d2098c3ac812f03aa0b0a009c011001a000c34386b9002e081a007c011001e0034001868700121b9c00580f5016602044f984c10b56190c37280af02021bdc35c4011801e000c34380090dce002c07a865d11a6004437280130c86228c26083b50c2a182c3b4874713f2286c017401380261ae400580090dce000c343865d00221b940ca86e3001a0594095822507d5004600986b900221b3c00580030d0e234c32e800f001a0024373803510e2089c37188b90c86132426581ad0045004e005865d00260fec372401380061a1c00b86430016234c00680090dce00d437180d501d21aaa008c00b00061a1c469865d001e003400486e701ea0ecc4f980b30952190c26086ab0dca051c01a822d0dc6052c35c812b0025003e00680030d0e003c00c86b90022005c321807f06aa02440c188e6803304cc0b28223059608dc3da40118d9e002c00486e700061a1c07a86b90022000c34380090dce002c0ae8100801f003400580090dce000c343865d001e04cc0b2801906b62abc37281950dc6113c36182f50d56098c03c88248033003400781650016000c34388d30cba002437386cf00321b9401484310dc6064c084864280330034007800b00061a1c469865d006a089c371801b035a1aac41c858d0a5611dc321891f12c61b0a007c65d001a002c001868701ea1ae400b8643025a0064367835b06aa1d1437281b90dc60e84182800e8033000c343800b00121b9c07a801100061a1c00b8643051e003600f80090dce003426986990016000c34380250032009c015864301ca1b9401a8101047a00cc30d877700aa0ffa015c02700161a64006801f00320094001868700121b9c08d887104c60114372402780161a64006801f00320094001868700121b9c367802713e600aa00cc00300321a1a00fc00d00061a1c00486e7001603d40188643003e00e41a7803b006a1b94455882310be0c4c304845507721ddc025403b80061a1c00b86b901ea00cc3108773000e1ac201cc0030d0e00c432180170d7204cc005800d0d32007c0ef80090dce1b3c01389090e261884019803503ae063c3724033801213743734031825a003434c800300121b9c005801f004a08ec08d82630d56009c03f835506b60f44222835f010e0c8c0df80c301b9009e34c800d004a098c35580030d9e009c01a81710dc9009e34c800d00061a1c0ef80090dce002c37188b901aa205c3eb81e30286189c1ce80ef0ed211fc154402580061a1c00486e702d61ae200fc0030d0e1a6400cc1df00121b9c32e88d102ea1604371860b006a1b9421885c4801b1a64001868700121b9c005800d0c86007c07289f30dca1b3c06b80090dce000c343864301ca1b9401a86e30cba00640d680ec803f000c3438643002e1ae40ef800b0266007c1ad8025004e113c1708214805b03d426087bf08b6115405a402780061a1c00b86b9000e1b941ad81330016002437380f50dc622e4013834d07260e841a081bb03461ed416482631225009e00486e700061a1c00b86b9001603d4361831b11fa1aac034816d04c6037c16480c90f690096001868703be03d432e88d311a2160430580250dca22d44a886e3089e1b0a012c0030d0e197401a86e3135206b421380ec803f000c343864303be03d436789090b02182c358864300061a1c00486e70016077c36789090e2618842c7852d00ae005c35c8133006a22e451683a912aa07e200dc13302da004e13182c6801b000c343869900121b9c005800d00fe004c35c801b003e1b940d0865d06f210ac371802708820094016811d038e00c405881668063002c00986b9003e1b9400486e708561b8c001868700fe0de4012802d023a04a4020814f020e0db41b783dd038e110424b809308a20cac17580f109e21df4203402d839e0b5c05d402780121b9c001868701ea1b0c26084830c2a182c38e874705c201340658a1b14520ed41ee80f8803f004c35c80030d0e0024373800b006a1b8c45c81b1014e234c12087b10f021b0c2138498803711c4006401380fe002c0018687025621c4372801300361b8c013865d0476075c165801f0345009e001868711a216043058a228037000c34380090dce11f40ca80eb0cb9004e095835506b604841c983a1062e003e01f830a801b003436780030d0e1a6400486e7001603d4007801188da1b92007c0030d0e0024373800b006a1b8c05381430135003636780030d0e1a640ef80090dce002c00680690e3e1c4c310800f04fe0ecc37284f1006a22e2007c0030d0e002437380690e3e160430586b9001e1b8c01a86e501b20cfc42486c2801f000c34380090dce002c034871f0e26188435c847d001e1b9427e865d0612098c08d400f88ee) (q (ReplayFast.packedGroup 3 0x60078005000e0034001868700121b9c00586e5000200d4080822b0d7222e407580330c86188c4f985410d9e1ef43ff86c2801f0014006800b00061a1c00486e7001e004424780150146098c01686aa802b003c00486e7000e002c45c885e8023001c00186870d7204dc00b835b002a190a007c005000e0034001868700161b9400080350d7200cc09980af0c4e190c55781f70ed21b3c13182590d550016003800b00061a1c00486e7000a0044372800f0027190c4118615012e182a007c0090dce00443728007000a2714367800f001a04ac112807f00260e3401080c08027000c343800b00221b94007800d044a) (ReplayFast.packedGroup 1 0x1a002c001868700121b9c0038005001e000400886b9015e004a008c00f000e002c00481b30dcd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2072113 : (runProg 6 (evenMask 217) (s2072113,get4 s2072113 0) p2072113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h107 h113 h114 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u78 := (R (R (R Z3974 u14 14) u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4153 u50 50) u114 114) u115 115)
  have good : Claims4 f s2072113 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1341,Z2450,Z3833⟩,⟨Z482,(R u78 Z1545 78),Z2862,Z4022⟩,⟨(R u71 Z748 71),Z1865,(R Z3232 u64 64),(R u71 Z748 71)⟩,⟨(R (R Z1124 u82 82) u85 85),(R u107 Z2257 107),Z3545,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨Z185,Z1424,(R u51 (R Z2616 u49 49) 51),Z3876⟩,⟨Z557,Z1597,(R u57 Z2919 57),Z4049⟩,⟨(R u78 Z788 78),(R u101 Z1937 101),Z3325,(R u78 Z788 78)⟩,⟨Z1183,(R u101 Z2304 101),Z3591,Z1183⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1440,Z2692,Z3951⟩,⟨Z598,Z1646,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z4107⟩,⟨Z878,Z2055,Z3395,Z878⟩,⟨Z1210,(R u78 Z2359 78),Z3654,Z1210⟩⟩,⟨⟨(R u1 Z395 1),Z1528,Z2794,Z3996⟩,⟨(R u78 Z702 78),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u57 Z3123 57),Z4152⟩,⟨(R Z996 u28 28),(R (R Z2166 u105 105) u122 122),Z3449,(R Z996 u28 28)⟩,⟨(R u57 Z1242 57),Z2392,Z3757,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1364 u28 28) u31 31),(R (R Z2460 u44 44) u64 64),Z3858⟩,⟨Z496,Z1582,(R Z2880 u64 64),Z4030⟩,⟨Z764,(R u101 Z1891 101),(R (R Z3236 u31 31) u64 64),Z764⟩,⟨Z1129,Z2262,Z3564,Z1129⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1428,(R u51 Z2652 51),Z3880⟩,⟨(R (R Z572 u28 28) u44 44),Z1602,(R u57 Z2925 57),Z4058⟩,⟨(R u78 Z795 78),Z1957,Z3333,(R u78 Z795 78)⟩,⟨Z1193,Z2329,Z3614,Z1193⟩⟩,⟨⟨(R u7 Z342 7),Z1446,(R u37 Z2703 37),Z3958⟩,⟨(R u78 Z628 78),(R Z1656 u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4112⟩,⟨Z922,(R Z2060 u103 103),Z3424,Z922⟩,⟨Z1217,Z2366,Z3665,Z1217⟩⟩,⟨⟨Z440,(R u78 Z1532 78),Z2806,Z4000⟩,⟨(R u7 Z710 7),(R Z1844 u44 44),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z4157 u50 50) u114 114)⟩,⟨(R Z1022 u82 82),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3488,(R Z1022 u82 82)⟩,⟨(R u57 Z1254 57),(R u107 Z2409 107),Z3763,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1388 u83 83) u89 89),(R Z2482 u128 128),Z3862⟩,⟨Z525,Z1586,(R Z2885 u64 64),Z4034⟩,⟨Z776,(R u37 Z1911 37),(R (R Z3262 u123 123) u128 128),Z776⟩,⟨(R u7 Z1141 7),Z2266,Z3570,(R u7 Z1141 7)⟩⟩,⟨⟨(R u78 Z293 78),Z1432,(R u51 Z2656 51),Z3886⟩,⟨Z578,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u57 (R u51 Z3001 51) 57),Z4064⟩,⟨(R u78 Z799 78),Z2029,Z3341,(R u78 Z799 78)⟩,⟨Z1197,Z2340,Z3618,Z1197⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1471 u30 30) u31 31),Z2753,Z3982⟩,⟨(R u78 Z680 78),Z1723,(R (R Z3104 u122 122) u128 128),Z4136⟩,⟨Z970,Z2122,Z3432,Z970⟩,⟨Z1223,(R u78 Z2370 78),Z3689,Z1223⟩⟩,⟨⟨Z454,(R u78 Z1536 78),(R u51 Z2817 51),(R (R Z4011 u50 50) u114 114)⟩,⟨(R u7 Z723 7),Z1848,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4165⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3508,(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2418,Z3801,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z1393 u83 83) u89 89) u123 123),(R Z2487 u128 128),Z3868⟩,⟨(R (R Z540 u67 67) u73 73),Z1591,Z2908,(R (R Z4044 u50 50) u114 114)⟩,⟨(R Z780 u14 14),(R u101 Z1933 101),Z3321,(R Z780 u14 14)⟩,⟨(R u71 Z1165 71),(R u37 Z2278 37),Z3577,(R u71 Z1165 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1436,Z2666,Z3943⟩,⟨Z593,Z1633,(R u57 (R u51 Z3014 51) 57),(R (R Z4073 u50 50) u114 114)⟩,⟨Z803,Z2051,Z3385,Z803⟩,⟨Z1202,(R Z2351 u14 14),Z3633,Z1202⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1496 u89 89) u125 125),Z2768,Z3990⟩,⟨(R u78 Z696 78),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3112 57),(R (R Z4147 u50 50) u114 114)⟩,⟨(R Z991 u28 28),(R (R Z2141 u44 44) u58 58),Z3439,(R Z991 u28 28)⟩,⟨Z1227,(R u78 Z2375 78),Z3746,Z1227⟩⟩,⟨⟨(R Z461 u14 14),(R u78 Z1540 78),Z2841,Z4016⟩,⟨(R u71 Z740 71),Z1854,(R (R Z3208 u125 125) u128 128),(R u71 Z740 71)⟩,⟨Z1083,(R u107 Z2253 107),Z3515,Z1083⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),Z2435,Z3828,(R (R (R Z1336 u82 82) u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1355,(R (R Z2456 u44 44) u64 64),Z3835⟩,⟨(R u78 Z485 78),(R u78 Z1546 78),Z2863,Z4025⟩,⟨(R u71 Z749 71),Z1869,(R (R Z3233 u31 31) u64 64),(R u71 Z749 71)⟩,⟨(R Z1126 u85 85),(R u107 Z2258 107),Z3546,(R Z1126 u85 85)⟩⟩,⟨⟨Z186,Z1425,(R u51 (R Z2618 u49 49) 51),Z3877⟩,⟨(R (R Z569 u28 28) u44 44),Z1598,(R u57 Z2921 57),Z4050⟩,⟨Z790,(R u101 Z1938 101),Z3327,Z790⟩,⟨Z1184,(R u101 Z2311 101),Z3593,Z1184⟩⟩,⟨⟨Z334,Z1441,Z2693,(R (R Z3954 u50 50) u114 114)⟩,⟨Z599,Z1653,(R (R (R Z3076 u28 28) u44 44) u58 58),(R (R Z4108 u50 50) u114 114)⟩,⟨Z881,Z2056,Z3397,Z881⟩,⟨Z1212,Z2361,Z3658,Z1212⟩⟩,⟨⟨(R u1 Z396 1),(R u78 Z1529 78),Z2795,Z3997⟩,⟨(R u78 Z704 78),Z1818,(R u57 Z3124 57),(R (R Z4154 u50 50) u114 114)⟩,⟨Z1015,(R (R Z2167 u105 105) u122 122),Z3467,Z1015⟩,⟨(R u57 Z1245 57),Z2398,Z3759,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1365 u28 28),(R (R Z2461 u44 44) u64 64),Z3859⟩,⟨Z499,Z1583,(R Z2881 u64 64),Z4031⟩,⟨Z765,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R Z3258 u123 123) u125 125) u128 128),Z765⟩,⟨(R u7 Z1132 7),Z2263,Z3566,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1429,(R u51 Z2653 51),Z3881⟩,⟨Z573,Z1604,(R u57 Z2928 57),(R (R Z4059 u50 50) u114 114)⟩,⟨(R u78 Z796 78),Z2011,Z3335,(R u78 Z796 78)⟩,⟨Z1194,Z2330,Z3615,Z1194⟩⟩,⟨⟨(R u7 Z343 7),Z1447,(R u37 Z2710 37),Z3959⟩,⟨(R u78 Z635 78),(R Z1657 u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4113⟩,⟨(R u51 Z924 51),(R u57 Z2070 57),Z3425,(R u51 Z924 51)⟩,⟨Z1219,Z2367,Z3666,Z1219⟩⟩,⟨⟨Z443,Z1533,Z2808,Z4001⟩,⟨(R u7 Z714 7),Z1845,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4162⟩,⟨Z1025,(R u107 (R Z2218 u105 105) 107),Z3491,Z1025⟩,⟨Z1288,Z2411,Z3784,Z1288⟩⟩⟩,⟨⟨⟨Z153,(R (R (R Z1389 u83 83) u89 89) u123 123),(R Z2484 u128 128),Z3863⟩,⟨(R u107 Z526 107),Z1588,Z2886,Z4038⟩,⟨Z777,(R u37 Z1913 37),Z3317,Z777⟩,⟨(R u7 Z1145 7),Z2267,Z3572,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1433,(R u51 Z2657 51),Z3940⟩,⟨Z588,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u57 Z3003 57),Z4067⟩,⟨(R u78 Z800 78),Z2031,Z3375,(R u78 Z800 78)⟩,⟨Z1199,Z2341,Z3619,Z1199⟩⟩,⟨⟨(R u71 Z365 71),(R Z1472 u30 30),Z2755,Z3983⟩,⟨(R u78 Z681 78),Z1727,(R u57 Z3106 57),Z4137⟩,⟨Z971,Z2124,Z3433,Z971⟩,⟨Z1224,(R u78 Z2371 78),Z3708,Z1224⟩⟩,⟨⟨Z455,Z1537,(R u51 Z2819 51),Z4013⟩,⟨(R Z728 u31 31),Z1850,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4166⟩,⟨Z1076,(R u107 Z2250 107),Z3509,Z1076⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u107 Z2420 107),Z3816,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z159,Z1421,(R u51 Z2601 51),Z3873⟩,⟨Z546,Z1592,(R Z2909 u128 128),Z4046⟩,⟨(R Z782 u14 14),(R u101 Z1934 101),Z3322,(R Z782 u14 14)⟩,⟨(R u71 Z1175 71),(R u37 Z2285 37),Z3578,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1437,Z2667,Z3944⟩,⟨Z594,Z1634,Z3052,Z4076⟩,⟨Z804,Z2052,Z3386,Z804⟩,⟨Z1205,(R Z2353 u14 14),Z3644,Z1205⟩⟩,⟨⟨Z386,(R (R Z1497 u85 85) u125 125),Z2773,Z3992⟩,⟨(R u78 Z699 78),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3116 57),Z4149⟩,⟨(R Z992 u28 28),(R (R Z2143 u44 44) u58 58),Z3443,(R Z992 u28 28)⟩,⟨Z1228,Z2376,Z3752,Z1228⟩⟩,⟨⟨(R Z462 u14 14),Z1541,(R (R (R Z2855 u103 103) u115 115) u117 117),Z4017⟩,⟨(R u71 Z742 71),Z1856,(R (R Z3209 u122 122) u125 125),(R u71 Z742 71)⟩,⟨Z1095,(R u107 Z2254 107),Z3519,Z1095⟩,⟨(R (R Z1337 u89 89) u122 122),Z2437,Z3829,(R (R Z1337 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z1362 u28 28) u31 31),(R (R Z2458 u44 44) u64 64),Z3841⟩,⟨(R (R Z490 u66 66) u73 73),Z1580,Z2866,Z4027⟩,⟨(R u71 Z751 71),Z1870,(R (R Z3234 u31 31) u64 64),(R u71 Z751 71)⟩,⟨(R (R Z1127 u82 82) u85 85),(R u107 Z2259 107),Z3550,(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨Z187,Z1426,(R u51 (R Z2620 u49 49) 51),Z3878⟩,⟨(R (R Z570 u28 28) u44 44),Z1600,(R u57 Z2922 57),Z4053⟩,⟨Z791,(R u101 Z1939 101),Z3328,Z791⟩,⟨Z1187,(R u101 Z2317 101),Z3596,Z1187⟩⟩,⟨⟨(R u7 Z339 7),Z1444,(R (R Z2696 u114 114) u115 115),Z3956⟩,⟨Z618,(R Z1654 u128 128),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4110⟩,⟨(R (R Z887 u17 17) u50 50),Z2057,Z3412,(R (R Z887 u17 17) u50 50)⟩,⟨Z1213,(R u78 Z2362 78),Z3661,Z1213⟩⟩,⟨⟨(R u1 Z398 1),Z1530,Z2799,Z3998⟩,⟨Z705,(R Z1840 u44 44),Z3158,(R (R Z4155 u50 50) u114 114)⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R Z2168 u105 105) u122 122),Z3469,(R (R Z1017 u82 82) u83 83)⟩,⟨(R u57 Z1248 57),(R (R Z2404 u39 39) u43 43),Z3760,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u31 31),Z2462,Z3860⟩,⟨(R (R Z515 u3 3) u43 43),Z1584,(R Z2883 u64 64),Z4032⟩,⟨Z768,(R u37 Z1908 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z768⟩,⟨(R u7 Z1135 7),Z2264,Z3568,(R u7 Z1135 7)⟩⟩,⟨⟨(R u78 Z287 78),Z1430,(R u51 Z2654 51),Z3882⟩,⟨Z575,Z1606,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4061⟩,⟨(R u78 Z797 78),Z2022,Z3337,(R u78 Z797 78)⟩,⟨Z1195,Z2332,Z3616,Z1195⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1469 u30 30) u31 31),(R u37 Z2716 37),Z3980⟩,⟨(R (R Z651 u69 69) u73 73),(R Z1658 u128 128),(R (R Z3102 u122 122) u123 123),Z4133⟩,⟨(R u51 Z926 51),(R u57 Z2074 57),Z3427,(R u51 Z926 51)⟩,⟨Z1220,(R u78 Z2368 78),Z3668,Z1220⟩⟩,⟨⟨Z444,(R u78 Z1534 78),(R u51 Z2811 51),Z4008⟩,⟨(R u7 Z716 7),Z1846,(R (R Z3182 u30 30) u64 64),Z4163⟩,⟨Z1032,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3493,Z1032⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u107 Z2414 107),Z3786,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1390 u89 89) u123 123),(R Z2485 u128 128),Z3864⟩,⟨(R u107 Z529 107),Z1589,Z2888,Z4041⟩,⟨Z778,(R u37 Z1915 37),Z3318,Z778⟩,⟨(R u7 Z1148 7),Z2268,Z3574,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z305 7),Z1434,Z2664,Z3941⟩,⟨Z589,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u57 (R u51 Z3010 51) 57),Z4070⟩,⟨Z801,(R Z2035 u39 39),Z3382,Z801⟩,⟨Z1200,Z2343,Z3620,Z1200⟩⟩,⟨⟨(R u71 Z366 71),(R Z1473 u31 31),Z2762,Z3984⟩,⟨(R u78 Z685 78),(R (R Z1735 u33 33) u50 50),(R u57 Z3110 57),Z4138⟩,⟨Z973,(R (R Z2138 u44 44) u58 58),Z3434,Z973⟩,⟨Z1225,(R u78 Z2373 78),Z3710,Z1225⟩⟩,⟨⟨Z456,(R u78 Z1538 78),Z2821,Z4014⟩,⟨(R u71 Z736 71),Z1851,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4167⟩,⟨Z1077,(R u107 Z2251 107),Z3510,Z1077⟩,⟨Z1326,(R u107 Z2427 107),Z3823,Z1326⟩⟩⟩,⟨⟨⟨Z161,Z1422,(R u51 Z2604 51),Z3874⟩,⟨Z547,Z1594,(R Z2910 u128 128),Z4047⟩,⟨(R u78 Z785 78),(R u101 Z1935 101),Z3323,(R u78 Z785 78)⟩,⟨(R (R Z1177 u83 83) u85 85),(R u37 Z2291 37),Z3579,(R (R Z1177 u83 83) u85 85)⟩⟩,⟨⟨(R u71 Z321 71),Z1438,Z2690,Z3945⟩,⟨Z595,Z1637,(R (R (R Z3073 u44 44) u58 58) u64 64),Z4077⟩,⟨Z875,Z2053,Z3388,Z875⟩,⟨Z1206,Z2356,Z3645,Z1206⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z2776 u50 50),(R (R Z3993 u50 50) u114 114)⟩,⟨(R u78 Z700 78),Z1765,(R u57 Z3117 57),Z4150⟩,⟨(R Z994 u28 28),(R (R Z2164 u105 105) u122 122),Z3445,(R Z994 u28 28)⟩,⟨Z1233,Z2382,Z3754,Z1233⟩⟩,⟨⟨(R u78 Z478 78),(R u78 Z1542 78),Z2859,Z4018⟩,⟨(R u71 Z745 71),Z1860,(R (R Z3210 u122 122) u128 128),(R u71 Z745 71)⟩,⟨Z1122,(R u107 Z2255 107),Z3522,Z1122⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),Z2439,Z3830,(R (R (R Z1338 u82 82) u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z1363 u28 28) u31 31),(R Z2459 u64 64),Z3854⟩,⟨Z493,Z1581,Z2872,(R (R Z4028 u50 50) u114 114)⟩,⟨Z758,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3235 u31 31) u64 64),Z758⟩,⟨(R Z1128 u82 82),Z2260,Z3563,(R Z1128 u82 82)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1427,Z2647,Z3879⟩,⟨(R (R Z571 u28 28) u44 44),Z1601,(R u57 Z2924 57),Z4056⟩,⟨Z794,(R u101 Z1940 101),Z3331,Z794⟩,⟨Z1191,(R (R Z2325 u105 105) u125 125),Z3613,Z1191⟩⟩,⟨⟨(R u7 Z340 7),Z1445,(R (R Z2697 u114 114) u115 115),Z3957⟩,⟨(R (R Z621 u5 5) u14 14),(R Z1655 u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4111⟩,⟨(R (R Z889 u17 17) u50 50),(R Z2059 u103 103),Z3413,(R (R Z889 u17 17) u50 50)⟩,⟨Z1215,(R u78 Z2365 78),Z3663,Z1215⟩⟩,⟨⟨(R u1 Z401 1),Z1531,(R (R Z2802 u114 114) u117 117),Z3999⟩,⟨(R u7 Z707 7),(R Z1843 u44 44),(R (R Z3179 u58 58) u64 64),(R (R Z4156 u50 50) u114 114)⟩,⟨(R Z1021 u83 83),(R u107 Z2203 107),Z3470,(R Z1021 u83 83)⟩,⟨(R u57 Z1251 57),(R (R Z2408 u39 39) u43 43),Z3762,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1373,Z2472,Z3861⟩,⟨(R (R Z519 u3 3) u43 43),Z1585,(R Z2884 u64 64),Z4033⟩,⟨Z775,(R u37 Z1910 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z775⟩,⟨(R u7 Z1139 7),Z2265,Z3569,(R u7 Z1139 7)⟩⟩,⟨⟨(R u78 Z288 78),Z1431,(R u51 Z2655 51),Z3883⟩,⟨Z577,(R (R (R Z1627 u28 28) u30 30) u31 31),(R u57 Z3000 57),Z4063⟩,⟨(R u78 Z798 78),Z2028,Z3339,(R u78 Z798 78)⟩,⟨Z1196,Z2335,Z3617,Z1196⟩⟩,⟨⟨Z360,(R (R Z1470 u30 30) u31 31),(R Z2722 u49 49),Z3981⟩,⟨(R u78 Z679 78),Z1712,(R (R Z3103 u123 123) u128 128),(R (R Z4134 u50 50) u114 114)⟩,⟨(R u51 Z935 51),Z2117,Z3430,(R u51 Z935 51)⟩,⟨Z1222,Z2369,Z3670,Z1222⟩⟩,⟨⟨Z450,Z1535,Z2815,Z4010⟩,⟨(R u7 Z720 7),Z1847,(R (R Z3183 u30 30) u58 58),Z4164⟩,⟨(R (R Z1044 u5 5) u17 17),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3495,(R (R Z1044 u5 5) u17 17)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u107 Z2415 107),Z3787,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z1391 u83 83) u89 89) u123 123),(R Z2486 u128 128),Z3866⟩,⟨(R u107 Z538 107),Z1590,(R Z2907 u128 128),Z4043⟩,⟨(R Z779 u14 14),(R u101 Z1932 101),Z3319,(R Z779 u14 14)⟩,⟨(R u71 Z1163 71),Z2269,Z3575,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z314 7),Z1435,Z2665,Z3942⟩,⟨Z591,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3012 57),Z4072⟩,⟨Z802,Z2049,Z3384,Z802⟩,⟨Z1201,Z2346,Z3632,Z1201⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2767,Z3987⟩,⟨(R u78 Z686 78),Z1749,(R u57 Z3111 57),Z4139⟩,⟨Z982,(R (R Z2140 u44 44) u58 58),Z3437,Z982⟩,⟨Z1226,(R u78 Z2374 78),Z3713,Z1226⟩⟩,⟨⟨Z460,Z1539,(R u51 Z2824 51),Z4015⟩,⟨(R u71 Z739 71),Z1853,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z739 71)⟩,⟨Z1080,(R u107 Z2252 107),Z3512,Z1080⟩,⟨(R (R Z1335 u82 82) u89 89),(R Z2432 u103 103),Z3827,(R (R Z1335 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨Z184,Z1423,(R u51 (R Z2615 u49 49) 51),Z3875⟩,⟨Z548,Z1595,(R Z2911 u128 128),Z4048⟩,⟨(R u78 Z787 78),(R u101 Z1936 101),Z3324,(R u78 Z787 78)⟩,⟨Z1182,(R u37 Z2294 37),Z3589,Z1182⟩⟩,⟨⟨(R u71 Z330 71),Z1439,Z2691,Z3948⟩,⟨Z597,Z1638,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4078⟩,⟨Z876,Z2054,Z3390,Z876⟩,⟨Z1209,Z2358,Z3651,Z1209⟩⟩,⟨⟨(R u1 Z392 1),Z1527,Z2793,Z3995⟩,⟨(R u78 Z701 78),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u57 Z3118 57),Z4151⟩,⟨(R Z995 u28 28),(R Z2165 u105 105),Z3446,(R Z995 u28 28)⟩,⟨(R u57 Z1239 57),Z2385,Z3756,(R u57 Z1239 57)⟩⟩,⟨⟨(R u78 Z479 78),(R u78 Z1543 78),Z2860,Z4019⟩,⟨(R u71 Z746 71),Z1861,Z3211,(R u71 Z746 71)⟩,⟨(R (R Z1123 u82 82) u85 85),(R u107 Z2256 107),Z3524,(R (R Z1123 u82 82) u85 85)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z2444,Z3832,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2072113 ok2072113)
