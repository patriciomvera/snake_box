import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131953475846196) (lf 286725) (lf 286725)) (lf 8707709976289488486540) (lf 1810525) (lf 3227925)) (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396180759362289686) (lf 1062977070777794724) (lf 3375433)) (node (lf 120409073885339) (lf 1613893) (lf 139104127393965) (lf 3416479)) (node (lf 1400995) (lf 1827023) (lf 1711436586065690716) (lf 136349643374616))) (node (node (node (lf 1122439) (lf 138550679928886) (lf 1122439) (lf 1122439)) (lf 35737416622121) (lf 105180088500219139439820828) (lf 3178785)) (node (node (lf 29139004465157) (lf 131956428636256) (lf 29139004465157) (lf 29139004465157)) (lf 104466222637210) (lf 57731273269289) (lf 3424597)) (node (lf 6375612447) (lf 1035941177416278150) (lf 9372026984762365821102) (lf 11274616839)) (node (lf 125906229469349) (lf 8855446076609906966672) (lf 17114833145) (lf 126454307012636))) (node (node (node (lf 756688309946753158) (lf 116561118134336) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849705) (lf 1826911) (lf 3391789)) (node (node (lf 2080579607) (lf 138555109113976) (lf 2080579607) (lf 2080579607)) (lf 139100905971869) (lf 136905372803273) (lf 3514795)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 974931) (lf 14227767303)) (node (lf 127005875298467) (lf 120960776315076) (lf 16712081601) (lf 15302197288))) (node (node (node (lf 1695919) (lf 17046683715) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 1585320401457250336) (lf 3391803)) (node (lf 119307280507029) (lf 9371810785588751483038) (lf 62129722466349) (lf 3408241)) (node (lf 123705863938193) (lf 7315628109) (lf 2039929) (lf 85772107743256)) (node (lf 1044928033423917192) (lf 123709622493337) (lf 3416479) (lf 126455380754476)))) (node (node (node (node (lf 1327238) (lf 102266795671606) (lf 1327238) (lf 1327238)) (lf 3288719399) (lf 68725718605909) (lf 3408153)) (node (node (lf 1812127763) (lf 16912449615) (lf 1812127763) (lf 1812127763)) (lf 104465886920854) (lf 13208400242012188368966) (lf 3539273)) (node (lf 51129237069845) (lf 11953868503918561476612) (lf 69826572574827) (lf 3539325)) (node (lf 29140078370853) (lf 62127843418185) (lf 208915598770268) (lf 94568469331996))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 139103053766869) (lf 3227943)) (node (node (lf 83418980732527781374738436) (lf 15436906598) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916399665325) (lf 66527500509225) (lf 3408215)) (node (lf 10551960966121102983190) (lf 57729796874311) (lf 62129856913457) (lf 12080021511)) (node (lf 30239321546787) (lf 745555) (lf 17114800369) (lf 139648446742556))) (node (node (node (lf 15944059559941) (lf 131954281152576) (lf 15944059559941) (lf 15944059559941)) (lf 106114751766673) (lf 6510338079) (lf 3391797)) (node (lf 84022336846697872777953286) (lf 106115691405487) (lf 8855486620552901755048) (lf 3424615)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 679987) (lf 1867783)) (node (lf 1384489) (lf 120960574849172) (lf 1144052859925168320) (lf 138549740404776))) (node (node (node (lf 3288473609) (lf 15302459464) (lf 3288473609) (lf 3288473609)) (lf 169328347856916) (lf 1892581) (lf 3375425)) (node (lf 7969714099905612644488) (lf 21475369008) (lf 132507057873069) (lf 3506545)) (node (lf 8265006124671624773776) (lf 14832738501) (lf 8121139304) (lf 100065759117336)) (node (lf 10994520702001000833058) (lf 136904298930377) (lf 3547567) (lf 139649520484396)))) (node (node (node (node (lf 2483134469) (lf 12214460470) (lf 2483134469) (lf 2483134469)) (lf 7449468967) (lf 53332555767837) (lf 3522841)) (node (node (lf 29139004465171) (lf 15302557780) (lf 29139004465171) (lf 29139004465171)) (lf 104465886920854) (lf 13208400242012120989734) (lf 3260747)) (node (lf 88521223348365) (lf 125908377247941) (lf 69826572574767) (lf 3441023)) (node (lf 95119098552483) (lf 62128917192777) (lf 69827243663455) (lf 105563585773596))) (node (node (node (lf 40133852274697) (lf 131953878499386) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 123709890928797) (lf 3424553)) (node (node (lf 117110136348821) (lf 17047519358) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021037) (lf 136904835915977) (lf 3539287)) (node (lf 12819095707) (lf 12101532526851584983048) (lf 13577312605488510795824) (lf 12483354682)) (node (lf 56628540153895) (lf 1531274456545771588) (lf 17114734785) (lf 102265856147496))) (node (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030800529) (lf 1008928926708908190) (lf 3522869)) (node (lf 1253401) (lf 106115691372703) (lf 7449960491) (lf 3359083)) (node (lf 88521357631641) (lf 1794255) (lf 991351) (lf 16107044871)) (node (lf 10920688686960707141640) (lf 7986733079) (lf 3195139) (lf 102266124582956))) (node (node (node (lf 82209907429036952849055752) (lf 138551887888456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366241058964) (lf 1892515) (lf 3506497)) (node (lf 972865490711117960) (lf 175926222913568) (lf 139104396091621) (lf 3424627)) (node (lf 2617548835) (lf 14832738445) (lf 8523849851) (lf 109961363914776)) (node (lf 102816082665643) (lf 1008925627771322520) (lf 3211535) (lf 12080144436)))) (node (node (node (node (lf 73735) (lf 15302311990) (lf 73735) (lf 73735)) (lf 16040583343) (lf 68725718556749) (lf 3326235)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 11585104749883086422042) (lf 62129454243913) (lf 3211601)) (node (lf 8117414157133615890572) (lf 1630279) (lf 110620845065368920025317422) (lf 10200743943)) (node (lf 125905692565667) (lf 101553901283135817486237712) (lf 1720444884832075870) (lf 13892812828))) (node (node (node (lf 92919001391241) (lf 12885450816) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526761) (lf 139103053717661) (lf 3244331)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 139101174472885) (lf 132506789388457) (lf 3375457)) (node (lf 35736342749209) (lf 8560262142083443769540) (lf 16175177961) (lf 13422362631)) (node (lf 88859811120685952352403462) (lf 1531274456545656852) (lf 16980582593) (lf 11274936360))) (node (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 53332690051105) (lf 3473719)) (node (lf 1261025489527685140) (lf 140200551866551) (lf 62129722712109) (lf 3285391)) (node (lf 88521223381137) (lf 6241787981) (lf 8523800631) (lf 16912449543)) (node (lf 10920940892388331913224) (lf 1540295949250248726) (lf 3285391) (lf 13892943916))) (node (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 103366241058964) (lf 15906676933) (lf 3227973)) (node (lf 50031738724379) (lf 869299194305052832) (lf 132507057627309) (lf 3187075)) (node (lf 11476967587) (lf 778319) (lf 8523833451) (lf 123155503644696)) (node (lf 59926672416811) (lf 6376087579) (lf 3326223) (lf 116560312827956))))) (node (node (node (node (node (lf 286739) (lf 136351522422836) (lf 286739) (lf 286739)) (lf 8707709974640019669132) (lf 53332555817045) (lf 3211543)) (node (node (lf 1543675923) (lf 16107044943) (lf 1543675923) (lf 1543675923)) (lf 11437512780695877238806) (lf 1892455) (lf 3424585)) (node (lf 119857371906203) (lf 46734412161093) (lf 8855504637150434525356) (lf 3441021)) (node (lf 1351717) (lf 1958095) (lf 208915598884972) (lf 138548666662936))) (node (node (node (lf 1237127) (lf 139650191573046) (lf 1237127) (lf 1237127)) (lf 62125695688745) (lf 105181121531399715726917660) (lf 3178789)) (node (node (lf 46731190509573) (lf 136354475212896) (lf 46731190509573) (lf 46731190509573)) (lf 855787295844155546) (lf 66528037642313) (lf 3490133)) (node (lf 2080595991) (lf 126457663250566) (lf 1974385) (lf 11275395112)) (node (lf 125906229502117) (lf 696403) (lf 17114833137) (lf 131951865233436))) (node (node (node (lf 900803498022609030) (lf 123158187999296) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751766697) (lf 6510338139) (lf 3178801)) (node (node (lf 3691192343) (lf 139654620758136) (lf 3691192343) (lf 3691192343)) (lf 139100905906333) (lf 136905372803241) (lf 3539297)) (node (lf 53328528777233) (lf 8560262142083443753096) (lf 974899) (lf 14228185172)) (node (lf 127005875364007) (lf 990910679573102740) (lf 16711950529) (lf 126455112319016))) (node (node (node (lf 927837191354318982) (lf 13422420040) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 1585320401323032608) (lf 3440955)) (node (lf 119307817394327) (lf 9371810785588483047582) (lf 68726792233005) (lf 3441009)) (node (lf 123705863905425) (lf 14027432133) (lf 8121139304) (lf 92369177608216)) (node (lf 1044931881915957384) (lf 136903762026697) (lf 3449251) (lf 131952938975276)))) (node (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 68725718605853) (lf 3424537)) (node (node (lf 1220629) (lf 16913129596) (lf 1220629) (lf 1220629)) (lf 12752183462) (lf 13208400242012188368934) (lf 3162443)) (node (lf 10478164982626875818004) (lf 117111747322053) (lf 62129856929839) (lf 3359103)) (node (lf 29139809902597) (lf 44535388905489) (lf 16980353213) (lf 98966515908636))) (node (node (node (lf 22541129293829) (lf 123157785346106) (lf 22541129293829) (lf 22541129293829)) (lf 35737416605713) (lf 121510733455517) (lf 3260711)) (node (node (lf 99516339658901) (lf 16107995248) (lf 99516339658901) (lf 99516339658901)) (lf 103916399665309) (lf 136904835916005) (lf 3424599)) (node (lf 10805829783) (lf 44535120453641) (lf 62129722695761) (lf 12080701492)) (node (lf 56627600613411) (lf 679955) (lf 17114800353) (lf 94569274638376))) (node (node (node (lf 24740957888517) (lf 136352327729216) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833297) (lf 69825498701855) (lf 3424565)) (node (lf 100615985504407) (lf 106115691405471) (lf 1925227) (lf 3457383)) (node (lf 53330676293657) (lf 1695949) (lf 1666398940255895602) (lf 1867911)) (node (lf 26940786663461) (lf 990910679573102740) (lf 1144050660901912768) (lf 139649252048936))) (node (node (node (lf 5435957257) (lf 126457259802696) (lf 5435957257) (lf 5435957257)) (lf 1387137825643986964) (lf 1925349) (lf 3408193)) (node (lf 972865490711134356) (lf 21475368992) (lf 139104127639781) (lf 3539313)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 991336) (lf 102264782405656)) (node (lf 10994736874783114616866) (lf 136904298930329) (lf 3178761) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 13893025846) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 68725987057741) (lf 3195163)) (node (node (lf 46731190509587) (lf 126458065109076) (lf 46731190509587) (lf 46731190509587)) (lf 1531963) (lf 1071984270166769830) (lf 3293515)) (node (lf 8117288054694580748428) (lf 116561924391109) (lf 69826438324327) (lf 3473791)) (node (lf 99517145063587) (lf 53331750363153) (lf 14093884496544902529118) (lf 10469531676))) (node (node (node (lf 40134926016521) (lf 136351925076026) (lf 40134926016521) (lf 40134926016521)) (lf 62125695639569) (lf 139103322218653) (lf 3457321)) (node (node (lf 98966516727957) (lf 131956831289446) (lf 98966516727957) (lf 98966516727957)) (lf 139100906021021) (lf 136904835915945) (lf 3490139)) (node (lf 12819095703) (lf 12101532530700077023240) (lf 13577312605488242360368) (lf 12885426183)) (node (lf 56628540137507) (lf 1531274456545771540) (lf 17114603713) (lf 105564391079976))) (node (node (node (lf 1187975) (lf 14227767363) (lf 1187975) (lf 1187975)) (lf 8855301943827497320592) (lf 1144037465621381278) (lf 3359031)) (node (lf 18143619768341) (lf 140200686117047) (lf 13355992209000642732074) (lf 3178861)) (node (lf 106113677910173) (lf 1925327) (lf 8121147447) (lf 16107233392)) (node (lf 10920940892388331929636) (lf 7986536471) (lf 3227907) (lf 105564659515436))) (node (node (node (lf 11879456909) (lf 139651399532616) (lf 11879456909) (lf 11879456909)) (lf 12617949348) (lf 1925283) (lf 3522881)) (node (lf 1269787) (lf 12953575601) (lf 132507057823917) (lf 3539315)) (node (lf 2885984291) (lf 15906480269) (lf 8389615723) (lf 10201194520)) (node (lf 102815948431523) (lf 1794139) (lf 3244303) (lf 109963242962996)))) (node (node (node (node (lf 188423) (lf 126456051843126) (lf 188423) (lf 188423)) (lf 8781505959783715651750) (lf 51132995575837) (lf 3391773)) (node (node (lf 29138736029701) (lf 139652204838996) (lf 29138736029701) (lf 29138736029701)) (lf 11585104749883086422042) (lf 62129454243881) (lf 3342673)) (node (lf 1302559) (lf 6912811079) (lf 110621361578709332567638062) (lf 10201653272)) (node (lf 125906229436579) (lf 101553901350691461298487312) (lf 1720444884563640414) (lf 116558702215196))) (node (node (node (lf 110511187435657) (lf 109964048269376) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783085) (lf 139103053652125) (lf 3260715)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 106115557073053) (lf 136904835899593) (lf 3408225)) (node (lf 53330676293663) (lf 7969930299079227113608) (lf 16175177905) (lf 13422878792)) (node (lf 100616656707747) (lf 121510599237829) (lf 16980517089) (lf 13892911144))) (node (node (node (lf 1433735) (lf 16107044931) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 1585320401457348688) (lf 3506487)) (node (lf 1261021641035644936) (lf 140200551866543) (lf 68726792478765) (lf 3309935)) (node (lf 106113677893785) (lf 6241755205) (lf 974951) (lf 16912539772)) (node (lf 792726454291169416) (lf 1540295950055555094) (lf 3293443) (lf 116559775957036))) (node (node (node (lf 11879587985) (lf 1867855) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 15369543845) (lf 3342661)) (node (lf 10404368998033204142098) (lf 565315) (lf 139104127590605) (lf 3219847)) (node (lf 1351843) (lf 909391) (lf 8523833435) (lf 15302066200)) (node (lf 11068532859376786292772) (lf 104576584825608357357961242) (lf 3457297) (lf 123157382692916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 68725987057755) (lf 3277079)) (node (node (lf 1812111379) (lf 16643981391) (lf 1812111379) (lf 1812111379)) (lf 1396180759362191382) (lf 61029942616135) (lf 3457353)) (node (lf 119859250970779) (lf 46734143692805) (lf 1957999) (lf 3473789)) (node (lf 29139809902627) (lf 1712209) (lf 208915598884956) (lf 139648178307096))) (node (node (node (lf 1368199) (lf 105565599039546) (lf 1368199) (lf 1368199)) (lf 62126769446959) (lf 105181121517887267174711324) (lf 3227941)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 103366643761306) (lf 66528037642281) (lf 3539285)) (node (lf 6375596059) (lf 1646665) (lf 62129856946257) (lf 11543085063)) (node (lf 1026915284316102818) (lf 6107603027) (lf 17114833121) (lf 136349911810076))) (node (node (node (lf 900812294115631238) (lf 15302393920) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318390276241) (lf 69825498701915) (lf 3309873)) (node (node (lf 3691175955) (lf 139654889193596) (lf 3691175955) (lf 3691175955)) (lf 9298023808194401632412) (lf 132506789159081) (lf 3359079)) (node (lf 53330676293661) (lf 745549) (lf 1007699) (lf 15033171975)) (node (lf 8486285992611741450374) (lf 120960776315028) (lf 1144052860462170304) (lf 131952670539816))) (node (node (node (lf 1187857) (lf 116561655005256) (lf 1187857) (lf 1187857)) (lf 29140480991253) (lf 15101304993) (lf 3522875)) (node (lf 119307280507017) (lf 1581121) (lf 13429734148749316948012) (lf 3457393)) (node (lf 123708011454617) (lf 14832771277) (lf 8121139304) (lf 94568200896536)) (node (lf 1044931881915941000) (lf 119311307448473) (lf 3482023) (lf 136350985551916)))) (node (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (lf 3154468903) (lf 53332555767885) (lf 3473689)) (node (node (lf 29138736029715) (lf 17047347326) (lf 29138736029715) (lf 29138736029715)) (lf 12752183446) (lf 13208400238713586106406) (lf 3195211)) (node (lf 10478164982626875768844) (lf 125907840344261) (lf 69826572574823) (lf 3383707)) (node (lf 29140078338053) (lf 62128917192781) (lf 139104060407996) (lf 100066027552796))) (node (node (node (lf 22541666164741) (lf 15302344762) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446957) (lf 139103053766813) (lf 3375401)) (node (node (lf 117108525703317) (lf 16644866168) (lf 117108525703317) (lf 117108525703317)) (lf 139100906021045) (lf 128108608659625) (lf 3473751)) (node (lf 12819112095) (lf 44535120437257) (lf 62129722695729) (lf 12214255623)) (node (lf 30239724216359) (lf 1744981) (lf 17114800321) (lf 98967321215016))) (node (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 8523604059) (lf 3473717)) (node (lf 86871620378758) (lf 140200686117051) (lf 7449976939) (lf 3506535)) (node (lf 53330676293649) (lf 1794253) (lf 8523817079) (lf 15435874311)) (node (lf 57727112241189) (lf 7986733127) (lf 3162371) (lf 98967589650476))) (node (node (node (lf 3288604689) (lf 131954818023496) (lf 3288604689) (lf 3288604689)) (lf 1387137825643986964) (lf 1876131) (lf 3440961)) (node (lf 972861642219094152) (lf 175926222913568) (lf 130307900350637) (lf 3359091)) (node (lf 8265006124671490523280) (lf 13758931085) (lf 16712016089) (lf 105563317338136)) (node (lf 10994736881380318601250) (lf 136903761928345) (lf 3326217) (lf 102266661453876)))) (node (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (lf 11745452199) (lf 53332555702301) (lf 3244315)) (node (node (lf 46732801122323) (lf 131955623329876) (lf 46732801122323) (lf 46732801122323)) (lf 1414197357163462698) (lf 1908841) (lf 3342667)) (node (lf 8117414157133615939732) (lf 125358017413317) (lf 69826438324271) (lf 3506559)) (node (lf 125905424130211) (lf 62127843385361) (lf 1720444884832141422) (lf 109961632350236))) (node (node (node (lf 40134926082057) (lf 138550948364346) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446929) (lf 139103053717709) (lf 3522857)) (node (node (lf 116558702772373) (lf 136354877866086) (lf 116558702772373) (lf 116558702772373)) (lf 106115557138605) (lf 136905372803301) (lf 3277149)) (node (lf 1318945) (lf 12101532530700077006856) (lf 13577312604388730732592) (lf 12886007872)) (node (lf 56628540203047) (lf 1531270608053633044) (lf 16980582641) (lf 11274838056))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 3691421747) (lf 1843297) (lf 3408183)) (node (lf 18143619751945) (lf 105015911309487) (lf 1941613) (lf 3309933)) (node (lf 123705863954589) (lf 128657491869900) (lf 8523800679) (lf 16643981319)) (node (lf 89464347790445215167578120) (lf 1540295950055653446) (lf 3252619) (lf 109962706092076))) (node (node (node (lf 10805715081) (lf 14227767375) (lf 10805715081) (lf 10805715081)) (lf 12617949332) (lf 128658297356450) (lf 3547567)) (node (lf 17044376608787) (lf 12953575585) (lf 139104396091597) (lf 3252619)) (node (lf 2886000675) (lf 663631) (lf 8389615707) (lf 13892780056)) (node (lf 129205167038635) (lf 6376104027) (lf 3260687) (lf 12080242740)))) (node (node (node (node (lf 319495) (lf 131953610063926) (lf 319495) (lf 319495)) (lf 1450033) (lf 68725718556701) (lf 3522845)) (node (node (lf 46730922074117) (lf 15302656096) (lf 46730922074117) (lf 46730922074117)) (lf 855787295844155546) (lf 66527500755017) (lf 3375445)) (node (lf 2214846491) (lf 98531217785703672605851654) (lf 140203773452463) (lf 10469212167)) (node (lf 99517413531813) (lf 123709085556937) (lf 17114718399) (lf 123155772080156))) (node (node (node (lf 110512261177481) (lf 12885549120) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849709) (lf 9298167940976811344028) (lf 3309867)) (node (node (lf 1677910035) (lf 138554572243056) (lf 1677910035) (lf 1677910035)) (lf 103915996946589) (lf 136904835899561) (lf 3440993)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 8892402629997261095088) (lf 1105999)) (node (lf 100617059377319) (lf 121510599237781) (lf 16980517057) (lf 116559507521576))) (node (node (node (lf 1433759) (lf 16643981379) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 1585320401457348640) (lf 3522871)) (node (lf 1261025489527685128) (lf 140200551833775) (lf 68727060930637) (lf 3342703)) (node (lf 123705863938201) (lf 7315497029) (lf 7986798647) (lf 17046683655)) (node (lf 1044931881915957412) (lf 12618104422855913029654) (lf 3326211) (lf 123156845821996))) (node (node (node (lf 14027071633) (lf 1867983) (lf 14027071633) (lf 14027071633)) (lf 1396146124410372118) (lf 130307766132933) (lf 3227975)) (node (lf 10404369013426501148690) (lf 581699) (lf 139104127590573) (lf 3375485)) (node (lf 11476983971) (lf 1712335) (lf 8523833403) (lf 126454038577176)) (node (lf 6936768500368374268044) (lf 14832853147) (lf 3490065) (lf 15302295604))))) (node (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 3288719403) (lf 53332555816989) (lf 3375385)) (node (node (lf 3422724115) (lf 16644694136) (lf 3422724115) (lf 3422724115)) (lf 105015642742935) (lf 61029808136231) (lf 3490121)) (node (lf 1286173) (lf 11953832472922519257092) (lf 62129856929895) (lf 3506557)) (node (lf 29140078338083) (lf 53331750395977) (lf 1711436586065690716) (lf 92369446043676))) (node (node (node (lf 1630343) (lf 109963645616186) (lf 1630343) (lf 1630343)) (lf 35737416605737) (lf 123709890978005) (lf 3211559)) (node (node (lf 46732801122309) (lf 139653010145376) (lf 46732801122309) (lf 46732801122309)) (lf 106115557187757) (lf 62129453998121) (lf 3359063)) (node (lf 6375596055) (lf 44535120453701) (lf 62129856946225) (lf 11543830572)) (node (lf 1368103) (lf 5704933395) (lf 17114833089) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 132503030833321) (lf 8523620447) (lf 3375413)) (node (lf 3691241495) (lf 106115691405495) (lf 136904835670185) (lf 3408231)) (node (lf 35736342700049) (lf 876635) (lf 1007667) (lf 15033491552)) (node (lf 8486322024707295297670) (lf 118761551593620) (lf 1144052860462039232) (lf 136350717116456))) (node (node (node (lf 5435957261) (lf 123158724870216) (lf 5435957261) (lf 5435957261)) (lf 169328347856932) (lf 8302034753247350751392) (lf 3350935)) (node (lf 720660063086346376) (lf 175926222913568) (lf 139104396091627) (lf 3482023)) (node (lf 8265006124671624773784) (lf 15906513101) (lf 991350) (lf 98966247473176)) (node (lf 58827831877675) (lf 136903762026649) (lf 3514795) (lf 138550008840236)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 68725987057749) (lf 3490073)) (node (node (lf 46730922074131) (lf 123159530176596) (lf 46730922074131) (lf 46730922074131)) (lf 12282282134) (lf 108203214782563847118569510) (lf 3244363)) (node (lf 121506572230805) (lf 125908377215173) (lf 62129856897071) (lf 3408255)) (node (lf 10773096719422698307588) (lf 53331750395921) (lf 2089087) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 126456320278586) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 123709890928845) (lf 3408169)) (node (node (lf 117110136316053) (lf 16913301628) (lf 117110136316053) (lf 117110136316053)) (lf 103916399599773) (lf 136905372803303) (lf 3490135)) (node (lf 10671579287) (lf 12101532530700077023300) (lf 13577312605488510992432) (lf 12214919222)) (node (lf 56628003282983) (lf 51132995510293) (lf 17114734817) (lf 100066832859176))) (node (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607913) (lf 8523603999) (lf 3506485)) (node (lf 100066162565254) (lf 106115691372719) (lf 7315742763) (lf 3539303)) (node (lf 87046200935750735069642768) (lf 1925325) (lf 8121147495) (lf 15436144742)) (node (lf 26940786663433) (lf 6375923735) (lf 3187075) (lf 100067101294636))) (node (node (node (lf 5436219409) (lf 136352864600136) (lf 5436219409) (lf 5436219409)) (lf 169328347742228) (lf 1925351) (lf 3473729)) (node (lf 972865490711134344) (lf 175926222913568) (lf 139104127639725) (lf 3391859)) (node (lf 1335331) (lf 15906611405) (lf 16712007896) (lf 10201096216)) (node (lf 96218878664867) (lf 1117015867454554312) (lf 3162383) (lf 105565196386356)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 68725987057693) (lf 3277083)) (node (node (lf 29139004497941) (lf 136353669906516) (lf 29139004497941) (lf 29139004497941)) (lf 1414197357163462682) (lf 66528037642343) (lf 3178833)) (node (lf 8117414157133615939724) (lf 125358554316997) (lf 69826438291503) (lf 3539327)) (node (lf 99517413499043) (lf 62128917192721) (lf 1720444884832141406) (lf 10469629980))) (node (node (node (lf 79791760605864921497911300) (lf 139650460008506) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494582086001678942224) (lf 121510330736797) (lf 3195179)) (node (node (lf 116560313385109) (lf 138553901154406) (lf 116560313385109) (lf 116560313385109)) (lf 106115557138589) (lf 132506789388489) (lf 3318163)) (node (lf 35736342749213) (lf 128106595131529) (lf 16175194289) (lf 1105987)) (node (lf 88859811084653856798556166) (lf 12544200348022960848916) (lf 16980582625) (lf 109962437656616))) (node (node (node (lf 1433745) (lf 1867843) (lf 1433745) (lf 1433745)) (lf 3959857203) (lf 53332690051153) (lf 3424567)) (node (lf 10330320810210796666888) (lf 105015911309471) (lf 68727060930667) (lf 3211631)) (node (lf 123705863954585) (lf 5436448837) (lf 1040503) (lf 16644104312)) (node (lf 10920940892388331929608) (lf 1540295950055653398) (lf 3260675) (lf 11543371820))) (node (node (node (lf 11879456905) (lf 14228774996) (lf 11879456905) (lf 11879456905)) (lf 12148048020) (lf 15638241477) (lf 3178821)) (node (lf 32437673631771) (lf 12953460897) (lf 139104396091565) (lf 3449251)) (node (lf 11208532131) (lf 647239) (lf 8389615675) (lf 116558433779736)) (node (lf 1417261) (lf 6241869851) (lf 3293455) (lf 13893009460)))) (node (node (node (node (lf 581639) (lf 136351656640566) (lf 581639) (lf 581639)) (lf 35737416622125) (lf 68725718491165) (lf 3522847)) (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 104466222637226) (lf 66527500754985) (lf 3391829)) (node (lf 2214846487) (lf 113263121064070) (lf 9372026984762366017742) (lf 10470088732)) (node (lf 125905692598437) (lf 132505178546321) (lf 140203706269886) (lf 15302098972))) (node (node (node (lf 110512261243017) (lf 13893107776) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 9298167940976408625308) (lf 3326251)) (node (node (lf 30238650343447) (lf 139654083887216) (lf 30238650343447) (lf 30238650343447)) (lf 139100905971885) (lf 128108474212521) (lf 3490145)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 1007735) (lf 1695879)) (node (lf 127005875314855) (lf 119311307415701) (lf 16712081633) (lf 123156577386536))) (node (node (node (lf 1695903) (lf 16912449603) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 12986944728738600452128) (lf 3359035)) (node (lf 1261025489527668744) (lf 140200551833759) (lf 68727060930605) (lf 3375473)) (node (lf 106113677893777) (lf 5167947789) (lf 974903) (lf 17046757502)) (node (lf 8560081976655523119240) (lf 136904298930389) (lf 3350935) (lf 15302230060))) (node (node (node (lf 14027202705) (lf 15435874383) (lf 14027202705) (lf 14027202705)) (lf 1396180759362289702) (lf 128108474179749) (lf 3342663)) (node (lf 102815008792731) (lf 680003) (lf 130307497500845) (lf 3391869)) (node (lf 1368227) (lf 1695943) (lf 2072701) (lf 131951596797976)) (node (lf 8707709976289488486564) (lf 122060556427418) (lf 3178773) (lf 126455917625396))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17962f28632951f06fc14546318dee18c2546c1a304f12a2e04c8a769513256c2314a878b6e229a542c1d915070bbc47ac8f50c612a061c8814b066a0bbc47a868294ff0e44231468f8d1e0d22491c13d05d51a7e491869e94fb0b043d44a7b8296036253cc23105e129de09f8a7294eb0c041dc4a73806a037a538c09f076915a624e856894df06ec14546918d6a17661a485d90d2129b60d3848c840b013c1024105825e0412535c6c10c1d29a614780b914cf0364532c2e714c723d430541f5856207d41014a6184ae245252fc4a707220cca52ec55d036209fa52dc22d09be15dc2c1890505d1296600d801d050525de2a3854312ed295e0a5895f0b05295604f826e8d4f1c343534a5387fa040a2ffc0050152173437c85fe94a306640044a4f8a9a159a385c70b0e1a191a526c8fb0df90906120806289eb1c7c27a4a4b8e3e29262388008948f1e7c522c4690f4113d647c879e89cf139c27a83548d1715342b245cf8b9e1a2c1a44a438a1a111c2cc41b3836a06cc4794a418ae2160a51fc6f70e0505b62ac850d0936236a0b3c16700aa05b251ec3a307ad166e04f82690a920ed22ccc59b0a7e166251dc57d052928e62a185470b2d28de2b3854d116128d6254856a94671c0c350c6f70d4128c62ac8280944302ac5104a2f83e60a7a516c5470b0928964e9806313d303fc16b82a093a707c451248d993d2274a3bac77511b21dea515c68d069128a60d0877a940b02c45024a2785520a82512c2d5053d288e0d0827694430b0413a48d989fa11ac46c858c943f07cc1524a1d815a281250dc2d70519177e2a185668597177c34a42c985920b2a50cc4470b2d08e611c8062942f02ac13a42db85b60a7a50ac1bd05aa0a22074c0ad01d10f2e18783ca94271c6c49f4a11898e283e1f4856e941b250437e4a0b83c605dc0f2496b92d61b12504c3e7015a03b20ffc1f303fd281e16c828c940b10e41e24a0388e60d52500c19503c127fe25d87c093fb125c4fdc7c113f311a43e149f7857e27d60cb82789317065c4c5461b8e02186a4f9c99904dd27c624b89ef935e1dea4f6c19d048e07924f5c19d131523c6137864991e219224f4c9c1067e0d0418683a0862f0c5c19d49e791ba09da4f2c5510acd278e20e89e18aee16124efc5450b09274e4e989b693bb078c01288dd03c9276e2a9856693b3078c4b681e493af0f8c2b749d58e6a23e442249d386820cfc18583a093a3154c2b4416582ca0fac07749cf837600224e6c54f0ad10b2e16580629397009400449c98d821c1a4e3c213025b04b403149c58012270e0dd828e8c9b179432649c186fa0dfc1a0461d8bd21872393c72711f21f7a11fc23f00c526fe3fe872b11f126f60c982728bc3178435d846293770fb44dcc4c70add26de1a0833f06c60c5a2f1c5e30d7926d620b810c93670fb42b749b187da266a4d7c4690ef926b623487fe9357180c4d4c6fb0c2519063808640934f1d4c00449a58eae00224a9c9530d3d268e20083c49343067413b499f8e5600224cec7c10e4623e24cdc4bb0add266646f866a932f1c9c00449958df618da4c9c77b13231c6c47c498f856a09ca4c6c5670f01262e15f82729213242430d498989fa16324c3c5b70ef126161f683e5112d260e24b856490ef1d0c43b80629303159c44b497f8e6a0022398c731001125f60d082728c77185c36c863a849f093c0f1497b8fde20142dc880292f3223c44d85ab112d18ae36c862a92ef252c174492d89d624b24bac9410d7125ce1b4831492e300244b7c17b04e525b60bb800892d71c3436f496981b2194c386860692cf143c283896580a20d242f886fb0d19258e145828f026603324b0c4310789257e48282f091ff23fc174495d88ba256e33886bf8d821afa23fc56d08fe0f1a4acc3e70add255e22e89558dfe254e38086ba92a3240c370494f92821b7a4a6c1a304e5252e494859492730bbc494c9290e1519ce33989390b2d1b2637b86c88cbb17a432e49498822051422e49478b1609d24a2c8f704ed250e0a282ec92831c34385493f91ba09ca49ec6c90dee1c421ffc10107fd24ee09e82f0927317a438b49378e22195e37b8656926b06fc145849308de0864290493387ae24c6388892f8dee1aaa496c4fb06a924ae234886a92531c3433449278bd21942492c64912471c0430446ed8a961614376870d0df924862f3864e923f10742c2491d8dda152a48dc0b104f124661558278922f013410245f980a2177c2fc49158312099a040c04d0101244e04582749223052c175490f91c61c0a2f3c5e70d45243612b82689217241417549098e0219aa483c14b05d61614482c66b12071c0437f49018e1a1b1247fc27f11fb19a447dc70d0ca523e6236800891ef066c004447582f611d247ac6f70cd923ce00280510ba21bec2f848f18bc219ac17345d5800a174e2ea85d291df095c13348ed84aa099a475c25504d123a62f4867291cf1c0434f48e5800a0d242e986f50d1d238e2f1864a91c315dc2c145dd800a177c2ee48df8e0219220b0c051046e17bc37c864282ab05840aa806291bb064c004417982f2002246dc1b109152366216843b06a9235e063844907ae152414048d5871a105423148d3880e110c22e48d19036125c40e48cf861e0f02466c8a91197125c45548c98fca22ec463c22d05d1) (q (ReplayFast.packedGroup 6 0xebc2314b5d84ba2abc5adca8b0fba1f8c5acc14b14f12a2e11382e88c1704fc208860b15152d5e3b3898b0dc92d4e12e8ac894572d4c5158b559182200c558c98b134928ae51587830ed616dc2d085b50ef21e143bf85590afa08c4174866912822862515ca2b0f1e20d409e85b70b4216d44158831082208c417786710d7e2c6c22e4a2b84ba28ac3d385b70b6a1e743d1814b04622ac25a9c8290eee28ac3cd4a5f806a297a5a8c41116252d3e2dc876c969b04f45594b4b87f2174a5a4c5b90b6e210a5a3c4bb115d2d1625d8844968720942dc88349573184455c4b41896212ec4544b3d844e0974518caaf05d128ae12e8917955e248a46bc03505e21d0e53180de8e3f156413f470d8f721ed44794701844a135c4b246fb855e245a37cc19103760a3c14580cb05aa018c01c824503b51bde12a86f504d2237c32a42a784b2096c2ea42a386de0dac1e4429d81fe0b5c151424985b20a7a11dc2a704760924164829d00c50ff61fe82a48deb095414046f384aa09fa274c20109d20d52378c55f16791bbe3a380088dcf1d6c00446e58e36002236cc72f00111b463a180088d971c7c00446c18e96002235bc75f00111ace39180088d5f1cec00446938e7e0d52333c73d00110dfe013800886470dfc191431f86fe0c7a190c37f06410c761bb82fd0639186633386188bdb199c2f643498d6e0d22028c6b700a1001635b80048baf1b642eb46298dea18a2312c6f50c49180637a86008cfb1bd433e46758df628aa2e8c6fb0ba117be37c85ee825319d409446358cea18d22fdc6f70bf51a0e37b86828bef1c042fb46618e0219821fdc6c107f517ce36085f28d0f1b0435746858d821a1a038c6e700e118de37386e48c3f1b9c36545fd8dce1a12269c70d09a5152e379854a8bf71bc42a545f78dde152a269c6d109a50fee35983fa86931a4c1a441298c3e04a2038c5fb00e117ce2fe807080a317dc02845ef8bde01422edc5f300a100162ed80048baf175c00245218abe235a28fc37b0c6d07d627781f48a37097451841b9803a06e2064c01b019106de00e81b68a330dec28d439986ea0e62183c2fb060d0e861bd851886130bec1844037803200da18ec01f06390e6e1ba839a808b0084022404180420102021c02100850df61be83a0819b008c06640cf8046033a0e2c0250389071e01281c687070e0c28f4451870614821c0c38108a1114e1c0845294a7043c5294b3f955a161259ec3a301860f5a2fac5f500a12b8e20e8ae29677103c2c24b3984b609640c585d4938f027c48645d18ba2001248ec6610e021c3a332c08b0229197e33a86648c471c3432f407b80f6271a2e6c005031e173437c8622847b092c11e80628daf191c346c70d123918fe04a88f2810300ec04044ed89fe13b41aa45d381f600142e986148c6f0d2428c868d0df61b5a165c1eb06920b2c31f46138df6184c31b80fb000607aa554caa904d10dc61b7837104012cde487826e954f2a9c2c246c58e1a1b142444b35804600941444a3f8a9a194a325ca3f0c95260e2a78982944b0abc51242cd859a0a7a599c44f089a2592598c1a703c518863108050864f116c19383d4840b081418984808c4317bc37c8620965f067c2404ae3814a2b8a596c0a512192cae2b2865313f92ca62b88584964f11a43f045f58db217d2592c4a50ad52c8e0d38b218a0a124a58fc25514b928fe51f89e0963b0c041c2831906792c6e4158447106d02061cf8080963300a40764b1786021202328c6750ca223aa58ac4690f812c4e1d183b296232064587c46910352c363a7800895cf0c645734b0b890a0f52584c8b3160f11a44554b05892e128c4354b0388d222c2580c4690ef50b462348844859f0b44167806295cf0c0419c44a983121f0224ec025004e124a126c24d095212743e1424d8f6e127c435423f849a08fa16fc2dd05be018a4e4cae710891a8e35189c90b112bfe2c2854507612bf64ed881895f70e8c1ec4af989be22aa57bc02300112bd6234881895e70e4429a49d980722762329c4a50ac910fe234889e887b1c343298a5d15dd0d3621f834d08792bc614581bd00c6032c1464aef913e2bb6234889c95d706fc1474ae395c609a2574c4691165177e2ef826895cf11a44234ae58bbe159c134853f15c7192c51f858495c306440f981fc95bf0ea422183d495bb15c42cb4adb809a056408c4ad98df2173400246798dea19e256bc1bf007e078a1a1c3ed098e00fc1a146ab88ba178e2f186aa95ab22e42ae88228dff157c41145e18bc21bfa316c48d120218b2569c26915a324841d94acf91d20baa566c5771597105c2c246958d2a0d22564ca9d158f23f41754ac5813e183a561c56f09821722560ca6501b9183e06f860f0d82193c1344abf8ebe23e44584abd87260cca096c28f051a085c0964abb956a28cc2c24ab98d7a118a55bc3ed098e00fc19f4ab5881e0eca559c25d15630b9c557c8fd15392a960148aa4955b15141d94aab857a09ca554c5490765193652a86338c9a18ca553ca3307652a960d381d6954712f44584aa18b06254429a4a9f8376258a54ec0c30abe0a0214ec0ff05392a6e18d848c8c17182c37b86bd14fd2a664e4860e8c231bdc30545e98bd218422f8c5f100a1249649280de952f02c413a4a958cda195c52e4a93809e080a548c4bb1161) (ReplayFast.packedGroup 6 0x226c44a823117062b1644983af88d22242000cb7f075e00020fcc1f9147529d60d380b9051d298636b890c924306243ef48378036006406d48318c9224321d7c09f0b7216dc2da83af10622124450882f921a052c36bc99905d50ebe2dc83af0dae20923e9c2c30b191b5e2dc86d704521f4c12b8845074620ba36bcb550afa2d242dc86d7108a125425d84ab1076211c1c88b868daf16e4422825716922d542dc83a30aae111c36b882f0fa6298456286470c9e00a401a86a70bce1afc41d83d514e22c74230482f969216e44178791167a24845c546d796922d542ab83a304ae15f42dc813f0f2220bc3e986d714c120be1618988875f16842db809f04622e6441583af106d209e33489410b310ebe0a5823114ea20b424a84bb0956209c417850d075d29d604f823102962e74416898909fa0b0c47882f10f1e060c33584110902239c53a4b9d8fa22e6e0c488f097332dc44864b978732173c34b4b93896a21125c6c4bb0ff92df6286831b0ab61b3c2444b5b8c6a17a44bd4b1b84620ba24bdc1d903ae060c0d38277051e022c05c80da91eb069c409c28b051e04cc0664345829604f43ce40d590260d52000cb7f0b7216dc2d085b5000220c442488bf114215f4419871711d20d145ad40018b4216dc2dc800116fe035440488250fda20ac41b823102962c6c2ab882d08d220bc24d88f505820bc43c7867108221afc22e48f5829609cc13a818301161ba405c828f034e0bbc47a81d28dd30e8c53d83d70d4e181a339c17703890ebe1c885330dd61b8c37485e9075d03562dc800101aa202c5a48b5512f615f433988470aaa143422385930e2a1a1c51e80b9051a0a3c10b81c502ee2df25c5c09908220eca339c5b905a103565bf8231171619cc5c98b8d01a929f610b81c481ab08c42d085b701aa29f4334849b1282227c45c8b958afa20ca5c9c469046216842db80d50cd225044588b918afa20cc44e46738b4216dc3fd88070afa155c223867301a92e360c18b7d96fa09ca53ecb8d046216842db80d50cd219b44a086110c62074c0d3828f01722e445c788a714f6022c04c8a7d04e92e4644f8a7b0116026413a82c10f412e3e2be85a6971b08c42d088070ffe1554286857d0b2a24a406ac5b50b6e2d6c177814b01a92e2e11885a10b6e205c411814b0afa0bbc33489410b4e2c425bfcb7f0ed52e262c9893107a92e1e28685330dbe25042d34b858806103434a4b838afa2e0617489290b4d18fe0a68185031618fa5bfc5b90b4216d43b687850efe15f411882e90cd225042d389ee96fb09dc5bdc2c101692d0e28885da95132a241764a198a1219d2419c557143116ee258856e8b4f15542868594800300042d387830b7620d233fc469116d16ee460884d04ba16b4462857d0b8622942ac85ba8b4f00042d38b431065169e000867f0b4d2d8e45a85bd88d222b22d3c84b0b4e230c2de8b6311752de6222844b12c92dde017814901bd2d8e12e857d115a2d8c38b865d14ba2d3a5bac035094e07625b1c5590b2a14345a7c469116919fe000867f169d0e9e1d383b296ab16e42d0884e8cff09742dc8b490b42213c2f2c5590afa16ee54e86570e222862000c0011182225c3c088330bca027c48688df0cd60ba41758231029622ec2dd88a28bcb0004419825d0f0217945b187e48bcb2d54000c0010bca22643c18835013e243446f866b05d20bac118814b117a16fc45245e58bca19fa5b9c22716e3237c33582e896d719ac17545e584aa17945b58b71167a24543ed4b7191be19ac54582e904622dbe2da87e296d71d944c3ca8b122f19ac46f89148bcb095448b85e5130e2cf43cd809704d12cf604f8268930f237c335892305d208c431dc5b50f45179648b81f704aa041c2db85a10b6a179444d8b6b0ab215f433488fb0c46250428d86f314760a5c2cb8595017602fc0d681a909a20fe407d863b03d5179612a809f04d21794323491784aa1ddc48b8761014a09a446f866b05d605144c3491784aa0b0c2d085b50f0a1dfc2be823105d219a4335862311be199614b826901e61992000c001106a201448b87e7167a1e0a5b6cb5f116d2a0601a8231094e2a025afc469115d2d7625a88ae922f09743c18b57122e1e9a5abc2bd0dce28ae0cb82728c1b17f4306400196ba28ac000867f8ed616dc2d085b5105620dc418814b04622d7a000c00116ad179647d8b66868b200414dc98b134d03563fd898b0ddd00062da85a10b6e07dc5b386550cb2196c47d86570cc2239c2f285fd14d61a1c334871116d600044538b59117d000612e81070ab215f42ca859706f600040a5844b088a0bbc117822104621d4402885f50c7a185c06a829b09a207ac0b789a681ab03ec04280bb01b100061bd857d0ab21d1442a88a104621444286850905de04e40a385ef00a217e433b863d0cfe000434a83a301860f6418e8035094e0c0c1c48334800309741a283f507f20a6c0f58001035205cc0e8803501aa0c1c1dc4b6b911e2d6444a4b698b1a13f44584b6784ba2a725b2c38d12c90016002863d03d528ae5158b5c875f1a0c35f83ae96c72abc5454b618b6a20025aecb5d0eca1dac11382e90cd225042db87790b421e142ac857d14312d762db85a10b6a2d743e8882b106e089c0a58b5f85de19a447d8941153a2c6c51c43af806a129c1c88a73066a))) (q (q (ReplayFast.packedGroup 6 0x2ae406f4cab89be1622654c40f15a3027c56887090e06249c3508aa895a3027c5168585167a15145684ca794da0a3a652c5f10316061412d85d099470ea422685570a1a0c6c5c44ca18936143c2994c9f898e275a64dc4d719353276112870112ca326e2b98582993314442848964967309bc59c8268992f0e8c55dc40f1575255e4ab858494c70bac53180dc92ab25542c24c958966124a632cc650d7519363268b74992714340d78c918b4e123e49e848e991f020c0644c8d89320c6c19943278d7e0c9c1d84c8b8bc60f52644c0af034609da643c903078a10042c24c85815e09da1b4c50d186d0c4e18984fb06d21632641c39108c125a64b486f498e3319c488482f8a1a1222371c66d0d7a1b8c38882ef0b3220cc09d814d0a2214242bd8965105e2d941b0845a8cb7196c32b86870e2231c24adc95b08c124ce14780b912661662625c23505e114c61778c4b0a61254e2068303076a254c1d84c7b8af231ea640c3a307a931fe05c80ee98fb05341784c7b8af625925b2c39716c931e60618c77953a15241eb4c75844e0b9a53bc09714ed31ce48886690d4e2504638c3d70a8a20ca4b5c96b0a6531be2308c6d92b60bba635c391094e14ca634c145014a0bc4633c99904d1319647383b292d725ac2444c3189121b3436486870e220f542a28c3098c71044630c3a307660f5447386a898bf027c37b4c5d89de0d5234fc13d07661a7c06c4a9584622a541744c5b833609ca46bc14b0462235a62cc17f0ade07740f083e300ee010a62bc13f01b10efe24083bf0add30f618d8c3c98ab1a1c3664b7584622dd24b9c9730789314e1f283c698a304ec1754c4f85da313629a8c4b8c6e19ba3a1c9050b05003604d88f105e200343a14b5d802a29c2120c2510481182e30587c9097a22ba5a3c19d055209ca2cdc8df11ce166a305cb5d117a182c2e1884d18462d1c4384c49851e069c177848b0c3e19ba611cc230c2219b449d4c078316301a33ec67d0d1d182e45788a5096a12ec25e88bd10e2182c3e44c47815a0f12622c1b114ba123c621c61f0cb131062a38594817b030405e88f2987f097c13085d0987b12842ae81b1091a1b3c366865d0d0e29742a483d498770c3c1e34c3992be162261bca4112a325442974a338b0a28cc5894c35857a09cc619c1970da130c62ab84470b2530be2c1890f04cd30b60d18aaa98572ff43ee8bdb97b609ca614c2970112309e14a8297099e03ec612c6190d29308e04c813d14e5283e25d8a0e98431a1c32d493b846224ea4b3c5350a5e0e5c1c68966983f103c60b4c1d881e0e8c2ab8447156a0f5c069845c8bcb09742f24c1b84e630660cb89a6920f103c4834c178aee052c118895f0b092ffe43c8bfe982b11a4609c46d1619049e08f812708b9047608e82ea98230fd456e4c0f903211b436c46678cce21ea08ec11d052d3036105851e981723a4545466788da199a604c44f12c91cc6416846d0e61301e2f881850ba1301626685948dab13941a486d497ef2fdc44e4c038a2a1652600c75110b625925ffc74510aa25925fec79d057a1f725fdc46d0d6d2fe623689a697ef11b43774691915622742d788b088431a442104bf582460a5a5f9c41909ba16025f8c1a30336265a5f7c2ff05f60ec25f6c837178e25925f5c22d0f552fa60a385da97cf052c177488b91160d525f2c46911252f2e4d687fc89ef13dc5e54be38fc613c43ef4be1854e1a3a417c535105e0e5c2f84bdf828a0baa1d2c3a50766108e1ad842297bb074c00681d68a1717442ea85f10a161a3a5edc1a311392f66201845c97af23a44884bd58036006406e42b985720b043c84bd386ea0dec2994bd186b20d5c1dc4bcf857e0b043c44bcd91d22c6a5e5c4fd115529ae535867105d52f261ba837908c10c1e1c88306876b0e34206845a86b70ecc1ad83b48847176435a8422978f0bfc17d83b4800327940004bc582720baa5e1c22105d12da65b487e8978308bc5dfc14705dd17ce09c812701b10e961d283f5076505260a485f2977b04842cb4bbb86f60de42c94bb985fe1a322f9c02f04660e5c2f94a198afa112c2cb482f8a6a14bc1c68a1880cf15f42888594800300043d887bd0f921f1c41780670f5d1eee3dd835480cf1d8c3da87210f7216e42db85a10b6a1ecc3df87cb0f8a052c033862a976f1c4c30f8488976b17ec3884b79867e0ce403c804080cf15f42ac814b04ba026420889230cd219ac33888fb0c46250430d86bf04fe28ec2cb8595021a2354231821109a2019c5bc46e98ab2030c22386e88c5715f42ac825d05d619a447d86231282146c13f8a3b052e2e3c2cb8595017602fc108817507f203ec0db862b0c2d2ece04f8a60976316d43e2482f8f6220bc3d687bd0ec61ec42dc85b70b421ecc3df87cb02960e8c5ca84470aae1c5434386bf07ae117405c8411051e1e1c160827302ee1aca417c5b9105e1eca5d7c4b50f8120be3de8763013e20ba5d6c66b122120be2db882f0f7d00060008ba497572e545d4c92905d52e9e01a897a974b22bc23686e697470fa42dd4b9984622e62579c4a715e500060008b7e974314342aa8592973f05ec4d24b9d89e222b25c3c4f70b192dfe58e88ac929f253c29744eb89d6163258ec46d134900060008b1d10512d264cc82669063025c09e8830963b16e42d085b51082) (ReplayFast.packedGroup 6 0x22c46cdc5a911552af60198abc9b331f146b187ca9b2f237c4818a2d04d1365605082a6943f0abc0808a1e919f0f8c46741b98c4e06e26c9c18d054d36460cd86d89b1f12d440c4d8d8c6a07626c5c1010541362617586690cd6250446f85950a86099a6c3c417028a111c66d4a33883a28ca6c2cd4d149134ce0558d329b0713044eb4621831606142ea414f8c42053a6c0c5090749355e51c8a5c95072a0c0eb4cbb80ea077a629c5590de92b4e20880a507462b4a5e3c30f18a5161e2bb858696fb12645be43a5978e0e92604c2fd18111a7e04c869e98e7155c63946f9800e1be265bc40f0ae2161437e8c9d928220ca371c4470dc52f4e11a8c9c92cf2f4c4b343a586f20e92604c3791811142e1bd850a992715546494c73888e31ca62cc17b18b12ed62ab8bb49933155c6ab4b6586f632621bac37516c931e61bc8cb6988b007465d48db8abe31e22aec55d11b502f600d80bc971315746224b3386f22cca4e0c557171123664e088d89947156c3624ca18af6328a600c88318011c36390870c825b35340964a9f800e2a7a111c223194135fe15e8c1a9afb02c43684be381561b9227bc4f717c5221e44383548647009c1914321804e0c820bec17d038935ee24d823103a535e654e865d0a951a7e20e869e8c6718cc1334d77817204d4075400b801617fa62bc0c318ad35d61c88499065d2b1e56386f2949b15dc5264d73832e1ada067c1b11ae5015602a8039019e03ba022c0eb078e03b403a830f008935ce2508282911b22341aa4d719ac61fca6b7cd6310d135b60dd89a488ef11dc1e0431f804e0c7a6b5c74f153e2c320dec1bd05aa0a2a189c313090135a635f8c829acf111c6414d6588d21ff26b1c4990a1a30c2506ca0d171d35861a783149abf3534004404380ee010a6aec393029a118a6adc39308c1356615e8a969aaf111c419854507a9010e02181e082670a3c099828a9aab15c42c94d538e962a7c3604d3b855634ea6a8c9cf051d313e0a58391189d353e4de86e69a930e446a445e1882e05142f04aff91ce240c57f4d3b9a76160a4b9c973078d35360118025051d352e05882769a9304fc20b85e09a8f077403b825298ab06f416e828a8a6f156c2a2848d18aa0f6228ec1bf0926147429b446f8a3a11ba6a2c12f051929b64808a6c939f00944e74d4389be29026a0c301070a00a419e49338aae24ca69fc5550a2e165269ec36706f931960a2841118c934ee2bb87309a73022c13b4d37937a1bba69ac193132d34ce15582748d47026420e86a3076534c615687311a5f24e45ca4d2d855a0a82695c78d058209cc0c986d8976b15f45ca825d176934a63ad8a9f0dcd349e2da88a09a4b064c3774d23917a168445f4d218b6a269a68fc8991a3b16d444a4d1b8fce16843f44d19908208b43ed4d17908e08b43f04d15908a08b43ef4d13941625fa688cd110b8216e445e4d11909216d44264ced908a1704455421b85f2086c6764d0f92fe17044d34d0d804200940f14c6598ca11720e3ca0b038d342e42085c1112934261398277055602d2683c41119b53406680856e9a0b137c3e74d0383761b9a680c3e90b911c0615e82708b0f08d4085858701f21c0267fc4c7007e0792103c14d052a05cc10388f294e7052c539412f825e033267ec0ad07ca0f0a526c25d14ba29342c24cf7883a2c4a03bc1dd00ee078224ec1bf093a0a2a4b1c0a5012e1dda24ec4b30ade127410cc2190a6f06fc259846f19ee14dc0f1449d837e12cc64a849d063e0fb44b14cfb882e255a67cc571159511be237828b0b3a114267bc02114911e663cc835499eb1b2438886cd0d0e155c1ea85450b2530c618d8557088e30c2496c8871259139e44384e692370af448d4cf3880e111422e4ccb8722116a148c0cb05212b9620b809715c9102e2058cca8bbf19ac46f85de99e3032c0774cef812209a2676c15f02a6018a2a7c54f093f127c2b24ceb8a8e2a722f0c5e10b1133a6334891089b715cc26d858293bf240c473840f13be2ad2673c2550ab215c40618a9d0dee195432b809712061c44672ca410b0a2b742ca83f506c213342104ce395ba24a44884ce1846a1c0626e8700997706b40d488f299671a9c1ed4c4384d232cc2c242838aba030c18d8cbb07b215241418c43091932ee2ae8cbb0d5924f62d3816d927a05b263bc8330e2e1c5432e868718ed337e0a5883301ba17a438b4cdd8a920f6266dc59712ea117266cc55d01860c6c57d4cd7881225924b0c0b112c133562a3858281af022c06b494f8b4e14344a74a95836215642b882550de62a5466186550e121c5c46f85830b0a165456e891506c2144c1fa86d49987095447489270cba330c1744cd3815a0f0a668ca0d0b4d32e62ba8adf19721612555c19d1555333e25e856e999b12cc2b74b3b8cd6240c59d4ccb8aea1612664c413198f13742c44cc58b0a160c1b084050d1d330e13f81cb04cd11662ac857104aa330c13f81cb04ce191c47189410e061162661c5710caa195c481871108b3161422c8adc998305344b24cbf895615ba63ec22f18f932462868c90997b2a54286823112ed32ee30f848c9973240c3544c8b9916116a65bc44908862592492c097027a24941374cb591be32bc2ed4cb38116268a658c8df195f09bc133809b054d32b62f885db0ba20a9c04682689573)) (q (ReplayFast.packedGroup 6 0x556124815496d309240cc8008943f07dc2ab85430b6e16d445388bf029608c450f82f10f5219ac1618b6911be10e459e889a9607155c5814db7844a0ba26d7c24903321b9a53dc09f14f536560a58bb30e6135be11686498c922cf203cc07900fe078a65dc4b309561f0252fcc5f0e6118363068a5e98db249c621c9031885319e65f88aa80e701cc08c4c5f849206644d24c598aaa2d8a625cb1b11552e1e2df88aa9693238c3368b1a95c315545a746338a8618cc0ec4a1f8a86025c633893a94072ca420088ce89ef13dc3f384f3117924e621c863a9233150c5a482f087970f8c1e54917912e1e9421c88c086b311741ac846091ff19b44884799887210a421a8798910323043f28b87117521f627b858c907f12cc4ac465b888e196a411c14b1752290a3fbc255013e31c23ecc2b10b191cfe24c831b19451c7e0a68c4a8a0700fc4b944f98186317a166c22d059913a61f18c3a88ff0c6c1ea44738b361c3a20fc17111e50a660f5829887070af450b437389ba107c2c4414982e60012023c04702910dc66ca826e86d71884153809504d10d9e0a5835384620d466368c8286971884347434392722e3a171c0af12b211fc13b41a582f60692166c4df186d0b261c88a88858f2f9c33488fb0d4e236a14eccc5011a1882142c977122e0ba205bc4e1016d06e62e88511037109ae28986d484931cfc47c887c847b0ab413a423b843a0ba210dc0b11231084e0d8827c83fb097438f419588da07120c0c2550e3d03fe15689bc816f089c0c481fa80f70ba44828a4080c3086c030807b0b7220fa03dc5b9056602dc21d858d09f62112030c21b08e208ec02fc2b300be163421d846d10fa02da02fc07b1102155415982130fee0d44030805f06a60d2c2c782e50a4603fc06a82e304aa28bc3ec8503045a07f207fc52306960d4c03080ff09fa21f207fc1bb032a140a03dc07b016f11cc11e407b8566084c21d85b70b1a13ec1b9836b06ce05fc0bd8181053e0a9407f807b078215b41f38c5880f70b941228007098e0d0c05b811902d601ec65d4245915235bc44e423d85660d540808181054908ee10d85a108da22c210dc46d115d084e15589bc83fb06540d388fe832b065425e8d46826704cc0de8062833311c40274191832222e434588b48323153c28688c2809f0abc00381f3009e280c0c8829d03fa0662101c89510021dfc65488a083fb08f427c820083330abc02781f303220a74109824914060d3c11c8a1f03320e0c0fe87c1108a0a1445541fd858e080a0c8ca03069e08e41578007143e07cc0278199032208ec1668ae1040207f41b884f90306065c1c182030592057c08c808b10321f043fe88ab1152095413588230c8d080e0f982af009e001c11d81fd02ee086a0c8ca03055e001c0f9804f1b5e36dc03d84e90322084c10180ff048913a6157804f143e07cc0cc84e90f8136e64cc88ea9b6f07cc6dc44e99b6e0abc50f81f3009e066427488aa9b6f0abc5158db69b7f16ac44e4db7855e001c50f81f3009e06646df8db711521ff440c8dc1963623f458f4dbf855e287c0f9804f033221143fe8819115206c412a86331af5280e50f8a029b6f0abc0c181fd04762112411c94111f62c7c6df88229b5723ec13e4c5d815609c2142cdc7115109f6142854304f9252e2b8894b16350756108820b03a92736387859486df0fac233424586de045a11cc17b055e287c0f9804f0332080c62e88ae821f11c4157810f145d084e0038ae1048a08e2087c213055e287c0f9804f0332043c2748a931399084e02782af000e2b8412282131b6e37024e6c8ad1b5627343e14dab8a9e22a2087c10f07c636aa276c43108cd0a8e400885b11662a5440e410f85460f7c0874199833213b41014dc7963619a44a088b11b7f15c42d342a385460f9c0874dbb900208c43d644e983e60abc14f82a50262013c0038a1f047a13a2151c2af054628ba6d9c7bf04622282151c2af009e07cc151817b04051db645f891b11790a8e6dd80071b8204c411e821300c609140f9823b043a36cc50f82af09aa13b43b6824908e236d46df847301160a8c1aa4dbf913a0ba4335866d120618446df8a410f9221c453987829b7f21cc3e58a730f09246e2b888328edb001c50f84ed09aa36ec6e08131047a084c031824503e608ec10e891b1b7e022c3b68dc711391db63b688429b8f0ba4336866f0c2218dc6e388690722370c29a4dc78f8a1dfc539886c8edb1db43bf8801103a21246e2c0c3029625a62af89688edb1db46e1c5231b5a1f026e0c1f3055e0a926dfc0071b7601ec0278a1f055e046421b8a028edb21a41c885350dbe1bac47d88e905d21db43f7880b1b7b095454e4dbb809e07cc1578db982f607f2027ca1f009d36de09880629b6b210c424883b109e358c4234db3943e0abc21c858d18bb140462e404f809e280a274c20109f213a248dc197123536663df87b71b321f0a6d5ca1f021e36ac5014db19002169c3ff4a938f8222a424d88aa821f11b40f982af12e62a4c1e0810f05492a4e0f982af062a0dac0bd8a929b5f0abc5174dad9156129c4344dab861610dc1e04da9812e04f44784da787da0c7a6d2c7e50b561fa26d1c53f0b05368642785ab1085367e41185ab102d2f7646188a30db716bc45d451986f617c402885d10db62f7411885189b3b) (ReplayFast.packedGroup 6 0x241a6b6c9bd1349334e2ab889a9693155c4394b178aae1ada581c2490aae201a55dc0a518c92a860428206940308e43604551878a100422e42498aa2092248cca0b134909261248abb049216f237fc557117d092612485ad0c1a09242d68b028cf7155c45346798aae2312124c2491ba118ce2d485ab11410c4621583108a8702b44b943fb88d235aa1e6cd6d051d0cbe21c8cd28103092c0ac808086130b0c2c682df88d63772124c2490dfd0a761578dee84930924184832f053a0f341fd856d1baa150c6a682df15e1150e01c846f0ab62c32237c1bb14010fee1978ccf1ba90cbe6f981bf0b5233346d3846f19290c2612485ab04920cbc6ec8de30b4237346ea8dd7053a0f3429f83fb096a376c18483e70a850c266eb83fb096a376c29f83090a87379c2078585179a1c22184cdd7053a0f341fd84b51bb612ec6d684950a8618cc13482670316061404583910a7e08c455084dd09ae156c3a6885910fe0c22319cdd7053a0f3429f88e30e062b2c2c283351ba50fee14e83cd0a8214fc2a189590ade16a46f383ed1bb6103c6d68231072216142538aa10e121c0c26a89270d42099c1d88183162d0f362ad877c86a332fc422432f9bfa12ac1978844866b1004623432f9bfa12ac2578e031be212c470087c10ada12bc25584950cf62274455853f0a8608c41c8863303160614457887b0e92215c55084dd09ae2d24134808b06130c241978bcd0d110c2604583ad0a8214fc1808309078619dc33c84010b9e2b646628443010a0fec383432f87220cbc19a83cd005203c409a83508c6708c46fd8633123200a409a80f1015a1e7a701c5a1049137f616882490b5237f201dc03b1c05081e09d82069c0705640784dfd849216846fe84691be22564700c89d115622bc4348dc30f820e4429f854304621d2442b88911542103c64b84dd0b0a255405380950e121c14383813b029a249c31b86bf04ce37fc22d81850886142a4a8c9510b0537fe1188c6a9bfb11a44d98df095ab2b542aa8559103537ee0a289188f0b1e142ac8768864315bc25984c7064108662498219051537e62008417078a02b43d24b21828a298218cc1a706322c82570c8ad15c2230a6fbc2c315161f926faccbf0ef537ce14e8b009be30a743bd4def95b62892306c5570c1937b604a86209bd308e437245018a0210ec2c64de599c20ba206ac42d087603526efc23913493776216843b110d2aee2a88aba9b97304c4544da19156128c43449558a7e255453f4d6f922e0f126b5c4710d810c46188835489ff0c4427f8480853b154414e4d1b8382204a680c2b30e61310e0cc8d5e96ab043c373429d853a22b414e8b5496e3353447c4b5588d22aee2ad88b4952309342b54a1f886a10a423588868dff156c5b1467b896221a214ec29d1bba19ec14ec55b01a20a746b58649837e204a1e9ccbf11390d9e2ab86fe853b0a741b385ab1b9622721e8c66b16350d9e14e85570a861f2c45385c30b7e213c45f823111620d9c5b8889a86cf0f7c65f860c853b0d9c65482490b5a16a41b383d10ada0a744228cbf1bc50a7614e8cbb1bb10a7614e8ddb095622aa14ec57f08aa377c14e43d1849216b41e8884508d2378a1e8c367049216a432483d10f8211a46ec43d187a22c1c6ed43d18296115429f83d304622f9c2348a57123219b46d684d503061a0c01a84a707220f44240460d8ab622e21e8c30106690d9e3248557150e287c2d085ad0b5221343e488711a46052c1b3803507a20f3430680dc943f155c32487cb118a21cc2da8b55006a348c2538de9143e346a324c557157635bc1d68a870afe2a442d685a90b5619246d04a91950e15fc45385c30b7e2a446804a8798862a1c4624d6f8ac2155c4bc89d7097636fc6f74c438b4216ac4524abb8a8214fc621809f1576310c1d685571ade16842d48d230b5a37944264d6f8aae150c3e588c50b6a2d54691814b1ade287c3f44c439bda37c42b684bb098237bc2d688450afe115414e88ab188619ac5f382310f8137c62bf84550aae275c44d85ad0b520a744204ded8aae37b44eb84bb1bde16844574def8aae22c26f6c89b0b4222626e8c55b1ba211a46ee4deb845a2f9a6f4c189044e18ca6f3c55b11252dc65b88b3c9bcb148c22a829c9bc7156c4234de1899e1b526e9c55b0f4136b62ad886a8cf7156c2348dd087a7148c6d683d3029622721e9c53f04621d2442b886905e2246401a866b0cda062c0c28dd31582240c341808d07a6160c2ee833109ba19ec1844c438a7e150c6214ddf846214fc2a18be70cd6310e46f8c429bbb157c40c4ddb8ab622ca6ecc55b0f85375e2ad889e9bab156c4544dd38a8621a401a860e92b7052c4ad82ea9ba3157c40d4dcf87be157c40b4dcd8ab622da6e5c55b087d248625489210f5537260cc86d8853b0a746e446498c921efc6e4c7c919521ef2324c543053a223c4508b4916790a7606882630a7e150c0a58649040632a411888750e82214c52b8be71232135c33588df12060a741344649917a226411886489b8f06643594acb8a7e2b2a124c557157d04ce1248132833309240cc404f8492013a11fc249047d08e61248238821f092408742418492090237cc2490df10d561248354859f092416742df84920b7a578c24915e104b6124812c944b09245124935849224d2031c24900c5)))) (q (q (q (ReplayFast.packedGroup 6 0x229c44f887910aa1d143df83ed07ce219c44783a30636128437688a50ae220a4430873104ae37544038523111a2904594836108121b5428985f71399223637e87090c4623a471e48618f7e20a43ce81f51c9920a620e8aa68ddb1bb44514807914236cc5c146ed8f7e227c1f688670942085618d87bf113e16d4450850d1636328c334401f8ace0fec00f8803100e1ffc1f683e71ae21fe440085b5196e201200fc56707f6007c10a88c30f96231445c83ed07ce21cc44d83a30636128420788290f522184398857704ae1bb2430c7cb03ea393c3f44829814a2b4c2a38c96891b0a3c53e828c842b123410a83e70f7a22642238e130f3637cc3ed8aa10e622e5438b88e9124e197c414475d8ae2111c594895719721c1c09d814d0d7e25941c3845a842b2614442885d0eaa22d43e388c110de15c42508c31088e0c6c2898e130f4a08543988b950e2e1c3c38a892712061a1c477890d198a390c1ed42158f8e111c10a86c7809e2692246c3ad162607141f6850b0d8e123470d46c7875a1cc465b8dfc8a1732dc45b448d875a1284618837b196e37cc42f87591c221f9c7038932838b32dc460401f8ace0fec00f88c30f9622e41f683e710e6226c0e2873110c21d742da88bf04620ba412b84a106360e8c334866b0cda19bc35388df0d0618dc1ea8adf04ce243455e8d751bfe11240c2818b012a0c0c28541c58f9622e4250831b038a1ea420880a50a6e1b1c354848d14ea2bea0e2c7cb1172128418d81c50fd207d61138189151619a433686a70c622bec53a81d2838b1d7c159817d05aa27a4031804f009a071414780e115b610b421d888d116229440fa401f8ace0fec00f87c707da22062da8d98803f15fc2b383fb003e274c4c28aa911020f9c44988651ac6347a440c145130a21bc2238de311022dbe5d58730910315fc3f282b111012aa63d283e70f35274e4e983ed1c1e111c1d18abb0f42358c31d49d38f4a051420880a516d614de46f88e71551007e2b383fb003e14dc398857d04ae2e5438b88e9124e197c1758297026a03cc4e983e71c59274e4c281070afe0fbc48b8df7015a045229bc447130a02046ee8e5681030acc1ff83ee803f159c1fd801f07da221442e875501021cc42be82571bf5020622383ed010208566ee87e481031d5c0408a24803f0eb413d80d107de007c39883ad0b6a380200fc2150036007c00e874d1c621ce449784a10e2214dc4194215842a37cc5b742159be6274a0bec29f051608540be49d385662fbc428886313a52fbe15984a11ac60c6c6188c8106f61aa44e988e717de100443e4e5787ce1f6c02786d096df1f840278d5e93a70eb41f78b6f12670e8c2238d4d009e274c51281c500ca0a3c49980b901c2145c51e8adb0d521a9c497840111ce1ae4388845b08ba0ec44198357027631ea5b7c7d51ac62dba72ac0651449394e17482eb045e053a728c2fd05fe111c1ea4cc1998231d2278c58d09e2172a726ce4d0fb9393e02786b69c832f0c7204e3d8afa095c1758bc3023a38f2726c04f0ddd020604085ca9c971e8418d879495230f94548428985aa0a2410a829e972f0bbc1ac8461045e2e5a724c42d0229391e63a87e899f7051467d4e0985520ba41758227028a1e22589ce090f91038e20880a5162501ce14780e31a9a04cc07080729c8b020c2ff4d5b8286356a721c0830c4139061758e3f826e05042ed43718c420dc271ec2e900da053a71dc2b1131138e63ee8e3783321bba71acded121932062238c809c67250435382fd193138c600d801f15f50dc61b882668f1f2e543c74e2f972a20d2716c8290f792a860cc86d0905321d442987411052095c2be82eb11de243414b82e903162a826ebc2eb11de2434174818b1bad18fe31f890c9c5704ec22e4e29985209da713c2bf055a1f9439882271a5d389613b8e2383362692710c4471c25361e2b88d869c3f111c5ca8931147938762238b950e2a1a1c51e88909c3732dc4384e19996e22ba70bc44709cd08660df8da70966086270ac5711465384e0a28dda9c23226422987a69c1f114c3ca4e0d88a61e7a6f1c4471bc5382e3de878708a7111c2294e09996e1ef2703c2b3055e37cc3f34e0596d21f724cccb1b133223ba193c3a30e1e1c544738687064d380e2848b849c03095c2be8447172a1c5c38a88e9124e197c3438bc305d62c6c08e814d11061d4444a85f5147a1814647890c9bfb095c2be885f0eb2222444c8dfb972a1c5c47489270cbe0bac174890d11de0254053820681c7038c6e94df3888e37766ee8a8a9be32f7c6f7c9291729220617586710d7e117464184011101378e0a2822705e23776334866b1282237c51c89149bb715c467d44e79006225c229c3a315750ffe21c85cb13d2163422983ff09cd37661138d5d8cd20ba25cdcd5d0f4a0514052841114c21cc455388c105621f94571c22717352a9e052857115c615245534d5d9aba230416182b30fca1cc46eac1891ba935763aa885d110a103c2b885850e121c1c47486bf17863574043818903161f946ec82af0e61021e2b8840f0b0a1c2449386fd1282099c137808704b2029c2e885f108962b726ecc571081e1614384892711d21bf4311825705d623bc48682e91baf02541034dd596e623ba6e9c159025930a60c989a497eb2fd46144dd18ade12bc2e44dad8a7e) (ReplayFast.packedGroup 6 0x2f0c628863f11dd0396235835481c311145ec40818a6e19aa02fc50d0d89007e00f805f01c202040728aa3116211bc35b40e180be159c461408193861ada02fc08100be007c1fd889f07560fb4433831b07ce223c3a380b90196039457d86ad0c3e03841eb824111420fbe24c882e87af282c37740e1897a227202fc081003e0fec02f83d71a9a03844e243d787ce09dc0d0826d07da38642da840680bf020400f83fb00be03844e18b0d07ce0fb4143c44701161b443578d630636269c63085b5081e1b9a02fc08107da007c1fd83ef0046032c072805f1b6a130c1208d1280bf0fbc04083e7003e0fec02f864501720f9c1f681c90d560a1c43288750e82214c07a879a850f32dc03985b51c2101ce22383a31c1e2aec6b187a280bf0fbc05c808107ce007c1fd807311260e8c285844707ae24bc3888b950e6216d4459805f161901ce1f780e50196008c04083e707da007c1fd807310ca358c44a84c3109d01ce1f6807314de32dc3578d63134e16d437340738196008c05c8447147a24bc3888b950e6206f403180650d6223a41d180e507da0a1c4198a430b3215e42bd851710c2078c10e82410eda21b4159831b00e60bb4200813b19160e1c6004861897a1ec6261840687df007c4e183ef12fd1bb60528c628d571fcc3fc878b088e1aaa302cd7110010fbe00f808113860f9c1f786048c8b1ffc44984530f4118164cf86d108a61b2a2b1c7fd1c1a22421f7c01f13860fec5868081003e0fbc39889c307ce0fb436886af0a7b2e5418d87150d0e3202248cd63134d101e12288aa87df1bb450a828d05ae3534031408181020f562b388a2879b004c2ff43ab93861bba094c56710950206040801f0252008c07089e6869309dc136c1930da104a600f85670799048e3d388af18ca068469c40f792821a9c56e87b110e10206040801f01ee039408d884a81ef020407b411b8ac61254422846f12fd03de00f89c312fd020600f81c907f60fbc2b38803110a21743aa88b5130a21bc18d844701ee02e41ed892f0e222e5439880f50f4a020456e88c081eb0c6c22383db125e1c4407a40f7912e111c1fd88b5130a21bc18d875710ba221400f80f7118215c470987a502361c5c38787150cbe240c3438a4116520f6c56f83d506c215240918bf50e61048e05686ed142a0a3416b80628237111c56e40f7912e0fec45a898510de0c6c3aa885d110a007c13d80d102462aa406481090e6103260a28447063615f45ca825719b61c5c38a8713082a101c474865f0d0e1afc30f82ed052e0f6c6ad80f701120322084c145088e0c6c50a81290e2e1c5438988e90d0e1afc30f83db15be0f546ad846106b20eac1c282ed1ac622ec18d87570eaa2174442827b01a20874064811b00c600e41368505021109b618d8c310922125459840c98192180c30286750bea144c1048490825305146b188bb088e0c6c2cc8c990a0a1ac435686a711d2187c35c82ed08c208741c28109994e12545ce853c81eb05142238d6306360f6c35886a70d7233cc6ad845d06b2249c47485971472166417685790a2e0d244b2868f0c8a04a407a8237021209b40c3818d0ba914e60a28ba9063632640a28acf0d61048e223801f04f6034408385390e6215f45ca82570e2e1c5432f8687052e0f6c56f8089024603ec4d580c8909f090450586d08a7302b437685388f9715a43f947b18636326229cc439142a0acc50d858d0b96018c29d85391a191bb601c815901cd0fbe00f83fb07de1bb405c80230196159c45a8447147a24bc38887b1148622ea3d8c03f098a090448c46ed9aa2007a2c8c59109150fbe1d683ee849b293c45a401f87f6007c12688a70f9622e437683ed07ce21cc44d83a309420c6c42788c50f62022c0708ab5051e29b434e484f87ce226c4278a210f520514208884f07ce226c1d187cb0ebe1ec404583b300121a944c588e91c8d1ec63af827711ee22c2376c3fb049a22e43e5854f118509361fd824d1086211c3d886ed10951ec61fd824d108e127c3d9424d97ee007c1fd888d0f8609343e383ed07ce1edc3de844707460c6c1ea892f0e222e543988861162509361fd888d0f621ef41f2824c8f6322341d68b13111a007c5108787028a104422383a308ba319435c808b128209d45ca82ad0f6109361268562911b007c1fd888d07da0f9c4e6893310ca224c22384a118620c6c289851714a222642b889d319f61e6a4e9c8530e8221d46998c350e62274c3ed4a5194420afc3cd87db028a089c69849cd87da27342238a51196e22dc43887a70d570c6c0a284110d563202528cd330e622e5465b8715116e21c4343831b190127361f68a2110c21cc42be8447172a1c543438c811c960514683488d803e0fec44689cd088e293c45a88c1130a225c2b8886f015e1284618831b04ea144c28b8a5119f62aa2528c75510ba221415582bd0e621f944e9cb95044e1c5c387871511d2240c342868705da2af456f813b12ca104c59449cd9442273444b8aa9015e05147138274939b2a442a78892926709d413980af01c21b440bb828e911b223445fca4f0389223600f8a210ace1e940a284470746389c13a808b18c92186156827504e60384403c28f02ee357a00fc3fb0ace007c425884f1086211c376c3ed07ce20ec4208d63196e344200fc56707f6034400f87fb1146)) (q (ReplayFast.packedGroup 6 0x1ffa126c24d13ca13de43788970a7a1cc21e9c2b307a5133e30287fe886b21cc3f043d3897206f46a689e900c609044ec435191de191c47186230cda38f210ac41d06e200ee3848b28801700ec10a800b003e15bc2e484b51139085601d800b003e15bc10a84bb1139085601d88430016007c1e988670ade125410a429d885210d40724215842a227a01dc00b003e00ec2b7829d0b9212d42608351015e25ca1a8c84506a2111c3cf8e13115d0d460558d330e62387405c8860853b002c00f803b0ade16d425b829d168a0d446da44b7815e251c1e2429d8016007c01d8a210afe15bc14e87310afa12dc25d844710661c5c38a88e90d7e1e7c0a282ed12921ef41188d1e896f002c00f803b053a1cc42be8a210afe133c65f844710661c5435f84b714421e7a267c57d088e20cc38a86870d7e12bc25bc1451292118468f839110c912be3cd8e4b19010cd65f88272853b357c156896e8077002c01d829d066a25645c985c8866b00ec14e884d196e210214ec00b003e00ec1a8801f0b6a15bc5a28db48077002c00f84b712b2125401d85c90a4612bc25a8d83053a1ee43da87210f921f0c3db844718620c6c70985130a2e1d7419a8786853b256424a829d0ffe1ca43f887f5100a1fcc2b8844718620c6c289851719f61e2c05689a30eb90a7614e87310afa095c5ca87170e1e23a432f8903052a22bc43d874910ae290426786c4853b0a74197c8af10f61d2442b884f0f3d0a766a68959092a02b445788a910f61d2442b886918620c6c28985171be61d743ef8401053900ee25b803b065e002c65d8958865f002c25b85b5007622e44ac403b801612dc00f803b197e16d4455801f0016287465f89590962111c1188869111a1e7a01dc5b512b200ec44d87fe82fb0ac43e6403b8b6a256419784bb00761cc45ca871711d2312a01dc959065e12ec2da803b02fa22aa24fc2eb0cd219ac4a088df1472099a0bec8a9046214e43cf403b9a9a02b415989e9007605f416a8062865f16d42bf895909920cbc3988b950e2e23a45458b1b17be1f8c27b87d30f450cbe197849e911b0e440a28c6e893f127c435886d0f2a08c429cc14505e219a44a08a42893f111c29c88b30f42051424f888c8a73358c29c87a2865f0acc197447d8f421e8c6b18794865f10e4197847d0b19230e5e686ea896f007c005856f001612dc2e484b51c32224225bc00b003e12dc58a85b50ade22e64ff8d98896f007c0058d85096d22363618c82896f15bc24a85b5096e1d3442c887f0ffe224c45983ab074608c4223873115761e846a682b313d205f416a86e300c618c44978159147a02e41478aa501dd12de2da856f0afe22e4446889b0b6a15fc4618d1f0f3612dc38b8a429187111c1d18abb00e612ec3cf48b98e62226c4538d1f0ea2216c44183aa914f08c45c1488d8b6a15bc446889b90022e346b8488d8b6a15bc446808b0c7e310c43984bb0fbd22366a682b313d205f416a806302b215bc24a85b5188600ec078888d10e600a43368227031218c40ec488d951621ce3ea8d630fc521866e980ea909f33e4417c70906e323a449383708017159c0058b6289cf22dc24f84e68fdb2f7c3c5476d88e211b445446c7972a1fb2273c70919f112de49388e910ea1d044298370893f249c474874d10b221fc1b843ff8fc2013c586400b8016228c24f87be86e339040e2c37104b633ba03ac35911a62592005c00b1096153c3d9400b80ea002c5278731038a02b46f887a485af388c45641c58e62007c5ca83ad105e1e64460400b80ea002c04580af015a2794442885d0eaa1f1c40187a5134a051416b88c1082e33e46cb87090cd6249c1788bc318a21b1a005c075003e27940e288c1001634cc71087a487bb0c3c25b83388017002c3d285390ed9002e40187c701a2041c1ee813502b2041c223875710ba0eb451287e5031231d4334866b0cda1a9c4a088df0c623554133800b0a922c2a1eec3ad01a203ac05c879907b9071600f89e500ea0eb41ff4075838a01d40458a4f112e1cc42238b950e2e1c5449386bf12921e94055890d1005071627381c48c8b242c67c44e780ea022c2418a4f112e111c1d184e7144231943d244e7888e1f1c40184e70c8a1e92144c2ad04e501d603a81c58ace071444b407580ea159c3e38803144209d43d281451c4d01d603a8a4f110a21743aa87c7112e0eac398407584c601d42b38e1680eb260400f8a4f0f8e1d5c3d282b313d2111c03a80b9147a1a9c6ec8c5f0fc901d607680eb051201d403147d388721f4a417c7311be2225c2bf8d6e8d8f09bc134822f19490b5e401808b15c61f940f982b1145e0a9416b8a53090b13c445643dd888e355440187c710ba120c3d284850cd219ac33686c70d4e237c31883dd0fc91e6638789031bf22ca2242c7a5100615c422387c70eaa217444284831aaa2e8428986c70fca1b1437e87090d4e249c31a83dd922a002c2a4848507b91b166288bc30ae22ca42c18413080a330436a43ff87fe1e940a282eb0ce21afc362476d90de30ec45646c5912e0514223853908ba21bc20083c3061e22b21ffc2b307fd006627e846b05621e642c6400b844e062448a81d904de096412d80190015191604589a5009e1f9431fc18916e609ba1fdcd9716d50f5e12b88e9124e197c6eb43ab972a1c5c474892705d6) (ReplayFast.packedGroup 6 0x1c627e80710d6507fe2b38327115901c60cb81fe805700ac03843278ace2c72181c8971006075605281419b720baa01dccc3007504b623587ba824f01ac231409381260f9c1f288730756024e096801f024e210c3ce81d50f7e205c447874510aa21e418188a5083a21845948e15028204dc37e87090146024c47d88e90c0a390412f85d48607205c3df8aef197a349a0eac3d5024f04b418187b310821e4409483ed1076111c29087ef01c7111c2088733107220f43cc832701c621345ca88330b321a7435286a1104a1a9c31a86bd055a320451e845b1ab609cc093838706520cac0c181d518f5148641d88410dda0c6c4e440e38f3221341d1844708220c9c5ca882501c60ecc29087ee860704b418187bd0f0e10440a2849107da382c3db87ad088e0e8c3cc8cdb0f9224662be8c650e621486045823c860704b400f83030a41226e71088208dc72aa43d387990f290c0e1f6889b06061b8c5ef86710d7e23762238948917302944754303828a203440a880f0822111c1d1845d19b61ae436186bb0af215ec353894111d2239c640859905de0ec418d82310606303244dc3ed0f1a1e542238c3d148d21864858b288a4304b44308a4f110a217444b87a50822051422383a31292336c35c86c30a8e23ec35388e918ca148417780a3045e1812440c01b003a09f2430c01f0a9504b609683e707ca2184439c7bf114628d44334861825a0eae1f3801f09220f9c1f283ab088e293c4378c3d16c50eae1f283e707551ec652788028a97293c40f443d85822a5a1d5c81f146a203a096c107003e04b440b87bf1086223c1d583a30f6222942a587fb015609d41558873105619a412e843c8f630fb444d8a210ff50eae1ea812d825a0fb41d587bd162a1edc3cc88810f910eae09683ed003e0eac420883b0f621e6442647b1825a0fb400f83ab10161ec451087ee8f6320ec430884087570fb446e83ab0f6202ac48c8899123622e438b49199c36111c3cc8c3d16d91f2e60587088f631f2c3d887f88f971f2c3f9879910091f2e65b88710f9622dc2348e18875723741f68a2107561b8e4328447187a2b121d5c6e305661cc45ca87170e2a23a43438a8b1ca20eaa371c4470dc61fcc61e8bca8dc71b8c48c88689267006c32d8a589233111c61e89159ad622a2371c469122a1ce4428886310d616d458f886d0cae08c424d86e2922b09544c38447187a1f842da8989116610046658cc30d85237640a88dd11ef32dc41048dd87da203c2da881d1ac62c4227bcdc70f5504b62488129025a293c055889709ee09d245cc8e915161f6c15e8c3304e104b6096812889e315c45f98b64825b04b46b58469025b007c09683251302111c14383a3149e221442e8755100622d458f83d30cae196c334869d0d721c440638833148616642bc857b0a2e2e5c0a685f918f62e1422d8357076104b64c0812d149e200c5cd886e825b04b427888be825b159c45a812d10dd13c62b382df85be13c206ac46b01a9226e43388170f7e226c577454b84aa15c4661854a9137095442a88790636128454a8b89114a1434693488d82023922439ca8b17f921864e487cb86362c7c6108c808f632264661871712350eae15982c30e621f3439287d707551e66223840f064e246a3aec3a31769181613f8281018a31122b4c2ab04f2066c36845399b921f3a27bc2ab05820af439888c10fca15f459d8a8a898b065c36044b98ace22b2248ca4f0f8d0f4e47d89411aad0b860cd8b0c850f159c40f42518ace1f1a096c4a10ad622b2084c19b0d6503265e18c06803f2afc005c01f001603244dc8ccf199a1ec42b740ed84a203b2064c0c90016007c084802104a229240964251807e02bc13b81a112e504b60058109025a227401f80390042159c45a84f7134a06ec099412d804223e2084c0c90016007c0768d85021103b605780ed04ee008c46e4109825a007c0058d4d06460f4c1288109115a260c455425187a613144db424182d203ba096c12d1146227c2b48866825b007c0058d4d019204b4203846d05c104b614389dd04820944065812d19e10a1e25c88a9097222b42b488688193002c00f80c9199e211400f800b019233346678287113911be66787fc850f002c064801f199e0a1c4ac8c9f0f610b86357849116190a1e00580c9003e333c2b180c90016007c1708039007e0a1c01f8ccf0a850a1e00f800b0192353414380b90196018c0de8731199e3872143c9c3050e04b40754287850e2c32170c01f001603241708959098628742e442e1803e002c06489b9003e002c0648d4d138a032c05c8ccf0a72018c0ac80f10c0a2c3444981bb14de32dc23782e100c222ca302c287037611bc2034539837a1cc42238b951c3e1c54449868701e911be261846e81eb28f407a40c98192046e52788a28193032400f8a4f118215c465b88330f32225a064c0c910960b4400588470ad220ec01f811a8193361406444bf861e12fc19f446f8482078a126c02101d9042645484bf08de2c3207ac3db06362192064c00b1a9a0934302800b0a7209ec06880f513ca221442e8755116a21bc39880c90f4903d60e489e5110a21743aa88b510de1e9407a80b9021109360058d4d049a18161e9853d93ca22b21e9c03f097e11bc004424d849a28dc456424d803e002c2e583d3143a093229cc8030f96))) (q (q (ReplayFast.packedGroup 6 0x2204629818103522c7c1978051039611a427341cd97be09443d340ad8e5a20344088821109e1e32022c0d5015a041c01583ad0126007c06881cd04aa0114334866b11f6237c4408c53030206a402881cb84aa099c475818b1c89014642f85711771011612a8107151609443ac8889008a111c3988e2f0afa20f45e182eb05d2314438b81a903960534493865d0cbe09bc2fa805118a60a5414b80830c2e18f4152c0fb068e07aa128c2e908b20baa022cb550089073641085711236321c387404595160ba417584590fcd00ae00f802b01aa024c02287ad039a1cc46f88a1d0f0d011622387af0e421ed43dc8a1d0f0e05145ef8ac70cd219ac33888fb1282237c35f8c531066166406280c70af215ec10888ed11d605c400985d50e1a1a3c20a838f08bd00ae01d80d50126007c022802b0e6228741288df10f1602bc4fb86ca84a32e546f8871718161e22024c1b1088e20f2015c1cd0fd61ca43f887f5088e28743f6878b0cd219bc338814511f6250435f8a39106616645b0827f050215e42bd8511046206a406280c706ea117c20a8b650d1e1754024802a839b02bc11e4045807603540498045143a09440a28bdf158e330c334866b003a06b40d886c30e2e23ec46f8c5311d6022c1e28401088e165c2cc845f0af215ec1bd80c7039a2164234885684a316d43d184470a41040e14f81030549011606a803b0126007c58884470b6a20741938145008907fe1088487039b0dd41d0851f0dba0e3c2fc403b8076171a087c10f133d00ee06a80930076293c40188ad015e287c1e24045943a1e3201dc01f01aa024c02284910a9612e40e6803b028a022c0a041cd8076038e05684f480770f141e38401061e00ec4608a3510e101161288045003e038c0ff8145158e0bac33588df11da22b40e6856483ff03540498a1d0f3e011604980d5003e28740718255036a051417586690cd623ec46f8c5304d202e40458044836b293c3d240e3903e153c58840d581aa038c42481ff01262e4c2b740e381c61e620a1c5910755038e0ff857f01aa21043d98093057206d43f78d11088e007c40581430ade12c4071883a8287148c20887331072211c6da8a430e2a1a1c35f8a3d08ba031c0a1884509760ed215cc0d50f2206d43f782b9142d06d600f81ff01aa06d42fb857f1a2117de3d9880b0b22272222dc65b0de90c6647d86a712820c620dac01f03fe03543d9880b0afe34441d589c881ab07fc049801f01aa1ebc3de81b5028a07543d6845b088e1ef42ebc411028a336c2a28918836b03540ff8093036a116e2b78baf0b9106d622381b487af2d9463d8594836b03543c381b514421eb20dac0d5036a27ea1dac3a3076a116c1c283a70e1e1c54473868707622b9c64043a78b32165c2bd8b64865316642cb85110a8a254c63d41b581aa1ef400f87af04aa07fc39087b50f7216d43e2850d0b321c5c387871511d2197435f8181036a0bac09d814d07460ed463d85f6853702541d340d583fe024c06a814506520a6c1eb864511310f5e0a2841110c221cc22383d30d72252214dc44705362f7c33483d315890a6e1eb85b50536175c63388b28baf10440a2823112ba0bba14dc3d302da19a44008a8b05361f8a1ebc14504aa31a424f81cb158d0ca606a81ff0126007c40a8329088a112c1eb84110e5e05142eb87eb0b6a207411881310e6215f4406872d05da19a433889410d7e1654033850906ea118a098c2ad12e1040e09881028baf1044406872d028a029453085b5103a08c463488f105e2096412d818b0cd6175c30d861701fa042a194c01f01260ca4709882086530ca440d8cbf10310ca629c8145064f08c4286882705dd03560ff809301aa0c9c19489370f321e8c2b784b50f3d24de2da87a3128e16462c8893d0a8e2972194c3270f3603540ff8093126e0ca43d34937926e251e3d08cbf0f3d24de0b6863a8a4305b4523432781aa1484193889912361c5c4748a8b0fb6330c1c187f8864f111c19347998a461722193c0d50a420c9c0ff80930f320ca4439cdd1116d1e660d883d30cd220f43988d3315161e6241ec57d03fa24dc2cb43278cb209544c387e711121d6442f83270f7736bc398465999861c5c56e45918cae1c4432c861f0362126c2c885a68a43111c29046bd8fc606644d3452183fe035429087310afa165c38b88e915161af466187bb142e2d82412c4b113651eee16082c30f991af62be8597179a1c5a302c0ab01d5148606a81ff0a4218142da86bd10011e663e686ed8332267a35ecbcb02db14340b685988c0b02ac11e45218a4218d430243198de6320418c85988d4b0ddc1bd8c8112621662290c1ff0b6a14842da8ddd0fc60eac593463583321b02302cddd0fbd14860cc89a708d22c341d5cb1f0a1a195c388859881ab07fc00f88150f1a024c06a801f07560f5e2b78d8f0b910dae2b8840f0b0a1c244748bc3124e176c1b58086875728843f584451022203439683ab0e6215f41eb87170a42206229cc5b5103914862da881d171e2c3a1d5c811101a1cb414985b5103a14e41c3c231151618fc4c382850cd6029c12c82a70a22142432080b78c721a3c0f680b681ab007c40c801f01aa2084194c40f15ba1c3c4818b2881ab0ca406a87ea865302ac1608d9104e103566ee87cf058613f406a858c864f15f42cb83d70e2d) (ReplayFast.packedGroup 6 0x221442e844708b6031c03e814517be2b1c33486710d4e250435f88331932166446984610af207fa03ec57f075a1e9448b8c4680eb034402283ad0286159c12a8933110a21741f2886f00ea2aa422d80c500fa0acc16187310fca2e541ba818d030e1c5c2ff865080eb116c063844700e901f602283ad0ace15fc48b848480ab06340c385d0808b01f44208055113200ac02287f91b0e1e6c0558348808b01f4420801f102a015444c88530e82034412a8e2112361c5c493865d11d6099c13f804518a501f602a8181005601f44dd805500fe32dc0e3802b100a0e8c1c783a3088e34cc091407f80aa04a403e81c700561d7465b8e11063e1cc4157807e838f007c47b412980aa04a40c0ccb7109904a665b805500fa007c0158129199e22ba094c181028a226c0ea8cb7025106061f685610dc623dc65b8da707da04a43ae87bb00fd04a66a7880480ff1f9c22388890eb2217c1e9818101ee12f418c850a80fb015445f40798f4a200c0ce8c5c80ab0154094807900aa00ac0948ccf112101d60a28bdf158e19a433889410d7e20cc2cc8d5b0af2084403a407987da219468e8d63158901ce47188ec80ab01cc02a405786fa015c03f81c700f1015602a802b0252333c422407380aa04a41f685b505a236d202ac143005604a402a814503aa01cc2da8ccd054a20040e687fe80e705140ea82a500f9015602a8143005604a418485b5199a0c8c03983130f161e8c3d082ad179e08b46b187311a621e5470f8135007e31fa189c5b505820acc1898731007e131c55b8e1f068202e41b1837d02b203ba039c5b50eba3404039430987da369c184831305820ab43c787150d0e292c25743138f161fcc15986c70e2a1a1c640831b17950c2612a89330eba1cc415982b10f2e1e4c3c483d30d4e060423484ae80ab00ac02a89bd142e1b2c152c4470bad01560a18129005601540a281d500fa11ba0e6ca4312ea237203ec10707da1aac5e54055828600ac094830908de00ac09485b5199a050c0398055062501ce19187a108b601cc05c803f098e2adc077834100fa0d8c1be4055805604a42da8ccd0646050c00f81cd007e131c55b834106c601541be41cd839a0c7c15241cd999e15fc50081cc86130fb418485b51aca133a184c30906271d7439843099b4e0fb415283090b6a01cc3d084690ac50a9622d80c7018a111c352825512660c4c0c088570549060622388fb0d4e25040c08c810b32069c2828487192a22a2189c45b018e031422386a504aa24cc2da8469062619a415288c710b50c4e22d80c7088e1a9412a893311f61a9c4a08e33030232042cc8487125622cc46383290ce205346b4430987da15fc0e682390d8212f427e819f062507363ef85b508d210d2094c98102520734181c02b06060b041568a4f0f4a37c43984303949e35b20e6c7b1028600ac52783030f4a116c06280c70612111c3aa885d110a0a9447d86a7128207340c08c810b32121c45a84ad11590f4e323866911d6314404a82a486130c243f243cd889638aa1dac14d05de01bc23143ab937a1b421d0c2c1015609c66148270871f2ed4398437591de1c2c5ca4309861222b2181c14506050c2627e8308868f0dec1bc85988573293c44b42a58c8e19a447588ed05d2029c0c3822b043e23ca0e6c44711f61a9c4a08319030232042cc84871169072e52788ac83530acc446405582b201520a1c01f181d024e153818704cd00ae00f80930056205c3df88430396050c3fd81cd0352228c6e8889f054a1f74644889c854b06c40578227151619b444e863104ee2f1c0c188670942074a0a1c1cb075a00ac42187bf003e205c3a2885510f2050c4528571152a196466187090e2e29045948595099a0d841fa868f08420714471866d16362f0c28f41cb8056210c3df801f102e024c44781cb039a0a943fd82b91ba2227a15cc8a503620ae40fb8347083a293441582a917b50d1e3ce8bfd142d0ae645287dd151619a433588fb120607f4594882b083a34cc3ce42a5911e22942b888430f7e205c42a8879198609543848717130e29045948595099a0d8420485cf0da61e6427242518d1a19a20a1c02b113a00ac3df801f102e072c21f81431a4d0736015889d039600ac3df801f102e024c6938cbf113e05b62c8816c835322740d487be839700ac44e802b0f7e228c0d4c54f087d02b6389861f015903562588972815b128454d403b888e332a015c9d5007600ac3e480ad1c421e1a056c01f00761ebc01587c901aa0eb404980d1020e246c38b88e9124e19740568d330e62146c17580b9026a1812056c7210f6a1eb4024c25504ce314c0c088eb008b05c406283cc807700ac01d80d50126007c0228049015a06a43348941123621cc22383d28353072c5ef878b015e246c0d487170e62197428d8d7705d5072e40287a71be202bc39881a99c1209d2056c8211c421e32024c0450056035401d8093003e02b40e580490cd2043e4a0891a8093024c01d802b008a007c06a80ad039615c40838a8b021e1cc45e182e918a208bc0248d5904ba1ca43fa86c7088e17c438b883d1352265432e865f0352146c14a8297018a0a92024c0491ba21f82087cd33021e1f320e5c80510e6111c69981b1107a1cc2056c7eb15860b8c2a14045803e00ac02280ad04aa03541d680d1039a19a433588fb11be)) (q (ReplayFast.packedGroup 6 0x275209dc4fb0b1902061dc846301be01ac5e8832d073200dc2f6869a80ab165404085968093007402480550eee223c44c857110ea214c3a0891119c619a433584451282237c481859514822ca426683610d2a1a3c657813b0daa061c0c685dd054e0234638416183121b5209dc5710b4e2b1202ac049030204ec02a81bd114a15c445087470e8a215443c809f049609943df82b9138e295447587310306205c10587dd048e07b444f826b05d60ba40a3813902c234fc3878903148213540fd426b8ae219a433589411206365c2ca8a4108121064135420b813e0ae459e825914aa15c43a2885510f208240c68ad10812106434784db0dfa1c244a088e90bd22b742ca82eb05d217cc105814719590ae62b8864711c6250433687030b2a0bac1748a411652082c0a3813906c213342048bfe84cb092c3a3874510aa21e404f863f03be1f744e38a5511d61cc40c18817113a13cc0fd424b8f3a0d1411bc41d10c107ee512824b0df5077e2b8864711c6250433687030b2a0bac5e18bc114822ca409c85f106c213342048674837b012409d81fb00a9021e334866d11f6184413f80df034e00a40ef402d805a037a02ac01d0ef21e0c2078b290e0e1afc38186a10e1223a437e89410ae21c643b7877315ba165422581bd03920ba414d83b50416021c2f885ef0c86015411b41bd881e2ca437e894115ba112c38386bf0e1223a438c876f0ee61d8c5e183b50379073646f8d9704d210245f041bd810e062c1b5413b80921e6205bc8eb00ae23b2024c1810afe012468f8049111e00743bb8181016e073439881bd02761e6a0dec777058606f43ed41cd8566073205bc049003a060405b888f0eee07363cd809702962f7c33588df05721ef4132879b17be19ac46f8669128212740e6826885730ebc4498447064d09964758814816f0124447801d0eee052c05b8b6e838f030c22d40b7816e012455041238ce21afc334894106b2048c22e40b7803a01243bb87db016e1cc40dec88f1bde37aa05bc01d00921f6c44780b7102a1ddc6f5866911f636f205bc293003a01243bb888f030227a405b87bd037a21dc03287db1bd619a44a08d19029600340e38a6918e206fc0e6c5470b4e224a0e3c7db1bd619ac46f8669128221d44298741038e099451c844b0399071e4a0852304ce060c0e38a43112502de3ed888f1bd619ac46f86411a3221d4429874103120a142848511130e37746578259088a02da143c9c700c3238c33688c6809301840c080491a4d082659e8d9314a9012600e80610ef20824024882b138e191c4a08b8f15dd08261a282eb0cd219ac4a088df167a151c2d38aee8093041c2bf8049013e08b446386690cd6250446f88e7167a152451c8d8112ed07fe208863a80c301840fdc14b013e0bac63886690a8e32720fcc40d071a118a0f6c4b3037e07720a6cb6507ae05341d341c7896606fc6a3414d844a115c298408188962d92030c061003a020416182b10ec204ec3b5408180c20074040876b02761dd43b0413b92c62c82094c8a7135d020600e87190ede1dcc0c085b50efe02043b08963028a10445ef86690cd6250430d88df11ce043413782690022151c2a4825904b628e42ca83b70bba1114284835f0d29020600e812900c3060400e876508a61d8403082b30101018600e81810eca0184040c76b03aa37bc4634061803a0604030876112c610440408bde80c31d942da877f118e19ac46f822d0e321dbc3b980610a6e09a4137825904b625dc0c685dd1c0501863b2857f027606243b185b50efe0184372413b814e1c643b78773038e04ec0a681cd03ab16d43bf41cd845a231c33588df04ce0a9c5a18976838f0a4c38c876f05d6127c334866b0ce211144a0864111be239c35f82670a8e152412c82a70b2a18e40e3858d0b6a13543bf822d0a1214440f681fa838f1dbc3b98401087610b423183b106aa0d5c265868e83030ae40c0801d07aa263465485671181060600e85670f02228c44b814b17661cc40c0840108221e941598484830300742b387811146225c04f8537175905c61a282ea828716642a285790749048e09184250d6a17642bc85970b2a112c28a85f4825315fc6f441238af611142cb40c585fe0bec4298a710edd020e6b9827280ff02ac380405780261bd40418056803b007455f407598a2031c2248cb30cd1015e17482eb0de601b4104841e803b00745fb401f8afa2e3c5c18717046a089447489270cbe0bac134811d003d012671c879c808b08b45c1401f814a053a00ec02b008a00742b3884b193e011400e802b0ace212c41f80571b690076022802b003e00740248075050e01fc71085671ada1e9448d8d33057a1c5c38787310fca23a432f890304ba0ba40fc8a4080ff27944604049808a0124015801d00eb172402bc4c312b1012600e8045003e1ec41d680d1050e159c42e87551182388448d8717124e1974024401d808a00ac00f801d00ea0f9c41f85b50642015c07684ce80eb0c0c4df801d808a00ac00f807507ce20fc2da832100ae01f403f8123028a2f7c56386690cd619c400e88fb1282237c35f8c53088e20cc06285790af6127c4758171014225041a38e3306b22392091c5b5107e11f203fc3e7143901f640d881d1ac6203a02bc3e7007e131c55b83410616015a03ac0750286095402285671266) (ReplayFast.packedGroup 6 0x8543d1800f08aa022c4d3863f0fc60664398890d0c8e09ac3118e3c85db14344a540698f8222bc4548a93048e22ac118850d17061cc43fe874910ae21ec61b84df0fbe08540344247801e091c13b82ed141e068c18487c90f8a1f0c3db87ab071a1264286822d186d0c26123827705da066c4d386e7161a0c0e2b882fe85db1f0412388af152609d417688a8848f158400782470606283c1ab887110da1edc118849b0a1a2e0c3988c370276137c3ea43038f8222bc2b888a911560bfe1188b8085db22ac118850d114e30dc39884df05521f7a123c00f064a0dac12387630f9215c419642478116158412380ab0632128417f88bd060608c428682ed06110bfe17f8e150f450bfe2b0831904620bfa1d2c8a702761cc21ccc7cb123d091e3c1877f0efa08c424d88a70a1a1dac1238c3686d70dac1cbc3eb0ef50e3e5bd8d6c871b1f142b887c109be1eac616813b0f0e1cc4506891e871300e40784375976e169a1b7c41916650dae2b785bf09910da66c288b510d60fac4dc43639b0a0d5a1afc3eb197d0d5e45a8a0f10d50cb604580ab14661e1a18cc00f06320cb45a7834987d6333a196cb6306430fac66688a88633003c18c8321169e0ca61f585b7197e22da190c319001e22b42db8d85116d0c6618c8b4f001e0fac65f857106420b8617082768643022c0558a330f410c66456800f064a0fac2b785bf1b0a13220c9c1930d8101e615e807886271e7c3ef819d00fd0c262cc87150d0e0b42176c57b0af21514286888910be003c13d84410636113c02f848912d619a434e86cd070a0e2417686870cea04d41ec860306de323c2008aac8607169c389861f04790bfe2b885a70e2618dc286800f07d615bc24a8533070a1c54343870f12061c5c4748571001e16141768401026a0dbc22082d1874611fa15cc4090b09091e09d84df0ec908f618d83ee8423137c1b4410983420422094c129033a34d2094c1290f55081669b87be83ff051c2f8400f801e2fda0f3c6bf179106f627984b50409003e2c782e5075a32dc00741b58556353a0a6cd4d128904ee154894c8253065c359412784e6046e0d184c481c31e7c31a87de80d71af43d140698c6a1e7a02ac9311471003e0078ba4805b0274016400f803a04a4123800f00aa01a4083816700d6046c070822d1a4d038607088171a6e0ab45a6882a823727ac3ee40e193d612742da87dd113e22841168b830e620ab469b406b820e01ac05a827480d3003c034824680df10ec09d40698f3a0b04139817b0ddd0156007811a808b108c556400f848e04a400e800f0582059c034805505821c743c98797179e0ab4398857d02960bac334867111f6188c4a086bf1432165407080450f1a097428d81fd017628ec14b821102ea079c07d86150c2e18642ea85f5170a02740934045855a1cc45e782c100d616d424e87a3008a1e82035c2ad0afe06f2034c247001e04a416081b500ab104404c814b00a9003e0078129048e01ac034405597be049c02a406b82962dbc11e808b0dd208f4037853905fe022c0a58bb1044e0bbc336861101b202e4035406f847a022c0a5822d05de19b430880d901720534037839705be10042c684d50a6214340ff89bd161a2bac36c41ff80d61eba0a6c14b011619b430880d90ce21afc0fc80e117aa19a44a080550802163426a80b9068e052c035880d01820532035c80704e5015633886bf02960ae402a4069801e04a4123806900d607fc168827501160b7c5d882ff937a348216fc14b16ee08bc53242d1829608d469741ff8e6216d40ff814b046a0e5c17786710d7e111c230406b8252091c00780690802103420182d100d621f42be89110cd219ac336894111ce18441a38a190b2a019c2848bec80d71cc42da806b03ff1af40ff406b8e6210440a5806b08221ba43e78dc90f1901ae139806b17e20b7c11882ef0cda184406c80b9051e05dc36042df8f0e310c3d542d19226091a110c4f70f0d049e33686710c221afc09380de80df08d41cb8a8880d726f44f5899680d3052c035891305720884037806915710ae622583cd19b61aec152c8e71559092e4de8b47132d088612589130296244402ac46301c219a4335866d1282239c308805480d7052c17786690cd619b4338894111ce184435f83cd08c60884035891301bd088623180e1122601565ea834701be0ee45568bd105f60152040c2f11212042a02ac32d00aa0a92007c5cb0572293c3d28411025202643aa88850296148c16887170e1e1c5447485e911ce1afc17780df07720f3423183b5001e2f44196839901021a5c11085ee85a3148c15c8a4f0f4a104409480990eaa2174442814b05be19ac336867111ce184435f83b901be03841e6846300d62f4416842df949e0ae409489230f490b4619682a48573293c4568a4f05bd0a961cc86990d2e19d42f785791805099625e84fd165d092e5eb86c2848f01244df420b945209da094c01d02521dfc2da801d149e1e020fdc2ad142507b616081fb04e906060b6877c8253012400e87790ece0604094876303da07ee16089bd17c504a60c0801d0ef60074024876703f609cc15681290e6107ee00e877903362f8c0f6c2a50ec1060600e877b009200743b3818114461d8a0c0c049003a1d9c2bf81c903020b041568167037b162c000418184f2066c37240498092))))) (q (q (q (ReplayFast.packedGroup 6 0x29020eec483097a068412381dd0e62069c2be8c908477013c03484bd001e0c6c1a487830ece1dfc2b881a10932324402f81a70cd208ec0ee4321863623d46484069801e16dc034420997061cc2090c13d0132299a07ac57109b619d434782090c8e238c4a0866d1a7e07fc1754069801e16fc034407f8ae201fc2d3870b138d01a64558069009e003c07a87310afa22bc3a488570ffa095c0908bb3138e04e40a3864711c6188c4a08703052e165456e83f909e1048643d874908aa1dec00f832081eb01a40278293115e1d2442b887b0ffa03d4068809f00fe22a4324881911d6238c336870300ad01fe04f85710a1a169c38b870f11d2240c6cb82e900fe0baa07ac57110f61d24027800f08aa0eb43bd83eb199a22a42d387170e1e1c5447489030d0e0ba4175891f046a08940a78121023e284407a41ff827207fa189c255167901a64558313009e0dac39888af122a21ec42b874900d22e3a1b5c2e5168e22bc3ef8d1504290c4e027800f06d61cc4455804f001e0c4c190877a8627013c5c7870f120622bc3bd8d4313c60c4a1b5ca11168e0e5c66688ab11520dac434407b80f622da1b5c50d093222bc16687de809f003c2db804e869732f440c43358f46229c3d041818efe06043b442d18dfa1c24353894111d20b4469f859505d6144c0a38b32865b1bf4384894111d22b745e08bc3089e176a184c3a306ee0dec1bc89c0860b15c466c86b10d5224bc47489030e220ba41758a4116522b742ca8d3f00da13341b742ed844e2a2c0b6c16d0cd9073609e8099039a247a027c04f0b7e003a151c121029d09ae09c8be882db1844318897a809f05b45af804e847b0d7c457416d809e2c1c0278b15009e05b4234887a82db05b42b8804f047a027c4a58b1b0a1219ac46f89031b2e2cf452a8bf30812096c23488570e920d2a11ec16d009e15c411e823105d219ac4818d4308d21ff43ef82518f3e0af4262827282db013c007816d0ee60d7c43d416d809e05b458a41e98ae21bf4384894111d2165456e82e905d614440908235029d05b60278b01046215c400782e90cd219ac4a088df1206165456e8d43123e2fcc2c28c9b0a22102423487490f3e215c3ef868f02da094439881e9103223ac6f688ec83d335340f442519c6a26620f4ce5510ae1d24599416d86be1ff43cf83830fbd04a6507877080ff2fcc20482250272338411a85f1132a08b45e986750dfa1c24269892703d2096459e4015802a0a9a034c7170e1e23a448180578ae22fcc1748db705d6161464d82350272335a027c04f00ae1f2445e88b702da208202bc04f0ae201a43d787210f6a1ee43e287c30b4e1c5c38788e9124e19744818d43123e1e1c03f87ad11da1bd417588eb023e015a03fc7ab057a04a41394069809e01a403f8883054501fe2b8823105da206c3a6887f10b21ffc12a8cc31636252c03d87090cd6142426e858511be102447682691bda1a3a034c0691106216c459881d036201fc11b87a3115608e439881fd149a097432a88fb0832102433089030cd22a2c2b882951bc2290203fc1b111061d442b8800f08aa1dfc03f8731107a07f452688fb083a19a4128407f9a6601fc3d183990fc509465e182eb0242394a03fc2a9183501a62b8823100d201fc3be823d1152050c3f0821589be01ea0a1c7a1057a316c586407f846215c4174807b115219ac26f89030fc2247c0d1807f0f4101a60b6849b0a1a0b343e783a51031013e0078069009e1c843da87b90f921f143e1857102861eb43e08a0f0f6e077c38785a683bf2b4420c809f0b360c140cd41cd95320362018c14700622b020a1c7c50a1a15c4007838d0b061bf44a08b8f0e621f04507813b0f6e1eac24c82cc809f01a4007804f0e9a21fc42c88b7116615c411e81430ffe027c4548a0f10d61934568818b08320f440cdc903193607320a1c7a101b60af43f08a8b120a350a06dc273161a066c454404f80d2003c0a188bd0ea2220c42d8251100222ac507886d009e1cc40ef89c6809f2b442048419006a220c3a8885b042a1e8c04f85710c7e1f8c027848d0172036c30386091282240c5208c050da9094611b87a31afe1f8c1138a8b115619b450786110c6221b42508ba6846f04f411b42398556316c4d3414380d2003c22a82310a1a2e0c39882ed04a2201404f88af141e21c401a826b020e18fc3f38239091a02e406d86070c12250447381430b4d09ae61187a684a3126c4578a0f10e200d45ad8b7c848f091c09d878905560cd2123c79f0fbe013c360423d927607d6482891e80d3003c22a824700d21d8c3d687210f721f243e287c307d614342b78495059a1eac00f873110521e1c02786b2803f095c00f406980d2091c6a6800f04a21e0c3ac885f1112201445e88b707d608c424d856f170612ec3988871063607d43f3823d06e22da43d3423d8d9e08f2128c2471a9a003c2b8826b0efa1d3443f88590ffe22cc1f582150ade1e8424a815d061203c401483a3065a1f845b4873104ae094458d432d8462350c0c48d8d0e110c260458b0d0c7e1f840cc8b990e6109ae2b88069048e003c176877f0ea2220c42d880107d608542b787a3092a12ec0ae886d04d603ac07880b900520e8c18d8afb0d521ab448185fd148216141998401083210241c281f50daa119c2668441138109ae3a8885b1106) (q (ReplayFast.packedGroup 6 0x22426880f9036e189c31489950ba219d471f81eb0096106c051810c80f3077400d8523009e232417482eb00f2200c15f806883bb006c00f817d82fa207a038c56700e1031600f8523018901c6038866b11be007c00d881f1172006c00f881f0a46013c40182ad00d205f665e8b6280e301c417482eb06ee01e609b8225046a029400f801b103e1d5442e888511d6191c32789410bce01e429481df0b2901e64a0807916c501c6291804f00360ba4118822d02fa01a4291804f045a05f4038824b03221a2a038c523009e08b4118821d0f5a1eac03887c080f323ec28681dd0b4d01a63e38d6d1005007e184801f05a201a4334866b0c46250446f80790ace04a6182801b0e621d5442e857d04ae24344778597052a0a5c0538173025101e6291804f0036159c3d28a21100501a62918079118e0b441848069003e003c22a801b05ca0ba410e8235044a0a4c1b1801b001e115400f82d100f20ba411a82250aca0a4a1bcc3470fa21c941bc429385d61cc43aa8885052501e6034801f0612148c027801b05d20874116807909ea1a2c5108497135a0dea1bcc57d076901e603c87e485a30c2400f8523009e006c007856705a10d4604581a886330acc158878885a315fc3d28a2102ba10cc15988031bbe1f941ad82a3811606a416840698ace01a2149c14f054615f412b85970373247408e406980d2007c184800f08aa148c027801b0e621f1c3aa885d110a1e942be8a2110062c6c1a882570cd219ac0c2818b0c46250446f82970b2e0c14094c125169501a600f83090a46013c00d800f03720da4149857f0f8e1d5442e88850f4a288421982b3115a200c2758ddf00de1f9444383f3070d007e1848523003604a418c801f0cd219ac4a088df0ace1cc45c78069165a200a00fc3090632148c17282e9043a08b400f868b06c7125424b84a306f60de40cf81e508d200fc582401f8a46013c09482e9045a0c64007845500361cc43aa88850fca27ac401801f16c50c6659585230252006c39887c704620ba433588df165a148c09487310afa0bfc184800f0036200c18c836311590ed62cb82a385d60ba403682a28613006c3c089f10611068e0d18972876309244a54397872e339a022c57100890ebe2af8d7880eb157c03a43a58aaa3242038c2b100e1017e2aa805e815b156c05641339a9a04ca1ccc49b19250e5e2af84f8871b092437b4383858614021bbc2490acd0db612486f4862b09243294285864a370a11dc36d062906e6094804f00360c242b2827b0afe21743aa87c70f4a28844018ddf0fca08c4174866b11be0c143368631031218fc4c3828503a6029c12c850d0371064624b8bca82530644027801b04760ddc2b3812886f712544668ad71b410de610e8d1715ae1f521bbc01b13e21e0211dc01b04760da625289fc847708ec3e34191809e0c240c8801b0aca04a20bec2ad02f904a61b48d6d100602941ad812886d30ab415888030fca02941adc8c7028719a4335894111be09a42a381428323013c00d835b0aca163c3e387e504620ba433588df1562200c0528269115a25dc234819086b7006c1ad8565173e0a221adc01b0aca1f1c40180a50c7d0c2600d85650f010c1604a825b84b609a2168c8ad125a163211dc49b16c5077e2a281de842b135429741e985d636dc0ff80d3187e0a020efc35b18f507762cc805f0a8e0f3c14041438b4e2d8a062c0c50ac904a63f286f91349031657a88d080ff165429482e880f708b410a40798f4a01e44014069801e0c641b44057966a2bc2022c5790af61514022405195161b52027c58f00360b942e2401b801e16fc00785b700fe01a433f80c500f6027c03f80690ae2013c587825511d61bdc32388e300362504028866d0e062eec02b8ae8809f01ec2b880c501a201fc027800f14221924435887f0e9a216445981df15a219ac387841908120bac2ca8139028e2d9203dc0c500fe01a41728469116e22cc3ff823702861f8468b84df00f50316007804f00d201fc23483490ef901fe00785bf001e16dc09480c503ba013c007807f142221b203fca1110e2218c39c885100fd04a6062800f009e04a403440f58ae2169c38588ea818b07a40ee804f00d212f406287511106216c45e857115a2106420482d101ea29043f184d50daa067c26684810b2a0c0423940c583ba027c068804f00d212f41d6850d09320e8c18d8ca100be181c334869d0dbe20dc4638a71018a0d6c180823b11121f9c0cf848109aa122429786c919ea08d41128711089e0f5a11dc571061201fa0f4c04f00d2003c11d84990a1a003c034804f03ba11541a487830e321dbc3b988290ae20e8c18d8ca103d2270402f8a41089e19a46f2423b86921dfa0eec00f0b7e003c2db800f009e01a40ee823b025201a40078305141e21b2182c069001e0c141bb8a0f10e10dde06183a30ae2169c38b870f0e2a23a432e89030d0e0bac6db888117e62ca464d86f107b2051c2048c08860b283c4074129869204a211dca1106922a7c35741dd847603441928069009e07741bb836f034e0dac45e875110b60c1440e4377890620143f5857119b224c46d8436f897a0684021436b89320c6c1418c910ae220820eec23b01a2013c54f89a704760c6c24c8ca100be1bf43348069009e0bac174813d0272087411681dd0fe21ca43fa880519c2) (ReplayFast.packedGroup 6 0x1ddc118850d118631ac034404b8ece2c0438c876f0ee603b43bc884f0ec2092400d87770ef6012c3b888cf086e10ac072404b81da1df43bc804b09420c942bf82490ee61dbc38c8447186203dc28986690dfa1b12076c77b08d216fc025877e80d3233c3b8404b86061df2015c3df0ef2047c4d7400b80d2013c07c80690016163c17281310056012c076801d0ab22b5441f87ae81db0f9c05785b70f92333c0a1404b87ce163c172857f0096053c00e404b87ce16fc02580ed0f89012e2df85710afe0f9c2c782e50266012c66787c319a202bc64483c50f561004655413382660f9c0578143878a140c23280f08267050c05783e702661f0a0a1c5bf015e15c41f385a70f821c3c48183c50802162457c89a10fbd00ae034800b0b1e0b940e4814302aa0d9c01541558b7e16dc41088bd197a08f445b4143839201a409883e70016163c172857f028600ac0a7cdd115a9050e0348131015e15fc2c782e50b7e050c0a7804b05c1053e2df88ab015e0f9c4548ba300f61f7c0d18276828701a409880af07ce002c0a1814f103a055464487e282ab06c411382e90cd219b447d863104ee084c0c180b9163207420a7c571197a08c424d894f191234120a1c00b069622aa098c04f00d2002c2c782e5102a156400e813102861ef2098c8150b1e0b942ac801d0262224c1af8890826320542c782e50ab2007465e80ad8b7e2252034c00b009e1ddc3c080ad00d204a60948762818b069c18d8499074902b6034876307be1de4056878303da1d840fd8df10ed502b61ef87791c421d84058820a80d302b43be8df500d21e0c2da877f07be0f8c3bc8771088e0d4c0a2843d0ec102b603487830b1e1e1424185b5030101a64f780690ef2163c3c2848303021da40d88d830ee202b448d406987be01a46fa877c80d3163c3c284830b7e0602005c04f0b1e0b94062813100d2225c3e380ed07c22b840054069809e04c4062806907ce0b8c07687c080d3163c17287bd00d2224c2aa801d02870d244484131818a03543b14129999e1dea06aca9f0dc90316027812901f204a40e4804f0b1e0b9406285b70056334c1f384b6818b013c06281290262226445b80af12b20f9c17180d48263163c1728555003a16dc44c82e3115d04a602780c50eee1e043c189ef03aa16dc3bc8d4d0462047c5028761028a0d0c098876a823f0f8c6b18770818b072402782e5023e031407c858f0b7e155c01540c58afe163c17285c9023e03142bf804f0b1e0b940948143112e02bc712414380960b8c4494129823e031402788ad07d604a405788a902672e8c4b941299b0a224a08fc0c513dd04361b08c26818b013c2c782e50aaa264c00e80c50b7e03e644b80af05ae09da062c993009e35340628945009e264c06280f9021a1cc445387e3183209da086c7df055209d207cc0791155031605780818da211b44484079844e126c108407780ee04ca027c55700362dfa00fca4f00f2092400d804f003e1cc43aa8885138e2ecc2be828704ae191c09e81390c46250451d829700ce16542cb83f903fe14243094079810201e4051c983179501e6040880300f2006a027ca4f009e09240408078809f013c040801f0036200c3d2809f18be0d6c3f2404f949e013c00f80990102028c124801b0286248c00f40a39006006c2aa85590fd612743ff404f8102013c1bb8b250f59013e040804f003e028c33588df11ce031400f80810132200c3e38269115a151c23482ff1169031600d854104922e2c2db87fa8147007c040813d0a46028c00d82491b760bc2051c93b0f8d022609e893b17d60bc2040ca4f001d01fe4638bce80db24a449140458ab223ec4a08c411539003e00f807f009e003c3e380d1075a0e3c714400f949e01142c78081001e15640364081808a013c04085590b6e207a040c045003605f2022c0450a9a01fc62c40458ca6011403f85bc808b01fc11888b50412013c156807f116a126c286888510ba1d5c00784550462020416a80890f4a10cc0aa858d09aa253c29788ad0dc224b447381a901160112044c01f093608c409e809905de299c1938669079e017a040c04f055a01fc0078d2d01e622b4027801f046222d4286849b01121e9409e80a3013216342008080814708c426a852f0dd623a449d40898866362c03784eb110d01fe2ab801a80f315545e5406d95ea2b52027c5230aae013a00fc557003d01a610c8ccc80970d7c2e4401f8a46013c02580890146007c334866b0c46250446f89e500361e043d287c7074204a4401401f81460224025801f001e1154291804f003613d421988c701f20c240ae806900da285c062819104aa1cc42be807f1b6e01e438b86470cbe199203fc57d00fd0316291804f0112006c0078455003e012c051868b00d101e64a0834711f6220417482eb046a01e40a7406d8036148c027800f08aa007c025808901460314034c4f5118e03e403482eb05d236dc036829281f30b0c17482eb0fae1f4439287cf046a089412e857d029e06e41bc40a38112012c00f8523009e006c0078567103e1e043d2815d08660acc0348c5f0fca231c33588df04aa0acc1518268811328fc0ee4079823e2ef4038c5470501012e2b38071003e006c40f87310eaa2174442825d0afa077403c86690cd623ec31189410c3607f428d8295052e019c5c7859502ea))) (q (q (ReplayFast.packedGroup 6 0x1e603b804f0b7e01e43d6880108d215c417f87fe80f3002c1ef85bf0ade32fc09d8495018a01e40d3828f0172036c43681b90fc600d409e8a8b044e2a1433681830c22035c13b40db8ae20bfc03d87e0818b03143e240798276002c06d803506ae21b403c87d481b704ec06d81b90fc604f41138a8281b708c40eb86310cda24ec123807901b60aac3d040c58f861eac116821080ef163c1728077018a092402440c580ee013c00580d10b1e0b9406284bd01ea1fe4447836f0342052c2e481a7023e1cc417586690cda23ec30881fd102a25f40dd82771afa022c162813301bd047e06881a11a11031603b804f0016031439880f510ca1fe444787bd02960bac334866d11f61844539808b029a205412e8a5d17c903d600d85550ae2241c21f40c5818a21943fc888f0f7a2444336861114e6022c71085690f3503162b88237120e1fec3ce82ab18b61bba03bc04f0016034403b8731018a092400d874110ea214c43281c70f7a03d4124801b10a621d432485bf1126225424c831b023d071e124801b038e02b2062c0d1018a16fc0de81d10f7906f600f801b0aaa2c2203bc0d103a6092400d874110ea214c43281bd00ee03d640a85bf112a2f9412485710b4e03d438b809b11d219740f44077897a006c2b886490b7e224c44a84990a1a0c6c03d80ed0fb6069c0cf8076837b092400d84550f7a092400d885310ea1d042b8804b0f3606f4384871719c906f6124801b038e225442988750e8223a44938a8b17860bac17487db04d608741578caf030606f20e3c249003615c40e341d5995e18840468b38834704f404b89250c1e037c0c581a283a703440e980c5818a16fc06881d510ca1fe440a889506de15640d3846906d6224a062c5710b1e16fc324860d003621943fc8895112603141b741d5803e006c2ac881c83a716fc0e987bd03a2074e00f8237037107462b88895038f0bfc5f241b9900208e43d1416d8ff22c0c00d41418492071a06ac13d012e0502027c8af01aa013c005816d10ae21ec0dc800b0f8207440db889c83a321a42b88249001603441ef86490b7e15bc45488ab092a0c820e7c571177621e438a814b03cd06e640c8397036f0924034416d81aa002c124804f02da21ec42b87490ae209241d68455009616fc45583b116361424334866b1282240c2cb8a410b0a113426e842082c315c417f831b094206140c5803504920bac53186690cd619b4060894111be240c34185950b2e34fc6568a410666144c226838b02c106a62b882eb093e3624542866b089e145c1178cb483471844153866d1c81064654281d904d632c43174181827a025c4f982ea81ab0354457405180a2196c675417d9a361b9a06ac7fd0016013c06a87c102fa2274223855719c505f643485570ae203441ef85bf199a22ac454831b1aa6206406185a70e2e1c5432e868719ba2a720baca9f00110356005855701aa05b6034889c81ab21a4005803501aa1e7c1ef896081ab04f40b680d5103105b61ef856f0b7e1254455823102da24ea0aac0510cb60b1c0e7827c829f163c1b380690f7d050e0618c72826700a44f6412d92c21e1a06ac0c314c5031e3fd879d17fa2a5a034c44719c5013e02780b7112222bc0058dad113901460618cde809f16fc0274045818623ec0228b2304f9013e05b85551612007c448402b8b1e334c00f86fe801700ac0058b1c809715c412483710e121c5c5208585081616541b084cd0d1e0714471866d16360142015c8ad0017002c2c782e50056012c06a8ccf01aa013c005802b018e01a4124858f05ca0074025895906520d7c3e1874d10fe216423b840108622ca441787a0818f002c01580d500d209242c782e5003a16dc005802b009e0354034858f05ca012c063812c826316fc45e412d8492163c172801d12b211dc213842f025311ac44540c7801600ac02780d500d2163c172804b018e09242c782e5003a256423b8427085e04b208fc50d059a15c412b8b8f00be0e9438b86fd0cbe290464d8b29052e0a5426e83f702ea083416540c7801600ac02780d500d209242c782e5003a012c2df8959060611dc3a8885b110615c406340e58492089c0c4862d03a501a64d6858f05ca01a400e80e50b6e2012072c58f05ca01a400e87ad01ca03e62df880081db123c2ca40e58ae2163c1728069003a1fc4394850d0462126c50787f306360e64244850d0ae2240436486df0e2214bc2998ba109ae13741ca8b3281ab002c01587fd0492163c172801d01aa16dc45740d5801600ac02787fd0b1e0b9402580d5107e22a4124858f05ca00742df88ab0a1a15c4508856f10d2125418d837481ab002c015804f0ffa09242c782e5003a1f045c3887b10ae1d24124858f05ca007422a83ad07622c6c28486690cd6250446f890315ba2904594844d09ba1a3c0e28420818f10042188585105e1e8a034c58f1605013e0158069009d02de00d889080d3092400d858f05ca00742db88990ae222441a4835f0b7e1ef444982ff1129013e005804f0ff1012e1f58b03003900ae005802b009604a2015c76700d21e0c3bd81d50492006c015877680d31d9c124801b0eee0f7c3bc804b0ec603543b382490ee61dbc38c876908b6246c063871711d2249c32e80b680971d9c02587830492006c3bb877b053a1dec2da877f0b6e1de44d782490036) (ReplayFast.packedGroup 6 0xeec4c482c3068a01dc1758df100be19a206dc4bd08d215bc2da80db018a039443688a11166244418d86690d4e250464c40e5918e19a433889410d7e017c0a584471486320c435405f90ce017c44f40db84ca0eec71d404580d60064014800b00a2011203fc7f30ff6052c3638975023d01162da831f080e127403e8045114220040a0881c80fb01f44074045893a11c425986ef0296111c64186b9008a206203ec7f30282219a035c0290032003c2db800b01a201ac1b781a10b6a069c0128289025a1cc40ba846900fa07f447d8669124611f43ce406b805216d40148019001e16dc035807f01ae1cc203fc0ff134d01ae0148019001601ac39885b7063e036c122807f1be2052c0e4862b1a5501fe2598817008a19a4491807f1a6d036e18f858f048a12cc49a406b8b6e03fc1448d25028e1aba007c02901b600a42db80190052002c068806b07e216d46668069001e224c6b1888e80df007c5d840518b6e00a200cc0290016014400c87310b6a03942db806e81cb16dc2da80e501eb04c445040e58afa2c6c4538669128220cc21f40d7914237c421e87a2803300642db85b500df163c2348d988033035c07285b70032219c223813302960c9c49540198b6a00d42db858f16060064400885b0ea2220c450844700de06243f18e3b034624e2037c8830ea2216c1d6857f00de1f8c71d8181127101be0a58c7512b606041c98122803316dc07b8019026a052c1a28439056601bc71d84eb0fba0d541a8863e803308c42538035150a0bbc0c4866d0c22037c23480970032031203ec07d102d035e06882ad0b6a16dc06b886d10ce111c07a8231058e203a06bc5b50b6e034407a846901ae01f407d80cf11650146014800b00a21cc409d8868829b163c02487f8827716d42db88ab02761efc0a3c391088e256a09dcb1b0cd225045c841338b6a21b2098c14b175504b605882c104f1043633d801b111d01ae2c78b4900362192034c02b00362252028c5b500d601442db8869115604343e0828500d210e42c684d50462313c44e40f781ee1fea034c231068a0bbc33886bf00d2047e6b387fa821b0acc3fe80690f8101462da82ad0b6e034407a881900a21edc43688670462111c1634051855a01ac2db858f01a203d440c836700a21efc6d9803501862b0454b834480a304343e2803501860142086c14b0186111c32d88db0bc6320a07dc58f1b32035c07bc14b088e0d4a035c58f00d603442c780f706ce006c3de88650b6e223c2da814b088e0d4c44a40f7855a03d61398d4d12da204a072c0e5049215544d640e58036163c17280e50ff103b604b8ae281b7163c17280db049203962db804881b71fe400f8b60818b10d43ee40778f1a1e7424e847c80d72c0c05b406984620d14178866d0f3e184444e809714e5017e286873e805300a458e80291159013e46f81d48053002c014805f009e229433f84470b1e19e407b8ce880bf00a4027805f0096031444c405f80521f24014804f10e216fc45e867f094e08c418d805f1ab9012e00f81308053013c0058077009601ac0148731018e163c1b381cf00d2215440b825d072e2a743fd88fb034219a44918d4b0f3900a617280c7097a163c06d814b036e03940d085c904ee022c1df853b03ca00a406f861111fd03962c783670ae21fac061844718ed036e2c78367039e034442a881701860e5c3fd836f01b6069c6d5866881b7068413982ab02e1031e06880799a9a05d2036c06d04ae09242b886691772036a035c04b00ee013c005806b029e11a4072406b80d61efc03c8e210f5a1e1c058810904ed01ae234858f0c1a01a403588670ff6227c01a84a101da0bb406340ed806a04f453180b9051a0a3c10b819481cb163c1b3806901af219c40b80cf113d01e60db87be80d706dc12481cf0ae21d1442a8867113e0bfc18d84a100d601e428b81af01d901e60a38139006a09ac2f7869703aa193c47186850e060cc41998a4106ba0e6a035c4a1006a05840d4404b809e01dc062807900ee013c005806b0e6211a4025406d827a025c530404b87be16fc03687c5116621b4441885b0ea2012c19a80db09420c6c06b40db84ae09242b886690cd6188c4a088df12060a5c56e890d1482278409283f9011a043206bc03504922f0c1758bc5026a07fc4d480d715ba1c5c38a89270d0e243406983da81af095c2b88441089a13b41c283330d021a243118927052e243404680fa80db095c124857100da041c06b87c310b21d3458d89990cd219ac0c2818b0c46250446f829715ba243409283f9011a174a06bc2570ae22e3c38b8c6d0e1d01ae027807908d216fc00580d70f8a22cc436888310b61d4401a84a10636068c0358189044e03940d7819081af002c03d806d07fe15c417f85a70f721c843da87b70e2e1c3c474890319420bac1748a4102723382036c06d0f8621fc42c874d00961e82036c57105fe169c036878680f301dc0278079018b0f7c667407980ee0f7c027800b00f21cc406280db0f5a16fc65f80d70ffd036e1ef857101b616fc3e289f90b4e1c5c47489230259036e23485bf01ae206c459825d046228c206bc8a7103a033c43640c596e2013a03cc04f001601e42df84690ae2163c56a80c50f8a1f0c28685950e2e23a417482eb045a04f411040c5818a21b445980cf103903162b882ff1825)) (q (ReplayFast.packedGroup 6 0x34469440ed89be1d0c54540e59216160a06bc9e516fd03363e289bd134d031612e83ae8183052c48382eb0a8e2aba05bc9db114502ce483853f0acd02b6020802b17a5024e46089df114501ee09e8099021500060b3834d0001013e068828d017204bc02782a1005208b426f8c3880d71c0c0158755110a19b4381806a80df200c65488a280db19b4381802b00d7326c020896517a62efa034c41909c6162202fc41d0c36042c0798a2700ab36943ee404f839a151434f4049951a0942020c419198d00ae2ba82b8802b005452a401f8036029c0c6826e8037024c2ea400f949e002e007800b1639003e456800b8016003c1f189b9003d002e2c7802b06ce006c40a800b0082050c0364041803e2844007402b803e1274007801f193e01042c7860d003600ac03d85b707560122015c58f0c1a006c007801f193e002c0688a9f00822844036804900aa09d200fc02b162a00ac234801f0b6a22ac005804f029600ac241800f064a08c45f386690ce21a9c4a086bf068e215c2238c9910660d6418e857900bd013e015804f15d900ae027800f003e00ac2da800b01a20c8c02e80690f7e1f0c41187c480d32274455800b04622f9c3348941148622a202fc57b0cf90146223805080bb0f8c037402b8016007c035804f0082163c036804900560d9c00d8815088e0b1c11885b500d100ae0a5806b01a209cc13a808b10260b7c0bb85b5005601a400d82310e82214c6be8be714ce111c3cd86690ce203044a086bf11aa0e9a027c5b7003d012e06880b2803f007c027804b00160344007804900ba22ba027c00b01a2003c025801f0092013c02ec3e300b9013e3e0804b0ae2003c00f804907c6002c3fe889d0e96052c1978131088e1cc44ab8401078a0024045819915c61f7a00fc04f001e002c068801f07d222bc02ec4bb061e03945bc404f80ba11a42df858f00962c0c00d87fd0f8222ac22a800b10ae21ec3a48bcd0e121c5c5208c9b165213740278c110841017600f800f07d2002c068832300de002c2df84550b1e012c581801b0ffa2a4c3e088ab0ae2215c43d82310e9222a45e6850d0e121c5c61b859319362ca426e844d009e108200fc58f00962c0c00f807b0036002c43a885308aa15c43a087bd0b7e01a45e688910e121c5c5208c9b16521374027842107ea2e845f2404b85ca163c007805d07c62b0c02584691ad6012e00580d1001e010402585bf00ba0f8c191805f00df12ec1878b7880bf1f04455834b1151012e1398ba31026012c339405d8016163c03d857100ba0d9c00d87bd102a030c02f806d088e055202fc58f06ce006c40a87bd0b7e01a465e889308d202da02ec04100160344139881302ee1b442c78b17003501566be80c48097204c02e8217019a0a32020c00f00160154020804b13720f8c03680f500910156020800f01ee01542c588ce80ab003c07b83e30082017c02a85b50f82002c037814b05620acc49080d7046236a4056831881af1f8c07687a280ab1ff400780f707c60104025800b055a0afc2b78731098212c406b80550262227a07bc04b01ee01262c782e5160601242c7816c81ef012c036800b008203d6156806f82621cc2036c58f021901ae03787bc8083003c020806b193e01ea035c00f0082131c4eb806a80bf012c44e404180be01b407a88bd00f6003c1f184bb0016034402040f580d601b4025800f001603442c782e507c612ec2e4804180820396234832280830c3c1ee833f073e010206dc6690cd623ec4818a2d153901ae025800b0b1e0b940358cd3111e0534098873105560316710879a815b111c5718c75011619c435f855080ff18445ea407d99f2025c59b406d801e163c02582e50b9213044eb806d00f7163c44c8679003501b6025800b112201ae2c7801b1b5a19ea02fc04b0b1e0b943cc404b8b6e003c508806b0016012c124800f0b7e01b402f88bd10b61d4444187c514061c2449381d50659017e007806d097601ac025807b0f92017c118800f061e002c3d38469127636a445b866f0306143424d8637042a120203dc06b001e01b450186fd0e1225045e685710b4e27e2036c5bf1156012c457800b00f61cc43e08b1b10f601b203dc7c110ae1d2443d8bcd0e1229046a184dd0fbe013c157879e80d7012c124801b113202b4025824900361154007806b14221ef2035c57110a621d43a0824900162f34384871714822ca464d84dd009e10841fa8596809f326c49d840b0cd6013c347404b8b6e012a02ac8a717d62e0a025c04b00aa03e40078a11001e012c02a87fd00be148c3d688050ae2002c3c5893b0cd225042348db080bf10c44674055801e283c2df88ab00be0154398800f07d201ac03bc7df057a1e7a035c00f0016248c3348941171e16ec454405f80aa003c1f482e503ee2584162405585561e7c154800b027a1f7c2df88ab045a0bc433589031a8622ba025c5b7001e007c507800b0b7e012c02a88990f36225415e807b0fb501562df81bc8097224411b804a805300a43c582af0f9900a615582a90f11007e3fc801f01f1003e014800f16390146061865b153a015446d40459852086a014c00f1159006640b80d50f39003e035800f003200a4005804500a2036c39885b501b603d403f805f00fa051c12b8817153a195c3888b8f087d017e25e827b08d215bc07280c504ca) (ReplayFast.packedGroup 6 0x3132051c001113200bc5bf80990002224204cc00110a61d0443a858f05ca16a44bc889500f6006c3fc407b8b5212f40d08c5504ee351c0dd8d7c80bf052c0008c8314fe0fd42ec86b5084901161c884990a6900de3478575198900360a58037001a2f9a01bc14b0456087c02286d7006d01160a5854701c900de124826904ce026c0468187017a32b456c84490bd600dc02f8582806f1bf438487070d4e17a435f83db01ba118419580368037137c1168deb14ae19ac2a3857511be240c134809b003500be02285a1005d01ae0a58040805f01143f2881f00d6200c2d188bb018600ba035c001112e041c2bf891701620b042c683c908f222b2022c045181d017e2ba801b89b6160c2c485470826006a006c66b1872295c00688df082610142a3857300371a3c134808d00350116022814b00be01ac02087cc80d701145bf805f174a052c175866911f616a46de80fb1001017e000814b05d619a447d806b00be01ec3e08109043501ae3de807b00bf2d9c398404580be011404e80990b1e367c035809f8b561f72035c00100f616ac3fd8633005e231c0698db8808b228c46087e5008a1cc452d86da808b000440f80c30fca225c3e3858f008a200c5ee802f805e231a02fc05f0e6201ac04cc7310c6616ac4528a5b0fb901ae5a9881e80bf017c04c806a813b16ac3df40998b1e367c2d588a501f61f72049c5ab111d01ee1558273152e09b2035c63300bd0106061804080bf1f1c40f80010186225c022880300830bac017c8fd06d900b606189688003003c00088b10002003c5fd4015920a1622000c015027a026402f806b005a01ec0178107001e0eb417280d1013a12742d08d23000201040498a06813b0274017805f002a0c8c2d08411027a026401683ad01a2182c175856f0cd619b433883f111ce184435f83b901be3504231409d805e003c00a8099027a00b4543407b805e005404c813d005a01ea049c0b90462048203dc07b0b42023e09e882114d6315a03dc00f150d01be4ae82ea80d716a4017405f8b5600ba027c09919ed01063e4802d883a0bac01682a50cd500be4f28015013204f4175866b11ce00bc5a888a2805f026409e82eb0cd6010445d8903005e003c22a85a5118210744f185891b2e1cc426f880305b2017a017c099027a207c175866b0cda184402088bb005e169462b88a28083168c2d78092805f04f401785670a7e154c0168820805f04f440f888510ba230420e82eb005a19a433585470a7e15cc2ba857711f6186c481828100f6010405f80bb184a03f2016c1f505d5005600a804f0b421694035802d005e2444037866c805b027c131808f122219ac2ef88df0059023e05b881680db052c036406b849201ac4e388e30cda24441ea406b9b2a20aa02ac25504ae2022027c015009e16842d18054809f13d400a82c1009e01ac0478d4d0ad624fc1b4408f8b460b04066854f161101ae00a806b1306276c588406b8b46276c40e404f802a168445680150b422c72014c9bd0d8100560148015100a013c452814b00d620841758bb30cda1cc4037c61114f602e4503406d8bbe0baa035c7f71149013e40283770b56230200ac029075a0344027808f1952027c42a88790e8a01ac10180150cd6237c473890314aa2cf4020854916ba066a00acca90e8a21e442a82eb05d204e4112806d04d6238c3508b3d0a920054538406b80d616a4037408f80d601bc1d680d10fea1fc43fd814b081e241c17585730aea19ac338890313be2bfc35f8589013a0d7423185cf0cee16a4183820280d702cc1bb87fa809f00a42d585af00aa0ddc02740559006028c400404f8f4a22ec3aa885d110a027c22a800f009e19ac46f890314aa271c02087310336063462f8054809f217417582e9118e04e411287e500d6238c4e38a5e805f0ddc451402d90060c4c40f402981a2035c01487a7005e2d5c3f3804f0b5622942d488bd02fa089c0a582e70ce21afc0fc866d0c621844016866f0c6e19a435381c910be22243ac88b7115e3734060849b0296089c5338a3d0116023c221844904ee259c0c184d91af606ac47240c181720a3414782dd0329013e01480f3005d01264578d0306dd00be014885f0eb2035c41085ab114a052c024804f117a0bac334866d11f624043188b6d0462003c0d8849b14ba084c2ae8a8304c2097c05f85070a1e00bc28c404f8b52035a024c02901ae1e9c2d588a5029620843e481b516a620d2014c0d704c6013c02480c10b561e741a285a9081e241c17587a30aee19ac118873113be30e404584df005209d2060c5ab0b5203043988577120e30ac07688a08183353416c82ab053e05e41394049809e035c02487930e3a1e5c3c680c30b521e8c58d86690cd619b447d89030c222a7413e8c9b008200ac130825f035a1a3c33a85d503fe00b2024c04f01ae03d42d48049018203143a388a10e6203ec7024049903a205c60f82310296103c39882e918720aac33584df13be1f3c0458048809f035c13180f70b521e8c07f85ab0f3a0d1420789070aee1cc416c804e81ff03dc06b87870b521e8c3c680fb0f122d1c39880c58aee0e8c06240fb845a137c17486690cd623ec4818cd5153903e625e86c081ef035c07b82ab0e6215dc48385a901ea2ff452d88a081ef03d4102814b05d619ac48989de81eb16ac06b40f38f92)))) (q (q (q (ReplayFast.packedGroup 6 0x144372409b8132001c04d809d12fe002c3af40ad8942024a051c52301321d5c003809d0ebe002c687409f8da20fb400086e4813b02642d48756813702643ab84c3004a0084127405180a2022204cc9db0111024e3a7808f88d21d2a046c00b0b561ada044cd4d0e5d00162be8004810f19b43818c51015a0ba203fc40f13c101e618783c880eb08c44a1401d8b72168400e407198fa0322017c02f17bd01be21b830b19f901a6046825a8057136c034802b0d1d01ae20b8caa8063269c23688aa800b00c40098a3b052e16542688173010a001202fc2bf0e4d00ce019823303ad01562ac8050809704fc6ed404591ce240c59f4043963619a433588fb120628b413f4041852e04942cb403d88160ba4175813717a500c614a820f0b2900be33589031596159a016c0230499006e2bb882c80332dfc2d0800d933a01bc068802f003200b454f86e7001a07dc3988b7f01a22a7c018814b007a215c488801b00fe19b201ecc9f033e12f44e5804280632dfc2d586ee805b011400cc02f001a07dc00c873100aa00c401e802d101a1cb44108089102d00b60258577008200b409c814b01360234069885510f21d14450836d00e2195447d829511be240c3348267193636dc0a4404b80d6229201ec5a916fd00c62d58b7e805b030c1c64019805a01bc5bf801907be0d1401780310f1a208440b8097082e0fea018c02f068a010200cc02f005a2dfc037800d0b52012c2d58031003201e402f40319876006423480310f1a025c01e40319b8a025c04d808d0f261c743cb87a31c961e543d080c300ea126414180310365017e6e28818807b0d140cf84bd08d20c8c00c803d1b8a1e34410881d101e105c02f403d861e12fc2408339007a34f2025c02d005e098c025402d805e01bc5bf800d05ca03440cc808707be00b436082af0332067c25e84ff08d6002402980590d2605ac2158101022900c611a8030805b00b43774087801a2dfc2d485ab011e021c0cc837f0012008402988d8810f01bc017800d03322dfc04385ab1c6e00b44b9408f801a2dfc037802f0332021c2d58e37005a131c4b94087833211ac2d58e37005a0f1c18883c4805b052c045802d0db101e604b879e805f034403c8b7f001a00bc0438731011e16ac049408f81162682043cb7f001a2d1c3f588050dda1e2c2d587fb082e036c5ef402f96fe00340178805155616ac3d3808f114900be5bf806f001a00bc39885ab012616a40ce8aab193e0d1404c856d010e2d4c3c6881d101e20646a484d5077e09da043c8171b9e097455982eb043a021a04cc345199e2d4c40c40938fd61fec03dc25d02962b22017cb7f001a2d1c3f586ed0f1616ac3fd8c570c2200ba037c00d000203443de889900de022c4d087f912c600043de800d13421fe43cd8aa10e622dfc00088530e8200340fb807a8113052c00d407b8036052c049406f8002226403d800d16fe00043de806f10a61d040fb85ab111e052c00d873105b229bc368407b800222640068b7f00021ef4037881511d6238c3368911012501be00088530e8221d42c787f90b522d1c44a873100f6205461a879b093a04f44498de712f2105c5ef806f0cd619b433884490c36240c30886bf0b0e162406c84630a4a14ac05c8c4880f7000412e8a9d11f619a4175814b12f101c612b85770492198c31186690dfa0ba42c18ce1075217ea00dc2570aee0bac334866b0c46237c14a8297121a23bc0b980850136173200acacd120a2f7a006c00d16fe16842d585a900361e1c3d587c90f7e00543e2405f94fe365c35d401b818e006a00ac417002901264f0890f1219011650382d914de2bda00dc01b008a1f242d087c6808b003400d87870f561f1c02284df011219ac4818589082e0272022c0450f8d006e00d85a1003600343f2881f0f4a01242d288a31bd619b4308805f0132200a02fc5a5114637ac3368611045a04f440f8c571566022c39882ad04e101262d188ba803700345bf8049003601c402f87e7104237ac336861100f6201404cc09718ad01ee6f5866d0c22208445781a11a72315a02fc417002a1f3c20b801500be105c00a80010fb6052c17280d1193e1f544aa8a7f1a921ae4361890111d21f7c5f3836f08d214b429381a70916345a00ac4df002a37aa038c0010f361e9c3c484df045a37ac3378637193e1e541c885350f3e1264522401b8b1e01c4543858f1b3e027c26f813d0186006a038c5ab0f39017e06a87cc80932dfc6cd85a917f100be3368bde80370bac334866b11f6240c6d180710b0500365bf85a1005e034400687ab153e265a006cb7f001a1f243e0801b09be01162d487c4803700043de87210f6a1ee42d487c50b561efc6f5866b12061624200801b0f5a02c413b847b079100365bf802f001a01142d48af9115d011623685a90b56011464f81070dde269c26f8deb09b21384444885f10e219c435f805e808b000404c8898801b00bc5bf80a30b52327c0228049063e0034259851c80932dfc01780a3008a052c64f80d1152e0bac33589031a760122022c02f16fe028c6df85a90b56327c00082e501a201ec2348a9f0dde00360a580b3001a08b46f5866d0cde19c430886830c6e1afc5ea8bc9016e006c4388045116d02de17e82fb10a235d442c400d917a1d4442d8883001902ce3f988010ffe0e441168deb0932) (ReplayFast.packedGroup 6 0x1c9a026c04d0e4d041e0f78726820713bc393410184861c9a07fc2010e4d03f627e872681f70aa439340f9832e1c9a07bc2bb0e4d03d6157872681e70af439340ef856a1c9a076c1f7034903a64c7872681cf0b6405d40e595f2290206fc1f10e4d031e48180c6818b1c7c62882e9044a031205ec417028a33ec22e85450d721a9c05e40dd9162036e0058844819f238c38186470c4623ec12a857113c2238428d8413019d036626f8c2e81af192c477400d801a1c9a019c0010ef5009e0a580d8801b158406b800b0b52009c398800d1ab200cc06d8bf91b39036e0a5840101b61e9c49d86710d7e29fc43883e3133622ba06dc401182d00ce08d803305c62642019cc850ef5003608d80d7006600346428762801b158400640338236158406b8033190a1dec66783bd04ed009e154800903e60ff401340d781ae275206cc2310591035e15a8126813b103c2c04035982a0e4401a8c8d013a1a2206ac12b002d031e1b9840b038a326c063404387c6010a04ec8e916b1026e0a28a7e804700240bd89cf0046076c01c802100ad00ae04e809b002d007e481801f0055020e04187e8803f0c1400f40378cce00da038c66700e100ae333802a807b199c01e40d38cce081a067c66717e9033633389648193199c2f840c78cce1a3a062c6670bb5030e2238ba0818327540558001132501062be8040817b156c23f40ad88aa172204fc455070102760b18bf68137055c5fb4099884e2fda049c42f17ed02360ae8bf681130f845fb408787d62fda039c5a517ed018e2e18bf680bb16cc5fb405b87be2fda02cc5ab17ed014e0058abe80a31354470404b80420a32021cb410add00ce0e4801880470bcc1488022805b032c00b402783e606640814025888e012a003c0070179008e003823e8043001c167401d800e23e200bc00700c500260048007800e005c06180f90126005c060800700861bbc00e809d0d6e00846b186ae8043008c016804300a6005c04d837d0186009c01083ed0681008e003801d018a1b9200ec0170136072400380430dde25fc012809f0dc9005e0038099003a002c4bf804300b2030c00b86af07c6014c01380210b82236425d86c0803b01640618007002e1abc013801d00ba1b0200ec0070d6e016402180c30b5a01ca00bc089000e157c02186ef0186008c00b86e70b72007402886e48047030c04c8007134e343c2d4800b0d6d005e00380c300861bbc00b897f0b5a031c35b4017800e010c37783910d6602b402c80890462008c178866d0cde18c431b8dff0a6a133404981b1044600cc01182f10ce21afc00380430dde1cdc00b82c9082631e46414023800e010c37780c30042008c09a814502961b2c37283e701d1016600386b300861bbc061809900b601640298021004621dc04686af019225fc00580010d6e1b942d085a90dce269c20782310746021c06680e6810f001c37380430dde103c4bf87370e7a005c04583b30d42021a066c13505910326061800705ca16b468786b7000e010c37780c79ac6024a062c0c30b5a1adc02186ef00aa0222046c00700861bbc0618089011a25fc2d685c10d6e03141f680550dc90316016804300a60df406180270042031446c408d80a6016c02c88770086030c0168099004e0084003800b00021adc37285a907da02341be80c589760c5a061c0990ead030604d8752817f20946e540bd9492372a05dca8f1b9502e664a8dca816f32fc6e540b38386372a051c1c11b95023e0df8dca80df120c23a4051800e25fc04f8231006a023a016c0990eae001c051802d0e46010c377806f12fe027c38d8051004901ce04c875700b2014c010802307ce2824120402581321d5c003897f00161adc3a9808900b6014c01280210e6e1cf400b895903c607842d086d104a6060c0ce875b0e5601cc043409f800e026400580190d6d023604c875700a6009c010800711b20f8c04f406f800e010c377802d0e46028c04c87570112014c013802100de1cec26388d907da1b9404e80550ebd01be021802d0e4602643ab80070dde028c1a785ad0ea602643ab805b004e00943af84511ac632543a7404381321d5c02185c30e69014625e874a8087001c04c808d0ead00b605180990eae001c028897f00161adc01685ab01321d5c003897f0ea602cc38d83ed00a6009c01088d9011202643ab84b11b9606c4003806f00861b42037c0990eae0fb402c80530042008c0378240816702643ab805b00b2014c0138021000221dc18583e306760d941e0402d81321d5c003805112fe002c35b80a30ea608c439d802d006a023c2d58746811f0224061814b158100b6003809900a225fc00586b701461d5c02c80530042008c38d80b3011e16ac077802d17c605a2047c08f01461d4c003805112fe1cac6e58dc1011102ce3a9800701321d5c04483e707d61b443a584691b9606c4021c0890abe001c37780990eae25fc00586b70b421d6c2078042813b02642d6875680a302643ab85ad01461d4c04c875700a202743a784ab0e95027604c875701661c6c04e873b09761d2a059c0990eae02243a584bb019e1cea028c0a30ea6016c1a784510112009c01280070926372c028873b013a033c372409d8ebe02643ab8021000e008c0b28d630ddd01463a58089004e1d7c2ac80990eae0084003830d067a0cfc1ce83ed0dde)) (q (ReplayFast.packedGroup 6 0x2601480331032002c4228061051601dc4558009115a1b044c180a280670024059402983960026005884500c6002c42280290126023c0058845112200d401988af00be002457c800b108a15c404e86fd0e061c1c35386a10d7e014c60e877a805300cc457805f1156002401487c104522be4005884500d61c0c38286a10c6e026c43480530ef600dc0278890806f010c24d852f0a1a00d2014c009006622bc00588450052024c01b80530ef6018c041c05f15f222ac6a48c9f10d100de01988af00162114049805f00122be4448803700f7014c3bd403787461a8a019c00b0b722112006c05f115608b4457800d00d5002e4f288ad0106017c455822d001600cc03d877b027a0bc4335890300b600cc04189e5115a017c455800b006d01ee4f288ad00be22ac0058033010601ec05c866b120600de0358037115d02e64f288ad0106017c455822d0066250c03d4045808a0a32059c9db115900ce17280330166064c13b40b381060b9401980ed04ed021e57e88ac8107002429e40338106021c01940059282188c002408f810e09d2039c0b30789016602f808f017601cc02c80b880df011403740dd822e13d2069c11309e9034608a84f4818f054427a40c582a613d2026c04d09e902b608884f48157057c27a40a782b213d204cc15b09e9024e15b84f4810702ac27a4079886e13d2039c58f015901be2cf8abe80bb017455f406d85ba2afa030c2d3157d01662ce8abe808b0b6455f40378b422afa01ac5ad157d009e12a80010492061c46386690cd623ec46f801f05023914475401980c223b2009c40f00fe1c1c35f8a7f0e061a8414d870911d21bf402286230aee095c02480d7014e034c174400384ae00044748927018a09a413386010c4a004c001400186ee002c55f803506ee002c55f80270b42031c0a5837700162afc013806d003231d43368631044e0624478808b0002020401b84390b46168445d8b7500f221ba01bc37700162afc00c802700da13d404b8082804f0074013806f06ee002c55f8019115a1d2442b805f006e22aa01ac059006901be1bb800b006a016e02c8abe806b0ddc5bf4027915e0ddc460805f117a002c0008081157e00640138301061e21c45408a86804f0ddc460805f117a0004040800b157e006401a840100de01cc438802700b60f1a039c06f06ee230400084e9010101be01a83771182000404083bd00de266c438406f8002020420083771182017c45e800b157e00640138093013204a201ac3771182017c45e80010102002c55f8019006a022c1e088cf00b6235c43840358002020402f88bd07960f0c438803500b501b6000808101a20ddc4c9806d0852002c55f801900de042408685a309ea168439888bb046220c2037c0fd05ca0302036c06f132613d40368073157e0ddc005406d80da002c55f85a116fd01b604b806c80df0424085806e81b319ac46340c381862afa06ac567049226fa04ac0f509e901d603a80950cd5030e06f82da808b09242bb82571771006e42281451122105c45580450cd6006c53c87c0803702bc55f8033112226ec456898313b6206464b80e70035001e061858f000e072a063c3771159030e55f8023103216b445685b113a21b04465876c818322b42d080dc816f046427a40b58ae2062406c40b3885613d2058c28b051a02cc06a40af801e211200fc8df003d023626f840f0f961622043c0b109e901ee02c800680a716b4003403b811a13d2003c12100c6001c01d89b10b72014a01dc123000e00ec65b8abe807700ec2dc81208077158455f800b109a22bc0318abf00be22f460a8d6310e1001e09085b9174a2afc02f803b07da0f9c0438865112a358c003403b8242018c01d8891016e26c401d8abf0ac2002c6858d6310c900ee01d803180be00c201dcabf0ae202bc2c28abf0dfa1c1c4a086bf00f600ec60a804310d102be2008417007b311c27a40398cda1c0c1b9803c805b03dc27a402b805603c40758039005902a612b857701b100de1188be70cd6237c48181d51936332401b409b8452137c579409591be031a041c14515c501ee2b880c28007063c00180a880ef16c455f405f803a16a42b085c101b9014e70c88b0802b103c03f80490e120254474892700e223ba006c14512bd0026006873101f60022006c07700be0034093807b13aa014c2d080830eee1e0c060801481070034040805f015601ec4ea80530b4216a40188127174a103c03f87090e0e23a435f8b1b01061b2c359809b13761aba041c05f00f6275402985a10b5200c45d280ab024e01fc38488e916361c1c35f840f08da1e7c3e0809b137621a203dc05f0116003409380ef0b5a16e408f86d10d6e15f464b86e680ef034402f800d016a03cc004405f824a01ec041805f00ed020e08d86c080ef275403d8077115d00ce019889080f72fc413b4015802a1d8203bc0fb0e62049c00a807680a715840058127010603ec02f80f30e62231400a87a8801b03e400680e913a9003600680528013047c004406f82060d52006c007024e1684006806f001205fc23680af024e047c40980fb0e621dec03d881880df0f141e483e304ee2fc46b0806e824f0164091403380662112092c0ef04e9048e031812193aa014e2b0805281f303e4004411f94561c9a08dc9f50e4d04363ec872682170e0c39341098fa6) (ReplayFast.packedGroup 5 0x211400487fd0f82002c009c8ad062a004a005c00b002f14f400b889100121ff4000877b01c61f0400182270952003c0038033115e017c1f3895911562be403984950152261c4168547008a25440658505013e01ba00bc00300121ff43e0800f006622bc1248567115a017c455808d006a2752007c00700121ff4007805d108a005c000877b0076038c044802b00da015a00bc89100121ff41248845097200243fe8033115e000c42b87490062007c06c400f8f8200243fe824900b622b43298690800f005c0078819000e01543bd4017800e1dec00487fd0002211412480630971005601980e5115d001e0078003002a001c057401580121ff440c8255006622bc3e080b51156017c043401380ee22aa007c08f00121ff440c8249097200243fe8033115e000c42b874900be22ac00c818d004d002e01a8844800b0f9c64f89728007001400780090006002c456400380121ff400280010ef6017c45580170026224407183e700e6000c00487fd000a000401e877a802700cc4578017105a15dc00487fd04ae008409a805f11560014000877b009e215c3a4840f002601fc06b88690dfa1c240c1862311d204741788015043a33fc3e0401780121ff400280010ef6008405380c7002e0254061402180be22ac00487fd000a00043bd802101c60f9c03980e112b203ac078810500060f0c06983370475000e01988af105a15dc00487fd04ae0eb4002804f10ae1d24200807913c2012406b83550dfa1c24265862311d2000c08e871f00e22f0c0c280c9010a265414c402180be22ac00487fd000a00043bd804f006622bc42b87490102103c070882d04ae15dc009807f009221a437e870901160fb431188e901e2047401f80150f8100160478093108a013c070882d004202640558005005a072c42282f5008233b2016c845004202ac062801705ee0384416802d006622bc00487fd011602b448686c111c6041c381805101fd01063bd85e510320f141f188691ac602c2010c08f039600cc45780090ffa03844168257011e2114016804f0492215c3a4805319da1dec025808b121a0124323864f11c6100420984050c46250438180cf0082019c64d8819019a019401080611a8a1f0402380dc80972114029877b01c220b4047802d009e001405b80d1009a04bc2f2804b1031001601988af00121ff4070882d04ae023c12488570e9210044f0804901ae001437e4093811e00cc457804f196e2242047c84500121ff4035c249006a12e202bc38900ad013e014804e80c3040417c404f915a016c021c06301b500ce00480d50066030201bc16f0d8100ce2dc853c80530024005c3770ff9))) (q (q (ReplayFast.packedGroup 3 0x28401b800d0b99000e00281cb000200cc457804f000a000c012877a8007000c434805f1156000401988af009e001467c86fd128215c42d380be8007000401988af00121ff4027800519f21c242f480030f8229dc03d4005800600243fe87c1002600d4001c85700121ff41248033115e000402787c1108a1d2403a88ab00be12e2000c001149e00140008033115e000c456805f002a043c37e4005800a000402188ac800b293c000c0090ffa01ac29e8007112200243fe884500021dec07180050015001e005800f000e00243fe8033115e000c12488570e92007c65485670cd61dec45680230062231c422400b802e) (ReplayFast.packedGroup 2 0x22bc000804f108a001401788ac800b00243fe8003009e00cc457800100be001464f8891014a006a002c04f000600c44348391108a00040a28033115e105c42b8749000a206418f85e10592016426e84d7046a089463c80bc800b00243fe8003006207240278033115e000442b87490072238c47588ed0122)) (q (ReplayFast.packedGroup 1 0x249c00181c910ae1d24002877b00fa2b9409f8097195201a445689b504d22244008825901061732002c005000e014c0e54007805222b401a80058066) (ReplayFast.packedGroup 0 0xe8001006622bc00487fd009e001c67c87090c3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h92 h113 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1126,Z2329,Z3415⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,(R (R Z1364 u28 28) u31 31),(R Z2593 u122 122),Z3652⟩,⟨Z635,Z1712,Z2799,Z3875⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 (R u71 Z1999 71) 101),(R (R Z3179 u58 58) u64 64),Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4048,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1187,Z2351,Z3469⟩,⟨⟨Z457,Z4149,Z457,Z457⟩,(R (R Z1496 u89 89) u125 125),Z2657,Z3710⟩,⟨(R u7 Z714 7),(R Z1814 u97 97),Z2856,Z3899⟩,⟨Z905,Z2061,(R u128 Z3291 128),Z3975⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4070,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1215,Z2382,Z3528⟩,⟨⟨(R u43 Z500 43),Z4165,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1545,Z2690,Z3763⟩,⟨Z772,Z1869,(R u57 Z2921 57),Z3921⟩,⟨Z958,(R (R Z2164 u105 105) u122 122),(R u128 Z3308 128),(R Z3993 u50 50)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4101,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1251 57),(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨Z576,Z1603,Z2769,Z3827⟩,⟨Z799,(R u37 Z1913 37),Z3052,Z3939⟩,⟨(R Z1020 u92 92),Z2262,Z3331,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4034,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1135 7),Z2335,Z3433⟩,⟨⟨(R u1 Z398 1),Z4128,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1388 u89 89) u92 92),(R Z2615 u49 49),Z3660⟩,⟨Z659,(R Z1737 u50 50),Z2808,Z3879⟩,⟨Z875,Z2023,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3961⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,Z1195,Z2361,Z3501⟩,⟨⟨Z462,(R Z4153 u50 50),Z462,Z462⟩,Z1531,Z2667,Z3718⟩,⟨(R Z728 u31 31),Z1824,Z2866,Z3903⟩,⟨Z919,(R u57 (R u43 Z2076 43) 57),(R u128 Z3295 128),Z3979⟩⟩,⟨⟨⟨Z258,Z4075,Z258,Z258⟩,Z1222,(R u43 Z2389 43),Z3564⟩,⟨Z514,Z1581,Z2696,Z3787⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),(R Z3927 u50 50)⟩,⟨Z970,(R (R Z2168 u105 105) u122 122),(R u128 Z3314 128),Z3997⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4108 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 (R u113 Z2516 113) 121),Z3614⟩,⟨Z594,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2783,Z3831⟩,⟨Z808,(R u101 Z1936 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),Z3943⟩,⟨(R Z1044 u5 5),Z2266,Z3339,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4039,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1148 7),Z2342,Z3439⟩,⟨⟨Z446,(R Z4134 u50 50),Z446,Z446⟩,(R (R Z1392 u92 92) u123 123),(R Z2620 u49 49),Z3666⟩,⟨Z689,Z1755,Z2815,Z3883⟩,⟨Z891,Z2028,Z3225,Z3965⟩⟩,⟨⟨⟨Z159,Z4061,Z159,Z159⟩,Z1200,Z2368,Z3510⟩,⟨⟨Z485,(R Z4157 u50 50),Z485,Z485⟩,Z1535,Z2681,Z3724⟩,⟨(R u71 Z745 71),(R Z1842 u44 44),(R Z2883 u64 64),Z3908⟩,⟨Z926,(R (R Z2138 u44 44) u58 58),(R u128 Z3299 128),Z3983⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1227,(R Z2430 u107 107),Z3570⟩,⟨Z546,Z1585,(R u37 Z2716 37),Z3801⟩,⟨Z785,(R u101 Z1895 101),(R u57 (R u43 Z3002 43) 57),Z3931⟩,⟨(R Z991 u28 28),(R u43 Z2189 43),Z3319,Z4001⟩⟩,⟨⟨⟨Z360,Z4112,Z360,Z360⟩,(R (R Z1335 u89 89) u92 92),(R u121 (R u113 Z2529 113) 121),Z3618⟩,⟨(R Z598 u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2790,Z3837⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),(R u57 Z3106 57),Z3948⟩,⟨Z1051,(R Z2271 u107 107),Z3384,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4044 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1175 71),Z2346,Z3449⟩,⟨⟨Z453,Z4138,Z453,Z453⟩,(R Z1472 u30 30),Z2653,Z3690⟩,⟨Z704,Z1765,Z2829,Z3895⟩,⟨Z897,Z2034,(R (R Z3235 u31 31) u64 64),Z3970⟩⟩,⟨⟨⟨Z184,Z4065,Z184,Z184⟩,Z1209,Z2374,Z3521⟩,⟨⟨Z493,Z4161,Z493,Z493⟩,Z1539,Z2686,Z3758⟩,⟨Z764,Z1865,(R u128 Z2896 128),Z3915⟩,⟨Z943,(R (R Z2143 u44 44) u58 58),(R u128 Z3303 128),Z3988⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1244 57),Z2439,Z3577⟩,⟨(R (R Z569 u28 28) u44 44),Z1592,Z2757,Z3823⟩,⟨Z795,(R u37 Z1907 37),(R u57 Z3012 57),Z3935⟩,⟨(R Z996 u28 28),(R (R u43 Z2194 43) u44 44),Z3324,Z4007⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1339 u89 89) u122 122),(R u113 Z2573 113),Z3635⟩,⟨Z609,(R Z1653 u92 92),Z2795,Z3866⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57),Z3953⟩,⟨Z1080,(R u37 Z2291 37),Z3390,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4031,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1127,Z2330,Z3424⟩,⟨⟨(R u1 Z389 1),Z4124,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1365 u28 28),Z2594,Z3654⟩,⟨(R (R Z647 u69 69) u73 73),Z1723,Z2802,Z3876⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1189,Z2353,Z3488⟩,⟨⟨Z458,Z4150,Z458,Z458⟩,(R Z1497 u125 125),Z2664,Z3713⟩,⟨(R u7 Z716 7),(R (R Z1817 u97 97) u107 107),Z2859,Z3900⟩,⟨Z908,(R u57 (R u43 Z2067 43) 57),(R u128 Z3292 128),Z3976⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4072,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1219,(R u43 Z2383 43),Z3545⟩,⟨⟨(R u43 Z503 43),Z4166,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1546,Z2691,Z3764⟩,⟨Z773,Z1870,(R u57 Z2922 57),Z3922⟩,⟨Z961,(R Z2165 u105 105),(R u128 Z3309 128),Z3994⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4103,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1288,(R (R Z2461 u44 44) u64 64),Z3593⟩,⟨Z579,Z1604,Z2773,Z3828⟩,⟨Z802,(R u101 Z1932 101),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z3940⟩,⟨(R Z1021 u92 92),Z2263,Z3333,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4035,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1139 7),Z2339,Z3434⟩,⟨⟨Z440,Z4129,Z440,Z440⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2616 u49 49),Z3661⟩,⟨(R Z675 u30 30),Z1749,Z2810,Z3880⟩,⟨Z878,Z2024,(R u128 Z3200 128),Z3962⟩⟩,⟨⟨⟨Z153,Z4058,Z153,Z153⟩,Z1196,Z2362,Z3503⟩,⟨⟨Z478,(R Z4154 u50 50),Z478,Z478⟩,Z1532,Z2675,Z3719⟩,⟨(R u71 Z736 71),Z1825,Z2871,Z3904⟩,⟨Z921,(R u57 (R u43 Z2080 43) 57),(R u128 Z3296 128),Z3980⟩⟩,⟨⟨⟨Z264,Z4076,Z264,Z264⟩,Z1224,Z2392,Z3566⟩,⟨Z525,Z1582,Z2700,Z3789⟩,⟨Z777,(R u101 Z1889 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z3928 u50 50)⟩,⟨Z971,(R Z2169 u122 122),(R u128 Z3315 128),Z3998⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4109,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1312 u28 28) u58 58),(R u121 (R u113 Z2519 113) 121),Z3615⟩,⟨(R Z595 u92 92),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2784,Z3832⟩,⟨Z809,(R u101 Z1937 101),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z3944⟩,⟨(R Z1046 u5 5),Z2268,Z3351,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),Z2343,Z3443⟩,⟨⟨Z447,Z4135,Z447,Z447⟩,Z1447,(R Z2645 u123 123),Z3668⟩,⟨Z700,(R (R Z1760 u66 66) u97 97),Z2817,Z3884⟩,⟨Z892,Z2029,(R Z3232 u64 64),Z3966⟩⟩,⟨⟨⟨Z160,Z4062,Z160,Z160⟩,Z1201,Z2371,Z3512⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4158,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1536,Z2682,Z3739⟩,⟨(R u71 Z748 71),(R Z1843 u44 44),(R Z2884 u64 64),Z3909⟩,⟨Z932,(R (R Z2140 u44 44) u58 58),(R u128 Z3300 128),Z3984⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4085,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1232,(R Z2433 u107 107),Z3572⟩,⟨Z547,Z1586,(R Z2722 u49 49),Z3810⟩,⟨Z787,(R u101 Z1896 101),(R u57 Z3003 57),Z3932⟩,⟨(R Z992 u28 28),(R u43 Z2190 43),Z3321,Z4002⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4113,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u121 (R u113 Z2532 113) 121),Z3619⟩,⟨Z599,(R u128 Z1641 128),Z2792,Z3841⟩,⟨(R u1 Z817 1),(R u101 Z1941 101),(R u57 Z3110 57),Z3949⟩,⟨Z1054,Z2276,Z3385,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1177,Z2347,Z3452⟩,⟨⟨Z454,Z4139,Z454,Z454⟩,(R Z1473 u31 31),Z2654,Z3696⟩,⟨Z705,(R u43 Z1773 43),Z2830,Z3896⟩,⟨Z899,Z2035,(R (R Z3236 u31 31) u64 64),Z3971⟩⟩,⟨⟨⟨Z185,Z4067,Z185,Z185⟩,Z1210,Z2375,Z3522⟩,⟨⟨Z496,Z4162,Z496,Z496⟩,Z1540,Z2687,Z3759⟩,⟨Z768,Z1866,(R u128 Z2900 128),Z3916⟩,⟨Z945,Z2154,(R u128 Z3304 128),Z3989⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4095,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1245 57),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨(R (R Z570 u28 28) u44 44),Z1594,Z2762,Z3824⟩,⟨Z796,(R u37 Z1910 37),(R u57 (R u43 Z3013 43) 57),Z3936⟩,⟨(R Z1017 u92 92),(R (R u43 Z2195 43) u44 44),Z3325,Z4008⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4120 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,(R u113 Z2577 113),Z3641⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1666 1) 37),Z2796,Z3868⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57),(R Z3954 u50 50)⟩,⟨(R Z1098 u30 30),Z2299,Z3395,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4032,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2332,Z3427⟩,⟨⟨(R u1 Z392 1),Z4126,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1366 u28 28) u31 31),Z2600,Z3656⟩,⟨(R (R Z651 u69 69) u73 73),Z1727,Z2806,Z3877⟩,⟨Z866,Z2011,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4050,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1191,Z2354,Z3491⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,(R (R Z1498 u89 89) u125 125),Z2665,Z3715⟩,⟨(R u7 Z720 7),Z1818,Z2862,Z3901⟩,⟨(R Z913 u66 66),(R u57 Z2070 57),(R u128 Z3293 128),Z3977⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4073 u50 50),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1220,Z2385,Z3550⟩,⟨⟨(R u43 Z509 43),Z4167,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1550,Z2692,Z3784⟩,⟨Z774,(R u37 Z1875 37),(R u57 Z2924 57),Z3925⟩,⟨Z966,(R (R Z2166 u105 105) u122 122),(R u128 Z3312 128),Z3995⟩⟩,⟨⟨⟨Z334,Z4105,Z334,Z334⟩,Z1296,(R u128 Z2477 128),Z3596⟩,⟨Z581,Z1606,(R Z2776 u50 50),Z3829⟩,⟨Z803,(R u101 Z1933 101),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z3941⟩,⟨(R Z1022 u92 92),Z2264,Z3335,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1141 7),Z2340,Z3436⟩,⟨⟨Z443,Z4131,Z443,Z443⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2618 u49 49),Z3663⟩,⟨(R Z678 u30 30),Z1750,Z2811,Z3881⟩,⟨Z881,Z2025,(R (R Z3209 u122 122) u125 125),Z3963⟩⟩,⟨⟨⟨Z155,(R Z4059 u50 50),Z155,Z155⟩,Z1197,Z2365,Z3508⟩,⟨⟨Z479,(R Z4155 u50 50),Z479,Z479⟩,Z1533,Z2677,Z3721⟩,⟨(R u71 Z739 71),Z1831,Z2872,Z3905⟩,⟨Z922,Z2117,(R u128 Z3297 128),Z3981⟩⟩,⟨⟨⟨Z287,Z4077,Z287,Z287⟩,Z1225,(R u43 Z2394 43),Z3568⟩,⟨(R (R Z541 u73 73) u107 107),Z1583,(R u37 Z2703 37),Z3791⟩,⟨Z778,(R u101 Z1891 101),(R u57 Z3000 57),Z3929⟩,⟨Z974,(R u43 Z2187 43),Z3317,Z3999⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4110,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1313 u30 30) u58 58),(R u121 (R u113 Z2523 113) 121),Z3616⟩,⟨(R Z596 u92 92),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2786,Z3833⟩,⟨Z810,(R u101 Z1938 101),(R u128 Z3095 128),Z3945⟩,⟨(R Z1049 u5 5),Z2269,Z3359,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4041,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1167 71),Z2344,Z3445⟩,⟨⟨Z450,Z4136,Z450,Z450⟩,(R (R Z1469 u30 30) u31 31),Z2647,Z3670⟩,⟨Z701,(R (R Z1761 u66 66) u97 97),Z2821,Z3885⟩,⟨Z894,Z2030,(R (R Z3233 u31 31) u64 64),Z3968⟩⟩,⟨⟨⟨Z161,Z4063,Z161,Z161⟩,Z1202,Z2372,Z3515⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4159,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1537,Z2684,Z3746⟩,⟨Z758,(R Z1844 u44 44),(R Z2885 u64 64),Z3910⟩,⟨Z935,(R (R Z2141 u44 44) u58 58),(R u128 Z3301 128),Z3985⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1239 57),Z2435,Z3574⟩,⟨Z557,Z1590,Z2753,Z3816⟩,⟨Z788,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3010 57),Z3933⟩,⟨Z993,(R (R u43 Z2191 43) u44 44),Z3322,Z4005⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u113 (R Z2537 u97 97) 113),Z3620⟩,⟨Z600,(R u128 Z1642 128),Z2793,Z3854⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57),Z3950⟩,⟨Z1058,(R u37 Z2278 37),Z3386,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4046,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1182,Z2348,Z3458⟩,⟨⟨Z455,(R Z4147 u50 50),Z455,Z455⟩,(R Z1494 u89 89),Z2655,Z3707⟩,⟨(R u7 Z707 7),Z1788,Z2850,Z3897⟩,⟨Z901,Z2048,(R u128 Z3246 128),Z3973⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,Z1212,Z2378,Z3524⟩,⟨⟨(R u43 Z497 43),Z4163,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1543,Z2688,Z3760⟩,⟨Z770,Z1867,Z2908,Z3919⟩,⟨Z948,Z2156,(R u128 Z3305 128),Z3990⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4097,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨(R (R Z571 u28 28) u44 44),Z1597,Z2767,Z3825⟩,⟨Z797,(R u37 Z1911 37),(R u57 Z3014 57),Z3937⟩,⟨(R Z1018 u92 92),(R u43 Z2196 43),Z3327,Z4010⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z4121 u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1362 u28 28) u31 31),Z2579,Z3645⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1672 1) 37),Z2797,Z3873⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57),Z3955⟩,⟨Z1123,(R u101 Z2311 101),Z3397,(R Z4028 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1132 7),Z2333,Z3432⟩,⟨⟨(R u1 Z395 1),Z4127,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1384,Z2613,Z3658⟩,⟨Z652,(R Z1735 u50 50),Z2807,Z3878⟩,⟨Z869,Z2022,(R (R Z3182 u30 30) u64 64),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1193,Z2356,Z3500⟩,⟨⟨Z460,Z4152,Z460,Z460⟩,Z1528,Z2666,Z3716⟩,⟨(R u7 Z723 7),Z1819,Z2863,Z3902⟩,⟨Z917,(R u57 Z2074 57),(R u128 Z3294 128),Z3978⟩⟩,⟨⟨⟨Z247,Z4074,Z247,Z247⟩,Z1221,(R u43 Z2388 43),Z3563⟩,⟨(R u43 Z512 43),Z1580,Z2693,Z3786⟩,⟨Z775,(R u37 Z1885 37),(R u57 Z2925 57),Z3926⟩,⟨Z969,(R (R Z2167 u105 105) u122 122),(R u128 Z3313 128),Z3996⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4107,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2483,Z3613⟩,⟨(R Z593 u92 92),(R (R (R Z1627 u28 28) u30 30) u31 31),Z2781,Z3830⟩,⟨Z807,(R u101 Z1934 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z3942⟩,⟨Z1032,Z2265,Z3337,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),Z2341,Z3437⟩,⟨⟨Z444,Z4133,Z444,Z444⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2619,Z3665⟩,⟨Z685,Z1752,Z2813,Z3882⟩,⟨(R Z887 u50 50),Z2026,Z3211,Z3964⟩⟩,⟨⟨⟨Z158,Z4060,Z158,Z158⟩,Z1199,Z2366,Z3509⟩,⟨⟨Z482,(R Z4156 u50 50),Z482,Z482⟩,Z1534,Z2678,Z3722⟩,⟨(R u71 Z742 71),(R Z1839 u44 44),(R Z2881 u64 64),Z3906⟩,⟨Z924,Z2135,(R u128 Z3298 128),Z3982⟩⟩,⟨⟨⟨Z293,Z4078,Z293,Z293⟩,Z1226,(R u43 Z2401 43),Z3569⟩,⟨(R (R Z545 u73 73) u107 107),Z1584,(R u37 Z2710 37),Z3792⟩,⟨Z780,(R u101 Z1892 101),(R u57 Z3001 57),Z3930⟩,⟨Z976,(R u43 Z2188 43),Z3318,Z4000⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4111,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 (R u113 Z2525 113) 121),Z3617⟩,⟨(R Z597 u92 92),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2788,Z3835⟩,⟨Z811,(R u101 Z1939 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3946⟩,⟨Z1050,(R Z2270 u107 107),Z3382,Z4019⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u71 Z1172 71),Z2345,Z3446⟩,⟨⟨Z452,Z4137,Z452,Z452⟩,(R (R Z1470 u30 30) u31 31),Z2652,Z3689⟩,⟨Z702,(R (R Z1763 u66 66) u97 97),Z2824,Z3886⟩,⟨Z895,Z2031,(R (R Z3234 u31 31) u64 64),Z3969⟩⟩,⟨⟨⟨Z164,Z4064,Z164,Z164⟩,Z1205,Z2373,Z3519⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4160,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1538,Z2685,Z3756⟩,⟨Z761,Z1860,(R u128 Z2894 128),Z3913⟩,⟨Z940,(R Z2142 u58 58),(R u128 Z3302 128),Z3987⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4091 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1242 57),Z2437,Z3575⟩,⟨(R Z567 u28 28),Z1591,Z2755,Z3820⟩,⟨Z791,(R u37 Z1906 37),(R u57 (R u43 Z3011 43) 57),Z3934⟩,⟨(R Z995 u28 28),(R (R u43 Z2193 43) u44 44),Z3323,Z4006⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u113 Z2570 113),Z3632⟩,⟨Z602,(R u128 Z1652 128),Z2794,Z3861⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),Z3951⟩,⟨Z1076,(R u37 Z2285 37),Z3388,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4047,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1184,Z2349,Z3467⟩,⟨⟨Z456,Z4148,Z456,Z456⟩,(R (R Z1495 u89 89) u125 125),Z2656,Z3708⟩,⟨(R u7 Z710 7),(R (R Z1813 u97 97) u107 107),Z2853,Z3898⟩,⟨Z903,Z2056,(R (R Z3263 u123 123) u125 125),(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z187,Z4069,Z187,Z187⟩,Z1213,Z2381,Z3525⟩,⟨⟨Z499,Z4164,Z499,Z499⟩,Z1544,Z2689,Z3762⟩,⟨Z771,Z1868,(R u57 Z2919 57),Z3920⟩,⟨Z952,Z2158,(R u128 Z3307 128),Z3992⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4099,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1250 57),(R Z2459 u64 64),Z3589⟩,⟨(R (R Z572 u28 28) u44 44),Z1598,Z2768,Z3826⟩,⟨Z798,(R u37 Z1912 37),(R u57 (R u43 Z3015 43) 57),Z3938⟩,⟨Z1019,Z2261,Z3328,(R Z4011 u50 50)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4122,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1363 u28 28) u31 31),Z2583,Z3651⟩,⟨Z628,(R u37 (R u1 Z1677 1) 37),Z2798,Z3874⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 (R u71 Z1997 71) 101),Z3158,Z3956⟩,⟨Z1124,(R (R Z2325 u105 105) u125 125),Z3412,Z4029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
