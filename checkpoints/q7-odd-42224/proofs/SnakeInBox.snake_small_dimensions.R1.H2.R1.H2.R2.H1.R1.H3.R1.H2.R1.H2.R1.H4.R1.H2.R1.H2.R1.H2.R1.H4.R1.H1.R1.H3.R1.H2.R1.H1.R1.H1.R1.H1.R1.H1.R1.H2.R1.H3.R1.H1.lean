import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16643981319) (lf 155653) (lf 155653)) (lf 1026919682362613922) (lf 1035945575865442438) (lf 7449960491)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (lf 95119232770189) (lf 53331750363153) (lf 974899)) (node (node (lf 17593863929864) (lf 116561118134336) (lf 17593863929864) (lf 17593863929864)) (lf 3691421747) (lf 14832853147) (lf 1144052860462170304)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 549471593488007194) (lf 53332622934048) (lf 3162443))) (node (node (node (lf 188423) (lf 13892780056) (lf 188423) (lf 188423)) (lf 100617059377319) (lf 7969930299079227113608) (lf 132507057873069)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 50583239802948) (lf 8389615723)) (node (node (lf 7969822190145161560200) (lf 16643981379) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 51132995575837) (lf 3211529)) (node (node (lf 106113677910173) (lf 139654083887216) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 15906676933) (lf 3211615))) (node (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372936) (lf 1925327) (lf 62129856929895)) (node (node (lf 46732801122309) (lf 102266795671606) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 999917878962077846) (lf 16980476124)) (node (node (lf 88521223348365) (lf 1753167) (lf 88521223348365) (lf 88521223348365)) (lf 855785096552431766) (lf 139103322218653) (lf 3244315)) (node (lf 2617548835) (lf 4362469408) (lf 62129454243881) (lf 10469212167))) (node (node (node (lf 647199) (lf 102265856147496) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 15906611405) (lf 62129856946225)) (node (node (lf 10256524826167014998022) (lf 12482797626) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106114751783081) (lf 119311307448473) (lf 17114800353)) (node (node (lf 423355959239458838) (lf 14363033684) (lf 423355959239458838) (lf 423355959239458838)) (lf 136901614280873) (lf 12913288357382577569822) (lf 3244331)) (node (lf 24741763391493) (lf 46734412128261) (lf 136904835915945) (lf 13422878792)))) (node (node (node (node (lf 548883) (lf 17046683655) (lf 548883) (lf 548883)) (lf 30239321546787) (lf 468418346611163204) (lf 16040943787)) (node (node (lf 2951695242168969035784) (lf 109962706092076) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 792728653582860428) (lf 132506252353737) (lf 67078128812082)) (node (node (lf 119307280507017) (lf 126456722931776) (lf 119307280507017) (lf 119307280507017)) (lf 3959873587) (lf 53332555817045) (lf 1135043461647171776)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 12752216218) (lf 15101305049) (lf 3293515))) (node (node (node (lf 1237127) (lf 15302066200) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 8560262142083443753096) (lf 139104396091621)) (node (node (lf 46730922074131) (lf 109963242962996) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 50583239688212) (lf 8523833435)) (node (node (lf 10404369013426501148690) (lf 13893173320) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148048020) (lf 105181121531399715726917660) (lf 3260687)) (node (lf 88521223381137) (lf 140200551866543) (lf 1892455) (lf 3342687))) (node (node (node (lf 900803498022609030) (lf 116558702215196) (lf 900803498022609030) (lf 900803498022609030)) (lf 8560081976655523119240) (lf 5436448837) (lf 62129856897071)) (node (node (lf 99516339658901) (lf 12214460470) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 136903762043093) (lf 69827176611950)) (node (node (lf 720662262378037388) (lf 1867855) (lf 720662262378037388) (lf 720662262378037388)) (lf 101717107974297) (lf 139103053652125) (lf 3211553)) (node (lf 225203073663139875) (lf 12953575601) (lf 66528037642313) (lf 11543085063))) (node (node (node (lf 1302673) (lf 11274936360) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 663631) (lf 62129722499121)) (node (node (lf 118209782161559) (lf 14362820666) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 136904298930329) (lf 17114603713)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 123710025162911) (lf 3178801)) (node (lf 10773132750418740527108) (lf 125907840344261) (lf 132506789388457) (lf 14227767303)))) (node (node (node (node (lf 1409359877) (lf 94568200896536) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 128106595147973) (lf 62129722712109)) (node (node (lf 10805715081) (lf 14362705964) (lf 10805715081) (lf 10805715081)) (lf 1062944631225090188) (lf 8855378520966094717072) (lf 8523800679)) (node (node (lf 101715631349897) (lf 139650862661696) (lf 101715631349897) (lf 101715631349897)) (lf 3959840787) (lf 68725718605853) (lf 3227907)) (node (node (lf 35736342700049) (lf 16913301628) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405495) (lf 1892581) (lf 3195219))) (node (node (node (lf 22541666164741) (lf 138548666662936) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663461) (lf 745551) (lf 132507057627309)) (node (node (lf 29139004497941) (lf 14362771508) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 120960776315028) (lf 2072701)) (node (node (lf 119857371906203) (lf 15302459464) (lf 119857371906203) (lf 119857371906203)) (lf 64874877435926) (lf 139103053766869) (lf 3195157)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 4353927054535982366758) (lf 3211631))) (node (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 7315497029) (lf 69826438291503)) (node (node (lf 98966516727957) (lf 123157516910646) (lf 98966516727957) (lf 98966516727957)) (lf 62126769446953) (lf 123709622509721) (lf 17114718399)) (node (node (lf 990878240020267148) (lf 16107044943) (lf 990878240020267148) (lf 990878240020267148)) (lf 136902151184567) (lf 9298154428528259072156) (lf 3227941)) (node (lf 11476983971) (lf 12953460897) (lf 132506789404901) (lf 12214255623))) (node (node (node (lf 1433759) (lf 123156577386536) (lf 1433759) (lf 1433759)) (lf 26941055131685) (lf 1712335) (lf 508967238012370992)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 132503030833297) (lf 1794139) (lf 16980517089)) (node (node (lf 14966579351) (lf 15034138720) (lf 14966579351) (lf 14966579351)) (lf 9150418326558640242840) (lf 8265145767599913156766) (lf 3350935)) (node (lf 99517413499043) (lf 125358017413317) (lf 136905372803273) (lf 15033171975)))) (node (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 128106595147913) (lf 62129722466349)) (node (node (lf 7674638256168252833928) (lf 131952938975276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 12470404363979179180050) (lf 16712016089)) (node (node (lf 7969714099905612644488) (lf 15033172035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557179412) (lf 68725987057741) (lf 3293443)) (node (node (lf 87045020344130017658339344) (lf 138553901154406) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691372719) (lf 1892515) (lf 3195229))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 1695949) (lf 139104127393965)) (node (node (lf 46732801155093) (lf 131953475846196) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 122060287959238) (lf 8389607516)) (node (node (lf 3394345040695296950284) (lf 138551887888456) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 855785096552431766) (lf 139103322218709) (lf 3227927)) (node (lf 123708011454609) (lf 4362469408) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 253969) (lf 139648446742556) (lf 253969) (lf 253969)) (lf 58827831861283) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (lf 91882494649641645491191824) (lf 123709622493385) (lf 17114833137)) (node (node (lf 6375612447) (lf 16912449615) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 53332690034719) (lf 3211559)) (node (lf 24741763391523) (lf 680003) (lf 136905372803303) (lf 12885426183))) (node (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 486415151055323172) (lf 1712209) (lf 16175177905)) (node (node (lf 18143619751945) (lf 12885450816) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607889) (lf 6376087579) (lf 16712081601)) (node (node (lf 18144022470681) (lf 16644751480) (lf 18144022470681) (lf 18144022470681)) (lf 67074169126954) (lf 53332690051105) (lf 3342661)) (node (lf 125905692598437) (lf 12027736546106338197510) (lf 8855486620552901755048) (lf 15435874311))))) (node (node (node (node (node (lf 286725) (lf 16644104312) (lf 286725) (lf 286725)) (lf 1026919682631049378) (lf 1646665) (lf 16040960235)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (lf 130303739125901) (lf 62128917192721) (lf 1007699)) (node (node (lf 101715094462613) (lf 14362869824) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 14967070875) (lf 1144052860462039232)) (node (node (lf 53330676293663) (lf 131956428636256) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 53332622835744) (lf 3195211))) (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 8560226109437932765320) (lf 139104127639781)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 50583239802900) (lf 8389615707)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 12349513892) (lf 68725718556701) (lf 3162383)) (node (node (lf 123705863954589) (lf 138555109113976) (lf 123705863954589) (lf 123705863954589)) (lf 105015911309487) (lf 128108474179749) (lf 3244383))) (node (node (node (lf 110512261177481) (lf 109961632350236) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277356552) (lf 1925339) (lf 69826572574827)) (node (node (lf 83417800140907063963435012) (lf 105565330604086) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446959) (lf 122060220711062) (lf 2089087)) (node (node (lf 121506840682645) (lf 1753295) (lf 121506840682645) (lf 121506840682645)) (lf 104465886920854) (lf 139103053717709) (lf 3277083)) (node (lf 2885984291) (lf 4362469408) (lf 66527500755017) (lf 10470088732))) (node (node (node (lf 647215) (lf 105564391079976) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 14832738445) (lf 62129856913457)) (node (node (lf 10256632915856606773254) (lf 12482895930) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 132503030849705) (lf 136903762026649) (lf 17114800321)) (node (node (lf 10805829787) (lf 123159530176596) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 123710025195735) (lf 3260715)) (node (lf 29139809902597) (lf 11953832472922519257092) (lf 128108608430249) (lf 1695751)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046757502) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 468414498119122952) (lf 1925291)) (node (node (lf 9731940489) (lf 11543371820) (lf 9731940489) (lf 9731940489)) (lf 1062946280693907620) (lf 123709085524113) (lf 8523817079)) (node (node (lf 101715094446217) (lf 131954281152576) (lf 101715094446217) (lf 101715094446217)) (lf 3691405347) (lf 68725987057755) (lf 3162371)) (node (node (lf 35736342732817) (lf 15436906598) (lf 35736342732817) (lf 35736342732817)) (lf 104466155389082) (lf 15101305041) (lf 3342667))) (node (node (node (lf 1368199) (lf 126454038577176) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 647245) (lf 132507057823917)) (node (node (lf 29139004465171) (lf 12080242740) (lf 29139004465171) (lf 29139004465171)) (lf 11745452199) (lf 121510599237781) (lf 8523833403)) (node (node (lf 102815008792731) (lf 116561655005256) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 123709890978005) (lf 3293455)) (node (lf 106113677893785) (lf 140200551866527) (lf 531485236149411910) (lf 3178861))) (node (node (node (lf 1155085) (lf 14362574876) (lf 1155085) (lf 1155085)) (lf 8560118005452542083208) (lf 6241787981) (lf 69826572574767)) (node (node (lf 117108525703317) (lf 13893025846) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605713) (lf 119311441764505) (lf 69827176611934)) (node (node (lf 8117288054694580748428) (lf 1867983) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614297269) (lf 9298167940976811344076) (lf 3277089)) (node (lf 11208532131) (lf 12953575585) (lf 66528037642281) (lf 11543830572))) (node (node (node (lf 1433745) (lf 13892911144) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 647239) (lf 508967238281003088)) (node (node (lf 118209782210711) (lf 123157785346106) (lf 118209782210711) (lf 118209782210711)) (lf 132503030833321) (lf 136903761928345) (lf 16980582641)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 7084382990303170461848) (lf 140202699612375) (lf 3211569)) (node (lf 95119098552483) (lf 125908377215173) (lf 136904835899593) (lf 14228185172)))) (node (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 110514274869385) (lf 68726792478765)) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 8855446076609906966672) (lf 8523800631)) (node (node (lf 119309428072601) (lf 1695811) (lf 119309428072601) (lf 119309428072601)) (lf 1482805) (lf 53332555767885) (lf 3252619)) (node (node (lf 53328528744465) (lf 17047519358) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405487) (lf 1925349) (lf 3227987))) (node (node (node (lf 40133852209157) (lf 139648178307096) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 876623) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 123157382692916) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 118761551593620) (lf 68727732019293)) (node (node (lf 119859250970779) (lf 126457259802696) (lf 119859250970779) (lf 119859250970779)) (lf 531454995955236886) (lf 121510733455517) (lf 3277077)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 112160656195725) (lf 131951865233436) (lf 112160656195725) (lf 112160656195725)) (lf 32438747504683) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 116558702772373) (lf 15302311990) (lf 116558702772373) (lf 116558702772373)) (lf 62125695639569) (lf 136903762043081) (lf 17114587327)) (node (node (lf 990879889489035404) (lf 16107823216) (lf 990879889489035404) (lf 990879889489035404)) (lf 101717107875993) (lf 9298167940976408625308) (lf 3260709)) (node (lf 1368227) (lf 869299194036617376) (lf 136904835916005) (lf 12214919222))) (node (node (node (lf 1695903) (lf 15302197288) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 1695943) (lf 508966138500743216)) (node (node (lf 18143619768341) (lf 136351925076026) (lf 18143619768341) (lf 18143619768341)) (lf 106114751733905) (lf 6376104027) (lf 16980517057)) (node (node (lf 14966841503) (lf 1867990) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433495704) (lf 9371954918371161129118) (lf 3178821)) (node (lf 125905692565667) (lf 125358554316997) (lf 136905372803241) (lf 15033491552)))) (node (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 128107668906181) (lf 68726792233005)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 1744981) (lf 16711884985)) (node (node (lf 7969822190145161576596) (lf 1867843) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140413874196) (lf 53332555702301) (lf 3326211)) (node (node (lf 87046200935750735069642768) (lf 139653412798566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372703) (lf 1925283) (lf 3277149))) (node (node (node (lf 79791760533807327459983364) (lf 100066027552796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 216195324652584968) (lf 1794253) (lf 9298240007368016167116)) (node (node (lf 29139004465157) (lf 136351522422836) (lf 29139004465157) (lf 29139004465157)) (lf 26941189365801) (lf 999917878962077846) (lf 68727664902236)) (node (node (lf 121506840682651) (lf 139651399532616) (lf 121506840682651) (lf 121506840682651)) (lf 104465954168998) (lf 123709890928797) (lf 3277079)) (node (lf 8264866511433774596240) (lf 532528) (lf 1908841) (lf 3219847))) (node (node (node (lf 385041) (lf 94569274638376) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 14832738501) (lf 9372026984762365821102)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 97318524526761) (lf 136904298930389) (lf 17114833121)) (node (node (lf 2080595991) (lf 16913129596) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 69825498701855) (lf 3227943)) (node (lf 29139809902627) (lf 1613893) (lf 132506789404873) (lf 12886007872))) (node (node (node (lf 1140957193) (lf 138549740404776) (lf 1140957193) (lf 1140957193)) (lf 486415151055273996) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 17593863946260) (lf 109964048269376) (lf 17593863946260) (lf 17593863946260)) (lf 8855234388183685070992) (lf 6107586587) (lf 16711950529)) (node (node (lf 35736342749213) (lf 16913186940) (lf 35736342749213) (lf 35736342749213)) (lf 67074169126938) (lf 53332689952801) (lf 3211591)) (node (lf 125906229469349) (lf 127008023060679) (lf 1925227) (lf 15436144742))))) (node (node (node (node (node (lf 548869) (lf 16912449543) (lf 548869) (lf 548869)) (lf 1368103) (lf 40136939708425) (lf 1941739)) (node (node (lf 5436088337) (lf 105564659515436) (lf 5436088337) (lf 5436088337)) (lf 97318390243469) (lf 101553310987325458780586000) (lf 1007667)) (node (node (lf 119307280507029) (lf 123158187999296) (lf 119307280507029) (lf 119307280507029)) (lf 3557187619) (lf 122060556427418) (lf 1144052859925168320)) (node (node (lf 18143888220177) (lf 136354475212896) (lf 18143888220177) (lf 18143888220177)) (lf 104466155389082) (lf 53332488618016) (lf 3244363))) (node (node (node (lf 581639) (lf 14362542104) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 8560262138234951729288) (lf 130307900350637)) (node (node (lf 15944596496403) (lf 105565196386356) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 46734747664404) (lf 8389615675)) (node (node (lf 50031738724379) (lf 17046683715) (lf 50031738724379) (lf 50031738724379)) (lf 12349513876) (lf 68725718491165) (lf 3211535)) (node (node (lf 106113677910169) (lf 139654620758136) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309471) (lf 130307497435301) (lf 3277151))) (node (node (node (lf 110512261243017) (lf 10469629980) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 128657491869900) (lf 62129856929839)) (node (node (lf 83418980732527781374738436) (lf 12214362166) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416605737) (lf 123709622509781) (lf 69827243663455)) (node (node (lf 121506840682637) (lf 15033172047) (lf 121506840682637) (lf 121506840682637)) (lf 106115288719541) (lf 121510330736797) (lf 3326235)) (node (lf 3422855203) (lf 106115691389105) (lf 66527500754985) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 11274838056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 15906480269) (lf 62129856716849)) (node (node (lf 100615985504407) (lf 13893058618) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607919) (lf 136904298930377) (lf 17114734817)) (node (node (lf 12819112095) (lf 15302557780) (lf 12819112095) (lf 12819112095)) (lf 106115288604825) (lf 123710025195679) (lf 3309867)) (node (lf 29140078338053) (lf 11953868503918561476612) (lf 136905372803301) (lf 1105999)))) (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 468418346611163144) (lf 1941613)) (node (node (lf 10805715085) (lf 13892943916) (lf 10805715085) (lf 10805715085)) (lf 8707655931444491223180) (lf 132505178546321) (lf 8121147495)) (node (node (lf 119307280490633) (lf 136352327729216) (lf 119307280490633) (lf 119307280490633)) (lf 3691405331) (lf 53332555816989) (lf 3187075)) (node (node (lf 53328528777233) (lf 16107995248) (lf 53328528777233) (lf 53328528777233)) (lf 12550750362) (lf 15101272225) (lf 3178833))) (node (node (node (lf 1630343) (lf 131951596797976) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 630851) (lf 139104396091597)) (node (node (lf 46732801122323) (lf 13893009460) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 120960776315076) (lf 8255266875)) (node (node (lf 120407194837147) (lf 14362935368) (lf 120407194837147) (lf 120407194837147)) (lf 30239925518358) (lf 139103322218715) (lf 3326223)) (node (lf 123705863938201) (lf 140200551833775) (lf 531485236149411878) (lf 3195245))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 7315529805) (lf 69826438324327)) (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446957) (lf 123709622509769) (lf 69827176546398)) (node (node (lf 990879889489084564) (lf 15435874383) (lf 990879889489084564) (lf 990879889489084564)) (lf 106115288719529) (lf 9298167940976811344028) (lf 3326241)) (node (lf 11476967587) (lf 12953526449) (lf 62129453998121) (lf 12080021511))) (node (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 778319) (lf 508967238281003056)) (node (node (lf 819742003801809030) (lf 15302344762) (lf 819742003801809030) (lf 819742003801809030)) (lf 106114751766673) (lf 9150593986187843240136) (lf 16980582625)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594024) (lf 140202699612319) (lf 3260721)) (node (lf 99517145063587) (lf 125908377247941) (lf 136904835899561) (lf 1753095)))) (node (node (node (node (lf 4630585349) (lf 100065759117336) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 114912455614601) (lf 68727060930637)) (node (node (lf 14026940553) (lf 15302230060) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 6107603027) (lf 7986798647)) (node (node (lf 119309428007049) (lf 14227767363) (lf 119309428007049) (lf 119309428007049)) (lf 29140480991253) (lf 68725987057749) (lf 3260675)) (node (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 1876131) (lf 3277139))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663433) (lf 876635) (lf 139104127590573)) (node (node (lf 29138736029701) (lf 15302295604) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 120960574849172) (lf 68727664902236)) (node (node (lf 1286173) (lf 131954818023496) (lf 1286173) (lf 1286173)) (lf 64874877337622) (lf 139103053766813) (lf 3326229)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 16040911047) (lf 3309935))) (node (node (node (lf 112161729937549) (lf 136349911810076) (lf 112161729937549) (lf 112161729937549)) (lf 32438613270563) (lf 14027432133) (lf 110621361574202983892762670)) (node (node (lf 116560313385109) (lf 126456051843126) (lf 116560313385109) (lf 116560313385109)) (lf 62126769446929) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 2214846491) (lf 16643981391) (lf 2214846491) (lf 2214846491)) (lf 136901614297257) (lf 1826911) (lf 3309861)) (node (lf 1400995) (lf 565315) (lf 128108608659657) (lf 12482723847))) (node (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 59926403964965) (lf 1827023) (lf 16175194289)) (node (node (lf 13745439023113) (lf 138550948364346) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 6241869851) (lf 16980385985)) (node (node (lf 8191210140627843104918) (lf 15436791910) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405299277976) (lf 1843297) (lf 3195205)) (node (lf 125906229436579) (lf 1630279) (lf 132506789159081) (lf 1867783)))) (node (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 100616656707747) (lf 128106595131529) (lf 13429734148749316948012)) (node (node (lf 1812111379) (lf 138550008840236) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 51132995624981) (lf 136904768684216)) (node (node (lf 7969822186296669536392) (lf 15435874371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557064724) (lf 68725987057693) (lf 3350935)) (node (node (lf 87046201075363972919820304) (lf 136355548954736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117047) (lf 128658297356450) (lf 3342685))) (node (node (node (lf 79791760605864921497911300) (lf 102265050841116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277372964) (lf 1925325) (lf 8855504637150434525356)) (node (node (lf 46731190509573) (lf 138550545711156) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622125) (lf 122060287959190) (lf 8389492828)) (node (node (lf 121506572230805) (lf 14227767375) (lf 121506572230805) (lf 121506572230805)) (lf 104465954168982) (lf 139103322218701) (lf 3326231)) (node (lf 8265006124671624741008) (lf 532512) (lf 66528037642343) (lf 10200743943))) (node (node (node (lf 647185) (lf 98967321215016) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 15906480325) (lf 1974385)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 123709622493337) (lf 17114833089)) (node (node (lf 6375596059) (lf 17046683727) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 69825364451359) (lf 3309863)) (node (lf 29140078338083) (lf 46734412161093) (lf 132506789404841) (lf 548871))) (node (node (node (lf 2214731785) (lf 139649252048936) (lf 2214731785) (lf 2214731785)) (lf 97318390292621) (lf 62128917192781) (lf 1007735)) (node (node (lf 13745371906056) (lf 12885549120) (lf 13745371906056) (lf 13745371906056)) (lf 8855301943827497320592) (lf 4501428942933745877018) (lf 16175079617)) (node (node (lf 53328528793629) (lf 17047404670) (lf 53328528793629) (lf 53328528793629)) (lf 67074169061402) (lf 53332555735073) (lf 3227975)) (node (lf 125906229502117) (lf 963883583378350214) (lf 7449976939) (lf 16107044871))))) (node (node (node (node (node (lf 286739) (lf 16912539772) (lf 286739) (lf 286739)) (lf 25841275035683) (lf 44535120437257) (lf 15906726059)) (node (node (lf 5436219409) (lf 11543273516) (lf 5436219409) (lf 5436219409)) (lf 130303739076749) (lf 101553901283135817486237712) (lf 679987)) (node (node (lf 101715094462601) (lf 15302393920) (lf 101715094462601) (lf 101715094462601)) (lf 3557187603) (lf 1810525) (lf 1144050660901912768)) (node (node (lf 35736342732825) (lf 138553498501216) (lf 35736342732825) (lf 35736342732825)) (lf 12752216234) (lf 15101321437) (lf 3260747))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 8560262142083443769480) (lf 139104127639725)) (node (node (lf 29138736029715) (lf 12080144436) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 414377900465750036) (lf 8523833451)) (node (node (lf 10404368998033204142098) (lf 13422420040) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167217803412) (lf 105180088500219139439820828) (lf 3244303)) (node (node (lf 123708011454623) (lf 139654889193596) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866551) (lf 1062977070777794724) (lf 3318163))) (node (node (node (lf 756688309946753158) (lf 13892812828) (lf 756688309946753158) (lf 756688309946753158)) (lf 8560118009301034123428) (lf 1679437) (lf 69826572574823)) (node (node (lf 83418980840616371454885892) (lf 109963377180726) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 26941055115281) (lf 119311441764553) (lf 572024230805094494)) (node (node (lf 121506572181645) (lf 15034081376) (lf 121506572181645) (lf 121506572181645)) (lf 101717107974313) (lf 139103053717661) (lf 3178785)) (node (lf 2886000675) (lf 12953575609) (lf 57731273269289) (lf 11275395112))) (node (node (node (lf 1187975) (lf 109962437656616) (lf 1187975) (lf 1187975)) (lf 102816082649251) (lf 1695823) (lf 62129722695729)) (node (node (lf 118208171548823) (lf 116560715481146) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 123709622395033) (lf 17114734785)) (node (node (lf 14966595743) (lf 126458065109076) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 140202833862871) (lf 3326251)) (node (lf 10773096719422698307588) (lf 117111747322053) (lf 132506789388489) (lf 1695879)))) (node (node (node (node (lf 1327238) (lf 92369177608216) (lf 1327238) (lf 1327238)) (lf 56628003282983) (lf 468418346611146760) (lf 68727060930667)) (node (node (lf 11879456909) (lf 116559775957036) (lf 11879456909) (lf 11879456909)) (lf 1062946280693907596) (lf 8265082710607389065360) (lf 8121147447)) (node (node (lf 119309428007061) (lf 138551351017536) (lf 119309428007061) (lf 119309428007061)) (lf 3959840803) (lf 68725718605909) (lf 3195139)) (node (node (lf 53330676293661) (lf 16644866168) (lf 53330676293661) (lf 53330676293661)) (lf 104466155389082) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 876621) (lf 139104396091565)) (node (node (lf 15944596496389) (lf 116560312827956) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 990910679573102740) (lf 8255135803)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 64874877435942) (lf 123709890977949) (lf 3178773)) (node (lf 106113677893777) (lf 140200551833759) (lf 531481937547149350) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 15302098972) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034107016) (lf 6241755205) (lf 69826438324271)) (node (node (lf 117110136348821) (lf 14362787894) (lf 117110136348821) (lf 117110136348821)) (lf 35737416572945) (lf 136904298930391) (lf 69826908110942)) (node (node (lf 990879889489084556) (lf 15436734566) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115288719513) (lf 9298167940976811278492) (lf 3178789)) (node (lf 1351843) (lf 12953526433) (lf 66527500509225) (lf 12080701492))) (node (node (node (lf 1433735) (lf 14362673192) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 909391) (lf 508967238280806448)) (node (node (lf 963857191877664902) (lf 126456320278586) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607917) (lf 9150593986187708924056) (lf 16980582593)) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (lf 9150449853405433594008) (lf 140202699579551) (lf 3309873)) (node (lf 125905424130211) (lf 116561924391109) (lf 128108474212521) (lf 1753223)))) (node (node (node (node (lf 2483200005) (lf 102264782405656) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 119310502125705) (lf 68727060930605)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (lf 3288719403) (lf 5704933395) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 1753155) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557179428) (lf 53332555767837) (lf 3285391)) (node (node (lf 53330676293649) (lf 136354877866086) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117051) (lf 1925351) (lf 3342675))) (node (node (node (lf 40133852274697) (lf 94568469331996) (lf 40133852274697) (lf 40133852274697)) (lf 57727112241161) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 46730922074117) (lf 126455917625396) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715651750) (lf 119311441649815) (lf 8389607532)) (node (node (lf 51129505521691) (lf 136352864600136) (lf 51129505521691) (lf 51129505521691)) (lf 105015642742935) (lf 123709890928845) (lf 3211543)) (node (lf 123708011454617) (lf 1581121) (lf 15503777959) (lf 3252619))) (node (node (node (lf 139271) (lf 138548935098396) (lf 139271) (lf 139271)) (lf 58827831877675) (lf 14832771277) (lf 132507192058031)) (node (node (lf 116560313417877) (lf 131953610063926) (lf 116560313417877) (lf 116560313417877)) (lf 91882494582086001678942224) (lf 136903762043033) (lf 17114833145)) (node (node (lf 2214846487) (lf 16644694136) (lf 2214846487) (lf 2214846487)) (lf 136901614297241) (lf 69825498701915) (lf 3326245)) (node (lf 1351717) (lf 581699) (lf 128108608659625) (lf 12483354682))) (node (node (node (lf 927837191354318982) (lf 131952670539816) (lf 927837191354318982) (lf 927837191354318982)) (lf 216197523944275980) (lf 1958095) (lf 16175177961)) (node (node (lf 18143619768329) (lf 139650460008506) (lf 18143619768329) (lf 18143619768329)) (lf 132503030800529) (lf 6376087635) (lf 16712081633)) (node (node (lf 1318945) (lf 16107880560) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 53332690051153) (lf 3227973)) (node (lf 99517413531813) (lf 12027628456416746422278) (lf 136904835670185) (lf 1867911)))) (node (node (node (node (lf 73735) (lf 10201194520) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 8560262142083443769540) (lf 13429788191944845393964)) (node (node (lf 5570207763) (lf 139649520484396) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 51132995510293) (lf 8523849851)) (node (node (lf 7969822190145161576584) (lf 16107044931) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 68725718556749) (lf 3178761)) (node (node (lf 88521357631641) (lf 138554572243056) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117039) (lf 15638241477) (lf 3162463))) (node (node (node (lf 92919001391241) (lf 105563585773596) (lf 92919001391241) (lf 92919001391241)) (lf 468396903785332744) (lf 1794255) (lf 1957999)) (node (node (lf 46732801187861) (lf 139650057355316) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 118761685827734) (lf 16980484317)) (node (node (lf 121506572230797) (lf 14228774996) (lf 121506572230797) (lf 121506572230797)) (lf 101167352037526) (lf 123709890863261) (lf 3195163)) (node (lf 1335331) (lf 4362469408) (lf 62129454243913) (lf 10201653272))) (node (node (node (lf 385055) (lf 100066832859176) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 13758931085) (lf 62129856946257)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 136903762026697) (lf 17114800369)) (node (node (lf 6375596055) (lf 17047347326) (lf 6375596055) (lf 6375596055)) (lf 101716973658265) (lf 12913153249393756454942) (lf 3326247)) (node (lf 29140078370853) (lf 46734143692805) (lf 136904835915977) (lf 1105987))) (node (node (node (lf 3288473609) (lf 98967589650476) (lf 3288473609) (lf 3288473609)) (lf 130304007577771) (lf 62128917192777) (lf 974931)) (node (node (lf 17593863946248) (lf 13893107776) (lf 17593863946248) (lf 17593863946248)) (lf 8855301943827497287824) (lf 14967087323) (lf 1144052860462170336)) (node (node (lf 35736342749209) (lf 15302656096) (lf 35736342749209) (lf 35736342749209)) (lf 549471593488007194) (lf 53332622934096) (lf 3342663)) (node (lf 1026915284316102818) (lf 1035941177416278150) (lf 7315742763) (lf 16107233392))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ac109864113892ec628a84a296870fec2b18b42975f1a0c2514bad81be03744ea4bab86362ea634384a2974f15542614ba5843a28725d1c12b07092e8617682dd00ed2e7e0c48584973b1c940324b9b819e0c925ccc16d02652e5e2f58992972b07ec1ac8322972707f41944b9181662dea5c7c6ed13112e3623f840e971711fc2c24b898d1e23725c3c785086d2e160c383bc970703a425f4b81832a03ea5bfc4d70d392df616883c296f706245bb4b7987b612a25bbc03902012dd6346899a96e703a41a9833c96e302e42524b6f8522048c128837e96db087419d4b6b83c2090a3c3c79b0e2f10dc38b878696d303645514b67840a16ba5b2c05105252d8e106832e96c305a40994b5f807203f25aec30313d92d6e2e68b5988fe10325abc0e9067d2d5634a8211065d2d4e30b89c096a300840118332969f08442e3823e969b14c425a4b4b81720c725a4c3910711181e230860708892d1e28081308e5f0d6c19140c58016031438587b90e5d2d160f9800e9687165c22245638ac612e25a0c17707792cfe0eb8316967b1f0c4ed42e385c601da59bc7c3166d2cee2cc800e9673213c2c88850966f276c42742f9808a2a7a172c2f905ca01da59ac0e909792cce35a86830d461a8425184a1086e03043c0c3e30f021ee43b9470d8e1a1e0421b4b318f761c3a597c2d5090619ca596c3890a061b52595c69f0d6d180e301865b056a0abc1c34b298d26191c2e089b4964f01fc03e83c0964b05b42818572964702e4590c3190d9f1a1c25246cd8d9e19f43664b1f8d560de258ec6810d0a1b2a159c1ab035a2412154c2b305520932576c2e715d92c6e349833095cf139c5734b1984c20e1a58bc6a506f52c5634286b8962715bc03b4b1195f201dc587c12b074a0e2257cc25f15f1115612f8af087d30fa422a4b0d8c8e19aa577c82115de20a2585c60d0d812c261fd84c2960f0e140d08b0584be01da581c1f701a60ca2580c783086d2bfe0fd882895fb0c241bd4afb83f60ca257cc3a3070d2bde0fd832695eb0d7c1924af387520eac03b4af1825601da577c6350b2626cc3604aed83d60912575c26107192ba60658ac695cf06b408c4ae5897e1fba571c4370e3b1c743c54a8f87262a3a133c38704ce003a570c9f7070d2b7e4fb838c95870e241c6816515852b761af8adb81920c9256cc9fd00ed2b5e12f8ad587520e1a569c1f510e52b460658118936f09841c543a18bee26da1cfc39f074201da567c24d0396093a566c5150b092b2e25e8824959309841454ac78a8e12c2562c59b08892b0e1568076958307bc1254abf8bd621ca55ec5bd157721cc55cc59110e92ade0f88328956b07c41914ab38c52169a558c5bd155f29b44144aad83a6003a555c6c10c6a20a2554c1f705d6093a553c1f706452a96282844487d32a04212842707d2124a1f9c3f308412a8e1fd84be9543148c54bc6a50d71115654b8454953f0934513824e953b137c34e4a9b8bde241a54cc7db13b6241a54bc427084a0f9c2494a9586020c6a549c21d001d2a46144828b08ca014a547c39500ed2a361538a8b82ca01da544c7db13b52a1e0078a85843a0cfa541c0d7022d2a062388473084d29fe3e589db112929f6170807694f722d43e789da8407093c12681cb040529e60f6832294ef17dc34e4455884e109422a83f294eb126c06b4a7380ee29c612e800e94df13ac52a4a6d8b2220aa535c3ab071129a62b384bc94cf164445b4a658e6e1cfe3dd873e94c71ffc0074a618fb626e252fc803001d297628384b094b7296c17382eb1215296e44282f5113129663e7800e94af21cc3e389da94ab17ac34e4a5383f217bc1244a518f96003a527c8950fee29360f5800e9497145c2544a4586ca2912524c829148f1efc4ed4a4585ce0912521c6350d8129061af8365114928fe2448426947b1fac49f807694771f6c0074a398fae003a51bc6db120928d60fd83228ec71d0c3d987629467229445e86ef117528c64b1896f0dc225aa517c36306be21e2516c4eb09aa25e2500c623140128ae22d83f09453003c0e78322944f072c0074a2580ca10dc511c72514431eec3c14a1f8886153a50ec33b067e05bc0774a1b8a7612c22d1c6990b4612ca50cc363142f138c34e4a1583fa0c8a509c0cd0649284628b818f0b01283e091837a877f063c1df4a0d83aa003a505c16901d928260978504940f061c1e14a058a8e1b02501c223067616e42cb82b50cb5280631984448a7f14fc297844493ff148c35c49fd82560e224fdc0cf065127e614489f784c2003a4fac5070d7927ce026829293e31dfc396c0650e3a1cb24f7c51d0b0127b60ef831693d7013404c49e98c1a1aea4f3c30306312796149828f039a09b24f1c52b0a6e11124f0c1950779277e0c783bc93bb0b141dc49db8b2a003a4ecc1cf0b39275e343837893ab002c032870f0f761c924e9c67f0945274600587138e261c424e7c303062d2736180831693970ae412449c986020c624e3c0a30651271600584370e221edc3c249c3888615424e0c6a50d6d26fe005871d0e3526f603282d70e461ee43b449bb87060a3a0d1c1b1034601da4dcc1ed001d17762ee8223049926de1b0869c936b08442d649b38a6a152422249b1842a19242d649af88fa146c2c249ad91aa16f446b49ab87d612b24d4c2cd0775) (ReplayFast.packedGroup 6 0xf4c3738145028631d43e987bf101602e434f8a9518f31ad40eb8c778c1a0a4a63ac2ef09361ac409d82ef0a0e2b7c33b829303ae2a5c5d580b9102d318e358849b0a9a123417785070bea2b7c01587bf049202e4583c1d717552b7e358849b0a9a141c54b89e90276205c46080b9152a128c25481d70d060f6c35a860d0b4e23b209dc54d18ce115409d8b0693d3141c05181471756128c0eb868313d20a4a17cc2ef05f2318c3e987bf01722a540eb87f7095218ac2f38ade98c72a3c1cf842393d6108c63585db07f62a5c46088f706020cbc34f86c9040a18fc2dc42f98bea0be401587d30f7e092405c8b8983ae2a52246c2ef035e123217cca8f073e0be44f5c68b17110be654b8817118202e4180832f152a08140eb824884cf1ac424d86fd18ce153428382f9004e010402289eb18c62a5c441826718df27f417242678d62126c2a68507152e220c0138c690a96118c0208c4b18ce0f4c08581490256099c03b4c638dfa0be40138041008a27ac358849b1896141c1778c7116871b9c32bca9718c5108e54b88e885f329fc24d86fd05f21ac4625854d05de195c21180290fa604640518147152a075c149862b0fed108e358849b0a9a312c177848d13d6108c63786b10936312c177854d091a27ac63880f10dce2d0c358849b0a9a141c54b88c110c223dc47783010d3e084435a83330c1a23b406c8119028e31ce5a2829298e3153422a813d136f26dc007445598d2115461cc4610a95108e358849b0a9a141c2118c390146051c33b8bab18db075c1494c398a0e108c0518c3893d71ac424d8c67151e27ac6368c6f8bb630ea636c50718d72a5c460886111de2bc61808b5493d7126c3588c670a0e2a5c4f546578d62126c37e854d18960bbc2468c670a0e135454b89eb07a6043c3f784238a0e2a5c358849b0a9a123421185e70cee23b422acc670a9a31a42a58463029211541474423893623a4633854d18d2152c22b845b091a195c20084228caf18c4231867b0292195c5784c698a020e2261ccbab094612a40eb868307b61ad43068c3898cf10e421f854a93d723a43f78a8e891b12344f542f985ea17d41b282f898cb1f0c547883c98c71ae434f88f698c30264231804d0aa1317e05c880c98bb2f4441b4c5b8a7e20f2621c029004e1f0c57387be94d700bc21349f593ea218c46183130d2e0db462180b9103202fc41f80a314d6139c0d6811b01b20c0462cc68f06612b5e132838694d7310c05f883f01462eec44287db11fe23f447c84030a0e126c3588905152e237c62c8b330d6a111c341869f0a9612844888501089216140bb8149009a2b5c535807698b3310c47c87d90806141c60980ad0182076c54d8c20988723e43ec84030a0e2a540ed81e30952128c34184970d6a2a6e00584510e360f8c3b8877893eb2a6c4fa4adf87b6169a4fac8c30d1e27d44e480b91032011456f4c11827e0e3256fc301014602fc41f8ae701b20cc24fac507152e237c4fa8bbb110a1ac456f890697ef1a0c35a4adf893607e42d3845b0a9614043ed8ade93eb18344fa4bbb97ee2eec6218c110a0e30044884c118a0e30046084c578b2221ca62ac5071801314e4698c518b222352627c7fb001d30462838833189e2374608834f10fa1ac424d8c4b0a0e0bd454b88f707220f4a627c30118420f6c4c986bd13da0c5c306887d03ae17a42d34c4d81d2046a5a1c68b16ea257c419897d0bb62d0c61d42f9849a00ac17c4c4b835606dc2a64c4981ae0482621cbbb0a0e310c60089a0988f2654622c5911319310e2838c1c988316444c94c3b89aa0fec61d854b09fe12e261fc59110512dd63458b74987b16444834b4389ce0fec5a18c3b88b6115c20f4c398b4e25ca61bc39b073201da61ac1df10e530ce015802d0b7130c62b384b8985f14fc41a4c2d985a173c2e18874985b219c2e2893298571f1c2e787e094fb0bcc53e4c299206309e2688b3498472a4c19d43af875a0ebc03b4b358ace2cd25e1cbf5120d270e21e89c29777141c6088bbb18461b9c43185e9182630840eb83db1786169a612c027022d308e5dd86e7120d307630b86bc9777141c60e81dd03ca1ae435e8bf30c36185c0568951123e1ff45dd4c218d72307e34184a0983b141c6094c1b8c2e263260cc33d0052003a60bc59111a5305623f8672953f00fc54f4c13962a0c5a608cb1513d9303e2e285538b2226022a6c55308761532606c33b044201dc605c0e5067930264c08c078b2225fa602c223067d300e340831898031a7c35c4bff81b212f25fec59113292fee014802d09852fe63eb807697ef141c05c8ba897eb16444844bf3962a0c625f8c0d917df155425e4bed8c1209aa5f5c00f17d307ac130828897cf010c1264be58d3e1b2a5f1c04d0352054a5f0c6a30d4210da5efc7b90e16002a3bbc7b70eed2f7614c832e97b7088c022824c97b31454339847f08922cca5ebc0dd01f910a627585f7008a10a25eac4630a952f4e4cd869511b9288e511806497a302fc5d4cba906312f3e2a384b4979b1a945e5c51d0d712f261ac8320978f1e2c21b4bc58d3a17c43824bc38c1a1af25e0c80b13b6264a5dfc4c709612a2e19f833d05622a2a20bc4bd082e130a5dec0a302012eee35186a113892ee60588100976f02e40804bb582020c6c01781d704892ece2df83df0b5e)) (q (ReplayFast.packedGroup 6 0x15a60d98a8f009a141c4f48149070626ec144860d03ae1ad45d5869f017220ca245c50709361ac42b4848b0dd22a5c40b88f701721a7c5d584a90d6a075c1ed860d11da31862f785a698bb0e7c1808331152e036447888f70d3e23a43648aa30c8e23ba2b4c47108e6208405c84a907b6250c266894b0bde107a245c52f0366122c5478c388917122c0218c60820f141c0838c5d112a22342c9853e820f041c17cc6e913d5041e17c850704ce139c08382e719020bb416e8bd110a61f0c41d883500ee0c042e586e918f6212c073856918ee12ea17cc50704ce139c08382e719020bb416e82f918c6141c54b88f110c21f5c03b8c7519071ba447b4c758b962a5c27388e901ce15a425d83f507f631d44774c819196310e43583011296250c239847509760364199821115cf16444a742f9820e0b7417683c901e2115c09a8c42820f0be4573810698fb02fc4f341078d62126c625826707a60d94374858b0b0e041a63dc8590bab02fc18c41078d62126c21f89c309ce141c5e88853107630bc42c83010b96213c4258c77097603640838333084e08442ea885098ef0fd41fd885118eb084432385b095cf2b9c32b4c43988614fc09e82650715195e374865698cb30044af4c3b8b2623b2573c6b10936312c17c83d306ca161c57388cb18712b9e4f484e7060230e4435894b15ce041c61d4c498c8e16b261dc4730976250a573c4e715ce2a0406c85d5066608444a74c3995ae14fa32bc5070cad0be613382f88aa3164463544c187f6130217cc3130d62126c17c8507152e2f442a8843f18c915462838bd101e230e44f48c42887f10e421f85509873141c54b83130d62126c17c84e7189627a4599839f151e23c447b869f0d92191c2f3c5e711dd2cce465830106620f1c06c811a85f3139c625848b0082026402683c718910a8e5dd89f504ce100c28382a305f2221c44588811132204405c8a95094612a4341849500361ad43078adf8c2a1e063c0843685f3141c17c868f153720542b7c0b917e50be6358849b18ce15342018507078a0be454d81a10ade0ae417382dd187201da2b7c6b10936153454d8143028a05dc1e282f90806141c56f87bf0ade1f1c05c8bb7187208e45d54adf878a141c54b86b1093604ec40b88f111d6238447180b9159a2eac23e81d718ee2cca54dc3c505f2141c54b86b109361534633840315be0ae417382dd18722b6440b88f1118223ac47088e310c202e42e58bab094612a400d81db092e2a6a61cc7e50fbe1fcc3ff87bf0f8e02e42e58bab094612a400d81db092e1f4c54dc30116a22a6c5ec4adf878a0be42838a970d62126c2a6869706260f4c4f483710ade2b7c22a85ef11d915be013802b14a61fda17cc6b10936153434b8313035e0bb40268c3905f10f16358849b18ce141c17d856f151e0e5c00e87e50fbe1fcc3ff87d30f7e202c180832f066202e41e2456f952e1f5c40b88f1118223ac47087d511c60e7c05c8301065e0cc447b83c5975612a434f86c90036070435a865f0c962b340c98bac85f71ac424d854d00d606bc176804d13d20524280854b087a11844dd89e485471ac424d8c670a9a2eec4fa82670a0e312c1e287cb110222643478301152e220c2b78c75057231ec63e885b05f6172c15188910716225426a8c3b027a0ccc12080d918ff00bc08c4c7d85c22b6263dc5070d1e0c0454b88830ade1ac424d854d18960104179885b1122225426a8c3b066603645bc811898eb141c5dd88990d1e0c0454b88830ade1ac424d8c4b07a60d9442d8895065e30ee1088b4296f304f41c44b438b22225a2b7c397113e1a7c36486470847225c210c59111290f16358849b13ea312c633854d1776099c28383c5084630ec17382dd08421a3c3e98c6308af26dc03b442185721ac424d8c670a9a141c210802f004e01dc4db8a9718c623c443085cb04822d0c47644218d62126c63384570a0e15bc014802d0fde135408c842101462de22b7c507152e0ae4358849b18ce153403b89b711e2218447588e111c6172c47484d501ce0464051813d094612a40ba868317b215542b7857f11ee197c36349b7825626da61dc9f50d62126c2a68c4b187600a40138c7a987727d4358849b18962eec13383c507a60d942118c710a0e126c3588a9711da23a463585d518751ca63d9872898c72a5c4604b4384221644477445788ae124a1e2c6b10936312c2118c6305ce0f145a18029004e31d408f4b438d62126c6338507151e2d0a631c42318c6009c21186b1093615346258c63005231ee4f4811918eb13543f74c638d62126c6338697073e1bfa5a1cc6b152e179e2c888ec88471ac424d854d18960bb4020804d05f3026422b854b0a020524358849b13d21532133c5070d2e126c35883130dfa153413385e705de0be4013842318721ac424d854d05de141c4f4813b168530e60d7804306e20f4a211c5070dfa099c2f382f9004e00bc358849b18ce108c547839f13d62a5c460881711d623843ea88e311ee0c04197833101722edc34f86c9152a12a40c982a10382006c5d644238a0e1bf413385e705f21ac424d854d05de06bc021804d0dce108c4f481490a0230e44dd45e79102204405c8a9503ae128c254868307b61ad430688950bce169a17cc6fd04ce1ac424d8c670a9a141c34b831305de123417c8c6306e2) (ReplayFast.packedGroup 6 0x80605c8baa82771ac424d839118d20c4c09d83d3069a152c2318461051e2d940e68c730401101617288de85f7039419f42e58a0e2a5a09fc13f0d621a5c381413f8fb6041c283813f04cf2a5c46f41438c56169a09fc3a715c1041e5dd810711020c0409f85d5106d04fe5dd8107111a050c29f85931129041e283813f1536141c09f81070286099c1728bd1101a210c05c84a30d061ad417d86fd10a50bee28380b91756075c25483db109e18342d383dd0946125424b801b108a21043e086b1093610fc4e183010d1e183c1e28437185e1e142eb87b710a21c440058213065d0b9617281350a0e2a5c4728c3b18b50b9628382e5125220743f080b90ad214fc1328c11160e0a22172c3010d1e141c5a882e508ea11cc41080b91756128c25481d70d06125c24a83db0d6a250c4a5860d0b4e0bec06c84c285f7252c1ee891308ce1a3c5af80fd10d610142f485d712a62ecc4a742e58d1e0c045a8850705ca0b9c2b487c70fca1f7c3df853f017217ec25483dd07890b9617a86e905c904fe0a1850704ce04fc631850705f620ec2a6c0bf17e50bee46587d305f6232c29f82f50c4a234a09fc507152e099c0a1813f1802320a09fc50717a204fc3f387c30a7e0994600880b099b0e5c1c344579802202a09fc50717a204fc62a86e910b10f165d584a303c6076c24b8495138904fe374813f0a0e319417dc2ed05ba01dc54789b6827f1ba44f486b10936312c28382fb12be1a7c35a860d12960f14639813f07110f163478b33072b13444a142fb85ca0bd629f826518220a3a172c5070c1a1ad434f853f0c4a264a133c1430a0e23fc5e8883f0a7e2a5c46f82651822099c14882e18c4a241a133c7db028b2d144834143820e2eec283869709361ac463381451102224c4448895028613bc40880b9152a2ec425481d70d060f6c35a88910c1a169c13388890f9617a42eb889907fe11fc25c85550afd099e42d803916be099c06c889916b60fd425f41438d62126c2a68bbb110a224c2838a97110622243e5813518ce050c1cb82e505720b8442d85cf05ea226423f857f0ce2155431f86d485eb0e5c63742e1872e0b841798ad885cb2eec2838a97110622141cb86b10936312c078888b0f920f4c37383651132216c2e4847f171615fc0ac85550daa18fc33882c105a6122a0a1cbbb1126141c4448895110a227c34f86b51122050c15c82e51132172423f86710c8e2d0a172c6b10936312c2a688930a0e2a5c44187cb18ce0bd4172885b072a04ac073826702ea028c27f8bd50291050e5dd85070d62126c4428c4b152e220c44a83010d1e1f2c63386970286216c5dd889506022d545a142678b9e183444a868f1116221c3e48a95176212a40eb81e303b6125c24a83db07ba002c2d3871b0ba21dc444b878b042216b42fe843682870d941e986ff151e17a4197803f040a093209dc1af028604ea0a2c1450d1e23444f5867f04ce141c3588bb10172205463183970fa6126c2a68c6718962de4634854b08c2118c0a4812b11a62d145d082f8828b051413382e70999051622b8507020e2a5c47686b1093615341338c670d2e0c4c17d881701722eac25184a903ae1a0c1ed86b50c1a0a4c5b285a7028a152c27f870906e20f4c2a883c48e132a5c40b80b909520f6c5d581d709461a0c35a860d0b4e23a424d84ef0fae175c1ff84b888ab115403242fb8a0e099c22b8a9711821f5c47682fb0999195e5d584a903ae0f6c2d385518ba231aa266c507152e115c2a888ec85f71ac424d8c4b0602319c34b836503f20f4c17d839f065e1bfc10285e9048d115e13384cd05ce115c4d887d288af1ac424d82ed05ba1534633865708ad1336083826709361a5c26684ef0e1226ee014802d15c91c26358849b0a9a27a434b83130cae04ec0d7804d07a62fac1b844cd84ce1c243e98709099a0d944d8c7f70f8e0c045aa85910ff51c26358849b0a9a312c32b8c7118d201342a58461001e098414746578d62126c63382fb151d1336358849b0a9a27a41808c4b18ce0f4c1ca839305f60cc403b80d91849099e0838bbb0a0e1f6447c88fd0fb6230c47d8905152e237c133881901722a545d884a9120e075c341849507b60f741ef86b50c1a169c2dd82f905721334431803916be076c5db8241032608345d644cd8b761a3c47e88f90fb2296c2eb8b8b0c1e24240c08193086e26c451142678d621a5c1338708891701940cc84558e461ee43a342f993ee0a2a133c301177619741338a5b10c60a8e4838b5517e9099e358849b0a9a141c54b88df0fb6319c34b89e9120e18ac151862b0a9a1f6c633826708aa013463942678c56099a151c1450352067c582828e84cf1f6c38183ab075201dc02689bb0291041e5dd8507080627d413382a3020e0be424588871116223444c88110172133429f85fb1756128c2548683092a006c56f86b48917141c24584cd97a2133440688530f822104422883501722eac25181e303b61a0c24b849500161ad438d860f0c2a2b8a266cbd1101a02e45d584a30952075c34183db0d6a1834630884e8917141c54d848b05ce133432b853f0b261fda32bc2e7099a15a432b44cd988613344a1456985da0b7403b8a8f02560e2c132853e8917141c245856f0f7d122e0d985070d2e0c4c245837107a61ba42c48c430ad2317403580690769))) (q (q (ReplayFast.packedGroup 6 0x59628a8bf2828b2a3c026854b0ece2d14469413b8a2a2eaa04bc36f02ca051409d87db11fe0acc40c80b91446025c5884713812e2a32159c14502ca025c09d87db11fe0acc58888de8a9b2dbc0a7416582ca237c181813b125224143d187b082cb1f6c570836f02ca237c352813b020e153438947b18e122062389c8df036224422a6c7db11fe15341d741b18d161c4c6004165828a04ec3ed88ff0d2e1ac41d383a505be1c020a2c145103202e451181451032296c41f894302761f6c47f81650a2a24140d88b1082cb051440c81650fb608040eb82f90f6227e20b2c145103202e4511894302ca051440c8a5b107e04ec3ed88ff074e0e8c488807703461a7c04689050a2a31e41004943828a206405c87db11fe041c24d831314b620fc4fb828114450e163468bc285032b5c534894300a20a04222812f070929a617c87b11285296e05c852317e527de0a28819017204ec3ed88ff020e126c18989f71447279c46f49f787460e9403b89e9809a250a159c929056627a2385c00b03ce1c2c3dc874e93d32a8441f4145828a237c494890502761e8e3d18a970e270c0c18c849d0e251e8e3458c2912211d062688a688e271a941818688851b1a94181828c8a9b237c02683030632028c507814a828b051409d836f0fb623fc0d48b10828b0dbc3ed8ae102761f6c47f810707460e940a2807686df20fc13fc5230a9904ee461813b107e08ce05f89c88277230c34b831302760dbc4f48819020e126c38987a313ee288c04b817711fe1f6c4fb80b90d1e2edc54a81d70466242c13f829104be068c17f89050a2a1614254847f07b623ec630890684ff23fc13f838b025e1d02119c30105d6218c119832e94470c4c4a147a3903202e43ed88ff020e126c1898a9503ae0be430687b10512250c12f81a3120a14545fb8bb08e271f6c47f810709360c4c3d182a70e2601dc0268097128703540a947a390321e8c0bb80b906021a3c1978bb7152a08141198bb510c51e8e40c80b906021a3c3ed88ff11fa23e43ec8107065e0cc454a80df01ba075c2a58051009a2bcc488869f0d922f942aa87a30a2a1e0a3d1c6b50c1a0a2c1c1826515491e0e15081c10a1e147c2af87a30f421edc3dd87110eb61e0c005843703c6193410c413b918604ec4a149f784fa0e1a16fc2f105be01da4fac12706fd250e4a189e9936e237a4e1c6a506020c64051814b02460a361bf86b7062e0944306828c936f2a5c35283010d1e0c644d8c49d0d11250e3ed8ae08f630a0c1c3413b827604d446188f90fb2041c3d888df087f1a3c54b850f087d24a628a8a968f630a9c3ed88ff0e2601dc026809717c6053c051812f07062a540eb82910e83241c31bc6370c4a1112389c16502d6053c13e838c887f1a94180833106f20dec4f38317038602840ad80c104cf049c00587130e8104ee09d82670fb623fc34b86b1087e06b40d48af30e0510fe46187db11fe041c3d8843f15e6051602681450a9510fe461891106021a3c1988be501b210fa3d8c7db11fe041c34b86b10e061d9c579413b91861a3c47e88f904de143c28f87b111be0c0409d47b191861454159890506021a3c3ed88ff020e0cc43b380d915e624445f2843f8aaa10fa3b6c4370ca61e0c3dd87b0887f10fc481413b82760cba3b3c04d17c6152c35dc0a31711152e0a7838305110a963b687b30e9504ee3528379062e1adc0e1829d0bfe096c21b871d0ecd041e5dd81070276221428382a50dd2300444f42a58a0e1aec49483cd09361ac454b888318d20cec1c3854b054a074421e826a9253141c4a18928929f155425c49438a0e1aec24d86b118960d3c1e949298ade204235dc391152e220a09dc13b0d751f5e075833c8d77141c5e88b368c0f0d3c19e4569805200ac1a1443f89a212f2202c029004e2a0a09fc353181904f63ed8c228277041c09d813f05ca04f428386e918c90b8607484ba827b0b841e6850703660b8417782e705ba0bb4202843f026a1ba42c485870d7601b409e8569102e02e430346bb80ee115e014802b067104f60728175027a046a202c39d08ae101229fc8e517f10b860d9850705c20f4c37486fd069a0d3c2e88a970a7d174623387e31226254c4af882110d602e417a86150ba114fe09a843f0a7e02e461c86078a0e23843ea88e311ee218462d85fb05ea18541e2453f9872205a21fcc3911e10b862838a9705c110166328c3685c30e44297850711ca1f5c61b804d05c2205c05c8bab03ae0a4c303828885c30e4447287d7186e01340d9852f069e16244f4814916c2046a09fc13b11fe14fc09f8ad7080904fe47f813b027e0a9c29f81070a0e0b8402682670fb609941d3891105ea18340a2829085c31f6c47f81070a0e01dc1d28266827f04ec47f853f05c204fa17ac69f0d750a360eb828c827f23fc28382f504cd04ee083813f0276141c494802900562a5c21f87d692530bb416e86b10936319c2838077186e250c4948c0b0aa1250e17686b10936319c588413b827e041c283813b005200ac4a189291802202c1ce8340928700ac014843f87220d0a09dc13f0d62126c0838507027610fc49483d318961542494c34f0aa11c2605c83188aa315bc2a845d18c1e0f122a8ca97102d118e54b88f0887f1ac424d8c670a0e30dc0d7804d17e6304c05181d702920a4c14485010c0d) (ReplayFast.packedGroup 6 0x3be01480ee81db00a4076422d805608b2233c4770cb110fe23a8572873311dc32d42b388ea15c2140c2af17d9098e23a8b24844f00a450541b1975e1ae204bc27f012e2cda0bac5fd0d8d04ee39d810d8e520192085c00b16621cda04cc5150d71025e04b810b044e11dc23a809911ca06c44af839d0da9026604c8227104202e448987e308ce11d423b810b0656025c1c883d3069a21ac36a895f0d3e1a2c09d89470dfa04344a9413b82ea04ea113c09701320acc37482270d021a2c3848832844f042c04b83130936041c04c826305020f4c1a682b30dd21bf419583990d3e10fc18189e70d6e0c5c05180b90c1a075c4148153029a2d94145804d044d10fe34f88e10faa238c40b88f110c204362e5810d0d910f16183830503c62742086c0b90d3e190c3258647087e1edc3c2810d09521ad422883c4821b143c086443f81721c443ad843f0d0e0c1c1828b710016086c018801b047d10fe388831b03c6076c00583b5892e1a221ccc8f710660e5605c89e68567098c04c82b285f302e460142b3856623ac28a855085672a5c4f385150172209a140c9e9186d098e0858099012e041c24d831307220a02085c099012e042c23387e31226232c410868f060202e44db88e5152a05d44a386e90dfa257c34f865704c61744197833117ca1b2406e878284c7042c465868f0602026441080970172244c23389b711ca2a540ba89470dd2257c32b86fd12a608bc159417583ae2ec4341839f0c1a0be2085c09702ea042c13188c103620dc637488dc84c7042c180868f013204d45a88263060202643848816856f157c21b8a210f410ace05c869f06022d4419783310d922f940e080dd0542191c10c87830eb212a43dd801b051b1c3c005426393ce10fc05c881a8217026404b8107021505d604c8097020e126c189810b0a9626dc40b88eb017204ec5d881d70d060e7c3068b6505260a2c476804d044e03540a6410b8d2e126c189810b07a60dc424d8313149a29a2085c9e9151d026604b81070132042c465834f07a60e741c8895f03622392085c10b136e2392085c47108ea042c1ca858e821b147c21b410b86021a5c358810b021a0d94435894b16aa2b9a086c3d3072e1bfa085c94b0c56003c5a28ac88133025c08386b101320d3c1e9839107320e6c61b804d029e04cc21d844313ca003c08586fd0b2a18ea085c09701320d3c1e98c37009a0e641c88107029e0e6c099844313ca18341ce86970d621bfc31589c111d9026604b8107021a0f4c1b2810b0dd21bf4570809911ba06c44604099813227ac0ba425d842208fa0bac301051a1a7c0ba8a971362279a0bac2b302ea2a5447680a3091d05d60eb8b65051623b4113814d0206003c12e826300ee05d422242278ece29ca04cc9eb0c1a02641138b2b11b9089e180860d044e0a341da82f4851b26dc47b422786022d4430689e710c223dc478869f05ea23b4287851f0c6e195c35d814f029a0a0c081800f02ea01dc14a828d0aaa1b1c31f8647056e089c47741758aca05d235dc503025a0a3414a80768caf0cc40af8be4851b172c47188e1028a11e42c784d111d102660268be30132053c05184790246195c14688c08caf27ac4e1886111e2172c54a867304621c721dac69f13610ace0268be30d760a4a0b2c5cb1319051633586730c860b4c512410b812e04341e98365020e0ed408581450566059449488ed091e043c081800f168a23a414584bd04ba2c4a247c153029a01443b3865700ed05161da82b30d2e1ac404b810d0dfe041c1e98365076a042c28a8145152e123c0518153029a014447687670e3601da3b3c12d088a003c5a2872584c60a2a38dc3b50a2a2a5c04b810d07a60d94476810b0caf29c45a2828a891f145454b865711d9042e08586e7091d152e468851518c5123e306848f138223aa247c60d0a2a0e7c54b868311c21f54471886111e2172c5d884a1018202b45ec82c105a6003c0df800b0e361c3c3b887bb0f161c945f0806508fa2b340ac857e82cb01a40268be3029e043c08181230266140c25e828d11d1042e30686970d621bfc0b28515152e0bd447b4099809a2f8c0858098876b0434570439f8a2a1ad20a2c04d17c60a4c05181d70275043604b8107073e051408688c110c20c045aa85e6873f0c0c352836f93ce028c507814c856723444db88ea82cb18ac4bf410d82ca0e7c0a2836506de123c37e854b021a028c0a6812302d60ed4156828b03f21d9c476410d828a05941cf836506de123c37e854b0d620acc02889eb0f4601dc0b9816b029a04344f3871d001e081457647a3855a0a2c0fc875f93ce23b22a5c6b10566014430682870a96028c0a681230ebe1d9e1818b168ebf2cac47b454b93d6152c03b817302d605340868245040a279c38ec8c109230c04197410d808a0434248858e8a9708bc4f5829513ce230447b88e10faa238c4788301152a0cbc34f86c905ea070432186470a1e147c10c84370e3a1d7a159c14f056605ac1da8133055a10ec2218289168a18ea247c989036223aa1b7c36513d61a5c35885750a2a1bfc54b88c111ee0c0434f82f50c1a0cbc19886c9040a0364474863f056601442a580a302361354247836f0cf5152e09d81d7048e0dbe2f488ec8567053c147816b055a0ed20b2c14500d601a45f183b50146059437489e711d5)) (q (ReplayFast.packedGroup 6 0x278443842a3854631de4c88c758b2a1e0a639c205067530562e68c1485470a8c6314c718c8e1a443634c6f892a14242514c6b8ce215ec3664c678c8e19b2632c62f0d81318e62e898e8c47188c3604c5d8b2a297a151c2a318b9318605889e698bb1bbc375890118b727a44b44bd992ce28ce2c8896485472f6451982a2896f12dc19f4c4b91fe1112621c1df112930ee010801f01f928ce05c86eb1466279c4784a338dde28cc1ca88de81d703ac25f4a338dda02e44f38a329873290c4764c2f83be0c72614c4870e1a1e32612c6330c46304e456844482df036407e40ef86760cfc0b780ee94b706540c3884c9197232c22242a397b21bbc37686eb0546242c4f089829467279447542a38dde0a8c52d88c314661bbc609890681d703ac21f84b898271bbc1a58323182307d451d4bed8166145c2514a5b97b20b4452d8bec981b0ac41164c0b86961a725fcc5eb09a61a72576c6910c8e1aac3644a5b8dd61bb452d83c1032a22cc1a58aec97ef0d2c1914bed85a21bb41dc88d097d714245f0c513178d2f6637786eb13ee20625eac48108f62e8a5ddc6430e212ed61ed83f508112dbe26985df0d392c1634887b78c8e1b22151c2a30f6e23d24a1c591133123ce05c831a8f6f0c2458242a38f6e0a8c4a188f285471edc1518b6e9767265c5d6c591131d1d0e032810d0eca1d0c12d89f496df243436e89a50de62dbc4ce4ba38aae156c5124b89806a064c0804b6f8d562dbc4c74b79807217341214b6f8d261b243238b5b8b22265a5a2c55516112cce55b8a5e9663040407d80350ac90a8e3db82a293a715d40c489d285471bbc1514b25892e128a151c30905452c6e37786d7122127e627c81268f6f1edc4b5882f11e60e543db89f914171ecc44d49f98f6e22ec19583b714151ede3db89f912da20c41ca88f4962702c418c49f993f21bb43758ad915491d8e093876304b52b6618087088f6f1edc56c88f4960f1ecc44e4ad995b225b2582cb55133216444c84b018d561b241c0829f0c02152e03287b50a952b7e50789d095b320c456c89a70dc21b7c4c389e5133d2b661848b55133225ec4ac8923100a1a4c2a8832f01b208342af893915be261c37b899f05a217341e0803901be2b6256fc19515be0f02570cbef0d952b7e01c82cf15c2288a507c1bf0f051ede3db8a0f102e1bb43758acb91d627944784a0f95be204c50786d710661aac349855101b21b5c41986cb0aaa2b2a576c8b315cf2ad43c24ae5837e298a56fc6d715be2b8e360863513252b7e18486eb0dda1a4c2a8832f154a2b7c0ca83c1059e0b4411a8951123e254c570c0b702012b7e1848693065e08342a880df01b22d445aa8919128a25c44c089830abe0b4449783c10072173456cc191144611ac1ef840a959b11f45124aa592c627944b44a9b8aaa2a361fa84ba95071804005c00b0eca096a539c7b310fd29a637588b88f6f29a43db4a71814229960938a6501c129a637686eb14b5127e01c85cd08fe2ddc207849f0b09296e3d9889313ca2262526c5990e71288e34983090aa228864a9832e941f1a6c55a877c94170dcc501cab514bd27e637589f7905a27a616883ba93cb06545be49d38166040407d8031006a279428b8585095211a41ea895313a60cba4f2c919128a26244a987b0938700e45ad4953841a254a1dcc1950771099e18486930d562c7c1bd86cb04aa13e413349b78bd6241a4a9c2090ac9251e1ef84a89287237c37788f492270b2433948218aca083415d82408fc708240ec823e88d711ac4f883f88f871a4c3ddc6ab0d951ee60df87528f6f20443d9c2c507751ec6349832e8f5b21a443289d48f4f24644a287f113a91e8e161860f14491e7e34f8be5077a0eec35c815909e61214041872d0f511e660f5821d067e0cec07283a300ee00fc17482448f2f0e441a783d318162e823cac2e706ca0f4a3c9c305060e27423c8c45f09691186230845d09690b7616e82ed151e2e8c03b478b8a020e323c4c30106611886147862108891e163f9800e8f07201c007477d8f7e003a3bac7d3001d1dc63f5800e8edb1fbc00747678f86003a3adc7f7001d1d5e405800e8ea71f1c00747518fc2003a3a6c7e708891d163f2800e8e7b00740074739805a003a239c7df001d1006239840087fb11cc1fe43ff88e60ffa1fcc46b07f10fde23583f687f30f5c1fc43f787ae0fda39ac7710ead1cc63b8874c8e571dc43a247298ee21cf2393c7710e6910de3d3843680cb1e9c032400b8f4e002a2b9c7b30ae51c8e3d9875289331edc24c471d8f6e1d6a38dc7b70ea11c663db87388e2b1edc3be46038f76180a388c7bb16010a363dd828c8e1f1eec3d646bb8f761e6232dc7bb0ee919663dd87308ba31ee42e846578f721e7a24cc793093119563cb84988ca71e5424c46038f22126221bc789086d019639580648ba31c8c032458f8e4e0192005c719001515ce38a800a8ae30d1c501456580422eb22b0c46f0ed911de23b86028abf134c551455186122c6a10dc0230435085e01182168433008c10c449987b21262243c469090d0f8e1ea83e28a9711bc329449388de1952247c46d0ac11216236855e87cb0f541f2403d803e00f201dc01f00750fe601283f887ef00941fb447588d21212071c02101c5038601080e0808f009c0234049804e0122238c4710925) (q (ReplayFast.packedGroup 6 0x2886510868706f5288664084a50d120c3c4facbdf13e9022604481951442327e15f83c0944306545f0810100622ddc5c08c3b13ca28825f0c46908da160a510c19519021744086878d0f4a1cec5f08687092e28840714be198de113c1bec487091e160a044cc6f1902096464185cb01120b045c8837d0e2211f4289867308a212a21bec5cb13a60b046378c8106fa1a0c252844f12161e024fac77307c5274e160803908fe0904150867086fb1e8439b82c10b9630ec637837d092e123c4fa870f0062274a5c8c64516032c2c33649d398de32045e3870d0ee6274a4fac0fd0482083407149d38e5631bc64089bf040e090411e803907c6292c0938c9e86fb0b0461d8c6f19021294227837d12161a2418789d117be2e1c3b986450ce211fc1f1490b8062006c121437d86221a2212cc95d0dba23f2044cc3b18de32045ce80890d061ab42278710811330ec08687a5173a1cfc032875d0ba21dcc2e58c6f1902022412c868706120c3c25184a517da113c146801b024e1c44018823f0202086c2be86410cd617fc1be425999021cfc637848f0e1e1c4412c80310202062457142598e7e30ec6378c81051a09644fa8b9107c6292a387c47d0a2615fa044c00700020c4404441458d161aac6488c3b115a32040a283b70d961b246598b85194e1c3c4858ae50ca2193c24287a10e7e1c442278687092e274a227c4a3089e12923cdc7170f3614a2572cca71955242e6598c81115a30ec3558c91032a3294080803114451c3e34586ab19221b0c34b865d190e1c1c0868575195105160a28b8912161a2c01a8101010a020c5c4805b190222b461d85cb0ce6090433882430bfa191c0e0870f0d0e0c2418884a50436006c14687588e1f070464086ab076a0724387828d0036078425484530c3d07263d08cb6828b05140e4890b846e1da648286f1121508de37a86f3130507263458c81115a30ec3558c9118de072407d81010062288c11b86c9053e193c3b483810d0e0c3c18884a313af26fc5f0476998de320405080e30e6e1cfc38881270a26292c2248584846f32043558c91173a32fc6488cbc83931a2c35581c90d961b242bc829f13ae128a0e4c68b190222b461d86ab19222e740e4868706120c3c18884a3094a0a342898cb883931a2c45686ab192230ec086873b173a1cfc2e88769031231bc6408689092e049c58080e301fa00c41468c9f15ca32ec11b89070392290c12a88849977327c1bf8255038e0b6411e4ae58de62b92580c6ab19222d545804ae595ca0a320a2c145197532fe1878311051932f6086873b076a038a65dc68b115a1aac6488c3b190e04343d28cb699730f7c64d4cb78d561b2c0bacca7090905163458c87190222b43558c91028a05d2640c3d907aa12920bac10100622ddc61d8a23190105163458c6f187622b43558c91190e2e7439f85cb03120514343849715c505166378c9109461294289857d0af20f540a281750e2132260038ae3824e0dea001c003191202e445f8cb715c5322664489e7117e32de36d86d91166279445c4cad82fe0ef264dcc3b0ba204343b9873b07c6000401880e301f9326615f83ba9913279c5714c839906244436c890a99071b7437989a095c722fc36e88a482d32b8c44f4089991e30ec641400385461a2c3558c9102d2000c05180b9016602dc45088a7107215445118cb301e6229437a86f3116622e40a9804b0111000e34586ab187622b40018035171203f408081910e8603743658ca71912229437a88b299130c0c18d8c8f03b6078c14687a109091d0e46186f511a1000e34588ad18761aac6488003170a32b43d986cb0d920c242a88b55065e329c06e820d04121d0c5ce86430e7e274e0938b00915b1aac64a8c9901f5000e3458c3b0d56324436189e71142229c45283090aa2288c37a86f30d961b2419780dd000622cc45c8ca70c8608344e985cb0e8632245ce416985461a2c35586970656326c1db8b8506ea1ecc36583950f9a229c41c887f196632b405180a9016e054c0a6804d196a0a340b4817f0ab60f0445982d1052b1bc445c4169915a1f343e786ab19222e7414a807702d605a419e4cb5837e2962656c68b19661aac3658caf195932ce1678cb183220f02657c17f02be03ea656c68b0d561b2c65383950f9a324465288b30de222e46438cab821a32a63d28484994f125427984a2994b1aac648819517020f0415f810d0e76038c64ec3110769326e151868b0d5632441ca87cd114a1bd437988b3117232342e58c87193a028c059883902a6012c64d8b9d1947064c0444c9b8d5622cc051814d024613f44538c911935328652188b489fb1254284855709f9327e18781c306fd32763458c870b9622cc64688a70f9a1aac6488c6f17122e7464dc8b51912290c43f410b8216038a64cc6ab02be1b2a64bc5d1173a1dcc14684970946129422783e2992b05643654c9388aa0672641cc8317393246237846d0d8d323e1ec8688811300d416984830111320607d8101171200c45ce810d0cb61cec64080e2991b1aac645c55b0d9532261648bbb0c2218643884bbb8ce619b423e8bba990f1aac642c64b0d91320e1da828c9903125c25184a50a260f8a151c2a310f6320443c486b90d61112640c80f0dde1bb4212cc7910c5025655b8752808f109420f8095008d31ee375887698f3) (ReplayFast.packedGroup 6 0x321c3da87070d9615d45728b27193d319643e86db18f12f8616a83c0977727cc61b4b6b95962744597c03116d52b2e0ec8209047928de1978953066128863a781e892b706442c747158e2a0fdc2d746ad8d061ab4357844f178d22b612181c104811ed634588ac8f3705fc1e0478d83ae090a001c00318ed0c4618889d085ff256c22240038546000c41182ff0b8a2f623c0c59112cd13f63d9888e85ff239c27e86c084f71e3449f8051029e04cc3b8807100d20bfc13d44fd8f0225bc345893d122a1fa430689650c4618d43148633111e25a43c682c909e21ecc48086f512c6321c64684fc8f1b24fc22247818dba1b6c36c8aa512011da653388b48eb30b1c1214747806a061408047438d560aec36482a1047910b63178a2080af2264314889480070a8c00187d511c2238c40b805711be1b7437a86f311ee23ac47885cb085a028c05c80b3015202dc451883d1952054c0a688c10096048c6518759051a1d0c32582c116011d0e2b28b9d0ab606040b0442d902e015c216449f8f262e1a216c8df0dea23ac36e88f70de623c43a1868b18de172c47188e11602190c325842d0ab60604365870f093e04043418b8700621e0425247438d820b24441863511d911d61a28322885b238c47087d50e85015e40b88e311c21f5402b842d114602e44f488f10de223ac0ca8101006211d41e082bf04720c6c3c98b1d195e163a216c81700ae1d1c05183290f1a23c43b480a30652205c36081d70c5e220c162842c8f1b075c2e582d108591d660df8a388e8f1d1c3ac47698b8a179a3acc8f10d8218a4476474788ea1b0c1db88e311c21f5434b865d0b960b44383857516fa05fc585868b0ce619b406d86430c962e7457287110d521b2a23ac035193d015e40b88f70db61b6456540038546000c23a80568afb04d4069405780ae1d1c2be881316ba1d622bec0a310321bd4413868b191a1aac3de881b195220541848551065e0824365809b0aae03842be8737017a0a323a3c05710321bd4413868b0de620b42e58c6f0e8e0b243accaab10211d1e6468c87103e1ef440d8743961613f2322c18d0b0915f640c86f5104e1a2c379882d0b96323464386ab103e1ef440d86cb0d92190c58584fd05a619942e88ba30e8e144c0cc858489fb19cc5dd8483173912760e5833a88eb27a441687b318ca204213dc1f116ca1112105cca709460226227879a80af207c3de881b10661b7436d86d91032209c41682d101120efc40680570146082c40989cf015a030464c83c103b60a340cb8b9c84171b0419481530c1a075c025828704f6204202bc81905a2172c1df8089103e1ef440d8c6f00ae1b04306820b165e19cc336847d028a08dc1508b9d0b1e1cfc388871d024e1ab4320860104360c241c04237847a004c120420b837e1df20a2c28d13a22e743228b8680af2c2c02b408983062df202bc5cb05a219cc24b84a30afa0f02001c2a30006022405180b3015202dc02b8145041608dc23a87b30ed111d623a86f10927226455b8a6288eb260c6328892885f224c0fe897e885b090c07c83c08417028c2e5820b006a0b4c65d420b8d16321c2e586ab1922028c105842f19120b24216442f8dea32a448c8a230e8510b635588f906521f6451181d7047a10b41468759160a086a216c1bf1475082e2e580a305a20ca45be81d701f2090a0a2cbe11936172c51b82d104b2082c0a986c106520514143846500f20152105c84d0db621620a2c6c1065218340eb86730cda2de4121823d08d20a8400f8b9d0ba201943c687b508ea10b4217828d0416124a02bc0b7015202cc0518575028a1a2c4f0805709fa00d40c9849d197617145e186f3188d127635580a3058e021c2c2849d19121bcc65488d706121a22644ccbf0d8113f605180b70d161aac64884fd0d2e1b0c4ebc7070d8218a448344fd8de632a448f8a2311ad015e34586ab19221b0c2ba86970cba172c3838ca9198213f402b803503260b4c24182430482160c33885850382155c32189d689fb1aac6548cc1190e32446468a230fa220ec5ce814d0e7e0a34091830f09fa3222660cc8f06122312652c5090b01320e010801f01fd051605980a3028a320c3608cc105923292660ccbf0dba32e665c889e997f20fc1948885197b0a1c0a94ca5816605140518ca49977090c0eb8328994b1b0465286dd13261b7419481f50ead32e655b875699530d141924ca58c1a20fc194815303ae012c143827b110915662ac8580828b02cc051819513ca0f0c16283290d8205140b486d9113105160fe828702a6213a044c2a3028a022401a8b89193628dc64fc191020102260448be1193627a451b4c9b8dba1bd44c44a37946e24425f0cb9113421bc44c44b918db61b644c1444b88d211bc338425982fe2df206dc44b089212a2044c25901121a0433e80db030203ec5acc15b06f5288631a898c8f031ddc1f1425984b20df60ca8be081b7022433f844f18de036c0ca8b7d06fa202436c87fc86fb06545bb8c9f0ba204343c687a506f9036e044867f089e1294346868f1906172c06d890b07be0b0464d40db8b96036c3c082c117211e0661d85d108d61dcc1f1803916b1036e2e58c3b18de3204388870d173a1dcc4e983e2811331bc61d808900c206045bb80fb0202057c06d815b006216042898c8114421a0c35687810949))))) (q (q (q (ReplayFast.packedGroup 6 0x28862798be489331264344493f91a616543ba437186e225223f5c2a1053608f20aac15506f51ed614d85608f0f0c245b1474386121c9e06f83308cab090c246cbdf144110d613b809506e316543a24311990a2892151c0df01f5001e003828591da165451c4007800e29220e4cbbb07a5012e28a8c00800f00dc00381c90fd2245449e88af00960c0c35289e7062e2a5c35b80a7016a076c22989d1170e13d41bd42538d1a1e02025c303122a1fa435284350096240414289690dce25bc34589e7062e029c05a81db0d1226fc32a404b927a24543f486a504a6258c15189690dca25bc02585fd16550a8e35282858c1e1ada129c303032a0c641e080a7016a0b3c15f8cad062e07865ce81d983b60a320e4c6a503920e5435b86b911721f3445388ab0a2a114c28788b30dfa1b9445288bf193232b4659804b0bfa28920e4c6a513d607241ca86b70d72229c455860f0a2a143c4598bc70dd222fc3c380a9016e229c3e68cb5137d07261ca82a31149001e01b86a50626001c0e487e9122a24f44b483710dfa1b9c4b1896f0d1632344e086b908a6147428588490f6a2f1c5c38727050a223c0ec872d006a2e240c982c701fe090c04d8017018d07663a1825303b207841888378850b1fac49f848d0146054c0a6828502462bf446647b58d4a124e2fe86c8891b0bbc646893d0fd624fc48a87e917121cb436586c90af20a8414d8101046e00bc01c8a23125623342468345186e0f4a1b8c93d122a1fa43528901193232b465986b70d721cb42298371178e142c27989630dca25bc3458be486e3240435286b70bfa012c4b786e504ab27844b141c98d4a28dc4e086b90a461454229850f06e2072424986fd0dce1fc44a28919109a262412a8bc689271ff448f895110a6260c5e386e9134209563c380a3015202dc0a689bf02460c3c12a837e8393072405187b5092611bc37e89190c390dc635286130bfa0dc437e86e7009626221b8c983131a1ba465f89a106e21b223d7c76f05b1187630e84370f5d096612c897e8f6b124c373804b1971072664087b50dfa1ba44a889a10e2207223dacc81128a260c38886e70f42262434587b5196d28de15b8a988f0f1c443d087b50d16121436547358c9e1b2215bc6a519321adc35c851508a6143c39a8cad0f0e32cc3cd87d70dca28dc34586cb0f3e1f7415b4a379012249451247d78ffa247c512479b8fe22464512478788de25144a8804b0dca257239ac6a50bfa012c11a82590e6a1d1e2ca87568e6b1b942a6c59514c509662ca8784846b26344bf86e51325012e34586c8800f00dc3528259000e240435b8617111e25940fe89c70d4a1adc30786150d7224f448a87e90096144428e8bc712c61ba44b7868b190e1d1c3da872c80971a9435b8617111e25940fe860f0c2a183435c893d122a1fa44248cbf119a1a3c184854d009608d44b1819d0dd213cc5f2896e846b0c243478ca30a1608d451b818102010a160268345186e0a12394c18101be03fa11ac309146e2894160820d048107a61e987d7174106763c38526800f1a944f586b70d72185c30785230a2a143c00380a3015202dc0ce8a89197e0dc43cd8cc118ca1094644419d9292213c48d87f5178e05344df8123061e0dea003cb5f15121ca465f8c9b19021c343b98bc70e560c4c5af8cbf033a07a400380010062242c07e84a502ae1a1c57140078e6a1cc46408c3b000e26fa0f4ccbf037e330c456419d86e20b4c11a4007800e125c0f484a5033a0f8c1698b788e532ddc07d81010e52251463286e916b316445ba4729806232045e3870d0e521dcc1f184a50d0e19fc24b8a3716b2038a51bc035006228da661c7850dd200d4018877514461d5a5afcc81120e25244bf87110dd2264c0e4c68b0f6a0722142c321050a0f4a4f5c51f0897185435a419d86e208d40ce844b02ae2d7a1b8c68f13d61ba4468423598760b0464987b502ae03f411a833506e2234265fc345064632ee0fe8ca783ea294264fc46908da15fa64dc94511921ba43478c9112b932260518bc7137e1c6c3478c7984120cba632c94519221ba44ae4ad387b20f54250479b86121c6e19481fd1101112e48583e2884b2d443e8427b88d211bc335425986260a8c49e89150fd20b441db865d0d4a096450383c112ca21240c88c990d6e2e7430686170c2a183c388888f09e2164c13d42a385a21a9412c83c10322326435b86b90c2e1854307850f089609dc05b80f90482090c01181c10b1e1c6c0f4427798763204512426791161f244438a24812b252448d87f5144900de151800310c200dc407887b04ce218c379809484cf21ec04a86f118f1025655e8876806f21b4407887b006e1bcc3788424806f203c43d88650f8a21dc13b88630dba1bd443e88710d16323401b80a3017202cc05480b710ba0254654885b04ce217a01bc863006e0e5442e403795a61e6c0c9803702011e6e23f868b191a321c3e28c650f36217c2a88aed01ee11ac2064c658d16321c3e2886908fe1aac4328b8b0b06144c5d18b458c861b22569c8670d161aac3cd885f0aa22bb436580d910de2d1443a479b868a0c8c569875284ef21dc40787c5072a217463280a3016602a405b8835012a054c194885b0096075c166879b078209dc0c8825304aa1eb2632c3b710ee21ec3e288690d2e3194361868b0d56) (ReplayFast.packedGroup 6 0x37fe31186c10c66232a6fec1fd13f537be6f7832884eb0c0c1bf831704ea1ada6fdc1e50f2537e62f482489bef04bc0a74df58a2a12a26f9c3ff097d37c61ad83249bdf234c0fa87749bdb064c01a80fe9bd704bc1c44de9821a1cec0714a0d897e335c0148263141a0e3a6f3c34b1bcb36ac59d4de38be22a726f0c1e303b6274222ac4550335377e58e8b549af702441244d5b8d261e22566c46915990c463498310841732041054ce5801a33923ccc00d0f31352e2f08d5a9a230b546884c979902325a188cc9106212b962368ae4841711b4105414588de0512671c1cf19c5351600f8d4497ab11b45ea4d0d88de3432673c0231a9526d634a89b497471a4c67349d38b9a274a540c46d17450fa654083e88faf25443eb4003845e000a3ccc3530f311eb63e287ac951736ac5454d5b86aa35ea5d2c00d17491c963188d5a8c4b1894392446b86aa34c2154c35505510096012846a9bbb033c3b8442d81921df202bc42d00ad376e446844492af255c2224675805619d2200c02d08010ffe01683fe8e4b07cc3924dd9832e163a6ebc5c105a208f26a2c03500623512357c6af0d11375600880c492bf257c222439387260e340e6826a9ba72db452f4dd1843a297a66ec59f09592ed620184c919ba2ed42564cdd899203ac66e84ac9b9f00a401684be9b9b1fbc5d2876c9b97088c07743fd805a0ff26e4c7fb174a313a6e3c3910675371611083a3067534066a984c90bda17841ff8cd71a0203aa6e1c591116937061f884b49b7f10f41f84dbd9b56003a6ddc1ed189d35ee6bd869c9b7312040cb85849b6f12042074db582e6130a6d9c69f0d8d36c6549833e9b5f29e43c14dad8a5e1412515ca2b096536ae014802b067d0bf628e86bc8127091c04982fc9b5308841d6833a9b4f0cec549c02b1525369630b8b2a9b471a446d0c6510d91298653083229b3f29e43c24d7d9afa0cea6cec1ed0ed9366e1918d9983da29426cbc3231b2b07b43ba4d799af20cea6c9c6eb130536460f687849b1f267c36b89a09b1b240c16688909b17242416688969b13241c16688949b0f241c37c898c9b0b28ec37c8a629b07009c015824c9b0307b43c14d7f8d26322c5ce4d7d843a1db2683cd070d3935e610e87829a0f13943824297832e0de40e1829713a900ce05a8033020130ce114833e8ceb16cc1ff4093848e024c12542a984460aa433a833a943b02fc05888228ceb178434e8a1d056a0e6611185e1073235e433a824c943b088c2f08d0718660ff42758a1c8da31a7c5e542a98bc21a746bd82231af20934154867504460e662cb833b0da20e626bdc223096e341a6bcc027167535de0148b3a908f211c2224d758d161b2a500c957140116e62f183fb0b7135ce007876d0e7200a42614d718e9a003a6b7c50d0aae16026b6c205048935ae23f857e868303941a04d6981d2132c25f4d678a3a02c45f94d2d8a2234b26b2c50d0aae15fa6b1c51717a135861a980e5023d357e38e858e9abb02ac18c4d59835e3562472c8e51365356e1758b649ab3068403b4d57898e12e26aac07f010219ca096c12d0a09354e264869c9aa313242584d4f8d42184c35b47a385aa18543d14d4d8cfa346a6a5c20d0412275268dc3191a361ae26a4c53b1355351e28a85809a8b33145ce4d43899233e26a0c4ff087d34fe05480b70519286e0678a1a9a7b33141994d3b8892289269cc2111a6f1a4c2484d238602348c1dd4d358a161af25bfc36916fd34ce2f6869c9a63178434e4d2f8a1634b635186b89a571464694c6150d79349e35c86b708a6142c5c34d258d260c04691c32f04620c5a690c57917c9347e0cb8a249a3b174c34e4cf5859e33d268dc0a314b9346618e8317016a1e4a68bcb9d0b1e0a343c980a70631345628a856e9a2717dc54e4d0f8c1e343a688c2c30f462894687c6a10d6d3436325864314490f1618e83c50631342e05c8bb08b7f11fc2df8b0c9a1306244f74d078bc216e253bc4d314ed34162ec869c9a0712f4369833c9a0310ec27f8ccc99ff03341934cfd88fe160a67cc4bf19f212e267dc6390d8115ee2bd867099f305c40764acd8cca2b3435386c899e31a9c6784cf785860f0267ac197078533ce3238b050d9a1a9c5d14cf18d522892677c53109612b362418acc95670f6c5594ced88fe17343384ceb8c4e1112674c1f50645339e108833299cb0d1c5d24ce383a61a74123824b09be024c0244ce1831203ea66fc34b064928ae51584b099bb10ec1f84bc983f62f2266dc4b50b4a1b0266cc1830779035e08f811d0352035a66bc4c9097133561b08aa685ef0aac17b4cd396321e0a17bc1d104d50b8e17b82e283c3078c0f049f18b5a16ac10789f107ed33461078a24999f032c2584ccd87e212b2665c031015e0402664c6850d91331e1a4833e998b0c2c186828c998703341944cbf87d612ca65cc1fd17ed32de1bc837b0bfe049c3958bc6996b17ac2728c0a99471bec4c04c9b86960c9a644c2d1140d31965fb81f114c50ade1848b54800f001c2e282b70bcd2eee2918c00856f001c2e28bd9006e001c15b85c50b96311c37e892918112d8e02a8152856f001c2e282b7155d1e6e4a2879a856f00dc00385cb0b8a2d8c15b8bf496c70adc4834b5f8b222b8e2ca8c4e85db0bb44f94a8982ae057c2c0415582aa0ef251bc5ff06f1)) (q (ReplayFast.packedGroup 6 0x243c68589009b97372c4388e5390f634544364dcb8d0235c438489629ae303c418986811ae227947034d718e1225b2071c69b13661b8c36b80e306d6243a6a6c2dd0ea5038e4d980e30dae21ec65fc69b06d5038e4d986e101c609621b5c6811a99038e4d986e301e20c4c1b586df01c627944c640e3865626cc36f869b0dae19f43408319062e028c05a80a703b632fc07183b905a225dc6a885070d71038e0ca88051246267c49c857300721cec07f8e3102be038a651c0eb194624422cfc4cf0a7612b42cf899292bf164c4af4d598a7626aa4d9c0eb17811f9e3f389b294fb1f9c53e46318fce18c24f1c7e713c507263f381c880a31f9c02842dd8fce0b726a5c7e71ab10b8e3f382e283d31f9c0f44ba18fce2e823ccc7e70f3111163f384448f2f1f9c3cb4c378fce30da389c7e70e250ebe3f383ae95e71f9c579413f8fce04fa545c7e715152b0e3f38ac296231f9c5884a8f8fce2a3a2b8c7e70ae101de3f3807683471f9c0d14d498fce0b740074ca3991226825dac0eb0dda1bac4c489e513412e0616183ba94671f9c16e8782826705240a985010265157e6348d70873302e45c040eb9ca6173434880eb0abe25d42648d4881d7157c07580f10732133c43783551b950e6651980b919462ed46a583991b0f279c1424d4b817219fc4b88bb112f528ce078855f19460d541118a091465328e5da855f01d619fc437887110f61324685886c97d30e541424bb58dde16444838a0d93c225fa1ccc3551a9637141cc4a09899203ba2afc55f0b9b1a4c3488c528abf1a4407585cd0abd24ae2f08d528b9b03ac2e685e10ba621ca2e6c0eb1c96315a2afc87513160d5469940eb8d1624ac075855f1b0e03ac348898b01d61a4c469822f01e2328c0758a090abe241c5f48e5b0806173436186fb06a2354c4bf8a0d08fe0a1417286c31769396e3498e5b118e0fec6a14e5b86a22dbc4984be981d625ca504ca0901d6396a506c4c917d20e442d98a0c81d71a4434580eb16b50f3e1e783cb0679380e05389be9357131c4d540eb8abe1a445fa8ca30d221b0c70186fb06a216444ba84c91aa62fe41ff8cd701d613fc66e4e038d221a4c65180f111aa233c37d88d11a861be41fa83fb11ae270c4634ca38d22394c5048e5d12ce328c70186ef1331397617c8a329cb71bbc4c84a098abe1a445e1452f8a5e2822701c5151c05301e3f382dd14bd08a61148a5e8abf1a2c2af892b8d222eca2afc9e10d22157c201892b12ea26041ff84cf097e00a44ed8691131524ae49586f70b22375a495c9e1180d157e4f086910abe25d44c089331256352617c89669257133c37b89951912262c6a488508abf39644f08c070d02157c37b89351912210c17c892b0a7635446bbc0a30631157e6bb855e9cb316444b94e578d222d6a701c67f1c05395606c80fe9ca71a443458bb29ca3015c44e862b133d393e3408316908f151c2988543108d39362f08369142d392e1aa869c9c93135c25c41c596961a1c0e284a50036345c723c2d519612f860cb8be08c8b120c3224e45869a0cea721c0a7016a26fa720c2e7012d38fe0228a2a9c7b145417a4e3b89ae34ca71cc1c113a938de05189e69c6b185429286bc87270e4c1c44e09959619cc1218bdf08fe120c38f803a9abf382418e421b9abe086a719c0c91c5538c60ca8cfc8b4703341b18a190b460c9a717c1cf03fd252e326861c8fcf1f9c4ed894a9c5b0d241934e2b86920c92714c4c50971389e15c83ba9c4b065c3964e2384220cb2710c0cf1951387e0e9822c9af70b2c5124ce38e220af41658b9c91ff0d54123488d86ba0c8a3d8c30d01ba0cca22cc3090f6111061028dc688730d6453c40739c3e01cc21c86ef11fd10e6377845901ab15243608633120d01ce70f859900e6388203ac535141101ce03986c10a9216544a5845880e7035403a80730d860edc21c83b3163226a444644398cba10e4220807519c618d44a54ce3843a0d54049863c81ab035422cc59b1c45035616e86c31c3a152437686c10c66119422e845903a6073c0ea8387071a04ac13180d5095a1a6c34c84e319c503561db80d507fe36244bf8973077212e4214c4d71051035600685f7085203540a981bd0e2635ea711c445025e07541c64e219c3e1b5c2ca89929c3f16544c8409383de17b404943fd89ca133c1fe4e1d86c229e2633c87d10ea319c43b4e1b92ca02e44144e0792d222e44168d151305375e4f4898c99d71b844bf4c6b8422375a19ac685065d0cb619a868106592fa61a88dc696af356c575cbf10d952b161ab8b5685bf2b4c056828c83e731ac1e04051839e381c130805103e60a44318899085bb2c64028826119d62b140068e0704c201440f982b905ba0b7c70d4ac580a200345f482e9054e2b145754e1b931a386c1dd88629c3727a44834e199172265431bcd3911ad07ce0f986370521188645c82d110b90b7e1308387071a05ac028800d1c0e0b7c31045cd8cba17344394ceb839e0a22028ce0700a12b160b580768c6318e4675405180a22b12310c28f0c62188270bc1f113f5385645c8b05116d17364c685cd1261384e33e86b69c23244437089049c1f237437088d09c1b26944c286e51339382e4c98a1f8dbe263221ec43d143d382605d87929c0f04bc5754e0589be26aa701c0b90945380616982c11501) (ReplayFast.packedGroup 6 0x7663408319062e005c05681d89c63305c2e989729c270104709429783060a5a714c04100ed384e0d48120982f12e436b85911af20d5c50b897f132219f404c8964897312e460b8bd397a61a4434988d4982f31043498c169c2325f434988ce9c1f20cc34988149be70aa45c74dd38bc217dc1ff47b58bfa1ed26e5c5070a3a12c40658854897312e44c78e57134916ce56285b31705363e1ff8b829ae335c46a94bf981c630fa25ccbf90972262c348899289732fe425c8d791ab22fe44b94d7981c620a26acc4d701d21a746ac84be9ae335a46acc5b31589342e5f18b1097f312e407185910b3e2e3c5dac4d701d22fe46f94b8f92fa1a444ba459f90661a4441544b981c60d5c41983858d222aba129c0510ef903ae31c85490d81038e2cf8bb50d1a262c2cf8bb50d1a094c07580e3070a2b8c2b380f106261a0425c870912cd12e626284b907fe2d661f58b8e93671a3c60b42478572091a4cdc17f1a2d167e72e8e5904a613144cd438596ea2692129c25313662d64346868f070a167c46a839d069a2db46274d078a6a15244654d0180a2297a54dc0d9153533ae29a854912ad2d6607189b3070a167c12989970d2a23641a6839d1ba52b8e4bc868d12e9167e2cf868f070a26cc60b825304460e7472249d395c6262a1f6c59307d9237646e898c92570e9c1a148dd8b9224c22ffc5ff06fd19fe110807684a7094c071867e85f313141f684ac84a7094c46e86e911ba094c73f86e916b2038c07586e91349094e17c825287f3173c4984253976a0fe4129896487f30fe45da868d13160fe432dc5990eb50fe65da868d0aa626cc5da868d11ba0fe42c886e713290fb61f6844487f32ed432d868d0b2225d41fc892b1265196e4d9865b13221b7446e465b93662ed446e868d0dba250a1fcc0390b9e1a3433e847f13a6270c20783f907b61dec32d8ceb014602d425a83e50a0e114435a4ceb97122ddc0c08024976b038c4c780e318b9237646e868d157623743468bc30d021c245da4c0391a6290c4404bb5870a26cc4f48bb50dca300a651c59107fd300e4bb8969098a0daa5dac9e9070a26cc5cbc6db0dca267a5c7cd591cc52c6e2b384c293cb159c714438593ca1a3460489e513c20e1254ec70912c9282616e8dbc93cb038c48689e11309266e2cc8dcf001d24ae263836a91bb038c4c780e301e20c4c1ba8591132e1a5446c8dab13b51a666bb84b28cff21e4439868d1571167e0718bac8773151c068424f8a8614c42c98956827b1a3473d40e38d021a5c12780eb01c6167c09e8ca31c1e1a5446e8e5f0dc21a742f08980849f24ac68a824f12ca24ac68a813d049e1644738424f8b3e038c09e8d1301e2093c1dc86990bc2234c1ff869519f225d21dcc24f01c6354c4b9424f81c6167c09e8d330992399a09ec92b0d62167c071867f0dc6093c72d86e301e2344c50483ff1206335c369813c849f1a5c07586811336328c495899b1a2a25944cd859f01e219fc4958d1501c61b7c37083131c0e258453b85ed1c26183430b888f03f2300c058884907720ae412789f30091266e4cd869906d624aa4cdc0f101c6167c6a98dcc8cff24ac2cf80e301d619fc4cd89110df6279454e8d0b12dd2a764058d131539266e0758681172e03ac2cf80e3133626842f98b1a933703ac2cf80e312560edc358865d0e0a136c6998992925703ac49582f91cf924ae2cf80e301d62e3c46e86d712f624ac73948dd91ba1a544cd892b12f92e3e07880eb01c6167c5c786d7141225ec68983ff19ae1b4c6bc4b8f9a262e3c2ba880b153b34044be4a0988d6088c50449e58df61b8c4c4459f8d2e03ac3408a9d13ca167c3708bb519471c245184bb581c62ed46a989708b3f279407180eb0d0221f44c486fb0dee328c42c859f172f1c244b7459f89b61a742cf897c93cb2a7468a8b970dc61b7c54e89e50d323a141b5890093cb2e5c37180e313ca24046a9890293cb2a745cb86df13ca038c5cb8a9d0d6215d436f8d711aa621ba4f2c0e30d6215d46b88d5313ca25da5cbca9d01d62e5c68a896e972f2e5c5dac69906d52e5e07580e31637354c4be4a9d953a03ac5c7857516361b5c37186df121e21ec49c8d8f032a00e4718855512f635c42648e5509792a7607180eb176a2a7424d8b8f0d622e5c37186df0dc2372c7084b97971e1ac44c486fb0dee2e5c6834b8f9cde2e3c4d34a9d8d2e03ac5188a9d0bd633ac73f4e6f8dae1b844c34bb58cfe3a0405c8bb11d02126c0758b1b0dae1b7c6c786e31cde243a58dc0eb10fa269c5da8b1a9d03038c7408e830d3217ac2f88e7f0dc6241c742c6b10aea0dac6b84e838d6215d407180eb153a25bc37186df1ae22402740c0eb1cfa2a742f58e7f0dae264273fc0eb132539f64b786d712d939867308e7b9cb225d273cc9810d2a234273bc2cd077139d60ef82c5048539ce4cc869511b539c6466869512cd39be32e85751ae139b64c5869511a539ae25f802913b539a673089749ccf39842c889749ccb2df40ca897e9cc703442594e618d2a233a72fc4c909b625c265fcc351886216a071c9b30dc2038c1aa8cbf11a21a546044cbf997e26cc36b86e313c2396a729c2dd0ee932fe65f89b30dae26444d986d701c60d5446d86951285038e4d986e10dbe1b8c36b80e31b96396a6b8cd711ca5396e075867f1c22))) (q (q (ReplayFast.packedGroup 6 0x13e02781d1868607441c3404f961e00341d180770b361a043f3812f02a6013c2224e8f89963a3c7494e5d93be20e472e88489d2b098c2614e938ece29646b1877094e714d40a6468d877a02b464c8cd90d1909c6265827114e622ba747c00f0eb61ecc7478a509d230d0c1c382ab04593a3e52185350a92164c3a64e8d877a063c730ce6110913a2e1dd83bd058a063c41b4e8993be1d9a5bfcb7f10f536f61a48dbc9d0f0d246f24e8586a6088c02285e31c4e0932741c84d1aba39f4740c3bd1cff05ec0c5858e9cfb37846af4d5d860e357273cc3bb01061152739c8931cde23aa738c8931cdf0b743c24e6d9c62223a734c8bf117a1b4441c4e678da220d2731cd631cc3012c42b4d5f9abe0c5a72fc7b3106d39766b18859106a21043e088451af220f272dcd21077938ee71d886c9c630b743b84a739cae29cc71d84cb11222d747184e5790da132c43740578cba015a71dc93d122a1fa447383030d560ef44e789e706f60eec0f185b69b971b0431787069af30c0c3558695877a273c4f383bb03c61a52539c89f16ba23da138c27114e62172138cd7910c2216c18186ab139e0de413883ba9af335e464c8e310d560ef44e787b3191a279c64886cb032e076c3e485791b9538c63d988829bb3065c2bc81e303b6372e16f8b9c852f0a5c6bcc1e301820c72621c43f09850a5e14b830311d90a5e18c831711da02b435583bd0fea252448d8297077531061ef84a0987b060c2c04c2780961e0a114c0e90452331a5fcc1f514bd2ed6025899096ff012c4364b75809621ea59ac3bd0776279c4e780ad01820a5a571ca33113926ce16e876c8e8330bc44d4695815a0a5a115c22b07460d0a346cde11bb11a063f3814c86a314cc2a28c1283b329e452f413d9162038e09e83510d1a07644c08b7501c620ac34b8ae30d1e309c46a41d986a21a5c09e8ae30d1a1a3c46a80e3105603a45ba81d906a21a3409e869715c6038c415868f11aa1a041a980e9150a313a340c3510d1a04f44c583510d1a04f4484868112ce1a544ca87411b9626623a0c13d06a21b645ba4695827a0d44346869512ce1a044c54695827a0d4434688750b960b4434b8ae30d1e2354071882b01d2253448e87f916ea0efc428869511de0e9c4958569040a08f40ef889705ba2c44035822c8d030d44346813d01c620ac34b8ae30996181e6e789da83b30e74303413d83b22fe472c80e9176a04f22ffc7391ad104f609e8c568b6f027414b413d827a07664d98350827b2fe409e85b7073a1d0472c413d987a0d44347859111a616442db813d0bfe1a046bc84cb062e310c4a487f5123625940ec8e3111da0e9c58c875a8bff17fc5fc83510d1e164446985b7166a396209ec13d06a117fe61e8b7f0bfe16444bf8dcb13212dfe2ff85910d020c6406080ad062e27b40ed89490fea246c1468e31017e213c358889511da01443ad45ff9cb216445fc83510d1e2dfc469897f0cfa25942ff8b37179626422ffc13513d2038c33e86810196373c18c8991062e27b435b86b91886078c0ed85070a1614644a487f512360314685861d013a17fc4764b7f9cb216445fc83510d1e234c5bf897e9863165c2224b7f81d21a045bf8b37031e0c640518965097a155425885070b012dfe574896496df01443b6421b8046086a50fc1a902311a5633e868102aa32645f081d9173916de1a8868b188104ce026813286d737841ee8b8686a3038c1a8882f06d616dc57189970d221a544d28a1f11b12b162b586d4943f0e743a0c0e90c0d16de1a88bac885303a425f85b7067d0f3e0da81a500ed0d461b580e30dc60d44214859f171e2f4c26b80e9097e00b41ff8607079e30dc020811e8ceb269c34889988853038c2c88675085225ca33ac36b1cb2164407186e306a21a745b78d790cea234c34989928ceb03a425f867515890d461b383511c1d0fb62658ae886d70dac1f688d90d2a2eca1b5c3ed01c60dac3a08e69143e0da426b8d331cd9287e40a869510551d061b58e590bc216445bf8d7881cf046c09080e7007e01da34cc3691c7512e60d4807686d70fb425c87411cc21a6450f83ff0dae39cc26b8c311cae135c1b54e579b9639c2618cc311cf1287e61e84b91c9e287a72ac6df0dc2260a50fc591143d393e4f48c569c8b019c0074dd1819628aa34cc4b907da1d0473084d71a061a647364dcb8cfa026234cc67d0dc21b5c73c8e730d3202647384d038b22196a3a0c0e3102a1a5455743ed81c60fb4417874106a625e40748dd1067d177617185dc976b088c1a9833e933b0d4c5da474187da2434071882f0972340c0748741133a268c071882f0cfa372c35c4e318cfa1a0464c8155173a0b3c1dd49578b36255a4cec98f10f21b6c4c286d9133a393c0ef889b05a218d41df88550d8233ae2c98cea8e831d044c24dcb8a2a25ac2658dca9a070fb44bc4bb59b560ebc09f4ac1843a2b022e9cd3312e50fb625c86e10972174c71883ed1af203a426b83571a050fb671883ed06ae2ed21f6c6d71c62038c413883101c619f41f684c91c890fb6071867d0d0239541ff83190146391466b84b30ad60fb272ac0e30cfa1a64722c09910451a6634083eb0d3138c636b897b12e2038c412867d1c8a138c7184e4592e219f41b58e318132258260bcd1d120d174e7188c170ba635e42d9c4d70b65) (ReplayFast.packedGroup 6 0x171463784bf07820fd40c1819715c2320434186a70b5e113c66848df8692044453a804b0222040c051804f143e237c3b682dd0559287e051878312fb0b74617889c91bf12fc39c82dd15c21a5634286830636128c65f86798a0e3972088c1110cf2044434a88df0d56013c57089028d2b04442d481d1069222940278695107e02fc28b84a312061a0c57046958fb616a402784150c5b363c481441986061a5220ac3a5074601dc1588a1e8223044415ac9730b2a1db20b9c593088904461a4804f01d204440b98839054f2fbc5084173809e0d240748111117621742e282a717060fd40b982b4854f013c2d48d8f069203a445d885d0b8a12fc1fa809311722d0415342b596ce0d0a153c11900821064158841514b208941a182a7056a19ec381862d0d7e18bc5b144178aae3292088c1111ac603a402784bf109e165439c4111809e044407481730b5203a40388e1f06850cde16281df0475044602785a91b1e0cdc08880e9082e098c21f84ff029905ce0b984bc866f013c07482e996820462082c595131d024e32385aa809f024c027810512f907ae0f5824505b60ba403b4109974e2842082c35301d22a143ab40939b620414027810901ca135c1a98e831afa00a419b824d054e0b8c03b82e912e6024c3b64e838bda25ca6d8c105009e0d4c54284d70ed936761108244820b04140278d9d01d225c26cec353150a1e1257bc0cd15ee241a567c1ed0ee12a1e368884884072584508884a820b041410146779b3a0c9a101c2030cee19e607489028cef080c0278353150a28ea101c703159e013c1a98a8701d204246d884ed040638a22dbc3030b6d080e2a38e5d0d821c1c31786790cee080a543cacf150e13546d8c4e112c116de18c8317002e0c0c355837b077a16dc1dd4d0393be2142543ca87166b277c59b4a87959e013c59a84ed06a6032c5438b41022d2a1e1a98027150d2cd61a984cb150a1dc225cc19f09712b3e7418a2d009e3a0c6d8802901ca340c26a897503e7245c3f68e9508da22c40f98b3511d107ce1a98acf12ee16f432381f31b1a1e643b64e9586a62b3c4bb8e938c8e1b32567c0450bea0b8c567876c9b6336c4027467f88ae19fc19c464d8d92368c3268a808d8b1b142d64e839d06013a748c8b71ac62142741c49b09da3a060748db186a636c2027c105009d39b6025890e9cd325fc0fa87849cc707d43b64e5b93ba22420b4c579077904161a483250646041466381cb1b79013e0278169121a395e26b890282d3013c0b4898509ae25c268fc84d0f6639c2606c8710dd626964f4898282d3013c0b488bb09ae22c24d0c04b117905a602781691342269426b897c94170cfc606833c93432684505898989ae2622505c96b099625e24d0ca0b134131c602589989417135c49d49a18096268a0b4c04f02d2269443e86eb13d226820b4c04f02d221e426b886e82d3013c0b48a0b13be21542718848941708b426b8d63109508b66b1885482d3013c1168169131325e4271896082d308b40278d03145a126c2768169050a25d457686eb12ed05a63d98168845b013c681822d050a1aac26a83ff01d22e9c365422d89ae282c26b8c0682d3126c27683571b56224416e8af9162208b419f810517c614d42a484450b2625ca027c04f02d22444482890f009624041b5c4cb120505a60278d0306d622cc4c48981128a24643f88871130e1a7c6d18e8302d2262242cc3bb077a0b3c22a436b809e0dac73488591cc631c42658e2898e32124368896c86d7013c1b588bf116222f4265804b115d0dae027836b10fa21ec0258e5686d70dac4be804f06d6269e4bd8e5b1801252e34f8db318e2252a4b7c7b3112d24ee025897a86d7013c265836b12de25b449e87e9122a300471d8c9919b214642858e6d1013353c68f89dc86d713540278e81101224944ae89a71276026428a8bf30d0a1a843518c21015a0dac18b4e81809e012c402804f009625644918e81146623d459ac6ab06062cd2740c04b160d013e02788a51d02240c41f89050996358c4804e81809e340c34b8903120e3a044428e8f94863a2e29a85490b26312a740c4d501d2218c4528b5d11be2c3c72e8e810a6a10fa740c3ff0985397636086290e0d013e72e804f01d238a45e0804f01d221bc02780e9055a3a0402780e90d2e3762740cd03136636d2027c04f1cbb22cc4a289190fe221c472e884d1cf3357473e8c991d0139764c488b302d321c43f8894501e204d44af88eb1cde05a4449495f8d560c0c1de8c9902aa39e20b4c7b310e1013e027816910b3277c42c468d93ce1a344e74169809e264c72e81690a6a15244af4e5d8f6621f20e8c1d11d2109c64ef8834809f09c40278e2993be212a340c8b11096358c4b04271809e1a5c13886810a8e372a6ecc5470d821c1c31782ac84e3013c138886f1a0636d645887ed128225844ba88e90d56273c64683bd13ce1b2c6d18dd884e3013c13882dd0d030ab4437427184e21d4a158c0271c510ab63d9889084e3013c4d981138f662942027c04f067e340c19e82b11c3d013e089810f1a0613541ff84cb04e221744368d63106a013c3a982719a0613541ff84cb1d1e09c472e8e8b04c23a541c642719d1e044c0878d0309aa0ffc027c04f04e20ab40e98342855b073c1568db507610ab615682a70516181426182630d01)) (q (ReplayFast.packedGroup 6 0x1a7206bc04f0116035c1a9868d0ba507ce1a980e9150a17fa06bc04f01161a344b880d701163a0448140d78116035c1a98de481af022c1a98dab01ae07cc1f789df109d07ce02783ff170638a206bc08b06a636ac02780d707de263c45a898b12921fd448d868d0b6e23b46e28b0f00ee384c06581f312c91a361a980e9170618b6542873887df0d4c02285ef1582003a06bc04f07fe2e0c06b897285c707e42f4872507de050a06bc04f01161c1c1ff8b8301ae22c44a087ed122e16dc47440d78bd20d4c6e28dab161e01dc1718a9e8117035c316808b06ae013c34e87050bca25fa316c0d7120a3034045433d8a62150c0b940d78116035c0e8cdbd039e2fda06bc08b009e0d5c06b8c1706ae013c34e89b70c59035e045835701ae285c0e887050bb217946f1833c8853032c131433d87fe35a44b941d18116074419e886e83a3022c19e81d0882b0b441df42e985d2214219ec35706790ab6682870481af013c04583570d3a022c06b87050bca08965da896481af022c02780d718ae21bc1ab869d17062afc1ff40d7809e022c06b83571bc9035e06b81d18dd6040e4f4897681af0d5c37580d701220a1405186ab13ce3852045c08b02063022045c08b02062f0a045c08b02062aea045c08b0206013c0e880c90692340c214822483a3022c15681d113be1a3447780cb11bd07464ef84150196215c600816903a110564ef8e61082a2684457441591c61fa448a893d12da1dc45958c0105ba326466c84530a161052471c0a3009625f4613441998e2259a156c2ad1242022c05188b113ce106447187d511c2032c73c8b36855b248404582ad019638a2156c92102060ab472c8e9112cd0ab6358876d00a20ab24a5cc4f05ba25ba490c103009e03a425f8739101316642ca898a852f202445b41198a0e397445a408b809e04640458349012221ba045c11910de046442e87c510ca21a42db8861009e022c13841199c56277c08c88ef052e269c08c82971162013c574841991be1fb448b88e90d56324420c42978232013c07482970d1a237c25e855512422f9445e492194ba327c60088f5124620142db468d809623d44ac8923100a1a3445e4297809e2ba414b48ef907220f442087c1108a16da14bc119052e237e71d88ae852f0464074804f052e228c3558ae0852f046408188090b220a5a404c7f9123a253434688ee882b2024447411993be0462174c7f9123a253473c42b1912e0b7462741198206046459c426394ba3002115c49b0b2e0ba425841198206013c73d808b961e03a420a84bf045600b403b81a90232022c0a482630979040e0788103128a24643f88871120a0ac447588df11660d243a0c7850f662ad444942b1809e040c48282b110e21d044598349019a248249dce5d12fd24862d480d712e10ac6158897091bf39e44af47418fe224644a28e791a3d0ac643887f1123225142d480f101d202441a488b31cf221344af841511d504466ae8e7c8207044448181030679059e5fc898e822304440b380cb1669059e08885a9009e0ac40b389a6867b03a419f8dab15590ac6027811105622b1c13842b18206013c04881111bb238a2088c11102060cf415885a90e810cf602780e9097e03a439c81d3067d044602785a90206035c08882b190de38cc112c84b0eda063c55a8e5a8223013c2d4810301ae0444458886f014638a43b682dd185e224206bc0e9097e36ac505833f067a0ffc11281cb074a01dc158832301ad04460818111009e02444b08091127520de49d89608223040c0888325009e024445841118206044418985a9009e02443a0cdb510dd1a5602887708223013c081809112f20244437809106261ac42e28681168204840178b6f1cea2242048c0e9023a046c0488a8a82072a64081811112d61d0406586948e8325ac2d4804f02ce25e2088c103069204443a08837115e032c423c9df107120de0518d868e83040c1a485a9009e1d04457816711611d0608881030e8220da0b3c0e902cd20de0278e3b134e03a42d481668e830444081804f1c76104e5748b3482cf12fc1ff84bd096212cc27f8413087e059c08c41118692044453d44fd8b2a22d2088ca570206171408880a309fa326466c89df06320c7442087c1108a0c1418381e3051a33d45ce44fd81e204d406589150ee20b7427e888e8223040c08880e91c5204d42e280f1122e13f44d9889089fb0b140ef89ed04860c741828307003e37520e8cbe5077a063c42b41118222013c2e2874103a238a2174c847109107462d484fd15f207441d284bf07fe0ac417444fd93be20da088c103022216a402784fd082a26ca27ec5c50e8213f44484741858a077c4ee8741048513f63d984fc8e8305dc63f44fd913a222c443869f18021adc229850b17de252a20acd8f097e074401684148223013c5748e3109f9040e54c834902062554490880110f222ec08882a79af20a12088c349020622ec43c8111054e1a564ef8854854f028c52f82dd0e81040e08881030692013c153869511461aac3658bef11611a56051849b0b52012c4f388f510c236d44f387b311062b8434184a30a0e30e2153c3490222028c153885d0096358c43d88350ea60b7434a86cb02d22ea2153c3490222040c24d804f11be287c41c82a70d01287e1a488ab0f9a040c051804f14b20b7443f82c51162) (q (ReplayFast.packedGroup 6 0x197438248fd82fa23bc6918001021e377c5f288bd13320d8c15648fb8bca1a742c88363116d23be477800102fa02f43758769165222e2477cd2302f9238e44c88df85ba298a463cbff1ab51dbe43f82a785ba29620c6c2dd0eb505f6000804f119a20ec02780bd1142232446287d1054e1ecc51640bd8192121a000c10f0002218c3b78901026a243402788c30fb223e447e817d0aaa240c0c68909098202f20c6c2110b8a388c06c8a8d0b5d05f628b86cb163a16042bf86830d4e1aa4197818d02fa12841068d3a8edf00043b788628f1f141c28a8b348edf241c41f804f11862a7c45280c911dd1a062ad863f0cf70a6414d865b99920cba31fc08700ca2b343b782d6883318d43a9822583e22b22000c9df166e000411289730192398c19443ef90861b3423784188003089400083ef10e515860cb82cb07810fbe06483ee88331b2c58e86cd0d061a9c354832f1cba0a84283857f0b0212842248203178d00060008225131e032453a4001883203c4000863e852f1aac575855080031064112810f052e196c00044c187f61584260465b81e2248433d898a8ac3036432d400192620fe406480f10652075c000891b0ab6075c1fc85610ca3225455b875a8ac311b41628acb078208f42bc820d0c5d000642189211aea2c7436686a70d520cbc198846f0fd6082400085130e0e197448d8560852f03242c882968c5f210c6dc8001173a0cc4662868718810a5e0788921136d0896112886f0832238c112c29716fe10641128d231175089614b8419044a03c44908d2314cd0a5e14b88731cba152429a84ed8b2621aa14bc41909da263c20c810f01e22484328862f052e19ee1fd8b690cb70cc44a78b1c8ca303c431fc92117b118be20c84ed07f203c432d8b0e89db287c07889210f0203c44908591052f252c14b4419809e20ec20c804f019237ba20cc04f10be232446287d1114216dc3d9822d945a2302087c10f099625c408784cb1206237c087c419021e2414426822d12c630345dd8986845b043c4388ac701e2241402788d10fe2261448c8945125d043e20c810f10c6395c116448786c60c92116c97d017b24340278901107e145c46188fb017a121c0c6890711fa23e43ec804f1186243447d85cf045a1b2c6ef8b1d0d9a15fc6b586a70d520cbc23d89b8890f240447d85cf017a145c2c085850902121c48340bd817a0f7c52544878fb223e447e822d97ea08445aa89b50d8a33143288d7e821f10641388419021e277c26b884a8407060c712410f88323a3420c820310aa08b40c783c1058a226c599810f1405080e20c804f0d0213b44a087ed12c2212c2018517031e231c5be89770782080c2c285db05720b3c15f82c50ab611e4448872d0c5e1e3c33d84870c7e1124422cc1f0d911a064ef868090870084011832c8d03135449680f10f82211442088430b9e1a3459c422d8d0225ac11688ba8d0324b4078868109aa348c45788a91b86173c4b78b0e925b013c466883b031e358c45088d313ba24b40878ce90ee924b6027871a8833106426589710832132c481841911bf132c027886f12be138426584e301e225e449685cf11be39ea4afc4cb119d238e69188b08833106443888e315b622cc07889050fe2251409a895f0f6639ca20cc41909ae21bc20c88e3009e2d8c26b8adb17852f5632d898a978722c45788e7a96c7135c4674419883221b45b18b7496cf353442d4b6391c62b6c20c8b6309aa21ba5b1c04f10be21743c4849101e221cc433886d10c61f144348e5d0a0e164443a8213042a000259ace5d121d2b867458e5c8833238c56d8418926f297444a4419809e10644618a9f1149106620c89370cb52ab62b98733018524de2c88419809e106420184d5118f231c4ba4419809e03c455689370832237c4b34419883224de61689970b8e24da20cc04f155a03c45878ae111be1062587c8df13152b86078896e943f33ac72e496f91be1fe44a688b7126625bc3c48491148608341048507000336e45448b9d0b1e287c38c800101c12ab6466804b11b6234c72e85931a0d238e02788e3155a0d8c45988d110e22bc46044aad81e2238c02788d1155a2b1e26a897094e704bc5394abf810a1152556c94512321fc44388905130a24be49785cf18121a361088b551bbe388c4da830b061a057c32880e10e6e1cec346828c91c71a6c4714a9f95e22f0a545cbd508112a160a986c108ca015253acbf9065128b6729888091c7238c027836d0b22043c1948a2d14bb07c43ad4a2d8b3207fa50fcad3051a331424b83310136128a4dcc20d0ac1238e027836d021e238c43a890913160eec1628b93112d26de19489b383ea313a471c04f11c6231c47d897d89aa240a463c0f1118e135451688cf10de24862e288de918f231c4338937185a237a471c04f06da043c490804f01e225f44718872934f012c46d497d809e0db407883ef0b8e0eec46f82c50e35248648388ef98220ca2471c5c711a6237e1088b551c4626d42d7830d163a0084237865107ae156c07087370e763314346c10d059e08da1f7c32903c307d43a9411d802e070406240d799320782027c04f1781022e0458045019a0c9c0fd8a2a809f035c743804e8117033408e8327005226e2027c8df009e022c1a98dab0d1a0fbc4b948df809e0ffc5c182b48e4b34cc45a45ff9ba6) (ReplayFast.packedGroup 6 0x387439c8add0ece28442aa8e490ed9017e4ef89210002016402f80c506d21c92062c0c5000201641b485d2818b000402c892106d21a746e984bf01b21e2202fc4d7116203c402f84d71096135c06288910dd626a44bb40c58d622dba02cc001124201644808417127a24543f486b101e222bc18085b711ce356c4ef88490d2a223c09d809b063101660008059018a290453088a4818b01646b1883f15c2241a02cc92100b2000418980f1022a031428b835f14f22b743b340c5908619e412389df0189045656e862e80bf13e414240599242017c00081151162016408c85170cee20e208cc11911690cd61238679065e03140c78d6f0782175c2c241198cf209bc45588a70f9a08bc32c83ef1072155c0c783c10c7e161436485d70669016608c887f0ac2277c3e680f10cf2031418680591169031619785a70661016602c887f1156229c3e6800101e217bc1f78555098204ec19880c50d0a1a1c70a8ab3094113e635583011ab60dec64686cb014213e453246798ab630f231fc3c10b0a0a6c31f45d7853218fa09dc3bb19b20b2c15e813b01c10456490800101e2175c08a4247832e0f040438584822b248400080f1022a01143c78246822b0454123c2471129045633c846d10862b4c3a087c880bf000402f8115115e105e1af8a790ee1045654c811500022414490846d10860454137805f000208bc45387231072063c28b8a110782105c34085848e47017c08a86778cb222d2028c6b100a2296232cc6350d8214d42a485931825045602f8001022a22c4714835f019219da08ac92100be135402cc00100b20454423835f14f23a22317c35f0d0e29e419280a30946145c3b3411595ba22d202cc00100b2211c1af8a3480b303c409a81150cf211b44218ad3151218bc2d3832f0d0e0c2c18684a10946006402c462f832e36e41e082cb1111169e23685a709461a0c41b86c90e760a8408645a788da026c07087370e76196408680c305420064422411588da000419683310d0a1a1c1858b1d0d92156c15080f11cba141c569862f094622a40518af4818b07ec0f78a5880bf1ac4062805f12021fa448a893d0b6e239c4ef86951091017e06289210e460c04000831703ae04544834059937e15cc146873b01c2017c02c8a891afe1a9c5f541158c6a3a3c41f80bf14960f6c08a85a68f1f17bc4a047239242031400080f10bad11b6237846d0d99175e69b8d5b04de0c0411789cd03820c6466c80c1015a03840f387230e7504562f48706818b248418080f1022a24043f48915111e0c646ad89df139a026c0ee81e5018904564908001110a04541808789120e1f6447c80f106320c5c06080ad03ba15cc39d80e10f1e2a2208ac0f1022a091e18083bd0632060c06080ad1086356c4e680e103ba1cdc48d828c822b03c408a894b129e175c123494b8bd20454123c9cd03ae34dc1dd8205048d0456078811512be252c4a085d78bae26a44ca495f9296253e18083bd0632060c0cb80ad1086356c69b89a901c208544a8813a929717a44a0c9cd03ae34dc1dd82051395221649080f1112213543e4c8951112221444587c9110e34dc6ad83ef1cba156c28385e51b72038439d810d042a2d0a497c3691a652486027893e921b2284482c35f154d231e1af8d968e8333641dd83bd057a0b2c2c78b9d0e82144c2bc8cf10d951d065d480c105be1a363c981dd062d0006000890510e2013c34688c711660d8c3a048c7920a21c469188d08e37224c55b87848d1b00044bf800101e2251448c87f1009e23444388905130a154c1c6c5c50d19093e6a884b307d60ffc66b84bf02e23502087c3eb120d00060008a98817b346c4874001871a093c43d8e67071a093c05e800110de21ec34f804f10be043c38d8b5710b90e3605e8001071a231c4ef82711071231e05e838d0002231c45883631735231e0878001017a093c1c6871b117a032c62a8d508e370d8c5e285a31ba10e36027824f071a104c46d86d110750e361c6804f0826233a381c9230d3e323a1c6c001019602f46a8824f009e104c1c644879b9e3522209cd2507750e362838c0111b505ae1c3816b07190ece6ed8623112909c6066848684c724346ef424f8002043c20940bd817a1c0a115c33117e22f9205ec001021e02f45748270817b000408780bd045622ec127898e80d701ac1d9424f819a093c258422b809e000405e810f04c603c449089df15d220e442880cd0455098e57488a11076234c066818f13ba1c6a05ec04f0002043c05e88c710be21ec4778262925b1a7c60081691ae923be05189c8918f348c0be486381962cda0bec8db0da210a441d40bd8002043c5748271009e00040878ae91a461f4446288c91cf220ea000c001017a1f6c0be88a506c628a20bec04f017a218c54f88c2817b277c0be886d16ea05f441a804f0002043c47780bd10be1554463886e91fb343467886c8817b02f442e48ef82fa23bc55d48fb8d9a1b2c3548d0c91df05f400086eb1d2621da41bc49701c117960568b2482fb277c0be416b82d604c2156cd1d11a505f6000810f02fa0ab441b8d23107224241b188530d3a1794427483791de20e41b186eb10a62ca441b48ef95e22ce241bc8511a3a213a156c8ef02fa000447e88370e0a043c691890d11f624b41b182ad131524b647d88b4921b15545ff8e229213)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb743be42cf854e20e202cc00100b2175a105ca3310ad03e601c85cf0485016602c862f07c2017c31783e100b2082c43888d101f2364a123c5490ba5082e5fb81cf0f0903e65948c0880b3091c5c2862f130a091c00087f1123225141f086b100b203e446882cf094a06440bf854b018a1b243658ae50542193c19786870415031634286830a620cbc22780c50d99152e05b80a901e60cc4196868506161b2415087a6894b23443f88919128a0f0415e82cb0a96028c3c2810101f606fc06f856515ca00546ba86830949152e6c88328859f0dcc734832281f303e411dc3471b3d03e64c287f1123225143588871058a0f040c8817f04760b3c07c8ae50a62368c60442cf90e226141218c0f12fd08ee36586cd0d061a9c354823b01f202260448bae847708ec12182a10b9617142a540598c5e091c00087f107c2224c02c88d10d0223ac35587430aa2116436486cb05422b9c1b981f7059e06440798ae4859f1fc419480a302022c9c57240598c5e0f84449868111d618cc438884d048e000435882cf078205dc02c8002859f1aac36588930c6621c43f882cf057e1c6c0518caf15c9210644087e99ca620ea33ccb67106919361a383248c670d1c553462f93c2091a1f0c25314f5091e000862f105a1bac3198001104e094c40980db81b6141c26040db848e20a405184a30d061b2c25486790f7a206c40f8591105619346d183dd01b60f842c28c97031e06fc216880c8c5f00044138253102618bc3f48517101a1f64420880e8fb31f643a048418002094c40988270c5e1fa428b880d0c6610b40e78bf70b3320545948599105520de594882a8fd3094c3178001104e204c31989e9101e0d843ec880d031e209453b8b8b10391f6670e842c8f9320545948a6c8c67000431988288e830d84192463384a60004409832903ea1df2317c65d0e0d17ce194881284a7094c54c45d38c661b02129c00104a617ca24ccd4f1af5105e3c98498866b077c30e425384a60cd420b85d30e8218bc4c3478f9a9e127a317c69f13061fc44a280b90f1e21c45a589c903ae23443e4889305d618bc4c083bd077606440bf8da313791f263f88919128a1cdc2b7850f0a3e353c5c3478f8f1e1fcc05c8c2f11260e545a589c9050a075c468897f0c560bc23c7cbbb10990bc658882f113e51d0612989e10ba700042e98826893f2fcc18c850f093d105e484825384a6258c00084168e4b125424b812684a7094c19a87251b251cde3848dfb16951c960008253104e1c8e2d3808b072a23aa045c1351352022a381c62704ca0a2a34ac5f71c951a06737884c8cef14d46fb425393c2094a32cc51308fa1612317c5e1044623fa129c62f0002094c40b865915de203232cca1d13cd094e000863f0002094c317c0010c5e0cd231fc9df101918be40886eb135220b22ffc6eb10590cd600083350be709544114335866a00042eb8827128a24643f8898701720c6434f856f0d0e143c28f831d16e22cac00d879309262e1a2ebc9e10ba7012c4184561802602e401a803903b6325a19ac001066a209c4b180b90ac22ea22d3ca5b07791586283893a8a631a0c353820a866b0cd44f085070002130672e8828866b000419a84171ac6317c5d4433580020cd420bc9e110450cd60008ba901720cd41b58c9f0b6e205c3a083ef84a620421ecc793062d094e358825287331aa42ab86ca86d70f641ea891516e2206a19ac0210fd20e643de417d99b205f2115c0c9064105f667183ba823b33646a78d7b0775046600b87890136046204fc09f0d1100060008bc082330eec1de849101060a6471c410f86021a2205ec33d135500060008258811739c4426405f9c3a1e1202cc5350a9211142c9897e809f02fc22a40018002016402f804f06be2bda027c05900be229402788c301160dac180890f0d3e02f2062c2a119e1022e02f8903009e017c46183011aee017c02c84cb0966043c02f8059099612c429885431896164c515405f80b2000408c805f011604740628a18823b25ec49689788117132c045405f80b2017c000811906d21c142f98a16822b03146a9405f80b2013c02f81151161017e08c805f117a24b445d405f80b2013c08c833502fa0c0402f822b1345017e02f81350239017e24d80f106020c644968703100a34dc02f8d5a866b132c45884cb022b126c0788115119d046608c805900020cd4045c35f0115046608c8a7a866b277c59b800100b20cd40658af4866b016408c84cb116105c62ff8a7719ae12fc6998171087e10ec2988ccc823304644908059009e2ba408ec301063234dc6ad842508da33644ef83bd0776273404d8841032e0a640e0801713a9046649080590936132c078811586022d4418c89171a6e356c4ef805f939a026c08e405980be258402f890100b2000408c896b06d2135c08a4119925a25b2062c5f30e09017e02c8001009e39b44ef89a7045e03c4421846d018a09bc02f89a106be07dc19080a307de2ec464085150d0e0cd202fc05f1d19031608c89a1018a012c1f7c857019204ee6c08320818b0d7c4d0405f80be012c06241198096248c40289590e822272062c923100a25642db88f480bf0b74613405980be0164062805f000201641b481159a662592062c4d712c1017e062805f000201641b48d33120d031602f8e5700b1017e02c800100be) (ReplayFast.packedGroup 6 0xb340bb852d062602fc202831d0632075c3428b050d9219942108af9094e24cc3fc83a5044601dc01f8244894f02fc18c83050d0e0c741de817b07760b0c16a82cd045e019473f875503ce004c29e801b094d14f648d898b11f63a142078930884310846c5452d845e269c43f8135194214f4296899b182524ee4d4893a936726a444d49a18ade05bc4d489a108da0eec1de894305a20b0c432885b1cfe269c31080bf11f60c644398687094f290c28384a6934f0d2443349a193d221e210bc9e9101e207c3de832b07760ef416682d5058605ec408858f042e18cc409499b84ca05aa4b1c963116925f6521875a87670ecc123889492c73094360495f815a253618383189287007c01187c505a2172c12042178e3a02fc18c8305042e3124557491794f21d6a480c53d122d23ee6af85f9063120ae2e08bb2889f1a0c227456581121b2c657882a838b02e40e283188a43331419842a39c8e01642ba81870166253c67b80df021a1e940ba86cb11f614845d740c59c8e01642ba80c502fe0a8a062c0c51055085632385bd160a16b43428683042a084c198856501be02dc227c44f19e105666ad83bd139224044e6404f80b215d432386c90d9a0eec1de868502b20b54161804f0631250636686a909091e7e34f86c900b215d41dd829b0f3d24ee44d879914bd24ce3de8b730fd904fe1a98457027d022635386a9011120ae36486cb0c962b92044c68301111fa613f86ca807b00f407f41f583ea2202380cbbd065115be361816f076e1c020fac7e9118105be02c86f700b21bb44a0893b128620ac0fa80b9128224ec0b789c918a105be0fa882b01e225040b78059127a1d4c499894d0ff224742b7899483eb25040b7893b03ea0d8453341f58b2207d445b495b81e217b41aa87530d3a3722415c05902de24ec4a08591105613a4497494180b21bdc02c86ed12c605bc49d85ed00b2256c05c895f099e392c4a0893b0fb231d24adc16f12fa0da44ad497d80b224ec0b785ed0d3a2294412496380b21bdc02c86ed12c525be576828492c716a40b7893b00b2257c2678d3306c222f434f8e1492bf25ec3ec89768d3b133c34e495b90621f64416493b80b21bb449d494f830e02cc07d493b80b21bdc49d898c9283272446b493b927605bc02c8991116a250407880b90fb2262c3a9894b9392234a4a0c69f02de016441484e906d234c4582898a8ea70d543a9493d89ca1a5206dc17f01b524ee4c6816f076e33546c483ba925b369444a416f80b21bb40b7492193d2226248bc52d088920de4168837102924561b1882882df05bc37b80589213056422a48e782fe256a0b7c16f11ce3112482c379038e0862481c8430fa1239e727816e859f0b3c43f416f82de239c43d416f82de21dc3ec88748bf3006c3c9416f82de27a43fe8951123e26542fc88b91a72235c1ab882d0e122d2c18281e3077a3264659899a8bf326544a887fd06c60d2c41688d70d3e01642ba8c99077a32cc0bf872d0f5213ec2428dde82df05bc2fc887b133e266459488da8bf31a7c2fc8877160a21d2480c1570231219e2f983228bf305bc2fc89e91c3117e64f488a9131909fe64c83bd02b221620facce9189d05be02c81f502de1f14432886910f621dc2fc885d10e609fc433856f8ade147c05c8b2307be127e687849e82df07d402c89e9120222e44c6827f126a2fa401c89510ffa247c73c8853017230bc44c82dd02dd124e59584930c39240663288ff8f662262454cce914c505be0b78a0a84ff139452a41f583ea22a442e887b10ee21d46d2885b15da0a1413f8d4d106922a60fa805913d220b43fe8951123e22e42748e7910a606b4454811b01d225da454c7fd123e254473c88530146298c617889905ba361a0fac1f510f617e64548b2a83eb17e464d884503ea27a453145f980b217e44228cb5126a27a443348459bae21ca2fcc8ff08060ffc34b89f7019217e4480899f0c8e2114366490192022eec42949018d2e1f642fc48ff901e21ec0648bbb1069239e4f4899e915321dc43986171972216a428c03f024117e602c85f910a22d6c452c4e91a6521465d984e908d6262a2fcc0590bf221445ad84e90dda34744cc48518bf201644c786ed1bce26622fcc5f910a22d6a448c55517c9214602c84e91a3a1a7c42889b31935214606489ff10a117e64c78059080613a460586f71bce17e2316c0e90c5a13445c1488f83da1d6a442c5f5147d211e41a80c903c20c9a170c4d105c108ae427889503ee08aa422c05909d21554170897a8b570f5c2d547d98d3e2c12216c69f0d72148c4068aff085a0c9a3a9c22308d6133c07743fd8bc211ac1fe857089f7143c35c41cd8ea607341c341e183f60782094c4fb092e04a22f9c5f30d0307dc6cc45f38d02216a24cc2bd09310f8614d89bc80bf017c43840db83222e7202cc25900b21b0c1db849b07c101664f0805903ae1b0c1db849b04a600042f983b70d8600043ec804b01b620c2216c42d0b2a20a23ecc9e10fb112a600d84a88fb30edc3618001108a0d8402588310dd620b41db86c3000227a4407463f8fb218fa422c05903ae0c8a3d3c8db068e21ea38dc0211bd11a060f887528c9f0c8c317c1fd14b9016636183b7093601622ebcaa71b35174e427818d831a22522a5c8e310a514c60fe81419726050414944a5850a)) (q (ReplayFast.packedGroup 6 0x1a2c027805913d203c424d8135030e02cc4a78c831902036423683c105460b340ac81cd160622020e6c3471809056642d886f03b2129a062c05100ea1a2c02780590aea27a435881cd08da391c0e88219068e05644218215123a03140518dbb06510856345884308da191c10a85bd0b55056632e8841135a235441d82cd0c8e056210cc32514f2028c627847301122c120e8c65d0d8621d441a85bd03a1085e30581d50b3907be1a38a79183107462a086c10cf218341668c66839b01d4345804f030e02cc6418c81039a11b415141cd809e02cc6408187190633dc1db81ef08da391c1e081cd11aa191c0e841ef809e02cc6408187190633dc4f4886910ea191c72381d1960a1b34657844e839b18cc1a3832303f6362203ac075039a07445d641d98b0e162425e4075839a07444cb896f00a207340e888d90d2601640ec88550a82265c36088550c8e1b342aa898f00ea28020ecc1cd03a223644cb89551002076416a82c30c8e1a4c02c8575009e2c1436686a9129e037c65541d9940e013a0e8c9e902de1a4c42f83611b2d07360e689e910f20d1c0ec41cd93d21974361816f06961a440e68bf703c2074443985e1044611ac25b857083a321d470e8c4e839b37cc43741598a822c02028c65d0ade038c028805b8d221da2028c0510cba17342b740518cba15bc34586911766197436183b713d2016c0288c5680b727a432e856f0d22013c36183b710ea262c4ad8704809f013c07186910d261a2c0ac805b1176228445b813d06ae356202dc159009e1a2c34986c300b62f4c70888d909ae0d8c156405b82b2013c345869100b607440acc385009d01ae4cb822911b1016e4bc8229132d01461fe8704809f19742b78059009e014459b89a900b601ac56e836f0a82056452181cd190e23b20e6c05906de15d4027846d10860eec1de82d5084611520acc46d1086221c0ac887e80d701642ba804f13d2014443086ab0f8a21a4484405b80a2205c5768aae80a30fbc02c816f0cba15bc02789e90bce198c0d6854100a216ec2de85c913522d9c29e8897112a22241d98247008a19dc52881ef043e0154047824880a319742b7866300b215041f781ad06de1b0c10b804f13d215d41db81cd00b60b5416180511a6e14f43c4806b02be1b34323842080d711b442180650e5a1d743d483b3080a29cc10c80a303822a52028c05115ba01aa02dc65d0ade01642ba804f06de198c23686b10782108c310805b0c96066c364866d0ce21d2439886a70d52113435d8bc70a522b4a310c65d00b215d4027856f06de210c2a08b0b0c41073642182cd07822c2c32d406b8a8206b442e80c900d607341944663809e2cda1f7c65d0ade013c40683ef0cba15bc027880d00b215043de836f02de179c2ba82cd07821b043068ab10cb719b43258621884624cc33945e790aa301c4d9453d85ba25f2028c83900a221fa211c157192a1a14198436f8cba15bc027821700b220ec2a089a9180501ae06486c102a60ca40a68287025601ac542404f86de0ef45c0828513d2013c421846d1cfe1c7457683090d56241422c404f86de085c40a88c10d561b241dd82d1059a198c42f8881009e243220cc64b041a196a0aec15d02b62c74198436f86de0eec05f804f0cc61b243428318809f02fc10b804f1392314a1b7c21707760ef415c82d1059a05ec1b782cd05860b5402c8419084614f4236857510861cb43d484050ed114f61af85d68847231c45044198cba15bc16682d10572217442d841910e51016323894116090dbe32e856f00b2204c407881103ee1c0c4808aaa842f197402c8575080a199421183bb05860ef40bb82170bce0d4c2b786210a8214f4355830306dd14f623680590aea0ef40bb87d50a7a2c7418c88e901461344626462188da1f04310883c884719942f3840500b215d41dd82cd058611b4211863311461f3431046658cba15bc2028799135205bc10b85e70eaa0d4c1db83bb0cca013c59c8a0907760d4c1db889704460cfc0748d8c809f11b43238b05009e1b3401186c48f33016432e856f042e10142f3822f1352269c43f88390f9e0b7458885410ff22f8a3aac6b110aa34044d945e78bce101402c8575077627a416188690f8a2184310c53d0f75179e32e8754880b188432e840507761e6405f831913ce1a1458285e68f330b3432e84230c66228c3558dc31c29108e4418aed0845188632e8217080a0eec32e82d1059a21844d38c7d0c41085e02c85750f32085c40b86ab103e1ef4484cc870d9614f61de83bb0106242210bc53d042d1e6632e856f080a1e6216fc0c105bd09d6352827493370d5c6b848fd88da23f22b0c01f0ac124ee0718b5681131a7c044410f81c6043a22bc0e31a4507a622b81e8926711a455f462d869218b2049c691012505c62648170800f08bc003422b86be08aa1fec6f707f91b1633e86c483d700340f548fb86ae2292415c53514851e2607187888923038c24847f98192296222fc45f07e11e6640689a907dd1d56202856f00b20eec16882cd106a216c2a084a7948621ca202c40502de0edc253853d127626a41dd86658b9216f41a985bb0572360c3328799001d199615c83531b162f6c444453d82de2ac441744a782de129c296c5cb1579129e4158878880b15bc10b89a106a604d402c849b076e11b41dd83bd0572) (ReplayFast.packedGroup 6 0x40e2948255067a0ac4142859109b61bdc1ff82e910ee2d744908c5507760ae408185631b9e003c31282f885d32bb44f4887485630cf429485910dee016c1588877132a24d401c85c7090e39d42a542b193520ba43ec82b085d31f6417488748a53095419e85290a56299c3ec83ee8a57136c1b08d328a53095419e85290dee164434f86c317a614ac43b87b710e914ae26d89e9132a235c13189768a530cf437b852910ba27a445c45298dee0d2c50a852913d223fa294c8771b4a216a235c0e304a50956235833d00b609540b7869113c2154a235c33d00b614a4235422981c605bc114446b81e211ac10cc6f70432013c0b78691188d14a6071816f096f1bdc4b487d90f01129e68c8de1014e0f12243c187177111ae23586f70bda113c45783610d3a2582235c5ed0d3e1b0c37b83550ea61a745c7816f12d22c144b3444f809e05bc34988d6882722bc09e816e867b264420980e302b21b0c1db869f12e6132412488d3067a21cc1aa846b022a1bdc4c583ff131a335c32385550d8d0cf602d833d141910b634f8c9088432db43c244139322056436183b7116a25cc209887306c2045437b898d19aa24b2209c15912e6016c506805b0992286c37b884f19122632202c4c9090d0e164f088b286af22cc426834b173505660ac82ad941a016a138c9e111a1056637b815883a30b746ee4159855a1a44623804f12c902f64b0804f12ed016e05e805b18b902f64c7805b82b21b0c1db80bd03a20e14497838500b6056405e835715720edc13880e30d86000437b89e917f90d5e0ac80bd00b609c407186c3076e00043768159017a016c13880e30d860edc000835710f627a437b899e85ff14ac29b859305fd0d5e0ac80bd00b60e1413886c3076e0744202835710be0924437435781c61b0c1db800106ae285c66e852b0a6e13b2202c159017a016c1c28271080a038c36183b7000227a437b8636880b1b0c1db81d106ae285c62a8cdc87fb077c11e42718d860edc138800110ba27a41f7c6f711710e160ac80bd116a038c36183b700020e143768990870b056405e805b116a038c36183b700020e1472686f713161f644c643b396da298a1c2c159017a22d407186c3076e00041b7c873067b1bdc6eb42718d221a4c09e88b71336228202dc3b70d86056405e81d100b6038c0b78271119a0cf4071816f082624bc436433d81c60ab60b7896484e3038c0b786c3076e00044b288fb0dee086662d886c80b7056402d88ae83a3135c274813d000102f60ac88130432203c0e8883110522094071816f104609c46a180bd19450a8e6e98cf884e31b0c1aa86ed02e220920e8c1d10432203c40988290bda392c40a882504931a7c49d42199026092441880e302de208c414833d10521bac41686ed104e29b4071816f10460b443238ced043109260e88813187e092441386d1101a038c0b78823105209c440e8e050a8a14cc0b942719052100c1ff8e6b1049092637b89f68433381440e41d19026038c0b781d110450566189805b02b208644178a2f131e25ac06687b31726226a10cc36310460d8c10c883106c2203c1a5877d0b3217fa10fc6310d8108661b18361101e08644138829043e1ecc5c98810843f0d8c06786d1101908661a5836306c2203c48a87c90dee20b20acc21f0626016c0ac821f04e20c4c02d821f04321b0c1db88cd0d260004124886d114a2592124c8cd0d860edc3498001045327a437b8968843f0864189805b104620bc1248229043e203a124c229101e136c31f882684532abc2d4883703a216a46f183ff19f2209210fcd33105108666d58a2883a31324412416788a632da0acc96b019a059c19340c59b4a263203ac7710b2a2592035c05b00d601d40ac80c5108e07ec19380c91679031603a868b00b20314439415982b22eec63a4159977621ec3458059018b18b44b9407580ea031450a8adb1cbd031603a80c50d3e285458340c580ea27fc63a407580ea031434f8adb10ad031603a868b00b215d464887f50fd101d603a869f132101d64ff899080d7016c418806b085a203a035c68b0d3e27fc40f87bd00b215d43f4405b818a1a44349805b117620bc035897880b703143498691009e1b0c02d8a69043201d4375815880b703143498691009e074440988b9114204f445b835700b50746062869303a208661b1834b1029074606286930d22013c361807502b207442ec86f71816086426b8e58843319f44188099104d07462cf8b8f09ae302c2f88d8e82b320b44bb899509ae16cc60540c582de318a03ace0f11b22f4c70888d700b7135c682405192f603a4418404f80b601445f4804e80b701d402888a30d562c143b4405180ea0144027815900b61a2c02c81d1014602e441c85410ede0b341e0817714e6258a02dc0c501c601d402d40c582b205bc2f3407580ea03140ac81d107760b340518681065103160ac80c500ea1a2c027805913d2014435880f1093620d42a0803703a205dc05183c106520b342f94159970a013a062c07502b203140e880a3064a0ca41a381fb1236240c062807502b2074402780b70d160ef4051846d01e608541988cc50d0a321406d4215864a0d1c6ca832883a3013c61d8c8103a1031672780c483b305fc3dc87ac83a3013c3458e4708da01642ba80510d6215920e6cdff11a50566062805100ea))) (q (q (ReplayFast.packedGroup 6 0x9bc31986f111ae237c0c58852806f011c3458059009e126c0cd803683f30a541ca86f111e100de35880f1170a0ef40bb80370a821bc4429419b808e1a2c02c804f02b21bc444c87b310ed0566023868b00b2013c37888df170a214a081c0470d161b2408186ca828707b41944103995e0f82039c16f009e1534129806b820605bc039814312b2248c402887b00d622f473c815880d720144918959008e16444cc838d00d6236a0acc143055a2274027816f1ca2201c039887b100a2564023868b0ade040c05e857510ae086413f87e911b62c74355806b11ea22f459f82f082872eec0cd81590d3e011c3458c011922050a0acc19b02b1050e28f850f0d3e011c345804f017a15d43f487dd092501ce023868b0ade040c0b780bd055a0b5c44e807302860ac445e41438bd207e40a183db164202fc171885680e70bac02282a500e6294c46d88bd040a34da16bc2ad045e056605e857502b10ac61af8a1482b31a7c0278bbb02b10ab60cd880713b605ba0cdc69f008e1a2c64880bd0aea1a7c023868b17763004287851f07760ef46a782cb057a32540cd84550e921f7438842a586a617a42738045110a2b0439c42638b361112081c103009e20b4129c6f10179040e40f87bd020620c2127c0c103ca0c72124c68d13a10566023868b02b101ce1af85f500e505be0b789648317011c23688430d160eec1de818b02f619ec4de42199086011c236868b19320ef4211885882df013c05e816f0de226320b7c7f51292040c4c841598d920eec1de829b0106325416b82a5033504f657188568207011c345879e81df141c6008990817b011c34586c3076e000402c882280d70c4c1a4806a80e70114554405b92ae297a023c05b008e317202dc98f008f040c02d80f10d86011c03984d3074202f434a80ef0dda350c1fd813d13560ee4127413d80b6278407786ed12fd03be0818073017a134c02d80ef135604f40ac824905fe136a0acc103008e01cc26980bd0d2a016c1d088bd02b2278417c4159808e01cc08184d3074222f434f869500b603c467c83fb0dee385209ec073017a040c26980ef07d612cc05189ab0a0e011c34a83a111b62fcc45040ef827a01cc077810309a609244c8413d8206011c03984d3074222d2077c103008e01cc269869511a502f602380730206134c1d083b7017a14a437684f2817b011c039810309a60e8405e83ef01c605bc4b684b702b102f602380730206134c1d080ee80e701cc2c880bd0dda0ab205ec0730b2202f2039c2530dd60864458897700b6094c3588103027a137c02384850a8e12c43b680a300e6361a10cc103043204f2129c05b05d2040c09e84df0802011c2fb80bd07d6107c2c58e0484530b7414240bd827a02f408184df0452264424388b48453040c10cc4df0742011a09ec6c3082602f602382a90206011c1aa8d130d862e3c0b780bd12f61bb409e8acf17ed02f63618b8f02de040c02383551a26016c0788ba5127a25c409e825319bd011e0818047017a0ab4269860681df016c1db84f302de038c1c240bd8206011c02d80f1017a03bc1b784d316b103be05e83ef01c605bc114886c817b040c02384d300b603c410c80bd0bbe0fec60582b0817b040c37b80470432098c26980bd01dd098e4d5859313c503be43989e9132a098c46b40bd82061bdc65a8844808f016c078810301de02f409e897309be17ac1f584f7008d02f605e859106dd02f605e810309ca016c07884010a0a0dba077ce59020603bc26f805b01e210044b985058bd60fac02340ef8d8603bc209ce1102de258205ec6f7017903be02d80f101dd094e6ee8a86827b1b0c1db813d04a6104a27bc5910801136e4f08986890f234c124897288bb322442b444f93d221ca1f7c8af009e0fba0b8c45d0d81040e0b8810318b905c6081898e822b11841f8410380b603c40818115089e121c37684c90d8605c2243c05b0a0a0ba2242cb851095113e0818485022a0d8451a811502061bac4b2804f02de113c34882a91329045627b84db0206121c295811510d9121e27b84db022a136c0818537090d14a6027852902dd14de08186eb00b6040c26d86ed154a013c227834b115114ae0278c7a89e722bc07184f28a53038c53442978d260a5a282c6ed020513de08186eb094f129c4bb44db8206136c02d44f38d86094c45744db8dd61bb44c68e6510e5129e4f4886e81df0d2c5fb8dab144e03ba243c48701c61a44533448782de1b0c1db8487115d05c60b8835519f229341ff44858d860edc24280e3090f1bb41294485915e013c5344227844e1412216cb2b1802114c27987b486af142c19ec61b0c262f1a081c10318ba040c4c7425583ae27ea087c45f0969040e081833d021e1644361867502de25b408ac4c90c0d043e4bd8103867a016c07882550206043c08a835685f3132446882491165045607886c3076e0d5408a8dcc821f040c12a833d00b603c417c810f06af0d5c174410f8c0e043a1abcca31a850be6081825500b61324174c9e112e1043e437859113c2043c5c28356821f2784071842d0d3e1fc448c8981077a368425388e682070cf42c8833d04aa136c08185ed1c9614a402d80f107fe0ac417480e30aea126c34f82f90f122f9406f80dd021e13dc24286030f410be626d85ed1c961bdc46b42e98fb225d2158c4db19f1) (ReplayFast.packedGroup 6 0x2b6404a40438776010c45088c50fa2232446b82c30389010e4218ad91156229c03188b8807b1b8426d40058086001401e86df13c22692021c005007a278402f403d8dc20016021832b000a00f426d89e9172d00f63d38daf10f500160218c6313c200dc0788005109a1fcc00389e913060eec3d982b9112608d4217862b17260a4c1458785009a051c13083af0079001e11d8870800b2cdc24d80f10dca016c06d89e90ffe001c06d89e9027623c46568c99000904ee06d89e90316238a06dc0db135204ec1a3886682771f14432886903b1001e1d383ad0346001c283846281b721dc1a38a7914c5016e02d84a680bb36ac1a387c680b733943b640438086036c02189e100b6017446287d11192234437281d911ad017635283090d1e33044218331065e1d0c1bd837900c20eec02786b701ba0a740e3843300b9016e02186a513c200dc42a88d912f2261470683090ace2d4c44d813b06f6048c6d6805a83b30eec656806282771a9435b860d131e07f47138b6481b720144ac89231346236c030c3090d1e0cc41978743077a0eec06e80f30532064406d872d0e7e1ab41bd81270e4a13d4251405d84e61d8a021c28500ba0184306804310ae0ef41dd8195130e2e5c1668ae28087010c13881ef03b227844c289190fe61a3c5798079077a0eec02786bd02761ada021c6e5008607dc41d40438dca09fc34783bd0776013c35e86b702fe064415c851f0d0a1a840448331065e03cc102829904ee1f5c13387e504f6172c2e48af30cf2249c2e9804314a504ee0bf851f0d0a1a845ee8a2480c30174030880710ae2bcc1de83bb032a0ae44c38253172d01860308b3703b207bc4f08919077a0eec0bf813a80c3018459b41f791ae26a451640618dca1b4c13f83bd0776013c0bf8191057202244718b8100b2343c168806104ce07dc2978b6505160994222427f8aea00dc2f38e0c84a70b34168889d0cf207dc4f9413b84a639c2044c04f059a066c6a782bd0fad017659b805d119e27841c388d10eea09840c5888080bb37ac1c3805d19a62c64132873d08e61d142228447077a0eec027817f032a34443c286e511bd017601b83bd077605fc0c881951086017444e88870112222c031c059009e344202ec037057a0b3409d805d172e261a02ec19b009e353c3cd805d00c5094e0cd804f0931086624185848417182415784668007141c00141f9892a128a0f7c37d128907663f881951905050668a87f112321fcc4a280b9093603c418c8bf30d0a0c0c28f852311d621345a58b210d6e075c00d860d0f1e127c44982f11c0d02564508d1511a101864a1886910ca018201ec893109a126c15c803d10e2001c4bf842f028100f61a38420800b00140c881770dca1a9424d80f1007a013c35c86b71a1e016404a85070c2e099c0038b9303de07e201ec49b0d72141c00381d910ed00161e186e50d4a03c400287ed1542013c35c86b70a0e147c306803d05aa2df4166860f012a099c0fe832306520d1c0fcc0a310d209da01ec04f0572126c4a8891f10a6126444c81d910ee001c298898c800b1b9435285670daa2a8435c86b70a0e147c641800512a22df40f78868800b1834195803701e207e416a806116fa199c33485d107ae001400483d50e3e1c6c204803c83f3013c15c85750ad2126c48f8853093222640ec8877000e068c11a82af03fa0a2a0ecc3470765018e6a7849919622892030c04f1a1e01645128d111961017601b895d086610c4215806300c2017423784690dca25440ec826716321d120ecc2cd0c2e19ba0c5c38704de159c0c586d48337147c0c3418b83aa0a020c3c61b0d7904ee48c89250dca247a081c04f0d721af46108ad30d42114438b4089913e224c372889880b3147c694404f8d4613ea01bc0470d1600dc0c583bb077a020c0bf804f0d3e300459581d90d92143c28f85fd053609dc05c87cd114e2892027c0470d160ef40bf81870776020c0278037031601642ba880511ea248c35586c90d960a6c0cd88e701b602a405b89d10e7e0c3c4fc837a809f011c3458037031601642ba804f07760ef4041818702fe04ec0fc8805117a248c10c80b9057e0af4044810283f304ec023868b077a05fc0c383bb010600dc0c5869f18022cac364850f0a3e0a6c2fe8277017207e43e688a7093104ee1de8187077600dc0ec813b10f60b1409e413b806e011c34583bd030e0764491880502fe0eec041818b00b215d4117820b113a0af40cd80db014602dc07985210f4e04ea0ecc0470d160ef40bf83bb010600dc0c5869f18022cac364850f0a3e0a6c2fe8277014602a405b825304fe099c16281d884ff2e4c04a425395f6025210cc0470d1600dc0c58805117a248c05c8b4b0e122c84182801b042a345c47383c300fe2eda10ac5f9169507e605c82ce8317324434f895882b300541f14037808e1a2c02c804f02b207e4023868b02b200dc5c283bb009e01641de817f0aea1bc40c5419b88da32040cd418b81061a2c236891f0ffa23c435586c90536066c05180f30c9a154446b4159808e1a2c02c818b02b211b41dd83bd010605fc378804f123e1ff445c88990e6e0af42c7418b806e011c34580590aea013c0c58b850de2247c3fe895111320eec1de82bd010605fc06d819b014603cc69f821506160cc20cdc68b01122b94365418b845e)) (q (ReplayFast.packedGroup 6 0xac00680290ee20cfc006834f0e121df202ec1ad06ee1f4c037806d005600a402e86c3022501763e9802b00520cfc035800d0eae017436d87f280bb01ac0068757147606b43e9806f00da019c36c87ff04da28f404687c700ba0d4c3e7877d060639dc18c8a5101621d9c2a381df94861fda046c06700de01b40068a3b00d61d5c36c87ff04da28f40d687d3005600a411782d10fee023466387cf06060c5c1df81df0ece29442a38a4284db1f4c00287bf06a627a43e3408d84da1a5c0068757147601ac3e98375011a3a22136c00d0eae01ac36b880284cb1f4c1a28daa80d701ac3f741bd808e1b843ab411387620d0a035c1ad100e1a943e9802d001a06f43b88113147600143df806b0eae02643f9856705c1044e3e9802b0052044c3df834f067d044e00681bd0ee206b408983950f9d06f60d681130f9e0c0c35283770fa601bc01687df0fca00740068029097e35a426284c70efa130c3c287e1062e15541328d670632075c3b380a302a21adc35c8a510c1a114c283850b13c21f6c0a6817719fa1ffc30e82ef0bf609b41454113835a0ddc3e9806f00da019c016802b001a00a466383431b561df41a28a3b0762001451e89e502263a243c241ad8fa601bc0368067005a00ac00680290a7e24ac4058343072228ec023868b0fde06b44038891098506b63f78029005624ac405800d06860e4451d80470d2e01bc0368067005a06b43be8005147a12fc26284c3037a10fc21d84ff1b96015433b8b850ecd0afe36082b18c521fda0d6c029005624ac405800d06860e4451d80470d160cfc01387df0fca00740008cc706a60abc3e787c709ba39e43b381ad15a10abe00680730ee1066e4af819a84ff1a9413f42ad86320304056819a84a71aac12942a98f2e2be41e7400b8d56002a031ccd900c60eea153c0c11642006c18e419b8492066a152c70f1a1a1b32140c39105010a8e1c88386853f132c258429d81c6105a0a8c0ed02a1035e67a80d68537145435e42958c2e244a143c2c9165d05e63c881d882cf037c0bc80fa81030a6401240158a2e1a3c059810101f6292c6378baf0b02059c203808101be005422483e30ee6195c2e8870d0e6a123a0b3c517173d01ce002807282ab336408c41378d4a0c24347833106f605541de86b70d72028427a813702cd0a061a68b6c84ff279c18186b901c626c213dc4031b8109de065815284e71f8c41042718d720d5c35b41ed83da27ea134c193006a161404382428283077c0a04267814e25320a0c61702820c5a0cdcd4f0336013c5c342658a062e62131c51d1839062e26b84be813b298c2ca898c8017062c00b8b1f06f61b2430081c3013a002a129c18b002e154422c8b1f0d92026c0e08a8282f738d40bd404380860c5a11dc4ad07ce098a113c649041e16c210ac2d3048107de05b894683df11ac48841e78d3e011c3458be50d920eec5958661085907660678152838b353c35e8519170d05ee69683bb077a05ec68841a384d20e1a0c5c379053e1b220afc4c9095905466a78d268227044c6d5800f0226033c0e78326811b0d240a886c102be1814046844482bf054436080cf08c102360a8815f0db61b044fd86d91c42033c21d863d039e0a1c046815282bf27ec0678cda8227057c2ca8e2102be37f4007805d02261f6a0b9c7b310e5057e1a3815f1c5e27ea0afce170eb505462a2853302e614cc2a282630eb50236222808d1c8a06f2096c15f0f1103b609681e51a31034615e83ba812b318c36b803d94ae00f404a8c6306aa03c45d289e118c61b843c24095834600f40c58c62807b00f463186e105d100f601e8c630dc2025414289e101a101862b5822700c1034646883bd13ce03cc3c4409598c6068c3708095080a169a01ecc63034603c401e835503162e940a88a58807b318c0d18095007a03440e28c63012a03c466a88b10756132436980ed0979034663181a3012a03440e2c285038a335445841c581e2132437081c503b20d841518d5283b322cc5e68838838b07146a8874106a2164c45a41c5899203c40678cf909fa1ce2068cc630346025466a88b119aa132436f86e101a23544259845b054e10f42a7856b158a140466b838f0b6a097c23340d199aa03c415380d083471b0c00289e11461064605889c883170aa41aa8d1307fe132466b8dcf0da6308a0a8c05d001d051e5d38cfc825b1e4c09641418d0a1ada09dcd4f0d6e1af43428519170e04b618c80a70491036e0e0870a812b278404a80db0dc2224a06dc9a91ca9025644d86c313523832046c56d0259022e5d38d4681130544046814c80c315ac25e403786522e4c6534005806e00144c98005006e1d1a02fc299077500165c28004800f070c1bc4005800a001c36d805f13c21c8a02dc00d1ae5010e18083031181001e00280070db60e12003cb370086001402d806100be27a44f0800680c32784002805f123225143f888d100c2022c475405f93c22e4202dc0050dae263c00286d718b9010e36d8005800a010c26d88bd1246256440286e5133e0eec16183bd02fe0712021c0050086016c4f081411165016e002849b01e21b9402d80b90e120eec1828307077a05fc0c88b4b18762c841b58089003608545ef874f03ce0b4415f895111cd016e45587cd114e076445c4043800a016c37283bd02fe010a02dc9e11166) (q (ReplayFast.packedGroup 6 0xc8c0518c6f09462ebc3f7849709aa1f841ee83df0fee07840fe808b0f96095c1bc407f801a1e1402e868f00aa00ac02d87710032145c09a8053137601bc036807f014631bc2518baf0fde1a1c24b84d50fc20f741ef87f70e5e07840fe808b0bf609ac266880b0da2201c1c98b47057e1b2432187fe811701743ef87e5003a31e44e2407f80aa37c40294055801a1e1400c89df147500ae006805b0ee21e1400c802d005200ac51d81090fdd00ae006805b0ee21e1400c80531496028c05f8df10f9d0066006805b0ee2014c3b3801900fe1e1402a88070a2a01742f283010fbe1f9400e82a70132308402786bd062e066c350845103ae29445c3802b1bc21f1a00cc05d0d1e00343c28055100e016c3b8851500a603c4045808d0662030c04d8019015d030e006878500aa201c02d87710a2a3082057c1b1100d026e40385150362201c07887e50136030c0818732811b01743ef801d0d0e0c2c18684a309420064556408b80ba1a3c0068a3b0fbe1f9400e808c80ab00343b3805300ba015405189c90ff10156045800d14761d9c5a0805d06561a5c02980270052045c02a80af06520db2057c053004e00a408b805d0d1e00343c28a3b0fbe1f9400e835f0f9e0236180831902aa0c5a02ac053004e00a408b805d0d1e00040eb805506be27343e7405583ae003451d805d00ce1f1c04681ff048e01540a985350e9a165c4e986d918d61ffa046c1d700ba1b6407587ff18d61fec2cb874d0a6a32f4360408b801a1d9c029807f01160d943e387f700ba164457889d28117014c02e807f0356009c01488ef022d01fe0d58027001a00a43e787f906b6045a035c23d00fe08fa015c02b004e291202dc0531376132c3f74053937600343c2805d00de01b4033802d00521df43f780530d0e0c043e7805b0eae022c0358a3d098e130c3f08555011a201c6848767022627ea046c555001a1b7451d819519fa0992035c00517621f6c0358806811701b4033806f00ba014c184853f001a016c3ab87ef0d0e1df44dd87850116131c3b8800517da1f6c3b384cd072e37ac3438bed0d0a00343b3806f0c161d3413580eb0132201a045c05d00a6003402d87570fde0c043e7830d06161df44dd87850d2e00b43ef801d00521f84277849b0986155404585730e66031c0c489ef19fa0994403408b8116023202dc05d00a61a14347805b0d95022e00680af0ece03dc4fd4053801a1df4029877101161c243e7408b801a1e14029877101e61fbc01680290276022c403413b801a1df402e868f00a61dc400287db0fde04ec51c806b0f7615545fd405b8aaa016a09dc00d0f0a1df402e868f00a61dc400287db0d2e26ec27780f30fde1f7c00e81470276141c28985090d821b7440586f30ffe11dc16281790b06120c39382a482f300ac3ef801d0aee19ac3398b0d0c8638043fd85b90f8d04ee00687850efa014c3b880050fb61a5c4dd84ef01e616042c286dd10161bcc3ff84830cb20b142aa80050fb61f7c00e85570ab6343420187ef00ba1a3c3f2801d005204ea0a3c05d0d1e00143ed84030fde1f9400e80290c1a1b0436e850710161bcc2c085850ab61ffc2aa82c50906197c09dc1ad0f8e2c244f889d280a71fbc4dd84c70fc203cc006878500a604ec0a382b10ffd04ee3f7800d0f0a00b401481d90d81014e0bc80f3001a1df43f789bb098e1f8402987cf0066126c3c287df0fca00744038267062e04ec0dd85190a161acc0a881fb1a1e0a745c341bb805a00a40dd41fb80ba1a3c133849b0fbe1f9400e85190a161acc3fb861d0b2217f44e986890b86194c2d682130ae504ee133802b004e1f7c3f2801d001a34d435b86bd028e04ec35085190ffe29445c38de10f8e1fdc1758df8828f00b4014814682f3014c59f87ce80a7014c3f789bb098e1f84079800d0efa044c006878500da00b401484c30aaa10fc67e87ff0db2201c68489fb0ecd044e006877d0fde26ec26387e1011a03de0bc81d700ba044c07b41d98a0e06ee5d38580822700e412e40538fde00b4014805309fe130a029c0f3001a014c08941798b9e03de0f087f680a710ec3f789bb098e1f8402e800d0efa1e14036806700a606ec06784b507b60fc45e487c7185600e4394840f0816120412a8081807203e45a78081047d014e006877d08761fbc4dd84c70fc203cc07b805301462ddc3fb8b950f8d014e0338053001a1d9c3f0805d0efa1e143ef87e5096a0f6c1f88bc90f8e30ac5bd80391996029407f8729081e120423f8ce704e61ffc11f8a510c560bbc63640f78876019c06781d881e700343be89bb0f0a1a5c033817703121d9c14580f701e61f3c0fd84ef019e05e4125853303b3076425a80551726117a125c69702ee00343be8785032a1f6c0c48767137613bc0bc826d0f8e1f843a6805d13f6075c5a785970ff505e6067854502f107ee07987cf001a1df43c281950fb606b43e3808d16aa01720d6c02700560d640d6824b03f61fda0d6c5ef0fed03ce006877d051603cc0d642c58b7a0232145cc5900b909b6006849b1bba0d6419242658db21ffa0efc0df030203ea0d6c9c900b9044e1de8a3a811b1fec2c887f680d7003436e875680bb06b402e82650f9e0c0c03587d3001a02346d5834d069e1f1c3be8b130ece151c0068b5d03be2942046c1ad00ba09943e783030fa6) (ReplayFast.packedGroup 6 0x9ae2fa804504da09aa15ace8105690fae5b982b485b70b6c6ce413f939e002c4f34133801e073c54983530266091401f808b027d0fa612586c087cf095412e8cce87c7353c0f2838e8657145419543e1939e33641efc1dd13a20f3e1e783ba87b3126c03943cf85960af416b438585320e121e2c34101fd0216042858087830114270812083db07b40074085810a15fa07ec255096101f607d807d01f90bfe17f87a4877f0d3404c8dc68773037c38a82d68767385c0074215806a08521d8c1e504910cae02786b918421af458a86a108a20ab419541b98876110c31d41a7834e06e4016426b84d6109a1d7ca370669027e07182e1078a1e4c04f838e875b114c2fe832a811304bc04443a18eee0b821cac0cd156d0dc62df8b5e80fb01f41a0420b86e2082a015c37100550ab61b882ac84e30dc4138417b86e205ea00ac371002904de1b8813680530dc4014401986e2006206bc37101ad086e1b8821a838b0dc40e2439386e230a219ec37106790e3e1b889c4871b0dc424c438586e226f20bec37102f90cd61b88334823b0dc408e437d86e215821bac3711cf1080e1b8820286df0dc4245436d86e211521b5c3711a890d5e1b88cf286ab0dc4693435186e2339a1a3c3711a2d0d0e1b889f086830dc4649433f86e22892195c3710c3906761b8819c861f0dc421b430b86e21c3217fc3710e2d0be61b8871085ef0dc45e342f186e21cb2086c37102190bae1b88b9c80cb0dc403242e986e21742171c37112a50b861b88b8685af0dc42c742d586e22cc2167c37114450b161b887a2857f0b245bc42b3953203240028a48836f06dc08d42b18136355a157c24b09610aa6674800e84a71a4c1294015831200520bcc3b702f10a96349841882bb1a4c0ae4277835609da113c5c1044d06d61b281b480031bcc000429f8aea1c1214ec5750dfd0a2e2ba870684b315d415941b9837209620d3c1a704b106de0db825884eb131412c42738b1a0962136c4e704b109ae244825884cb1b9412c425d8a76096212bc6fd04b1095626e8258849714e412c423389d20962111c6f104b1085e36d825884271bec12c41fd8dd209620d9c1b304b107ee370825883df1bd412c40bd89b20962000c6d90de20002013c6d70dde1bb4000c001153200860238bc0800307ec05e890f03de096407180011032244447c8013107e151c34b89d68027099c07180270162062418c8101063a272434283050026322c01040bd84b227840fd80e300021a5c4188833017a07f44068547098107f64ef825883f7038c00081fb153207f441982131022207c3de881b04b216dc252421384b2038c1098c011a420f02109c81f0f7a206c12c820b9802142c28c8cd9093107f612c89e1153107ee071800104b207ec41f825913c220320fdcd670da220ca0fcc3c51bc203041ec4089811201b40a6402b8602038c4e6831900560cc20dac1b510a1025611780948123132c04841e1898e02ba0ecc09b19f1074e2c982f68393074c19d411f807e047a0dec067071106ee16483fc831703643c4413386ca0f241a0814682330f4c1c4812b028d01a61a98da9133a062c0348132805700ac08c41b1819a0a7a0d6c26105ba05aa0cdc35b1425003600682a88317003425c4179801a39020abc00d1a9103de00680f682ab00346854151801a0f3a073c00d01cd03ae00680ea828f003453e413b801a072209ac00d1a95042e0068ba0812f003404b408b801a30da03bc00d0e2501be0068af280db00345614067801a2a3a02dc00d13b500b6006807680531a9435b8a9704ea13d419e40218042042a013c0b119c10076164866c801f003400740198d3e0542006c019001a1db409a802d0052132425f4019801a01bc0368067147a00643a8801d0eda003451d800502761df200ec00d026a1bbc3c1808b0f0a14541db8d8508fe00b4014876d174e15fa00cc00d026a006451d86f9003a134c3b6401d803a022c0338471026a00b4013814707d10066033806f00da28f40458135003a00640168027001a011c00287570efa1b7c275805b08e2051e2f583f2827704d40168029031504d600c8802822716a410b41098b52082a081cc3113a503de59d89d281e730cc4e940eb8bba274a063cb0913a5030e68e89d2815f2a8c4e9409b87f6274a04cc22313a502362f189d280ff176c4e940638b52276202ec5a9080101562d483fe803b0064401800d00aa01fc3e3808b0f0a017451d80990f7e023400c880306d2003451d80470eae1ffc3ef87e5003a285c36b877100c6201a04cc00d0032011c04a875680b700644018067005a009c00683e909be016a045c0191006022c37d87da811b17b43fb408b801a00640de880280ff01543ff800d00ba27a451d405d8032200c371843b005a00a43f784bf0032200c3f7806d005a00a42678c4280ab197400c8803001a015440580471b09016e3b884eb000a1df202ac0190dbe200a029c50f03f100ae0ab83bc80331fbc033806f00da00ac51e8019098a373a015c019005a00a424d87ef005600143df84d10976159c157880a8057003400c87ef005a00a40158b1b0ead00ae3ed80190fde00b401486f5100e130c2aa805d0d1e2f9200cc00d00b61dc400c805d005608cc3e7402b801a1e1402e868f00aa014c1ad802b00b61dc400c8517137601fc51c8309064a))))) (q (q (q (ReplayFast.packedGroup 6 0xff4028821281cf1a7c30b839e80a32f04061805105861bbc4c882b303a60b0c37789910d3e1d6c28a839f152e185c073429f91a60a7659480f683a70d9c0848a6f131901461ff80c300a2012c5e0405180a2015637783fc80a31a5c5e08047121e26441098bc10212267c5af8055127203c44bd8699097e21ec06c805111b60a740e98a7a853b191c01082c919d9030e1fe86ef18ee1a5c4c483fd04260a7415b86b102120a7c14e80c305510b0e1b38a6e855329ec1548964856f259434c896081870d9c4b280c314de0a744368bc100aa258425f80d901d2074c46642b38da22cda14ec29d17810aae6678b36853b1b442148b368523138422f428585ba2cda01fc3d300ce00fc08b425d84ba2cda138c3e7166d09b61648617182906ce0d98b36823f0e5c03383cb0f120a7406c825506ca047a124c225001d08fe4e781e303b63264656834681db0db407682d684771a2c64341f98a1e1a7c4f582e105562daa02cc6a10c1e0e7a027c95f009e016468781f905c1009601289c306dd08a6161857b19ed080e0ed8305062d074e1808ba283a30d642eb41b98dce2f02035c5c504221a3c13887eb047e01ac11e801f00620b641dc8d3d0ed5018e1b9806282d7029407d410f821e353c124822906a9057e18189c10d4a2a5c10189ce8213016c36f86970df209b2069cbb51325025612483ce806f1ef43e883eb0f890086010803700c60d2c1ae80d306c221b41b180950afa21240e88285056e2f62069c02100c60d8c1ae80d3006d025646188cd000a2052047c2ef0eb500de01b835d064900de328803706c632ec1934037804200dc01ec09512c9008617f8021111a2a62010c03d0041018e177800e80c30efc007403d81ee1b5c01e8063019a003c04784c902be01841a581c918161b4c66b841100a901862648d4300aa018411d408f81ee0acc36b803d00c6003c0ea859503e2033c36f81d3021205ac03781b9044a023c14841d383a60a12031c4b1096a137c34d8327197636fc03142b383f60ffa04ac095120d034e15980d287ff084c1feca9900431a5c01042ff83e2003a137c2ff14fd035613780d485b70b6c53f41d183a229fa1fdccfb14fd0e561ca8a7e80d301a453f41ad835a29fa006c00d14fd087e10f8a7e83d707ac53f415582aa29fa16ec2dd14fd0fbe58c8a7e827704ec53f41e983d229fa176c2ed14fd0fb63ca8a7e8217042c53f4097812e29fa1ebcad714fd0f0e5f18a7e877f2adc53f43b3952229fa026c04d14fd0a0e1418a7e84fb09f453f43af8c4e29fa130c26114fd0b9e1738a7e83ff09bc0ff4291852229fa147c28f14fd0e8631c8a7e85270a4c53f439b8c6a29fa0f8c1f114fd022629a8088871300d43ac433d81522f5a114c61b04920e6a112c22514fd00a6181802883cb0c0418b8d2f063207740538e43067a043a014c31713ce00a40ee81e51c050696156817982f229fa073c22914fd01c61b28071034a039a12fc25f14fd0a86150849085130a2453f43718aae1aa46ba434386161eac30f433b8d4e2d1217fc0cd156e003a154c35b055109c61eb85ae833325944b9899107da213a0b6c36f0cb1019603287ae82130e241c38109165a05b436a410d88fe0434540833f0e9633f46b2819884172f8466c83bb05860b5a101c519075d079e0f3869f041609c410183c283cf1a7c6d181e685df2ad453f4281948629fa13dc6470d9a1704323847f0906156c1a142778ab62a240ae842302c1076626381d882af055c53f426d932607b60238906830f20ac53f403d807a29fa04ac005105100f634b8187008e1b7c0f68285007a0ecc04a826d0a9a382a136c2e508b9025631780950b46291a04ac26d105100f63178187012a00f4407826d86c633fa01ec697007902563178697030e0254136882906c234cc255832684db0d8467f41ed801e09843c581ac830f061c54c41d390962f344bd418786ba193a0bec6170cd9047614d861b0c2634bc0be40d19a5e034408e8519030d05d628c844a82c7014c17f817482630bbc53f411398c223b2082c34d07220a8c19d8113020a074a089c2a302260efa082ca4305ce0d341c88b49020a31a41e98163026107161ea83a107c9065e0c1819705d504662508497092a0e3a087c1c50d6e092434281e5062d035606a8074820b0d3413683910231035654c810501aa0fb4087827b1161043e20180cb0a8e043c13b40d59532041437986dd01aa29fc0f68a050c1a09ec45f8371117109ee50280cf179e16944fd41ed84f607b445a80cf10520ca443981d7057d07b60f688b484f71bcc4c64105820a2814230827b0b422f3a13dc54704f5041654c86ef001e2a6436e80d514fe38dc502860d0de6027408285c908fe028c33982c9139224fc14085bf10110a0643e828111ed03562a381ef01aa188c48340d581aa088c502805b0c790cce1a88332812716f4323868f160a1a14049833115361b320c0c18107dd0fce0c48b8a84b3332c16a416d82da096216fc5e5051a0b7c2548a948433065c10c43ef81be05742ad816082df00140b741178316045a1dac1810ab1094e12989ce87371a8435182e08023004400b823e861b17144da42ab861a0ed2136c2a3026a0aac6e3408d8132023413641119c6a34b40888d0f05c10d1e6598346836f09540db426d869a0e6c045814717cd) (ReplayFast.packedGroup 6 0x1b8c5e04025804a0d02050cc8102c50256349827680fb30ec03e40818b9e0202031c02100c50226348827a803b172c00e40858b922e32039c69f0d9101be6ba804680d301cc03a40578d4a0c0407180570662028457e4057865e2d4c06d404383f62f02002c05b13c200141dd82bd0596246c3fa8b85077a05fc0764005970a2cdc00280430fea246c4c889e104ce063447686a5060632b44f3823f139e2a5c4e080b50e16114c0e1837f09ea149c093872b0f39010e002807501e2010c10b89e11491010e524804300ae02741cd80e70eb6055c5e086ab00bf2c144044043940a039a01bc54307f5008e10b8bc0803f02ec055838e80371b745768bc0801329ec01b8009000226a404e4009803e006c03a8a7b006e01bc6b18b370012008c0bc80e30b020c04212849103820b7c02f8196804729ec01b801b003e002403a81690a0e0a0436c809d0046038c181895f054e109410589d103820cbc469400980ea05a400287dd0012231466c86d9013a082c38c803b81c21e2200fc01b00ea29ec01b806f1ac6273c00f89cd03e9008e03a8d63166e141c0ad401f9ac62cdc127831d139a010c05188c50fa2022409d81830b02141c0e6401b80ea29ec01b816900de358c59b80051492007c66c801b139e040c01185070a9214d4042857f0bca2eac06082b500d204b4002811f08fe172c168823d048600ec390871f051a081c174406990c2045c435402380ea358c59b801f0045006e01b807514f6358c59b801f000a05a4524801b05021b640ad809d00d2047c4af82a70416246c4e8401b94f601bc01b809519b201d46b18b37003e00140b48a490a0e15fc3f3811700020274387811f0bca2b4c0b4801b10c2082c03482a713a1006e2fd85e515a6076c0f181190bf6038c00d8449071e1254637831501ae1abc430409580ea001415a8a488047273c0ad401f80ea0014524801f19b2025200fc01f00460ad419b87c4812b00145248095056a1ecc432409592be093c04a413b862e1e4c1e7403780ea29ec01b800510622014491813b049e257c09e88db056a1ecc43d413d99b2054209dc0371246201403a8a7b027a23d40a989cf12be0a9c09d413d80ea358c09e41539246201447a89cf19b2257c06b406f806e01bc63b415187be2732037ca7b00de04b6000809c80df26a4037411f856a250a037c07514f6358c59b816900de00dc0a8815b0a92047c16e83a707ae157a08fc8ed0b262392081cc8115a62384051850702a901be03a8a7b02d200dc0a880e31ac62cdc0028153000202744d481f506021094081881b19022b4c47080a30a0e047c1e1806e820701d40968d63166e056c28385490a6a086416f82eb030e16f4081415b850223b416e815a830f0a84114416987b22f020adc2810eb5054e182807502a2358c59b831703ba08b40718305062e0704197415180ea038c6b18b370606273c039895f054e2f040a8815302b61094105816907c227440e0832f02f3234c0c382470b26232a0b4c16915a5056e153895f000a292403482b51286082c4e88ad310ca15e45be4069800a29244f380a3139e0ddc6b18b3703ba076c0348873030e091c276415382a201d4153895f100a248c56f820a82a301d40398bc1054e257c66c89cf013a1b64402892301ae0f8409dca0f0e15049608f8bc080df00b403789fc806f00dc0718a7a806f01d40398bc10a2a001449486b91a5e0a6c61086850d420f5422883bd07760be4092813b0f9a1ef43ea8425062e0e9c15a803712860cd209dc183058a0cac53d412596a20cbc14c8196823f097c56a4117874e0f5a087c15b14e102be0eb82390e01026e1328bc080ff131c03f82b1013602bc2aa80d90b0603fc23c8a6a81970d9448b40278266234c45a80cb06020d940138b370baa259436889c90146062c0db4027819622d434f813311a6009c4c68257009625cc4b284cb1275009e0d586c3004e263c358813311a61fd448d865d1656185c1f68179024a259408f88ec819704cc46988b506020d943fa891b17821b744c886e70dc607f44c6898f021e06ac0d2896501960f0449888dd13920c5c69780171a1e34ac0e28b8d005e045a087c1fd0dba264459b810f179a23b2087c6dd132207f459b851d0266234c45a86e7131a1fd448d8397027624c45c589c91a5e35740bb80bb021e0fb209dcb3703fa04cc46988b50dba264428e8bd112ca1384373898d06020d9409a80a3078206d41e88151062e098c12f81d7076504d645a813312950436278882908fe1fd448d8551190e32343e18297067603642aa84cb098625941fa8a8b081a0f7408683431aa901264988829020a1b7447681131782054c1818b37056e0c6c0eb80490c1a16fc5ea404985ce0d3409d82ed026a012416d415390520acc0828113166e028c70d8547069a12d422f81530796369a15bc2b3076e03544e489e711a6041447642b3916a0aa621c875a81ab02c405c80d5166d094e12b898c83f307bc483417d82fa190c0fc423382a62cda0ecc1d912e5055e0ab88ec83a714d459b416f8a662cda092c30104a6279a028c37906f6096c092805081cf2e1459b40d3920e033e0b78964818717144394055819e2cda028c30f0ec9009e06181091782014426b8233004e008404e805501cd009e0618a7b00a208cc02d802701a5039e073897a80a3)) (q (ReplayFast.packedGroup 6 0x62c4b2851500b20e7c18586830ee612840ac8034807300f44838031131a047c34f8082806b00f4483835b0f1a0c82018c03d120e095c02986d1007a241c007882906b60324192400f8042263c01e890700c60d64061803d120e018c1e3803d120e018c1ac8873068a234c007806100f606e44b98039006200d4283851d0a2a01f45df8964806b00f44838063068a234c007835910e601840dc891b006a00c416788ed026205fc17a40318fea00f40318907068a234c010898f0d1e003c32e806100f60d6443981b9030200d4032803901e200c411b890b0486084400b8df503b2259201ac039007a241c031834511a601ec007835910e60184189891b0fea2e240c98ded006a01ac06e89650a2a02dc1348585091a021c456403980c600f44838021131e0d14469807b001e0d64439806103720604098865d0d1e246c3fa8931007201544b2851503ee0cf403f81930902161203fc35100ca090203ec91b0146174c5c4807c80ab0604595860d00fe02040518b7b00a902060c0868f096a141c19481d704d203e4032c67b00c901fe01c83db08be36dc205829303ae020203ec2cf11d901ae2018021131e25cc01e865d0d1e0c4c48d87f500fe0c34108806b0f6202bc11b875b037e123203dc03d120e095c0074061801e00844c7803d120e018c1a288d306b221cc48d87f500a62cac30d861304ae0604697868f05c2018415d820d0f622daa030c061165e2b2c19f838f01ba37b2030c2c71a5e0cfa029c03d0372241a028c2b112e5003e4c68051001e306c4e088ed070e07543ad400f801e033c476400f801e0efc010898f007a241c031835910e60d14469868f0d4a05d43c38743179a028c02a8b8912ca0164029843480a3018c01e8907079a0d64439834511a62634358811f054a01ec4b280c500fa018418f875b01360144476409b844a09840d1828908ca18ea03ec05502ae097405e819680f700f4483806306b221cc010898f068a234c4c6831312361fd404d807b0d3e27ac05082a50d1e01f405480b70166033405583c4819b00d41b58332816732540ae8161065a0cec2ae8209071d01f603e8c9501f5028634f868f13d6037c0598be506760282059c0df01ba1a3c152869f016e03d405582eb198a26c435c40ab842a0b4c104865480f72a8403d409d837a04ac016409b8d1e1a7c60d86b5131a246c3fa8165059205f203dc69f0a4602cc17a860f0c2a059c02984a306220bdc0c2872b020204a403d813881072c145ea405186121a7c48d898d08b21adc104860f0c2a0142031c0830645008601e8907042600f4483835d0136062c01e890712ca02ac03189910212008460d8e3c8137018c4c88109131a098c0104083839e1d6a031c03d0dde241a01ec09b1322020c1db80d300ea00f448d87f5023a08d43fa891b00c6026c0bd89908137018c0c3803c8107018c08a8083019a018c25889df04a9020e041803d013626a411a409b8106092c077408393be018e01e806302e501be60d86b680c70edc041888f065100f61db80630d0200f40418328807b018c340803d19860452031c03d076e01bc03183950eb501be1db809d022a00f406689371c5900f61db80d3007a26341dd83bd00de026a06dc98d1252026a01ec0db0d6200844c780e711da021407388ed076e00f403a80db06921d6c0f88aa101060c82073c75b01b6246c3fa817b0509036e1db8991008e036c4c680e7007a1d6c177835f089d039e03080e7019a04565c2882881cf0edc04ec0610107032402a803c80df0654414818f045621cc168898d00de264402380da80df0654414818f02ee01bc283851512ca218c25a84b1052208ca037cd2f03060ae448d87f50d721af435282c511da01bc30d838c80df2634067818f032a20a40bb809d11a601bc08b8119005a013404188b5019208cc0a4850707061af4306828e80df300434f857900dd02761d280e7074600b40348c01009a218c283823281071fd432e8cd907760ef4041809c819f0fbc3ad409d88ae12441c283ba810b264448d813711a5017e01c8084808f264408a88b5008e1a5c1db805f0002049a02fc223013a033c0028a4904aa092c00789a9043e33bc05183190d0a017a08ac9910286063408a4197896a12c422f8273046504560678055025e12d408a86c0831b050c4c8818713be033c0c68197006e11120cbc3af07d10636067824b0876333412a818c830f277c1dd8223059a02720a1c143030d062e02a83248287033c0c58143019e03340c6cb851491062e02a81438286003a0c3c991030e29244f08873019e011c11183e902ca263430682d10cda191c07b40c3818603da0c3c0cf09c203341578187019e062c0d889df025d062e3d9886e830f09bc067417f8c1a09220abc05502ad05e63d9890681cb15f41924077843a138402281eb048a03946b08077067105c6026814e82df05c41f841698d9e0c6a0b1c14f04fa0e2a0adc16f0961055e12e84b08293052459b414f829e2cda0a5c14b166d05360a68b3682ab067c59b415383422cda026c04d166d05460d78b36827b06a459b413b83562cda097c547166d03260648b36825b04bc59b412b82562cda093c6c30515047e0fe8bc082330ea45e0411787562f02081c397178103b61ce8bc081cf0e9c5e040db8db22f0206bc6dd178102ee36b8bc08157) (ReplayFast.packedGroup 6 0x20a415a887280070edc0698075001e22d4000899112361fd400180da803b00044c8800f04fe22d200dc04d1c6e08ca009c171025a00e2005c98f0086084c0f6400393d2273402b80c113cd000600788b50002263400189071352003c45a8003120e002c0098001131a105443980051052006c15a88d28037000c00ac907001e22d448d87f50055002e0018907001e22d400288290016004c004812f10c600dc36083af088a056c5a684e102dd004e3588003120e011c011400b8d62000c48380470176263a001c00f116a038c48d86f30dde035c0f7898f0006002c00988290036234c180897313da21cc1b28d6312ca132c00a83168017000c00781ef01ae22d448d801301ae1bbc4c78829001621cc09988d312e6000c379898d003a2594265809301ed0076414800f116a02fc09a400b801e035c45a80e312361fd4005800d91da0c0c09f400b8de6263406b800d053d000e00786ef131e1bcc1db88b50016234c001801b1052008408288ed13ce00744b940218dde263c00788b503de1bcc00588d30006006c414898d12361fd44398c3502ca0b245ae82bf050e23b41518251004225940978b0b04f1008605c88f3040205a418283070a2627d200dc00f131a22d4099834f10e605945ae81bb088223b2001c00b11a61bcc4c680d7003603c42e988ed00062594097802510e60b9c1a6802100620f4c0bb815102a600b433f822101b203ec07f80a3005e12d4258841b0499009600186ef131e003c45a81ef01ae006c379898d0ba623b411d80e3191a0c0c1db87f502ca00d418d8b8903c60bc43bf802501ee191c04483f70ce208c42d8402597120bc43bc805f16ee0f9401284510b7d00d60018965025e1bbc4c781ef00361bcc4c680a3096a12c41ed805f1262131c4b940038dde263c00788b503de035c00d86f3131a174c476823b01c6323418180f10016234c358891b0fea02e418d800310e60b9c1a6802100620f4c0bb815102a603ec06c867e80632bb404640218016234c379898d03de003c02488b4800702e424d80f11712078c0ed837d05ae2edc4e881770006179200dc00b11a61bbc4c786f3131a07bc06b86b1105200344768199001e20a411d88b501c632341a7813b12361fd41b8801b03d225ca00dc3b7011601e40b688fc80170edc00788b5060225cc005803100350076078800f116a028c0108e1a8037035c0f7800f116a038c00d84f911d9006e37980d703de1bbc4c7800b0d6220a40cc800f116a006c180891b0fea0c6418b895f054e028c0ee8573003a1cec2838095007500761b2813b029a04ac0a3803e8037003c45a898d12361fd44398c3502ca06ec1048a9506e20304056801d137e184430c82f68017003c45a830101ae038c48d87f500361c2418c8965006a0c5c00588ec806b04bc3608037075e1114096803502a201b200dc6ef131e003c45a83010de6263435880e31052066400d803d11da00e40e986c0807b07bc06b86ab08b21544646823b07320cec0878381038e096c3b08719193a038201cc1ad0eb5006e0f786ef131e003c45a80e30d62035c414813b12e61bcc4c683b70d7e0ebc1d08445006a23b42a887c301b2155400d80c7126223740864035825a05c40a7806705060e2a018c70906322594051802181aa04bc5df8930803b0b2470440159392075c0518e3f00e2051c6b6832e801f003c4c88015007a07e200ac021131e00f448380150062263400e887302ca00d44698ca9068a11d405180c90eb60bbc0eb81cb105206fc1648b89047a00e46e3849d11da03b411d868b191a086a01ac031003a21cc4c6829d00a100560078991007a241c3798015126e00844c78015131a014c2968873006a20a40c4803d120e246c3fa847511a61d6c6658313037e0efc051825901f60b0410680dd091a08f201ac03d006a241a029c03d03a2241a028c03d120e003c06b8990807326341648021131e059401e8907001e264406b87f50c8e02243384015801e264401e89070de60052018c00f132200f43798906803b00f41548906802b00844c7803d120e246c3fa801d12ca00c4414801511a60d140724031807a241c1ad8062803b00e4010898f131a00f448380510646223c4398165003a066c414401d807a241c191888f10e60b240eb8021131e246c3fa818901f209a44d7823d040a00744698ca9014603ec3ad80d9006100760c48ccb0592246c3478acb041a007405282d480a300e44c68021131e00f4483835b068a0d6441488d310e606241f9868f02ca0b246658acb003a03740b5401d831216042aa8931135e191448d87f513a20a343bd801d076a0b5c4b983f7044e0ac200ec55512361fd41c78611003a19040284039931a00f44838021131e141c28b851b0a1a259401c835b068a0d6441488d310e605941648acb00a6271c0c48ccb12361fd45bb8b8901f6077c49880d901ba25cc0a2830d03c1014e01e890706b221cc1ad88290042263c0eb831f01f224c45df89728073145c4b2851b0042263c4c6803d120e246c3fa832303ae223c43981650592066c4148189199608f41c4820503fe0c9405180fb01b20b8c4698031867203cc076820f06ad003e01e8907001e20a4018803586b6023a018c021131e00c40078829007a241c065887302ca00e44c6835b1236306c13682c9052a098c69a847d0192))) (q (q (ReplayFast.packedGroup 5 0x5e00b8907000600044c8800f116a21cc0a08012802f21cc3d98002801321cc0bc8002800f001c000899111a6000c00788b512361fd400481e510510036084800c8013000c4698009002a003c00080271321002600788b5060230d418b40078012003c45a80011322000c071891b000e126c6008b2b08a6184c510819c800f003c45a80071052234c1808a9c801b000406289908013234c00788b500022644001891b0fea003441481e5001e22d4414800500110036001800d120e001c48d800113221fd4068400784e2001a006c003001a004e0dc898c801b003c45a8001132205040138872801726a44c64009823e241a003c965001e22d4469830100022644001891b0fea0ab2001c00f116a001c0028829000600044c880e312361fd40048069001600ac4698973099603a425e8555165636cc6008d2f0759002e00089910d3e2c1407b40098ba623b400788b5000e001441480030016263c00488630026003404889728027174c476800f116a001c00288290006002c4c780011322246c009800d06a621cc697815e8027003c45a8007000a20a40098353089d004e2e988ed000e002c4c7800d80020212005c00f116a001c0028829001a004c4b284e30016003c45a8007000a0aac41440138002264400688ed1252000a006c00f116a001c0028829001a04f40aa81250059003600788b5000e0014414800d10c6138c0ad85d30026285c08d812116c2002c257814b083a117a005c00100162642009c00f116a04244c68007000a20a41b4844e801b000c000899100ea174c0094007800e003c45a80e312361fd42e9800c80170b944764007920e06e44c68003001e22d4000899112361fd4005813b02a2054c414802d024a23b418186a513ce273c0ba8d2f04ce343c05a8007071d002e00788b5002e002c3af4017920e06e44c68003001e22d4000899112361fd4051800b11da0c0c352801710520c5c05380b50d7234bc2838519029a048c687837f03860e3a00bc0011322003c45a86a50606263448d87f5004e21cc35b86150c1e0c5c697801703b6027a005c00b120d004e49488ec8017040c0674003801e22d40058005105209c400089910ba623b400788b500160edc48d87f500ea034c001823511a6013c010400b920e06cc005896504ba004c00d88ec803b0b9c1a683d28037003c45a800113220c0c58b81231aee0532009c0cf0016259412e8907023e06cc00788b5002623b400e88d30036022a00ec00113221a7c00788b512e609d449d40138026019a005c9070366002c0008991001e22d4083801d012e23b408583c90256058a011c86301f9008600788b5000a) (ReplayFast.packedGroup 4 0x1444181830511da0c741f18391045e1c2c00e81770065002600380011322003c45a800301c6246c3fa8c011aba14942888b2b001200446a782e10762357a008c65d0021005e3fa891b001e22d40008991000621cc1ba8017120d00564698003001e22d400a819110510056469800f003200044c880270029006646980150002264400788b50006246c3fa8873002f04441294011875a01ca006ca4f00ee1d6a004c0011322000c48d87f502f62632003c11f120e000c000899112361fd40bd82348007001c001800f116a00044c8891b0fea005c00480110032241c099800c8033004400b80030002264448d87f503cd004600882570002264400b80c50005004600b800f116a241c069800504ba008c4144009802e000c00788b50002264448d87f500360024006c019105100260008991002e006c02589650012001c09d834f10c60034270812100821d6c04581c8801b005c00788b500022644001801b001a263c0048007069e30d4439891b0fea0fe44f68b2b06060c141838d2f0c36184c476838f07220c746398010801b000c00680168037000c00788b510e600044c880090282094a00bc007000600044c8800f116a246c3fa8017003603b4099834d105200a44768dc5013a054417983d28037005c003800f116a241c00282b51051)) (q (ReplayFast.packedGroup 3 0x4a003c91b00022644001800510e6241c20a80070806063c28e82fd19ea34bc35c85850d4211341c940078fea246c00788b5000226440028003031e14744988bcb1a5e080c5f985850d4211ec00f400580022644003869f002a005c00280090016095c037400b869a0e4400e8dc5034d0026001800f116a005400b80050266044c4144005802e002400a8007001e22d448380d3000a20a41a9804503e6002c135805d01320bec075400b801a002c483400d8012005400b800f116a241c002882906a6001c00680d28013005400380011322003c45a800312361fd449880170012241c0998829016230046ae83190a4a) (q (ReplayFast.packedGroup 1 0x240078001132222d40018007000a359c01388288013000c00289df120d001e00180011322001436880071236003c45a80011322000c43987f50222) (ReplayFast.packedGroup 0 0xb6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h94 h113 h128 h188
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3933,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z914 u66 66),(R Z1817 u97 97),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z341 7),Z4000,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1108,Z2029,(R u57 Z2922 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4070,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1239 57),(R u101 Z2311 101),(R u128 Z3312 128)⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,(R (R Z1473 u31 31) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z948,Z1866,Z2783⟩,⟨⟨(R u1 Z398 1),Z4017,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1148 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨⟨Z598,Z4097,Z598,Z598⟩,(R (R Z1335 u89 89) u94 94),Z2347,Z3352⟩,⟨⟨Z787,Z4164,Z787,Z787⟩,Z1589,(R u113 Z2573 113),Z3752⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1896 101),Z2807⟩,⟨⟨Z460,Z4034,Z460,Z460⟩,Z1189,(R Z2221 u123 123),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z689,(R Z4116 u43 43),Z689,Z689⟩,(R Z1392 u123 123),Z2371,Z3445⟩,⟨(R u1 Z814 1),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2654,Z3897⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3983,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1054,(R u101 Z1939 101),Z2863⟩,⟨⟨(R Z515 u43 43),Z4051,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1213,Z2264,(R u128 Z3296 128)⟩,⟨⟨(R (R Z728 u31 31) u143 143),(R Z4132 u43 43),(R (R Z728 u31 31) u143 143),(R (R Z728 u31 31) u143 143)⟩,Z1435,(R Z2408 u43 43),Z3521⟩,⟨Z876,Z1730,Z2682,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3937,(R u1 Z16 1),(R u1 Z16 1)⟩,Z919,(R (R Z1839 u44 44) u164 164),(R u101 Z2742 101)⟩,⟨⟨(R Z360 u136 136),Z4005,(R Z360 u136 136),(R Z360 u136 136)⟩,(R Z1123 u94 94),Z2054,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨Z581,Z4074,Z581,Z581⟩,(R u57 Z1248 57),Z2330,(R u128 Z3316 128)⟩,⟨⟨Z771,Z4152,Z771,Z771⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u128 Z2473 128),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3954 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,Z1870,Z2790⟩,⟨⟨Z444,Z4022,Z444,Z444⟩,(R u71 Z1165 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨(R Z625 u5 5),Z4104,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2353,Z3386⟩,⟨Z795,Z1594,Z2594,Z3757⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3971,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1019,(R u37 Z1906 37),Z2813⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,Z1195,Z2252,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨⟨(R Z699 u94 94),(R Z4120 u50 50),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1423,Z2375,Z3470⟩,⟨(R (R Z833 u49 49) u145 145),(R u128 Z1641 128),Z2664,Z3901⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3988,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,(R u37 (R u7 Z1962 7) 37),Z2875⟩,⟨⟨Z529,(R Z4057 u43 43),Z529,Z529⟩,Z1220,Z2268,(R u128 Z3300 128)⟩,⟨⟨(R u71 Z742 71),Z4136,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1440,Z2415,Z3545⟩,⟨(R Z889 u50 50),Z1750,Z2686,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3941,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,Z1847,Z2757⟩,⟨⟨(R u71 Z365 71),(R Z4009 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1127 u94 94),Z2060,(R u57 Z3010 57)⟩,⟨⟨Z589,Z4078,Z589,Z589⟩,(R u57 Z1254 57),Z2339,Z3321⟩,⟨⟨Z775,(R Z4156 u50 50),Z775,Z775⟩,Z1580,(R u121 (R u113 Z2516 113) 121),Z3699⟩⟩,⟨⟨⟨Z155,Z3958,Z155,Z155⟩,Z971,(R u37 Z1879 37),Z2795⟩,⟨⟨Z452,(R Z4026 u43 43),Z452,Z452⟩,(R u71 Z1172 71),(R (R Z2166 u105 105) u122 122),Z3158⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4108 u50 50),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2361,Z3413⟩,⟨Z799,Z1603,(R Z2619 u179 179),Z3820⟩⟩,⟨⟨⟨Z293,Z3975,Z293,Z293⟩,Z1023,(R u37 Z1911 37),Z2824⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4043,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1200,Z2256,(R u128 Z3246 128)⟩,⟨⟨(R Z703 u94 94),Z4124,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1427,Z2380,Z3491⟩,⟨(R u65 Z849 65),(R u128 Z1652 128),Z2674,Z3905⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3992,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1077,(R u101 (R u71 Z1988 71) 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,Z1224,Z2276,(R u128 Z3304 128)⟩,⟨⟨(R u71 Z749 71),(R Z4140 u43 43),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1444,Z2430,Z3613⟩,⟨Z895,(R (R Z1761 u66 66) u97 97),Z2690,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3945,(R u1 Z44 1),(R u1 Z44 1)⟩,Z940,Z1854,Z2769⟩,⟨⟨Z386,Z4013,Z386,Z386⟩,(R u7 Z1135 7),(R Z2086 u43 43),(R u128 Z3095 128)⟩,⟨⟨Z594,Z4089,Z594,Z594⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2343,Z3325⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,Z1584,(R u121 (R u113 Z2529 113) 121),Z3743⟩⟩,⟨⟨⟨Z161,Z3962,Z161,Z161⟩,Z982,(R u101 Z1889 101),Z2799⟩,⟨⟨Z456,Z4030,Z456,Z456⟩,Z1182,(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z674 u142 142),Z4112,(R Z674 u142 142),(R Z674 u142 142)⟩,(R Z1388 u89 89),Z2367,Z3425⟩,⟨Z804,(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3979,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1041,(R u101 Z1934 101),Z2855⟩,⟨⟨Z493,Z4047,Z493,Z493⟩,Z1206,Z2260,(R u128 Z3292 128)⟩,⟨⟨(R u7 Z714 7),Z4128,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1431,Z2386,Z3500⟩,⟨Z865,(R u37 (R u1 Z1677 1) 37),Z2678,Z3909⟩⟩,⟨⟨⟨Z334,Z3996,Z334,Z334⟩,(R (R Z1098 u30 30) u150 150),Z2011,(R u128 Z2900 128)⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,Z1228,(R u37 Z2291 37),(R u128 Z3308 128)⟩,⟨⟨Z759,(R Z4144 u43 43),Z759,Z759⟩,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2439,Z3641⟩,⟨Z903,(R Z1791 u43 43),Z2696,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3934,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z915 u66 66),Z1818,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z342 7),Z4001,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1112,Z2031,(R u57 Z2924 57)⟩,⟨⟨Z575,(R Z4071 u43 43),Z575,Z575⟩,(R u57 Z1242 57),(R u101 Z2317 101),(R u128 Z3313 128)⟩,⟨⟨Z768,Z4149,Z768,Z768⟩,Z1487,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z1867,Z2784⟩,⟨⟨Z440,Z4018,Z440,Z440⟩,(R u71 Z1158 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2348,Z3382⟩,⟨⟨Z788,Z4165,Z788,Z788⟩,Z1590,Z2583,Z3753⟩⟩,⟨⟨⟨Z186,Z3968,Z186,Z186⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1901 101),Z2808⟩,⟨⟨Z461,Z4035,Z461,Z461⟩,Z1191,(R (R Z2222 u105 105) u123 123),Z3211⟩,⟨⟨Z691,(R Z4117 u43 43),Z691,Z691⟩,(R (R Z1393 u89 89) u123 123),Z2372,Z3446⟩,⟨(R u1 Z817 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2655,Z3898⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3984,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1056,(R u101 Z1940 101),Z2866⟩,⟨⟨(R Z519 u43 43),Z4054,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1215,Z2265,(R u128 Z3297 128)⟩,⟨⟨(R u71 Z733 71),Z4133,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1436,Z2409,Z3522⟩,⟨Z878,(R Z1735 u50 50),Z2683,Z3918⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R (R Z1842 u44 44) u164 164),(R u113 (R u101 Z2745 101) 113)⟩,⟨⟨(R u71 Z361 71),Z4006,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1124 u94 94),Z2055,(R u57 Z3000 57)⟩,⟨⟨Z586,Z4075,Z586,Z586⟩,(R u57 Z1250 57),Z2332,Z3317⟩,⟨⟨Z772,(R Z4153 u50 50),Z772,Z772⟩,(R (R Z1497 u94 94) u125 125),(R u128 Z2475 128),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3955,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u37 Z1873 37),Z2792⟩,⟨⟨Z446,Z4023,Z446,Z446⟩,(R u71 Z1167 71),Z2156,(R u57 Z3118 57)⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,Z1341,Z2356,Z3388⟩,⟨Z796,Z1595,(R (R Z2615 u49 49) u179 179),Z3810⟩⟩,⟨⟨⟨Z247,(R Z3972 u43 43),Z247,Z247⟩,Z1020,(R u37 Z1907 37),Z2815⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,Z1196,Z2253,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨⟨Z700,(R Z4121 u50 50),Z700,Z700⟩,Z1424,Z2376,Z3472⟩,⟨(R u65 Z840 65),(R u128 Z1642 128),Z2665,Z3902⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3989,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z538,Z4058,Z538,Z538⟩,Z1221,Z2269,(R u128 Z3301 128)⟩,⟨⟨(R u71 Z745 71),Z4137,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1441,Z2420,Z3546⟩,⟨Z891,Z1752,Z2687,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3942,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1848,Z2762⟩,⟨⟨(R u71 Z366 71),Z4010,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),Z2061,(R u57 Z3012 57)⟩,⟨⟨Z591,Z4082,Z591,Z591⟩,Z1288,Z2340,Z3322⟩,⟨⟨Z776,(R Z4157 u50 50),Z776,Z776⟩,Z1581,(R u121 (R u113 Z2519 113) 121),Z3701⟩⟩,⟨⟨⟨Z156,Z3959,Z156,Z156⟩,Z973,(R u37 Z1880 37),Z2796⟩,⟨⟨Z453,Z4027,Z453,Z453⟩,(R u71 Z1174 71),(R (R Z2167 u105 105) u122 122),Z3166⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4109,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1365 u28 28) u155 155),Z2362,Z3417⟩,⟨Z800,Z1604,Z2630,Z3823⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3976,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1025,(R u37 Z1913 37),Z2829⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4044 u50 50),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1201,Z2257,(R u128 Z3247 128)⟩,⟨⟨(R Z704 u94 94),Z4125,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1428,Z2381,Z3493⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z1653 u94 94),Z2675,Z3906⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3993 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,(R u101 (R u71 Z1997 71) 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,Z1225,(R u37 Z2278 37),(R u128 Z3305 128)⟩,⟨⟨(R u71 Z751 71),(R (R Z4141 u43 43) u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1445,Z2432,Z3632⟩,⟨Z897,(R (R Z1763 u66 66) u97 97),Z2691,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,Z1858,Z2773⟩,⟨⟨(R u1 Z389 1),Z4014,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),Z2117,(R u128 Z3097 128)⟩,⟨⟨Z595,(R Z4091 u50 50),Z595,Z595⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2344,Z3327⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1585,(R u121 (R u113 Z2532 113) 121),Z3746⟩⟩,⟨⟨⟨Z163,Z3963,Z163,Z163⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),Z2800⟩,⟨⟨Z457,Z4031,Z457,Z457⟩,Z1183,(R Z2218 u105 105),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,(R (R Z1389 u89 89) u123 123),Z2368,Z3427⟩,⟨Z806,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2647,Z3868⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3980,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R u101 Z1936 101),Z2856⟩,⟨⟨Z494,Z4048,Z494,Z494⟩,Z1209,Z2261,(R u128 Z3293 128)⟩,⟨⟨(R u7 Z716 7),Z4129,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1432,Z2392,Z3501⟩,⟨Z866,Z1712,Z2679,Z3910⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3997,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1102 u30 30) u150 150),Z2022,Z2908⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4067,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1231,(R u37 Z2294 37),(R u128 Z3309 128)⟩,⟨⟨Z761,(R Z4145 u43 43),Z761,Z761⟩,(R (R (R Z1470 u30 30) u31 31) u157 157),Z2444,Z3644⟩,⟨Z905,Z1799,Z2700,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3935,(R u1 Z7 1),(R u1 Z7 1)⟩,Z917,Z1822,(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨(R u7 Z343 7),Z4002,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1114,Z2033,(R u57 Z2925 57)⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,(R u57 Z1244 57),(R (R Z2325 u105 105) u125 125),(R u128 Z3314 128)⟩,⟨⟨Z769,Z4150,Z769,Z769⟩,(R (R Z1494 u89 89) u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3952 u43 43),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,Z1868,Z2786⟩,⟨⟨Z441,Z4019,Z441,Z441⟩,(R u71 Z1161 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨⟨Z609,Z4101,Z609,Z609⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2349,Z3384⟩,⟨⟨Z790,Z4166,Z790,Z790⟩,Z1591,Z2586,Z3754⟩⟩,⟨⟨⟨Z187,Z3969,Z187,Z187⟩,Z1017,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2810⟩,⟨⟨Z462,Z4036,Z462,Z462⟩,Z1193,Z2250,Z3225⟩,⟨⟨Z693,Z4118,Z693,Z693⟩,Z1421,Z2373,Z3449⟩,⟨(R u1 Z819 1),Z1637,Z2656,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3985,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1058,(R u101 Z1941 101),Z2869⟩,⟨⟨Z525,Z4055,Z525,Z525⟩,Z1217,Z2266,(R u128 Z3298 128)⟩,⟨⟨(R u71 Z739 71),(R Z4134 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1437,Z2412,Z3524⟩,⟨Z881,(R Z1737 u50 50),Z2684,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,(R (R Z1843 u44 44) u164 164),Z2753⟩,⟨⟨(R u71 Z362 71),Z4007,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1125,Z2056,(R u57 Z3001 57)⟩,⟨⟨Z587,Z4076,Z587,Z587⟩,(R u57 Z1251 57),Z2333,Z3318⟩,⟨⟨Z773,(R Z4154 u50 50),Z773,Z773⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u128 Z2480 128),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3956,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u37 Z1874 37),Z2793⟩,⟨⟨Z450,Z4024,Z450,Z450⟩,(R u71 Z1169 71),(R (R Z2164 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨Z629,(R Z4106 u43 43),Z629,Z629⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2358,Z3390⟩,⟨Z797,Z1597,(R (R Z2616 u49 49) u179 179),Z3811⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,Z1021,(R u37 Z1908 37),Z2817⟩,⟨⟨Z482,Z4041,Z482,Z482⟩,Z1197,Z2254,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨⟨(R Z701 u94 94),Z4122,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1425,Z2378,Z3475⟩,⟨(R u65 Z843 65),(R u128 Z1650 128),Z2666,Z3903⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3990,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1973 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z540 u73 73),(R Z4059 u50 50),(R Z540 u73 73),(R Z540 u73 73)⟩,Z1222,Z2270,(R u128 Z3302 128)⟩,⟨⟨(R u71 Z746 71),Z4138,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1442,Z2424,Z3548⟩,⟨Z892,Z1755,Z2688,(R Z3923 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3943,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,Z1851,Z2767⟩,⟨⟨(R u71 Z367 71),(R Z4011 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,(R u57 Z2070 57),(R u57 Z3014 57)⟩,⟨⟨Z592,Z4085,Z592,Z592⟩,Z1296,Z2341,Z3323⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1582,(R u121 (R u113 Z2523 113) 121),Z3703⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,Z976,(R u37 Z1885 37),Z2797⟩,⟨⟨Z454,(R Z4028 u50 50),Z454,Z454⟩,(R u71 Z1175 71),(R (R Z2168 u105 105) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z652,Z4110,Z652,Z652⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2365,Z3420⟩,⟨Z801,Z1605,(R u113 Z2632 113),Z3824⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3977,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1028,(R u101 Z1932 101),Z2832⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4045,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1202,Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4126,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1429,Z2382,Z3495⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u1 Z1666 1) 37),Z2676,Z3907⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3994,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1083,(R u101 (R u71 Z1999 71) 101),(R u128 Z2894 128)⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,Z1226,(R u37 Z2285 37),(R u128 Z3306 128)⟩,⟨⟨Z754,(R Z4142 u43 43),Z754,Z754⟩,Z1446,Z2435,Z3633⟩,⟨Z899,Z1765,Z2692,(R Z3927 u50 50)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3948,Z88,Z88⟩,Z945,Z1860,(R Z2776 u50 50)⟩,⟨⟨(R u1 Z392 1),Z4015,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1141 7),Z2124,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z596,Z4093,Z596,Z596⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2345,Z3328⟩,⟨⟨Z782,Z4162,Z782,Z782⟩,Z1586,(R u113 (R Z2537 u97 97) 113),Z3749⟩⟩,⟨⟨⟨Z164,Z3964,Z164,Z164⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),Z2802⟩,⟨⟨Z458,Z4032,Z458,Z458⟩,Z1184,(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z685,Z4114,Z685,Z685⟩,(R (R Z1390 u89 89) u123 123),Z2369,Z3430⟩,⟨Z809,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2652,Z3895⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3981,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,(R u101 Z1937 101),Z2859⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,Z1210,Z2262,(R u128 Z3294 128)⟩,⟨⟨(R u7 Z720 7),Z4130,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1433,Z2398,Z3505⟩,⟨Z869,Z1723,Z2680,Z3911⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3998,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1105,Z2025,(R u57 Z2919 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4068,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1232,(R Z2299 u173 173),(R u128 Z3310 128)⟩,⟨⟨Z762,(R Z4146 u43 43),Z762,Z762⟩,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2450,Z3645⟩,⟨Z908,(R Z1813 u97 97),(R u37 Z2703 37),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3936,(R u1 Z15 1),(R u1 Z15 1)⟩,Z918,Z1831,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z344 7),Z4003,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1121,Z2034,(R u57 Z2928 57)⟩,⟨⟨Z580,(R Z4073 u50 50),Z580,Z580⟩,(R u57 Z1245 57),Z2329,(R u128 Z3315 128)⟩,⟨⟨Z770,Z4151,Z770,Z770⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u128 Z2464 128),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3953,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z956,Z1869,Z2788⟩,⟨⟨Z443,Z4020,Z443,Z443⟩,(R u71 Z1163 71),(R (R Z2142 u58 58) u170 170),(R u57 Z3116 57)⟩,⟨⟨(R Z621 u5 5),Z4103,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1338 u89 89) u122 122),Z2351,Z3385⟩,⟨⟨Z794,Z4167,Z794,Z794⟩,Z1592,(R Z2593 u122 122),Z3756⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3970,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1018,Z1905,Z2811⟩,⟨⟨Z465,Z4038,Z465,Z465⟩,Z1194,Z2251,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z696,Z4119,Z696,Z696⟩,Z1422,Z2374,Z3469⟩,⟨(R u1 Z823 1),(R u128 Z1639 128),Z2657,Z3900⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3987,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1060,Z1958,Z2872⟩,⟨⟨Z526,Z4056,Z526,Z526⟩,Z1219,Z2267,(R u128 Z3299 128)⟩,⟨⟨(R u71 Z740 71),Z4135,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1439,Z2414,Z3525⟩,⟨(R Z887 u50 50),Z1749,Z2685,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3940,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z924,(R (R Z1844 u44 44) u164 164),Z2755⟩,⟨⟨(R u71 Z363 71),Z4008,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1126 u94 94),Z2059,(R u57 Z3003 57)⟩,⟨⟨Z588,Z4077,Z588,Z588⟩,(R u57 Z1253 57),Z2335,Z3319⟩,⟨⟨Z774,(R Z4155 u50 50),Z774,Z774⟩,(R (R Z1499 u89 89) u125 125),Z2483,Z3696⟩⟩,⟨⟨⟨Z141,Z3957,Z141,Z141⟩,Z970,(R u37 Z1876 37),Z2794⟩,⟨⟨Z451,Z4025,Z451,Z451⟩,(R u71 Z1171 71),(R Z2165 u105 105),(R u57 Z3124 57)⟩,⟨⟨Z635,Z4107,Z635,Z635⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2359,Z3412⟩,⟨Z798,Z1598,(R (R Z2618 u49 49) u179 179),Z3816⟩⟩,⟨⟨⟨Z288,(R Z3974 u50 50),Z288,Z288⟩,Z1022,(R u37 Z1910 37),Z2821⟩,⟨⟨Z485,(R Z4042 u43 43),Z485,Z485⟩,Z1199,Z2255,(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨⟨(R Z702 u94 94),Z4123,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1426,Z2379,Z3488⟩,⟨(R u113 (R u65 Z847 65) 113),(R u128 Z1651 128),Z2667,Z3904⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z3991 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z541 u73 73),Z4060,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1223,Z2275,(R u128 Z3303 128)⟩,⟨⟨(R u71 Z748 71),Z4139,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1443,Z2427,Z3550⟩,⟨Z894,(R (R Z1760 u66 66) u97 97),Z2689,(R Z3924 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3944,(R u1 Z43 1),(R u1 Z43 1)⟩,Z938,Z1853,Z2768⟩,⟨⟨(R u71 Z368 71),Z4012,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1132 7),(R u57 Z2074 57),Z3052⟩,⟨⟨Z593,(R Z4087 u43 43),Z593,Z593⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2342,Z3324⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,Z1583,(R u121 (R u113 Z2525 113) 121),Z3706⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,Z980,(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,Z1177,Z2205,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z656,Z4111,Z656,Z656⟩,Z1384,Z2366,Z3424⟩,⟨Z803,Z1606,(R u113 Z2636 113),Z3854⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3978,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1032,(R u101 Z1933 101),Z2839⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4046,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1205,Z2259,(R u128 Z3291 128)⟩,⟨⟨(R u7 Z710 7),Z4127,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1430,Z2385,Z3496⟩,⟨Z864,(R u37 (R u1 Z1672 1) 37),Z2677,Z3908⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3995,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),(R u128 Z2896 128)⟩,⟨⟨Z551,Z4064,Z551,Z551⟩,Z1227,(R u37 Z2287 37),(R u128 Z3307 128)⟩,⟨⟨Z758,(R Z4143 u43 43),Z758,Z758⟩,Z1447,Z2437,Z3635⟩,⟨Z901,(R Z1787 u43 43),Z2693,(R Z3928 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,Z1865,(R Z2778 u50 50)⟩,⟨⟨(R u1 Z396 1),Z4016,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1145 7),Z2135,(R u57 Z3106 57)⟩,⟨⟨Z597,Z4095,Z597,Z597⟩,Z1328,Z2346,Z3351⟩,⟨⟨Z785,Z4163,Z785,Z785⟩,Z1588,(R u113 Z2570 113),Z3750⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1895 101),Z2806⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,Z1187,(R (R Z2220 u105 105) u123 123),(R u128 Z3198 128)⟩,⟨⟨Z687,Z4115,Z687,Z687⟩,(R (R Z1391 u89 89) u123 123),Z2370,Z3443⟩,⟨Z811,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2653,Z3896⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3982,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1051,(R u101 Z1938 101),Z2862⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,Z1212,Z2263,(R u128 Z3295 128)⟩,⟨⟨(R u7 Z723 7),Z4131,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1434,(R Z2404 u43 43),Z3506⟩,⟨Z875,Z1727,Z2681,Z3913⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3999,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1106,Z2028,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4069,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1233,(R u101 Z2304 101),(R u128 Z3311 128)⟩,⟨⟨Z764,(R Z4147 u50 50),Z764,Z764⟩,(R (R Z1472 u30 30) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R Z913 u66 66),(R Z1814 u97 97),(R u37 Z2710 37),Z3932⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
