import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483625000) (lf 286725) (lf 286725)) (lf 55528357437477) (lf 12618104419007622332438) (lf 909407)) (node (node (lf 7379454313395251101828) (lf 15436562534) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1351104630041640972) (lf 1135028616763637916) (lf 3440941)) (node (node (lf 46732801187861) (lf 138553901154406) (lf 46732801187861) (lf 46732801187861)) (lf 581699) (lf 1071984270166999206) (lf 3539297)) (node (lf 10478164980977407000588) (lf 1053962173398220994) (lf 1007735) (lf 1490951))) (node (node (node (lf 2483101701) (lf 11543273516) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 136903762043033) (lf 3416479)) (node (node (lf 1302673) (lf 15435874371) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 1585320401323032608) (lf 3547567)) (node (lf 1252013892092182534) (lf 97926681079912863791333380) (lf 1925227) (lf 3457387)) (node (lf 10805829787) (lf 15906611405) (lf 8121147495) (lf 15033171975))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 14967070875) (lf 3211543)) (node (node (lf 10805715081) (lf 1695828) (lf 10805715081) (lf 10805715081)) (lf 103915996881045) (lf 6913024035) (lf 3260747)) (node (lf 18143619751945) (lf 8486466157489704943750) (lf 68726792478765) (lf 3408249)) (node (lf 10625756950164750401552) (lf 6510223437) (lf 140754200363224) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 1491028) (lf 40133852274697) (lf 40133852274697)) (lf 792726454291169416) (lf 68725718556749) (lf 3522845)) (node (node (lf 14161240211) (lf 15435874388) (lf 14161240211) (lf 14161240211)) (lf 1126003273486385306) (lf 1603340847750348836) (lf 3539287)) (node (lf 1269787) (lf 8560262142083443769480) (lf 130307497500845) (lf 3383707)) (node (lf 3422871587) (lf 5839151123) (lf 208915598884956) (lf 12483526684)))) (node (node (node (node (lf 1106053) (lf 11274936360) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 119311441649815) (lf 17249042656)) (node (node (lf 9887797121270329483268) (lf 13423370312) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1351139264859242508) (lf 6510338135) (lf 3391797)) (node (lf 99516071190675) (lf 1630403) (lf 136904835916005) (lf 3424613)) (node (lf 121506572230805) (lf 7315529805) (lf 1007715) (lf 1597447))) (node (node (node (lf 4630618117) (lf 13892943916) (lf 4630618117) (lf 4630618117)) (lf 125905424130181) (lf 136903761928345) (lf 3547567)) (node (node (lf 1433759) (lf 16912449603) (lf 1433759) (lf 1433759)) (lf 1071953480082866342) (lf 141302345441441) (lf 3211591)) (node (lf 118207768879251) (lf 125907840311429) (lf 109412288176133265261609002) (lf 3375473)) (node (lf 14966579355) (lf 1695823) (lf 7986798679) (lf 15435874311))) (node (node (node (lf 188423) (lf 117659824472116) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 1810525) (lf 3326231)) (node (node (lf 14027071633) (lf 15034081376) (lf 14027071633) (lf 14027071633)) (lf 103366241058964) (lf 15369789603) (lf 3342673)) (node (lf 1261025489527685128) (lf 44535120453641) (lf 8389501005) (lf 3506553)) (node (lf 88521223381137) (lf 6510223377) (lf 8389615707) (lf 13892780056))) (node (node (node (lf 79791760533807327459983364) (lf 15436529766) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 105180088500219139439820828) (lf 3227941)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 139100906021045) (lf 1044961022799544484) (lf 3178845)) (node (lf 102814874558611) (lf 745539) (lf 1957999) (lf 3506559)) (node (lf 11476983971) (lf 51132995624981) (lf 139105067180221) (lf 10469629980)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 88255274414894044227608580) (lf 972895731106496662) (lf 3195139)) (node (node (lf 112710479126669) (lf 688195) (lf 112710479126669) (lf 112710479126669)) (lf 130304007577765) (lf 1008928926708908190) (lf 3522869)) (node (lf 99516071190661) (lf 46734412161093) (lf 136904835915945) (lf 3359079)) (node (lf 121508719763613) (lf 7315628109) (lf 811059) (lf 13422878792))) (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 6376104027) (lf 3195149)) (node (node (lf 1187857) (lf 13422461000) (lf 1187857) (lf 1187857)) (lf 97318457376912) (lf 9445746397716005126304) (lf 3375433)) (node (lf 118209782145171) (lf 1630279) (lf 15772442795) (lf 3482023)) (node (lf 53328528777241) (lf 909391) (lf 25233924214) (lf 16912449543))) (node (node (node (lf 1237127) (lf 136351522422836) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 68725718605909) (lf 3473689)) (node (node (lf 1543675923) (lf 15436734566) (lf 1543675923) (lf 1543675923)) (lf 1499286) (lf 8634112179769926238370) (lf 3473749)) (node (lf 119307280507017) (lf 1477224663142154248) (lf 68726792429613) (lf 3375485)) (node (lf 725166411895472272) (lf 1008921229322191048) (lf 16980599003) (lf 125354526933016))) (node (node (node (lf 92919001325701) (lf 1597626) (lf 92919001325701) (lf 92919001325701)) (lf 129205167038635) (lf 123709890977949) (lf 3375401)) (node (node (lf 15944596496389) (lf 125359358771296) (lf 15944596496389) (lf 15944596496389)) (lf 103915996946589) (lf 61029808136231) (lf 3277151)) (node (lf 1286173) (lf 1679555) (lf 7449960551) (lf 10469212167)) (node (lf 24741763391523) (lf 1531274456545771540) (lf 1153060609606910140) (lf 123155772080156)))) (node (node (node (node (lf 1597603) (lf 138549740404776) (lf 1597603) (lf 1597603)) (lf 99517413499043) (lf 136904298930391) (lf 3285391)) (node (node (lf 918820095555379332) (lf 15033172035) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709974640019669132) (lf 1585320401457348688) (lf 3440961)) (node (lf 810731505810817156) (lf 55530236715013) (lf 128108474212521) (lf 3506535)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 2056403) (lf 688135))) (node (node (node (lf 11074117765) (lf 12215287860) (lf 11074117765) (lf 11074117765)) (lf 1324080283297005574) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 5435957257) (lf 126457259802696) (lf 5435957257) (lf 5435957257)) (lf 169328347856932) (lf 6913040483) (lf 3490121)) (node (lf 7896026205551422750854) (lf 98531217821735768159698950) (lf 8389501035) (lf 3391859)) (node (lf 2214797329) (lf 1958095) (lf 140754200363224) (lf 94568200896536))) (node (node (node (lf 22541666164741) (lf 1597622) (lf 22541666164741) (lf 22541666164741)) (lf 162730472685576) (lf 68725987057749) (lf 3244315)) (node (node (lf 10403094675) (lf 16913129596) (lf 10403094675) (lf 10403094675)) (lf 138001260044443) (lf 59930162274341) (lf 3408215)) (node (lf 972865490711134356) (lf 8560262142083443769540) (lf 130307900350637) (lf 3473789)) (node (lf 1335331) (lf 5839167571) (lf 1135045110511911098) (lf 92369446043676))) (node (node (node (lf 110511187435657) (lf 1523796) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 139103322218653) (lf 3506473)) (node (node (lf 46730922074117) (lf 126459138850916) (lf 46730922074117) (lf 46730922074117)) (lf 1135011022429847708) (lf 13208400242012120989734) (lf 3440993)) (node (lf 51129505521677) (lf 1925327) (lf 202317522370640) (lf 11543085063)) (node (lf 55528357404707) (lf 1761367) (lf 1007727) (lf 138548935098396))))) (node (node (node (node (node (lf 548869) (lf 11274838056) (lf 548869) (lf 548869)) (lf 29139809902597) (lf 12618104422856248573974) (lf 1720442135784570974)) (node (node (lf 1155085) (lf 16644522104) (lf 1155085) (lf 1155085)) (lf 1351139264859291684) (lf 1826911) (lf 3457325)) (node (node (lf 46732801122309) (lf 138555109113976) (lf 46732801122309) (lf 46732801122309)) (lf 680003) (lf 1044962122311188646) (lf 3228003)) (node (lf 10478164982626875768844) (lf 1679437) (lf 974947) (lf 1491079))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 136904298930377) (lf 3449251)) (node (node (lf 1433745) (lf 15436636262) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 141302345490653) (lf 3178821)) (node (lf 10256777027746147745798) (lf 125907840344261) (lf 7449976939) (lf 3539307)) (node (lf 10805829783) (lf 14832738445) (lf 8121147479) (lf 15033491552))) (node (node (node (lf 7231862348606289805445) (lf 12080242740) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 14698569883) (lf 3227927)) (node (node (lf 11879456905) (lf 14362001487) (lf 11879456905) (lf 11879456905)) (lf 12617949348) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 10330320810210796666888) (lf 1646665) (lf 8389501029) (lf 3424633)) (node (lf 88521357631641) (lf 6510223433) (lf 2056315) (lf 13087473688))) (node (node (node (lf 40134926016521) (lf 14362787926) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957412) (lf 51132995575837) (lf 3178785)) (node (node (lf 945840594210685075) (lf 16643981396) (lf 945840594210685075) (lf 945840594210685075)) (lf 137451504222362) (lf 130307766132901) (lf 3359067)) (node (lf 155033018785810) (lf 8560262142083443753096) (lf 139104127393965) (lf 3408255)) (node (lf 11208532131) (lf 14698602707) (lf 1711436586065690716) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 118211661586583) (lf 17249009888)) (node (node (lf 86321394720901) (lf 1695811) (lf 86321394720901) (lf 86321394720901)) (lf 95119232770189) (lf 6376087639) (lf 3424565)) (node (lf 99516339626131) (lf 1728707) (lf 128108608659657) (lf 3457381)) (node (lf 121506572230797) (lf 5436448781) (lf 1007699) (lf 1105987))) (node (node (node (lf 2483200005) (lf 11543412780) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 1117015867454570696) (lf 3178761)) (node (node (lf 1695903) (lf 16913031292) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 141302345375905) (lf 3227975)) (node (lf 100615985504407) (lf 1026932878649893058) (lf 16040960235) (lf 3408241)) (node (lf 1318945) (lf 663631) (lf 2039929) (lf 15436144742))) (node (node (node (lf 319495) (lf 123157382692916) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 53332555817045) (lf 3375385)) (node (node (lf 14027202705) (lf 15301640271) (lf 14027202705) (lf 14027202705)) (lf 103366241058964) (lf 15772475619) (lf 3375445)) (node (lf 1261025489527668744) (lf 44535120437257) (lf 8389500973) (lf 3539321)) (node (lf 123705863938201) (lf 101553310987325458780586000) (lf 1007723) (lf 10201235480))) (node (node (node (lf 79791760605864921497911300) (lf 16644489336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 163830185680930) (lf 105181121531399715726917660) (lf 3211559)) (node (node (lf 29139004465171) (lf 126458199326806) (lf 29139004465171) (lf 29139004465171)) (lf 103916399599773) (lf 1062975421309026468) (lf 3277149)) (node (lf 120409073885339) (lf 876611) (lf 7449960551) (lf 3539327)) (node (lf 15235113123) (lf 46734814781461) (lf 141304224653533) (lf 13892812828)))) (node (node (node (node (lf 1335431) (lf 125355600674856) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 999917878962077846) (lf 3227907)) (node (node (lf 95118293049477) (lf 1597524) (lf 95118293049477) (lf 95118293049477)) (lf 6936768500368374268044) (lf 1004422578034032798) (lf 3350935)) (node (lf 99516339626117) (lf 55530505183301) (lf 128108608430249) (lf 3408231)) (node (lf 121508719730837) (lf 7315496973) (lf 679987) (lf 1695751))) (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 6241869907) (lf 3162383)) (node (node (lf 1140957193) (lf 117661166649416) (lf 1140957193) (lf 1140957193)) (lf 3557187619) (lf 9445746397715736690848) (lf 3408201)) (node (lf 118209782210711) (lf 56630687899719) (lf 9224444023324234498218) (lf 3506545)) (node (lf 2214830097) (lf 1712335) (lf 25233924214) (lf 16912539772))) (node (node (node (lf 1368199) (lf 138550545711156) (lf 1368199) (lf 1368199)) (lf 1333088032240467976) (lf 51133398294557) (lf 3490073)) (node (node (lf 1812127763) (lf 16643981391) (lf 1812127763) (lf 1812127763)) (lf 12282282134) (lf 1876069) (lf 3490133)) (node (lf 119307817394325) (lf 1477224663142137864) (lf 59930162339885) (lf 3391869)) (node (lf 1008894837821505688) (lf 941365585509941392) (lf 16980598971) (lf 126454038577176))) (node (node (node (lf 110511187370117) (lf 13423296584) (lf 110511187370117) (lf 110511187370117)) (lf 102816082649251) (lf 139103053766813) (lf 3408169)) (node (node (lf 29139004497941) (lf 126458870415456) (lf 29139004497941) (lf 29139004497941)) (lf 139100905971885) (lf 13208400242012121219142) (lf 3342687)) (node (lf 51129505521691) (lf 1794253) (lf 131407344877774) (lf 10470088732)) (node (lf 29139809902627) (lf 1531270608053633044) (lf 1153060609606779068) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 98967589650476) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 123709622509721) (lf 3318163)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 1585320401457348640) (lf 3473729)) (node (lf 810733705035423876) (lf 55531042086981) (lf 136904835670185) (lf 3539303)) (node (lf 8117414157133615939724) (lf 14832738501) (lf 1859795) (lf 1106004))) (node (node (node (lf 13221601413) (lf 12483723316) (lf 13221601413) (lf 13221601413)) (lf 1324114368157466630) (lf 14832853203) (lf 3326223)) (node (node (lf 5436088337) (lf 136352864600136) (lf 5436088337) (lf 5436088337)) (lf 169328347856916) (lf 7181475939) (lf 3539273)) (node (lf 1253401) (lf 127008023060679) (lf 7315742765) (lf 3473779)) (node (lf 53328528744465) (lf 1712209) (lf 17181909224) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 13423263816) (lf 40133852209157) (lf 40133852209157)) (lf 162730472669192) (lf 53332555767837) (lf 3277083)) (node (node (lf 14161191059) (lf 14362001492) (lf 14161191059) (lf 14161191059)) (lf 103366643761306) (lf 1603340847750594628) (lf 3424599)) (node (lf 972861642219094152) (lf 7969930299079227113608) (lf 139104127639725) (lf 3506557)) (node (lf 2617548835) (lf 6107603027) (lf 2072701) (lf 94568469331996))) (node (node (node (lf 110512261243017) (lf 14362820694) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064422562) (lf 139103053652125) (lf 3522857)) (node (node (lf 46732801155093) (lf 136354743648356) (lf 46732801155093) (lf 46732801155093)) (lf 2621472) (lf 128108608643239) (lf 3473761)) (node (lf 10477894764999764770828) (lf 1794243) (lf 24696963180) (lf 11543830572)) (node (lf 55528894275619) (lf 52232641372183) (lf 1007711) (lf 94569274638376))))) (node (node (node (node (node (lf 548883) (lf 13087604776) (lf 548883) (lf 548883)) (lf 55528894308389) (lf 103367511432038389123694614) (lf 141304224751841)) (node (node (lf 24740957921293) (lf 16912957564) (lf 24740957921293) (lf 24740957921293)) (lf 11068532857727317475340) (lf 53332690034775) (lf 3522861)) (node (lf 83418980732527781374738436) (lf 811075) (lf 1071984270166769830) (lf 3375461)) (node (lf 88521223397525) (lf 5436448837) (lf 974931) (lf 1523719))) (node (node (node (lf 1409392645) (lf 109962706092076) (lf 1409392645) (lf 1409392645)) (lf 99517145063557) (lf 123709622395033) (lf 3482023)) (node (node (lf 1695889) (lf 16643981379) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 141302345490593) (lf 3227973)) (node (lf 1252047976952643590) (lf 112713432342661) (lf 7315742819) (lf 3195245)) (node (lf 14966595743) (lf 15906480269) (lf 974951) (lf 15301640199))) (node (node (node (lf 1105927) (lf 13893009460) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 16846119067) (lf 3277079)) (node (node (lf 14026940553) (lf 14362992726) (lf 14026940553) (lf 14026940553)) (lf 12617949332) (lf 15504023779) (lf 3178833)) (node (lf 1261025489527685140) (lf 44535120453701) (lf 7315693645) (lf 3449251)) (node (lf 123705863954589) (lf 53331750363153) (lf 1024123) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 15033876576) (lf 40134926082057) (lf 40134926082057)) (lf 1044928033423917192) (lf 68725718556701) (lf 3277089)) (node (node (lf 1220629) (lf 16912449620) (lf 1220629) (lf 1220629)) (lf 103916399665325) (lf 1062977070778040516) (lf 3391835)) (node (lf 155037179535378) (lf 630851) (lf 1067481769849749676) (lf 3441023)) (node (lf 11476967587) (lf 14430134419) (lf 208915598770268) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 11274977320) (lf 1335429) (lf 1335429)) (lf 55528894275589) (lf 999917878962176198) (lf 3162371)) (node (node (lf 95117487743109) (lf 1597519) (lf 95117487743109) (lf 95117487743109)) (lf 130303739125925) (lf 12913153249393756520526) (lf 3473717)) (node (lf 86321931657349) (lf 1859779) (lf 128108608659625) (lf 3506533)) (node (lf 103914654638229) (lf 6241755205) (lf 1007667) (lf 1597575))) (node (node (node (lf 4630683653) (lf 117659287601196) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 1008925627905540248) (lf 3227913)) (node (node (lf 1695919) (lf 13422420040) (lf 1695919) (lf 1695919)) (lf 97318390276241) (lf 9445746397716005191888) (lf 3260743)) (node (lf 118209782161559) (lf 918844288368394372) (lf 15906726059) (lf 3441009)) (node (lf 18143888220177) (lf 647239) (lf 25233924214) (lf 16643981319))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (lf 8486322024707362447494) (lf 68725987057755) (lf 3408153)) (node (node (lf 7674638256168252833928) (lf 15302516836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282282134) (lf 15504007331) (lf 3391829)) (node (lf 119307280507029) (lf 1477224663142154308) (lf 7315497005) (lf 3187075)) (node (lf 123705863938193) (lf 123709085556937) (lf 1007707) (lf 117657945423896))) (node (node (node (lf 84122371432581) (lf 16912924796) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 105181121531399715324264476) (lf 3227943)) (node (node (lf 46731190509587) (lf 136353804124246) (lf 46731190509587) (lf 46731190509587)) (lf 139100906021037) (lf 1062977070777794724) (lf 3342685)) (node (lf 981871590655615122) (lf 12175328519692063703106) (lf 909419) (lf 10200743943)) (node (lf 1017906985415508131) (lf 51132995510293) (lf 139104127525053) (lf 10469670940)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 999917328870719638) (lf 3252619)) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (lf 8707709976289488486564) (lf 1843297) (lf 3375425)) (node (lf 702645114753925252) (lf 55531042054213) (lf 136904835899593) (lf 3424615)) (node (lf 6936696433977169445004) (lf 14027432133) (lf 13651140118577370775602) (lf 1105999))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 8255152219) (lf 3211535)) (node (node (lf 2214731789) (lf 123158724870216) (lf 2214731789) (lf 2214731789)) (lf 3557187603) (lf 9445746396616225063072) (lf 3424585)) (node (lf 6715326495144419672198) (lf 98530627489893313900199942) (lf 1941613) (lf 3539313)) (node (lf 53328528777233) (lf 1695943) (lf 3080313) (lf 85772107743256))) (node (node (node (lf 1630343) (lf 1523894) (lf 1630343) (lf 1630343)) (lf 162730472685604) (lf 68725718605853) (lf 3522841)) (node (node (lf 3422740499) (lf 16644694136) (lf 3422740499) (lf 3422740499)) (lf 12282282134) (lf 59930162520133) (lf 3539285)) (node (lf 720660063086346376) (lf 128107668906183) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 1008894837821505680) (lf 1008921229322190992) (lf 16846250171) (lf 136349643374616))) (node (node (node (lf 110512261111941) (lf 1523791) (lf 110512261111941) (lf 110512261111941)) (lf 129205167055019) (lf 139103322218701) (lf 3424553)) (node (node (lf 46731190542357) (lf 136354475212896) (lf 46731190542357) (lf 46731190542357)) (lf 139100905971869) (lf 13208400242012121219110) (lf 3375457)) (node (lf 18143888187405) (lf 1925325) (lf 131407344681134) (lf 11274616839)) (node (lf 55528088969251) (lf 12544200348022960848916) (lf 1139548160517701820) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 12215222316) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 136903762043081) (lf 3326211)) (node (node (lf 148439304372230) (lf 15301640259) (lf 148439304372230) (lf 148439304372230)) (lf 11879702699) (lf 12986944728738600452128) (lf 3506497)) (node (lf 1237015) (lf 55531042021381) (lf 1117020816129425576) (lf 3359083)) (node (lf 8117414155484147122316) (lf 15906480325) (lf 16779067602) (lf 14362001415))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 16846135515) (lf 3178773)) (node (node (lf 9731940489) (lf 138551887888456) (lf 9731940489) (lf 9731940489)) (lf 1387137825643986964) (lf 6778806307) (lf 3195211)) (node (lf 13745439023113) (lf 7896134315035445444742) (lf 68726792478821) (lf 3252619)) (node (lf 6509830169) (lf 53331750395977) (lf 17181909208) (lf 12215058456))) (node (node (node (lf 40134925950981) (lf 1491023) (lf 40134925950981) (lf 40134925950981)) (lf 128104447402149) (lf 68725987057741) (lf 3391773)) (node (node (lf 10403111059) (lf 15033172052) (lf 10403111059) (lf 10403111059)) (lf 137451571470506) (lf 1603340847750594596) (lf 3473751)) (node (lf 972865490711134344) (lf 8560226109437932765320) (lf 139104127590605) (lf 3539325)) (node (lf 2885984291) (lf 5704933395) (lf 1711436586065690716) (lf 98966515908636))) (node (node (node (lf 6198790635083801870468) (lf 15033909344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 1135030266232520908) (lf 3195179)) (node (node (lf 29139004465157) (lf 138553766936676) (lf 29139004465157) (lf 29139004465157)) (lf 1597507) (lf 128108608413863) (lf 3490145)) (node (lf 85837127537679366701088780) (lf 1925315) (lf 24696963152) (lf 12080021511)) (node (lf 29140078370853) (lf 12618104422856248672326) (lf 974959) (lf 98967321215016))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 119311441748119) (lf 17249042680)) (node (node (lf 9887797112474236461060) (lf 13422362691) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1351139264859291660) (lf 6510338139) (lf 3375413)) (node (lf 86321931657363) (lf 1614019) (lf 1071983720075411622) (lf 3391845)) (node (lf 121506840682651) (lf 6241787981) (lf 974899) (lf 1523847))) (node (node (node (lf 2483134469) (lf 11543371820) (lf 2483134469) (lf 2483134469)) (lf 125906229469349) (lf 136904298930329) (lf 3514795)) (node (node (lf 1302663) (lf 16644595832) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 141302345474265) (lf 3342661)) (node (lf 100615582834835) (lf 125907571875973) (lf 7449960547) (lf 3285391)) (node (lf 10671579287) (lf 8707854109071898083468) (lf 974935) (lf 15301927012))) (node (node (node (lf 73735) (lf 12080283700) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 9224371956933029675162) (lf 3293463)) (node (node (lf 11879587985) (lf 15033172047) (lf 11879587985) (lf 11879587985)) (lf 12148048020) (lf 15772459235) (lf 3244369)) (node (lf 1261021641035644936) (lf 40136939708425) (lf 7315693613) (lf 3473785)) (node (lf 123705863954585) (lf 5436416017) (lf 8389615723) (lf 10201194520))) (node (node (node (lf 79790579942186610048679940) (lf 15302312036) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1044931881915941000) (lf 68725718491165) (lf 3195173)) (node (node (lf 29138736029715) (lf 123159664394326) (lf 29138736029715) (lf 29138736029715)) (lf 103916399665309) (lf 1062977070778040484) (lf 3440987)) (node (lf 102815008792731) (lf 745549) (lf 1135037413930401964) (lf 3473791)) (node (lf 15235063971) (lf 981902380672499858) (lf 141304224768237) (lf 109961632350236)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 999917878962176150) (lf 3187075)) (node (node (lf 95118293082253) (lf 1695939) (lf 95118293082253) (lf 95118293082253)) (lf 130303739125901) (lf 123710025195735) (lf 3506485)) (node (lf 99516339658901) (lf 1613893) (lf 136904835915977) (lf 3539301)) (node (lf 121506840682645) (lf 5167947789) (lf 811091) (lf 13422362631))) (node (node (node (lf 4630814725) (lf 123156845821996) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 1794139) (lf 3178765)) (node (node (lf 927837191354318982) (lf 13893173320) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318457409680) (lf 8302034753247350751392) (lf 3342663)) (node (lf 100615985488019) (lf 1026932878448541828) (lf 16040943787) (lf 3457393)) (node (lf 2214830105) (lf 778319) (lf 25233924214) (lf 16644104312))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 53332555816989) (lf 3424537)) (node (node (lf 1204243) (lf 15435874383) (lf 1204243) (lf 1204243)) (lf 1499302) (lf 15772442787) (lf 3424597)) (node (lf 119307817394327) (lf 1477220814650114056) (lf 68726792429645) (lf 3219847)) (node (lf 123705863905425) (lf 123709085524113) (lf 16980599019) (lf 123155503644696))) (node (node (node (lf 92918464454789) (lf 1523779) (lf 92918464454789) (lf 92918464454789)) (lf 102815948431523) (lf 139103322218715) (lf 3309863)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 139100906021021) (lf 1892455) (lf 3211615)) (node (lf 981886983952621714) (lf 1695949) (lf 909415) (lf 10201653272)) (node (lf 1351717) (lf 1531274456545771588) (lf 1153060609606910172) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 123709622509769) (lf 3260675)) (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 53332555735073) (lf 3408193)) (node (lf 810733705035423890) (lf 46734143692805) (lf 136904835899561) (lf 3457383)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 2056419) (lf 1695879))) (node (node (node (lf 10000375941) (lf 138550008840236) (lf 10000375941) (lf 10000375941)) (lf 56627600613411) (lf 6107586587) (lf 3244303)) (node (node (lf 2214731785) (lf 125357748158536) (lf 2214731785) (lf 2214731785)) (lf 1482805) (lf 1859683) (lf 3457353)) (node (lf 7895918115861830975622) (lf 98531217785703672605851654) (lf 7315742821) (lf 3359091)) (node (lf 6509830173) (lf 1827023) (lf 141303956185305) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 1491011) (lf 1122313) (lf 1122313)) (lf 1333088032240467976) (lf 53332555767885) (lf 3195163)) (node (node (lf 10134659219) (lf 16912449615) (lf 10134659219) (lf 10134659219)) (lf 12282282134) (lf 59930162520101) (lf 3359063)) (node (lf 7969714099905612644488) (lf 128106595147913) (lf 139104127639781) (lf 3441021)) (node (lf 1008894837687255184) (lf 1728595) (lf 16846119099) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 1695930) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022243) (lf 123709890863261) (lf 3457321)) (node (node (lf 29138736029701) (lf 138553498501216) (lf 29138736029701) (lf 29138736029701)) (lf 139100905906333) (lf 13208400238163494748198) (lf 3408225)) (node (lf 51129505521685) (lf 1794255) (lf 7449976913) (lf 11275395112)) (node (lf 29140078338083) (lf 1531274456545656852) (lf 1153060608667254972) (lf 136349911810076)))) (node (node (node (node (lf 1409359877) (lf 12483657772) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 119311441666201) (lf 3350935)) (node (node (lf 1187975) (lf 15302418532) (lf 1187975) (lf 1187975)) (lf 11879702695) (lf 1585320401457250336) (lf 3522881)) (node (lf 47830433718291) (lf 97926090784102505085681668) (lf 1049465172316979368) (lf 3391851)) (node (lf 8117414157133615890572) (lf 13758931085) (lf 991351) (lf 14362402902))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 14832853147) (lf 3227925)) (node (node (lf 11879456909) (lf 688207) (lf 11879456909) (lf 11879456909)) (lf 169328347742228) (lf 7181492323) (lf 3244363)) (node (lf 18143619768329) (lf 8486430125394151096454) (lf 59930565189677) (lf 3375481)) (node (lf 6509830161) (lf 5436448841) (lf 16712007896) (lf 12483493912))) (node (node (node (lf 22541666230281) (lf 1695926) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 68725987057693) (lf 3440925)) (node (node (lf 14161207443) (lf 15301640276) (lf 14161207443) (lf 14161207443)) (lf 137451571470490) (lf 1603336999258325028) (lf 3490135)) (node (lf 972865490711117960) (lf 8560262138234951729288) (lf 139104127590573) (lf 3359103)) (node (lf 3422855203) (lf 6107619411) (lf 208915598884972) (lf 12215091228))) (node (node (node (lf 7379382255801213173892) (lf 15302344804) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 59926403915789) (lf 1008927827197264028) (lf 3391789)) (node (node (lf 46731190509573) (lf 136354877866086) (lf 46731190509573) (lf 46731190509573)) (lf 565315) (lf 1071984270166999238) (lf 3514795)) (node (lf 10478164982626875818004) (lf 1925339) (lf 24696946768) (lf 12080701492)) (node (lf 24741763391493) (lf 12618104422856248672278) (lf 974943) (lf 12215189544))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8c2484ac592521d42561c9290ce12b0615d893d927a0fc2361c5b10e821d5436681011536242a1b6c6c306d92afe17282c8957b18242de4abb840a096a55cc149156f28ac17d4ab5829624fe49f82ba956714d42fa4a118a8628442da4ab18df21282557c58d0b22178c556c70b09b92aae1ec831507e6265c26d4aa985ce0b0a553c4290a3601ec1af4aa58ad6245a551c4bf0982245a550c45907e12a7e11a82d294c30c545304a9d857a2a6e2c983f093271b5c3384677932619da54cc5e3152f27b41f84a95883216f2549c23504b12a462ef899f92be15fa385c99f0e1519562a185de8c9f1d1432746298c52195231ac63501392a3e1998a8d897213ca545ca1d0b652a2628785b8950f025c14c49ad935a19da542c4230b791896312867695070274362874d0c652a062b18a3094ff06dc53a4a7d83c60b3a1cbc399072e17da53dc5a307b216cc4be83f094f3249c12d46758e8a19d253bc22d059129d631185b4948f03d45234a73823a0b42493c9270ce929c61e184a094df04c416946bf8d7e0db2536c983149129ae0de8a6980ca096c533c14b14cb19dc398865094c7262c3394a618972136a506c5cf0b2e283252fc599025a104252ec4290b7d296e18a84e094b308d412a4a5780ae096a52ac1bd028905be06e816e94a70404528c45b1491293e2a384dc949b137c2c783f294970c544974a49862a0fda523c1b1147d291618783f69487108c520c5150b7128fe032814a947b109c2de4a3b825a0b4251cc097033d28de07d83f2946b16842d9490b921616c2519c23d059d1b0648585b48c331bac1b686190d8128c604b829a82df069c0b74a2f8b6a05143a486538dfe194a48dc597098e246c2f74a2d864e13a2515c9270c9d24e617682710531071e0e3893894530f0c1a84a27825a0b4a512c4c50676142c28141d78a1e075a511c4db09c212e41058205106614443fd490b92160aea510c4dd0b12177a50fc1bd12ca177a50ec90b0571286e07d82be943316a42b784890afa0ff439486d78ec21b5a50bc0d9142b10fc0b6460f8176096c04e86330c1e198c36281c100ca0f2a509c5431225284648785de941f031c057463d800e0414306874d0c79283627f8503054e15d2505c48f07c61032504c1ef0571281e09689a6940b12e426e4a038e9e1842500c3c90afd27fe3a2875693fb14ac2ba82a505b9075e19d89a70b36140a0e9c1d30142075a220c1a9088212424fdc3d907fd27e61a780b9069927de07d82bb13eb164c1f949f38b3e16c24f8c5890b1a137c491c923057127be428820511f527b63ab86cf8e8a1b3a0eac1a303a927ae2c685e093d3279405789e782ce0b7a4f2c26d05b9278e1ed845107e927862b7857893bf165c2fa49dd931a15fa35ec6bd06d9276e2e285de93b3089c16346218c421b341f949d78c1617ca4eac26f05c1274e2c385b093a315bc2be49cf855602ba4e6c2ef0be5272e12082cc8b83146c2e049c982160b124b6c45909411c464b68710938f090405749c5927a0fca2e0c4290b81270e10b82649383131427249bf843226e232ec7550cb926f61ce839b0bdd26ee10f89b985e60b0a4dbc42712f126ae15f868993561a224dac425083e237449788e6936726441af836106460f52356c6450e4e1ab24d8c56f09e926be38585af135b18943a349ab8c4226a634b82fa934f0cec20846238e86188c34c82fa934b17142a885de8d3f1a7c17d49a38b1617820eac4ab03a926862a5890d851224342ef499f8e621d624cec4b909bd266e00d8999860e0c241af49978e161cc43684995847a0b324c9c6250d1926461d983b506c119863148660921b1d64341c7310d051c1e4868706931f15fc270898d8e56262e3aa87068c8f0854161461b8c36191a4c4c36106be0e5419749878c461be2497c3d907e51a7e34f892f0b5d195e3a786568cff1d5433f46818d021a2a4c2c10905891a063a28680930712844b0c9610d9926062af85f092ff242434b467d8e9e19f24bec91d0e81224e449801a92f7210411388b692f318142e049778852238a4bac79b118202ba384c7450e1121c64388787003525ce214841f11d925c628c822704c925be28485b892db1d84394496b8ad625a604e836d0c6a1d3c35e49678a1216ea4b2c92d05f51bf637f86fc92c7126c3a9c75312c31d5437b495f92561caa4aec6250e5e25324adc57b0c0625663af87288e2b1d1438a49578a2e139a4aac45b036e126a3afc7610ebd254e2e9859c92a31d143a1494f898a14342804135834e037409a494d8ade15ea4a5c1af05f5252634f86030c521daa4a3c243059d25163b289438e8a1b6a4a0c6290d2124fe34487550c9924f6313868e927711942f04939839e02ba39bc7370b2918ae0f784e680d7027403586330e9a18aa49bc08f053518ee357861f813a187c31d493588be126a499c1fd057124c610582b8925f18a43a546d3922a1d5a313c6270da524b634b892b8eaa1d4a494c7610e21249e3a28698924b001c04e86110e9e18d230ac0070c27185430949238d1a2486398870a923f18a434f491d8eaa1b3248dc46f08ea0e0248cc0e50591245e003836d0c261cf435f49158c461a2a489c5df122316bc487c753121b1d543a0490b8e8224263aa8688920f07340e280ae920b21cc43f8879062a0fba1bec37d0035) (ReplayFast.packedGroup 6 0x40c48b49458c0625141fe498f8a8e0f0c4c74b65862a137a5b1c44b08ae0db25b0c03d09c62d7e53e823296bb120c1dd84b096b7262c395894c96b30f141de8b4296af1ccc37e84a096ab15b435e4b53898a1adc38e857f0afa14d42b484e509fe0c3c198834c96a310745a7c50f0b7d2d3630b86ab066d2d2e35a872c969312e427b4a41883a29025a3c31514992d1607a87f8807300e40cf489b801e226a449c00f11252d0e24389689683017c0dd814a967f019412d4b3d802e1c9a59dc3dd07e12ce600c8017001e1cea59bc019002e1cea59ac11302161d1244fc877113d2cce07d82ba9663151c52d4b2f8a1e10742dc4b2d892a182244fcaa3113d2ac61e08968954717cc2fb85cf0ba2158c00749e9837a27a24fec6b50dfa27a603283c3147e24de1a983ed094122ae0328a5b14c6096a453c1ef123122360d8845b111a291a451c8ef083a22f244fc5f30bee173c2e885631137006400b8870912f006400b872e8edf00643b748938032005c3a2488f87ee128418783bb06c522361e1864f156122261d6863b0671216628787f4907f0bec411ca2b0295201622f81b702fd1f96404880312491f0e44c88c70f4224923d5c53912d11c0e175893685fb0bf438189248f4f0ab41558b168f3f09bc58d80188f372c3c00b44478bae111a3cac28f051a010a3c8c2b3056a18523c6c16705b51e2625e87368ef7150c40947778fb208143f94773918209bc138800f0edf005c3aa409984da09bc38f80ae807700ec04c476185d627a200dc7a300351d3e3d9874e8e9b1dbc3a647458f5e1d1239ec7830e791cee3bf873a8eab1e6c44947398f3e1ce2398c7ab0e611cbe3b9872e8e4f1e9c39347258eee1c92391c77b0e451c863c8872087031e5c1c047038f2a1c0a349c0450d250c2602a830885fb1e2c17e4341876a0d0219ec3b506790cfe1da833e8e3f1e5c38f4339875a0ce219bc3ad066d0cd61d6833486730c0419c433786020cda19ac30106690e063c68380803300641c0400f801e0e0200bc0170701006e44d801a8e9f22ac00d474d8f86006a3a2c8a700351cf642c801a8e7720fc00d4739912e006a398c8a300351cbe3f2801a8e4f227c00d4725900a006a391c82300351c86444801a8e3f223c00d4703911a006a349c78900350dee1bd801a86130c2400d42fd85fa006a185c30b00350dc61b8801a860f0c1c00d430d861a006a30ec6930c3919263498648800f1c9c00344c38e7a130a336c73d0cd919a639e86688c871cf4321463f8e7a18fa355c73d0d551af63a786bc8c231d3c30846a18e9e1c92318c74f0c6102763a6809c8cf71a8433d46858d421a1235ac7450d691bfe3aa87028dc71d5437146338eaa18ca36fc6ff0dbd1ae637f86b88dcb1cc4372471d8e621cba38bc7310e2d1ade39886b68a531d8429446378ec218da2cac73b0b291c0e39c85948a531c7429446e78e4614a2372c7210a511b8e38f852889871c0c26144398dce10e231bc6e3087118ce3728438813b18cc04e46178c6e0272003c617000d187630e80068c1f0eac3074999860a2a8a4c4c3b913f924e64cc898880d7011c035491b861a246a0ebc41d03ad07562ad8938819303240ea497180f625c211dc04b047508e602582388243012409044c3860a130a190c2ff064112361d7848c863f0bfc18f4069808e01a2033c04700cd0ce60268338866f013419b4335809a0cd21e5c3ab07950496024812482470124091432d860e0cb2040c04f010101f6027807c80ff013c03f43d387660f4a1eac3b307a90f461d983d0826f014409b413980a204e2126c0530499092e029824a8493014c1244491876e12421f3c30b07cd0cae183832a8ae70ee42b94575877215d2268c30d09a1124e1db849286830c241a0433d86120cf219fc309067d285e0c48a1688830edc220413580a204d2595c56f165312e427a4b27867613fa31cc6390139280e0038a030c812b5e2328ad6964b0ad415982030c292c8e05d857c8c2318440034b218b22137258fc4dd0b220af239bc7610e6d2c7613782dc9637175416e4613800e184c32c46cd82660b42348c74b0e821a843aa86910d9a2a6e54d82ba87470e841d18296952f2a5c2f04b19825a104a58bc0af162b0144589c05305992c461758b0f8baa09c416e4b0d8f6e08143e84b0b82da0b7a584c48b12d12c1e1f583ee8cc7198c04e4b0589320d141fe4b03898a141a331c6330e9a198a580c56f11012b5e0808ad695ff0edc1d984b295fb17142f046678e9e199a57dc33b082512061b7837709012be602b81568c731c9c31c4af7840a20c221ec43d087e0b7a57ac87d091221ea579c08f03292bc607d87b4865f0c1c1974aef840a2a2a4bec3d912fa16c2576c2bd0cee0952575c30f09d92ba6049822105310fae2c783eb09bd2b9e094840e95cb0f641f849c785a20b3c09589c68d1717143454ae3821a057a570c20b03fa204a56fc6d70e7d2b761ec840095b7131427f4ad98b0e16145604ad78d160aea56ac5c50b3e27fe48885e08d171a2c4ff85e095a70474241840e95a308a42734acf842609bc1494acd84de07b2242c3df090a0ff2565c08f0392067a306c74d0c1a001a352c73d0d492b262d185ac8e8715f43a187450e59261e08e84008c5b1cf4316497d92fa0fba36dc49b130e1b6a563c4110826)) (q (ReplayFast.packedGroup 6 0x21fc1008b750af62cfc12a84dd110215a443982350b1e2e84283833106760d5443d84b515ea0ff258fc8770b6a1d2c3a08941123a262c2f98c03107603ec3608a1b0b2607bc10281fd17fa28dc43f881f10fa0c3c58f891b09d5300e17a816f0fc106b602f81ad029530062d189fa97ff173c2e88b3897fb06f453a40bf817e075a58fc5350abe21fc1028b1e97f71e4435f4bf983ea13725fbc10b022621c205fc7bf017e20ec4f9874b0c5203ec5e7894110ea21bc3c28bf39666286c5c9c2b3056a080c49240bf8f7e27cc3a5891f17261efc4f9874b0cf602fc0728bf305912fd654f825497e707bc12d814114e902fe2d5860b092a27cc3a58629179e1d1c38e8741123a19ec39f875f10ea1e1430b88550d4a2fcc05f816f835e29d205fc8770a6a17d42e885cf11360e0c2e1878510ea18d42cf886f0fc21ba4301856f0ada220435e83db07e60c3c5ed80bf103e151c43f832113be07bc59f40bf817e025c0b782d697e715fc2bd8be30ade185c30f866d0d920f2c5f8c065167e09640ed823a96ab15fc5aa83c90c692fbe12a802104b12fb608581130e992fae225849a97d312542d5860a97cf0124023814897cb0eac1d8857c97c70e1c1c283f697c30c2c186859c97bf0eac1d7849e97bb0c844974bdb80b200bc12d4bd98782115c24c438d87e20e341f946e9979a027431c86e90de212341ec892f07e20e342354bd7805e18443354bd5979a12325e9c30305fe0fca124c50b04912f462af85f4979f017c0dc814a979b0f6c21883f0979712543054bc987b6112c2438636978f0f641ee8a0302492f1604e86350d4618441ee83f107e60e341904bc387620ebc3014bc183ea12f41f58736977f2d5429d854d0d792d562bf857b07822d525decba909c20c6c35e49df93be13aa0ebc1d710012ee64058bb897771d9c38b84f29773003c00c80170e49075e0eb888493d306f44f44bb78362116c5abc3c316ad2ed65b9857c97670f0c5364bb188462d3a5d7c2c503c600f4085874e975b19b411d41d783ae220a5d5c56f0b4a180a5d4c537097613725d3c3db08960fc25d2c56d0a6e15ea4adc6fd0cf10c8e191850b09c909ee2b7895a817f08d4123824504aa09ec0f78295053202fc1584ba38b4e23b25d0c4dd04aa12dc11a8500973b173c2ab85f483af075c43c4b9992fe0ae23b7c00f0edd293e17a85f283af1efc0eb8a4e9707137c387870d1282189c15e8593146d2dd62fb853512992bde11a8a6b823a0b5a511c3d916e1225e00788968c5707f457b460f8d1e189c51b41d783ae03ec3158a6b16ea06f40d7878510fe1f841028a67103e286c2a3868d0c4a1a0c490871d0512288c2bf838f0c1d2df60248047028d29ae07d851510e601945358a670fc206bc55b8a3e8c57075c07d862b16ea06f40d7887d10fe1f841028a670b72207c2118a1b0a8e21cc346892114b52dd643f8205135518ae0eb80fb0c5606f40d7887d0fc216e4211887300ca299c535c81f03fa286c33b825a94cf0bdc44f462b973a157c2f789ab0b2e18aa208cb750821075e30280fb0f0a21bc43a887d037a2e740eb8af510f6169c5be83d9023e2e0c533887f173e2e62533c5a7037a08145338a6b00b2017c30b86ab0f22185415e8aed0d0e08dc36b833707f92e0e0de82f71705075e0de887510de1e1407d83f903ae2e7c43f820514ce29ac02c805f10e6143c44084b90ade169430b86ab0f220cd415e84f30e2e1a325cfc5150a1221cc4408a458ade27f20ebc0fb037a2e740eb887f1732157c17b89ab05f61f840f7869708b613b448e8a44973b207c5cdc1fd1355075e0de887510de1e1407d8a6700b2017c0eb89d18f22185a0ebc0fb037a299c02b820514d621cc20e82bd15da1a3c34682350ca6189c490871d14aa293408e830f03ae0d8c44083bb13a1299e5338aba973321dc2af85f50b2e173c2e884e509ce226c0f7832314d621ca5cac61d0d91291e07a845b148e193448e8a48949f293c5ca4b978ade0ccc2d483d90d761b8438d8351069e0ff420084f3077e0c5c245811f13312e2633d8629171105be0b7819a972b1efc42a883b0b7a2e5434b8699123a193c33a8b8900ca21cc211841d10fa21ec5b083d905ea2dc43f04b9596c22e4e17a8b9185f606bc3f04b618b76227c2fb82c316c20b125c7c1bd05f52e362ae85571673211459c4b8b840213725c4c25b04b207bc11a82c705a6039408e8146970f035c09b4b85837a06bc3f84b37908a17cc2e885cf0bee2a8c2b18b369703217c00c800f002e1cf2527c6050f7e215441d887d037a293c43d8af50b4e2e0417a82fb0fc21a7422d86fd09352e0e17d87e10d2e24745b84b81858a03945bfca7316fb0f6452a83ff16f31b5c3254a4f8c0a21f40de8b79110215bc4fe887316da21fc25c8a4f05e60bec40f86970402151c4c584dc949f220425c82c3058a07bc072803d149e0b425bdc1e30495293e08e813114aa21c432689bf1316293c40f49fd878615f439a872d0e6618a44fe4b7990fa06f45a8887313d327a417d4b77931a15ea5bac133092210325abcb570af92dce37e873296e303d422d83f096df131428484e696db145420e85be93d31a7437e86990d6a193c4f44b6b864e1392153c4ff0a060a9c2ba42498676131451284ff054e15d4124852b03c6139a5b4c0ef16cf) (ReplayFast.packedGroup 6 0x29940a44caf844a08544384b7389422dcc2bf4cad8d6e1bea650cca105f532ae43b85570aba226a654c92704b1329e262850294f329e417d4ca58a3616fa651c1ab02bd328638e869a904724b42ef402181ee26ac17d80211045327e327814a99330a8c64c4c9d841a0af264dc16905bd32660f48278992b0c5425c85a906662aac49786cb0da224a435b84f30aee0d32078c0f11032146c45e851711fa144448084b91929325e10f82e5058532562d2856f035e03d417d8c938d2a1a6434d89290c9e1c74279814b19230d242be4251921224744fb40f181e216dc64688bd0a1e145448088fd035e12e42b7886d0b4a323445e80f519220b4408e81431296015c25c86950d2e1a6c494898b0e3a13cc2be833107760944187835a992316942b7864b125213d4618886c81e303c447e8515117a3236646869d12951aee326891d0c961b5c31480f50b520f641998ae5125e0e3456e8453062e047c4cc86ba954b266455240f191ae22a43d880f11202143c45e8b83991a1c345c186d50c5231a25c1c31501ea0fdc1f98b4708a6163c1038b82991b194c6344a47840a291c2c8858f138a0af2078c4d3049e03c42778a850a3d30f60c180890c6218d25c1c4db03ea1dba523c2051705228e45184f2922f116c07a86f50dee24a448e898b07ee2dc45d38ae507ba3232078c8f708b606c407a8c3d11fa03c440c851b176622f2078cc3d11fa03c447b845b036203d452388bd0a1e240448b8b710daa323e48f894a84a312e426f84db04a215dc27a49178972235c45487b107ae16141ed83dd07b223bc56987190e1a323426f84db040e07d42a28537122d323625c831d06362a9419a86a90c2207d45ba4aa589ee13cc11b8aa495a7194c37e814515a6126a61ec8f70a2a145c45e888d1031228e31d833481e321b447b845b036203d461e8819114612841e188bd0a2a23f407886d50c52322e5398144987b146c28b88bd11fa0f0c4c180f091471c0437b8629123a28fc07888bd0a2a23f2078cae51492228a02cc05901e2052a29fc53f1879322613b81ec990f047c492496592ca1792641c60312b215e24b5c87910ea21bc3c28c8310fa25ac41d8c7510fe1454284887311021714032887d10ea21bc3c28c87123e19ec4a08c25167e2e4c5994c878b4a15bc43a8785172e30a420c887a990b276c4af857a98eb150c1028a1b1212245434b8757185525ae6438c8510fe14542848873110217144b546bb8666019435d86e10e360d3c1a88add09ee0c5c1e3811f046e24924b5c85500ca21d44378785152a2e2443d875d12d6178440f846518ea1f82643c5b70b8a321443f85150a1221cc44080650ade1694614867b04b230c442a4c298e6a1dac2be8603077630a2642c5c50a862a0c4ed88730eb2143c38e894d1101320e43c81bd08b227a417d88730d2e1454495887f0a861792640c2c3058a08645fb4c7f85e20b141618219187131f6638855118f724843ac85de98f3169c244860298cb150c10285df0da60ae24b5c5a90666152c63185df18ca0efc1e387510b1e0f7c494896b09e531de0a4814b023a039416982c7046a07bc1294c75845a31ce17882c297830fdc5d3831112d1153e22c85e10eae1c243678751062a29246368c6707de153c29e85930b0a0f741f5836d1782081c30e4c718aa22e2a637c4190b7131b618a8c6b89b6163c1f74c6981ea06bc51f4c6787b6114462385e098cb152c63185df07761d4425886d709060ff2631c54b1521318628a8c5f884616fa62ec22d0462087462dc7db13921c8a621c7f50226310a62cc7df02261cf262bc1130e41315609883e5134d312622c8c490bb9314e2bf857b07920f044b54c519082143c4274a8380ca150c18a85df0eae1d6435a86cf0e121c741a7835317f2138461984db1832013418083bf040e163c1f783f308a22a0a627c9650bc1313649585e09897119456a4c498eae1b3c1fb4c478eae1b3c1f749ff88b227fa622c8b50676239a621c7f502161cc2620cc0f0b8a303c43c87bf0b6a1d0449585e108c211442ef874b123e21d443787850a7230fe6128968987b12ec5c54c3b88be1fb261cc11302161d5261bc3bb096930d61e5857c986712ec26d4c31846a0b3a617c7710fc625a2616c4cd048a1402615cc250bbe17942e385c908c225a2614c483095d309e4c5891d063a081c5264c2583720bea30cc7f105e220ba234c61908d1308e3f8810b0226006a610c4610a92177260fc3ab075e126260ec30305fe0fba60dc22d10392f6e5ed832098330eac1d8857897f312f45fc4c17898a142c2734c1596fa2f4c4b44c13904e1de441089689823232c44e87a512d1303e05f8800981b2e742e8855d177115ae2b584f2817f02fc4424c0b8372185a604cba10291301e264830c980b13242754c0380b2081c12d4bfd8ad22c9c47741db84b6076c12c4bbd847609625d0caf704b12dd65d48bbd0a8a1af258fc23b04a92a0e07489168edf151429b84d906da18741ee80e907e517a654183ca872f236400c800f002e1d3a05fc0bf10f10d561dd84ae83af23043b740bf8f7e02fc0eb8877163e165c2e785d11136167c2d8874b0e82250448e83550bd2300c41d80fb0d82286c2c981ef040a28dc43f830f09d50d562d887470e3a1d044c5874b0cf61cfc36b85f7113e0e5c29a855d103e))) (q (q (ReplayFast.packedGroup 6 0xffc11d811d04b2015c0ae443393161e144378875148e15144b484330dfe0ffc3c3c0d5024119f61e1878510de21d450c8cd919b61cac396861713161ad43558cd3067231e42c485cb0b9a25a42a28cd484d71e1443788750bf6180450c87290e6a1cac396891f13161ad41358529837e0bea135c3c30c6a334433e84bb0a7e14dc2948bf904d50c4e1a188550bda16fc43e88770f0e1e14437887509de15bc2d2833f19ba120c57a841310f204b409987bf059e291411a88010a2e090443f80af062612e418a80b1168613d429b8713131630ca66ec5a50ade0f0c3c2886f10ea336430185cb0b9a336c4b48a190e661bf45ec887899b706fc5da849e99b31d9c4f0c71d0af90c4e1e184b90a8a0c4c4f0898d09b5335e2e6896899ab0c4c26d4cd3869a0c5443c4cd189122d0c44483130699333e08782c4999b15144b44cbd8b1e13ca659c4cb0b392ac61e48ab098ef1c5c5dfcc3109e92dce2c983fe96d308145024b618896115c5b44b0180820cb249fc93f028906c62f6887d16c221cc1e181b110022dcc3df8b010afa1ca44948b9f110216ec2de8517084221fc43d84b90b520ccc2794b01836220045808b9f8a2216ea5b9c5ed10fa2d8443983c3036220040de8ca10b761444580857c8e231c442be4b618362200428d85ba836306c442a4a19878615f24fcc1b702020bec4bfc97f0575265e2a3857a913f227c40f4917923a0fc20d8c1b10f7e21e42de842110f60f642f6887d085221cc1e185bb132e14d44fc857d143217dc48b84490dee15bc48e88810a12241250cc5ed10fa21ec3c2887514321bd438086d7123e250417d81b7037e1f8430b85a709120bdc17a864313f6207c41d8121056a24ca50cc5ed10fa21ec50c8b6115ea127a5b0c697121217b443e878510de21d40db81bf0fc20bdc17a881f10762b4e0fe8a6792660afc514c2b50566040c4924a198bda21f43c2886f10ea0bec0db81bf0fc218d417b8489103e12642258bbe93f317b443e87350e66247c33d86fd122e0bec0db87e105ee0bd440f883b03fa30c412a49178bee11242448498836317b443e81bd194217b443e81bd132e06c417d86970d32242433a86b5122e21fc2dd85150a1221cc44083c300ca15f412c84f11451245e2a3881f05e60bdc41d87e1040a223607982be836317b443e81bd132e14d43c2886f10ea17dc2f881b110f211242cc87e101ea223443985bb173e143c43f88810ade169448b84b90afa126c1e48af5091210744518ad30e31265e2dd85ed10fa286440f8b610f7e16f4214842110f221cc43d8b7307861f842bf82f714ce1cac4fc8449132d2d862f6887d037a2d84439850f110232844a64b61837a0f0c650857e9557247c17d4a19955628644394aab8a2a143c43f888109722d6c5c54a198bda21f41e1857f0e6a1cac314867b13162aac43f850914321efc0de8065167e31dc0fe883a943322041e185bd084221e443d83d914312aae1008a5b10f11c4638884f2950b13cc38c87150dbe1d941fe8a6d8b1631e2523c4dd171607bc102881f137220ea0d8c8770bee17c4239847b1979046e07a81b108b629b208bc1170016046a4fcc9f90be617dc2e88caa93f321dc239847b1956226c2e785f0932f247466945ed8bda332a307c315148d17b64fc85350c0a2a5443d88790bda32cc43f860f1102333c35dc4b907b22aac18a844909b6265c1f7460f8c0a32cc43f850f0a2216f44398801084e0c543df8cd5148e20ec5b088548bdb181454a887b10f20f642f688810a1e142428885bd10e621fc4008427062a1efc523883b0c1e0bcc3f0881f040233422f6c9f90bda21e43028a9510f614d45428873155621fc2af8517103e200435d8a3d0f7d1aee3c2886f10ea1aec3f082f51076331e0fe8cc5943632fe33b8b3e95570ccc2d483d909720c5455584db0e0a1c3436b86b908020ff41a6834f09060eec09e84ad084e1efa35dc6bb18d129663128a5893f321e465f8cc513f1291e07d8a4693f3332c3028cc710fe21dc54a887b07b216f421384230f7e21cc18a8cd50bde17442e7889b070627e41f98a3701ca0b1c41d49f9862a181454a887b07b21e1443788750daa18a44fc8881199a183c3f049f98da2248435b86cb12521b5c2d384b90666136c1fe84f313f2148c5844cd590e6181454a887b10fe112423c8cd30fc21b5407a8629199a3254440460f85ea0bdc41d881f0416183a662c605198e32fc2dd81ef10fe181454a85bd10f6109c21183d90f7e21cc18a8cd10fc20bd46624cd1952a21ec1ec8cd101ea0fca669c3d91209334636a86d10c52248466688810972137c18a8ccf950a21ca666c50f0a2216f44398801084e31a43df4ccb8c0a16ea664c2bf122a1a644a54cc790ee17c42fb85d10b9e11d444d4cc58c1e20ea65fc60510f232fc4008cc38a2e16ea307c60f143532fe65f87bf1983181451e4cbf8c0a32fc5218872997f04ec12786051966176c64687e105ea11e417b883b103e03ec0fe8a69035602fa65ec5cf113532ee088810910e12dce22d83c3036e2dca65cc3331289327e34c8065193d32de0de80650786052c328864f0e3a1be42be8601093d2de61ff8b79028931be3028c6e996b1b7c38c4a45837a291250cc333143132ce43b8cb30ba2173c655889b08ea17da659c5f30be211bc6554cb184b6) (ReplayFast.packedGroup 6 0x144428b8881158a21fa65cc67b0c52247c3a984330f7e1e14437887500ca309459f81db0c6a080c643861101ce051a1efc3df0916169c2b78cb8995b14e465647ab8f5625a4656c5c70bbd32862b6896899030f6407d8aa092c7258c2f04c77899615d2614c5110a092eee11a84f88ea71d4c43d4917922e1bda522c41d19491d4e5228753150621f2575c2bb164a0afa4f4c5c512db276c2f08c210a72114461f47538ea621fc52284330f7e16fc0de81b1110a10744398879078611644f4896d10021bdc48e892b0bca178429a854b0b16207c1f7822315d51d4e52281b1110a10cc3df8543177621f40de85bf083a21cc43c83c308b225b43a985e497772914541c4190b7d291616784330f7e16dc0d8860916020b4408e8873046a21e40d88885148a20042888517110221fc2a189db0e171c2c5304a45836222142e280651506096443f86730cf219ec284892b0ca622042f081490ade169422481ab185110ce5968a45084e16fc5808873036222142e2878510de21d42d38c7711020ccc2b78ac510fe145c4008c850a7215241a88b09128a180c2c78bba86a3018c1e3843306a12b162a18a8f158a276a63bca450b4e109c2df8b0110e606c444285c50f0a21bc43a850910fe150c4ed8c8515221d442b683c7077e1b5c584896907be0ff41a28c6710f131c6068812086a30ccc1a84c3d90f60f6443e845915ea17142d385e10ea21d5c3ad86d70d9e1bf458283ee98670bc46404b43840a0952546c5a50ade2a32596ca3b10f52a3e2d3856f151d2c060d8888517621454440887f1557150c35a4aa583622cb2523c2fb0afe06e41e54a45836218224f0c75d12c3247c4a08c2512c2080c0f989d193c2274415d49e181ce24924b0c2bf057203dc4e84937984a185a451c2bf17260aea3b4c2c703de137438585e48ecf32ec16347118d361c7434b892b0d2a1d7c0d888850f0a21bc43a85c513b618242f08535072214e42a1887f16de22042d2856f0afa180c2188969078e318443946ff88be2bf235ac56f190910d62bf84b914020f0435a870908691ad63c2887509b631c426e881f03de00bc102883b058e0b0c07282f10fc206dc22f85e50eba198461e44358f0a21bc43a87570bca177c21a8c52862306c4442887908b20f6443983330b521e1443788750d621acc36b8929123a2b74242890515420fbc28b80d1062200b455288008c77086c11788708c5f091416b45f9899213a4273855d065917b61e1849e89af07f412d44098d9a2b1a1f4c4c506ea155c189cb6f16021392043c09d0c5e021a16ac2d50812140a135c40905a906c613585ed10fa1e14437887503620c4c0de81b7037e1efc214842110e621ec43c83c307b2179c31a865707d2135c35e45e788ae0c445ec859592c20fba26bc5a70b9a112c24c86f50dae2f244fd80d302c50fa61e185cb0ada336463c43138f0a21bc43a84d707860f241e08873083a21ec43c83d906261bd424d844b07d2169c31d8969066e172c2b6894487d3169c3c2886f10ea15bc1f487690ece1b7c38b89fb10aa04744b484bf153e13d21f4c56f18f2172c4b44313878621cc20e887b07820f243c2886f10ea1b5c3af83130c760cdc2b78c790673172c66b4313883a21ec43c85a704f70f641fe41b1836209ac2db85ed15ea108420e87bf10e621e41f4830f062a21fc13d8881098a139465585e707c6167213dc31110ea21bc3c285ed10fa06f41898339078616942be872904f624a41a384f3097e2d0a1f4c87510de1e142f6887d04d62bd420e887310f210843df81bd06260ce41e184870bf229144f085a5078606f43c2886f10ea1bec25086170c6a115c33686bd0b9612fc42a83e909ea24a4394857c87d3194411a823905aa078408e859507d2051233ec9290d6117e643a886f0f0a0ce41e1848911120d34219c6b50e5a15f219cc3c3091215bc2b688891686115c18884a1195a0d32189c3c3037a018413d86010af909ee39a872d0e6618a435a86fd126e052a135c5ed10fa1e1443788750b7e09ac43985150a1e21fc440856f04f612242438313037e0f2418ccca10af90c4e2d2856f0972185c45186ab12520cd43948711174a2ac213dc5ed0b7e09ac439851b1002143c44085a50ade145443f84b910aa21f43c2886f10ea0c4c18c8ab10b9614dc13d43198b4a17343018c770ecd0c4e2f6887d06261e1443788750afa336439586031316172c2e68ccd148d0c4e1e48cda84d717b42df887d07860c4c44085090a2221fc400826b063206fc031849f0e021be437d867b0d6a1c7412d835309b215fa18cc5ed10fa16fc18988810a1221fc288880104d619f42b683c30f0a21bc43a83190dee1cac24c857f0a8a25a4225887886331e1443a86170bda21f42df83131102142443f8511100209ac33e85fd078624244c584330afe151c40f83390632135e24f84d595561c0218cc5ed0b7e0c4c44085111002142443f887d0f0a21bc0db87e105ee320441d820509be0ae418c8790867319b4355858f097a135426b823b04aa19c433c86d70d721bf41a68353093e0ce402b806503560ffc3df811d02b910ce3c288750c2e19b432186ab0bda21f42df83131102142443f8511100209ac33e85fd0ada17e41e187290e6a1cb439986d70cf61ad437e849f093206ac0de87bf19a60ce4219858f097a)) (q (ReplayFast.packedGroup 6 0x5a40ce4d1b8b8a180a68cc7f3022633da68bc3e70b3931ae07a8c948bc7178c3ab86cf0e1231aa157c10b058d098e1318cdd055d34560f782c69a2732d42004267855a01bc11082669a23035c168435d80ea0c9c1ae44e58a6a1392687c54b13b5338606e8ce09a1b16942b78d0b8a8615ec3948d09859e24a411a8b2892bf150c22c857b12be1772683c3ef02060c82682c55f04f10f561cc83d4922f06dc22d891692f3108c4bc457788b212242e287570df21d942ee84990aee31e2681c3d919f533ce0898cf29a03150c6424cff855e099a67ec2e7058933ee07a8465152d33e6174819299ef1c9c08587f299eb174c17482de99e708941654cef889217ca197c39d065d1b7e61886de9533150c54c8cee8dbf169c53986de99e3262c5024cef8a86281248bc917093529b62a185c514d933b62d28b2a99d716fc67585ba94db17742d28a6c99d7108c3044ce985e20b2a673c56f11c129b62b787198ea224a459446df891215bc59487190e2a1b7c3b28a6d07fd339618182ff07e9338e1748882947f06f451f4ce1834e04da66fc4fd067d311662287cf11ba204430788f099bb098c061826499b7040407987ca99b31714614c45f12c509ae121826b1851293648e898b1499225e3f58896941b17dc2fa85b71419335e2ca84988a5f13142848503054e13fc12285d50a5614bc2ce8b6f09ca0b8c070804106152a1628885be928b0ccc2d38489150a16242c78944941f23542ab855d112506860d08a0e99ab144c19d850499a7174c2eb839699a308741614ccd903a07f43ff45b3841616cc50eca1d0b6932ee1f9858f09b51c1e26c876f07b60fca2d9c5870b221c1c2d9444f889e121c24d4cb988921282657c3c309311da635f845588aa1da229ec2bf057203ac07e858d056627ac30a85df08aa119c29e4ca984aa26b42d9490f921e276a383c70709b9327e22d86c293a71a5c34c890912a2274c15d4c8183660bea0d1c15f0346056a62fc1b30c2d31260fd820d0f22184461ec0eb057530ce10284e0980b21dc2398c04985702e42bf4c0588f6226a2e3c0b9016e127a2a0c5c70a82177a5fbc2c3042a2fda4d1c92b123a11644d18aa0837706ec0a4857f0e3a19425a5c30f00ae0d7a562c1bd08b2126a4f8c33315b9267e07480f90c2125ae228896892932d2c1a9419383262152482c92b0ce506c62e484850362178241fc5170b7d1da62e485e08ecf17842ef8391089a1afa35dc713123a0fba21ac205062a27c42a74433837e25a2188c54309c10be628485be836324ac36c419388661aec41d85bb0b7a06c4442894910021d9c0c9887308461454287841d10fa21e443f888110f6116425c876901ca2b94368871d0869064e4a4880106221efc03287670d7620ec0d888850f0a21bc43a819303de2cfc5c486750eba1a64615887883271aec41d894910020c443df8065058e0b0c41f83110f7e252440084330b7606c444282f9032606344b5483f8d7620ec16380e506221efc61987e1035e20fa3b3c3110f7e252440086bb107610cc2dd81b1110a152c2a1881f10fe30cc11685150fc20b1c439894b035e039464f43118d7620ec21985bd0b7606c444284290842109c43c887310f621f41ec83c3120a21fc4b3888106660c441a6830f133e14d42a5881f045a30143b3499f8362221421985bd084e21f4214887310f20f0c22c899e92931aec41d8433173e22042dd851b10e6330c43f81b1110a150c43c8a610e121d5c38686270e0a1b5c18a85bd158a0394163825d195e0b4c2ef811d026216042c5887b066610021a8c5a50ade0f7c1a88c3f161225225f9c2bf057203dc3c84aa58f22039c15d49e98a86081455d86731212262c59082b88d7721e40d88885154a1aec210841917e51aee5528c3d084e1efc21986bb10fe330c4008c4910e621ec0d888850f0a21bc43a806501f633144f4814703e6080c5e78c86987b312443981b1187a22124cfc99f0bc9312655281b1110a10a42118bf38f7e21f4580c45912791aee55281b1110a150c35d8873083a10a4211887b0f7e21f464084590d9e1d5c2f246bb836222142a18aa5062a1aec21084190f7e21f407d89050b16312235dc1b1110a150c552843310f60f64482887d084e1efc3078801173e1aea482c3150686150c2698459120a1b4436789210eae136c2c485dc927b03ec49e875d0eae25043678a9a927b03ec4f585e11666162c49e453d8a7a1afa562c1b1110a24bc1fb887b08b2106443e49e98c9a193c495869913d12a9621985bc95331c2454c46bb8d76220254cc75713b5271610284e113e231ea219caa510fa10cc4398b01154a21f42198c5f10e51d4e48f8941184a2fca388c9c5057d10ce3a981b1110a1c444008cbb10f20f642e284330f7e1e144378875158a20ec07d8ca913b62a643ae875708a211844a086cf166628dc15982b5062e18741b6856d190932a62d381b1110a14d42a58543103e21fc1118b6f09da139c440830f096e15bc19982510e2613ca562c75303622214388880110f2169c2e28947059e220411a823d0ade0ccc56284f910fe1c4c113892b058e17845fb84650fc11c4643c81b1110a10cc3df878510de21d4032871110762e24167875d046a32a44f4471190f206c444284330f7e1e144378875198a32e40f7875d0e2227a265dc1b1110a) (ReplayFast.packedGroup 6 0x2d6c5024d8991be03ec3e84d8785d609bc6c2824d14fa0a4a6bec2b9057e27160818790849b0934175826f1b0a0b6c0b389cf0ffd093612782eb04de36144e28219052609340f6859705b9358e5158142849b0a7c12649c585d627541378d851aee271443382051071271603e82eb1b0a27541378d771072219c2a189c48f3f0bac4ea879e99e323e4102884e959b189c33c4a65852607b414f82b08927019412c8a65028d0a466a482eb13aa09bc6c28d77159a0a4410288668523352417589d504de36146bb886705d609bc4ea8d851aee01f46a48acd09260a4429a89c59b02271451082bf07da2182510c68d122a24843ab8a208523361413782eb0532078c148449390d6219c2a18d630eae124c2ef4acd959a35243ff4c8388a230425b4ca271af90a461678290959f169c42445738eae164438484dc8927170c16e4291843209bc6c282eb052e079c03e8b1d0baa0a84280850f1072218442d8185862a34e203ec2eb04de01f416e415396b62da203ec00d13aa36346bd826f05d636141488293043235dc56781e703c6361c4818535002a170c1cf83a30732054c0b3807d033e04640c282a911ee18242de8421085235c447785bb0a3e22f428385a709120f0c2b48c828553109c25741859b22124a03ec2eb1b0a004c00689d51b1a35ec6c3890304de0a441498219073e0e8c0a9816702c20e642ea8acf1032214c0f181ef1aee0cbc47e88e50a6a00540c28cf10fae183c45e8d89120e073421182a900fa0d6c1b1833b0ae5362640c885311fa23dc3048d8905ae21b26c4c7d70c1e22f407d811d026e2954597864d1202262c5b44cf19152235c0ec80131596072c05788f7055215a42b9857b09de1ca439a872b179219ec4c58b751aca09520a9c00d002a066c0ce81190396054c55e429185d627541378d851aee36346bd85350522362447e82eb19e20b0c4294cf1840a09bc58e859703da08d44368b43048a19cc67889009b1b0bac1378d850532078c6c78d8c9b23289c43642a1854215d26c7c2eb04de362a60ecc1d01de18425d6cbad0c2d280e5018c709b0f0bac6c381e3163a174c6c6c2cf10d9362e2e982dc9b0f0bac4ea826f1b0a0a6429a8d7b1b0d362640c878d139d361e2cf85af0e8e1c742bd856f120213340f6824510d936164ea82eb012e1e7a566c23f1599243e48789f2939f004c56782ad139d360e47d8543120526be4d78a0486c70d8c1ad850f068135de10d8d77053136062f2875d12820ae455788669aff1eec4208b3f0ff935de2ac8d769afb09942834d7b8ac6156c00c4d798c1216ea6bbc561003135d64088807101e349c40a4d739026206454c8814999303cc6644d71884210a41324d6f8be20e842f949eb921224ac4f582ba9adb185c64ec0fd0f212756175816b0bae275219ec0fb193a0cf415e4d6b81f60fc2613c0f9184d35a60748b3a9acf174c5ce85f50aba2e024d6c5b5135a2cfa6b2c66b0475358e384895109ba160c2d74d6187ae0fc24c7c315131d357e04b82969abb08243c84d5b862a32ea6acc67b04b52a7648e8a9c9aaf09b41494d558bae354e0b582de963714b458d4d518116067a573c3e515cd353e3ae8d4d923e2e3a6a5c6390c8a04922f1c46507b22a5a2ecc4270222043c0848b1505f2178c1728d4917c20df41bd85d88bc735243a7872f0eaa1c8439387230b8a152c23283150bc5352612282ce9a8f043c67e4d41840607cc30a46638cc60702672c56109d5337e4e4864719e61d3a644c21904561d3a566c4cd04262b325e3c6d50e1e0fcc45384de888f05ac22341bb80be06ea4c7c201131d25f61818bc68b47168c4be426b8a2209aa267c4cf1911141602980550a0932f61da83b90a090ec622c85c50bc21d443af8c790dae0f642d3848907fa1d5c36783ef0eb61bf458289fb0762012424d84990176185c355856f066d2f165e98bc4978333945e046e9875e1ba20ddc3c90375314e5f28c528b5316a46a04b59875e2d62650c3b119412ac61d58ab0990f01246434b09875e2c2217ec69305f9319e2d48cbc87ab08a41ea45f9801a17e21efc5cd07bd2f1e0248bc6985f1fa461740bf849e02fa3f2c7750fc9281e20f8a068b931724633435d8a320d725e4c5cd17910c8e2628322911301344444bed821e2fb244dc8771135224e46a889299a7014c66f439f8baa334a01dc39f00750d0602a8340867f015419f48838326220a2b5c3db07ba18742b54d4583d2092a2b5c6af06da0cd42b546778cee0ae26a1c61f16c5328e338869504a60bec02b8ca29a830ccc1ec84b9062a137c382870d0dae1ae43138401069e0fcc08e805701ca056a69fc111044a0b1a1b0c27105c1041600f863c819301ec0af83610192056a015c02b020934f64208d27109134ee45b8d2711d134e62a189c49a6f0bdc2ad85f69a6b0ccc65ec6d7125232f42004d33942a17d2698c30f01f624ba1eac519064e0d741ea84ec99bb090c6064ca7956615ea606c50d194d1c1e2fb8c0d0be514ae2ab85f0867b07ec3834313898a13fc15383750a560c4a132c055067901fe66e807f04c934be12082ce9a5b1bf42f64d2b8416151c5024d298a86219c29a854b16de088c40e4d278ade2512692c0f514a1348e1638cfb188510561f28131082909ae13585be9a430f140df84a09a3f0f1424f4d1d85d6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7a240c18d076a0ddc1bc83b706de120446c86051192217c16182c515b6039420a810b1182231444b84cf87b2122448b448190be0ed41bb8379076e0dbc16185c5058a2b6c20a81090216230446287c91a06225a216c24b099d0c662b781d18a9632120c6c18d10bd063e14682c8831b063418c8845015602941d983b7085a07440c788c9152a12c433884810d930ba443b418f86de0ddc1bc818d112e10b43e481af031e231417d8697123a288c460467186de0ddc1bc818d112e0c64422842d0f9206bc2dd824f015a02ac16182c514d22e1c45782d30a1e2dea216c5bd06de0ddc1bc8897147a10a446488c1115e06dc22d83c309aa12820c6c5bd10be06344648319108a10b40878429058a22bc17a82f10786236441485c518c510b62dd818d11921b240c688c9031e10b20c8c1ef14f1063e18c8845118216f420e8421115e1f2403281bd13fa180442f86710bd9063618c884507660edc4c881cb0f9206344578423095a063c0c882c4831b01940d58a69031a345453c4a6985860b140f780e514d12b361bc836f05ea27242fb82c30b76138c56d856493230c644228a95118a0ecc1db8aff0962108c21388af11821f24224899105ce21da4c8c2c3058a07bc0728b3f159a2b92364c41d0a1e231446886df0a2a2332338cb890e01172618a854307de27b42ee43198ce213bc42f85ab049e02b4441831911b226446a282ce8a9b07f466444978a9a0e8218cc85f0ce215bc18c84970afa1cd433d8c3104b1125e338856f1a02233424b83c9078e232452188ae892f19c418c856f190a14e42a485c50b4a222c3c983a912d2125c30184871612232454a88c4892f1e4c1d486390cca222c3b58763123e250433d892b05f6096c0ed85e108aa125c10189d103810c662b78c850a7215242e285a511161e4c1d483b3076e0c644b4861f0d9227a42be85c917561dac3b1891f12560bec2f081ab092e112425888c88b93121c1e5834b0b9223024f4c5c50e521cac3af892b0c0610c42f04319816e02e418c467191161e4c1d488d10bd6233433885c51a72150c4f48c651522008c3c880b90c2d19c646885eb119a081442f85ab06ee0de41b788d911060e7c338889719921f242dd85bd059e0b4421084fb024e345a338c5eb11161e5c3c983a9015602941bc836f05de296c64d82df05ba17c42f988c11192058450b85350aca02646ce86710cea2f243968b549b3b17ac466836f15762d0c02b82350f2a32f4287832a8bd714242f54d9b8a8a0db26ccc11d0805365e5928a1a9b2b267c31a4d9383fa0afa6c7c797015602940868107142e02641704d8d88f20bbc2fb4d878ba621da10dc22f04361c7a6c2c88b0f260ea46becd7d0c2d35de14a829b0126026269dc0ad01560de416e82df04f2285c0f282c897670ba41624b778a52185a5adc22d157d2c9e0df861e88bf117c56a4037844200dc14d4adb843208ac38f49cf931629824c8c5d306ee02b405582dd05c60bbc0b680dd002a092c16b478d86662312340c07b132117e60d7869e8bd70ed41dc8ada8acf015c5398148899f0b4c06b871e89931a0414143a183fa0a0a137c92d13b5098e0cd819f02d2044c38f423f88f611cc00c4217889235ac46041ed899e08fc03fc5d305de296c4e7807f0bea112423d8473042e0e841bc884511a2232446088cd170208f40f6421789921e320f6c6df118a289c52287c9115e06f407d8bb280ff0bbc2b3836f06f20ddc468807f0bd6085c2e98015163a0b742b281eb0a2e17e42ce8a4107cd01fe2e982ef14b623241bb837906de17cc5c0836f06f2085c1da80ad076e003411e826304de157c0f688cd0b3601fc36f88c480ff10345138a450b6e01fa131c23d04c5085e10b82130ac9296e30284790be5159e2e982ef14b60e861d0856694b70b6c17785d306e635bc23d86050bea14d42ae8a5b0b3a07ac16e4a5b939e005452d8a4507cd296e52d8a3310cd296e52d856f0af61cac4c58b2712ae20ac5308824964f211c530884094b720cc42788e111e622e41058a5b13bb0f0c4ee4a998ade2a644258957105d2a662b78d3d12ae29964168d271049275647c8d3b11e1159e16d82ef0ba600640b5847305c217d40f4827304c7098c2b244cf939e08fc46c890105b6214c41b856f12ae23f426482170a2e139c274839d0ace133c11e886c92af151c4ab49cf85ce191a4abcb771a55098e10b851704c51e3610b8956887734ac384872d0a8e253211fc4cd047e14442808cbd0f1a174c177859d131210ea3c6c23f099a1444281878d0b7e1e7e211841904c91e363048b9e8b87296c384872d078615e221dc5990bea10ec23d8019074309dc16e432f8a1e2c9a16dc2eb05b6030c1488d491071030e17580c305b70864161424d902a2d6c40b40c380fa0bac137824d1b0a1e7c3c68d87163a170c16d89d51aee273c1c180c315320e8453e8298818709bc175800d13aa36146bb807d049a1e344e7879f1b0e364458e8597002a07bc14c8a65065e0e841cc80c3018e067c08c8d8d1b1d36464098aab1029363e17581ef053214d467889ef16b72d6c51a4d8d85a204b40a685bf06c6147a5adc95d0e8d2a662ed8d731532004c0d0819f01ca26ac15f868d122a18943ab825b0bbe178465680b70a86304422888de8343068414f82ce9533213454c884e940b) (ReplayFast.packedGroup 6 0x3ec3e480e500160dbc1cf874b123e1cfc36b88d9015a02941bc82dd05f606ac23388c9013211e413c819f001a026a233c793075212240df8c010c2e190c638418d831a202a131c18d13b2202a0e0c5a11225002e42f826311a216942b7800b1a162332005c26311a216942b785db031a202c00589db0ea21d5c4a88a3511aa145c661883f05a233ac3048419023a22bc69a88c4801716940c6880b0a6a152429c854b1052088c23384ed038212c40058623146a235466184a9107d12c62ed818d10161824661869f11a907062ed818d1016222c3c983a90356002c4648609037e330c4b488d5089a2b52005c5db031a202c055836f0382235441f82d119d6109c20c813700160cb2233c5390a9215bc2e2818d1016222c3c983a90a2e23544f9873f0e961d043a3875f123e24ac38e8bab0bc210c44b48b2305f5098e0c6880b076a090c2198c0d11aa098c4664433831a202c1218511197907062ed83b3076e16ac30384b108922b520c6c1c10b8a063446a85db11161e4c1d483b3076e167c30385af12261d2c3a085490a72247c49582fb0bc206ac22484b111921134219442d85e2333a147c54908ce1792131c543121d086e29a8284842f12244fd41c191b2063446a885f038216d43a3871d0e96250448f837906ee0dbc44d85d3085a0b7410d888b0f260ea4612894b14ea185c44b81ab08f2230410b884516662c946c242178ba602b41bc85f50a6a15ec2b788d1042e09e41478262842f0ed41dc81eb03d2141a0e0c18d11aa07044f940998ba61e5c05580a508f2072c64d8217013107063a3871d0e96247c1bc837706de226c2e9842d05be086c24a82fb038206cc05d88970afe11e455941c186ee1e4c1d480ab0c7219940e0817102da03741684481993a0afa216c37906ee0dbc44d818d11aa167c445879307520ba417782ed108a225c41481fd0b5e1d2c48f894105f60afc49981b31ad9086e0c688c906ee0de41b7860b1136174c24082df05ba10b410d88448903063446a837706f20dbc1778a7f112d10b60c688d50b6a1d2c4a0891f1192222c3c983a905f606fc30b88c11b0a080c208cd410f2203bc15d42a98a6a17c210dc5d3015617cc2f88d3b142e0a3455f4217812604340cf418d90be12042168845031a16ac127888b0f2e1e4c1da83a9015a02ac05283b70552105429e88c10f92085c464860511b20ac463a88cd0bd623442b78c85110614d42a5882904360bac6bb4217855214f43e483b5076e230424a818d085a211407d84810b560ddc1dc8cb70c1222bc441841d05de174c2098411023a166c1eb8a55065e193432888d1123a1c742b78217194d0aa615488c486a3162c5d542a986a212242d382a90f9210b442288c101f62dfa26ac5d30be912be26a85ec86a313fc15487c9085a21140c6888b0f260ea4464860511b217142578423115e230463a8461119a17ac468856f06a215ce29c8c84895f10b4422818d1192181446c8449090205c44458793076a0ea41d983b7095e06ac17d86950d2e1d7c48e892b195a276c1c88543119a17ac4688bab06a2122c45784690a2a34c41ac44ff885a211415487c9031a13fc464860511b224f446044ff85521f242168845091223041ec8d6b0d9e1be40de849a8553063415485b70852109c45788c111920f642168845078612044458793076a0ea41dc8d27091223442f385eb09fe233425b8597040a263c18a882909be335c3868449089615cc35c86fd0b860d4c2b6895d8b8e25a22b9c5350a86236417b85f4855312042168845031a16ac1278797015a02ac05283790b4e0aa446c86050b7e23242b98489119a081444182ef0ba6326c16e82cf05a2326404c82351a8a047408684fb1946167436b878d87ae0ffa3b4cb4317f208ea154c42d108a176c2d38481031a0ecc1db860903960aa42248afd0ea21d74494867b059e08d45a188cd0bd623442b7878c8ae717ac28a88d11a4e22ba29ec3b5076e108458c448192ba1c5448a842d108a15cc101853d119a17ac468836f06ee0de444b848111b206344458793075215bc2d2860910be321429c85490f1a1f244a580f30d2e0aec49587910ed11e362f588d1084e0b3c2df82d1046a145409684f90f1a22ba4aec36f06ee0de444b848111b20ecc1db86990eae252c17d895d0f9115ce216884506de0ddc1bc8897090223641d983b719921f242b986990eae0bec4aec1ab036e232415486c988922bf22b9c6750d92095229ec42d108a0dbc1bb8379112e120446c888b0f260ea41028543144214f42b982b889030dbc1bb8379112e10b4422818d0c0a23240db82fb0d3219d424088d10bd623345a186c99862217a240c18d06de0ddc1bc88970c0a23240db82fb0d361c742d5856f0af6220c29a85d3090220a4176847f0be919c62e585cd156112060c68605119210b442281b705f61a6c38e856f0afa0f2450c8793075207f44d58cc914f2185c07e862d00d110b621684810d922362240c48111a210b41bb837906de21dc17382e5112e20a42a588c108ca17944ae8758890310b4240882905ca21da240c42d090233e446c44818bd623341008547076a0ee42e285df18fa318c3ae8757096e19ec384850709fe138411a850f04ae0d2c457442d849e02b424085eb10be0b0c66882c5046210b2240c481049e217c16182c5007a)) (q (ReplayFast.packedGroup 6 0x22e431183b503fa1fd441982f70abe17da29ec5a507d2170c1bc88f30c0a167c2c18587040a0af4346892109ba14d429e85ee8b8703ec47043e986f2093c2d3813b0b0e0fa42e185ff0bca237407d866511e23114102860f057a22d4346850f06be189452b466596a2131428484e9116a07bc31145e580160fa42d383790b8617fc09d8605165e25bc2f28d89116e0ed43f986230c560bdc69b8aa314b617dc2e88d7b0ac62cf2311c587197e0af22f2c6050b3e160c2c382050bca22c407d83b5057a1f9c346892109ba14d46c688828bcb08142f245ff86f2169c473860512de16e4474850f040a22cc2f2c0650865170e2e18419083a237445a860f11e2131428484e903de33121f4c3790b0a161c18783e90bca106446e8a370bd71b544a08b328bcb169c2e1c8e70f3e108c46d88b30c1e166e47485798a120c4a1f4c30f06f2169c2c183e911ce18144b785b911d2143c10284df116613fe5318b3e87d30c3c1bc84ff0af22d442c288b500ca183c4788a37098a14241f486d1054e1adc198834e8af3167c3028b2f12de0cac4de853d8ba6220a27fc30f06f2160c46e8605165e25bc45888df00ca081455d8a6309bd0ee62cf83b911c512c66a4874487730edc1dc44ad807e0d6a1dcc58716661a34312859f10d60ee447d840d98622d0a1dcc59f10d60ed43fb88830ba60bbc16e8bd1059e2e7464c43b78b3e16142c38449081a0ee41db88e2877311241bc85a70b0a161c1dc84490b0a161c20c83b711b5119e48188f7083223ba206c4490b0a161c2068467076e2392233c44908f216942cf8467076a1fda233c6050b72119c1da88590fcd119e032846711c203ec56c446792de10cc12783b50eed10ce2c3867704b5103622483790b0a161c1dcc8dd076f03ec56043b58b0e03cc4bf894a86f306f42d2813b0b02161c1bc81ef040a0ed41dc83b7143e0bec29a869712120aec6c48b6f11c10ee61da859f11c50ede1da85a511c20ed41bc820511be07f40f78b6f11ca157c41543b5837a03ec1bc8203040a16141bb8457171e1a5c34c869d123a193c37e8a3717ce28fc5a08bdf06421a9430b4377837a16146b586cf0df20dda1d9c5ff12c50de60de836e86ef17fc24d436f8b0e2e6417d42638b02161c632418d90562f4446f418b89360e1c24f40ab8c86049204dc5550af501d618a8a368017002c03a88d50b4a10ca03ac59f0017002c46a80750b61002e460800b11b202ac4648605031a2e7c468809b015623240c5800b199623620c5c18b0f92002c46c8605031a145c28d88cd115e31ac64a87eb01f611e456688448317002c46c8605031a0ecc1db8427031626dc5cf84ad115e145c4688449066623344608a8d062a0f6435d40ab8866230404d8d27115e062c3e4885f07b206f424483f901561b7c16888cd023a2e1c5bc826301f621120c5c18d0a3610a4340409b801623640c683b506ee02ac1db836f118a230404d8421148a16f441f85bf082610344578605119a0cac28881290b32232446883c30ade21dc05685350a8e20a41768b1d05be17d438f816d0316363c1108071008502b6530898d0af1026e46288c1001623640c683b90136217c13588d1148a22bc05688c903bf181454a40ad8ade14d43e4800b11b20f0c2bc872b13162984466855f0159026e46281df086615bc42f800b11b21814464818d148a22bc1e187c9118206f40568bb70afa1fac399809b05ee1bf465c85f4815b002c46c818d015a0de45db87eb013628cc43b827905de0b720efc7c9152a23240c68a45115e0f0c460800b11b206341b78cc3119a046c3f58877073e0bbc2f8407580ea23540ef843391a210cc42f41df90be002c46c807511aa077c29e88c51982119a254c6050b79119e0c688c91a4e22bc28d8a5c83bf01d446a856f001623643a3871d0e921bf439f875f11161e4c3e481df0c0a23240de84670b7e2864457841d118a122463c8671093d119e0c6851b143222ba0efc07511aa21dc2b784ef00160dbc1cf88d90e82247439f8929031a0de466185bd0b76233428d8a8d165222bc11a833305a623142038a950b3a230446484d11a4a01fc3f5407580ea21140ef846680d7008c0354467801623640c6837906de26ec43b839f05d217d416182270ac90ea617a8cce83bf01d4422887703be20a400588d905d20dbc1cf818d0156087c55f8a1705bd077e00588d905d20dbc1cf827d1a75029630585f08137002c6c388d880eb1d2c46080751282247c00588d911161e4c1d4887705da0bbc41487eb02020bec15d82bf0366077c15a8209124901d64608075118a217c51d87c901f61d0448e874b1282247c445879307522ccc50d859303be0fcc0178099984a274203ac8c107b2002c1b78877073e1d0448e874b12821d1c46c888b0f260ea404c83f1071a0fcc224809b014a20a458e8bd1119a01d418e871f19360b743f5826908a60aec15f858d0b221e4426c86bf0ada1b9203ac3d90e8224741f98315071a232445783b3076a0c3c0c6807506b610943e4801d0e8e1c743a58941123e222c3c982bb057e1e4426c86c7148d029618787470e3a1d2c4a0891f00162364445879307520aec15f82fb03be0ad40f7802f0416185446689df0c2e14d405d857e8137250448f888b0f260ea415d82bf0a52077c15a802f1249026643b81010fd6) (ReplayFast.packedGroup 6 0xcfa135c2d5018a222c13582d5150a222a062c94711350286189881701420d5c48180c5076d094e54f8252818b0c4c40b80a106ae240c303837903fa20d40f785a511fe131416a87d50b4e23b420d812d0b02161c4718ad70fee072c27e885f057603940ab80c5096a11dc23888930ab213ac01a832c818b16041dd80c515220f4c29a839509d5217e34689150e3a1d5c57e85fd089230dc2be44fd898a142c51684fc86f30b543ea85a711da04b442f435785aa1f542d388ed025a0adc1bc88fb13de0d5a460c58316c90de616a87d50b4e23b409685a511fe217c0fe88350abe220c2e982ed0c5e2c3c2fa847506f1217e2c382b90d1a18945fa40a18626205c05088fb056e27bc16a87d50b4e23b409683578b0e0ae43468625153e2d0a050c8f50b4e0b543ea87ad114a234c050897306ad028647a85a711da169447f82d50faa1eb445288d301420d5e45d88e306ae217a050c12d0676142c27e860f00e602844d948af85de220a27eca2518aa09143a2440d8c4a0962189c31309fa103421385a71476226c477880f05f2098c474440d85aa1edc44587d70b4e1f3420c82f9081913960f78b6f0a6a17f464244338b0e139415c836f086611442308915016e1d5c3d544fd86260b543028a950952109c2d387cc881b098c3e843578e3a22ba189c2d506261034445889b084204b42df84090a3e0d5c0ae81ab0b4a0adc40a8cf106dd103618988c1081a108409685bf081213f4166440d8626169c46d880f11ce1e74461889511d2217c312840c91830b542c387cf161a169c15c87cd0d1a2d4438e87c5115f17f450c487789fa289a189c2d5115e0be428483130a120b543db87c70f821db43e787cb0b4e217c43b87cc915f222c44d8421025a2db419f8408913716942d388ea911716943e94313885235c418948778f9e2d443e283c316a5217e2c3869b0d1a14a415d82b90c2e03bc6a048598ac611ec26a400980220024398484588e611ec5c04703855a158c381482988e611ec449480b8ac6224a3f5c55709d51f2629a854b09ce088c41a47a785de0b7a3cdc3e50b391e5e007801700321ce23c9c017001e006400d476194420ae238fc04b17591b9617b8bd08da723c453088f28da3237423c87ec8d7717cc2ad86b788e6075a345c53508921352315cae10c561fea11fc5211561002e005823e85b7002c16d40c38016030a0d0c00b03410a46005829080fb002c03e468980162832204c00b0811003e005800e802f002c00b468180161e6a33bc00b0f4d006600580188ce3002c4e3466580162c5a307c00b158d17fe005891a838f002c0e345eb80161d82057c00b015d170e00589068a27131427343a38882103a149c09705260e8c01e819e8a071584247c22f065213b21bcc00b087a005c007838117c10dde0058b0f0f36003c5f0432581f6295216ac2d50b3e0de440b85a511fe169c476886b0b860c9445d8503120616142c3837716661a3c313807511f6143424745038b3e220c2cf82d506f2205c43583770b4a23fc2d388ed0b860c9445d85850b0e174c599868f0c4e28dc03a830f11f6143426289c10b3a0f8c50743258486144c20b8c550676282c28184cb099a224c19287448b870b542cf88f50b860dda2f2c60b19dd0dde2cf88e305ab0b541bb85a710c610642f242d58b4a0b541bb85a711d6106447985c311c10b561bb83790b4e17ac20c8947101d09ae121826b0a2234bc63b82d48bd7251c1bc881106f2170c406437786f2169c2d2858706ee21a443187ff10c214442f58c6f10da2ccc48a87571a52276a2f5c3770bcb218443285c38b0e06f41e6c68916650dde1bc85a506ee23842ff83cd095224042a1858713b61b4c59943cd801616941bb88f311c203ec1bc88150bfe169c4758585148a22e419f807508121b5408e862914a90dde2d285a706f2170c1bb83cd150a20342f28379150a203407d86651032183c409848f898a123a2f2c8070b0a161c302896f102617ac03a437786f22a1440688110bca11241bb45e586f22a14408880d0b0a160c2df85e50a12143c3078075062a1b4449084db0ef6206440088070786174c2c28583102601d418a811b0da21f6449082ef1566136a332c5870b7e144440c854305761b4c4ed462385da1352307c5110a12204a2ffc815107e23e22f2c5110a1e201a2e1c80f150a23aa272c5870d160ae2223c3e3088d0fa60f78b6e8773160c2a38b8a86f3167c1bc88d3114a1eb41f488e2876f098c47d43b5975a09621bcc3b706f2232c3d2889d07d2237a1bcc3b906f201941da84c50a12123c45f8799112210cc0f78b6f0a6a27844ed448f8b0a161c07d8b330d1e2454313875707e6276c18784e4877316941dc43798b4a0de41dcc8cf11421ea41f488e086f3169c1bc88950f3a230c1f488da86f3169c1bc83b707720f34456878f110e22c41f4c3b50b02161c59989150d321d5c4b643cd8a1e2a0a192c325079a0d621dcc8e7116a23c420e82f8876f098c1dac3790b4e16942cf85830b0e0edc1dc87b3120623dc477890110da119c1da87f907d2123c15e86230d1a22f431289210676220c29e850f11fa2aec5a584de8a7b0cec297448f81f623921f4c90303de08140fe88fd106e2dbc2ac8561072e123c1f1844711050ee61db83790b4a0ee41f488f30c0a170c29e88f91486))) (q (q (ReplayFast.packedGroup 6 0x1fc447883d915c20b1467c88f70b8a11942e44ae1821204440a6862f0035127e2148421093e22cc45887e709120f640db845b122e126c07286f7058a24ac67c8afd1179127e2148d710af2108424f88db11be1fb424483c3036e17b437d871d0afe064c2a385431056239417289b90456086416281090ea9127e2148d710af2108456d82c515c2127c3ce88c3112a203c47788e90b8a153a24fc49f15ff0b940c94ae199f20b1256dc14d05a12b666678acf85ce064a516c3b11179127e1d88819106e263c47e40fd928e03f2153ca530d9e1be453840fd9476127c15380fd1096212442387dd091225fe0db879588b6126c51686f481fb0a9c6b8842901fa239c40888b511ba1fc41ec8101086a15e447847118b8a178a21ac205062a1c4207ecd710852166c07e843509120ec43f684af836e336207ec59b1ae210a43ca8579095e064c176897f11b622fc448879911621fb407e882a92ff25fc566479591de2b3c47244af9ae210a42bc879511b622c43f68489036e12ba3cac429159a1e544778acf87361fe2566c8b307361f9a3cac59b032625fc2e98b151ae210a458e82d105ba0b7c093812b029a05440b68a1517c20dcc344832b0f29295e474839b0fe525fe3158a57131e25fc3ed4a5791d2232c3d2889d10621fcc07ec48901f9166e407880d0fb20e6e2448a0c854f35c421482a7030a212c3fe88491082211c1d8885305ee206c2bc898f109906162cd8811073606122cdca570b8a2b1c21a83b10b3620ac1758192958f203c1d8880c94af2a8c0c982ef05d623bc52b8836954720641cdc2ef03250a9e6b88429054e212c4088a67030b23dc46e88b50af2061447842a79ae210a41cd8849108e12241ec83b1108e21043fe88530af20f0c4268315131e335c40d84490d1214d42b1855b0afe2ffc39585f3131616dc26d84b7054d0e6e1cd880f101a299c1d8881894cf064c58a839487370e6c0c94a0982ce2c540578247059d26460a782d087372c541cd8a0914ce2a8c1cac991011f174c16d85eb011e041c1ca408f811e072416d85d315960654239847b02d20f9c5f0891b001d2a8e41b82db14d21d843a78093003a23941ec88d70f62122458a82d1059e0474095814f046a091c4fd819f015e1b8436c8449016219ec48e863507e230740f9825494d3041c086874e94cf09f44c88a57891222a43d888d714ae2392516c6d714e627ea504cb1511de174c504882d05b617ac5168a63820e043439c4a2d811e0724565819508e611ec0b483e712361e5a504c27d1323174c64d87a7059e0b740b58a2d19310e6e6b884290b8a10d41d8859b10560b6c1cd847d820e04343aa439b85b60ec43cc8891117e17142ed87610eaa007404982d1059e04ac0a78151048e25d40cf80b1089210f430b85e108fa1e443ae839b128228240214761824e0b422cdc7610af2237a21ac79d1186225445988db086a166a24fca3b11ea23b4244849f078a23b4457c8e3076222ba24fc8f5147623b42448991078b29743fb40fd836e07f417d89ab0d2e1a7407e89090dfa24cc24f8791078a185a52ec85111c628361ec88c0932328340a68990941b214451d888311ea205c50689030ba61ebc52e88350bd62b2c587882894bb238c47684890f5a22944698a5785a204744fd86e10dae291e48f8a3f8a52285a516c3e71235288e3d782db0bd61d140e4808f02d2065250bc1fd0d0e299a506c8ed0762238a3b0c1fd18fa15442c8876080bb01743c84991820e04344c849df93be1fdc0db810108b6220c4f0890305da27f65cd883493c304042e28ad70b262a5a4efc9df115f22bc48149df8f5a229446984590b8a17843ad86fd1a42271c0fe883513b30bac44149c78b8a11642f0875d128235f24e1c62f061526f64d989e7015d26ce12382d6932318bc3a2496d92da2636305898092db214408088fb13de25b4529497f836e04044d5496d8daa250415f4923842a08943a243b3837a160422c83b287470f9409883a301c51c3632382c50e1a0b0a48dc5cf1965241e0de80a10ffa17f44fe41a58c1e104c0d481a5032923662d388da91ab169c3f748d18b4e1ce2466c0a1159d23260b480e2918b082c41748c18202245a14dc56305350246048819e89cb003c00c84e48f5716d43a0892b0e96247c29487aa911714a44b4485f807e13aa1c0c10d00da07240ab437787020dda050c59f01411c3601e87448d17169448045878b4e239a27ec5a711dd139600b874c896b003c00b80190e4d129617685f0886715a450c43d3821a041c3a243b7816e09621cac10d17c10de611e89c2865b08a4045804284c701b4131407980f2098a16ac079015d098e0e4815e81430284435836f018a0b543de8421150a0dbc3ff82630b0e1424287886710b6081443089231181098e3ff836f065a0314637886d04c6219c272885d10ae1e04219886086df1694434432d8ffe0dbc43285850a12143c433885b040a098c1e1832d10da1f7c4308315131e230440e870d0e120bdc313872d07de15fc345819286df0b543de80c5084216fa196c1b706dd03162d3886281430b5405080c50faa16942d388ff11da090c513426b84860b32062c0c504d60cb41abc427150a04b452285bf0b7a0cfc20984a5144e097c0ae432d884e2a1444d40c5818a09ac2108313825a10242df85110a36) (ReplayFast.packedGroup 6 0x20644ff880c9b531d9c32180d49a0728ec2d8873f0dae340c3ce84891b09340e07e8af51476340c0b8813b1b451eae3d58afc9b4f171c12d4da586020c0c44a848907f9368e2d8874112561cfc3af86d711c2239446d88bf1122171457e84890d8631e422e844d07fe35de2b886bd0c820352681c5b10e7e1b5c5fa813b13fe235c5bb821696970bac5a54cef8a82222a5b2c3390e6d06560e1819495eb03f41688051024e053457a884b118e22643d0881113e61d2c4a08c9d13e61d2c33d891f10221e84463813b02e2368443e882f0ba60bbc2f580c31596006c239847b1622003a57ac2d1025a2d94168812d023a2bd4407848913e6203439f86d718012bd6168812d023a2bd442484890b6a1cfc36b8c01108d2bd64f9873f0dae0b440a6812d00a204746778af517ea1e6257ac73f0dae340c43d8af5180221e2681c2f70276174c2f58acb089211cc23d88591622328c0eb4cef93e61cfc36b813b1aee2cf45fa89f30e961a144a0891f0e7e1d7c36b81710ba60bbc59e82dd04d233bc681882c9b4307f417d825b1b3f02dc3314d9d8ba60bbc6c7cd3b047d32ae655823e96cb04ec5b24d898fea0ccc3f34d8794fe1fba6c2c049009a100a5cccb610fdd2d962d8874b123e2d946be84890b621cfc36b8bf504f630041d68b77173135f642487ef193e236a6bdc2ef13ad35de2d8873f0dae20ec6b6c87515ea21ec3c288791ad72ddc6004d3b85de174c16e82770016275a69bc3390c720e343228c70967b0bbc59e884696ef27cc3a5891f01aa190c5bb4af3859a0a8c16e42d5809e0b52008c01102d22bcc0574b3d967a20aa677c1fd05f624cc1d082bf050206fc2c6810307262f0c0434ca38e921bf460f873f0dae122453d8c01093631c40df8ca299570b5c0f482dc96f320ec5bc887895c31f743f187710fd21fb43f38a490fe508fe16b82dd0546092a07eccab01fa33bc3f889f3047e2b843d08899118e1d2c3a0891f1256349447b85c50bbe17841c882c705a2049c69a882f043208ac00d4d3588aa1504698c2fb06da06cc30f4d25858a345e174887c99df03f467789f29a1717142448c29836e30a2677c0fd147632ac11f873f0dae33bc61dc2d1023a30ea681c489180130ee10b8ad513fe30ea10bc8ef042e2392677c74b123e0b440a682c519d70ba466ccb610fc1332e5d687ec997f2c5465ec2e90ba60b14084811117c132e66a3887c995703f411f8a3b197232aa563cac7103132e636b8d4705a22bd443d8879023a3002659c2310e9d32ae39f89f2994f122436b8a6b180108fe4a3823e836b06d468f4ca38c721912361c5b10e9625042c983e112160ae410181f30c7908fe07e823f0d86237264ec7f101d62bbc63ecc5f0d3d2bbe6a0848081d70ad4075890a8d87212c2d8874b1282204457787f10d8604042248465057e23dc10281fd10fa174c478882f18ef0bb45e84aef9096204434f81710b621d2c3d1874112561a144a087a11132231c09d81ab0cc602c405a887d15de23dc56a844908c211445b3882f162217ac2eb8793012e0bac504819a96cf07f44998541057e0acc15a8b6695df1e8c2e982ef0bd60b74417826903fa0a0211fc0fd09de04ec5778343083e08fc3be883d10862124423848907b216c439f87490dae1bf4622c27b18020cdc35486af0c92149c3c381bf16991e1e24d818b08961af2293c75f0b9631e429387870e6d08fe577841f068603f4277813b047e30de24286ad94fe1fb2242c5b10e7e1b5c64f86ad0fdd08fe07e8aef083e0d0c277813b047e16c43a0892b0e96247c39f875f090a236c45f88910f3223942448c0d95aa276c5afcb5f1a3512162d8873f0dae27fc35688ee847f2bbc07e85b10e921bf439f86d7083e0d0c2778c0d11b622443cc880d10f2122417785d313ce2cf441582db13ca11f44ba8acb01621124239847b169a12640eb8485047d303607e85b10e7e1b5c20f834309de04ec606880f0d5b122413d8c01066e1ab406acc71024203544854c0d883e03f42d8873f0dae0d0c2778c0d0d3e2fd40df8b4d04f621ea606c0fd0b621d2c20f873f0dae2504277869f05de2fd41a181bf169a09ec42c8ad284f7122413d4ad3912a2b4a5a6c3ad16992b4e4618ad3105921662e987a702d62c4442c879697ff158c26a4bf58092013456e879c97cf214c22f87dc976f327c5d6c9ff0ff12e6653f87dc96ff06dc34f448189020ae25bdca7f0fc12de664f87e096cb1fb45b0c1b705f52d7e226845d0a46222a3d5c44d08ba1eaa5a5c2db08fa1d840cf8b4781261d5259ec5b10e961a144a0873f0ebe174c0b881fd12661a7c15f858d037e2f0c16e826907420a041c980250f32021a219c5d3116225d44158acb08e611ec0eb87730996156c219853294930c544c5891d040a2922583c2d30ba62c541228be08f2b16c43a0898b0f2a1644439887f040a2d92052c4c50b3a0f8c65580a4812b02540cf4a4989be29245a384bb097a2d82524c315131624745838a48965f155c0524b17910a27fe2e289fe95df03f42d58b248f2b20ec577887e81fb251c07e449f92460b1a07ec0fd093e23d458b87f7036e2cbc4b9897709121e52597c0fd093e2c9651d842a963304240888744962f03f42e4cd47110516560db845b062a165424d449f885235c42bc8ad90842127c47388b511ba)) (q (ReplayFast.packedGroup 6 0x1b5c3af835186a20ffa0dacd3d109d062e0c588b90fea06dc2d88d2d0e91062e2d8873f0e921b5c3af86fd1b4a062c2018b7f1b11062e45987ef036e06d40c58bdf0f3a1fbc19c861f089e180c2b8836c877b01dc0e48154807300e41de8903076225da1dec03901fa0ef44c9c9ff12010ef601c8b25083e25cc4c88489077a04746008adf146926464ff88ee92e735f45d68c9f0762214a1dec02500f625cc1de815492e7265414ec9ff14d100e601280fd164a01ec168811d00a2049c095814d029e264c47f8973091229744fd87f70dae250c37a87651106174c1778991015e090416e8273053a09d43a28261105200e24c8c4890f5a229446980b11321264e0128b2505a2014409580fd083e047419a86ab91d60ebe2448c0115be16c219aca350e7e1b5c4948bf5132612241d783431a5e02bc058856f0c2e0b3c3558235066a13e24c9c993148f34bc057499381621cfc3a486d70ebe1bf46d28bf51802230c4c8cbab17b20ce2364c5e507e118660868870877b07240e18b15077917264278c9f0fe90ef64e580ae804b00941de85c90842239c46e899111ee171430c82c701ca043c2f187f08c330ef44c888f70b8a00942e486c901fa23cc21088e7085222d419988dd1326119430c82d1023a049c56e86d9125626944788231043a006a4c9c8f3066617843a886d714e62b724c8c025148e1722364c2c3058a0424088814d0d92006a2e4c3bd004a237447a85b50b9223dc3a0892b15fa11943f8899105ce21f24c8c92b15fa119466787f08b9334940848111029a006c43e82e913220b3224cca3b11cd0ef601284990b92205c2108883077a2b1a2e4c499101a12642e489ff103124d66a387d88b93126401283a90fb228ec407848907b2245c072854f858a0ba44004499804a03f424c84210a9e236c4c9848919f223942e28ad918521fb22a7c4290b56291c2a784890b920ec448088bd0ff21b6e19981b708b61b6c13d454f948e10a421088ef0f3a230c44a88eb1166171422c8afd0a9e1d443ad88e912521bf454d87ef036e24d42508b59097e15c45df4a9b8842043c1638231043a1d8439c4a478b560ef44414499804a03f424c8a471536238c24483f913e61cfc36b875f1b4a361447088e5117e346c56a857108ba11344b481bf14e92a6e24c8a3b11b5291e47189df94fe0ea43f64993858a0b0c0848111029a1b243aa4499804a12644c989df13c30ec448149df87f204ec4f9873f0dae2fd44ff88851a8e328c22d87f8932712644bb89ff147623ba4c8c1e30585126601283a909321fdc4bb848907b2338c16280e5122d25de51d88ec89330ea42d8873f0e961b5c48f8499091230046758945823a0f6424483a9058a0b0c07281090222245c39786c983c60b3224ccb2d077b0ba416282c3029a0b4c0f18cbe804b2bd407e8025109623d447984210852239c45a88dd06660ef447b8883102212bc3f881b1093220ba257c46513c1126606182eb13220b4408e8127029a2b7400d86d9012624ac364819e877b23d444188f3085222d421088e70666237402ec5d3102206c4457882e804b2bd407e802510a2213c21084291a79009657a80fd004a01720d8c1fd05a20b3c08e823513262b7202ec9df12ee04ec471842111b6203447088e5117e1e6444888b109120ccc25789450fda15c402e882b036211244418991169506c62e2848915fa258c0d8875b037e1bf44b483bd093128b669388ec80bb12242e281fd00ba0ff4201859307c2048415c8643122a1d5c3b3405d83fa1b8436c89410cf624ac499825b00ba1d9a4c9c99304a9277e5238421158e291c214842113be2f9c54d8a2c97cf0ec44804a9b884210a469389df8f3a230c44a88b311de11644ef8afc948f234c45287ad102e240c1d8845912e62bf445d89df8eae1d6c36786fd1a4210ae4e386350c2e07cc1018d41183a0f74550402595ea03f40128817084210a46ba402595ea03f4012842b12ee238c2108be6894b174c252442b885610842148acd13be12241ec88c11a4e1fd24efc7ef08b604040c38697173122be1768d4488571fdc0db845b02020aa64d481879212247454d40839a4e2b32012caf501fa277c0128977193a10aa012c9df15ea03f46d8842912e622bc441897307b203f421488ff0f5a2294469813b0ba60aa441a8c9b0f4e0b741348a17004a18cc00e8d3b0e8900960b081fd0cfe242414083a1057e009429a80e50106061c2fa4a178ed61d7c523463389120f6434b86d905f627ec0df8a170c2e187c32187910a4e31c45b18ac0810707f4244867f12120a041d0893301060e4c2c682b3056a067c63c861d089215c4319836c8553174c47f860b13020aa26d8c42b1b1e064a3cbc5f70be211cc23d85cf0f2d363e2e98d7785de351616e82cf1a070a8c6a249df95ea03f4210841f1176238c4ef8883084204b42e98d8e993b10844bb8be791b623845dbcd2711610aa647d82a902a52c8e56580ae95eb2bd407e8bb71096231c44c87a1102223dc2d8874b12823274479813b1476237447388c70f4216c40b885c50e8e1c740e08ad5072222645f386011a062c8c53a4d038cc61a7a5f3cad508a216c439f875f0dae17143018d7713f52ede57a8d0317ce117e5db87ed08be2392681caf51a0636b26d7c459194536b642989ff108d340e57a8d031b57) (q (ReplayFast.packedGroup 6 0x41c69d873a947f27cc39f86d717ea04ec51f8809101e12246b54a3f93e61d2c4a080e509de04ec1f08d8714c6030c6c9882c92870ba416140c18182250c511ca3b10f222141d8887a928704ec51d82630dba28ec4a18949917e1e6444888db0ae223924a1ca3b0276222c51d85b1132212246a3858e91171df442488531b5e16c2131c2630dbb238c48183b111d9098e2778b7f04c61b74406426393fe26441f088188183009413180c11116214467182c4911720ec33ec3a916f503065d988511766211c51d85d3109228d4244873f0e921b5c37e89fb12aa04743ee815b02b20bbc02781c30181098e131888310f204ec51d880107c221ea131c2b71476098c5bf84d791da122452e4263804a174c15b85db04c6238c40687ed05de2cf44f389e500fa25d40e4867d02bd098e0128a3b0ba6135c46988a50f5a205c3d787f711da0bbc4f38489018204744fd86e10dae247c51f88350bd6098c51140c182b6056457980c1015d135e51d85d313e61cfc36b84d70fb2203c17789e7091209ec6008333023a201c0ad8af305a9135e4f9874b0cf6247c51d85d3056e176c09d83e11afa2bd40ac815f00a2049c02b888b09ae20b2445c5eb00fa01b439c457189122b2456a873f0e961174226875f123e346c2b8888a820b04ec0b8889108fa030c082882a8f2f1b0c1ff410583fa24cc12d82bf05660ad402381048dbb1e646d1423f85d6030c11f82d68db707f417d86db04b5094e0fe82fb04a61b6e0d58af88cfb004403687548c431eb445288d3021a041c3a280c3106a13c469d89028b6f364c41b423f847e092c2cc85d70152124420744f18b8a11642f0875d123e07f417d81bf138d0f862d8873f0dae09ec1d68489180236141fc8da50e921bf43a0891d0e9619ec3af83d91946115c22584f10b8e34dc1f0896889e3112c22b8333075a122412d8259040a080c27886030b962d8c35f86490d4a31c45ee426183561a7a0a7c48717d503f633e834e8073084c13082ab055a02ba012c039004a03f4479814f05a1099e1ec851700ce23c438983150c41053e21088e7085222d419988dd0f42226408e8add0dba250c38b871d0eca15bc279857d0b1212fc1e383bf029b2c245d540678a2e2a3c47840258072009407e8067029a2b6c163814f042a08940a8c7610e61053e1638227085210840a8414d8842053c0848111029a265439c414f88420b1c3b08a8a80cf00e401280fd00ce05344ca8421029e213c47088eb07b2122446087f5021a041c398414f885210840a78229165a1b6a114c10d020e05520a7c0e50852108446d88491166298c3f781b708b601fe53881870ded019e01c842101fa019c592842908421b6c59684290842236c45987ef036e116c1e1856f176a29c2033c2d1029e04ac0938051023a00e421484210b56009407e806711c222e447583d917ce12241ff86d70dea220c69782ef015e32bc03f84491aa21cc2033c2d1007210a40128067176e12240a7812b024e014408e84290b560f644fd86d90dae247437a88831a5e02bc0588a330762349c3c788ad0e4222f430b801d01160bbc352819f08921b7c5ec832107dd054636f89d480cf054409380510852108446d85b714661ce400e88b30f3a230c127813b0ce202c4133808b0452010c1878617078615bc316857d00ce2522114c22901d516de45985b70a2e23a407583c30ade02b429a854311de0bdc3cb46db9092210442387dd09121b6a5a5c45b054d2cb60418bb6964b213c47088eb07361fd254cc73b0e721d541cd872e94af213452b88de936b1ce40aacd270e4103ae54c88e88073009401c80eb136a049c0a68155058d26d60758039004a26d40848adf8222265400d49b58072009407588f5058e087c113882f11e216b43a0892b134a349447b4155842a089400d40eb807223d43d08899118e03f44798025109616c439f874b0e821b5c48f8941123a055408e812d024e05340a8834111ce2b7c46e83d918020f543f8810101d6242c15f89b5056600bc30a849f98be0bea1eac5b10e7e0f54519801a87ab24a43d08899049e007430085fb065a23c425c873709ea0acc15a849e865b0c9c19683d495bf239c47a85b10e7e22d4199856f18cd055647a85b10e8224743a589410e7e24a43d08899118e23cc1278a3b11ce05540728adf136a23741ec83f1071a26541d787f101d6114c48582bf0b220acc01786150c221afc3358571047213d21d7c10d075d055647a85b10e96247c56f807b02aa2bd60d582fa95bf239c47a85b10e7e24a445a8333089e2b663008bbb0599127e308866b04710ebe083801a807300e401282d1023a04b4093814d093e2a6c1d782c7158f0854112875495370b1c545c215044a1ce24f0cb19058d1b061d489e08c7f0394163458f8e921bf44aa83b10ff1113e36b892907fa163c54f84f6877b01c408683bd02aa070c05740398072113c47144039a4e22ea1f0c57118f100ae0c581710056213c4208849066616b456f8402805716c439f874b0e821b5c3af891f1256369401587a9119e3034480402b8b621cfc36b8da50e921bf43a0892b0ebe2a6c1ff84030b26162c1f083ad0666180c45e85710ece2a2c360863f00552a6e46188ef0f3a22cc56a8d1b08ba11342b88969037e347a227c03901fa0b4408e812d11b623842448a350e7e) (ReplayFast.packedGroup 6 0x20540048c9f0fb204340838d490e49029600480c1004a0294084810f0222029c0d281a113e61cfc36b8c3a814f029c4f9873f0e961b5c48f888103422e641688489023a27ec43c41a1825a068420440a793e6174c39f874b0e921b5c48f86fd014e2c1c65f811d025a13345cc859d09121e32053c7f511c228ec4aa848911d5029600480a5014e16bc16c8ccb1b5a1d04495874b1282247c11f8799112222fc472847d13b62bf416d8391089a0eb211fc0e513fe0a7403e85b6834b264c47040a58b5e06940528432834b16bc3a580a500120394060813b034a08fc42380bd0fd908fe39f86d71afa12246c28da50e8e1c743a486fd0e8224745d383d912aa0e343ee8c3704a6328450c41a5821a041c0d2823f1a9211f211fc10d020e069411f82ef0e8224742e980e507b21b2211fcd4914c5069669d8730832b1d2c2d740a5825a002406085af014a2de4086810710e218bc44040a58bb600243a580a5108e06543f6847d00fa2cf2052c741123a04b400480e5018200945e980a50b92069411f87dc834b1d2c4a081950ee21fa412988a2814b174c0968009004a043408382ef13ce183c69d830880130024052854f103216c43a0892b10021bfc49a40a580121dd44018809014a203c2448ac90e7e1d2c3a0875f123e24ac0d2881913b62d7c57e41a58012029440788010ba61ff456487490dfa1cfc36b8489100620240608815004a04ec406859b04f60f644fd82ef023a279c4d98485100e0cdc16a86a90d5e055c32481ab034912162448ac90e7e1b5c3a486fd0bca0f6458285a2814b00244008dab0ffa009402a87d9193e2032004c5af00121d2c48f80a5014e0ea466c40a580120294219c83b02761cfc36b8d6c84a706fc34f41a58a4e1e1a052c009014a029e58b8878814b002443c800910761d2c0048b79004a0e8c09680c104a6220440f82f7086602944d3833b0c1e06940538093138502960528794886716642e785d1081e110424881c3180a0662004c00913e61d2c48f8b6108651176172883688671d04495874b123e2ecc1628d4705ca1fe43ed8ad505f61504226845d037e30ba1d6ccef1055002653f800885b31d2c48f8b60847f1d2437e81b712aa116c2418afb14e221020cacc9f0179038e461879d112a041205ec941123e22fc3cc88910209002600485ae80230cec52f858e80130304012813b0e7e1d2c3a086d70ebe24ac11f83f9091236146d280090fba1fa400880e3175a02f43fc40e38fb61f741fc85d305da1fb416c8343090900464a08522801308fc39f86d70e8224ac3a5875f01820094004801110a60ec44234011827610cc1fc8da50912361400880e3023a30043cb40e387f236942448d8501c622fc3d588e481c709f42448d85027609ec4ff89fb075a1ecc0ca80d502d2191407186390b3202c42f540118912250409d80110a47094c499811d16e500461fc8da50912361441b88270b8a27fc008443387f236942448d85119e213c5f38901017b1714008c9db1a361b0c2918da907fd00261fc873f0dae12246c2874b0cf6247c06080250276174c177800908662cf400889fb023a1dfc4de81c902ae02f40cf8449194510ce060873f0dae1d2c48f867b07f200242e982ef13ce12243a3871d004a09f44f285b5023a014460085eb00f210ca2dacb1305de0fe404740118e7e1b5c2448d8502762cf413d89fb075a2dda004c5d305de279c012884f11c21aac08e85b51066030c4f280090bd607241c080110e6116d601286da847f1d043a580c1004a08fc3fa87dd0fde04b412987db1996174c17682d90b1f04b457d844105bd0b664c68ae0847f009411f884900aa36b211fc0c1004a0b6411f84999322236a11fc74112561d2c012812d074608fc4d98253032a27fc57e8449105635241758acb0eaa25d404981c3033d06564d987b3106e3524175819484a719ec48f8252832b1d3c0498381015e059c0ca423f825a1d04495874b123e1ea445088cf120208fc4ed8afd106611341c88cee85b31d2c02a879d1282247c46d82d905f606fc56942d985de216202ac2ef0ba6279c09683a31b3a183c4d98055015e07240ab806d034318bc18440c1818221f406088f50342039440882d91096043c3f888dd093229ec224846511ee174c17489d685b31e8444c88c709de04ec51a874b123e250433d81050fe236841d780c3105d068643e88110f42226446381a110962ecc47b85c50b5e1d2c3a0891f1256351c3f8891315fa0e4469a882f05ca0b120d0c7a11132231c09d8a350e961d0448f89410cf624ac08287f11b4220bc0ce826311ed067617587a313b62bf429a8449159617ac2ea85d70f26025c0ce819f05b2068414b426385d61e8c2e985eb159611cc23d8b110f25041624f8aef056a30f2060c0c1144603044418a3b10f204ec33e880110f60f8441d40c18182039409d81050b1e238c51d826311da214424483d9021e18822c7c105018204ec51d8263129204ec445810f0b5e2644244858e820b030407284ef1476041447688e309120f642da83a90c43245c3fb45b591c6122440b885114ba18843fb4105818225142da874b128219ec08289df108d041640684ef16fe04143f64945947628fc17483a90b5e1cfc3a586d7123e2e64244894513f528fe51d80c113e61d2437e8a3f109212244aa87dd021a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe403b800902ab2c5433840eb936a1cc201cc0250012003465280250012003458a8a3b02aa04ac0c2883f1a5e02bc0e4815f021a00e40758a330e6103ae5198228807304ac4758a63047a00e40754155830a0d040ad8995021a298c3988307154e08a2006c009128e0032015c7a3034608fa006c00d109600ac3f888f50f42226446388dd13e61d0448e874b1282040448582bf0b260fcc017879118f900ae012800914760d0400688e711e623d442587a311ba0f640aa815d00560674478402b80f600ac09589f30e9625043d1818b01ca0ebc15f823d007223120c5c07b030a0f520aec0250012003447a88dd02aa0f644f9873f12521b5c45a83330802047456c415593e61cfc36b815513f622d408e807b0057056c4ca83ae801b00340158a3b0db900ae0048947001a28ec015897308be211a015c00d14760024012813b0316013c03b807b005604744e580af038605644ca815c8317003451d84990316047424481a513e61cfc36b8da51802085c6c288bf0ae100ae24c848900561aac0aa81e6831700340048025132a062a11fc15f0392291a0f3c8bd13fe22c20c5c15b02bb0a7423e400d8012251c00640bd8c1601e617785f30be22c6c414405d81061cfa006c00d147608fc24483c509122b2439f86d716fe1fb45398c00801b002405e805d162a009451d807b030a00344288849108e12242d6873f0dae329c600823d048204741de873a801b003447f86df11d9003603d818513e61cfc3a086d71316062c244800d10f2300408e89950c32056a006c07b030a34bc2e982ef13ce02bc03c81c9021a0574006811d18022384695882a831701ec47588db10f634bc2e982ef13ce02bc0e481e702b902f6012833f0182062c0048025067e030458a80bd11fe28b445d40bd93e61cfc131887b0912220443983330179098e69785d305de279c0578077039206140af810d14662f8202ec009162a009402e826314760d0413288fb16fe1fca132c07b0a320de41af83270ec2266a131c025067e03040c5c2630316100c47f418b8912062a131cd8711d9062e539818a847f35f4476405d80122c54012805d00f6067447d88f9147621fc69785d305de279c05781c902ba237c0f3c11d0669067603d81850a320de44cd8a3b021a0d041964185824e041c0ad405d804a0cfc060805d11d223ec47c88b7091205564f98333017a1cfa02ec025067e030402e815511fe238453986aa82ab182c0aa8d2710e505562e982ef13ae35bc2f884730aae002c007801702a9017647688b311d615bc1e1874314690046532883280130044004802515790046008805d002a21f202ec011001200942df884b00ba143c28a88f311e215bc4ab887d105e174c457405d8022212c0048025033a239c02e82f911e2099447388b51022212c46e83d9086a04043f8818514cd017645a805d11b9068656184f880bb23cc199805d10f9067600480250b7e03040ce833e8023002401285bd0c12002400880150325038e0d087f4814f31741614015997e0ba42e98a3b002a0b0c0f381e5014d02f636b8d99089d023e2f5806d17c1020e2b78d08802300940048abd001200942ed85bf00221ff4041850f01c6166c5518a66810716fc40a8a3b101e35d428a86df102500460128009010616fc0ce81930b7e0be42778b150022211c628884d10920f6418a898f0786122466b881b08b60bb404787dc802316fc28782f9047e295c008848904c622c43f681b7017a1c042f642638912295c56683d9062a230457083c30bce1acc37b872b19ae0d4c5d2844b0b8e30ba008c8db116600443f786d514a508fe58a82ef07290676287802501c704b40608cd30599020e51d8083109e238447583d90912064c46085d31aee1fd2041c5bf0326363c071819d01061e6444888bf0fda15bc05e87350ed615ec2be8c7907920e2419c408389120f6446080830a2a068636f87f2833b174c3f788db036e04045cd88af1059038e4248d3d0dbe145442640c1825a1022008c941123e038c3f7400d8ba60b6c58a8be080130094060800911e623d400888dd001a23dc65c8c4b0fe10036006887c8023002447a88111096004447b88dd0f42226446389f315aa12bc3a5874108a211843f8894112562d9c417887d05b60ebc0ce4011801223d42d7884b10221e8444c88c702761d2c48f89410cf604143f8887d002220bc16d83af04c5004640887a1118e3682004c009002228ec476848911c606844bf87f683431b044bb400d997e0ba42e982c3002a003426681e50342029e2ce82e1014b110c1f34055923e250408240118012205c42880c111fe1eb445288d3004a238c02a89030762116457e88ed0eba1d5c3ad891f12821b3c37e810509e21fdc41a888305d6004445d8d21138e18d430b81f304061e4460e82ba80ab002440b80c111fe009405287f700aa043408384b0814b238c42881b702022e6c41a888305da174c052801109ad0296471896d1175015600488830012205c42880c111fe00942e9805505de029464d84b0814b238c476848905de174c3d7801d014a1a5436b89fb023a0e044de40a591c623b43d688a511a604ec052883505f618cc0df89090c2e1e4449940a585de1ebc04740098182009400480e5014a20540538109021e04440d087d9101a133c40740a7814a203405287fd0182) (ReplayFast.packedGroup 6 0x10444e3400d8912218c1d4883909062b9c243885d10ae1e0442a8601001a219c11f81d910b5003642a885d10ae1e04006881d199a085c39a8a1910b609244348c530afa14ec558423f94920c541e186b30e560d4c2be834d00c615bc44441d983b2207416d873d021a174c177878305ba1e9c138826d02ce211459141d9840a217442b8781042e151c387873502a615ec5c588690ad212dc19741bf80ce0024132886710aa076442a82ef047e215417785d310ba215c3c08205037e112422b844b0bea14d45aa87350e561ccc33d898b0dfa2aec5d4895c837f081442e88570f0206fc10b8700837f081442a885d10ae1e0424d829d037e207430b82170cda099c387867305a7151c6958768853b174c16d82f709360a740d5873d020e05a4170819904e2211214ec10d093632bc0d5885b00e6057a132c00910aa09940ecc1d910da11642e2885d10ae1e042f089630eae06fc367842a850b0f74560426590aa04ec13282ef0ba620e41428863053a0f64269885d10ae1e0416986f50e021bdc36b891d13f60fc4077810318e2190430881f3042d0b4e1ec8bd9093632bc0df8b2706721abc35382d30db21d8c13d8bab066d0b4e48e8d07030d0a1642a82ef04ca20e42e9885d10ae1e04006881d199a285c10b870117b20a1414ec4491ace05ac3d3428590ba215c3c0849b037e32bc19c885b1756092443442679212061c4e2893284cb043c17a82cb13920042006c55f05ee174c16d800d0bea1cf4422822f01260752103c3e302d902e610380b884c712244aa4207801205c44358861193e20e4625886d10aa0ba42e989d7087a098a027c207009d097e10e82310e89090612c8bef00d10616115872681730024435878110ae21743ff88610fbe27cc39f874b0e821d2433d898b0dfa02e424483b110da215417785d304ca043c16481ef19361e9c16e801102c207944338bc90e7a06141158241103902e6004802b0012218c43087ff10d627cc3a486fd0e82262c3a5867b0d0a1cfc3ef885d10ae1e0442a82ef0ba60034132810f04be0b243d382dd10ce07bc0b0826903ca2f2439e801d0456207429f825b01721384142831b016702cc04340b98a6a154c2fa836d12d2112459380b90941099600488610ffe21ac4f9874b10ba215c3c0883904ca219c102821684cb21542e982ef0349097e087800d00220b22006c1070019019e0c580670012097c21082650fbe21b4685886284cb35c421484210fbe2154430886310b612241ec895511821bdc41c891d05d208a4162805d10cd097e033825e84c711fc3058d6e84bf00244358a7f0fbd09066d3853f12d1004610e8010836b174c4eb40678012219400487ff036a0024210886110c6019c1d8886c80cf21842108863091210a442d8d7110aa0bbc114886700ce08fe667883880cf217442b8781149219cc37b872b15762e940338cae8453216c2bc8d2710d1085e48f894103f70bec15c82bf037e28a20dac009036a1ffa0f3c10d020e1c920dac00910aa06d40eccd47107106d6004886b10c227cc3a486fd0e7e1b5c42e88570f0204ec0da8343083e218c24483d907c231120dac85510d621844ff886d0ba60bbc4f9874110ba215c3c0885b1492219c0d2c9d7165e2112006c129001906761658cd1139232ca0c5c00910c9061618d85a3072213820aec0bb0cc5038e0f784de81a3138c2f840c98abe1292060c22b0591019e0318d42809f0c7426f402b90d621844ff886c804b08c410e8724802308c439e400d87ca2322004c025001200340158ca5107e2a142df833f0b7a030430489d513760ea400888f311ba22d4473882f00ce151c389898b0da50046008804f0912038c36f88e111720f642ca404f91d6236c459856f0786151c056402b801200ac03b804f0ce100ae0048947005501760728a4a807303241af893912e20de41938053060d00ae01c80250012003458a8a3b0682099401588f111ea0174479402b805612240ae88ff11c20344564415d89121b7c0ae405d80ba28d20aec8fb0ade28d4167873f046a03ae494875f09ea16245d5402b8686032447688c30f3a225447588db11d212e40158a9b0b5a1fbc07281110e7e1d043a481b708b61ce4494891d0dfa0fdc0ec83f109420e1418e856a81a31d244a886fd0aee25540754039867e0094004800d0192030401c88f511e6237445a88e7066616b439f86d715ba047456f815a80730094004833f0182003406480d113aa00e424486df11c222e41ec83150786335c22d845901d71fd41d48900807323ac25c803881a3089c1638111146603aa064c109024e056a01cc8ed11b622cc18a85ad0e8224744c584df03de00ac3f7863f14a100ae0878185153500360128009001a2a1441f803911321e8442588f111e60c4c473802b00ae01ec45a88dd066604ec1ec83150b520d3c0fd820d0d621acc36b891d15ba0fcc0688a0280570094004800d150a00e442588dd0056329445a402b950a0c4c47388f30b7e099c072802b02021fc201cc039001200340128313194a06d201cc025001a0024064807b067e0304038803902ba049c5198a9882bb0b4c12f85be819300e4004800d004a20fc189834102ba170428d8aa7019200fc49c415d80120034012883f00720c4c52b815d0fde236c45981b7169505762448b2d11c228343fa40398012)) (q (ReplayFast.packedGroup 6 0x7dc10482b50d2e1f0c32e808502f509de0c985d310ca0b7c0b5882f05ba03ec3d08899118e0a5434b82fb0372185c153868f0c4e09dc2e982dd163614c426a859d08923582153cb331aba286a14ac0fb1212061c50d8449041617d447885570aba1e4a092c55b04e20a52005c00d0016064c09282ef026e03ec0c3845b0fbe2e3c34c864f054d0496006800b032600ac09281370ba603ec484891d030e2ccc50d829b174e112422d84570b1a16442c985f50ee21fa416e8a370a6a09a40178791050b0af435f41258016049409bc697171d049600581bd01f600ac484891d030e04dc5998a1b0536115c5c7820b0d2a1a6436b864f050a2954092814a869b10f423f43278c3e2d545d28d9a854f29cc52a4137801a064c09b81b70ef104de006800b032600ac48e829b026e0f240db82a6857b15b437142a7923a174c07d881d05ba0a9c0de83f109420f5c380859d0c5214c452a8c9914d50a9e22485f5163609de64c82ce826f064c09b81b78ba60cbc16d8b110f4e05ac1bb41378326174c64d891d01f6176c413881d0c3e0b744f38269036e09dc3fd81ed1a5e0b4413c81370a4229145b18bc1104909de07d8cb7040a080c15341b7923a2e9c4848327057a112422b8b630b1a16442fa8ca10a6a1b8a03fc45707821282005c00d0056064c00582ed05de1ee43da8cdb036e0e6c22d8b9b0f9a1edc522807f0f89002e0c985d30eda1f043e382df02c2002c58782770f6a336c0db839b08b605fc3e6865f0cba245434b86f7020a29c43db8a450f8909de2e9832f02d61392005c1930ba60b7c0b0800b0f6a336c0db809188b6004e0bf865d1351002e3dc87bd0326174c16e85db13ce326c00587b71a5e07b416782d104f2090c09b85310fa616742b7840712ae20fc3e8400b8ba60b7c0b58c9b13ce05c40b082dd04d21db43e087c7056e0d3400e810302321d345cd801304ee09cc0d5800b09ca0244057434d83fa0cdc29486950d2e2f2433f89090506125c15c853b17f50cde0fe86170f2224cc34686830502125c0434335867225a465084bb0dc50cbe23d85630be90c9e4848a9c801b00ac00687cb11ba094c471400d801a00ac19387cf118e22643d088f5065b03ec48589d30b62164c3a587411282247415f8a37005e0cae3c88936864f0aa4580831b84a6240a154c7d513fe1f5a153c1f3178906d6121894e801b003447188f51106174c0da844908b635ec3fb41b5805600343ea88f511c603ec0de82a8801b00ac00687cf11ba03ec2d8887d0d2206d45c2869e801b00ac00682a70056327c12987b500561efc0dac2ef0369003601585b1001a0a9c64f8af10d210036015800d054f1f2c129c1bd0d3d003601585b10e82247414d874b0c520a143a486fd183e1a4400680fb02061efc19387b70656094c3dc82ef054e0c6a129c1f70c2a094a195c02b0b621a443a58629050a1d0448e829b0e921bf460f810312820ae43c8825384a6185a193c5b10e962504129861704f735043c882b8824b164c15982b5146e008c308860d0c821a8c190834704f604920dac44903690c6e2e98b110f4e05ac5ff84e4854f176c03e85d308f611cc0df84e50e9a156c1388ae885370c0c17f8891146e1f02142c0490f320c943b64267821e33a20c5c51509da139c1938c06805700ac0c54229898e1faa10bc4c70aae2b420e4c6350c2e3124240402b801200ac4304043948a218a015c02b008607220eac60919850726004886d0762218c2108abc8057010c004802a838721245228840834703bc142415b8dfa29c209cc2270585048e08687208087001c0048123008620e40fd81928087048c003800910c2010c40e8139107e219c1058071194a216a09cc861084210a46b8886310b608a4433820b00e3151c4ee8b308087048c003800910c2075441f886700861f7c0db845b0736218c52282a710b5010e0048007024607543c185db0386085c021873d03da064a021c2f7107e01c408680930346057c0ad8043039204e40578a4505560a6c19542178442084c39e41d590c21084431848907b223043ef8267032610a46b8842110c60bdc114885b0bb601f410b873d00e204340498d2703aa010c43488450656158c34442678842218c1ec848911821f7c11082130e7a070e10b819282470024430800704ce002443587830bb6001c64f81230fbe207417b885500fa085c39e8221021a024c0ea8845033e2b2c0e180af06270aac6ab4267907221540fdc2e90c8e2ecc69f81090e7906963ef81a505ea272410a82250e7906963ef82f50585048e435885d10ae1e0464f89f30fbe1d2c48f894110aa174c17781a510ce082c0fd40078012001c43240eb84560df205cc56f01d5001e00480070ffd019e1ec83dd024500360778b3a800f003405c8067001221841338487157a1e0c00388390326174c1748cbd05860b660f282dc800f116c42b8781036e04044fc89ab05f60acc15a82030d2e001c32e865b02ca05fa133c00900ce2af4133883905ab21542e982e917660b74161810902220a760f2873c84cf116c42e88570f0206dc08080550e0212741e489f9172626aa132c90111f217146324249909e21042848b52847f0bd417b881a842f174c1778c9a837f05a41b08016801b02e400488610fbe019c0df8009001a2af20ecc5c508b217843ae89410c2e) (ReplayFast.packedGroup 6 0x34443934377992e191c62d42bd8156002c014834f00561f5c22c87bd03260b3c57e875d123e0af41b9c2e7058a0b0c0f18bec869f214c22c802b107218241a78cc3059e213411a824314da213a1a7c85308b21eec0de834f10a611642e28c4d0ded0d3e562848910920d3c05e8a4110990aa61f28131081d09de16d8b3483c3044c3a740ab805600a415480ab01d711646a78afc817b11642e285430bba257c3ad86010dfa2b12055c1bd14ea240a014c0ab017a00a443280878326174c1748cf506e60b72037c47b00dd00a605e80ab1a2e02f447a827713e61d2c48f894b017a09dc05580eb0fe223d44f98741131624743a5867b0d0a18a439f87a1118e0ddc408887d19ea174c0b482dd04d207845e78283050214d41c985f5010e112401483f683c320443d08899118e039407c80e90592079400d823111e232a412d83eb00be1f0c5fc84bd03c2154c5b243778c8e308c16240eb817a20bc055887d0fe21e8c2e982db13ae0cbc611847305921e4c0df80ea817b02ac1bb82e9032602f21bbc0bd04ee06f4055819319ea05841bb809181ea02421b9c2c501b20dca1bbc5d305ba33d45d980d906e631640f282c286e70b0c58a803d03ca2f8210bc7d90ff60b6c08581130e4902f613b821708b6094c44180bd0fed0d865fb82c48437174c16e85f504d2086a10bc2770156094c10b8882817b174c05e434d9766036438642178ba633d40b081bd069a004c10b434d8ba603d410bc0bd0fed07b62f985d3113d0226314866100b202240be40ab84ee002c425834d015620e40c982ef05a21f7408e81bb81ea29545158b8e81570d3400580ab0ffa212c13b802b1072064c2e982dd05a234bc51982df034e03742208ce107f2070c1e180710fba05b450a811b06fe1354682884c80e30fe40e181b70376206c038884c8377145c2ed81ed0376174c5c685f508f62ce426382170f361cea1a6c2770016212c19ac1bd0d3e21420ddc473088d02ae13b800b109606f4421877d069a06ec17d86970d321a7432e864f0dfa064c17787dd01ea116c0d6826314aa05fc30b80d3015506ee1a68277049e002c42581bd005606ec08b87dd01ea116c1a788390326174c19a884d099e212420e83a316a2174c16f884f195628140d385351a650cd642581bd049e116c1a780f5066a133c42443358a2a093c425841d16a232ac08e8cb1028a015c326864f123a1be444741bb869a09dc005884b108620f43be83610892115c22588390326174c0db84d50a6a2c6c3d382dd02d609a464c8b8d05ae213408e81bb16aa0cd439543618056002c4258277037a093c1a6834f1072064c2e98c9b0f4e06dc16e816b1036062c4268547140a213c5a8835f87ce338448d862f136609e20c5c77f0a2a2e342fa818b08f6079459c873b0a622daa1a7c8411afe256c538434d801621446548c3110710c9607283f107ae254c0f58bed057b2d843da42778056002c3dd8277052b1ef40c982d1059e0ba45d982c301ae078c01e874c84ef00ac3dd860b03ef1efc2e982e919ea17c42f98d6f087e2c6c272408d8a923282037c55d0be900362e989cc801701bc006800b00561f2c46e88e510c2171445f88910f32182404681f7101a330c16788df173e08d42a1827711c107de1018b8f143e1a5c29c890912561d9c5528d40811b171445f88910f322e3c50f86970a7224244958bf30ecd01be005800d011a01bc30488f710ca07dc6618b9f11e20b3c4798543046a09de2b7871913b507de3d08899118e204404cc0f703e6080c0ec89db0eba247c4a0809883b303ec2a4853903a61a5c61289d112d22454228875715f9074e48489eb057611445fd40f78b8a03ec50d89ab122a06e43ab8afd18420336656896a811b0034005806f01f6182458088a90f62235c43680cd1032330c5cf88fd05a20b3c0468900819b06f45c789ab00421a5c34c81f31212193c5a089d0811b047411a856f064a2ca438b865080df182401587c70f821db43e787d70f7a116457e875d123e02343db852900de271a046ccc3173e1f4416787d3046a29b2037c20303b1002e00588dd00561f2c006806f032606f417787ed171e03cc43086990c9e322a037c00b0056003407b81930fda074c46e87cb037a174c43082df02c207dc13e8b1d13ca09dc40682d119c204c40998a450eaa25d40b6867700de0234066837307a109de079894b0d2e332432e820502fe11240c641f78ba60b7c0b082dd01e606f44158b8f1736332434b880d0416197446f817f1a5e28cc2248b9d04f103de00680f7036e064a07bc00b11ba00ac3e581bd001a176c4158b8f0d3a1bf443081930ba6279c16f82dd02d603dc40681ed1a5e0b4413c8ce11636291426a88b1089229c207bc26911ba2e3c34b867f02e206f445f879903fa2e6c1d08497050203dc29a808709aa02c423d897504ea075a005c00d0056002c3e7827703ee0bb443e41f781f620bc0c982ef0fe22e1466483cd17360bec0f781f70416082415a88110d32219447887c30c9e145c0588d2f0ace33fa142c5f31ade0d3213bc02b00161f3c00681930ba60b7c16e816104d209dc0db87f1170a1e8444c88c7135203ec32e8909030e05ec5998a1b0892114c23180270b1a164415982b50bea185429a828484ef064c2e982df02c203ec41782770fe22e1466483cd05f6))) (q (q (ReplayFast.packedGroup 6 0x3743ed410981a60b1c0f78d7301a60b141e48a3b05a204740938109120223f40c480eb0325042616282c7162a006c2e2814f11f2150c2ef82cf03260b940ad40d38b56006c069810918c20c9c45e856f032632141c8854b104904260848819102a3434409410981a60f24087811102120b3c0d3890111fa1d3c0c481e3106e2bfc16141a7846a17140d387a9119e23e43fa854308ca24ec54889650eba02ec62f867b0c5a09020d3c14f0586078c5558726829f15bc5558c850326152c172883081a70b3c00d8343069e034c40c88150ade0ebc64240d3846a0394131810f0222042406982c319a208b4397874f0e62053c39140d38036098c16080d30326069c07540d38b8a034c51d830a81a7043c18c80d3075a1f6a069c5c505a2064c1c880d2829f171449d84650ea21d743ab875f123e198433d86cf17860bec12c82550366053c0c0827f0d69098e3eb87d30ade1efc1318c84869f0d3c21383c98fae1f4c68687d0877b0b1c07283bc83ff29cc0ff43c5859e047411a81c2877b150c18a85df0eae1b3c3848cba8763201c409877b062a0b642ef81ef0eae0b1c367870901ca32ea1d7c77b0a961fec1d6c391032508ce1238245038e08cc019815e860b171418242678b8a343c49d881d04ce1f7a1d1c98501210e864d285510e150e6e4cb8547139e1caa1c0c42715090d8e4948a9f16910d565658a0903310d3e28f85be866b109c17c432791fe318445c4325845608643a2417382e60fc2185c30b11d50c86213883e86370c6c4a388fe863728ec2138a85095223e447589010b8a0c2c68a82d88617039408785e30fe90c162328c4712750b6618a854318f60c4203dc2c30bb20b1a01cc42500f6146401c402585d2250c4c2802484cf087c13342cb86020c1427942a98586261464440db92a6250c5d980db007a0c2a13cc0e513c5098e1c8854b0f7108f6199856f07be15f42bd84f307120f1c25f8968844b15f4241844906a907fe0ff884e842b1c443ee421186fe175458541ff8ade062c42041cf846a01cc0368841015e091c42781c38ade062a0ddc9031632174c16c4041962a0b4421382cf147a12a409681270b7e078c12e874f022208c4019815f0956071c1238040836f1efc3eb8bb305d2174c67a803d05ba03640f2874c834f064c16882c3058e0ba4167811d025a049c088823511de1d3c6a4823d120220642b7818b117a31840c488fc83170ccc56e8cb509f10626100854714090096113802482b7109c2df8a3d03c608d412781ef0ea21d7436b867b04ae015c0af84ab038e091c0208c6104621c8439c89f10e610106119851f00820d8a03bcb150ce201dc0e7815e829f011c31a865707e210dc1ee816482370b4416282cf01ae00f41b9811481d70ba422e40dd8b8a11942f0875d0cf62c541688427059e049c11a80d3058e07bc04881e304ae1c8c02b823102be20c40e38d0d048e20ca069c12d105a03942f140ab8f7e0b943dc40918122087c10a82250e4502463fd822b04321c92014c985058a043c161803d01ca0b44167812d03c61ce42f1872e803700ac01487cf0016212c43e801b05d20b9c47b87f1170a1714048401b8052002c425801b10c902462328c4e80370b0c16882c5059e00f406b81e3003501fe2e982df161e174c3bf816b0bd61c0c59c40298016062401587bb066a00ac00581890156214c01480498f7620ec41c804905a2047403f82ef03761f7203fc8390ffa20ec1678243109e15bc1688a331a5e174c3dd81bd108620f43bf877d05be0b740d38ce1015e0fe405881c30c2e187c1e1866900fe09f413c857d0a421ccc5b1815a80ff1ff41e18a3305a2174c16f80dd0e76007440d8211036e046c3ee4049907606f4421883d00fe0bbc17687dd103603d422d8ab703fe07c40098b41028a034c643804880ff20ec2e981bd05be0b740b0844100fe080442680910fba326c0b58b8d0316135422480ea812306f4048407f9076174c16f8161037a210c41e877d103606dc58e87dd01ea116c65b807f0dea1c0437b86fb179218a4330867b123a1c745a0817d07ee185c193838f01131a945ed407f81ea32dc420845b107206f4421883d0efa053c131807f094221241e48ab1083a185c31a82a90d4a18c439d8089003a1b5439a83f7174a0c82124c7f9055e0b2c32381e183c21fe20c4c02b069e00a4055802b04920c9418d82e90ba6094c2f281ef05d20b240728cf502c2174c0de80130fee06244eb432583de00ac3eb87d505d2174c2d882c905ba1d2c3a0891f123a1794192434f8f7e094c4414249832607bc16182e905ce1f5c3fc80f11af103ae4208a7107862d5c37d856f049102ae00580ab005603ac3dd41378b2e13146a240ab805204dc0554277906a09dc3fb413783de04da055c0ab08b200ac56a87d4815700a40f780ab026f0b1c07289a3026d02ae22c85db005207bc01583b115fa1f343ab875b07021b3c37e87c51a420b1c0728ba70326116457e87570d9e1d7433087c70eda07bc16382c301ca0b9c55087b507ba20140b286390cb500a6055802903250af61738cde80530af4014800b01560d3c01587d7037a21b416882cf023a0e4c3fc80f5156e29521cac2f105860b144e4803d04321d3a1c9c2e7175e0b0a1c8c2e5045a0b0a024c0491a950af607582bc8703107455e437990ce) (ReplayFast.packedGroup 6 0xa6018801b025e00a20d8c4610a92259433180bb1521058e2f0875d0eae250436782bf057607bc2c984e9061e0fd2066c10301de033422881b1121224ac656827b0d7d033600d8495019a03742e285e10ea21d74495891f0cf606c406982fb07b6180405b863703b6184c0b140a788a206c448480a704060afa0d8c01b092a033434b86730362034c17d856d016e1af40ed8d64825f125458a82d1059e091c122812f066a04ac05780b1032e0374066866308c215244b2419785fe34e444e412f859e08d42e284950f82037409784610a9230844b2892b0362198a097cb150f8203743da85c303260b3c11a82d1092a033405880af025e059c3a681b1003a1f042e2892b014e343c2f080e50f721124049819683631a5c33983b705f5033606e85c501461a5c49580cd0bc100a62e2803100362c5416882cf023a091c12280290f76109c095812d024e071c424873b039e057c072810d042900a60c982cf046a0dcc5d881b1084e01ec19a802905820b9411941b18f6a24ec3ae867b04aa07bc16382c301ca02ac2f182010f9a1f4420c82f8834f0e7c6a98396834311ac572848c813703ec2b781430c2e053c346871d0af615f41c483390135053e6cb8b32828706e4612805f0d32193c33a8ba10285026e00d84950ade03ec0a781f3040608140fe86170c6a1a846a0879113a20f74343868d0e6e1c7425f809a829f0afc484814e80430084230893c804303ec0d081b905f61a5c01080a6834303dc2b785c50c2e06842b98968834303ec22885e10eba1d5c4a086cf1666278c0cec02f0f21056e17d89ab0d2e080c0e9415984b6054602f80650bd1053e339872b167e096c2be805f0bd104de5e1895917c9048e02680470096068412c40c38186310c55f822b0e6203c60b480811a3a025c16f85d700e50206238847700e706fc2ea8016806300c443680310ffe00c403988690ade1e0442e885710723214040885d0f02215c06e87df0ade171400d87bd084e072c06986950d2e1a6c3af892b0e3a2eac11285e081a732142a4853901ba006c24a82fb014602ec05b857d0e6a1cac4f4867b0d7e096c1018d4101de029a039c8690ade074440e8aab075a219a018c01b006201cc3ba88031012206440a80d30ffa053c6308807127a118422882d1023a03c208cc93d08c203ec1288317014d03c62b78c850a7225a40dc80611571034e2b785c5075e177c3a8892903260b3c11a8b2910260e440e887fa80e700c400d80730f52233c45089010b8a00d4047884f01f631d447c8c6111720194662893d040607cc23080a70d2e19cc61283b4814f24ac65681d2811f1fd4567808385860b1453e8c4280e700c400d819300e6023c42980fb0106318445e82d1023a30c42494083810623f2047c8d70f6204ec2d58495011e062447e8c61117a01945c48b9708ce23bc2df80f10ff20e4c1738a6f033a33440f0408f906e03ac1ca82c3058a00f4688811480e715bc00d85c51a1a00d40e8803f00e6023c63080a701f6321416882cf023a08d424988ad110e1e3c04040a78ade074440d82eb0186321429a82cf1622351412585d704da0a7c6af8b38811f171401a87dd0ee21fa43f18c85010303dc10181f303b101ce2b781d10b8a00d4686884d0f4a227446587f310620bac0618c85059e2c446a280f70a6a092c2eb81ef053e28c425a403f807e0e443ed82e7014d00fe3f9883105ce030c68c82c4806b252c496893a8063006c03980310f6e205421385bf0a2a201c168811d025a203c61881c2806301cc0698b15003600c43eb87b11152235c4298901084e16fc28a8193117a00fc51d88ef066606c441b808100aa1fe40e582db02b2057c093808f0e9e165c1cf822f006a3392051c66305f5020638d8735047900fe42980e5007e29a416d8081106d00fe429890111ae22a43d887f900aa1b84168811d025a27c4477403181a62c5400d803f0fa61ea446788a1109e109c06e87f50396028c0ac815f024e015c08388330326072c16d82eb011e1cc42eb85d50062003c08bc477033d041e68781fd1ab21d72051c0e5021a041c398808110660b6c0c9408183fa0afc1678a590d1900fe03980d3003615bc0c9803f0232109c2df8515147615bc00d8c850a960b44167811d046a045c09181cb05b60bac588815f04963514051826d053e175c0408293001d048e167823505a2047409181ff038622b4443878f01ba1f9a091c849118622543ce80dd0fdd04663b687c10f8e1eec06e87b5190a14d42a582cf0f720b6c1758b1104963514136829f0bae0a5c04b84e4807f064c03980d30ade006c64285350a960b44167811d01ae08d401f8427025a16fc28a8117023207fc0e188ad110e1e3c06e87e705b6048a08cc849118622543ce80dd0fde0b6c5314117904a062c416403f85a2035c3dc811702320bac01f803d026e13aa039c073029f364440c407381a601cc429890111fa15bc167823516522b0c5a14083840a0afc041868680e7034c039884f11f233c469c82650a862abc084ca2107da0afa039c0d3003615bc0c983c91a1a109c42687a5113a232c64282d1059e152c08e812d024e08d441888e9031622dc06e87f305b61c9c0e5807315c503762e280550eba24ea069c0d3058e0424118822d043a098c06e87610e9d037600d81510ade32140c9854b1a8e)) (q (ReplayFast.packedGroup 6 0x108c544801b0c0a030c15b808119e233243fa40818036181406185db0ade048c0408091113a232c04d8866812308140a98cc90a6a12943ed408183fa062466487f2809f00a400d800d0846000409d8343032618142e980c3010217cc2f88d6f08de050c04880d10ab6005c00782dd022a063a000c029003618140068a430052006c302800d08462a241a181930c0a030c0e381e1039e00043ed87f5094a14d40a94001840a040415f868d0e3a24843128abb168626ac5f280470366317c316866d00d2000402784b90475073e0e781890fe9073e0fe8101057e1a3448a862512421c7434c81ce83c3181451e87d0839f07f412a804b17ca127c33682d2838f18142e980810be235bc0a1809101a20b741468942828709f4068c5650a5a0b72040c2e905da213440d818918a216e2006c01b005218142ed8081001a034445688870f1e050c0d088b90136216a0a1c0d1003600a40068081116e08140a1414f85da20920a1c6051992064c06187e681a3006c014800d010218140688193018603246468cc70fb503466628c8d03fa18ac3bb847905ee07b2006c081003600a400680d11082181464681430325034630281930b76174c068400d801a210442d801b038e00a2006c0810052006c0a7800c81b711d42b185f6801b1814006884d10ce23e406d85ba801b073c0e38065027618142ed8c8d0fbe11e417a800d14b6303c2fb85cf0ba206ac5c08a790ac6080440e41cf8c0a019409d85db191a1f7423c800d181e06ac53c8201103608fc59b41c78c0a16ec28f80db9a92036a0cbc4bd1729036e58a82cf032613ec06d414f803600a430284ef0a3e16ea07ec849151e0ccc07e4081803600a43028081029e28f400d86050342065c3e941a1839e25ba0cbc7c70f821db4302856f0326065c29a855d0aae15ec272873508de015400687b4832f174c3e387c10eda17fc6c685ef0b3a1ed422483d719b6015436a83f0829f3304302876d0f821f1c3e287d1161a064c0a7870f00aa057e06187b4829f0c546198b310a6a12943dc40d192860ba406840919036174c25281ed1ade156c04841438fba030e23c800c812311bc59c4081803600a43028a3d03ee1eea020c7d90ff60bc40df821700820242036c2eb03fd01060408d1d012e01ca018c7f5018620ca014c06d008200a440c803101f6235c45487b102861a5c34c89090c9e053c5e7861682871ec446b88a90ea6006c0c9886d0f66050c297833101f613bc24a8c251296185c30f866d029e1bcc376868d0c4a057c477822517e222f20b1c1db1779057e37086d507b20ff41c6848b0341050e43688d711521ec427788fd040a03ec50d875302861a1c346870f0c2e18d4312866d16ea2d0c60185cd07b608ec3c88788821b0c5459f8a4d0ce501b6014801b00622064036804082171fe408581e080db214c0c9886d05a20b3c5d8811d046a0e4c45e8b4509250106014881900621f5c020801b084e1ecc46b88a90f6221b4167833505a208d4123824511fa04ac0938b43038e1d3c05786730cea01b4484869902be041408687f88083006c014803110a62ec40c9886d00f6010417282a881ef0bac1aa4029806200a40b181970ffa20244018775043a08cc4ed853507d203da119c4c50a121d743ab89410d9e286c0f784e9061e27da112c53d00a6289210ec77b1026276c3ae891f12822ccc50d82b3056a083461287e4832f065c00d41bf8ff6085c55f41978b8a07645d883b082c7171409b80290062006c0df84ef092a06c40cb85c50a1203ec262816308a2118410e86d50eba32b44ed853516de07bc50d89ab0d1e06e43298c14843b131428481930b8a00d448f8941184a2ccc50d82b3056a07bc0fe820316de13a41ce821d0ab2089414882eb1aaa1a0400782fc844b1dc43f189d0843b20843bc8098832f065c3d28098842b1d743ab87590cf61b3c38e8259025e15fa078c7f310620b6c68c8abf045603c439341ff85b61dfc12385c31aaa2c4459c8477012e1584247811b0336036439d41c38fe60bc416182c50456086467b41bf805200c4277801b092a06c40df8867107214240e185350a96306c5b741c38036125427781b110ce13142e281c2837f006c24a84ef0362064c2e2803503b206fa0e1c5df0eba247c0e182fa83b30be463081cf8f3e15e20e1c5c50bbe1d5c367875d0cf632145488569025e2a4c28041b18a8606c20dfc84d0fe60b9c16782c5048a044c1bc41b18b8a177c3ae891f05f630943ab87090d9e19ec5fc8a91025e1c7c12c412f808e05045f181508053171409b8031003600a43db842710061dd42e287ff162a0b44167812b024e091c1228725015e071c00e80b100da185c0af8111021a1ff43ec879115ad046e16d819f0332024c0b4873a808b1fcc216883080531714018801b0052011c02580450eda1e0421382d1059e04ac0938247048a1a4c05781c700da09640af8673021a24ac49d87708213150c2ee875d0eae19ec367870917de09646368068814f1eec08d82c2805300c4277801b00521ef442b812f1072042428484c5014d0336484892b057232b45fd40a781ba171400d8495036203342e280a702c5042641c88670a86081469c81091b0104be42b81930b8a351c19a8bb10fbe219c42d893b0a86340454882d9062a1d5c1e383bf03de1b3c6508279058d) (q (ReplayFast.packedGroup 6 0x23bc20d84b2805300342b780290ffa07443fd8391100100a62b785c50002006c24a812303a204dc01480458b5e1d2c3a08747123e24ac38e893b0afa057417d402990a220d41c88882801b003401480010036125440c87b11152235c48188fd0b5e15bc39f874b0e821d1c494875f0cf62474613871d165615f42bd8237071201142e6876f02b101161c48bab02b213643b783db08620fba014c5c500022aac47d81c115aa29d429c854908a206e4608400d801a21b45558866801b13bc000851d0036003440c890311fa1f5c42985af0ade062439f87410e8e24a448e898b0e3a2cac2be8235110a0eec0758029144e23ba014ca8d06620f6454788bd084a0d64187899d114e0fca006c0010b8a15bc00681d10052013c0e08c4b0a860112027caab11f500a63ea8a110fa100364288a1110990006000800d003602b402780010052026a027c05d00ea00a4006800101a2145c43484c51a52276c3ae89411666286c2c981ef009d034603a805d01f600a4000800d0a2e006c0408947150622e446787a9114223ac08c86d90c9a1cac1ec82d1023a2b741ff81470c02324203ac00100360034014805d00ea145c4a38a831202213c4758a330b8a089c1ec8d2280bb006c000800d0052017203ac1d910d1017619081d90fa5013e27384e90a6a0c3c4ed89ed146d00a600d800d005202b40004029809e00a403a80010036020445e88ad0f1e221c010404f8052006c000800d01020c843e24029803600340008517150600a403a805d009e21b442e878110ae008202ec8ef0f3a230c44a80208053006c00680010a2e2a0c000800d003601740068029000101d6000800d003601d4056c605198501d6000800d0a2e006c541801b0002003403a80ad01a2218c1ec80ad10aa21b441c85c5044e33ec55487de81a30174056c51709a602042df8321117a21043e2897b0832171451982c711660f6467d87e7055e315a03ac001001a145c00d8a83000201d442a886d1072325c2b781d1103901d6000804f109223bc2b781d1105a325c0c9405d86421ef2014c01b0642013c3e6400d8052003402e88f8801b006c0068605173e000202ec02910ce006c00680290c0a00040408a95116e23a4027c3c505a100a602e800d0002006c014804f00ea006c302885b08462a2443440758102251c45c404f803600040278075015a31bc2888868815b0c54128869701f60adc42e886314961b544a080d080eb006c000804f0f7a21a428889b6809f0c5415b8605147a251c54a87d3119e23ac07d825114961a5c36a8941009d00a6006805d00ea006c00080e3003618140008081147a1f14443878f115a00a203ac01b001a017403a80db062a094432687130c0a064c06180fb0fbe15bc21d8a8d035e20740a584a5069214d405640db80ba0c54006807504a21c4c6188b2a80eb006c3028a3d152a1f3464a81930202057a02ec00d00ba000403a8077909e251c41c4075803618140008b9f10d2036c2dd405d801a01dc00d8605152a000400d805d00ea038e42d80918a3625e203ac05d0002024403a8c6b0349017600d8605000202042dd805d01b6210202ec0010122017403ac33307b20c5407e8a8f192a04f4689405d87b20c5425c807500ba039438280e3058d036e167819304ba250a048c8490ade26ec0484077801a006c03b800081230e6c41640778c0a020451e87c50f7615bc4dd839b0f7101d61ec8a4b0d96017619986d7130e0d8a027c2cf048601da014c2cf046a2cac38d891f12820172006c00d000200a447e884d009e232c44e87a510ce00844a388f8809f000400d87d1084e2a1447c856f0002006c2138a8511f2219c1ab808105a20b3c474804f116d00a6014809110a6235c45487b10002006c43682cf046a090c4808b2b0e361c4c4a0891d1316020445e807514c2164c19e40d190721e0442b805c812300a455585430b8a000400d89db0ea21d743ab875f123e25043678bc300ee2ec44a3883910b60c544fb40778f522284427805d94362ccc106832a8053000400d80290fae109c54289010ade000400d8427150a24044368357194a0b4416788ef117a013e08e8235031500a65558001003600a45428427009d00a62a189db0eae1b3c000801b0fa6109c4348357194a01dc475805d1171003601480010036064c64b800d11fa20c4687875d10ce247c17d81af14661fcc68c8cfc801b0244040800d013724044a3886c801b171400688b9128e216a048cc970ade026c0408090813705c415e82e703a233cc1bb40298002006c0c980290103108c6524029992e16ac01480811a8e2a1404888b9063621a2048c091117a2aac45b409181221fe43f983a10fb502462b7809111fa074441840918ade0e6c41b85c51276150c38540818fae1f143e887b907421f4c027c9470f7900a621387d70f8a1f442e2800d877a07bc16c40018326000400d8029001a02043fe804f01f6181406187d9035e0f3417d85911486201c0d088150ade324a040c6050326174c17487070be235bc237855717710036000801b0052020404887fd0c0a064c061800d0fb218ac6644091803600a430280010326174c00682e90be235bc06840818002006c014804f8c0a28f43db400d8ba60bb425280db0ab617cc2378bb88003006c0148605001a290c0c9801b0052013c0008605001a) (ReplayFast.packedGroup 6 0x150c02285b10e7e1d7c5e186d701321d1c38e874b123e2bf42288cad18420db44b4864905f602ec06a857d0ad218044fd80931476251c47540938fa606d43e8404595fa114465685c51842006c24a856f0b5e1cfc36b89290ebe0b2c5e18bab0d7a1bbc24683f917ea0112010c0050006000445287ad11a6024c3ea802111fe02d44ed8d830a1a13143e440b591a61eb4452875d0eae247c4a086cf1666286c195802f13ed024e441800110d61eb4452824f003628ec4a388ed11fe0c6441a8a33012602d42e2893b15fa1fdc22481cb05d62c446aa80cd112502d62b787510eba1d5c49489410d9e01d2049c7af01ca04043fb82eb162235544498477159619c203ac3d905760afc2c882b3056a13d411c8bd707e501765e68c14805b0b6c3d78d5505ba326c13682710e8a170c03a8892800b0014001802d189616c43a0892b1a1e017441d87e1103e087c639405d80060014016805d107a1df42e285b10e8224ac610873f0ebe2f0c56a8cad08a21a7c0dc896880eb024c08b405d8b8a16c43a0892b1842343c56a8451192e16c43a0892b195a304c0dc869e805b17140008851110621ac01a87f705ce251c47f8aab027223ea002c003000a00b42d8873f0e821b5c495807500ba02663b68a3b17e901f61d182c280bb01742d840758f7a099c41c405d8e8224ac68785c50e7e1d7c5e1874b123e006c24a804505f6017433180b102aa036c3dd402d8006312c002c001114a1eb446988510faa220c4358a3b11da0f6400282e505ce20d43fb8d0f0a9611943ae89650d0a317c23285c5060a2a5c01680ed02ea185448681dd050d001616189851245000e00180051032000448185af0e96221400d87b111ae22a402a867b123e1d4c3fc88d70f6212543eb8da1039620dc03e8b1105d629a40684005800600043038001000a1dd44018809102e0cb400287b71002000440b85c50b5e244c3a587410a96247c49587fb05f624ec57e81ab0fb2112417582db162235545dc809703ce067a022c5c5003612542b78044801b05742be40058b8a000400280fb001a16bc48789d30e961d0409b85390a9224f46128629123a114460a400d914a1eb44698098800b171400d8495001a16bc487873f0e961d043a48747026e14e42a4854b0dae247c33d892b0d721c7417d893b15fa038c228825900960574331857d016215bc30081630cd619bc35e861b06020c0c00282ff0f161f0442b88a10fc62084437812106a617ac20288870b32281c44a400d8b8a000400d8495114a1eb446987d5110603743fb800d11fe01d433180b50162034c41a81fd1341034e0e587af0bd60a441758b110bae224c23b80cd812e0f4c0cf40758b8a0bec34b892b195a2bf4610815b08a2040c07786bf1a820332006c0010faa006c45288d30f5a03743fb81cb0b8a15bc0e880d3106a1a5434d82eb16221d7c38e8d5511262eac2be847716b9000e0068003103201d407e88528213185c07a8a2f023a0b5c11a825503ea18544be8d69071a114c4b440fd910a000448185af0e8e1c743a0898b123a1d2c33d891f0e7e1b5c48088d70f62006c24a894b184a0bec30b81ab0cda03f441b810911fa13140b18065025e04fc45e8b4d0afa142c56e8bfc8213151c05b40fd8ff20b9c16d8b0f021603460d38477147102de5fc857f047604bc12c40758006206400687d70002240c2d787470e3a1d2c33d891f0e7e1b5c3d8886d05a20b3c17d811d025a08d4477825918022b7405b860119222d32001c0010006205c3fe8c4b0b621d044958d0f0ff601d42e28001102e284c40940038006171400680d101fa16bc3a58741026e247c314891d125617146108d0f006a04ec53a8afd195a30940d5844908a230546208c2f182603941758b5b023503f6000801b092a03de2e2803511a61eb40278d0f0eba247c61282fb0c2e19b43ab86cf0eba19ec2a58c63042a04bc0ed823a81a303442d7874b0e82247c49585c5184230945088ad5195a320a068c0010036125447d802991a606c2001c0010006205c3fe87b71002351c62587d880071714006801b005203442d7874b0e8204dc48f867b1256000a018c0311101000e26984950b8a3084687893b05f62bf4656845101c6096412d81db047619ac33386bd0006083a071c0471b3d036e3e987b50f7202ac6a48bed14ed034600088510faa23fc43582d1059e049c122825f13c100a62e2800d005216bc3a58741123e24ac49d805d9a1e17144898afd05f6150c43384490356213447c87d10fe620c443f810f01ed00a6000801b092a23ec6c188d30f5a17144ed8a9110d61d7448f82fb01760b3c0ae8617046a11943168108801b000400d8495001a00a402e88190f6222a446b8903146a15bc3a58747123e1c742be857b0712026c2e585cd187d026e2b78a350e8e1c742bd857d07121d0448e874b0cf6247c39f875f175605440ed8c2512963654374405d800215bc02e88170ffa312c0e887fb00eb200411681be80bb15bc2e28001024600d40e88137009e16bc39f874b0e821d1c494891f12561c741658c210af614e4612896b15f9013e4288835110609dc5ad4029801a0004303801b00521ec445488d712061f5c4298a350ade1cfc3a587470ebe247c38e857d0af622141dd83890722351c41b87f905f614ec0d981ab067225a45d5848b0906))))) (q (q (q (ReplayFast.packedGroup 6 0x1d603a81b30d3d01d63b687c70c2e1db43e081010b5e1d2c3a08941123a0aec04a89f480cf01540ca4021800a000c00d849500ce00843df887510de1e1451d894710f622045648a750e7e1d1c0d989290e3a02e2010c0751476251c0108849109e2b243a5891f19022b243a3871d0e7e24a4421877d107a006c24a80b9813a1b142b7823d004b15ec2be8389079500864a3824f0bb60ba401289431a7e191c01089850e4e07bc3988547135d01d603a87ba80cf00140018067100220ec2d7874b123e32042d787470e3a1d0448e874b123e1efc51d887b0f0a21bc43a8617017201a417d40b987b21e14437887514f60e3406a8453103e25a417989bf13722e944c2863b030901a6321862d0b5e1d2c33d873f0dae01a2033c005000616bc3a5891f190205c403380b910861df430b866d0c8618b40b880b90ffa16bc3a3871d0e8224743a5867b123e1cfc36b877d107a174c00d849505f606ac068881b05da036c03483d910861df441e8a7b071a11242298bd112d22e9442640db85be05843fe85af0e8224743a5867b0cc21cfc3af895110861df441e84951092106c0968cab09de058c02b815701ca0112068c6430c5a16bc3a3871d0e8224743a5867b0e7e1b5c421877d107a034406a806981fe03b40bb8c710c2a168c56e81db068e01a206ac3d914f60e342298ca112d214ec2bd40d18b5e1d0448e874b0cf6198439f875f12a2210c3be883d109204b416b823504aa2fbc0f8861501da0f740b980448173174c1748cf5058a0b744c28b15128604440f2837b02da04ac168406780ce1eea051c051026602ba049c44908a617d4650809280cf1edc2d787470e3a1d2c33d891f0e7e24a42e982e905ba33d40fb87c70eda05c400d8495093e0bec316866d0366019c0b187b70b5e1d1c38e8741123a1d2c33d81610f821db405183f907b2338416b823504aa2fbc0f7806905920394572892f071a114c1a58ca10af9028e2d78741123a1d2c34286610e7e1d7c13489510f8e1f043b687cd008a03940ba82c903de07946548281046a1ee416b822b02621d32022c6390de201145ea86030146328423180d107ed028e1ed8453087101d62ed81b71285019e3e3876d013a1b143e085d300361254277856f0af615f429a83890bea0f2c23a846f094e128c1a1823d09ca0cfc3e68415082604cc10840058006000400d87d5110621ac2e9800510a2019c40b894711fe01d43fb84790f4e0bbc0b580a3106a10ec47d8a0f0be9028e0168a3307a501d60008817110621ac4a388ff0ade28ec4768003000a21443d688a50202028c34a86971252242448e807481470004441886b000a21444a388ff147623b464080010f5a234c30b810107b2229417d80a30b1a0ce42318ac081471eb446986350cae04041ec88830ba6229405186cb0daa1d7c4a08661175612040e482bb091623ec15a879102ca009c10480b90301034e2248c76814704042e988d30f5a22941c683f107e61124229817912d212fc04a86870d1a1cdc341879101460c7441a8c7711f5028e29d820905110256240819d0575019e00087d51106001442885d311a61eb445287af0036125403387f708f21e9c0e582ef02d2059c0b582dd04d2025405780b10c2e028c34b890915d603940818acb066e20d204ac27304ea0f4c3a28095112503461c781808173112405c406780021f54441800510a204042e980670d2e24240c382bf089207f44f780b998ee20d2033c0010f5a234c3ea8883000a214445280550e6a1b540808105093e0bec34386430366011405c812100ce0ad40d1838d0e6e114c4b48ca10a4a15ea022c58b008902e600087ad11a6220c435800510a20bec0d986390de22294082868d0c4a1a1c24f80550ed61b5408085d30036125405c88ed17aa04b45d5860305ae23fc2b68235168623ec262859d04aa2fbc1eb81f30f22130c39b40b98002234c3d6809d0d8a1cd437086d507b22b741ff838d07e6180405c8b4d068a15f205cc7350e36000446987ad114a006c24a823d186900162ed8ce3058a06ec1614003800a00bc00180011206235c45487b10659024e29a857a800700140018852808b0e3419c400380060014022802e80fb06bc07a8144808b000448185b10e8e1c743a0891d0e7e1d7c49486d711ae1ec400d8495110a21b44a389010ade01f402286030916024c3fc82e7192e20dc4cb88fd044e0922049c3d90b621d0448e874b0c521cfc49481af01ea24bc517814b071a047c1fd8023133213ca03ec947120215bc49487b311ae22a43d888ef0d9a34bc16780af046a02c427a80b90c7218d426086f1133e2f52017c003000a1f5c000890311ae22a43d8824f003622144368a3b11de251c56489010e7e1d1c494871d005e00e442940458ade16242fd84f515ee0d4201ccac90e8e1c743a0891d0e96250439f89290ade006c24a8075020200360068a74805f251c480856f14760d0447788d711521ec41278021132e08f42be88fd117a0eec1ae8038804303ac03e4005800a17140108045027603ec485893d0b62164c230873f0e961d043af89410c5224744958bc314362df414d83f3195a00bc0e9404580420014001809301a2276c68780450a6a150c40e886910ce088c286851281a3244401040cd82521cf2049c911008a024c05ac9471141024e2e2891113b6) (ReplayFast.packedGroup 6 0x1fda018c0e1014900a600888d3114a1eb400984ef11f600a4018404f99ea338431782e90ba60b7464d8d55166a00b41af4031800a06bc027862900b200c2027c00501ea0f6436a86e10e6a0e341f88ba508a600844b4865100be1032018c0f50c5219ec03e81ad04aa07d4643402987b20014032831504b219cc33c867b123a309c35c8bc714960d4c25e80e9078e2492009c0050006004c4418785110216bc027874b05ea247c5c8401380360044002824f0006174c1748cf502c200a4655811d00a204c401880130b621d2c314867b00fa012c02787f508f235540378b9d001e00645f0403180060ba42e9824f005232ac08e82dd04d2006c008800500da16c43a586290d0a19ec03e804b009e23e4018820100f3151c141406d85d2174c1278cab026204cc67a88ff11f6062441a8b1d161e0c9426887450592254c089820680bb2f3c1f9838d0112185a027c0050b621d1c38e8be50e9619ec314873f1252006c24a80030bb615bc165857b0afa026c1c48079067207bc48c8bce8027000c2e9800511fe15bc01a87f7035e013c07a85f50892004a027c5350af6323c39a40358ba611e46aa806f173a224a010c3d9179e0e3402e802107f900a6127800305d2174c16e8d03000a04ec67a8ce105ad00460438003800602842d280111072213c01489470ff900a6001859f1106000c0508011107200142c08853006a1f7412788cd0b4a213c2cf88510bfa00a44268509044a2104483884b03a2206c16d82eb162201b46aa82d7167204c4281873a8053000c00280a10022210c42985a5017a06c2008c0030b3e00a41b780c510d600443ff8511173e2a0c304401180522154001802910da00141b780c50b3e21ac2c080350fbe0b9c5a882c513920b0c42d80e503de004408688668053000c2cf85a5011e23fc0148947102d00a60478005000616042cf8903006a16940508029009e03dc2a58a1e80530014001859f1206169447d80bd0051023e00185a70b0202640478947101e20645a883b112ce076430440998006167c441808f000a000c2d3809916a20b44167811d026208d412280ab05ce0b14072811309261c82055c0050006160404785a701322d44168811d059e08d405585fd0ff207443ed8d010722070a055c03501ea124c45e40998b0223bc6a4803511aa0b9c4e482c3058a00f4468408f800a000c2d285810d1600d40474005800a02842d2859f0132029c05588511072213c466812d0842077c2df8877081102ae053809901560b52066ca3b174502ae0028099014e167c00a8882814f0264002859f014e2e8c51d886a814f026400285830b02029c436836f018a02e45a8886710b6150c18a84db0e121d5c32a40a78132001405580b90b4e17f451d88ef1a0223a204cc0050142167c05380050142167c2fe80988173259c19a8608815728ec44d40a78faa0a543dd409991061f5c3de87bb03a202ac0534093898a1e6c12f407f85de0bb43ed407987560562039c9bb00e5011e1d58046805b0bac016407385ee01fa023c04702a1019e2e98078809b0ba41a6404585ee0cba01cc2ed024900860268b4c801b0bac03940058006006c24a80050042003442a885d0f021f7c2e9847905de0112006c021000a000c033800d0f7e1f841d4883b0f7e1e144378875049e00e2006c0670042001400185af0e7e1b5c04c85af0e8e1c743a5891f003612544a3800d092a251c2e98be505f605742be857f0ade14d43fa84790be9003617787e90fea15bc00640678042001400185db0036125403387bf0f0a16bc3f088010e961d1c1d4891f128219ec38e883b00ea024a05ac47908ea11bc3ed8b0f112d02565c685f480d306242a38bf904022c7a033c0050036000c01085af0e9619ec02587470e3a250448f806700ea176c24a80930fb211e43ec85d305de202403482fa81272f9417d8da102ba038c2be857f03b62aec12c825b0ade15b411d82030cd6184435083650aa901d607782b50575019e01080050006006c24a80670b621d2c3a3891f0e3a00543ee82fb08f2210c3ee82ef0ba601a60ae8ab30afd019e2e984950f761f1c3da82e908f201162fa85af0a6a1d2c3a3891f0e3a0bec0ae857e8043001400180210f7a215402281fb107216c43a58741123e250448e8c8102020aec2c988550ba61e0442b885d0c2e072404a848110ce1e441fa8209089231dc40e40458b5e1d2c48f82fb036621743c0861710aa174c42b87ff00ce20e417482dd04d233d40b085af0e8224743a5867b0d0a198448f873f0ebe25443de801b092a0bec0d5806910c6106c02280e501fe03b40ba82c90c2a07bc0f281db0502015c40e815704560332034c5af0e8e1c743a0891d07b201a41c6809307e10086002802100ea02d443a886f0f0a019c4008039928e28ec440803910f502d6002802100ea02e451d85af0e7e1d2c36b891f013232044a385af0e7e1d7c080874b12820aec2c68bc305661d0448e8929049e185c336823902020aec2c880b5012a24bc4d888ea816b0c0427b80b48173040400185b10e7e1d2c3a0875f123e250433d891d057616345e1804b190202e2025c047009609643ba40b98202250415d82b50566164c15f85d30c2e02e440187e503920254104881307ea034c3fd40b98ba6040402a81fd040a0bfc1b2836906d6208460880d307e9)) (q (ReplayFast.packedGroup 6 0xb6c17581271a06092c6aa8755053e0a4c0eb4029814200040158cc111ca00c41c0802880630284000802b19822394016caab11c100a64068009840a0022002c005004b000c4234021800a1eec05080010f95007602a80130eba11544ed808d0a6a06cc031819116dd004e64285390a92015439a875d0afa11541e389688013171463285430b222ab44ed4007920a276a002c00310c2000c4718011000a000c003880d11ca251c66088e10b4a0022003c00300220014406894711c2169401583211556237a002c00311c6004c1278003000a33040038a3b11b10016001800511c9004e00287d5010e1f5a002c0110bb6093c0018005000e18242d380cd0b7a108446d4005802200142ed80030026238c05c88e080270044002800311c617142ed88df11c234042a18bb10ad22a442ef88b100f61d743ab81ef0cf61c2418884dd069612dc12b823516d1004600187ca800b000c686831911be20ac1c888788007000c008883b000a220a001c01d00060016002859f0b621d2c31480fb16fa04ec3a0891d0536250439f875f1666009419640038026000c2e980110fba0bbc64d80210052206c16d807304421cea014c021049e007400880030b3e006c00987dd08f2174c17788391aaa025442682df0efa210c41e80050b621d1c38e8741131624743a5862902762acc4cb857f0ad215bc427824305ae0474670803119aa210459883c703f23652010c01d0022000c2cf801b00261f7423c85d305de20e46aa8095109a0b7c16e8c9b13ce1df4421877f000a16c43a5867b0c521cfc494813b0ffa0b3c11a8d03054607a412c8ced0b86199439d82d10042015c0458ce11082067c20b833b079e12b2013c1670335007600980030ba60044002813b003a02842d288cd10a21f7442782ef05be296c220884b009201c44838b511081007600980030ba60044002801b000221443fb80fb05de279c64d82dd006a09a447d801d004e20d4105854709920afa013c2ef1aaa174c64d87af0bd60b6c0168b0f055a1d144058036803b21ac46988a50f5e1eb4428881713de0b3c11a8d0305462bb425880af05660ad400e80b1124900962c68bc2802700140b780110026009400280f500821a5c48482bb056616442c680751436197448f80a10002234c45287ad035e000c2e98029106a0bb416e82df04d205840bd817f004e112423184530c3a2f441b688fb0ada14dc373402980ea03d40d782a70cb2185c042817b0306114c0b2402590a200042d28076802700140d78a750082004400180050d2e1a64484891d0c9e004c0008585014216944668b710ffa212c6348024802700a4002801101ea06bc00185d3027621443d688a511a6205c435801315d6279430b82df05a202c40518ce08083252c0024029800a004407a81af00060bb44a58697123a004c0008585014216944668b710ffa212c646802598a231ba009c85113fa205a008c0030022012c00987e105ea0d82009c01100262002008c04b0052000c008859f000a16c43a0898b123a1d2c34286290036004c0208947004901062e982e905ba20243ba87d90ffe11e46aa85f5008214d458d827d177232641c1806f074a0b5c409811d0062039407c82c9033e07bc0d5821b01660522018ca2f028e32ec6ad81b900d500a600180110b3e00142d887470e3a006c009813b00960ba42e98cf5005200c402687df026a11e402185f4809b0b4416182c50c8e2c54098803d17c100c62e982e905ba33d4670803100661f7c23c8d5512a6359c29881eb09a100ce2e982e905ba33d401982c3058a191c58a803d01b20df2014c2e90ba616ac3ec84790051012e002816f0021010e2e982e905ba14d458d8033129a21a2019c9bb19320b32014c5f50a6a0932008c01110d6004c0018005000216142d3836f018a1ffc28881a5008631bc0d7885b00522192008c0110006004c40b8883009a33d2014c3c316e2116c4c140138006004c012c85519ea174c174894317660b7401e80d90539004e009859f0022169447f8ba30006001467188830ba600a4305806705090086032804e8027006c00280030bb604ec009888300661f8423c8261017d004e00984ef003612540088005049e000c2e982e905ba008401485b10e961d043a3891f0c5219ec48e898b0e3a012c5f28033009e019402f809d0d8a00942b4805100a613144a983d707ca017407282c903de07941188ca9061208d4581405385d2174c24a80f10fe609f423c85f515662c6c2b2857f0706011a028cbe50c2e19b400182e90ba61254002806905f602d455980b6809f30240b1866d181500ce2fc800480530ba42e9813b0052131401a809312a60b241f283e3022a283c42f40298f5e0ba42e982dd19ea23ec01487f7193611e46aa85f50a6a2c6c4c48893008a0e641ce88351932080445588bb0676105c283835b099a0c3459a8033059100a647d88d3114a1eb40b88b8311760cec20b8c55141605b409981a915f500860018cf505d2174c00984ef00361254002813b19c218bc16b823500a600c42ce84c5005216c4654873f0e961d043a381ef0dae18a433d891d0e3a0b245fa825917de2f9407280d900ca017c5e98be1013a044c36280250ada008447487ef035e0422014c0130006174c67a80310b3a1314002813b19c20b5c11a82e900360044476804f0052) (ReplayFast.packedGroup 6 0x6640cf8169168d01a60398071001d00ae034802a80f701a419c405580d2015203cc06908d101060348638807f01a430b4019807e010200bc5d3000621e2007c0170032003c0194077888611142ce402f983200ba00ac5470b65002e00a800a80eb125423f4059838a0162039c46f00b101c623a805880db073402c406b88f20162034c003117d019e050825280cb0ab4155803480c309c42ac829880bb17144894029870a0c7c01483ca80b700dc2ce40598006237202bc16119e9014e2cf8000809309ac024404d928e0122022ccdd009101064a78048807f090c024403d8996012201bc4c5009100d600189748067000c3aa40319262082c2a38b20805f3284020402d835e028434f402b995a11541478d3080531a9436340258baa1672010c70912a20ee42d7401b85ee011435d85f08027150c46f400d844608a2005c2df009a3384019400982260302003cd1d012e0032002c007092a00042cf800500061f2c46f887910c2174c00a884700121b443f682ef05ba09a4005882b041620ac2d7874b0d0a01e2005c9e713ca2c744ba847d15950026001800510c21f2c43c8015108e237c4488799117e00042cf85af0e96247c4a08c810391001e000859f0056006c3e540058002167c00280010b3e029c47285c51425001601788de800300d40028001148a001a000c03f0002251c0024001800e0014004889b0002004c030809100160b0c1628d11158d004e44d8001000e00145198009010200a4005805305890016010805d0062001c00980590012001409d82c3058a2db45a8803d1a22045400188df11c231fc0c4882a8027004c010800b010e00fa010c013000e108c25440138026001c010841d157a000c0038021083a00945a788e0804b2aac63088de804300dc0058037119a00940308001000a22fc448849510c217143cc880d000e00b44b088df0eba1dac28a89db195a2bf468785350a9220ac01087ed08d210bc2188bab0c0623842b48883182e27041918505185a08bc0068306806f00dc01fc0c5007d00de0308009000e001409d82c3058a00f416781e3006e092c5d8805b1a221d52029c8db1872342c3f6403781522e1c1684009801200dc018400b919a002c0294037806e015a030c8e509fa000202dc0010766161a02bc0070012182402b85150b75015e00480050006239446f88dd0b8a150c50f4009800e015c3028a43000e0204003842300ae181454480050012220c17682ef0c56332403f87f308761fd202bc0090142000447280090142000400380570102203202bc891117e1e6400289610eba276c6878549105600844ec87ec804332b44a584550d2e008435f402d8b8a02840008891117e1e6432a875d12c200b2004c88300120ba40124051800620aa004c00918c2001a004c009004a0b9c027c0030fd90026002800311ca002446f403f8002218201bc2e91105001e00380348063000c42380a10016211a014c58700022372003c007000a220c014803f006e00c44668001108e02b4005403f800a001c4418029006e00fc0508024807f000440688470016181406180c90fda15344154029806e00a4018c0250142077c0054029807e00dc2e9813b119a00044238029116e216c4a382d11172338421d814f05bd00a601f8037119a000446d884710c2237c3cc88bf1122002c3028947018623843f684b9066600c40d78028807f00dc01280a10016000430280c311be20343f6820500ad00de043805c806303cc0d7833300b6018402882b309820aec3438929006d001e00380348043242400e4007800e004e00188e4800f004c00381d50026001400188b111ba2034430806505a206f408e8ab88027001c0028883007e028400088b10026145c050800111221e644308947059e2a0c470823511b615bc199802109f1004e050800110c202840008013116100765f98d4101ce2baa009c0a1000220340328891117e1e64027810703de20ac00987ed16220b6c1758d5503ae158423b8097150e2dbc518826d1a060ac406580c705ae027c1d3819f01ae00c2009c0a10002224445f8799003a339c009406385b630e45ad403f807e01760018860807f00fc28b89471506226c000884711c2325c18c882a807f00fc02cc003101900fe01f81af00ae07bc00188b1108e019416882c7129604740728d62807f134c00188470fda0b9c0ec803f0632020a02bc003129622c44938b3e80a7211c4668000805303cc050814b156a192c2c986d7125200a41fe4051990e185c3c8893e809f29e412d8c0b0ce624245f940098a8609bc4a54007800e028400088e511be0024016c80d1556013a004c0a10002002446f4007800e00b42d28003009f23844a38860805b00b4003404980062382016c00111be218400088e5128e00b2003c005000e000c42388e511be20342e282010a860124415404b85b630e2024cc7f0fda208c4a54007800e160c00188b111ca237c406854309fe1372003c0011162239446f880d0a86001c59f40438ba631da020c3390c0500de2b784f2800b001401ac00311c500c619483708053180427940218ade171449487150e521d942bd857d175614e42a483c71611001601080050142000443080a10002224445f879900563304472802911be0c8419a8c61101a2384458856f10f20744009882b0fda0b441678b110396))) (q (q (ReplayFast.packedGroup 5 0x138200dc847000216ac00b87991122167c2d7874b00aa013c46f82050e82262c33d89410e8e001447288790ba600c44d68abb1806006c02f8bcb0da2025401a4017800223942d5859f11221e6402c88470b5e1d2c48f89410cf60154027801f002d0166472887905d201641618cd1046200ca02cc8e510f2016406c8cf480b321e45d988e4802f022400b8bcb00a1007e02c801e812b14d404a401f83fa364c49982fb04b6007c15a81410c7901660f982b3143900961bf83e70049003e04880751aaa003a028c05900a1001e003805080130024028404b80960142030c06100a10196032805081372a04028409986260142006c00d00a1006e00d80508087010c02840978192014204ac62300a100e601c805081271dcc028409196220142047ca3100a102361458050811709c4028408985ee0142043c09700a102162b0805081070bb402840818442014203fc21300a101f610c805080f708ac0284079855a014203ac2eb00a1005e00b805080e709b402840718042211a037c001121e27cc2a485390e7e1d2c3a0875f123e24ac0158bab15fa10c403c4017802e2602036c22300a1016600b806b0dc900be02c802e807b005c01e806f0d6e173c295403d802e17ca012c03d0049017601e853280a728ec00188da808327cc3a3871d0e7e1d7c2b785a10afa1a7c2bd8389017614ec03d814c80130b6c00440358e3a248427080290afd00be036803480430004029882b0b3e0084472854b00b90086020802f00e20082017c01700e900860108017005e155c0eb807300eb17cc1748878805f00bc43c404180a620ac000804100c62392020c0750002005c03e8d6f03ae0104356407d80020bd4356407580420dd41bf807d11ca005c2ab85ef0be20bd403a407d8002014c41580638a96243a020c473149d00be00b82e90be10086000886111be014c41585470f322244031880d00421d5c37c872d0eca15fc2bd859f000a008c4d28a7f140206f41e086010fda00bc020849a80c7014c43c88df1056151c4f987410e8e24ac38e89a50af623942b78bb31286012406b8ac6804727cc010874b0e821cb433d898b0a8e080412d84e10afe30ac011834b0051014e43c82e500a6239403e85d1087a17ca029c07f0f32224403187ed00a61d2c3a0891f125600aa03fc0010027004c487405380a616bc000407d85ca23942e988e50be235bc2ad81d680830d9c21788e5089200040b8805310f201f400280410dd616bc2368d4d0e95010600080530f32237c10085af0e9619ec12d804100be001203ec5d305de2e7403781d6801311f403e400785b60bac61c8d55000e00243aa407d85b6) (ReplayFast.packedGroup 4 0x15bc51a869f0e8e06bc38e804f0da215ec1778ab2800f174c024804500b6102c06f8025003e0f9a002c007009e21e447280830042005c40685d3000216ac00288df031a01b4011806900f2003401d8060800b00042cf84d30bf20012003c87911ca020c0008021002e20342cf806b00a2001c42385af0e962504014801b010e026c04c8065005e009a00dc87911ca020c0188093003500c66aa88788043239443c80010b5600c41778021108e2f2c01e800500ce0002018c00114fe013a005c8e510f20ba400b880d0ba6002c4304029810600142e981ef00fe0204019888d009e05a41708073011a00bc0cd4023812e010c0368039179601a200fc037003215d403b82a505c5006e0418d8a802f239443c85d30002167c00b88df0b5e1d1c38e801b05d200c4011801f0afe15f429a85690ade17d4034808b00b9007e47288790002005c46f80050b3e16bc3a586610e82262c3a3871d003600c4011801f0cf6300c4488799006a07bc03d807d167e096c019805f019e00a41e5819709bd00d647288790002005c46f80050b3e16bc3a586610e82262c3a3871d00360ba40188023003e18a416480e50096013c0d780470295007e17485450afe0e1c1c5801f03de0b24072804b009e06bc02b817c8063006c010c02117d2000200fc3850712)) (q (ReplayFast.packedGroup 2 0xfa004c001000a176c2d5860700e1001e00880050b8a00042cf88910f3221e42d789130e961d042a5891f12561784224869f035600ac0278075001100164488799002e2034002800700222184000805300820132003c0050016211c0008007002a237a003c861000223940108017101a21e42e9859f000e) (q (ReplayFast.packedGroup 1 0x14003800900162034036800110f217142cf886104a601bc00c800d005a013a006c0750122003c1508085011d002e00089f30e96247c4a08c25003a) (ReplayFast.packedGroup 0 0x6000400280130002001403187991122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h28 h30 h31 h32 h44 h52 h56 h58 h63 h89 h92 h106 h122 h123
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3983 u29 29),(R u1 Z6 1),(R u1 Z6 1)⟩,Z877,(R Z2194 u44 44),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z190,(R Z4060 u29 29),Z190,Z190⟩,(R (R Z1097 u24 24) u30 30),(R Z2380 u106 106),Z3530⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123),Z3764⟩,⟨(R Z677 u30 30),(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,Z902,Z2259,Z3331⟩,⟨⟨(R u71 Z320 71),Z4093,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1165 71),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨(R (R Z514 u15 15) u27 27),Z1735,Z2700,Z3806⟩,⟨(R u71 Z733 71),(R u101 Z1939 101),(R u57 Z3001 57),Z3925⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,Z948,(R u101 Z2317 101),Z3424⟩,⟨⟨(R u71 Z365 71),(R Z4115 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1331,(R u57 Z2503 57),Z3666⟩,⟨Z557,Z1817,Z2762,Z3859⟩,⟨(R Z780 u15 15),(R u56 Z2025 56),(R (R Z3104 u92 92) u122 122),Z3946⟩⟩,⟨⟨⟨Z159,(R (R Z4041 u27 27) u106 106),Z159,Z159⟩,(R Z1017 u92 92),Z2346,Z3458⟩,⟨⟨(R u65 Z431 65),(R Z4135 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1498 u89 89),(R (R Z2567 u52 52) u58 58),Z3724⟩,⟨Z599,Z1869,Z2798,Z3881⟩,⟨(R u1 Z825 1),(R u57 Z2080 57),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3964 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,Z881,Z2205,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z270 u5 5),Z4080,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1102 u24 24) u30 30),(R u63 Z2388 63),Z3564⟩,⟨Z469,(R u101 (R u65 Z1698 65) 101),Z2675,Z3778⟩,⟨Z685,(R u37 Z1908 37),(R u57 Z2923 57),Z3912⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4007,(R u1 Z42 1),(R u1 Z42 1)⟩,Z906,Z2269,Z3339⟩,⟨⟨(R u71 Z330 71),Z4099,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1177 u95 95),Z2480,Z3644⟩,⟨Z523,Z1757,Z2722,Z3826⟩,⟨(R u71 Z746 71),Z1958,(R u57 Z3013 57),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,Z2329,Z3430⟩,⟨⟨(R u71 Z369 71),Z4119,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1339 u89 89) u122 122),(R u121 Z2523 121),Z3696⟩,⟨(R (R Z571 u28 28) u44 44),Z1825,(R u56 Z2767 56),Z3863⟩,⟨Z795,(R u56 Z2031 56),(R u57 Z3111 57),Z3950⟩⟩,⟨⟨⟨Z163,(R Z4045 u27 27),Z163,Z163⟩,Z1023,Z2351,Z3491⟩,⟨⟨Z444,Z4141,Z444,Z444⟩,Z1533,(R Z2591 u122 122),Z3742⟩,⟨Z631,(R u37 Z1882 37),Z2806,Z3885⟩,⟨(R u65 Z849 65),Z2124,Z3193,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,Z890,(R Z2220 u123 123),Z3319⟩,⟨⟨Z288,(R Z4085 u106 106),Z288,Z288⟩,Z1115,(R Z2432 u127 127),Z3570⟩,⟨Z480,Z1723,Z2682,Z3784⟩,⟨Z694,(R u37 Z1913 37),(R u57 Z2927 57),Z3916⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,(R u37 Z2278 37),Z3373⟩,⟨⟨Z334,(R Z4105 u106 106),Z334,Z334⟩,(R (R Z1233 u96 96) u120 120),Z2485,Z3652⟩,⟨Z535,Z1765,(R u101 Z2745 101),Z3830⟩,⟨Z771,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4031,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,Z2335,Z3436⟩,⟨⟨(R u1 Z389 1),Z4123,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2537,Z3712⟩,⟨Z581,(R (R Z1843 u44 44) u52 52),Z2771,Z3873⟩,⟨(R Z805 u96 96),(R Z2058 u120 120),(R u121 Z3137 121),Z3954⟩⟩,⟨⟨⟨Z181,(R Z4052 u29 29),Z181,Z181⟩,Z1058,Z2359,Z3508⟩,⟨⟨Z451,Z4147,Z451,Z451⟩,Z1543,Z2613,Z3754⟩,⟨Z652,(R u101 Z1890 101),(R u63 Z2817 63),Z3897⟩,⟨Z865,(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3997,(R u65 Z33 65),(R u65 Z33 65)⟩,Z895,Z2255,Z3324⟩,⟨⟨(R Z295 u69 69),Z4089,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1127,(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨(R Z490 u106 106),Z1728,Z2689,Z3791⟩,⟨Z701,(R u101 Z1934 101),(R u121 Z2940 121),(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4017 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z938 u23 23) u27 27),Z2299,Z3386⟩,⟨⟨(R u7 Z341 7),Z4109,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3658⟩,⟨Z545,Z1791,(R u56 Z2755 56),Z3835⟩,⟨(R u32 Z775 32),(R u101 (R u71 Z2000 71) 101),(R (R Z3099 u122 122) u123 123),Z3941⟩⟩,⟨⟨⟨Z155,(R Z4037 u27 27),Z155,Z155⟩,(R (R (R Z995 u24 24) u28 28) u52 52),Z2341,Z3445⟩,⟨⟨(R u65 Z418 65),Z4129,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1493,Z2560,Z3718⟩,⟨(R Z595 u92 92),Z1865,Z2786,Z3877⟩,⟨Z811,(R u57 Z2067 57),(R Z3155 u127 127),Z3960⟩⟩,⟨⟨⟨Z185,(R (R Z4056 u29 29) u106 106),Z185,Z185⟩,(R Z1072 u69 69),Z2371,Z3514⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R Z1550 u96 96),(R Z2619 u52 52),Z3760⟩,⟨Z667,(R u101 Z1896 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3901⟩,⟨Z871,Z2170,(R u63 (R u31 Z3226 31) 63),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3985,(R u1 Z7 1),(R u1 Z7 1)⟩,Z878,(R Z2195 u44 44),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z247,(R Z4062 u29 29),Z247,Z247⟩,(R (R Z1098 u24 24) u30 30),Z2382,Z3531⟩,⟨⟨Z460,Z4165,Z460,Z460⟩,(R u37 (R u1 Z1677 1) 37),(R Z2644 u123 123),Z3769⟩,⟨(R Z678 u30 30),Z1905,(R u57 Z2920 57),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,Z903,Z2266,Z3333⟩,⟨⟨(R u71 Z321 71),Z4094,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1167 71),Z2464,Z3632⟩,⟨(R Z515 u15 15),Z1750,(R u37 Z2703 37),Z3809⟩,⟨(R u71 Z736 71),(R u101 Z1940 101),(R u57 Z3002 57),Z3926⟩⟩,⟨⟨⟨Z87,Z4023,Z87,Z87⟩,Z952,(R u101 Z2320 101),Z3425⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2511,Z3670⟩,⟨(R Z567 u28 28),Z1818,(R u56 Z2764 56),Z3860⟩,⟨Z785,(R u56 Z2028 56),Z3105,Z3947⟩⟩,⟨⟨⟨Z160,(R Z4042 u27 27),Z160,Z160⟩,(R Z1018 u92 92),Z2347,Z3469⟩,⟨⟨(R Z436 u89 89),(R Z4137 u106 106),(R Z436 u89 89),(R Z436 u89 89)⟩,(R (R Z1499 u89 89) u95 95),Z2580,Z3733⟩,⟨(R (R (R Z620 u5 5) u15 15) u29 29),Z1870,Z2799,Z3882⟩,⟨(R u65 Z840 65),(R u121 Z2102 121),(R (R Z3183 u30 30) u58 58),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z882,Z2211,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z284,Z4082,Z284,Z284⟩,Z1108,(R u63 Z2394 63),Z3566⟩,⟨Z472,(R u101 (R u65 Z1703 65) 101),Z2676,Z3780⟩,⟨Z687,(R u37 Z1909 37),(R u57 Z2924 57),Z3913⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4008 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,(R Z2270 u106 106),Z3351⟩,⟨⟨(R u71 Z331 71),Z4100,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1209,Z2481,Z3645⟩,⟨Z525,(R Z1759 u106 106),(R u101 Z2729 101),Z3827⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),Z3052,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4027,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,Z2330,Z3432⟩,⟨⟨(R u71 Z370 71),Z4120,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1340 u92 92) u122 122),(R u121 Z2525 121),Z3707⟩,⟨(R (R Z572 u28 28) u44 44),Z1831,(R u56 Z2768 56),Z3864⟩,⟨Z797,Z2033,(R u63 (R u57 Z3116 57) 63),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z164,(R Z4047 u27 27),Z164,Z164⟩,(R (R (R Z1044 u5 5) u23 23) u29 29),Z2353,Z3500⟩,⟨⟨Z446,Z4142,Z446,Z446⟩,Z1534,(R Z2592 u122 122),Z3746⟩,⟨Z635,(R u37 Z1883 37),(R u56 Z2807 56),Z3886⟩,⟨(R u65 Z856 65),Z2126,Z3198,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,(R Z2221 u123 123),Z3321⟩,⟨⟨Z290,(R Z4086 u106 106),Z290,Z290⟩,Z1123,(R Z2434 u127 127),Z3613⟩,⟨Z483,Z1724,Z2683,Z3786⟩,⟨Z697,(R u37 Z1915 37),(R u57 Z2928 57),Z3918⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,Z913,(R u37 Z2281 37),Z3382⟩,⟨⟨(R u7 Z335 7),Z4106,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1244 57),Z2486,Z3653⟩,⟨Z538,Z1773,Z2748,Z3831⟩,⟨(R u32 Z772 32),(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4032,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z991 u24 24) u28 28),Z2336,Z3437⟩,⟨⟨(R u1 Z398 1),Z4126,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2541,Z3713⟩,⟨Z585,(R (R Z1844 u44 44) u52 52),Z2772,Z3874⟩,⟨(R Z807 u96 96),(R Z2060 u120 120),(R u121 Z3138 121),Z3955⟩⟩,⟨⟨⟨Z182,(R Z4053 u29 29),Z182,Z182⟩,Z1060,Z2365,Z3509⟩,⟨⟨Z452,Z4148,Z452,Z452⟩,Z1544,(R Z2615 u52 52),Z3757⟩,⟨Z656,(R u101 Z1891 101),(R (R Z2853 u120 120) u127 127),Z3898⟩,⟨Z866,(R (R Z2141 u44 44) u58 58),(R Z3207 u122 122),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3999,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,Z2256,Z3326⟩,⟨⟨(R Z296 u69 69),Z4090,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R (R Z2458 u44 44) u64 64),Z3617⟩,⟨(R Z492 u106 106),Z1729,Z2693,Z3792⟩,⟨Z702,(R u101 Z1936 101),(R u121 Z2942 121),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4018 u29 29),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z943 u23 23) u27 27),(R u101 Z2307 101),Z3390⟩,⟨⟨(R u7 Z343 7),Z4111,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2493 57),Z3660⟩,⟨Z546,Z1799,(R u56 Z2757 56),Z3839⟩,⟨Z776,Z2011,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3942⟩⟩,⟨⟨⟨Z156,(R Z4038 u27 27),Z156,Z156⟩,(R (R (R Z996 u24 24) u28 28) u52 52),Z2342,Z3446⟩,⟨⟨(R u65 Z422 65),(R Z4132 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1494 u89 89) u95 95),(R (R Z2562 u52 52) u58 58),Z3719⟩,⟨(R Z596 u92 92),Z1866,Z2788,Z3878⟩,⟨(R u1 Z814 1),(R u57 Z2070 57),Z3158,Z3961⟩⟩,⟨⟨⟨Z187,(R Z4057 u29 29),Z187,Z187⟩,(R Z1075 u69 69),Z2375,Z3515⟩,⟨⟨Z456,Z4155,Z456,Z456⟩,(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z2624,Z3761⟩,⟨(R Z673 u30 30),(R u101 Z1898 101),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3902⟩,⟨Z873,Z2188,(R u63 (R u31 Z3227 31) 63),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,Z879,Z2196,Z3302⟩,⟨⟨Z261,(R Z4063 u29 29),Z261,Z261⟩,(R Z1099 u24 24),Z2383,Z3534⟩,⟨Z462,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),Z3775⟩,⟨Z679,(R u37 Z1906 37),(R u57 Z2921 57),(R Z3907 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4005,(R u1 Z40 1),(R u1 Z40 1)⟩,Z904,Z2267,Z3335⟩,⟨⟨(R u71 Z322 71),Z4097,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1171 71),Z2471,Z3635⟩,⟨(R (R Z519 u15 15) u27 27),Z1751,(R u37 Z2706 37),Z3811⟩,⟨(R u71 Z740 71),(R u101 Z1941 101),(R u63 (R u57 Z3010 57) 63),Z3927⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,Z958,(R u101 Z2322 101),Z3427⟩,⟨⟨(R u71 Z367 71),Z4117,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u121 Z2516 121),Z3689⟩,⟨(R (R Z569 u28 28) u44 44),Z1819,(R u56 Z2765 56),Z3861⟩,⟨Z788,Z2029,(R u63 (R u57 Z3106 57) 63),Z3948⟩⟩,⟨⟨⟨Z161,(R Z4043 u27 27),Z161,Z161⟩,(R Z1020 u92 92),Z2348,Z3472⟩,⟨⟨Z440,(R Z4138 u106 106),Z440,Z440⟩,Z1531,(R Z2588 u122 122),Z3735⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u37 Z1874 37),(R Z2802 u120 120),Z3883⟩,⟨(R u65 Z843 65),(R u121 Z2106 121),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z884,(R Z2217 u123 123),Z3317⟩,⟨⟨Z285,Z4083,Z285,Z285⟩,Z1109,(R Z2404 u15 15),Z3568⟩,⟨Z477,(R u101 (R u65 Z1704 65) 101),Z2677,Z3782⟩,⟨Z690,(R u37 Z1910 37),(R u57 Z2925 57),Z3914⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4009,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,(R Z2271 u106 106),Z3353⟩,⟨⟨(R u71 Z332 71),Z4103,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1220,Z2482,Z3647⟩,⟨Z529,(R Z1760 u106 106),(R u101 Z2736 101),Z3828⟩,⟨Z769,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4028,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z968,Z2332,Z3433⟩,⟨⟨Z386,Z4121,Z386,Z386⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),(R u121 Z2529 121),Z3708⟩,⟨Z576,(R (R Z1839 u44 44) u52 52),(R u56 Z2769 56),Z3866⟩,⟨Z799,Z2048,(R u63 (R u57 Z3117 57) 63),Z3952⟩⟩,⟨⟨⟨Z178,(R Z4048 u27 27),Z178,Z178⟩,Z1051,Z2355,Z3501⟩,⟨⟨Z447,Z4144,Z447,Z447⟩,Z1535,(R Z2593 u122 122),Z3749⟩,⟨(R Z647 u69 69),(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2808 56) 63),Z3895⟩,⟨(R Z859 u89 89),Z2135,Z3204,(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,(R Z2222 u123 123),Z3322⟩,⟨⟨Z291,Z4087,Z291,Z291⟩,Z1124,Z2435,Z3614⟩,⟨(R Z488 u106 106),Z1726,Z2687,Z3787⟩,⟨Z699,(R u101 Z1932 101),(R (R u57 Z2929 57) u58 58),Z3919⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4014,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u37 Z2284 37),Z3384⟩,⟨⟨(R u7 Z336 7),Z4107,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1245 57),Z2487,Z3654⟩,⟨Z540,Z1787,Z2753,Z3832⟩,⟨Z773,(R u101 (R u71 Z1997 71) 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4034 u27 27) u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z992 u24 24) u28 28) u52 52),Z2339,Z3439⟩,⟨⟨(R u1 Z401 1),Z4127,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2547,Z3715⟩,⟨(R Z593 u92 92),Z1852,Z2778,Z3875⟩,⟨(R Z808 u96 96),(R Z2061 u120 120),(R u121 Z3149 121),Z3957⟩⟩,⟨⟨⟨Z183,(R Z4054 u29 29),Z183,Z183⟩,Z1064,Z2369,Z3510⟩,⟨⟨Z453,Z4150,Z453,Z453⟩,Z1545,(R Z2616 u52 52),Z3758⟩,⟨Z663,(R u101 Z1892 101),(R (R Z2856 u120 120) u127 127),Z3899⟩,⟨Z868,(R Z2142 u58 58),(R Z3209 u122 122),Z3975⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4000 u27 27),Z35,Z35⟩,Z899,Z2257,Z3327⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z4091,(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,(R u71 Z1158 71),(R Z2459 u64 64),Z3618⟩,⟨Z493,Z1732,(R Z2695 u120 120),Z3801⟩,⟨Z703,(R u101 Z1937 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3923⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u101 Z2310 101),Z3412⟩,⟨⟨(R u71 Z361 71),Z4112,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3663⟩,⟨Z548,Z1813,Z2758,Z3854⟩,⟨(R u32 Z777 32),Z2022,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z157,(R Z4039 u27 27),Z157,Z157⟩,Z1000,Z2343,Z3452⟩,⟨⟨(R u65 Z424 65),(R Z4133 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1495 u89 89) u95 95),(R (R Z2563 u52 52) u58 58),Z3721⟩,⟨(R Z597 u92 92),Z1867,Z2796,Z3879⟩,⟨(R u1 Z817 1),(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),Z3962⟩⟩,⟨⟨⟨Z188,(R Z4058 u29 29),Z188,Z188⟩,Z1076,(R Z2376 u106 106),Z3519⟩,⟨⟨Z457,Z4156,Z457,Z457⟩,Z1659,Z2630,Z3762⟩,⟨Z674,(R u101 Z1899 101),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3903⟩,⟨Z875,(R Z2191 u44 44),(R u63 (R u31 Z3229 31) 63),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z880,Z2200,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z269 u5 5),Z4079,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1100 u24 24) u30 30),(R u63 Z2385 63),Z3563⟩,⟨Z467,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3776⟩,⟨Z682,(R u37 Z1907 37),(R u57 Z2922 57),(R Z3908 u29 29)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4006,(R u1 Z41 1),(R u1 Z41 1)⟩,Z905,Z2268,Z3337⟩,⟨⟨(R u71 Z327 71),Z4098,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1174 71),Z2473,Z3641⟩,⟨Z522,Z1754,(R u37 Z2712 37),Z3823⟩,⟨(R u71 Z742 71),Z1957,(R u63 (R u57 Z3011 57) 63),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4025 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,Z2325,Z3428⟩,⟨⟨(R u71 Z368 71),Z4118,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u121 Z2519 121),Z3691⟩,⟨(R (R Z570 u28 28) u44 44),Z1822,(R u56 Z2766 56),Z3862⟩,⟨Z791,(R u56 Z2030 56),(R u57 Z3110 57),Z3949⟩⟩,⟨⟨⟨Z162,(R Z4044 u27 27),Z162,Z162⟩,(R Z1022 u92 92),Z2349,Z3489⟩,⟨⟨Z443,Z4140,Z443,Z443⟩,Z1532,(R Z2589 u122 122),Z3737⟩,⟨Z628,(R u37 Z1875 37),(R Z2803 u120 120),Z3884⟩,⟨(R u65 Z847 65),(R Z2112 u106 106),Z3186,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,Z889,(R Z2219 u123 123),Z3318⟩,⟨⟨Z287,Z4084,Z287,Z287⟩,Z1112,Z2409,Z3569⟩,⟨Z478,Z1712,Z2681,Z3783⟩,⟨Z691,(R u37 Z1912 37),(R u57 Z2926 57),Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z2276,Z3372⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4104,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1232 u96 96) u120 120),Z2483,Z3651⟩,⟨Z531,(R Z1763 u106 106),(R u101 Z2742 101),Z3829⟩,⟨(R u32 Z770 32),(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4029,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,Z2333,Z3434⟩,⟨⟨Z387,Z4122,Z387,Z387⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R u121 Z2532 121),Z3710⟩,⟨Z579,(R (R Z1842 u44 44) u52 52),Z2770,Z3868⟩,⟨Z802,Z2055,(R u121 Z3136 121),Z3953⟩⟩,⟨⟨⟨Z179,(R Z4051 u29 29),Z179,Z179⟩,Z1054,Z2358,Z3505⟩,⟨⟨Z450,Z4145,Z450,Z450⟩,Z1536,Z2594,Z3752⟩,⟨(R Z651 u69 69),(R u101 Z1889 101),(R u63 (R u56 Z2811 56) 63),Z3896⟩,⟨Z864,(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,Z2254,Z3323⟩,⟨⟨Z293,Z4088,Z293,Z293⟩,Z1126,Z2450,Z3615⟩,⟨(R Z489 u106 106),Z1727,Z2688,Z3789⟩,⟨Z700,(R u101 Z1933 101),(R u121 Z2939 121),Z3920⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4015,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,(R u37 Z2294 37),Z3385⟩,⟨⟨(R u7 Z339 7),Z4108,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1288,Z2488,Z3656⟩,⟨Z541,Z1788,(R u56 Z2754 56),Z3833⟩,⟨(R u32 Z774 32),(R u101 (R u71 Z1999 71) 101),Z3095,Z3940⟩⟩,⟨⟨⟨Z141,(R Z4036 u27 27),Z141,Z141⟩,(R (R Z993 u24 24) u52 52),Z2340,Z3443⟩,⟨⟨(R u65 Z415 65),Z4128,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2548,Z3716⟩,⟨Z594,Z1854,Z2784,Z3876⟩,⟨(R Z810 u96 96),Z2064,(R u121 Z3150 121),Z3958⟩⟩,⟨⟨⟨Z184,(R Z4055 u29 29),Z184,Z184⟩,Z1067,Z2370,Z3512⟩,⟨⟨Z454,Z4151,Z454,Z454⟩,Z1546,(R Z2618 u52 52),Z3759⟩,⟨Z665,(R u101 Z1895 101),(R u56 Z2862 56),Z3900⟩,⟨Z869,(R (R Z2143 u44 44) u58 58),(R Z3210 u122 122),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4001 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,Z901,Z2258,Z3328⟩,⟨⟨(R u71 Z319 71),Z4092,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1161 71),(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨Z497,Z1734,(R Z2696 u120 120),Z3803⟩,⟨Z704,(R u101 Z1938 101),(R u63 (R u57 Z3000 57) 63),Z3924⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u101 Z2311 101),Z3415⟩,⟨⟨(R u71 Z363 71),(R Z4114 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2499 57),Z3665⟩,⟨Z551,Z1814,Z2760,Z3858⟩,⟨(R u32 Z778 32),(R u56 Z2023 56),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3944 u29 29)⟩⟩,⟨⟨⟨Z158,(R Z4040 u27 27),Z158,Z158⟩,Z1006,Z2345,Z3454⟩,⟨⟨(R u65 Z428 65),(R Z4134 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1496 u89 89) u95 95),(R (R Z2565 u52 52) u58 58),Z3722⟩,⟨(R Z598 u92 92),Z1868,Z2797,Z3880⟩,⟨(R u1 Z819 1),(R u57 Z2076 57),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z189,(R Z4059 u29 29),Z189,Z189⟩,Z1095,(R Z2377 u106 106),Z3528⟩,⟨⟨Z458,Z4159,Z458,Z458⟩,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123),Z3763⟩,⟨(R Z675 u30 30),(R u101 Z1901 101),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3904⟩,⟨Z876,(R Z2193 u44 44),(R u63 (R u31 Z3230 31) 63),(R Z3982 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
