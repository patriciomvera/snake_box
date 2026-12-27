import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469965852) (lf 155653) (lf 155653)) (lf 59927477755949) (lf 5704925204) (lf 9372022478413690945710)) (node (node (lf 647185) (lf 17046683712) (lf 647185) (lf 647185)) (lf 12819161239) (lf 1008926177527169180) (lf 68727664902204)) (node (node (lf 10671546515) (lf 138552827412566) (lf 10671546515) (lf 10671546515)) (lf 55530236715013) (lf 1062977070778040516) (lf 3195173)) (node (lf 15235080355) (lf 1925339) (lf 16040943843) (lf 11543830572))) (node (node (node (lf 1089541) (lf 16107044904) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 531476438915268630) (lf 141303419347177)) (node (node (lf 1140957193) (lf 16107724912) (lf 1140957193) (lf 1140957193)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 141304358756543)) (node (node (lf 120407060603027) (lf 139653412798566) (lf 120407060603027) (lf 120407060603027)) (lf 8412670172895966150788) (lf 131407143526567) (lf 3244351)) (node (lf 15369347237) (lf 1679501) (lf 62129722466349) (lf 14362001415))) (node (node (node (lf 13221798021) (lf 131952938975276) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 123709622509769) (lf 811091)) (node (node (lf 1812127763) (lf 138551887888456) (lf 1812127763) (lf 1812127763)) (lf 69823216705583) (lf 15101321425) (lf 3162371)) (node (lf 10537312397) (lf 57729796874249) (lf 62129454243881) (lf 3293515)) (node (lf 26940786647049) (lf 62128917192777) (lf 132507057823917) (lf 11543085080))) (node (node (node (lf 79791760533807327459983364) (lf 12483231802) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030833297) (lf 16980386011) (lf 17114783959)) (node (node (lf 46731190542357) (lf 16913129596) (lf 46731190542357) (lf 46731190542357)) (lf 35738289143856) (lf 15772459235) (lf 3162383)) (node (lf 123705863954589) (lf 745549) (lf 132506789404873) (lf 3162479)) (node (lf 102816082665643) (lf 1728595) (lf 69826572574767) (lf 17046683672)))) (node (node (node (node (lf 548899) (lf 12482723880) (lf 548899) (lf 548899)) (lf 95119232770189) (lf 119311307530437) (lf 62129856913457)) (node (node (lf 9961593105864873607174) (lf 1597519) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 34638710399019) (lf 1135030265628426396) (lf 17249050861)) (node (node (lf 13745439023113) (lf 131956428636256) (lf 13745439023113) (lf 13745439023113)) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3309863)) (node (lf 24741763391523) (lf 7315529805) (lf 1941613) (lf 1105984))) (node (node (node (lf 4630585349) (lf 102266124582956) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 135804250415255) (lf 9445818464107210014896)) (node (node (lf 5436219409) (lf 16913031292) (lf 5436219409) (lf 5436219409)) (lf 35738221912093) (lf 140202833862871) (lf 1153061708850118846)) (node (node (lf 120409073868947) (lf 16912449656) (lf 120409073868947) (lf 120409073868947)) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 3195205)) (node (lf 1368103) (lf 778319) (lf 68726792233005) (lf 15301927012))) (node (node (node (lf 188423) (lf 12482773050) (lf 188423) (lf 188423)) (lf 26941055115281) (lf 123159866671304) (lf 2023651)) (node (node (lf 10134659219) (lf 14362001487) (lf 10134659219) (lf 10134659219)) (lf 12819325103) (lf 17248821465) (lf 3252619)) (node (lf 4228112411) (lf 468418346611146760) (lf 66528037642341) (lf 3244369)) (node (lf 468396903785332744) (lf 101553310987325458780586000) (lf 139104127590605) (lf 1597464))) (node (node (node (lf 1155085) (lf 1597504) (lf 1155085) (lf 1155085)) (lf 131953275011216) (lf 16980336797) (lf 2023639)) (node (node (lf 10182981046450943836164) (lf 123159530176596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 565315) (lf 15772442787) (lf 3293455)) (node (lf 123156108116112) (lf 745539) (lf 131957033582792) (lf 3309935)) (node (lf 129205167038635) (lf 6107619411) (lf 110620845065368920025317422) (lf 10469507100)))) (node (node (node (node (lf 1335429) (lf 13422362664) (lf 1335429) (lf 1335429)) (lf 792728653582860428) (lf 14295802005) (lf 508967238281003056)) (node (node (lf 1695889) (lf 14362001475) (lf 1695889) (lf 1695889)) (lf 4501275802401721630746) (lf 53332690034719) (lf 69827243663423)) (node (node (lf 1677885448) (lf 126459138850916) (lf 1677885448) (lf 1677885448)) (lf 112713432342661) (lf 4353927054535982596166) (lf 3178801)) (node (lf 55528357437477) (lf 486432745389064204) (lf 68726792478821) (lf 1597575))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 9076798002144061571270) (lf 9445818463007429755056)) (node (node (lf 11879456905) (lf 13893173320) (lf 11879456905) (lf 11879456905)) (lf 11658630518499585654812) (lf 140202699579551) (lf 141304359002353)) (node (lf 15944663597068) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3211591)) (node (lf 10846892702916925472774) (lf 1827023) (lf 132507057873125) (lf 983047))) (node (node (node (lf 1237127) (lf 12482895930) (lf 1237127) (lf 1237127)) (lf 62125695672337) (lf 549490837693284378) (lf 2023543)) (node (node (lf 14161207443) (lf 15301640271) (lf 14161207443) (lf 14161207443)) (lf 140200551866527) (lf 1859683) (lf 3350935)) (node (lf 10805829783) (lf 128106595147913) (lf 66527500738601) (lf 3277151)) (node (lf 32438613270563) (lf 114912724066449) (lf 9298240007368016167116) (lf 14227767320))) (node (node (node (lf 95117487743109) (lf 14227767360) (lf 95117487743109) (lf 95117487743109)) (lf 1351829) (lf 16980385997) (lf 8389615675)) (node (node (lf 14295474325) (lf 14228062292) (lf 14295474325) (lf 14295474325)) (lf 1614019) (lf 59930162274341) (lf 3326229)) (node (lf 2886000675) (lf 1695949) (lf 7315742819) (lf 3219847)) (node (lf 837765199746654370) (lf 14295916691) (lf 140203907735787) (lf 10469629980)))) (node (node (node (node (lf 1335443) (lf 14362001448) (lf 1335443) (lf 1335443)) (lf 1062946280693858444) (lf 52232641372183) (lf 141303419363565)) (node (node (lf 1695903) (lf 15301640259) (lf 1695903) (lf 1695903)) (lf 12752216234) (lf 69825364451415) (lf 572024230804963390)) (node (node (lf 10404369013426501148690) (lf 139653278580836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 125908377247941) (lf 131407277777123) (lf 3195197)) (node (lf 11611185315) (lf 1679557) (lf 62129722662989) (lf 1105999))) (node (node (node (lf 10000375941) (lf 117659287601196) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 9076798002144061472918) (lf 974899)) (node (node (lf 14027202705) (lf 125357748158536) (lf 14027202705) (lf 14027202705)) (lf 35738356244511) (lf 6510329936) (lf 141304291885296)) (node (lf 32987295154188) (lf 40136939708425) (lf 57731273498697) (lf 3162443)) (node (lf 15503515811) (lf 62127843418185) (lf 130307900350637) (lf 17046683655))) (node (node (node (lf 22541666164741) (lf 123157785346106) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446929) (lf 14967070931) (lf 8523800679)) (node (node (lf 15944596496403) (lf 16107823216) (lf 15944596496403) (lf 15944596496403)) (lf 35738356260913) (lf 7181492323) (lf 3326217)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 62129453998121) (lf 3195245)) (node (lf 10994520702001000833058) (lf 132505178546321) (lf 62129856929895) (lf 15435874328))) (node (node (node (lf 112711552835717) (lf 15435874368) (lf 112711552835717) (lf 112711552835717)) (lf 2023615) (lf 14295867549) (lf 8255266875)) (node (node (lf 17044108140563) (lf 125358687682646) (lf 17044108140563) (lf 17044108140563)) (lf 1613893) (lf 486444291670442020) (lf 3326231)) (node (lf 11208532131) (lf 1794255) (lf 4501501009324950700074) (lf 10470088732)) (node (lf 1417261) (lf 8043744303020015894674) (lf 140203773485231) (lf 123155772080156))))) (node (node (node (node (node (lf 286725) (lf 138548935098396) (lf 286725) (lf 286725)) (lf 59927477723173) (lf 46734747664404) (lf 1974385)) (node (node (lf 253959) (lf 13422362691) (lf 253959) (lf 253959)) (lf 135252682260630) (lf 1135030266031145116) (lf 8389607484)) (node (node (lf 14429642899) (lf 139652339056726) (lf 14429642899) (lf 14429642899)) (lf 55531042086981) (lf 1062977070778040484) (lf 3211559)) (node (lf 15235113123) (lf 1053962173398220994) (lf 16040943787) (lf 12482723847))) (node (node (node (lf 872488965) (lf 983080) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 122610110882003) (lf 141303419347153)) (node (node (lf 5435957261) (lf 983107) (lf 5435957261) (lf 5435957261)) (lf 68723839311931) (lf 105785658223678075989245982) (lf 140204310388959)) (node (node (lf 120409073885339) (lf 16107110512) (lf 120409073885339) (lf 120409073885339)) (lf 1630279) (lf 127008828350631) (lf 3277119)) (node (lf 125905692565637) (lf 1695823) (lf 68726792429645) (lf 14362402902))) (node (node (node (lf 7231862348606289805445) (lf 11543707692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695688745) (lf 123709622493385) (lf 811059)) (node (node (lf 3422740499) (lf 139651399532616) (lf 3422740499) (lf 3422740499)) (lf 69823216705567) (lf 17248821471) (lf 3187075)) (node (lf 720662262378037388) (lf 468418346611163204) (lf 66527500755017) (lf 3342667)) (node (lf 57727649128457) (lf 53331750363153) (lf 139104396091597) (lf 12482723864))) (node (node (node (lf 79791760605864921497911300) (lf 138550948364346) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318457409680) (lf 15101288605) (lf 2089207)) (node (node (lf 46730922074117) (lf 17046683727) (lf 46730922074117) (lf 46730922074117)) (lf 4362584112) (lf 15369789603) (lf 3211535)) (node (lf 123705863938193) (lf 876621) (lf 132506789388489) (lf 3211631)) (node (lf 129204361732267) (lf 5839167571) (lf 69826438324327) (lf 10469310492)))) (node (node (node (node (lf 9518817198302440767492) (lf 524328) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739125925) (lf 14295916741) (lf 62129856716849)) (node (node (lf 1187975) (lf 1695939) (lf 1187975) (lf 1187975)) (lf 67624193466427) (lf 1826911) (lf 17181941996)) (node (node (lf 1677901844) (lf 15033368672) (lf 1677901844) (lf 1677901844)) (lf 97926681115943859833552900) (lf 1892455) (lf 3326247)) (node (lf 55528088969251) (lf 5436448781) (lf 62129722712165) (lf 548871))) (node (node (node (lf 1409392645) (lf 11543248940) (lf 1409392645) (lf 1409392645)) (lf 4058562945784431853606) (lf 122609976631447) (lf 8892402629997261095088)) (node (node (lf 11879456909) (lf 17046683715) (lf 11879456909) (lf 11879456909)) (lf 68723839311917) (lf 123710025162911) (lf 1153061708849987774)) (node (node (lf 981871590655615122) (lf 17046683768) (lf 981871590655615122) (lf 981871590655615122)) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 3227973)) (node (lf 25841275035683) (lf 909391) (lf 110016382146554406048989228) (lf 15436144742))) (node (node (node (lf 319495) (lf 12482797626) (lf 319495) (lf 319495)) (lf 62125695672361) (lf 1794139) (lf 2023635)) (node (node (lf 10403094675) (lf 14362992726) (lf 10403094675) (lf 10403094675)) (lf 12819325087) (lf 17248821457) (lf 3260675)) (node (lf 4228112407) (lf 114912455614661) (lf 62129454227529) (lf 3342673)) (node (lf 468400752277372936) (lf 101553901283135817486237712) (lf 139104127590573) (lf 13422362648))) (node (node (node (lf 42334217805837) (lf 13422362688) (lf 42334217805837) (lf 42334217805837)) (lf 3959840803) (lf 15101239501) (lf 8523849851)) (node (node (lf 10537312403) (lf 125358553464916) (lf 10537312403) (lf 10537312403)) (lf 581699) (lf 8634112179769926238370) (lf 3326223)) (node (lf 1335331) (lf 876611) (lf 131957033566408) (lf 3342703)) (node (lf 102816082649251) (lf 5839151123) (lf 110621361578709332567638062) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 647208) (lf 1597573) (lf 1597573)) (lf 1062946280693907620) (lf 972894631594852500) (lf 508967238280806448)) (node (node (lf 1302663) (lf 14362894422) (lf 1302663) (lf 1302663)) (lf 4501284809600976371738) (lf 69825498701911) (lf 69826438225983)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (lf 125908377215173) (lf 4353927054535982596134) (lf 3309873)) (node (lf 55528088969221) (lf 14027432133) (lf 59930565189677) (lf 13422362631))) (node (node (node (lf 10000343173) (lf 11543371820) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 8191327264458147414166) (lf 1007735)) (node (node (lf 14026940553) (lf 116561655005256) (lf 14026940553) (lf 14026940553)) (lf 11658900734477227884572) (lf 8265145767599913156766) (lf 141304359002337)) (node (lf 32987295203348) (lf 8486466157489704943750) (lf 1908841) (lf 3227975)) (node (lf 10847144907794660253702) (lf 1958095) (lf 139104396091627) (lf 1106040))) (node (node (node (lf 1368199) (lf 13893058618) (lf 1368199) (lf 1368199)) (lf 35737416572945) (lf 1827035) (lf 8523817079)) (node (node (lf 14161240211) (lf 15302516836) (lf 14161240211) (lf 14161240211)) (lf 17114325167) (lf 6913040483) (lf 3178761)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 57731139051561) (lf 3318163)) (node (lf 58826892337187) (lf 132506252353741) (lf 9298240007368016167084) (lf 14362001432))) (node (node (node (lf 95118293082253) (lf 14362001472) (lf 95118293082253) (lf 95118293082253)) (lf 1343636) (lf 15101173917) (lf 8523833451)) (node (node (lf 14295408773) (lf 138552693194836) (lf 14295408773) (lf 14295408773)) (lf 1630403) (lf 486445941139456068) (lf 3211543)) (node (lf 3422871587) (lf 1679555) (lf 7315742763) (lf 196615)) (node (lf 1053937981860438178) (lf 14698602707) (lf 140203907735783) (lf 13892812828)))) (node (node (node (node (lf 1597587) (lf 15033172008) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 531476438915366982) (lf 141303419363561)) (node (node (lf 1695919) (lf 15302418532) (lf 1695919) (lf 1695919)) (lf 12752216218) (lf 52232909938719) (lf 572024230268092478)) (node (node (lf 87421711769747) (lf 131956831289446) (lf 87421711769747) (lf 87421711769747)) (lf 125908377182341) (lf 128108608643239) (lf 3277117)) (node (lf 125905692565667) (lf 15906480325) (lf 62129722662957) (lf 1695879))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 126457259802696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 69823350956091) (lf 794718) (lf 141304291885280)) (node (lf 10805813403) (lf 44535120453641) (lf 57731273498665) (lf 3195211)) (node (lf 15503581351) (lf 62128917192781) (lf 139104127639725) (lf 17046757502))) (node (node (node (lf 22541666230281) (lf 125356808634426) (lf 22541666230281) (lf 22541666230281)) (lf 91882494582086001678942224) (lf 14967070875) (lf 8523800663)) (node (node (lf 46730922074131) (lf 983119) (lf 46730922074131) (lf 46730922074131)) (lf 35738289143856) (lf 6913024035) (lf 3178765)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 66527500509225) (lf 3244397)) (node (lf 10994736874783114616866) (lf 132506252353681) (lf 69826572574827) (lf 16107044888))) (node (node (node (lf 112711552966797) (lf 16107044928) (lf 112711552966797) (lf 112711552966797)) (lf 1368215) (lf 16980287645) (lf 2072701)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 55530505183301) (lf 486445941139210276) (lf 3195163)) (node (lf 11476967587) (lf 1925327) (lf 16040960235) (lf 327687)) (node (lf 59926672416811) (lf 1744981) (lf 140203773452463) (lf 125354795368476))))) (node (node (node (node (node (lf 548869) (lf 139648446742556) (lf 548869) (lf 548869)) (lf 3984712917445207425036) (lf 5704810516) (lf 62129856946257)) (node (node (lf 647199) (lf 13423370312) (lf 647199) (lf 647199)) (lf 1531963) (lf 1135030266031079580) (lf 68727664902204)) (node (node (lf 14429708439) (lf 125359358771296) (lf 14429708439) (lf 14429708439)) (lf 55531042021381) (lf 1044961022799544484) (lf 3227943)) (node (lf 1017906985415508131) (lf 1679437) (lf 15772442795) (lf 12483354682))) (node (node (node (lf 1409359877) (lf 16912449576) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 119311441748119) (lf 141303419314353)) (node (node (lf 3288473609) (lf 1597560) (lf 3288473609) (lf 3288473609)) (lf 68723570860077) (lf 123710025195735) (lf 140203773386943)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 56630687899719) (lf 131407143297191) (lf 3350935)) (node (lf 15369281669) (lf 663631) (lf 68726792429613) (lf 15033171975))) (node (node (node (lf 1105927) (lf 138550008840236) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 123159866687700) (lf 679987)) (node (node (lf 5570224147) (lf 14227767375) (lf 5570224147) (lf 5570224147)) (lf 11732417495893935505438) (lf 141302345490641) (lf 3195139)) (node (lf 1302559) (lf 468414498119122952) (lf 66527500754985) (lf 3178833)) (node (lf 216195324652584968) (lf 62127843385361) (lf 139104396091565) (lf 524312))) (node (node (node (lf 110510650499205) (lf 139650460008506) (lf 110510650499205) (lf 110510650499205)) (lf 131953275027628) (lf 16980336853) (lf 16577781975)) (node (node (lf 46731190509573) (lf 17047347326) (lf 46731190509573) (lf 46731190509573)) (lf 4362567728) (lf 15772475619) (lf 3244303)) (node (lf 123156108132508) (lf 745551) (lf 131957033582820) (lf 3260783)) (node (lf 102815948431523) (lf 6107603027) (lf 69826438324271) (lf 94568469331996)))) (node (node (node (node (lf 1106053) (lf 548904) (lf 1106053) (lf 1106053)) (lf 97318390243469) (lf 14295916693) (lf 62129722499121)) (node (node (lf 1302673) (lf 14227767363) (lf 1302673) (lf 1302673)) (lf 67624193450027) (lf 53332690034775) (lf 2089087)) (node (node (lf 13745371906056) (lf 138553498501216) (lf 13745371906056) (lf 13745371906056)) (lf 117111747322053) (lf 61029808365639) (lf 3195179)) (node (lf 55528357404707) (lf 7315497029) (lf 68727060930667) (lf 1597447))) (node (node (node (lf 2483200005) (lf 11543273516) (lf 2483200005) (lf 2483200005)) (lf 11879702699) (lf 118211661586583) (lf 9445818464107209818288)) (node (node (lf 14026940557) (lf 17047249022) (lf 14026940557) (lf 14026940557)) (lf 68723839311901) (lf 140202833862815) (lf 1153061708313116862)) (node (node (lf 981886983952621714) (lf 139654889193596) (lf 981886983952621714) (lf 981886983952621714)) (lf 127008023060679) (lf 9076843046387410583718) (lf 3293509)) (node (lf 56627600613411) (lf 1712335) (lf 110016824881924623630434348) (lf 16107044871))) (node (node (node (lf 581639) (lf 13087752250) (lf 581639) (lf 581639)) (lf 35737416605713) (lf 6376087579) (lf 1859795)) (node (node (lf 14161191059) (lf 15033172047) (lf 14161191059) (lf 14161191059)) (lf 17114325179) (lf 17248821409) (lf 3285391)) (node (lf 6375596055) (lf 119311039013063) (lf 62129454227497) (lf 3211615)) (node (lf 468400752277356552) (lf 101553901350691461298487312) (lf 130307497500845) (lf 647192))) (node (node (node (lf 9887797112474236461060) (lf 647232) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3959840787) (lf 16980386005) (lf 8389615723)) (node (node (lf 14295408787) (lf 126458065109076) (lf 14295408787) (lf 14295408787)) (lf 680003) (lf 1876069) (lf 3178773)) (node (lf 2617548835) (lf 876635) (lf 1925227) (lf 3252619)) (node (lf 129205167055019) (lf 14430150867) (lf 110621361574202983892762670) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 1695784) (lf 1204359) (lf 1204359)) (lf 1062946280693907596) (lf 1761367) (lf 508967238012370992)) (node (node (lf 1433735) (lf 15033172035) (lf 1433735) (lf 1433735)) (lf 105015911211163) (lf 53332690001951) (lf 572024230805094494)) (node (node (lf 32437539397651) (lf 15301804132) (lf 32437539397651) (lf 32437539397651)) (lf 117111478853765) (lf 4353900032388126785574) (lf 3195187)) (node (lf 55528357404677) (lf 1712333) (lf 68726792478765) (lf 13422878792))) (node (node (node (lf 11074084997) (lf 13892943916) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 9076798002144061571222) (lf 974947)) (node (node (lf 11879587985) (lf 117661166649416) (lf 11879587985) (lf 11879587985)) (lf 1564735) (lf 9371954918371161129118) (lf 141304358904033)) (node (lf 32987295203340) (lf 1646665) (lf 62129454243941) (lf 3260743)) (node (lf 10847144907794593103878) (lf 1712209) (lf 132507057873069) (lf 16912449543))) (node (node (node (lf 1630343) (lf 116560715481146) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 1794259) (lf 8121147495)) (node (node (lf 945840594210685075) (lf 15436734566) (lf 945840594210685075) (lf 945840594210685075)) (lf 17114325151) (lf 7181475939) (lf 3211529)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 66528037642313) (lf 3342687)) (node (lf 58827831877675) (lf 132505178579089) (lf 9298240007367613317292) (lf 15033171992))) (node (node (node (lf 112711552868493) (lf 15033172032) (lf 112711552868493) (lf 112711552868493)) (lf 1564839) (lf 16980385949) (lf 8523833435)) (node (node (lf 954848892909928580) (lf 139652204838996) (lf 954848892909928580) (lf 954848892909928580)) (lf 1728707) (lf 486445941139456036) (lf 3227927)) (node (lf 6644097059) (lf 1794253) (lf 7449960547) (lf 1105944)) (node (lf 1053944578930204834) (lf 14430134419) (lf 140203907735727) (lf 116558702215196)))) (node (node (node (node (lf 1597603) (lf 15301640232) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 531476438915366934) (lf 141303419363537)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550750362) (lf 69825364451359) (lf 572022031244836926)) (node (node (lf 102815008792731) (lf 15436021862) (lf 102815008792731) (lf 102815008792731)) (lf 7822338331541218279556) (lf 131407277777063) (lf 3326269)) (node (lf 15369281699) (lf 13758931085) (lf 68727060930637) (lf 14227767303))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (lf 26941189365801) (lf 123709622509781) (lf 1007699)) (node (node (lf 1204243) (lf 131954818023496) (lf 1204243) (lf 1204243)) (lf 69823350956079) (lf 6510329936) (lf 141304291786976)) (node (lf 10537361557) (lf 44535120437257) (lf 66528037642343) (lf 3244363)) (node (lf 1035923583015338118) (lf 53331750395921) (lf 139104396091621) (lf 10469212184))) (node (node (node (lf 40134926016521) (lf 126456320278586) (lf 40134926016521) (lf 40134926016521)) (lf 91882494649641645491191824) (lf 14698569883) (lf 7986798679)) (node (node (lf 46731190509587) (lf 1695864) (lf 46731190509587) (lf 46731190509587)) (lf 35738289143856) (lf 7181459491) (lf 3195149)) (node (lf 14966579351) (lf 647245) (lf 132506789404901) (lf 3309933)) (node (lf 10994736881380318609451) (lf 8265082710607389065360) (lf 69826572574823) (lf 983064))) (node (node (node (lf 253969) (lf 983104) (lf 253969) (lf 253969)) (lf 2023591) (lf 16980222109) (lf 68727732019261)) (node (node (lf 47830836387863) (lf 131955757547606) (lf 47830836387863) (lf 47830836387863)) (lf 55531042054213) (lf 128108474425541) (lf 3277083)) (node (lf 15235063971) (lf 1794243) (lf 15906726115) (lf 1105960)) (node (lf 33538393350181) (lf 46734814781461) (lf 8855513644349823500462) (lf 126454307012636))))) (node (node (node (node (node (lf 286739) (lf 11543085096) (lf 286739) (lf 286739)) (lf 97318390292645) (lf 14564368595) (lf 62129856946225)) (node (node (lf 647215) (lf 1695811) (lf 647215) (lf 647215)) (lf 34638710399027) (lf 1135026967093543068) (lf 8389492796)) (node (node (lf 963857191810515078) (lf 126458870415456) (lf 963857191810515078) (lf 963857191810515078)) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 3260711)) (node (lf 1351717) (lf 5436448837) (lf 1071986469458690218) (lf 524295))) (node (node (node (lf 2483101701) (lf 17046683688) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 122610110881943) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 16912449603) (lf 5435957257) (lf 5435957257)) (lf 68723570860061) (lf 140202833862875) (lf 1153061708850118878)) (node (node (lf 120409073901723) (lf 139654083887216) (lf 120409073901723) (lf 120409073901723)) (lf 98530627489893313900199942) (lf 9076870068535266394310) (lf 3178821)) (node (lf 1026915284114751620) (lf 647239) (lf 59930162339885) (lf 15033491552))) (node (node (node (lf 73735) (lf 139649520484396) (lf 73735) (lf 73735)) (lf 35737416605737) (lf 123159866687688) (lf 549504032302579762)) (node (node (lf 3025491222364862709779) (lf 14228774996) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11732696719070832476190) (lf 15101272273) (lf 3227907)) (node (lf 2080595991) (lf 468418346611163144) (lf 57731273269289) (lf 3211601)) (node (lf 468400752277372964) (lf 62128917192721) (lf 132507057627309) (lf 548888))) (node (node (node (lf 79174032212100) (lf 548928) (lf 79174032212100) (lf 79174032212100)) (lf 131953275027600) (lf 14698586269) (lf 2023655)) (node (node (lf 10182728842672787832836) (lf 117661971955796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1597507) (lf 15504007331) (lf 3260687)) (node (lf 123156108132496) (lf 876623) (lf 128108541542600) (lf 3285391)) (node (lf 129204227498147) (lf 5704933395) (lf 69826438291503) (lf 102265050841116)))) (node (node (node (node (lf 1204357) (lf 1597480) (lf 1204357) (lf 1204357)) (lf 130303739076749) (lf 14564368533) (lf 508967238281003088)) (node (node (lf 1433745) (lf 14228676692) (lf 1433745) (lf 1433745)) (lf 4501284810151336230938) (lf 69825498701915) (lf 69827243663455)) (node (node (lf 1677901832) (lf 139653010145376) (lf 1677901832) (lf 1677901832)) (lf 125907840344261) (lf 61029808136231) (lf 3309867)) (node (lf 24741763391493) (lf 5167947789) (lf 62129722712109) (lf 1105987))) (node (node (node (lf 4630683653) (lf 13087637548) (lf 4630683653) (lf 4630683653)) (lf 11745452199) (lf 122609976533143) (lf 9445818464106941382832)) (node (node (lf 10805715081) (lf 13422420040) (lf 10805715081) (lf 10805715081)) (lf 68723570745373) (lf 140202699612375) (lf 1148553160883421374)) (node (lf 1286173) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3342661)) (node (lf 56628003282983) (lf 1695943) (lf 110016824868412175078228012) (lf 16107233392))) (node (node (node (lf 1122439) (lf 109963645616186) (lf 1122439) (lf 1122439)) (lf 62126769446957) (lf 6107586587) (lf 16510632146)) (node (node (lf 10403111059) (lf 15034081376) (lf 10403111059) (lf 10403111059)) (lf 140200551866543) (lf 141302345441441) (lf 3326211)) (node (lf 6375858207) (lf 128107668906183) (lf 66527500738633) (lf 3244383)) (node (lf 1400875) (lf 132505178579145) (lf 139104127393965) (lf 1695768))) (node (node (node (lf 9887797121270329483268) (lf 1695808) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1378133375235407890) (lf 15101239453) (lf 8389615707)) (node (node (lf 10537312389) (lf 131955623329876) (lf 10537312389) (lf 10537312389)) (lf 811075) (lf 59930162520133) (lf 3227925)) (node (lf 3422855203) (lf 12175328519692063703106) (lf 7449976939) (lf 3187075)) (node (lf 129205167022243) (lf 14698586323) (lf 132507192090855) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 14227767336) (lf 1335431) (lf 1335431)) (lf 1062944631225090188) (lf 47834326425623) (lf 508966138500743216)) (node (node (lf 1433759) (lf 15033983072) (lf 1433759) (lf 1433759)) (lf 104466155389082) (lf 69825498701855) (lf 572024230805094462)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 125907571875973) (lf 4353927054535982366758) (lf 3227955)) (node (lf 10773348923200854310916) (lf 14027432077) (lf 68727060930661) (lf 1695751))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 9076770979996205891734) (lf 974931)) (node (node (lf 14027071633) (lf 123158724870216) (lf 14027071633) (lf 14027071633)) (lf 35738356244527) (lf 1843297) (lf 141304224686305)) (node (lf 270231922305826828) (lf 44535120453701) (lf 66527500755045) (lf 3342663)) (node (lf 11745419427) (lf 53331750395977) (lf 139104127639781) (lf 16912539772))) (node (node (node (lf 1122313) (lf 117660227125306) (lf 1122313) (lf 1122313)) (lf 62125695639569) (lf 1794203) (lf 8121147479)) (node (node (lf 1220629) (lf 16107044943) (lf 1220629) (lf 1220629)) (lf 1144019321196232862) (lf 6778806307) (lf 3227913)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 66528037642281) (lf 3178861)) (node (lf 58827831861283) (lf 132506252353737) (lf 1957999) (lf 15301640216))) (node (node (node (lf 95118293049477) (lf 15301640256) (lf 95118293049477) (lf 95118293049477)) (lf 1564823) (lf 16980287693) (lf 8523833403)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 1859779) (lf 468429893160960036) (lf 3277079)) (node (lf 3615787041520735256611) (lf 1925325) (lf 7449960491) (lf 10469212167)) (node (lf 1053944579064422562) (lf 14698569875) (lf 140203773485287) (lf 117658213859356)))) (node (node (node (node (lf 873787397950718084) (lf 15435874344) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 531472590289027094) (lf 141303419363505)) (node (node (lf 1187857) (lf 16107044931) (lf 1187857) (lf 1187857)) (lf 35738222026797) (lf 69825364418591) (lf 141304358887647)) (node (node (lf 102814874558611) (lf 138553901154406) (lf 102814874558611) (lf 102814874558611)) (lf 8412634141899923931268) (lf 131407143526599) (lf 3211583)) (node (lf 11611185285) (lf 1941709) (lf 68727060930605) (lf 14228185172))) (node (node (node (lf 13221666949) (lf 126455380754476) (lf 13221666949) (lf 13221666949)) (lf 35737416622125) (lf 119311441764553) (lf 1007667)) (node (node (lf 1543675923) (lf 13422755912) (lf 1543675923) (lf 1543675923)) (lf 69823350956063) (lf 794704) (lf 141304157569248)) (node (lf 10537361549) (lf 57729259970569) (lf 62129454243913) (lf 3260747)) (node (lf 26940786663433) (lf 62127843418129) (lf 132507057823949) (lf 327704))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 132503030849709) (lf 15101288661) (lf 17114783975)) (node (node (lf 15944596496389) (lf 16912449615) (lf 15944596496389) (lf 15944596496389)) (lf 4362584124) (lf 15504023779) (lf 3326221)) (node (lf 14966841503) (lf 630851) (lf 128108608659657) (lf 3342701)) (node (lf 96218878664867) (lf 8855446076609906966672) (lf 62129856897071) (lf 16912449560))) (node (node (node (lf 385041) (lf 16912449600) (lf 385041) (lf 385041)) (lf 2023575) (lf 1135030266031145164) (lf 8389607532)) (node (node (lf 10256777031044682629126) (lf 14362280022) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 46734143692805) (lf 128108474425509) (lf 3178789)) (node (lf 11476983971) (lf 1925315) (lf 15906726059) (lf 11543085063)) (node (lf 59926672416805) (lf 5704925252) (lf 9372026984762365821102) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p2462740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc438c46dd8ee21b72370c76f0dc11ba63b7876086df1d041b7426f8e2e09ba372c71504dd022637480888dc31b8404446cb8dca0222005c6cb00151b3e367800a928b1fb44a2473b87561cea514c2ef14512a9e1548a1c8da7011c3694a51902a2942426c8531099273e29b89ce836b012c0da41b1809606c20d9c04b036517ae1d585ea87970e941e5430985d20c222f4c3ab0bd117b61d585ec89470ea425144a187521282185c2e906150c1e174830680c7011c0314061808e0182195c04d06550ca60268328864f013419343c9874a0f221e6c3a5079903fe02480fe8c030ecc300431d859a276a033c2f10639013e027806687bb0eb41ee43df875a0f7a083c051020d06f602981bc8bfb0ecc2fe44b5876212d21fcc2f507f10c7e178831e8bff0ecc2ff494785ee251a275c2f709d512ce1d884b286670bcc199432f85e60cba198c2f3066128fe1198a3e93c304f44f049c38762270a552c5dd09a6144a551ca270d052a86332832d0a4d1b9e3738088939b002c4e686f293b7198c35742c593b60b1254fc43b153b192428346c58d8a002a54dc2fd06892a662a8855712252a5e05381cc952b079c1094a938bae144a548c48b0d5d2a3e2718184930326041414a8d84c2097c04e4a8b83ca0a62544c2f907fd2a1e0f381848e770dbc2f4873b0ee21d8a542c29504212a0e22986aa95030e7c1d0821494ff014402987bb0cc60a0a3c2c8530f09132e31484cb0c5529f6326858694f707a414c4a798cd619fa53bc395073e18b253ac0b1008529ce2e0850894e315fc14c4a6f893e12644b34a6d94b20ffa21cc4df0cca14c2219c4330c9610e2535c13f04291c0638187710e0129a6332832d0871276e4ed80888dcf1d9c3734a678b1219fa532c39f08fd298e22b829a92af171c316432185e20c823adc72b0eb5213642689570fcd2986097848694bf17c42da862c94bb015c1ad4a5b87c60ffa52cc64107fa13da52bc5d70d2d115622a8453086129561cc839506a5294e0f7829c94a3203c4ab87e2917722ec2ad8543103d22ee40885451175293e16982d5013929363418a4b8c7a0ffa524c3e3083d291e1e086168913158c280448389120dd42414a458cd61a0a51bc4df146d1e163c2809c948703dc24584348c03137c2708600948319a43274a3f8b0607ca51ec3e9091a106a51dc66b0d311b063b786c1001528e6320841a8e571db439546d78eda1b5a51bc65f0be6149a51ac4e70c9d1d0e3a1836e946706a41414a3187860d1a517c671145b0a8c3414a2b854624f2514c4d909b624fa513c63d0801289617e8a029447122c21d4a21835a145250fc3250a291c4638880888dc71b8c0444a1d849e0b9250dc4d30a2128664ac8846942f14cc0e34a158796284e04487450ede1b82508c3e30801283e06b8400941b06841394a0b8aba140a504c0e113e9281e1e084be940b0a8416f473d8e7a0dba501c4d309e5280617e854b09f527fe0d481c693fb015c0e649ed819e27b24fdc4f70c82100a4fcc2fd080927de17c840493eb017c08849f38632141a4f8c18f039927be127873f853e0b72366c36f0d9a1cfa03dc07b043127b60ab812c93d70c5c28249e98c7613d24f3c4df0cca0cb42af852c93cb13d431d868093c7055c09549e18196277e22b812a93bb022416389db8dce1d9c39149d98b2e1a024ebc4df0626157c28249d58b66189a4e9c5ef09ca149a4e8c4a507e610c239cc5b109c21402361c6c30e720dba4e7c4d309e927363b886c4939709644e4c3c70c2d271e14d845b0d5d05a6335868082cb05940468168938b15bc2ba84f29387056c22d84b493830f8c20e469d868a029c1a1469b8d3a18cc34d46398c7218fc34c49bf91de1adc47449bd8d6e25ea4ddc3e1086926e631f8682936f269c04e89b5823a26ce165829a934f07844d349b1862614024d7c5dd0c1d26b6196843a9357138c28149a98e760dba4d3c2c90531269614f886293472434155883a93430b3c168809c933f21dc2de887a933b1acc4cdc4a90cc21aaa4ccc1e505392656249869882a70a6c14e8153132925163fc8803100a1f943598944932f07941094995846202724c9c4df0a0126460cc8272931f06842e58502931b17cc354498b8cd210d239ac7670e6926261968665086d261e33589858b4a1a024c1c6710d05260629286ae92ff0c4c282497d89a614dc27b497b8b8a1a2a4bcc3e308051bee3b886fa92ef03b44b849758b961a2a386c7710e19223e447801e92e71e7c463809c92e30fc406a496f909a1e1400f496d8d6621d24b5c7df0d661f52383c7670e0d25a60ad812a92cf02241b786e30ee21cea4b2c3810909258e1f682f90825102632684090a09251634585bb128925861f6843692bf09544aec5dd0c21256e24984ba92b3091c172495788e6118c1c14955855621aa4a9c3ed08611b4e04480630dc21dbc369495181e209ca4a7c07304311bae39b86d181121b44375494d8b820684281494b843208540bd81f69293003c00c81a6928f05f427546c98016022436287710dc51b1e00586c90d8d251623284770705250e06b827292830c0c49fc00b06de1b1c3b6873c927b19c434047118dc21dbc388493b8342159a49cc295042924de0b18161013924d6427885b10aa24ce17e83fe86ff0dfc00f4931877612fa497c48d0975) (ReplayFast.packedGroup 6 0x2f6e1b7875c97b3138c5de4bd787ca0ffa2f2c5e50d2d2f5615d82de97a71ee4455896697a31e9444a8966979f094c1724bcd9226241435a89189797017c1a24bc98916160c3574bc78ff203ac077879e978b198c3274bc3896e1afa5e0c59d0cfd2efe17682e907fd2d4e5a983089707135c5c14bbd8b1227dc2834bbb89be157c2814bb995f22d144b34bb790661dfc4168966976b0fcc3274bb38cc61aaa4d6c66513592ec62ec851093e301644f846ff8dfe065a5d7cb9b021d2eb619385149757138c2834ba98ac6019a5d3c29f14392e9602c819303992e8e0e6816d03952e8627b81d7173f0c0c2d64b9d853e092c1724b9b95f6072a592cb17164a166439440f981b603e40854b998b32162c27887430d9e0f9c06d8402972f184430b82271427284c1e44b9591c20074009801b0f311f2646387c89727198c3544acf971a2b3a124c24903992e4656585c310f52e3e2e285cf17152e362de85c91717236400e80130036007a567c91311a6170c00e8013159d2d7e2e28b5e9713195c4e04b87908216f441e4b85849609544154b83831613d25c0c0eb01de25ba5bfc14b02152df60c38ad295c7185c57183c70dc52dee15d82e296f3071c01381ca96ef03ac077879496eb20ec0d0890496e7017c0e44b7181fe043a5b7c049008e043a5b6c49109752dae0c3827296d31d241e584be92db25b44404b6796ca249c35b890e96cb1acc358890896c70e941d5861496c30e1c2024b5f8b96244a5aec2f505ee193a5adc243044a08a40e384f10c212d663a186c30d9e1c9c135886906112d5e1d283a909792d561c6840496a7016401881cc96a301640884b4f962a1b9c3a88a1109412d361c384be96972c542504b498d1a2d1e25b86bc968b0bb4174840296870ae416f4b4184820adc16e4b3f91021ac443d4b3d8e9a128259dc2c302152ce612982e2966f05340854b3587ca123c2284b3387c60f9c4e6c9cd01fd0b0e33b814d05852cc63718acd0d892cbe1d583a90d292cb617682ef0c8d2ca61358b28965719dc24b82c29653062c26b8a590c8d2b8e30b861107762b8a593c6770582178434b4b25962e13ec1818728964320545904b2385761a62590c013003a006c3b24b1f879612f258ec70503692c6e2ee86590d292c6625e860b0d352c5e2c584d509e92c561f284009627176c2c5861085870b0c34c4489861e1222588c2bb0e7d2c3e12a82e4961b0c3c2af850096170a841724b098cb623fa583c4f5038e13440d48528960b025c0468266960703dc0854b0180e6013a573c2bb15cd2bfe2a684f48f93004c3e44afd8576281257dc1a901ee0a0a565c86f15952aee0098aba95f30124023810c95ef0c8c2eb852695eb0af415f86ca95e70f2c361874495e31b3c3a54aef8cee0aec4ca4aed832213d2575c0d701ee0432574c0e108012b9e33b8ae095cb0f0c1db8ad695c7176c39449958cb62652570c6590bba1a5a56fc6cb0e660ca256ec4d30a292b6e0d481c895b305f43274abd80262af255cc01315712b5e247849712cd2b5602d811095a7017c2ac81cc83a3074426d817695a320d442085c3158b004c5624acf80361db2566c3e708012b2e00e801b00261e3a564c0ef01d61e42500c59b14012b1e1dd89669537154c54d4ac5803600743b04ac38b12185a560c25505c52afe0c389428e7f091c39f4abd803a006c4b74abb803a006c3b747c9803a1f2255cc01d00361e4217fc2ff08092ade1258616956b0e9c375832a9567093c30b4ab1955e1f9414f87e687371414281839b00cd2abe15082a910512ab60c881cc9557197c2fb8526955324142a8881a9353204c40686c8928b01cc10848ad912a23343d286c891531b443aa48a58bee13942c348a18cd204ac082815b0869227653d801a9137047c14d489789c2193a449c1850c920a0a447c80f0535222e08e82cb052d22261668298910b1354323486989ae191a417c81d0b2e2082297c457053914ae29586490a5d203e094837c8fdb231c0f281e900261f2600d878c8f5f07840f2875901391ea63f98944803f1ebc00f479f8f4e22123ccc7b710d11e563ba87c88f231ecc417478f8f12203a3c6c79f111d1de63d187ec8ee31eac3c6476f8ef21dc23b6c7a90edd1d9e3dd876c8ecb1df43b347618f021d923a9c7950ec10e0e3cd83828e4b1e643a94045808a1c92179c05505e50b9e3c782e686670ebc199432f875e0cba198c3af06611d663cd875886570e9c1954329874e0ca2193c3a7064d0cae175832a86530bac194432785d60c9a1c1c7910705007600e83828027004c1c1401b80360e0a00fc8a1003d221644b801e90d322a400f47c98f92007a417c8a5003d203e434801e8fdb224c00f478d913a007a3b8c7ed003d1dbe44d801e8edb22b400f4767901e007a3b2c82f003d1d86442801e8eb3222c00f47539112007a392c78d003d0df61be801e85e70bcc00f42e785ce007a17ac2f5003d0dce1b9801e85e30bc400f42f785ee007a367c7250d9d1c76392871c8e171c9438546f98e4a1be2378c7250de11b7e39286de8db31c9436c436f8ea60dba044c75301111cb63a9872c80171d9c00547418ece1d92137c76d04dd1c163b687048deb1db437a46ef8eda1bba399c76d0e651b963b886e48e531dc44d446c58ee21b1238cc7710eb11c5e3b887288e2b)) (q (ReplayFast.packedGroup 6 0x36c56640c781f6031a695c3e1080134a66158510952f02a454b4d2783422542692c19d04e5348e34c82290d29348602d810e9a3f02243b44ba98a0e140c1cc8ba89a3b16c42814d1b82460a6a68cc5b30d15345e05f80fe9a2b1b9c37b80fe9a27168c3434d1180be043a687c5bf0b622e52686c199033e1e62685c5531559342611a82829a0f171c2da8b949a0b07a42da85ef0b0d3166326850098670e9462c4b9780962e5a5f1c2eb17c530362a58c0c98570bac6194b3385da2cca447c015111d17562748c2a8ba70ebc1d9852a84d3174c1bb85d484cb0994047826896b30ba45ac4b31968a2cc265bc3a5196d2e5e5b18b969a070ea45a74be387522f8a64fcb57193d2d6e2a68b5a99d30ba46744ae587522b92672c65b19c9319e1d58c66958f0e945634c6f875231ba364c0490d9129be1d48a6e95af0ea456b4c4f8cba313a619c3a9186530b61768c2c966701245994bd391c62f4a4d4c77b1351074613581d09a030ab40994a258a722892505c4df14152cd633a8b34961b137c58644898b7e122255ac04d15692b465c78ad099df19a46774c978ac2325a64cc5bd19312fd60788bf4971f16ec5c74b8d8b6e2e325c3cb5f170d2aae2728aaa958b20d45624abd90a62af255cc8dd15710cce02a8332866301541984293822604fc14981cf042933d6472801319e92ec61f283e70d9e2ec267fc17f03792ec639b8743064e2ec267ec54104aa071a67dc1e9053933e6189841299ef16ec3454cf591ca007400d8766996f183465b4cc391e20fb447f4427885e109c1aa488f825200640078381111e330c14e4c4f989e107a679c6490a0530ce249848f186533c62db868a865f01541974add8a722b72677c3f5020610ea676c3c3097d287e29c84d3143d33ae1e1834899d30bec180893e99cf0bf427b4ce58926265431e841a99c700fc0334cc98ff603bc6644579859a1aa20eac5d903aa15e2670c3f90c9d337e357828108750c7e2098399063d337615387e899b7167c0b44cd980ae0d5a0abc0cf02ad335e32c82bd19ab179c34b4cd38cd62b82668c0ef0f1d333e2cb8168999b28fc3574ccb85f225e2664c76d01d61fea663c2ab130d3316438824f106d330e11881f29983113408c4cbf892e1a6265ec4d30a6a13d265dc659154932e61d983b10d4d32de563860b0af1055e0ab8106996b129c3554abb89ca17bc2984037806e0c823f9c7f3157532ce192865b0926144431d8694996323742e185b3157132be5de8cac976b19845da4a958b6a2a52656ca270cfd32ae33685910d0132a6201864109e5329e32184f4994b123c25d4be989aa2fa2651c5dd0a2532860a784bc993f088425f84bb0152053c3654c9d895219842184c9b8446087c289498d8d62197c4c64c998aba264a602c55d1809325e2f784e5154132562f784e50a5132466488860991f2184647885b0aa22022645c85308d2322a647cc8f10c614cc43088090aae15142ad885f10ba213c2de84df1362140442a82f914b60ffc42b83e10cca193a649c0d70809323e4308c8f10be32462ab8808991f14cc4308849101215142a8885d10b6137c155894d1051323605280a70c2d322e23e8abc991300a41854a378aba28da643c0e11421321633685950d01320e2c8818b127d320606b811098ff216c63ec5970c2131ee2cb84f298f3043463bc0db01c61b1263ac0d90d8d31ce325841298e319bc3414c6f892a12344b34c6d98c213ca635c5dd0d2931a615e82bf12cd319e2f085db12cd319606b8a4298c701741e2853f8a7e0c941a34aa58a6a2a92630c63b0cfd317e15582dc98bb199c0dc828298b70f0425e4c598c162b1c3398696989331242804c518ce6314262bc3e30835315615e824505c5314e2ee8ae10d3619cc56b4c518cea259a61bc4f700ae30da627c6410a213136272864e989719d434a4ac7878e2b1a624c04100cd311e1928510988b0f042ac86149887166c3084c4187da193a61fc5bd0d1508de12a8ad2846b08d411b86a8987b1cc41934c39845e30e261dc89b15161e6261cc17f03e530de17c8354986b01bc36e86e298670c9c618c7330e791bae2898511035e1baa521c10b148612ea375c6eb064d30be02c80df02212fee2c98bfa985b0fa41f5893e985707bc0c246c981fa03ec364495784c20f544ab4c2986261414613c64d0825309633f866d0cde1d0a606c597181a0bf431d84f29847151c192865d068a0d1c17c83b50a02189c26885d70a21308632d84930d29307e2cb8a2a95ef196c20d8af70d2930762d28aec983706845394c1985fa154c60bc4f30c820ffa60ac4e31299304e0d28760980f1ff40778c069823040c1fa8988981f03ac1394c0d8b2e19fa605c2a30d0130261fb864e97a323345e84c078ffa03ac3b84c0589be2532601c913117a2ffc48d4c01897e0ffc1c383ca97ff06845dd4bfd92b220a25fdc4d515d925065c1894097f3053425d4bf78df21d525fac0ef01d61e32434c26b10d109b613683e70c8d2fce1138223038d2fc633882a70d052fbe111873a97db135427946ff8d821bfa5f5c5f10d4d2fa639e84d70d8d2f9e15f82de97cb090415e82dc97c71cf43998967093e0c9a5ecc1a104e6035c5ec8b808e1b1c343714be18ac2199c27381b90a512f7e182819313f52f762fb86ae84bb1c4c12e45ab8b56) (ReplayFast.packedGroup 6 0x24440a4099864a106a048c0c90132082c33d82070c060de404d809106f60dc44378267019a081c437825501320ec41d982dd056a0a6c42982bb13b62392066c2ad05460aac3f98abd106a0a7446a85d08193082c10383af07620e8c06b80c901da03343e788c70b12165c2cf8a1111a620d420288cb03420be454f43a39972082c1bc837b06e20e8c47087f2874732e410588dd040e02f42ab879711a6165c1d1867f118e18ec6a289508f2f082c5068835055621ba1d1c20711ba082c2ab88870f2e0e8c2cb8b831a9e19fc367863b184a0c0c27948e1855a21ba3e7c37906f60dc407680eb0f9e231c47087f2997321bc10582071972167c41a859711a6162400c8603013602441bd82671aa607dc0d082129aa7081c12a82dd056a026414d4cb98416081c04c837906f60dc43408671157a0a6c15a886f16f7095416e479b8b3a1a1a04cc37901321e6c429812d019632e45bd88d29973082c33882071aa61a042cf8cb89aa70a9465cca0d10692dee3cd820b10a619c410389d9054621ba458c59f0d011e6e458879a91c3082c46cc0e119591e6e14c820704160de404d837b06e221bc46787f311361e6c0bd88d503e5233e1568b0e8f3721bc10380910c06026c133820b0cf60de404c812b0ba220d41558b0e8ba3081c301879b013202441bd83710f5e01dc0778219141a1742458c2b5119e21ba105c86f11c20de41bd8371119e0ad445888e505762af46b3820b056a0dec1bc83711162239415d8abd0f9e0a6c23688c705321e6c1d7809901220ec446c88cb19de04ac3d788d501de09ca46cc37906f60dc423a8a1101c21fca467cac1040d22c61d883b313b5082e103825507620ecc17182b513b6081c12a82e3056a180c1bc837b06e2239435e82bb157a0a6c14c80990d16359c4f0820b04e5174e5c181b4875b06740d283f105e90a5e26b8176840f081c1d983ad0ba6236445886270c560a5c470823b06f20dec1d88371076621bc35d8d5505c91d661578a44852f081c3ac88e084c70aac17242079162174c46c83ad076618ac31386b111ca21bc11d820716f6214a103c8b10ba623641d683b30c5621bc11d837901320b8c15a82990536098c10382970256032c139426381360244131429785360ecc1d685d311b218ac04c89e1052e09ca458c8b111c2233c2e988d90d6e1a2a467c8b110de354c46c88e1197223946b288cf17aa214a65cc6631971233e47088cf0ba60ebc1bc809b06f60ec41b88d6510a62bbc15082bb11961fcc67788d504e60b8c11d81411295359646785d311b21e6c1d7809901220ec434586250976124c4658cef11aa09cc109821900721eba6a9c86f06f20dec1b888351aca0a7c55e8d67056a354c1714d67813602641bd8299053607cc4f0817b04e53596437883505ca354e1238814916322c4467875990de174c3cd8379013202441bd83711aa60aac15182ad106a2af43f9875904e203ac07787af1ac7050410b47598eb209ca6b0c11f1ac6226a3acc19f03321d6408f8d610539358e13b80d49ac3174c46c83ad0766081c104862d099a050a6a9cd530d0535660c38950916321bc1d883b3116223946ac86630d5e357e15a82de9ab30de41bd83b106e20ecc6aac2a3063a2af249dc2fd149922c625b886f0cf6174c46c83ad07661a3435d862d013602446aa88d30ac6157440a8263116224ec13980d71ab1355611d837906f60dc46638835102a0b9415182ad157a1fcc6aa82e3056a0a5c3e78d5792862b526aac23b0cd6221c3cb82e3057a19fc2d185911a9b2b5c25d4297840e06640cf8d57052d23560cc819f0eb1174e46c83790b1220542e9862111aa17045c6883511c221bc12382ab1aa923562e9881511a621bc6a68835032223526a6c8d90b120de46af4c6198c213d246ac8dd11a614cc2c483af0766091c4e788d5038e2bb40d484d11a99357617e84fa8ba7237440a8d5d0b1223641bc85d31abf2e3c6838d530cfd174e43788d30aa2162441a8191048e273c46a89ff0ba535762c488d906f217045c6883511c221bc1558d530d01356e0de82829ab327d43e74d57823e1d626a9c37906f60ec41b883b30ce219ac6a98abc9aab0ec41d982dd02d20ad435688e499731ac465c4d53863a23926a8c66b14cd353633385309a9311f4234801c9a7b0aac34349999a9a0842445c8211532248a108c01703ca34f44cc888b1a92084415a8a8a92bb209c40f895d1041352654685c70429084669e81e5111235240cc821104760b8c43c888119a621ea4ccc999003a2a2c0f284e9033209d40c24d4f8a9a064c1828d349a9b079427381b9033206126a5c81711d615444784d499a9626646a48d3b1251352e4cc8d4b1a9234ec68389249a93079469e8d489a97079444481e51a7a352c0cc8210963b2c7457a4d4b847606644cc81e51a7a350c10b85891a76245c49685490c22177448f84e7037206126a4c199042d27f64fe80ba9a8f165c53c4d45830e13d26a1c19b1a6e085a4f9c19b0b9a27ca6a0c81b04aa242269fc66b132934de2dc8d369a7b005c03989b69a77173c2dd801c9a7306644a84d378b9a007229ac5351a6e24442a089129a6f14ec2a6891a8a6b20744108535103d34d62cb84fa9a670e7c3454d319256242c35a892294630174518496586ee25924ccc123133134be0718bde9a5b))) (q (q (ReplayFast.packedGroup 6 0x115e30186bd1cfe0ad415d87c305361a2c699845714e2369a73fcac10f7d2c7e3688ad70e962c7a73ec59d18cd39ee11285128b9f173c56546d9880a12fc08880a716c20cf41e580630db21d2a73cc47d08d22b2a73bcdd30ff139d64638261129d39ce598800712b603fa738c3d50c55372e6e58c989c8334cc7204e6f9a56193a720ca6309011c46388825a963331541718e41092e2c62736cb33080139ae23e84691b4d39a627085029867395c61984be9ccf34a434b4e658cea123c34c4bd384a609045e94e639706135c33e8646875b0c4c1d689d69cc30c4c13983ad875a104a72fc3110085362e2708d8a9cbb0aac522454b8a96166c1e08ab29cb70f842184a1b8a6e286a72cc54f14d9395e24b84ba9a530b8c25f82231a51395617180a9097d394e1d583a90d35394615482de8e1b1c341394e4f92fa21e2726c8a70cd62cb271fc2991c7e0a72725c2ad05bd392656385e90e761dac1de86d09c8f211415188289c8b067c1bf4e4387122f6a708c5dd1c2139066338c510d2d38fe0ac812a9c7b34cc34584690b661f22716c11f19f6006a694c0a9011230cc389825a932f06644cb468f89a614dc247897d05fa0c0c347869715c237ec2f18e2d049a0b8a347c6730d1e34a271dc2a3055621844218273126e067c3c84e1d8326387271cc19d034a1e4271bcb7900c138d60cf82729c6706740d287709c63256c47d4e2f8b4e259c05384be9c5b273c4be830317b72f6c2d64e2b848e0b8a6c2c4651b09263e2af84df131d38a612382a905b9389e3c7819f1055032606483289c4b19ac5e08c669c470e1c1ff4c5f848e317a710c30314b5387e327827309a2061c27b4dd78b662c82377c3ff0e7a00b41f386ef01cd30c620a8dd71bb60e9c6184e1d860a13da6d8c0770286010c22b8db09c3720f417e88309c3306940ce87649bbf377c1394e1785fa25f270ac31f0082104a709c35106613846289863b1635383e3458a711b19383627085869c170f8420d49db88ca276a704c14b0839381e22e83f89c0b134c29d8c1c9c070c4c2b183528417082c3fa4e01937610026ffc3b5097d05e60bc8b5c82db05b428a47038d8a1c0c0d84dfd864a0d126fdc69719ae178c56b4df98c761a3c2894df79a6624242d984691ae937d62e08df39196086267fc22f19fd0bb617582ed1122124c20d4df198a2191a6f7c17f1bc137b615489588843012402684209bd70a640f780909bd31bd457a4de78b7a158c281417f850605fc14c4de5906a05640a14de3848e0b726f0c283053208bc0de4ddf833a06943c7470d833e1e7a148c2ad0d050a3e2498b8883b7191c147829109aa0adc38681da9bbb13542b784f49bb7124c62b4adf874e2b7a6ecc00d0ef1375e1758ce511213756024804d14921e82618c493132a339452d84b90ce619d419483871861374e1568a449ba3062c3634dcf8d962bd46e6c24105c5372e1cc8dc49b93119423b8407189a193c1c18013003a006c17b4dc7835208ec0e34a6d85fa29b44fc4dc5993216f403380411415370e691873b0d29370633381bb05920a0a6dfc3f5020603544e18cee902b0fd4081881501a936762738d9c9b7b00d402083569b7703b40798b5c96132c244954db988ee369a6dbc03f0a09369e009801d1b4d354e3588d529b6b16e42834db3895e1aba6d8c39908fd36be18d81a30a0d36b642185c70b6a2ae26d5c4af0d4d36a62e685b91571369e00d87949b4b17dc0094da38026006c00e876c914b07a44524da1907616ec6ba40b98c4e02e43144d9f88d62ae26a9ca370b7a3264197834b1aa536760dc852c9b37225c18c4d998ada31ba6cbc4b30d5d311612a8c44926718dc4994d9588e21f3a429cd330d16201442988469b2715b44b34d918bee13942984d8f829e27726c6c46908fa2ae26c5c5b70a0d36266c486550cae23ea6c4c8ff0cba24726c3c2b50d5d361623b8d749b070b341414d8187f6082c1334d7f863214126bec4771af7119467a4d7987ea193a6bbc013003600743bc4d758036004c00e879e9ae70ed43164d718ab6154445c431986360c641c18d6f803600741784d6d803600740098770971b137c2af89b108ca2e326b5c4e30c9d35a618c85cd0a112bae4b08aeb0825359e6998465157135961eb8d529aab1acc35a89249aa717cc2b086269a9f03dc0874d49803a1d4a5c8c87b0b662e426a2c55b0aae22f26a1c05100aa10da69dc5f5013934de47484750fe934164878475100932e62dd84690f9130960a5810e953f0ad45484a8d82ae0a6a527c5f30a51276e23b8aca936f1934205850693431d5425149998c661a0a048c0911a9124de04889988423024410848e5812234ea470c0911a6d23760488d4280270244009401b8122006a44ec09111390076048801c91ab024452748d381222682465c0911519054e0488152918f02444db409d81220272443c091126d21be26f85c11361214e23485bb19e920d60a18457025920564e184348f9f0244531801b00260e0c5ae479788ca11dc55c45d189ca34121d9c6350b36153457643b185f20d621d7c38108ca099a1d1cb87108a1704492437b8702270c25a815f05350de6478880108f624a21b8c6f501fd099e479880308f2119c5ca420b88f6119423b87f2840f0fd46b040cd878e12fa064c6cf0e6d026e19c85108123) (ReplayFast.packedGroup 6 0x24dc73e856f16ee28343eb85511cb2168c5f98b1e877b395c733406d80da115c1b883bc893f37b440d437181c21e944668d2d0802289c50883e51036042c56a849f057e0dc457a449f85c61a641208b37115212821dec06d08ae0ef43fc890b1036127c1238b11056a0afc15e88590536047c14c864515aa1e944858d030ff20a6c08f8113103622544668deb178e1e7c13981a5120a2aa45fd89fb060631445dc845187ca1142322c81b0f4a225446680d701c6036c139817b0f3e06944828aa9038e073452c805b115a2e0c26b81730b4e37c224fce2b10350ef6036883b0682216415d806d10760d0442c845706d70b8c33b86970bae1a6440d87a504763504129824106d6035c59b8d0286d720ec2e286771036242c1398991141a2dd40cf8aa90f3e34bc05e836311ee0f8c24f886911590d8e3348dbf102a11241a7834d0c550d063fc87a7126e11f45e3846904e635d47168e44867703ac077801e845b1f8c403893701d603bc3b241d38b0a30e2036c36308ae01b41b5417185520b92036c1f916de0af415f82bb056a2efc6968b57194a12ec25f84930d260ed40368ced077a093405380a305ca044408780e301fe1bcc37b87170e5231dc38387350ada074c26e816b064e08142c4859306120ffc322817702e2073428881b282e314cc647868b05321af451f81f3045a18aa036c4bb0d26124c25f8b571a5a2efc15e82bf15ea1b8c37a870501fe042c08780e318ee01b412386d3067a2b9419d834107fe074c26e871080db2d5c15f82bd0dc62efc69684bb09262bd437a80ff021631dc07180e1021e1b8436d86d10e961c1434984bf05760ad4172806d076e0e2c1c486d3040a073c0b881c70532323a036cbbf15ae01b40e984dd040a163c1e5805f067a0cec1a083ff0e23144432281b302ed182e061864686c7115c5b7836b0cf6077615f8d2d16ae12ec25f849303ba0384085811101fe029c6f441dd8976124c25f8d2d057e0aec0ee80a70152043c17280ff05661c5437941dd8976124c25f8b571a5a2efc15e82bf05762bd437380890dc61bd438d870f01fe0acc085810f05ca31dc52b87110c1606fc1b1838703ba0ffc322864102ed295e5878c348c171b443a5871100be0f2a1b5c60b06d6248c17185e584aa208a1b5c60b06d6115c40080e1097e2d8425f8e551cae329430187b11146236c2f28a091045182e1b584570cf60b7c5b782e30c16088c154824f0ffd088e6528e53177e12fc11183bb1631182e17182df06d6182c15482470fc5182e301845716de19ec111cca51ca62efc1118e57097e3954070840516c2044419e85e486d7115c1b586bd0c16248c52b8843159f093c1714a5799ee3632305c6bd16de0b8c097867b177e12ec25f8223048e093c11f8b7115ca3964234856d159e1a2a111c4bb092612fc72b8bbf1caa32941718e5305be324c34b860b1a52088c6e786e30e661bd438a8a5700be2b9474182b294af394c3718bbf0bca0d8c1c38e49064e295a649cbbf0c7a388c6494b719caa0b8c25d8493097e395c6528e531a5a2efc2f2838716c20ffc071863d0d2e088c36586d309f31bd45b8436b86d637ec40882e304763294406877b1026180c72b84bf1caa0ed42f2838707120ffc31e86410d2e13e42eb881d0b7a158c3154dfb86d6329416f82e3101a1dec409812f0cf612ec25f83b71bf608fc57284690ada11f45904dfb9cae34a434b8c938cee19cc33a82b30e3a1d0a536c55314d917961e587470e8a1ca437086730bc922661238d0a86d7115c17182530482091c16f8ca516ae2dbc301812f0cf6395c25d84bf0d961b9c37086e309260ed4399871b0e8a0acc33b836b07960c9c1af8363070e0e2444c8c931c921a5a649ca57122a14ec27d4a578a8a10141ff8c770c82288244cc247047616f444c856314ae18aa44cc8310342324c139436b8cee0b8c1da833500be0edc2248dfb076e19dc5b78253048202243b486e10eae091c301867b0d2e3a141b588a3113217a42d689ce9d0b19dc34b805f16de094c12086cb0dea124c5728e838aea09b45b84dfb89260b8c129824704762dbc2de8e83112220e46fd8c051c613a0e24586970bae18ac2ae83311a9e10ca61ac2bf18aa12ec25f8d2d140e124c1e38af50dea03fc087810b004a1b4a58cc2e304b22c6259ac3f902ae313462e8dc103e5115e3df87d5166a115c15a82bb057e0af43e182990536044c065868f81ae1dcc3e6840508020f841f187d30cd2193c0c18b770f2a1ef401081311bda12fc1c780a31869115e59a87d50fba115c06b8b150fb61dcc3e387cd0cf6395420284010c7a190434b8e2f0fae1544347830309ea2fcc2b7873a9c5f035c200863d0d32101417c87730f8e32643ec8dfb16c212fa618cb770f792cd622b87db18621f743ea82b505761f0c139829902f63a1c3eb829b02262cd415e82bf1d06256c3e986691c5e15841968c971d0a36f41e787ce9c5f19a42a8829902f61dcc3e387cd0fb237844e781030f2a067c3e0824717f638bc0e64e87941a06943e08795113637b43de4e838fba1f5422487cb1cb21f5c4ad81a50fa61e54740c669102930c63ee8e810fae15443ea82730ee61f1c3e6867b14da1f2c34787d9186215843e9832d1d063a163328d9d1b7e1e52741cdff1b791a3e34784ba9d0309cc0d08e2b0f81)) (q (ReplayFast.packedGroup 6 0x374c3ff8a450546333e66d885e99932a346f0495d8a1614d466782ad05460dc4018895d12bf332442d495d8cd6142c346859712be399c4ae495f8b2e257a667cccf161e207263ec7df0fb6142c29a85dd0f7e095463e87d69ccf0b645704b9f8d1611c42dd8461164115ce27b8573173d394e2e48ac49bb311d46ec4d498036004c6a44e4980be2262722c475137a1a2c69984610b66006c009801d034e03d41394dff956211c46ff868a95e3135c5784e2f8d1634cc2d98e2388c2369a6ffc5bb1bf711843f94dd98d1634cc2db84610fe60aa4562416f979e2f9437186e502de05cc0e44b518fee20e40d08b51182a303c6ec4c79848e27c45e78ba30dc61b2463c42118ffa084441f4df1852a050a22bc80301d6115a66dc93719b526a60c3806d09ea13ec05e84d7060a26a2664c7fb107a24dc6648273033e310c3b64deb85d20bbc2794de9817a1b1a688c05f039533f668d8b9499b70cec139819f1886007a65ec54104aa33f40e681af1427016c02f8a12980f011c02581ca842308446038273033e1dc4621c46308e638b261ac535122626ae2698c1c91cb11cc00941018202046c06a46ef88c232c434543b9877229ba36cc24f18851a3e3278e3f08ba0a72227c19f03321e421b8c2ab19b50dae17582ef0a210d8e1f18098868306442cd8cbc838b134c29d8aec8233113c1f3811880db201c0cf81990ec900c6013881b00621a3401383fb038a317c39f8e29121a21643fc806d030e09cc3478bc6844704f452941c58d1a009c3ea803107f620ec0e2890d06e20d041b58858838b009c01883fb0cd639dc6e98a3b0d2e071442c81dd854629120e2c937178e29e4506890512162aa449b85d7112a1e9434685890b46165c2b7890904e6061c0cf8bf30f3e0b8c11d825306c629bc47b418f833a26aa018c031030e009c15f82bd0faa071441d818f031209cc06b8ad51a5a22b20e2c027057621643ea803106e2061c3fc8937178e09ca018c0271216009c34683fb00da243415d88591ba61fe401881c5126e2f1c50641c5921a268c5224031804e1f5415f82bd119a00c456a8a111a5a33dc08540318d1a009c1fd806d121a1f54554890514b2036c33582bb0f4a23343418a7907fe0b6427781c7039a191c02d817304de2bd2013c02716d60712013c1c5004e00c41118b6f01ae077416f81fd05c5077651381dc844707140138031030e09cc06b8d1080631efc0e2818704461f7c013803104e51a3e09e8a53012100c606b87cd0f8e1dcc2028b3900622b0472b84010fb6373c1f38e2f0d8e062c3eb4645828211a404888e503ce085a22bc4571005009e0e281870576009c3e187830d1e2022013c1c5057e0af415a81870c8a1bbc13980d716de07144098111004e30d436c46ef838a0ad415e82bf0c8a2dbc0c3868f84e6035c5ab8b19057e0af40858ad515ea1bd47394645830e0a6c139811301960a6434787be807b00f403342238cf6088c5b786ef094219145b7866b0d3229e434b82e31caa2efc25f856f04820e2456b4d119a220442694cac910011bbe11181c5030e291415582ad0ddd34563f1880714f2226c49b8589105e1d940068e748ddf0aec3778809045b08b413946ef84e6035c15f82bd0cd6256c56a810b1a5a2cbc67b42238cf607143e387cd04461f0453c8dd3145e1ef43e18937194a2ddc50687d709e216442d186ef08091b6e42186db100134460e082e2838b1a341fd81c499ef012468a4b71834218062e0894d0c56084c0f0860096a324dc506894d01de03ac17b4b1981c62d420d1c1a31be91c1e1fa810308691b6e49b8ac888af03bc3cc43bd926e2dda111ce5d0fbd077634c848f07522efc1de41c580da088c22b81dd038a397441241c59cba091c5b782bd057e0ad445388df12521b6c383805b1a4207140e680f7035215141418667123d1c1e15d886311be1c1a571c89b0f31295e02f855b03991c1e12382b51a5a12fc25d84930e0e0e241c58205039e0a6236dcca50aae2b8c49881cd0b1e016c4b341dd96de0af415f82bb03ba2094403880d102620243358dd30cfe08b4506881d12b634b465284bf14ae168c2c880a709f21cf20eec6db1ba6077236dcb6f03ba1b6c4218a4505762184400893715920ad444d8e3a94af19ac652881512ce22a62c8867e902b168c33f46db8cd60af415f82b5148a19fc16c8b2f12b634b45df8ca5097e0e2436d870700b634840e281cd01ee06a42a287118506199c33488fa8e0f0af415f8af50da21bd43a580ff1a220f2a36dc58d158d07765b781dc88af0af415f82bb0f9a1f1c3b987df0fba1efc3e1866b148a374c33f82ab05b21ef43e084bf126e0e245bb8a0d0fae165c2a88e590b2207340538b1e844701b435d845704461284715882489430aac16f422396de19142508dd304451916412880d102619ac34c848f0779128625082df05c608ec3838b6f0c8a1a5c2eb871105461b6c42f471196de088a383c28505c60904129823b05be2dbc72986450d2e1a642eb84970dce1c6c15987070db6227a383c6990d2e0b8c120825316de19fc2b78ad70de70e2425f46db8cfe16246ff862c8c8b19ac111c223125112865b78ac1104a2034409866b0cfe1a642ce848f1631115e3e687c70ee61f7c3ee87bf0cd6374c5178a450cfe1ef43e182ab0f82329434b8e551cae) (ReplayFast.packedGroup 6 0x28e5608031096e174c12a8e7f056a0afc15e82bb0146142c333820510c21e0c4288557175e017c02d8adf0dc21d14633869318ae257c23a87e6840b028c33382bd057e0ad401884b70ba6095473f8299040a1054108855719b62d8c4af8baf00be016c370874518ce175c15989d109be193c1f083f50802035c139818702f606940e382f3035210e24e8c4750ff50ace12a8b631cfe19ec15982e492bf155c12a85d316c60af415f80e117462b5420080c519ed084614d821108ea2002108c667025e282445f832d088230444e8812b020a056c5344205856a0a6c05186670ba609541fd815718ba0a0c0d48053166a193c26f82050aae071c0c382731baa072c5bc8b6301ae032c02d8b4516ba03bc50888f912be1fda102c0a30cce0fec15a829b166a193c26f8157050606a401888ff042208144004b3581a6381a102c8db11460af4102891484230a6c14c86671136346c5528b34840b15342e98255185e03845d18ad5038e062c36440a38576028c430878304222172051c2b50062174c73f80a30cd237bc07b82051746336c10884750ff91c46009801d16b9028e15a829919fe0a6c01885d302ae028c1028dd504221c441f1840101ae038413987fd02f6069444d87708423155c12a85d316c60af415f8031096e17741b586110c2a333c1c48cbd18a2061c6ab42059cfe095423a880108e211840b88ab914f6210a051c211056a0a6467f85d30536055c0e782bb057e00c425b82550c0614d460387111222284406b80e104e637840c3859b038e0814710861701462e5a603ce7f057a0afc01884b70ba6095433d85dd180e0dac5b186110c2a333c1c48c51197a2b545e780e10406324a108c2b5053233fc2e9829b02ae0a0c32482550c060fec19a856904222df46dbc2731b6e0e6a108c5d300620954741891115a6064450482109d07174c2ac825516c600c425b8c0715a6061c13980d7144e333a73fc603032e194c4118603032e194c49482551cfe218415d82a305b939fe30181970ca624a446788010d1a2c241b888430db6081c73ec44f04e5174e2e986530fb939de10c8b0513c139d633284df1af238e2739c3030b3232a2733c1e51c7d35765bd87be8ba7180c2e94a1387c6284a65ec3a51979011e1d28046976319a4620458f8a9e35720eac58f03a92c7e5ab8b1e942718dc5d84047808e284a4c0c6631301390e07e810e97c701345f14dd992ea3762717c6b71c5d38f61d28e429c2319647084be985de2fa20eac67903a91bbe35b86ee834700340d14e2588f638f26fcc6331bf1376e32d8dda86c719741b14adf809a2b7a50fc65d143d36ce15689989acb1ad46b2486f8aba21ba4f9c4e313e51c1e33487069b0b11b46c24dab8cc236ca6cec6611b55360e3318d829b23197c6c84d0f8cce36721d1c4ed07450ebe1fd83ae9a0f17146834bc18b7a343a38dc7dd0aae1efa2e9ce7f1782065c712803085670b6415f82bd05762bd437387050e360acc1a085d29c4b11d43de4e2388ea1f8a66dc04700961dec12a8ccb8aae072a633c6110c2a0e241e44bc185761f0c0cb82b500622f0415487c114f611c47114c3580a2041404e4bc1961e1efa09bc6e70ea2289c5a5869508a2319c09b8404871f09641724137871e04da37fc699166e1bfa5d1c0e1021505d60ba864696a72cdc58a8bb895c709641714aa59a360a640f4870188e62ae237fc6970d32178468141978dfe065c412892504aa1c0417189290aae095448f88df114e1ed401884b7056a0aec15e82bf10c6199c5878b19175e016c02f88c1154a245c26f855f16a6200c5d185891776063c0d28ae29747017c460855711be1ed430b86111426175c1c38aa114b624025a9c91711be1ed407082a91662042c4228007034233dc6658504954b0afc15e82550aae0ad45d7805b0dc61c5457a870516320aec4af82b30ba706442cd85d3038d257e57a82b501c2042c07b82830352071c0c58d2d0d8d1c063ef8197806230d40cb8dd306e2201c38081a1045a0774404495d85460b7a380c82f14f1065e4ae866b0dfe00c425b895f154a2cbc56083710aae13b412a82bd057e2dbc58c8b53039607345d181970e0206d25a9c66b1782095402d805f1426373c30a872b16a62efc1ff83e51c492bee57d810e954b233c12a8aa518be0b741518b12954b233c15d83711625257e0188ac106e2233c15d8d4712bd25763df866b04aa2574148837119b60b741518aa49bc3084442e4cdb86e219ac14882bb15492b9e1568b1292bb351c3eb46ff806212dc4ae84ed15ce1bfc41287b5114e237c492854104aa177430a86110712333c33986750d861d5c17282e30b5e0afc1018cbc999f17742a082550c2218541c48ae119ae0afc5098cbd030e31f664082728dff00c437f8c359ba61ffc52282ab0546333c42046ff8cd61bfc6e98ae106e20aec40388091733068411646ff8bba19ac2768031096e150412a8c0706e22cbc57082bd057e0dac5e08615142632f45d18b191a5a1bfa589c84310c21b6c5064ae78fbe25743ed866b06e22b9c1488aa58f821f0c3de83bd1419257663e895d0a1614d401884b7104a1ed445388df122e249412a85dd1a5e2a9458986150c2206b41c48c350cea1cf45cc86c701f232f261ac38915c20afc65e84f117ae2e624aec50b006225744108c351082)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc13783fb0f661a3429d8843004e11943cb837b10c22bbc47f8cc30cd2193c2748dbb1d0239f21bdc84312161a341bd81e91c7e1c1c377402784de009c21f86ef92b623fa29dc2a914410fa65538922873705bc44285e505c609bc29d884310460aa4587426f91e2028c491816f004e1a3413788010dde00c432c8b09123a325c6c6426f91e21f74070826f006218dc200426f82de23c4051888482df0fa4494816f05be09bc1f482b5057621845cf839b10012e7e6e9892887d3245413789291ba620041f4884312a2113c5cf82a314d221825cfca45125128864ac88228a770ad415d886114f62e7a1f4ccc7125109be494826f11e2374c40080270146248c2b183e9108630540d08ac904e50fa64118c5f0146248c3358027056a0aec43083e9052220021f4cd1b07d22b2429d43e98ac6138c0ce848919262ae2137c8f1125224541f4803104de2184151899884df1a34584866b130a26646e9826e8bb70c9c51043e99252208c6148dd318be0fa440088430db6176c1394c298cd60ad415d88611c021a0a5cdc01f03322102589c31306b20d4c059804f006a00cc6144ae7849e2082542c48b097508462d18bd0804f2b9c0138b9b04220fb43cb8669112d08465cd83fb004e19ec48a83790d1a1f740138ae704222e6c41188bf00be154c5428843162611943cb847b0b7607a4345829d1c7e1af406585d1066236fa5cdc211004e2b9c45f87dd0d1a23c422480a30062248c32c891d173624542de8e7514152e6e411805f0aa627d406b82731d02061c22781cd048e210a589cafd10c127be15d89ee95cf23fc108895b1215084601386ef1246084423688f0955b0b2c4654a85848e2ab24a2cac11245221637789228e033924421416f85461c02013c92907d2009c0b78929050a0b7c380c2ab15cd105e2d485950e85009e411802702de0ad449484171086098e1238262882f283407980ed15161e421cdc41712a1009e0b7892911e2028c491839b1216009c32c8999123a0aac6028842873722fc3ee88f112520ad4142882300be05bc7008a0910022c4c123853b01ae03ac564839b1c72138c47f8db70cd214cc32dcb9b021914ee1398417913638e21cdc8f111b622fc3d887dd141220040b782bd057e017c45180eb159203bc71c84e3073614cc63c416f925205bc1f4c1dd10c105be4948915104605bc3358985148a0ab4137c8010db6081c71d416f925224540b7890b0cd6261442188bf11b6228c34688ff161214ec6e980310cb6247440088f11246174423c8467157105be0b7886103ba24a20b7c823122a24a41f48c5f02de22fc20b826f11e1105e62f88430f66028c6e984171246200436d82cb0592081c4658887013a113c0398df112890fa615a88bf104624544948e0107d2247420b88f1161e248c4ac88430ba22e7a20bc7dd1412331c55243e9925222fc3ee8e05108629ec3808a09173e23c20b7c823117e24a448a8a8511e20fa40b78c5f04df0b7c42182ad1002176c4a8416f922a0ad47008b0f0fba23fc3468b0900be154c6f082b51c020af415f87dd050a19ac46d87b111462f3c57a80890ed2043c07d8419082e05bc34a80030bd209bc44247018e0220020b7c2bd057e19ac07d86c9082e135c0b74de1856a38043ee84b711b61ec46f04e0185560ab4552c843154a20026f0c55300be38045e782e504aa3782700c2fb0689378615e82bf079a0d1a1f4c8bf125224541f48a8511e20b7c156846f10010fa647f87b10fba1a34584805f11b60c942698553143e14440d686930bc6106c1f483eb19d20d121e6c6e10e8a0f32542c68d161223fc494866b0f661f740cb8291198e200436d88431bc224742e8870105960b24465809d110e01cc2ed8a8502851c0668d87009bc30bf402f85531bf905be0b786469b3f16fc2804d9581e603b43cf4d1d89b2144267ec93717ea283203dcd1b19fa341c03d453b9a3a14ea659cd0d1089196e2a9859704aa291a29dc4930cb619ac29d83251966178c25e83b7078628f463489949a3b012c50f4ccf8b4631a24c2c2ab130932f649b8bf49927138468e4b9f88be367a5bcc04105e12c7615e8b1c964f29ec68d8da694d311e42338e2c8e170aac50687c08dff03cc07687948c131fac53787f6809b013402585148c0f1c2c3b545db9886113a2e9c5a309e504de0a380c119ed028e09b82110ca6174c05188130ef6202415d8677164e2b8c37f86970d32035c06d80e30bb60b8c139824f0c0e18240c388070342207427d858f13522964181849d16b1257e57e88088dff174c57c85d30ca62b8c01884b7144e1bfa09bc1371cfe084432980310146388a09bcb791cfe084432985d30062028c0708ba301ee04dc171824f190e201c3338b9f12be20624e8c44114d104de73f82b50536044c2e982110ca62e8c07b8b790062028c4098c5d0cce274420a813705ca0aa44038a7b1b29274607089d096f339fc10886530062028c5bc8e22980f16140c184ea826f0afc32985d301c22d145b78c55006212dc12c82d9026d2de65bc85d3174603dc07080a3103e19a46f782b5144e2b825bcc5d301c2028c4e8ca111031257e26184c91c01084641180a39582028c3298659123a1a345848e7f0ba6180c1fd82b50576218410886bd1c1e390221cca49021e017c02d8ade8567362c102c03f04e5) (ReplayFast.packedGroup 6 0x221c04e809f07b634b41e98807090f009c329866b004220f440a882d0efe2cbc2a889b31c36019453980ba87a7009c33586530cfe34b405582ab107a2054416877f165e2bd463486c717ae135c27883fd100d0c86329866b03de13a414c82b50d2e175c6a8858682a705d40a98825108a091c584829a82a705d40a9426f9c3610120a9c0270ca600c4137800d01de0c840a1816302a50c86077803b04e509be15580270ca600c413780eb0ec2294c231830f88e60072137c0ab04e6069c0bd829c82eb05d44018d5104dd031e063860a84df05d413787e280f300340388079013a049c3f9426f804e194c0ba88030cd602ac3fd88150eee1fac3f8819700620fec2a88d2f07a609bc1878015017a033c09281291366232c17e87ef07ae0c8410c8215030e07840f4809d0fe6027c33f859109de0ff451d86970916175c5f98a770c56182426684c90ac202ec7098432864300542438075134e0272137c02701561fec329866b102a1ddc3f587f1006212dc051800d033e0c8410c88cb028a09bc71a43d3804e194c05587fb0aa234bc33588150eee1fac3f8803107f618041e9873b061e02f44d9867f0b2213c427783fd14761a5c24585d717e60b8c11d82530c5a1824264870687fb009c329866b102a154469789b305b21ebc0e681c707fa016c3238af502e61b1a4d9cbd717d213dc64184f28f5f2b5415f82bd02161d965088cf68e77009c32980310cd6205425b80a3001a067c03c821911960514139826f81ae2b5433f8a11080216441f28c69073a09ba300ccfb004e194c05587fb0aa234bc33588150eee1fac3f880a307f61fcc225829b056a28ec34b8765061e02f45f4860105fa19fc2c884f10e7a2fcc363873b035a0b8c28a825317c51d96006819f064208644d988ca8643067c01c8272861f03d44c8876e82eb009c3298197006205d42da85c71aa2118c5ca40c7965e190c32084d509a62fa413780db018d05d60fc80270ca6065c055803108c611cc621832102ea01b4187813f042e0a5468a430f804e194c018830f004e194c0188c43126e1d92190c937172a34343cc81e900ee085a0bac0270ca634b45df8031188611cc49b80ab07f619ac53c8b2f02ea04ec09f811d07460c8402282f30eda154469788150b221ebc51d86970916175c30084f105fa2fcc3a983d705c608ec129862d14de13243bc83550866015c6a747af804e194c0188c4308e6118c15a82d914f60e0c465821504321ebc0c383db13f905d60138653006205d4187c0ef00ee0c3c1d14175804e194c3358b2f14f234b45df8031188611cc49b80ab07f60c8402282f30eda15446978815144228ec34b85d70c0213c417e8bf30ea605d41eb80d705c608ec31684cd0992050c580835494430ad414d498b91960852419c05b04a60732300cbd7138a2fa439e8dd109ed0e8e0068077033e37ca1cec0270ca619ac51d8cd702e90c3e0b0814282eb009c329866b165e00c425b8ad5166e2d3a055c98b015605d4156882482eb05d41ce425f973e3054506845705462e043f34175904a0aac5cc82ab100d02ae01386531316065c01880a30d1a02ac15082ad05522e8c50487b710c60e8c42280f7118230140d083d70ac618046798aac8157009c329898b032e00c4510825f02ea0aac12380ab118220cc17140ab900602ac2318bc08157158c1eb88030f6e063c22b8273034a1e6408f889b053a26d41188a3f013a221c31580ab028505d612f898b108a19ac53380270ca6262c0cb81750ac6097c3f28a21031e2afc15a8d1b061e069444d8760861f158c6498509061e2b1255fc0270ca6262c0cb81750ac600c41eb825f108a19ac34b85d70c5629ce11d82e282eb097c41881751067009c16c8a57157e27d20bac05f004e156c12f898b108a19ac419882d0fca2884329869714e6061c0d2819d04e2295c0e48bf30ec2094c1038b19021e20e41f186c902e605d2539c25f131621143f2827301ae03ac077876109c632ba12fca21004e194c4c5819700621a340fc85c1180a068450680d718520f5c2b18b7119e629cc281826104be0be4326897916a2110461a8d43155b2ab46f74c29941a035c61489f50fdd30a65108a0d01ae068449b8c0f01de27d43a94a21931628845cfce47134b0aac4d24a21804e194c4c58197180a068413980d715aa28843f38b81182a158c4fa884e9443009c3298af9006212dc15d867705461a6448f8b3719ae340a4c5c0270ca600c451080a3173e03845d180f71bb213242618a11080223f41f0898a973f009c32980311442028c59ec4750ffd2c2615a82e294431adc6ec439d904a0a8c404403d873a00f23c5cc490a051c2e3c58728877b1f7c38582ad05560a8c3de87c1077a1f0a442c9590f7d05be0b787d08ddf11cc6d1453b8c76314418185a709e50dee3458d330b6637ea0b7c16f06f6028c377439b944a07fc70b416f8fbe14ec0b7895d0f8505be0b787bd0fbe19ac0138653032e14ec1bd82df05561f0449b8b7707360b2416587b31196221c04e80730286299c49c47b3802a00343ca439b87361ef229dc7d1014614ec1bd86ef9c5e1f6a29dc37b056a0aec3e187df1ba629143de82ab073711cc59387c086f7009c32980310fa10de62a887be84df2cbc3948b3d1b8505be6e987de804f05bc137867b07f60de41cd890b025e)) (q (ReplayFast.packedGroup 6 0x1ec027824f049a091c1428c71190a1a0c34386330c7616a42d281ff03f60824526808302960ba4087810b1a5a0dbc39e802503c61c243b4872b061206cc2f5833f0135082616389dd0e161c7a03dc07b052218f45744121858e0484391407b80f6058611082e4814719bc228407b81462dfc0518285009e01ec56a8af913b901ee142804f058e1c8c03d877b0dcd01ee04f807a81470ad40518161029e12ec0ba41e398e226e40bb893e82eb2a944854161809e028c14281610f6227720b0c0a3179e208a0a9ca0d1229048663886830d0e29345df866d071a1b3208dc06d0459028e15a80a3010601f40a5814f01c6036c06b804f05ca2e2408784bb02361e6c52683030231046e63880d7149a1a0c4dc8bbf0d0e19b41b7873d05321c4c36381cf0236180c12a882f141a201a08dc11904b613c40df82968233046450688f912322f344cd89048233211c41d884110721ad44cd40a3850a013c0518b6f13b9028e04f8bcf00f71f8c403877d118d013e02782df00f6028c02782bb148a218a03dc04f00f60b7a063cb2f0cd6237a03dc07b0146013c4ac8a45104902ae5f484f680f7009c027865305ca08ec15a82850156028c0cb807b009e291203dc803108a226c53d8d0d00f502ae02780e105be0afc5b780a31ba6237c15e82e50222029437386fd0802046409940a3809e009c3298031014602ac063811b17aa202208dcbd517f9031e5ea80c68157009c329803101460fec0558b3d0d6e30fc0a940ab809e038416f82b50536044c099404f804e194c01880a3009e048405582a1155e031e4de885e8157048402782a90156009c329803101460fec0a9891311ae2104410888b02360ad4063829b1516067c00f812908e2227208dc04f01c22d1408882a9055a046a063c027024209cc02782a901460fec32980310156054c42082b5057e031c14d41538d6e3912063c04f025e0fec06580f5007200840898121004e194c0708b6f174602ac01884b7014626f448988d71042222c56a8dcf144e39dc5a28589018e2e3a090c04f055a237c0708ba3104a2b5409082bf057a34b43b240c799522e0c22583030d8e2ccc0634121804e02ac02782ad122e154446f80e1168a0444154811b81460b8c0e0824113f60c0c08d863b0ce619d45ed84f48237009c329855113f60c0c56a86970d3237745a9404f804e194c01880a302a6013c3ff87e70546200c35b8dfe809f009c329803108ea054c05580270ca600c40518197173e013c45387b5122e1edc43182bb0cee05840ba81871a1a048408d88251a0e232c2a88d2f024202f40fc84730526006c321826b194e15b427b86cf06061d7c2d6417582c204f41394161804e194c0a9804f173e065c01881610332118c2398d07003a079c10b814104e5058601386530156013c48b88250aa234bc0a988630cee0aec34c86970bae1edc46f8b9f032e00c422b8273030e34345f980bd03c6058417188cb04a6082446083d708c613340ba420985fa017c1a2810f08320b0c67b41e3817a218c33b87b511be194c0a1846308e6083c104801b0ada29f406a810312020f8c7108a5b09320bf45ac41759a0e18b2027c2a302a62e7c404804f033205d2027c0270ca6054c1518809009e2e7c0cb820d030e067c4b78015017a033c08d88cb0276009c3298031032e0a8c0a980ab10b619ac597884b0f0620546478d2f13660bf442783d7009e2e7c426813f0cfe15b42da84ef042a0ff40f1858314761a5c3c284cb0c5a122c5f9809f0176132453783510866215a106c15305462e041394175804e194c0a982a3191e02ac42d8d2f009e19ac40a884b0f062cbc5cf81970062213409f8d2d0cfe16d44d984ef043213c41fe8a72809f009c0a982a3191e02ac42d86530cd62cbc5cf81970062013c0cc8809109a13a4697881510961e0c4268d2d0cfe079c54a89b309e2371c0c2404f82a60a8c5c080270ca619ac055885b102a212c6478783165e2e7c0cb8031101234bc71a896f002a02f44d982f905fa213c1398187041a058c0b0804f11960c8451d86970916175c33f858907ae18ac3168561099e05d2190c0270ca634bc3358b2f05b20ff40e381cd09ae016c190420d830e009c3298031032e0a8c055885b0cd62cbc4258783102a20246478d2f017a26cc17e884f07ae0be45cf8143041e01cc106867f009e13bc1fe8a3b0d2e122c2eb84cb0c5a1584264817586aa1c1c1994153804e194c01880a302a605d43ff86b706f509be2d987f282eb054c013865308ea00c20a9c17502a6200c15587e482a705d40138653032e02ac0a9826f11be229c3da8917108a209412382e3004e091c32985510322073402d81c717f634bc15f82bd0a760c8426b8b8302e6169c32383e512cd0c8615f82bd0dc62bd4013865318ee2c74363810b09a60f9c305426f823e0aac19080d701de1d8440380270ca602ac155826f0cd61dfc2438697073a175c5f0883e890f009c329866b165e34b43d743218556009c329812300620c841e9c47315890c8609f80ab055620f4335811f023a009c329803106421d8400683d3056a0a5434b85d70c0234b433f85890b0e1394139883f030e01b470b883105920f5c243809c8c03009c329811d027e0aac08f803106421d841e9800d0592221a1e9c021001a15b415580ab004e194c018829903da) (ReplayFast.packedGroup 6 0x42c12c81370265035615a82b7009e29fc06a83fb09961ac446b87ff1042038456a8133026e2e8a265c99d0cc234cc541848081ab1984243846908fa2084330845105ca091c06a88410206009426540d58476091c4208b8f004a132c07583f50c9e03542c28a6a899721041bf8b9b0c8a2642243c6b108fa1aa454185f108a3006c388437b933a19845b2837b121110ce2f282e487a715341a8c191038d06260c481ad03a10c8600f816103b20efc19084b707f60b94241801f104a24944808661114e237c3da82b9056e0ad411d8253048e022437188450eba084c05e80eb020633dc5068283122e06a42a8810b18ee09ac5c1818b09ae15cc0bb42139a1a0094139879901ae2c0c330828318ba33fc0c08213176a341a190c2b5003e2404486899b077e35520ecc01f125105860b0832106a1018e0b388348007022438786e70ea21b2c36b8111162a0f4c25181d918b6000c031432182c20ad414d811306422c3c3f1889b143a046a20ccb0f10350ff600f83be87a71b9c3a88b1502222d1425184bd18b61b4c01484030c7a190465b43bf961e209210dc9010d6634cc34582990afe086a0b0c2b5003e0c3c0b0892510be0e760278a7f0536044c1ce83210ffd0e76331889b08fa0e7468d8710873b208453d895910810586331801f056a0efc0b088630d621aac35484af0be234cc55e4161803e0ad40b080e10cc60e7435886ab0d5234cc3458299095e17d42f8801d0b8a07ca1cec8031a3626d441282e5048e211468383a31875058633182b507f60e74027801f104a237c3da8ad516fe05844ee439d8d621aac3548d3307390efe48088570d6234cc3458a630b6635da1cec4af0be21f3c048848086f71aac3548d33095e17c46ba430f9aaa266c48088fd1a661a2c2d9821b88c235da0a5c14b029e2e22053c8c90105007e00f80a7009e28bc43240a7945e029a090c8fd161e2062053c663061e007c33d82b5009e1e0c428821b10b204841568c8f097e12ec245814f0d561abc35f861b0bae17cc12f885d10b6195426985130352089414189dd01ee029c087412185ca088409082c7829e12ea090c04f0241086e33182b5009e29fc00f867b06f60b1c10d822904420b941568c8f173e1f9c1ce885f0c22165c5ec885a873b1ad419f86a9196a01cc13085f11296171c55e437b8cc60c3c00f867b056a052c0a78b8910ae266c25486b50d5e217c2eb837b05b2323c5cf810b01ae283463f437b86a2217a163c01f10a21e0c33182b5009e29fc18789dd058e027c390872b0dea0cfc42f825906a2323c1bd8857073a130c35785d70c2a18441df80a7078a165c0888a5b01c60c221cec6630d56122c2568b89013a03dc684437b882a12a435785d70c2a029c0878d2d01fd0d465878808867f1ad435586a9095a34ea187c01f058728bc43041538a66153448a81531b52063c694401f803e236c00f82b505862d5c46642c3809e238c1d383a9045a2324330836706ca0d74043808501020eac1d284a913361abc35a88d705862edc187829b0fe2044c156832181c204ca187cd1b11360a642c18a8b11ca1c92161c24f0b3e184a116c65718ad05d622d896880ef07bc187402581de38d200fc01f004a0aac15682b5009e0a6c14c81750f76211c4028a8b03d2078468d889b023a1d9c67a809d01de01dc0cf820d124e281c11688c282eb0ad401282990536007c25b82ab055a19ec0ba87e5151607a40f086630976122c18e86ab0d7e17cc30c861f052701e43b780cf1bdd01e60cf8079043105d600f82b502ea198c027829903d20a6c08e8d1b096e19ec1498013041a1afc54286aa85272a2c44d8d1b096e19ec1fd8a7f06e611fa12dca7f041d08b60328e5e841b171c1d14175856a0a6400f866302ea05ec0bf820984e603dc0fdc0d7021505d614c8a3f150a0c7200fc02505560ab415a804f0532007c4878847100a07a468d847319e9007e15a802505320a6c15582ad05b20a1402783fb003e1fac3bb87e50ff207a40f08a7f02ea198c0fd87f702ae2cd46c18cff0fc62c6408c831d0d52271c058848b02b61ad43f980bd01962e2404e87ff070a28340a5809f0aae1fec4ee8b5b136507ee33184a913360c7435a85d70bfa1ffc3f18557175e184402f85890b2e1fbc5ff87fa803f0a6414d82ab055a346c44d811d003e20ec3d3890b151607a40f0809d0cc62f1c3cf8d7500e628340cf881b15522ebc02b805f00860c4445b401f9136346c14c829b05560ab402783fb01362a2c0f481e114fe05d433181fb003e10541f1865702ae360c10781a919fe2834285847314a22efc52d8a111a5a368c2a88b19175e071c17e81090316032420f401f94fe221c68d820d003e12a42eb831c81370a6c104841502ae026a104cd1b04120a6208cc521178902c6331831d138e25a204dc2991076198c6c1807b0135007e14c867b1a36226c1048a8b14fe231c00f8bc70f3e067c5328db10162253a00fcd1b11362a2c14c81e914fe198c106899b02321ad400f86110b2e083c50686ee841f03bc5ae401f91ca007a106c4731aed04664cd86b50232155c528411991160cec2768118841320ec41c866109521abc2c183d283f70a643bf87770f4a2a2c0f48d1b1136239402241b381de0694139409b863a130c354408391221e844b3407b8b0630e2012c16105ca))) (q (q (ReplayFast.packedGroup 6 0xff40db85fd0d5d06060278a7f0cc6097c1468b6f16c60c3c49880cd0dc60cec215847d004a06041398991030e096c5ae41818cc6035c0758b4502162c545ae80f70e520a0c2b68181176a0e0a215c663051a2ebc02f8b6316de1b8c4168831085609cc0c381c703520a0c07b8103021631dc0b581ad16ba20fc0d9832d107a3644592844b0a7510ae58c8b6f01ae03bc0758b5d02d62cc219dcb6316de1b443aa84ca861f2d8c5b78a7f0cc6206c41d8b19175e11f402d805f0dc21b443a2876b18ce175c6d583830ada17b41078d2d120a22b40c581ad052d0a3629e85570aaa152440f8811103a263c403425f8cc629fc2438821108200941168b1904be09cc0c3825b1735097e06b833b021605ac736422d8ab615142a88b5f1805054e33188ff1246208c4218153045a09cc73e818704b7040c4ff8282845b2b2410dc1990c89054e097846902a5076602782b5003e035403d816105b2198c53f848703b22164428878310be324440480cd058e277411482250c22071c0c3820304e620a43228b8083b3198c15a801f01aa01ec0b08d1b136a0764109c5731b2d076615a80d51a36013c03d82990cc6007c0b082d903b211f425d8bc90705082616389dc83f708240fd41d99136198c0ec827301ae096c085820981ee05fa0ecc663073a2d94485881b0aae226c14c818702f6071c3cf81a9004a06cc141883b147e2414357859b15da10ac0e9c4d10c9d05864ce847504361fdc150885680f701ec06a801f1252195c1f18161121a2ba44018415056a0fec331812110c60a2c1438647150a1aac35786bf0be6186c12f891f09a6245a0b0c01f082a0ad41fd816110060a840708ba310c625e408880f705320a6c17c8057166a198c141882519fe2824460864f0a42148c28d86af0d5213141ab4161896e007c494865702960f8c20a88df0f6a0b6415a804f07f6198c0b0812110c60a2c14382b70c8e20942ab8baf00be016c37086d10e8a1dac63385d70aea1abc2f6848b0a1a08b2090c66305320a6c0908157166a0a0c0e98bc4821314cc2a8825f122d01ee06a801f1202076403d880304120aa442282a110c60ad414c81e103d2038433082d9104a084c35f81090d5e17cc11acb031bdd084e4808661061e12a42ab810b01ee196c48086610d5e175c18786b50bfa274446085550c2a0cf420183e10c9e147c21d4109891612a408442098cc2007c15a823480f7076400f890101aa0a3433082d9003e0ad4412807b0c06155c35f84b709521abc2eb8baf0c2a184402f8589071223042668863056e0ae4023407b825e19844928d55121a01ec5cf82090be6186c30f85f104be084c00c83f5084f13ac3274209904a19843db86af1b56122c2588d071196084c25e8103181e0ed414181870c5606a450b407b8cc20a64090842700f628fc141817b041117d60fd8272884f226c412812f0cc21edc357848b097a0ed42fa845716ba09cc0d980350082061c48b8a570aa223040e38427146517d614c817f030610ac32744cd8c06175c14c81210b0608cc4228a3f0bfa1b640bd8bbb122d0a3615a801f1202198411ac6ab0916266c084c4bb1219035606a828d07c608d4084838f161e2ba43f1438f8cc6105415a83fb071e179435586a9091618044c685f5099a03dc5c444cd899a0a0a300c4bb121117961f186b115d21ffa0e1c6a91506070a1c7c6630d660ad465a86a9038734cc0e1868a821308d423a838f021115fe40381a110390e3e32b838f082a375420c8a1d05ca24c458788070442203450880d704e628340c3881d0a922c5c21ccc6f09750e763548d330d1611a40e1c57b0705042620a82350cae013c15a866314fe121c6ea814b113e235c172822102122e24085810f0916029435786e30bae208463b81bf0872070c26d85128213013c3318a7f090e195c17288d7113e0f8c07b828303520e74410885f1632091c5e786c9108205ac19d8273141a061c489888b039221a40848a268ae70a6468d85830a7711f41c140918d1611a45c7809110be16cc645409188d21a2c14d829914e2047404884b3147e1ab2267c583046617f2219c7b1114636346cc84ba846b10cc11a44518532193c0c182990536226c68d811d159212cc73e8ccc87070e0c2284235882a0ad41fd823501ee248c33183e3082a1ac44c686ab1b12122c20e42358cc60a0c49186b1131a1aac11a84cd837a0ff600c81810c9e11641fc428d81aa07641fe828c864320942a88916851b007c1f1828d15d2200a146c01f124a198c32b8415056a0fec0b0844502960b941468b891492043c245832300ae1aac357861b0c3a17cc1ad891f064a2302146c221025e195c00f88a711be1ed41f182b5009e03dc141882503522f3c1238b1913ba2114364816b04d6115c1398a0d030e245c434828d052d058649286630f6e10541fd833f1aaa023c35586a9196a122c2f98b8901ee0a0c0de818100323382090c0251875035615a832101aa048433186b10d561aa424585f102c212ec47b41618d6232d42388d7681ab0c8406a81608997281c25d8d2d094633dc2668b1481ab0ae415b84cb01a9083e0d08a0d181e191410744cb856a013c53f899d161e204c20c84cf09961f8a267cb0f1026198423e8469140e11442b682e504b234b449884bb19ee2d4c266c10f01c61b4a265c0e105ca) (ReplayFast.packedGroup 6 0x226c5ae401f85be00060008c870066013c495800100f60b6400f892d104e2c64041886505160a7c423880508fa195c1f188e30f72284468280d701b611a425f84bb141a296c67a8387091a246417e856d16b1020e15a88051a36209c682847d012233d203dc07b01c22844000407b8066013c49580010066013c402814b003e24b445588e30f72341423e846905ca296c25d84bf19ea088424680a9070e364a000c04f003e00cc496807b0d12013c15a8033003e24b40008083096e240c334882701a20a8407088650536270c50488c3021603dc6f7840107c226b2068c04f00660ad4481801f125a01ec25b88270cd224ac35e82d91156238c3dc880508fa11a467a809110ca0adc15c829f108e03442a88d2f1a5a04f45d780d700be016c13988c30d96061c64b86c7038e06b4490413d82162b5467b40d1900a1eec107891881231eec47187b9056a0a1414d8299113626d409e81ef03da09cc3b3809d030e06cc04f89190aa2071c25d82251b1d020e4878d0508c211c415082a919ea219453d8846800300cc02788e3056a000440280e10266044c14d8865056e0242000c07b0066020c25b86bd009e240c334801f125a1eec1fd847d104e11a467a800101ae2564423802513221d9c6df83f51d0204043278449069e0d3446585810c5500060278033056a209c068800110c9034653d8a18810701ec019804f003e24b45b38b0f104d01ee0278033003e24b41fd82b5010601ec43280d101ab0a7c150885281a3013c019801f125a03444138b0f124e171450c400185720adc019804f11c61ee4172810b0222029467b800700022cc2068c04f0066007c345892c812303840488110810700cc027801f125a11d440280e1056a020c43282a1056e0444019804f11c602460708ba3026604e4050813680f70a6c72081231a6601ec34540839a661a2c230807b94e233d203cc53d0a2500ce03d803307c6035415a809101a20584104865702962dbc5748b5712621fac03c828b050e0adc32380cd142212ec3718c6f09ba31da03cc2b502c20f8c068820915d22d5c5b7814b0c06105402782d907f61f9c14d829902ae2cd43318d83178a05fc11787e30b0a155c0f98079010508260b0841507f6200415088610536055c59a86631b062f146f7852103b32a14357416182c20a1415087f90d6637fa0b0c41507f6058422287f910b20aa40708ba3053620ec4bc811101ee2cd454582f900ae360c5e286631036332428d8a090a460d6445b41618d661a2c6998461142203843f38a710fe5034615a83fb01a212dc1c7880112460a843588e4110c1034615a8b650cc6070a048c66301aa01ec01981610122076432b80d105160a1c15b8b2d08d2195c49884151baa033423e84390ada0e0a068c3fb056a105423a821308fa11a464584bb09161abc2c080d10c9d02460ec865707c6024414582870c8e13443318415056a0fec327847d150a1abc23480d187060fe42fb85f9003203446ad409188ea105415a80910d62082442f4213936a346c10941d9882a195c6ea814b009e11d41f182d9056a225446681d904b62164145829f050e0adc3238663051a206c58c8baf00b6017c37186e10da21d143b58c670aea17b426d8c771661096e23a841504130a6c68d811d0cc6084a0ecc2b516ca198c1ce416180f611d4019890b02a6248c0b08861056e24c4066843282c30ad403d8475006610541fd829b166a198c22841538d621a2c2348cb08233185425e85d71521020e06689dc8067020c15a801f01aa01ec0b083fb0cc600cc47b87f705420aa425d88571072122c14d8a8b0d5e055c59a8cc902320a0a019c2b501aa01ec0418033009e007c0b0866303861ac453f82d907f6054c142828b053e0a8415b82b915621ddc3f887eb0ff21ffc3f18931051a12ec25f8a0709160f1c3f78b191a5a1abc37186d10d9633dc36385d70e321d54085816b0c22128c06b844b06da0f9413984810b5e21a40cf83730caa0fd408189ad0ff9054e15a80d500f6020c027801f02c2076442c87e701c212ec0858b7f02a5076615a80d500f6020c0198663036e076410480e10976042c24580f70d5e0a0c6f785210302193a104c0d516ae0ad403d81b7009e198c0e186b105b20fec3bb87e30aae033412d87e514f6269c10480798fc60ad414d8229044a18440e38589030e09cc06580f513c22c1403c425b8fc6155c3bb8b57041208a411286110406071a0ecc0330cc6013c15a801f02c20b643d288cd0ff2206c15480e10aae20ec0858b7f16322b544fa80f713ba22dc6f78225131e071c482818b16b62ccc20141b78cc6070c358837b0ffe0aa407084bb1082122c53d89a70d5e042c2fe80f7130210ec0c0c3e115d100ce15a804f0cc6070c3588a7f003e058448588ff10020a84154882310c2210c5048a8b14f6269c45f8663097612fc24583b50d5e17f41968cef16ba39f401f803306ae0d5428c851d0c9e10941414153962a34b407f8bf70945020e15a801f01aa01ec0b082d903b20a2414f8287056e0ae402782b50cc629fc243815303021e84464889111ee23f441c847d004a20641468b19019a1b8c0418273132228340c3877911f2071c05e8b2503521b142258283035a0e0c0688c4d11f5020e47e89311192198c1fd80d701d6042c58a8b5d01ee020c1418c5d0ada)) (q (ReplayFast.packedGroup 6 0x7ec0a88167011e06f405b80af013e198c0b9847b066625440c380f107f60cd409d846708f208b411a81b706ae00840cf81070a6615946c182830c06193c15a84d1051a245c41e885b10ee0a9416f428d89ee13d41c683070e2e1d1c1e584bf1036243460e883a82a3198c04b82d502a2356a11ac47908ce04ec33181fb01e2022c0468173036e2d72116c47908ce04ec0fd895101e2198c020822d02ce05cc04581b705e108b6049810105e1083e7278876841321744be885a83f7198c626846708f20e0a0ebc81d12a2061c410882f0a9231820dbc66312e2006c13b864f0b021aba0b9c4b30702109a0a9c3ab1a3e17aa09ec47d19721a2a08dc5b50025036e1f7838281ab16e4734409b887e0cc2027c3191b3d00ce5118c5a803f34646b3400388f2119c6ba400180020b8c019804f0006036c487801f01362194151892d01aa0a7c42382a1100a209c25d8d2d163211f42348cf50ada1af430188ab11c61ee412982410236035c50682731232061c2a8817314b2043c1ff830f060631ba08dc04f0006007c04d8865054624b41508805104e090412980db121e12fc23e846919ea2d840eb40db809e000c00f809b10ca0a8c49680d5000212dc06d8b668137000c000804f01362014070811b121e0b8c4138b3904822844027800311c634b41878ba28237013c001801f01362014156892d0552211c00089bd124e036e56088268137000c027809b125a036c423893708fa00943b384691c59036e0278003104e0004715409b8066013c00188ab11c61ee400f80010556211c49b809b121e036c5068919104e154469782e3167234b425d8241023616442d18b5318de0cec187810e823700045608551009e000c45587b9195a19fc5c18c190c7a31dc3a38c0081b703bc0758766813724dc62180250ecd00ce027892b0007007c001809b156200cc144801f0002036c15087ff15821f8a06dc00110be2b04404409b806611d433181530002026c5608acf1036201c14682e315c6091408d89310ef6204c06b80db01c609cc5068187103a12ec25f860d135213d42488be8823724c423e81d708d20e0a04dc033003e11d4001867b02a6000404d81b710be227c46b87ad1042046c14f822d027a035c0718273141a0b8c59c81871226090452c8e5902e612ec25f83ff021e05341c38a1483af2d5c2b68b53097506de358868b08d216cc12f829f1915046e42f829f1081000e019804f059a198c0e186b3050a000408d81b715822b3c3f180e11036204c3bd8a1102160b8c5718bf9048a000a0dbc001003e00cc166811b0cc6070c35885e5036e23f208dc2cd025e226c0eb8ac1159e046a0ebc2cd0cc6070c358882105c6091c420893708fa29ec3e7409b96ca37dc3454033803e00cc04d810910c60a844014109855a0a8c3f3409b803e00cc000809b1006038415488450cc60b344d3829b104a2b0449282e3047608d4166866310061edc2f9820f063a02c44e388c102b6227468385611ce2027204dc01f00020ab415587e50cc60b344d38a7b05362a2c3f1809b0ff20b8c56084bb04761ffc245831d0d5617cc30c82928137000400f82ad05561f943f1807b15821ffa03dc2cd1516198c35a899b0d5217cc66440338066026c43187b5114e237c00f8b9f03f204bc0a9800100f624344128ac1124a04241718b391632090409e80d701b6283448b8173021e0c3c1f186571c861b2443486e1170619e43ab8e210b5905ce06d81c1037e017c52c8173097612fc1ff8491070e2fa41e584f50e9238f436381d704d605da0b9c6e10dc61d5c362826b1706135c5d08296827b2844085800105c609045fc8acd027901ee019809b003e2e7c000882515821edc4928d55041209841ed847300f5026e00f8033173e0004151878310962144647880902e62ce442c82e315822c64696824103f6035c506885b0676043c5fc830f0dc20f8c52d874501350cee1208d2d00022b0425d81c100be296460083ff0e921d1c3a283030d8e1b845c184910b221ca2187cbf919ed07ee00f82a300020b8c1208d2d09762ce4428810b14222cdc67b417382a6007c01982a3191e214442587830cc62e7c00083fb05c608ec4048ac11672090442f86b503f6215c1f186571422035c06d8a0d10b60c3c5c184d71cc616240b9893507ae35943168a9310b90c3e32b8b190d8a1b2439886e3021e2e24524849b037e017c24583291c421a9c5148a9283f71ad4331812f09522fac42641d98d7e1aa204dc2fd180101de3b082ab0f3100ce03b86630136009449b804f059a29fc019409b8cc6007c4d1809b04e60b34444817b147e076204dc2cd003e04bc07580ef03f60c3a03bc077126e0094621809b0243198c5ae409b80a2014c6c140778cc6007c1fd84b7059a222404d8d1b00ee28fc15586af09520482187c30f08ad08ce167829904661aba187c2ab0ec1097e5c78ad10b6621020a9c25f003e0004411815310020aa442182891289054e411825f0002054c4a2428b89621aba144c6b112f5097e494801f04b70a8c43082ab055a200436d8e3b059a226a117c67113b1084e2cb8686841f282441242098cc6235419f41618a9a18445c185df02c105fe06b89f682c31b1c49f84910d95052e51485130aee05da068c5f10705024602f8d0a810716fc2b1862680f7118c52f8b948067) (ReplayFast.packedGroup 6 0x19c4336866f109232b469683ff01ae038c0f188770aa225020bbc87f020221c443688670b1205dc41585a50b2a167c2d4887710f608744358563031e096c341806303661e3c075820710e6296c17c8c591ac1096e33e866f0d8629343938aa3005e0c2210ec87f02ee20ac2d288770b52165408088710f8a34b412d839d0326291434188810ce221240f1c2cd1136377a0c9c2010406295a0bbc87f020221c43c3886d10ce05dc2ad819310ee1f1449d8d2f0cfa34b413a4193820221c40d08c0f0f8a09cc02f825b01ae03bc08684010f1e2fe40b58b3282ef0404438887f02ee165c1c7887682ef21ac2c4887f10f6078c2c881930b4605da0c9c551020221c40c983050f8a038c4fd417790f621ac0fc8589020221c443f812f0f0e21b443387c502ee078e43b81a10ac609cc607818f19a105de2a88d2d136613bc27883d302ee12fc1e58af30e8a2db4370417787a634b41fe821d043e12fc1e587490e8e1b1c38a817704d60ac40f143fd87a634b40e381ab0d8e2da21e9c05b097e02a40e6439d8f0e21b443380d701d603bc58a878f02d624fa1c7c1a104e6303c06b8caf09c6334213ac81505fa26ca080c87f096e1e1c3c4886701e21f1421583d3105634e41ce8273030e06840cf88770f1e154401d810111021aec53c85890b2e16442d1887b119609d44358e1500be295c22381c90cd2040c6df81a9043e0c8c1418a31056a2b5c51d427590f611e42338acb07fa0e3c17c8275080f256c43943fd8ac217bc31443d390fe0f4c1fe887f08f2119c56584e1080e29e421344078b12167c4d8856310f50f4e435887f03f2101c2ad87c501e20f4c2198273030e295c100803b148a2202219c0f110fe09cc0ce81a50f1e00ec44081691ac2018a215c653084f00ec44043d383f221dc05a83d2880f0fc40788ddf10fe0ff60fc8877016a15441e9c5a518c10e761f88d39004a1e3a1c7cd59041d0dee32f8c4c86b300440ce8ba8861b0c541868d6e869f20f44be883e867f2a6440e854911150cee145882a861f202c43c81c510ed0bfe0da83070e5a1c2214bc5df035e145a149c2fd10d50a362f98578851716ec2e74275887e09a6138841284b7038c17f42358a8e3442118c7e90b6639e2116c0cb053508562cf82af0d0d082633688a883f7038455141f58e561d220f9c665188107662328db883af176468e41bd8a9234d20dbc1ef053105e647a80010fc105ce32f8a4e82c713840fa81f304620a6a0aac0cb19f5054612583d2825b03b41394107855a2914172822116de2fc425d84bf16ae053c05489dc81a319ac1568bcf18e2333c34040b590ee20ac0c8880a815f06940ce82f4812f1544047c1910b4a2792046c24715cd018e5cf887f10560a94424403b88f2119c237847b0cc603c44a8818700760fb456c8063001e005410381010036040c626889712e2193c0d3813f09a215f42c08585042a08ec46586bf0a6a1aa415a81d705f2023443e892904b60b7a046c08d10fe21dc43c887b0b2e273a046c2dd09ee0824151891680c7198c23c895100760fb456c846708f60e0c32788970b0a018c444808e807725440788663011a024c16a809702aa056c0ae814312e20a0c01d8178811b119c23784b301e2254423c86630706025c15a82cd011a349c0d9819d112e0fc46ef8e190ec21cfc4b7408d8cc6119c23784b3012e09d416682b508f20e0c4a8847b015e023469c817b02fa2b640b1840b080e02d42f885f70a6a05ca05bc73f0f7d02d62c386a704d2188c310852906660d4c0fd408d88f6023404740af8cc611e4233838308de11ec1f881b70c9e1afc2c086a6811f1e643c78a2f12dd0236078895108f2119c237847b0cc6003c0cf80130076018c046808f0966025c15a82cd020d025e233846f01a1023e331809705aa26d40a8814313da056c0de8282811b119c237866301e2193c04785810b0a050c444812d1bca056c357406388f2119c00989510076003400780f108de198c1f6864f0b021614444808d11aa0a2c031408d92a2010407883ed082610fc007808d01e2254423c846708de11ec33180130076313432785670afa16042c28889106a02d405b80af0c5607620ebc2d50cc603c4007801500320fc446a841308f611bc233847900363134327857d0b0a08b411a810312e204fc4a881a7042a08ec130853503ae24344608a071249075e4a88187051a0b3415a81d704b60b820ebc951030e0b740eb82a3039a213c02f87c2851b21ac40587c515a621ea11ac46f088d08b607883f108f2119c00d86630c9e1604237847b082610fc25986a70d7e06de23c84670036198c1f8864f0b0a15f400c8015001e03c44a881b7034e04fc4c540d18d5e1aac23d847901a21afa0b3c9d7033a0694179416390fa24544308843125219c44c240af85aa0b4c16682b5015e058c443847b0f0a1edc4ae8788815f02bc69c822d04ee0b54078866302ce022c09d897116b902be1168275059a0ad433181a7015e05f423d846708f2007432783ed065e36440fd422d859a0ad40cf847b020f041c43f882b109221dc15285a5127906f6331827517ba06f20a8c3ef07e2198c04982d502aa054417a86af08f236920fdc8bb02e7041c43f880b10f220ac4d58876820f2e7c16f40af90fa208c45f87dd0e022452047c0f112a2023c2238e14811f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc2328da10d151da61508afd161e2d9a391c753121a00c441d87230eb636543b2c4650e151d6e018883b13221c32391c7d5121a1d4c3918335006220ec40d80ed14d204b41f887f9030e2dd43b28c2f1b0a0fec2b68a7b056a09e4560865f1c3e273c1c683070eb616b23b2c4131b0a0be453d82791c3d1c8e40d85570e46242224fc5bd0b5d00c60188765093e1fe23b2c03b0ea71f5400088e88063206c486890f0ca600c4474847b1bda1fe239dc4870d4d1cb621f852a8e47206c2a28aa906261612390c4e70e3f146432745798cc615e238ac6cf05351c4e44484cf17891c4635480b90d7d043607d810c8e1f07240fe81ca8e1700640f289371c7d02be28c8282801b0034057430d801a0c32380c00d16f10eb600683ac8ddf003473046e7801a37d236dc00d1b751b3e006880e85e3003417842f7801a0bda1bec00d06f90dfe006837e85eb003417a4373801a0dca35fc00d11a919f600688d2860b003446542e7801a231a04ec00d0139012602489cc824310fc21841138f2a01163c88121001a0114000878d05ea0bdc1bf8d8512b629043bc407782262882022c00d0f321afc3bc80010f1a0bd4392804505ce0bc433e879f020e1dbc0788413087e291453c8e57097612fc3a982ab00ee123c1c483c312a228340c3806d0eda295c10483048d7f00043c68a45055a1dbc237895b0f3d048600681210ecd1af612586108cfb003417982f5087a32743b384b706fe11bc3b78d851ba61e62285c653004d026e285809a899f142c603428d8a16133a03dc28d00f507ce0f9807a86f70dec03d430f8a160c3a0b3c16700f5083e285820e869f142c1a7417382e601ea33cc9d300f50eb61d6807a8ccf28d403d46659b9601ea32fcdc900f5196e2858dee8c87263c03d46239b8a01ea310cdc100f5187e626807a8c3b2e3403d461b914a01ea309cd9100f5182e6a9807a8c13343c03d460790de01ea2e8c5d100f518064d6807a8bfb2aec03d45fb980a01ea2fbcaa100f517ce4c9807a8bdf317403d45e5992e01ea2e7cc9500f516be505807a8b2b263403d4585993201ea2bbca3700f515ce57b807a8ad3304403d4567961a01ea2b2cbbb00f515865f0807a8abf2c1c03d455d955601ea29ac50b117514c64eb807a8a5b279c03d452b931201ea0ddc1bb00f51496292807a837306e403d432d865a01ea294c5fb00f5149e2fb807a8a4717bc03d451f8a3e01ea273c4e700f5148632f807a8a3b199403d451b8a16159a28cc66700f513ae2af807a89cb158403d44df8a1617f226ec53100f51336295807a899714a403d44c58a5a01ea24dc52700f5121e2f9807a88af148c03d44518a3201ea21cc52100f510ce28d807a884f142c4a343338a1613aa198c4e500f50b5e26f807a814b142c19940958a161592049c50b0661022e2ae807a80ab142c2b440538b62189a028c1c7014a072200bc1a109c236d200ac5490c29003604a805500a2198c04987bb002e0054006878f057619a43d1808b15de1e9c3d98001140a10cc4b940518f12015414280950126022c0298017001a014400a87b3000225cc14182b505ae00ec502876e80ab0254049808b0f0a109c02a442b800205ba02ac42b00a2014c6c18017002a00343c780950126022c02a87b3000225cc4b083ed087a10ec22984b4885701440298017002a0034141878f056a0254049808b08721edc3d9800112e611443b789df08ca11dc1c18cfb0855114621c87b7011602540498017002a00343c787b3000211ec4b9443980a2014c6c187bb002e005400682830f1e19ac3d182b5012a024c04587b3000225cc4ca87a71c9610ce237876e884f09e4213442b9ca21e02213c093011602543c284270eea0254049808b002e003400a878f000225cc2378093002a277c14d44278cd21e8c00b800d002a1e7c02880530126022c04a87851b06256c3dd41f7803a07da1fec6070bd90e7635486ab073a28fc14c439d803205d414d41c38ce2070a1c7c59719590c26232825e860b09044b342758ac626c212dc66f0cfd087612589f083c700d405d41c3854a22c20bbc2a7148901ee43c87d902ee241c40f800111da11bc236807b0ff905de43c891d096e070c329803111da1f640bb891f020e07743fe885d01e2254440f81e304b6087413a41e3840e38c20bbc87903861a3425b891d0ca600c4476817701da38c404dcdbf01363a020bbc879038612dc48e8653006223b40bb847b0ff905de48e81c30ca621e425b881f006223b40978ded15fa20fc42e817704e603cc2328e670ee1070e43c892103c60c1449087d9000223b4331881f0d1634cc0e18465056a35b456085b312350c1643c891f0fb20004476810700761ff213ac2ab107d078e43c81e311da00ec3fe8275123e041c3ec427590f2078c476881f04ea00ec3fe86630d62246c553883f161e06840bb82a107e221743278c07111109d601d87fd0cc61eac3ec8107123e1ac448d8b0f05520a84139883f10ba36ec0f28888820f041c72541e383c621e212dc177107e025c719891080f701ec48f421d82ee09ca0f1c0010fb105de0cf81990ee104064708baa80f70ab4587807b120e0b7c08387d880f7246c6f6883f055a1a0c5228671124201ec42e40c9883a106c07d80c881c705dc43f810110e21e1c43688670f8a29e4440867f0c7a) (ReplayFast.packedGroup 6 0x19541cb43a78ab211ac1b3836506ba021c042808111b60e9c32886530cae238c0538beb090e367428b43a78ab21aec235836706ca0d74043808501020dec053851d08be145c5f5870286f71aec1d483a70836031c1f0837b11c51c0e06388e28ab3235c2ac870281eb13ac07a45598ab223442a488da8ab3156429e88da8ab314cc07a88af0ab2204a07ac44301e90dee235845f06f6145a392c32d02410eae1d5886c8e1b14f438143d98cba0ea41d383d8883312a405343a5874e0e9420c43f787ee1c7a381c86d16c6095440946bb90da0eac5ab846c81eb03d4589414b800e052a058c2cd01611ade0258702809f0dd402746b585422d0a1e7c65d01310a5e2a0829681070f3c04141978a16065a25bc46d1a6d12d625b86ba889312dc2244445896e1112242c4b70909120625b848088ff12dc23f4447896e111a1efc4b707bd059625b8164896712dc25a44a5896e12ca241c4b70905000e252800288c7118c001446188c2000a22fc45f000510f621e80028883110400144c7898e000a1edc3db00050f5e1eb80028983130400144ab8956000a256c4ad0005129e2538002895312a400144c38986000a235c46b000511ce239800288e311c400146b38d6a000a237c46f000511d623a800289931324001446d88da000a350c6b700051a4e35980028887110c001461b8a4627522b3c5b7136115762e485668a2f007400d80130e49109e28e832d09890eae1d587cc8833156c02f834687b3106c3208396875700044624397874e0eac288434b998a23ba108c5bb0c3502a625f84bb015231ba0e9cd330b7635ea056cb7f197d00c634984ba800700c433d85170d76109c10883970ed2264400183f10e19000e20c89090ed20d2c1828145047621d405684e50a42121c0e9890b155200c44828397103608241ec8187038e157c1bd85a300061fe41568c71179e0b741128bd087b30844139434b8832242443a80ad09ca121c01883970ed20d2c31585890b6a000c3fc834d855a1a1a1a5c2110832242405684e50a42121c1cb83d9079e0d2c2ae8d7508a61afc357434b869a0d2a28bc0310a2e243c3bc8a448a2f21d401880ad083224241cb852100f600ec42c84fd8212260a1a5c34b0825109e4858875116e074c55487d51036017c10880ad072e1da44c88273030e067c28c877903921e7c0d483f1063e111c0818d5f050508461088859015a0e5c3b48d9509ce06640f2875a8423035c056841912120e5c40d8d950faa084448784870ac227d445b42118062077443a41d3815a106448485fb0ed102b61cb80ad0ff203c413983970ed202b43fc8d390062067c3cf8a6910b219c434182a310e902b60188753015a23dc018881b072e233444a821103a613f43ea8875179e30bc21380d71b2a042c0b586c8884f1da40fc8b7504e50846018812f072e1da433d84ed042206640cf879f07e225945228427178a243a108c21104e513f6485881b0a8a19540d78c9b0a2608a416e887483a718ec34140ad89fa06a40e988b710360e5c04987d500be02b433483ed006219ec08780f708760a0c35086ba89fb074c45b881b0faa017c20a88cd046a21d43bc8bcf04820b7c0878111184a02fc67b41d38f0a1dd2056c81b0eea02b43c288b700be1f52056c81b0eea00c405681ad035e0e5c3b48d270ff221d41568bcf0faa043c0888c2f05be02fc61288ac815b1e2447b866910361e2447b839709fa10fc45b87d500be1dd448585450caa07240c3823504761da420c89090b82074c28985d70c5a02b410c41d38f1223dc1cb83ed03a513f640d87750f12242c2a2851706460e5c47b83ed0ed2106448485c10f0222dc3ea805f046a072411d81870f220be41a483b50c6213f4520479187da2a7457547818ac62c4a28bc775121619543b4841912120e5c28b8781116d145e40d87d500be1da420c89090eea170428b8235068e175c11d8d728f13242c3ba8415103615143c288b7064a0e5c3b484191212170446687a50faa111c02f8347068a0e1c17c8789030e141c6408c268f130ed402f83250a8a295c0e4823b043e02a431683cd0bae03f46274785872e1da420c89090f03158c1898c1a8eeb24143ba821190ea206c01883970ed203c46ca87f9055a0b9416f8241056a084454588588eeb1dd4482477990ea0e5c3b48031055a0a8c3fc877910b11dd60188875072e1da43c0890f0f0a0ab415182730ff221640cf87748f0b29140184781903600c41cb87690cc600ec3fc82ad05ca0b7c12082b5042221643be865b15160a6c067879e842300c440d82ad195631c45e78671168608443404419883221d23bec0f31c691066018877d10b20a8c20c477d80620e5c40d8769119e1fe43bcc775033e25423a9c2ad10e90f760d6873117590e5e3a988e8815b02b41cb83dc8eeb1da449b8a690f3d1dc62b1897e83eb0e1c18381f507911d4e3a987d48ed3206c41d803104c621d23adc1b903091d4e00088748e4707bc1bf465f89c60bda0b9c08b05ae05ca204c2d70c9d0eb61f8800d081103d60b380ed075900c6485803110e9026e32280f48063206c39188b70faa017c64087d5000223a440d8723116e2434018883b04e61d6c0c381a1033e0fc418f844714ae350433482890136197a391c72310b21d4c018876910351db628c81d28ed3243423d87f90ed2)) (q (ReplayFast.packedGroup 6 0x38fa34ec32509a60bf41b18a49143e1444512869d0686053411389c50c0a054a407c54f05fa305a3fcc2ad05560a8c3fa883719fa215235fc6a907b61afa3ecc543188d1f262f88beb095a18b21a5c3d706a901d63ec807510e223bc1a58837102e098c4798d330d1616dc3e48aa708d21fd20b4c59f055e05a23ecc34b0ff21f623fec959102d1fe64388075106e098c40b47f1894e1cea3eccc3f11e50d2e03a883711d623c41a588710556025c40b47d58556261c475434b902e0d2c4384723810212fa1a5c8f3069601d441b82470e460b923e6c5a51a791c8e15487228e7f30dc0e64579854a24f20cac195060213da1a5c8f10e7e215447788eb0a9201d441b859b10e20d2c40b86110bae15e447a813d00620b8a39fc8ef11d6152403a88370b36205c0c8824b10e2273c4f7851911ea1cfc30882b50bae1aa209ec5490b36064412581cd09f6185c6468029067a07d203ac07511e604f43c0c5890d1501d603a88708acb06842b2476d8ce20a4203ac075145e215222ac4a9086104f609e845511e504f6345845511e604f43fa85c511de01d442a881710e21a7e1508b0e8a1713d44e7876c88ab01d442a8671181621c2122c51d065a115203ac87100ea23d43ce888d0a161a7c47987cd12f6112c531846111de0ad4171824518651a7e03a88f50f3a22343ea88eb02de1f6434f87f50d46205a34fc66b0f3a223465e867f0412168c40b8781097609cc0c3869f07a60b8c1208ad68fb301d447a8d4b0fab33f46e987f48f670a743d8c4cf0c9d1a8e0688e4a8d3f0ad453d879d111a067c0d081990f1a23ac06887b10fea32f4103895b11cd0d9e15682e480eb01d41668bb280eb01d424583670d3e288443888f50a1628ea34fc4530f9918b6182862c86cf01d40ad845b09661f343d9848b10e223d447888eb0ca605bc3ce888d102e28ec06887810fe901d62bc86a500e9034e2cb867f0c762bfa03ac29b15161a7c3518075033e1e3406980cf0fb101d614d845b053207a43e4815b03c2027403a8a8b06ce04ac3c68bf50faa0e6453a43678536116c0ad829903d21f240f0809d00ea0d9c47787cd10e2047c1d1c7f5055a2c3c40b436787460d9a3ecc65b1b0610e432747d591360e7c3c6819f04311f36479868b1a6616ec3e447b399fa283406581748b6723bc4df868b1a6616cc3d940bb81761eee1da84b88f6f16944e747239c4a1fd22e3c7230f910e8e2e385b50f91083633084a90d55046e106811b07451ec643882bb10aa0ad43ce888d01a21fd468d84730f9103461568cab01a11e0623984630f01186e2308471072d120643885330a8a155c2ad8d4b11de22cc16b848909020f5c30d87b111e5186e350861b0f6711843e444818a8a352c16b855b1166155c47784890a6621c43d988f30b7a379c2f98643106e063c380822316222152111c88f044612023d9cd4b0a8a21c43d8ca45055617ec41b435989c60d623d7c45b09651eae3cf88f48f4f324c6bf412188d6117c67a400387da1474196812109ca000a3d2c11501b204ca3d1c3890b591e863cf847b11e91e7e000888080a7148c029473b8a421cea392c51d07da1c923cdc3070f231cac22c478592fa1482011c023071601ba111c7c90366088c139819d0f1a283441b878510e11e262cf8a788f0b226c15a8e2b102d088e1118bf48f031f2449b8e2d0fda33ec022813f033e085c3c0858914f223d23c0c7ed111102060408af281a30204068414b8102052a0b0c08102c11de604089b2882f020420b4775810224fa1e6c081079902ae04080aa826f020409b4769810231a23a9c08119ed1d0e0408c508e7b02045f441db8102076a162c08105891ca60408a128e1b020467447038102314a375c08118591b2604086c88dc7020437546e181022bd2369c08112cd16ae04085aa8da302045dc436f81020dba361c0810d851b3604086cc8d97020439446bb81021d0a2acc0810da1145e04086e281130204044445d81021b8222cc0810e79106604086ca87b302044ee43ab81021b4a1d4c3251bb50e9e013887c874b092c569439795960dee00d801d0026044a0efc365028203ac077878f0332035c0ef8645195a21fa10dc4590c9d07de22e864e83bf202c0ef84690435077e07580ef0f1e06642c4880b1ac621f449b81df03ce07dc23e80e308e50d9e1828218843721f4071846282830d9407580ef00021e540cc81410c8a1f7a0a0c1410b12000407780eb0f2a24dc51587c28283000407780eb0f2a086c3ef8001028208ec07780eb0f2a24dc3e182a305c9050600080ef01d61e540cc814104310d963e0800110550d7625180c781021d3c3a687330e520c9c0eb4087865a11041a9408181020eaa042c51d065a179422a830c81032d5c040808511c61acc2ac40858d760ea446d40818102236a001c3d70886000c19685e5061a0d4a040c3a70102021c254808511c5021e46483a70102021c468839706f5021e06388d711b6021c457870d01e9031e1d380c7115e021c46d40c78626158c39c845308d6145a043c813074a1f32042c6bb018d02061b3836506ba021c04280810ca6195c20c88e2874f0e9c457855911b611ac38188e308be145c5f585210cc2150c1ec88c8874f0e9c2ac846b0626158c39c845f0a2d1c0e35d83a98ca6031a1d3c8db11a20e9c1cbc53709a6) (ReplayFast.packedGroup 6 0xb92281c4d3009a2b74288822715ae17ac0a9876309221b2a1d6c521090e1c421bfc64d0c960fb41f883ef001a140c283831906260c6c1bf832f00aa06e41d68a8e8813139c0dc85190ac220fa128c2511391036e28c80db08110bfe1dd82fe894b1684307445b8cd235aa18ac31501e6104a0adc45b02b61292233c1c7060e061c36a82730d96035c58a4259813e09641e3867d023110a62458364860f38dc6654029860e00bc0148110884f2f3c3438cab18e220ea1d6c58309b90d9629386ae8697056c3d74345841219fc2d186ba8613003413942d989e62fb426985ec84ff19b43378458836319041f385d30ef105d62ad8b7281a30fb421f87608163144428a8227036101ee403807b10621f040588845105605d43468365106e0d2c13f82b5106e210c13f882d0efe0c2406887e512a2061c52b82d914890c2641e8dd30fca254444d846684ff392c3f2842912a105d642387c110560d9441b803b0fca198c03d8831108602c442288070ab6017c72589f5021e0ad406b80f704e60a0c0c38ada816301ec4188365106e20ac42181750c960fbc1f6832f100e156c3e0805f016209fc0c38237039221040d485fd084d09fe3e0880702fb250c4fa40b186ca20dc0ba83ed1072192c1f0882b00f620c4058817d107a210c1928543105a201c3e08a1f00be06a40d781ad083e0d1407b830105061b2415a8b3882fb0d9441b817507de0fc4006884d136d05d64158365106e01ec184884702fa19a40ba417d8f820d9441b864f105601ec184884710621e141d6817d08f6138c44b87e515fa20a413f8467111e109e23b8ac482fb109c0be8272884f133c4158365106e0ccc1c0847b0fca2bf44148e3f129209ca184c8310f820c241d6c0d713ea201a184c273100e061c11b8308873b09043a940b19086195432b883907da1e1203dc365106e01ec05886630cd2211c0bac83912b611b2058c82b06ca20dc03d880702ea02c40bd817d00320e7401d830911122ac4587439d9056211c23d87e50d1e2bf441440b190560d9441b807b02ea09c40c388070162211c236839d08ca210433d8477158a15b4213883d0ac6225c1d686ee884f210c4168551194a256c25f8e3d10720fb4285439d970a180c41582e5168e0b8c23d868b1a660ad42328ab114e22b12058c80700761f941848b0f15822abc15a8889073a0a6c51f89c7063a02c4349815b094a033c21f88590ad10c26184884082eb0d9441b817504fe0d9441b882b00f605d4213843f1072110c331895b108d109e429812f084e11b423284bb091617d4423895b15fa20e441486690e0e228421a8277053517d6331827e884f192c13fc6db04e505d64158365106e01ec429880704fe0fb4334843f0bea21042138175108e0c2635883090d15109e0dc84e709ca109a0bac66907da00640978afd1052193c27184cf053a0a640ba8277086917d65878ac1155e0ad4333864f0532138c267427f82d60d9441b883904fe17d4333840d04e517d61b2883710a6201c3e08c2f06ca20dc41588530bea211c40387c1105a04bc13980d702162b5407b86c90482216455882e490b30b3432d45f5900e210c2a287c1105620b46ab86a3185e1b242fa485392a21f92428c49308d91a8e2f381af057a335c6fc869a84ff05ac4158365106e201c3e0882d0a32198c13f827904fa211c44981cf12a209cc3f280d715aa08ac61786c9021508ae2f381af04820af41154467833a304a1a7c5190c3d01ee415884506ca20dc3e0834f0fca0ab403d8983105101ee08382ad00f6201a1a7c365106e00ec4a88847030e11bc1a7895b10710d3e42180f107da10fc23384130dde0be41a7434b908a211c41581dd105101ee03d883907da19a41a5845f112e11ac562434b907a041c416877f0426392c42082b50d46211c359820c80f70a1442181070886201c416877f082a0b94587824104a621041eb8e4b10a220f4351884707b2198c3598c2500f6015c0e080a506960d6a428c3d7088603d40528e028f0b146423b84650c3e2b12233c51d087e119c3b0c32d0a5621444a9442981e2119c3c2885910a606740d2876107e2047c4b8846f08f2111c5628429112d214e42c87851062119c0c3883d10a60fb421e803b108e217428e861f08f22b1242ec8430ca620b43bf89cf08f621143358a3b0d2e16442f38ae5097d216642c80f108ce06740d2876107e2047c209897104fe366a42cc78501e238541f6885390a621ba3c2c0f1030e210c42c885d0dde31cc41e82f9069e1e1428e8853108d217642c885d0cc6211a42ec43f10a7214c41c485990b2110c21f883912b621ba42cc85901e2061c377885d10df00ec423486d85f225f242ec84310a620e44b1834e90b3119c01d884710a620e421f83ed065a14ac4a9815d096611ba429c47b08de34fc422485182ba12ca426c5b71ca5108e198858687f317242db801a84371c7c10d842307f120fe19784dc9077168c369434b89da25f404a82f9069520d621588e68a73134c29c8ce68d230df41b9848488ab10f41f6866108a90bd61f882f48aeb0b3468d450d87ae189a194c50d0652308439886730d95143634886470a1a15d2071c0e30fd115d62ba83290e661162286c4930c82106c31d850d1841207e366875083a7074c345481b9afa005c2088a0c8f431e843f0481383de))) (q (q (ReplayFast.packedGroup 6 0xa04357400f8caa195c3e9800f0e4a026c00880e70fa206a43df80430c6e1f1412a81c7030e283c139400f8caa026c00880e70376003c32886530fc2195c3e9848b095212c404e81f3043608ca144c1a509d627aa119c09b0022003c119803f0e0209ca119c09b00ca195432b87d3065a1eec1aa414587a20d5a04dc6550cae1f4c328809b0fae14b416b81b90465026e32b87d3028a110432a832d013612145428cee8137195c3e98651013608ce6bc87948137195c3e986510caa1efc1968043003206e43e284dd04aa175c04d41458ca2195432b87d30f7e0cb402185690f2a121430481b909ba1f1427585d704aa1f5c04dc6d900f618443ca8199090a165c3ef899103e6026a073c14501ce1e520a2c6550ca61f8432b87d30f8a040c6c180af0f860ad414440e78ca61f8432b87d30ca2039c0a286af037b122c25d84a8828b1f140de87be81cf039c32a86530fc2195c3e987bf0f8a0cb430984510a5205140dec2b5158105163288283186a01945da8da707a20c441aa84250c9d039e32886550ca61f8432b87d30f7e1f1412a852d0fae0cb402184c5099a19342eb8529028a1e5407381bd050630d40328655065a18541da820506ad06f635282770c0105160818cef0d4a02ba073c795033e36f403d83b50b362aca021c0430e361f6a021c6570fa61954021832d0f96156c3df40438ca61f8432a857706f21f5a003c7bd0c521f8414487c3000e0c2c3ed8acf00f611f42ba82cd14f6369a003c7bd0c521f84003803b0fa1001e3ef82e30f7a18ec3b984a100f628343eb802d1caa12fc25d800707ca0ffc12d849105fa165c1e587450c7e1172003c6290f7a0a243e1863b094201ec50687d7005a39543f0863f000d00b61818a4b1029001e25d848b097e28343eb82090f7a24dc3b987c701521b4c3e981450cc208cc04e800713f20e3c04040078f7a01cc3e386bb0de21dcc01680e7017a001c3ca85d3033e0be417e804300ca1f2a016c02d005e39640de80808c7f09043df463b81ae03c43e881410c761f7c1558aa28c7703c43e881410c521f841858acf0fb50c2e3588d191cd50a2631487e105be0b8c151829f0fbe01ec144830b0fb518a631d862917aa1f0a314c63b1abe05bc31f807b0c521f7c14c81e903b1192e6f687be8c7f221431dc6290fbe05bc31d82a90c7d18ee31487df02de18ec3e182a10c7f11ec3de463b80f618a43ef816f0eca05bc03d877d0dfe1e5431487df00f6183c013816f0d1a1f1c1f88a0d025a1f5c3df81870aa2142c65285890d1607645a384bf0ada180c71e462982de291415582a3055a01ec3e187bd126e1df453487948c1f18a430787df02de0ab423787bc8c53183c52287de8c1f11b40b745c185ae1c7a226c3ef0e3d109e0c8897c802f005c03d430b84aa1efa09cc669066d04ce15687730f8e392c1728241058e109a050c5c100f5008e0888139026612ec25f80a100460e2c226830a8a8309e454545118caa286a26cc5410bba0f041e383bb01621364708869b0d2a06bc31d863d0ce61d0c28886cb0a1e30f226cc5410bba0f041e383bb0926125c37184d915ae30ac14b4343868e32241a145fd88d6006a2b2c56500f5066e0cd807a8beb0074009801b05e5158600087d68aa7253403d448589ce0bda1bec7d30002239a10bc77d025a1a440f2852f090a0e7c1d0821686e70dcc1be847e8a2b167c30841d589b20752287c4951c110ca62498c2101621a6c31f863d0652106a281cb15103e2d2a20fc0ff00921bdc26d81ad0e6a2eb21f5c4db035a328a0d8c55305fa34bc0d883fe878b175c622439b99561b4a1b6c5f10d7e16d43e4433d80de0c2e36f86ba810f0f5c272808685c30ba43c8830a82a7134c170815312b2287c2a782e5049a0cf40c681ff1bd60faa19ec6550a9e0b9411d82e112b2134c192851100ba13b44e787b70b120cf41b686a110490cf61708959067a20821b6c5d7066a146c314433d89a6054c50f854f049e166c4e78deb0c2e06341e283ea85c30b841cd82e485c3256440c805d066a024c17086610952205c19bc43d12a50b8602e8817104e261c100c46d104907f63e8843d0fa506562c985a70d95054e2a7819480bb19542a7805d047e134c2b082e280bb19542a784d30a2a01742888337097d02c62478c4a80bb145417d82e90a9e19542a580b103222fec12381c71a16143c02e833d0a0612f2058c0b10a96054c17181fd05bd054e32a854f19da0db4269804d16da00c40a940b18a9619542a7851505d20bec269804d016207f410086cb0ec617ac2fa82e28403080432a854f016207f426985e3009a33b425d82e3029e15644d040b18a9619542a7851505d20bec269804d05c2164c2a586550a9e134c026851505d20bec1708201139e0634058841f097502c6676804d0bc6156420c87550e0a128c25c83370161107e0a782de85c31b2c1708763049a17ac72b86d2840319542a78a1f09a60c942888227147a145417d82e90a9608045fd86550a9e152c269851505d20bec1928511147a287c11382010b26273c0c6830119da0faa100c6cb0ec617ac0188ce483fb08040fe89ce87d719541928511044e013405886b70e120fac044841f029a0262170c6cb0ec617ac17085f599da1da22e9c3ff07ce0f943ba4561845239ea28ac4d30a9e13cc27b820303fe) (ReplayFast.packedGroup 6 0xe74087460787da27d4521843f118517ee41385fb0c0e24b22fdc8270f4222046f6880481f703ec06c810a8243209c2fd892d0242181e13188808bf711b43d541218f560484236892c824322042fd8805055a0b943d5882704820ab45e78e4b0f7204844c183d882430ad45a18865051604822fdc46f0f55105e2ac84168bd71f7c00088f28a8f151c62345878f96000445941e789d2079c2c345d188c22b2a11cc455051604fc08e82e7047117365fc841e87cf0f9c06e84008b97004410685068ac3158447544d7962e13ec27b859909ae174a2e2c19f04e5170e0cf819905e916ee26684b105e916d613d85b504e516e6138819f03320bd470a45b5833e0bd22b0c56110ed160e2358aca8ae712642b941df97e2077c3f441418546337203dc14100f502de05b807a8a83150403d4217842e01ea2b5ccfd00f5088e316807a83f307e41114529997a01ea08dc11b00f514966d7807a83a7074c03d451f903601ea108c21100f513363be807a89631c2c03d44af8ba201ea250c5fb00f51246321807a88cf181c03d415582aa01ea0b1c1f902c506f60de807a80c707e403140b583f202d222bca6900f5035606a807a88ab33ec03d44519a4e01ea012c02500f5113e227807a8893191403d44378dce01ea219cd6900f510c649b807a885f283403d442d9a0e01ea212cd3900f50f46545807a878b27cc03d43ad91ba01ea1c9c1f9111d0de660a807a86db306c03d435783f22e12188c7ed00f50c2e540807a860b07e455842e7860a01ea145ca7b00f50a064d3807a84f7264403d426585ce01ea039c07300f501c6038807a84c3098403d41e983d201ea0f3c1e700f509762dd807a84b316e403d41e583ca01ea0d3c1f9034d07c60fc81f08493173403d4219843201ea11cc93900f508ce2da807a8437171403d420d8b9601ea0ccc19900f5067e0cf807a83ff0824016893b179e31c439140978556025a0fec7db11de000443d41ed80b609220e5c05f02ea072c38781ff0d0107864cb807a83b308e426f41bd89d22a1a0ddc3930be506de4ba807a80ff078403d407d80fe01f4251874f0ea21ccc3a083270bd614420d1c65318d5068634989bf0bba23d20a0c68b08c20a2a093c4ed10d621fc43d899f04e90406080807a823334cc3458a6314e2368a044c08904b902ee2ac874a800f001c3ee40358c521f12003c0070f89003e2cd8ab6800f1efc09387db04aa001c5858043000e1efc09387db04aa1c6c31487e10ee61f1c3e182cd1bda01ec53d89a71262096408c83c10f9607643e884bb09160c742eb84df0c22190c3eb858b1582053c233822507b1001e3df81270c521f8402187bd000e0ad400787c3111226d414d814104ca39ac44d8043036e160c0f6879516ee1abc04e813b027e09cc24580350175050623e8b26801f010c3de800f0c521f8401d87d1000e0ad43df81270fb6095438d87730f8e0adc0d0807b02820094506827313221f5c0c38795038e2c5c0d4828301ee040c3e989c11c42033463741a18f7e049c5ce87da824f18a43f086b106161ef46f6806592f601ea021c1a100f601943ed87c5049e2c2409380e70fc21a2c021857b17250686093868b0b76010a093c693024d019603281278fc2039e30787c480cb010c2f886a10cc60db403286a8816f0a6c4e381270d9e137c04e80710345010e230804280cb01ec3e282cd0f860ad405b404388e2369a007c6510ca6195432b87e10fa6003c3ed848700861f7c3588d9d01ce1f2c03287d107da187c6dc40e7890e1ac46ce84e50bca0eb42e18da680cb19541fd83350cca24cc3eb40438f8a039c3e886550cae1f4c00787db0ca61f842438043013601943e5414592ae01ea032c67b133224cc1de87d68087195427386530fc2195c3e9800f0fb61f14319806505221ef45bb84af09620b5c3eb864d008618d43df8c1d0d0601ec151811b0f86358424240658caa194c3f0800f0fb61f142438633063a0192099c6b309521cea073c6530fc200ec3de8db30f89026e27285f6802716242cf85070023068403d400f8ca61f8432b87d3037a194c3f0800f056a0b343e187c500221f7c3df8b7b05421ef400384748023194c3f0800f059a1f0c3e282a3056a3572007c6530fc2194435787bf001e1f2c2eb8011188a1f12008c6550022195c3e9865100261494141842d0c9d019651687c28027194c3f085d70f7e195c3e980430c66194422a87d10d561a4c3ef87c504aa0a4428a86110f7a01ec2cb8141141a1f5a008c00f0f96195c3e986530fc2010c32a86350ca2193416b87d700220194009809b0d5e083428f869308621f7c0fe82fd18f5026e32987e10ca2195432b87d3002201943e280130c9a0ad416687c304ee10ec3df851f16f61a9c151896a80cb193422b843919bd004e008865505ae194c3f08651002609dc032851f0d5d004632a82d70cae1f4c32987e109520044009842f00cb1f1400787cb0c0619543df856b078a1332009c6530fc21f1432a8d83015e1f0c15a87bf16f60a8400340118caa1efc32b87d30ca61f8419884af1b4e12a416b87d7002200ec3de84770fbe04cc3e240118caa115c007864d0cae1f4c328844904f610da007c6570fa6194c3f086550ca20cb404d801101ce06ec007864d066210e4219821b096212bc04e801300ca0c440a2421b8c02)) (q (ReplayFast.packedGroup 6 0x10f421a870704ee085c14c41418fd202b4401820b02822f52084c2570fea1fa4056880304160fbc2dd87e702122f52105c805015a200c01087e904ae1fd400c82110e2605ae1f785ba818b078415840c384ae1fd440087e9015a200c01087fb0032273c51581870fce09cc15881e5018602b453c8802815b082c02cc2570fea016405687e9056210341388d81037a13a413e864e815b095c3fa85b50fd201643de88011006095c3fa801900421fec29b87eb0eee1f8c1398187139e25f42c4838d1b0212ec1e9856d09161a2c05688050cc61ac432787ff0b02361c56040ad8d462b5a02cc7bd052a1fa413481091002095c3fa801900421fec29b87eb0eee01642da82730e26061c3f18805139e19ac66b85910b461b2c1e98e570a2d01663f4880104d2042412b87f500421fec00c84d30caa1fac06b82b1021604440b581e50fc62b5402c80ad0187222440240ad8cd602b466b86c90092030c0628646852b1fa4134810904ae1fd40108019089616ec25d848f0e262012134c6870fd2095c3fa858904d20ac434182e50ce208ec0f087e684d3095c3fa80210032291434188050ce21f9c13985c30e25093e5a3846c80430084134820d1006095c3fa824904b21fcc1f78589049e1fa41588a2b0fce15046b54269849e035c01082570fea09a400885070f7a0c4c3f789f50fc509a612787e904ae1fd427182b0849f008421740b78516198c14083d10536216405b80cf13c503a61e08348804303a43f182570fea1ef43f482b1033a138c06b8019048e098c17189f510062dfc3f783130ee2141c01087fe81d309cc3f487e3048e0064400854504ae1fac3bb8187033a06940e3876f035e06b405e87bd03da0b8c4f886c70d82106437680e916fd082e12b84b68043200429e87eb0eee16242db85c90c22185c3f985df0bb2112c563846080331f8c105802109ce006412b87f50fd2098c0f984090a463602105c02109ce095c3fa87e9033206e40de818503ca08446c040218032082c01082570fea093c03286a10fd21f9c358880515de1fdc1f6851d0cf6187c6c0424f8cf612bc6c0420b8fc6200c01080190fd2082c108c4fd0fcd082e3de82570fea0ac425784cd0ede082c10887150fe5084614d82570fea16d41cf8273030e146440080cf024a0a0c31082e7035202740ba83d50fde1c7c27284390c55082e12b87f5099a1dbc165827705ce25dc14a86cf06161fca010c7e900321f8c0108263100500863f182471612095c3fa82b104e6061c3f18021053620041348805048e095c3fa87bd14ae1fbc236834b0e4a256c3fb40218fce0c146f182b505761654402401984ae1fd43f487ff04220064158827304ae1fd43f18021034e0bd42e04021849e20042ab8187038e095c01081a50ff61b642cd800f027a152c5f98b8305fe13ea00cc7e90422006413187e2803300643f487ff04220d843f382570fea200c10583af10250d8614f8b0f0fc508463f187e90ffe095c3fa836106ee09cc0c38211085e034c3fd4377899a09c407682b1090a07943ad42118ffe0d8412b8803096e082c12e8211168e1a2a1b7c29b07a21b3a1b0c7e904aa2c243f387e9161e050412a82e31006095c3fa82bb100a1ea4290820b085212ea18ecc71179e1b4a158c0ed01e6011437f426f87da1cb2135c2ab143909a6358873b0d1634cc229826e84af1fa400087bc83a30ac438e86ba8297134c70e886916522e0c13581ad03160f944fd838d03a2052c058c5ad06de1d7200ac5370caa177465d84d9016206bc00a89af04ae06fc2c585990e063094369408f8556023a10bc1e50edd02261e1817514ae087c044420798de315c20e8bf915bd066e1bb8d8108d60d84276847707321a0c33f85970ffe081c2e182690336200407181090976122c24788050e26121c18e4207842e081a134c5c304d10d8613187e883370ddc6c0846b08ee0e143f588010aa20824341867f068a1b0c2cb871d0e8a066c103c1410fcd066e207827b0f7a200414284cd042e0ac40898187017a0f4c25f83cb066a017c52b8447021e090420a8bf90ea504860c885a5055e2792086c0d9021904060cd8100804b22ac4958603104e04842fd8379004a0d841ce879f11ea081c48c8551097e38f41c384f309f6134c0c3827301e603b43b3840d0e410e761bc80251256048441384bf07120e1c33f863d07fe23d410389190aa231b21bcc79f11ea0e741bc892c873b15b46be43798f3e23d41038209123100963cf88f5004a2464103c5fb104e01f4103876704f60de406b856313ea230a103c0f3085d01f6076842e804b04842fd820711ea181c03e84bb092a2204413810717a6201417282e3084a009415182b50ece226c432407d904e23d445586030242081c3668751073a035c03e805f021e128e25d8085829a128a03ec90307da22ac4958603118610fc2098085097e12ec03e80808c0f22ac301892b024217ec103836f0eba209c3dc892d0b5a1e8428f8805123230bc2a88b830eea03641cecad513ea1c8a103c5fb02420e744968c710976123448187ab0cd2209c30380d704f609cc440819f020e0a8c0898805040e21921cec5fb1256048441386030f421e7c40288f50a3e074c48c8b3f0aa22db425d892f0916240c334860701ae036413d8273030e067c1e981130e0e10fc461805f14ae) (ReplayFast.packedGroup 6 0x205a01cc04100721f541fb8038808300e433d868d00ea1ae430184b504720a4201cc81711e6086c42a80270d1a010401c88eb00ea04dc05d85b3027a011c30b86150b12175c0d0861b03d2108a023c8f304362154013868d008200e4475816f026e02ec2d9813d00ee2e94446879d008e061c0cf819914ae0734089805b017a07d41e48af109ed011e479821b10aa009c3468041007223ac0b78137017616cc09e807704e6035c1718c55057e011c08840778b32185c1c5803f030e09cc06b852900320b8c03b8130817704dc10d885500ea1a340208027007205bc475879d168e0b8c30182b5057a0afc14d8299097e02ec1c284bb070e0e2401f849309e6064447384d1062219a40fb40bb82aa061c13980d713ea2b5405d415594ae073402d80ba826f23cc03a868d008200e40b788eb0f3a09541208253137e256c72b84bf08ba1d1404f803f00d20f2a04fc187038231f2034c05f13ea043c05f8752807f0e1c1c484fa807323cc10d88550d1a01d401c8b47007e186c23084751c7e07bc3c681a5056500fe03a868d00722d1c479821b10aa00fc21781550c3500fe47980750d1a00e45a384751bda006201cc21b10aa23cc03a82690b7a0d6401c8113007e00642b5847d03f100fe47985bd043621541ac807504d200e40898ded085e004425080d7045a032c31482cb05920a740858437013a073c034809f045604c44ad8136807306940d98273003200e401f85090c4a37b410c421b804e0a1440b885505760b7c42a82bb158221541508019053e1a3402088f3057619dc3298075111a1e740fe89bf04362c8c34b8b2b1cca2ce417185d70476090422e85590a2e1d5c25f83b50c560ff404585630bc62b9445943fd8ed623cc44688eb08fa11a41bd856d0d961e8c2f4838714050a460ee8854847307f403a86b3004a09a4479866b14ce07f413488f300ea1acc012866b04720a4400c423988c611cc11c837a87ef19ac3fc8682875f1acc012437988be110c18983d70ac6380c39c846b0be90d5e21f83ed09ca1c94196852b091603dc25e810f076a2972132c4a90049049e2d4867e81b7392443e40bb81760f2a068c4e3033a25fa020c0d1008221f2068c041004a14cc2ad85450aae034406d82d710f6049c435867b0626119c24487391596117c3ac821681b703442ab85450ab60104299886b10e221ec06d85e50e7221cc17c8a5a81b70b5c43d84890512009456580db10fe16f40c783f70f1d036e16b82890aa619ec43f8a4514f2018c2c48393031e1e3a068c551008221da05cc469003101060128533004e15142a8855701a201044898025009e245c05c83571ba639740ee801910b612bc23c837a8173009448b80db06f212d42048dd31cba175c0ee80190172099442d4379804a117c1ab40db9aa2245a027c35712261464232802706ae2144329804f0cf2187c1918e0a809f0d5c23b83968083009401385570a8a156c29982d7009e0ebc02088bd124a15742b380da8083009402783af004e151416b80410a620a241bc40418a8a156c46085850082127a027c025075e0094013854505ae146406884150ab614cc1fe8d45065e19e40278d4907df0fbc32744098cd630821fec5311cba00421eac26911810f0e2378a45073b0ab400c40d1804a009c2ab85510a8a156c06888b511fa23e41ce8901106a3974233439d804a009c2a2855101a223e42ab855b116a18741ce40d1804a009c2a285190aae15442ad83c306ae22e4489843f0006091406843c3804a0ebc1f680270a8a17021d7c027073b10ac240404180820b5c1bcc19d05ea1c7a0b6c4db02d90dde2f5887e86c3180c1d38d3081cf11d400c8c8701cd0d5e43b842b11d50d2e29b854510390c1626a859309e90bfe4058001102d09a613482ff0002010a17fc6a108da01d2134c269052b11c42e8427d8b0e21aa138c0e1080509a63508d1884af0df4439424f848e0d5c43d421790fa03c6071880a80db03c400c403b904a1efc01d806d1016000408380c3102d01b6012806d10120774405406d849e01b410b880b0002115c40b424f804a397440542178032041c405403b904a202c3df8001020e00ea108c3ed087e33e2080c31308be040201dc81700760062105c7f1004906d61db86d2815b11bc00c4025904e06d449680ad11021f8401288cf124d02b600c8827036a24b405687e11102000447a826308a1074e23a8018836b1f840128927015a220400088f50a3e066e23d8aa7003105e606b89f482831e0460c4109830e030e4a88018815b220448c8179104e24ac3f08025124e01743f08025124e209c056892d119e00644a8818701a502b63f08025049e074a02ec24b0b3606442a889cf0c2201662cd819102a22fcc5fd8b8307fa06d2010c18b0ee9006605688050fd2095c01087fb00b2331c40184b700421fec02c87771002095c3f48019015a20143de87e300ba134c29b819115da091c21382e303da169c014872b0dc102b602c80210ff61fa43e68803015a16242cd87ff0d621a2a056c0210ff6016400c81c50fc50166056880300b200843fd820b0cd61f8c0a087e701860ad414582570fea117c12b87f503361fca061c2570fea05043f384cd02121f8c40087e9015a200c10580190cd6335c01087fb0186168c2c880590caa1fac3bb8b390d32122c53787f70cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x117c0b98d71086223045ca842d122e15ec0c884371202195c0e28291081a0c9c0d4848b03922bb427d8339147110de1328289064d10c621b80ad055e10c221bc0ad08be0e7c1198431055a2b2a218c5890d0d05ce0b9880a879309a4412417384d205cc412433784ca0a2419b41738b1205ca1b0c39f06c20f2455c857b074e10c4214c285085110d61488428886309a449483c91b5a21f41558589127a21821e4c3a70767114c1a6832c8723071448b434d8af618641cf858904d20e5c22f838b00ea0ddc1a688d90f890d362c4834c86a700d4000835286b71f74000887c86a729e443f4243875e082c1488242865b0ebc1428326848717d424d403786a600dc1ad415d84de0574392406b8b4e01ac17d8390840f108c424415190f609a443f40f990fa219c3c3800f10f609a443f85a514f1003e0c8855103da34bc2cd8a01049605440078b83007e0f245cb874901f21b1a0d5c60303562d2434541ab8f0e29b4435887d0aa22c5c1968d2f10ce34b41e984d706060ecc43983e3040e090c0e381ab125e1dd21d9c1e715d2038425d83e10216122c07b860083cf0a4405c835915960cc416c81e71af20f342e2878e865b21f432886370ca6195432b83b315d221cc05c835908022b2c06b833105b2079c1398d791c4d039e4b681d30992130c07380e110e6100428e832d1cb510ae272850c825707a41c08455053205640954137826e0762214c0470621109e0238421051a0a62212c1c109e5108e0f284b102460a72210c047004905760ae834287770d641dd440f823e115205dc0bb0c9d103619882d9064e0ff626e8265065d0fde0dd822c87d7011c14d43cd81de03ac3c741fb855e07ea0ecc32703b20c721ddc0b915950e8e245826506c621ca1d0c39d159505961198222825f04bc0b24143825e120a095c12f025500660a18018873b11cc00c438b88c60062039c073003103be077801886cb11ec00c40eb81d600621acc47d0031048e0918018827704ec00c413f827e006208ec11d0031047e08f801886871a34259433d8d1a17fa012c6af00490c9e3538024863b1aac01243118d520092183c6ad00490b76256802485b3149c01242d58bf20092167c2cf00490b46168802485a70b4c01242cd85aa0092164c5f100490ace2438024853f1ac401242918a420092144c66100490a16331802484b319d42b94239968a140a064c421019108b632087288457155c183421b977e174a102c04d0dc5080e32c84d883f3197434e41f78ca61a520fac5570d7907be32e87d880f3195403c41cf8cba151a074c55501d10706174879a801f153400741bb8cb20faa0c1c66b0d2d026632b809882c7060c0b141b385ae0a22029c08b00a506862158038833300e4438417388de0e7434340f585ae03d441f416f8b6e38320aac387079904de2538024820b19a408284ab086904ce5d888f8816f117c1bd409b849209641bd40778d260092020c6770ca62fcc1608696807301dc0208039004a02dc04d804110aa04cc47987f9130504ce03a8855016e010401c80250d6204cc1508019002210bc2248bf48267205c58781fc816f205c12382e5008200e4012829f0ff20aa442a88f300320b344448575113611f40d985c6813715ac16680b680ef010416b8039004a148403b82890136193c16680bb0a5a35e409940bb966a0a6a04dc0770082215404d81fd017623cc5d384908177026c0fe8855008201dc3fc80ba826706e43c640bb8ce21a040e185890ac9026e03b804105ae00e401284870136128430589a50ff901de01c8025017604cc03b88f2826702ec01c8025008204cc0fe881700821fe458741338aee04cc19740bb902e22cc02082d7026e02ec0aa808b0c461e2c47985890ff21a1a0aac8b3026e23c42ad8039004a14840fe83c104aa291c0b785a102aa071c10182dd153e12e20b7c8b3026e01d45e180bb00820b5c00885cb040a019a09bc039004a175c2438c4503f902ee1c288f10ab604dc0aa80bb00e90556478855b00820b5c01c80250a4213b40d4817309ba07f419183c1188a291c1a182270ade1c9c37485ec826f010411d8255048e07f4050808b037618aa05dc04105ae071c0c380bb178617241cc8506817716fc2d7404191e20104475813703fa205c05d809711e502ee01c80bb004904de40b804111d6166c2a480390db2064402cc9cf00b1010602087d0823731c46558d130679016e51582a30b4616445a08b430639010647888eb0072009402088f300b602ee358807480b723cc01c802500b601de349807480b707f402d854900ee0ad414c81e9007200941e8829b019a0a143ce8663102e095416383d9044a08a40e38611030e162413987cf13c20e84582821880ef2b0440b405b91e6016c2c585990072009403a869310aa22343ce8a07019a12ec25f848b0c1a181417282e305420ad415c82b70032156463784690cc61cdc29d83270a220d9202dc039004a01d434988550f3a205c2a489cb04aa0b8c30b8611148e0ae415b83bb08ba1564393876b00520b62020c8eb008207f402d8c1f10a9016e33d80751786016c14c80771a3611cc1884077874607f202dc039008f0b34012404180ea00e401286b3020e0064020885508620b342ba89b51136046c3c6404185460b7c15188eb111a1e7415c82b7195631c468986d3179e) (ReplayFast.packedGroup 6 0x5b44bb82770d060a8c14d885a82db057408f8a2d10b505362b0816d10b605ac3eb815d020e0ab440e8b0f1226392c15a86830cd60a0414c82850f6205320b6c76d02b905361d782b3052212bc10583111b460b440a6411d85a20472014c2cf005105762b0815d02b2245c001806512260ac440e8b0f15820a8415a83d110b505760ac891700060194489827b0ac211dc13982850afe2c3c56082a1056a216c14587ce82b3245c1b2856082a701b42b04065853e019208ec11d053505360a2809c8267102c6cd40ff81fe1b1c19281ad02da0722092c56306260db208cc2b3064d01ae1db806a81d310fc18a407f80be03a2038c49b086e0cba027c071073e0e540f18218805301fc14c4027870e0702001c003024a013c0148003004e257c59c811902660b8c120803500be043c25d814d092601a2099c26915fa2b0442f4119940a213a013c04f00060684728802702322d24236411988ee1a2c232825d072d009e00181a1009e04647288477004e194c301826908ca12c41cb82b10ada12bc13981870afe20344e784bf1cca38f208cc04f1c52000c0d0811900060684266847702a600a40138d71009e194c158811304e611940c3846d003615b422a825d158205643458b491cca12fc25d84af05ce0ed4249851b0c56175c2c0836b0d2e04cc71e89e882a70a6c14c83d103d21b3c1cb404f8052000c09282b50342009c0ae8629009e035c15883d105522564408881d02a6042c07b85ee809f049415a815d0c5206841398187031a0aa402789591021013e1548b6f1bda0414406881d05ca09a41268ca5009d063614c817b0536067c145847702261b3c00d415d824a0aec42788090f06212c0ae817382f218a20aec2b5004e09cc0c3862900be30bc0ba8a5713ea043c0d4825301b203dc05786e1035a1b1a092c3650341013e15f82bd0a2e0654013854f060a13ec17d87688053000c014804e820b2a9c6f688208053000c4ad81a1024a068401480311032215c23b846506ca0e5c6f6833102d61c7a018c43f048a0572014c031066a0684013834b020a18a40138b6f07f6194c176881910ae00540b98273030e273c4be838d00521c5c3a384bf07a60f2a0b9c2b100da37b408cc46509610416013843f07da0c7c06b83ed0c5219a452140318c52068440e804f0062046447c843f07da0c54082812595fa0d92082c1a111f20fb440e810510b605cc171823b048e2e1c3348a4103c21ecc26782f70a5e04941a1870682e7216c0d082b50532133c099411992b6013a018c105122606842728357006104163018ac116920ad415d811910b5013e23681a08063013c47c4003831a23040138173104a245c0d087df0062110c1868925046e24041f68003015a2bf44318a41020a133c14e89e1063f09cc209818710d90c361fd8027027a09540568afd05c6218c15a82a4846f009c3ef88c1104a00c411b82e30fbe20940568a0510c6091c0b584430476027c285858903c20ac422f841305f20c344be834e854b133414d83d105161e6436785fc846f230441287df006224941eb8443056a0aec4318237082a0a6c0ab82a5030e0644139830f87a20ac2152c1c7035202bc26980a50e7d08de15d8863057e0af415a87b507f6091c12984cd05161b8428b809f0e561c6405f838506de2e5205fc02909f613dc2b885ac806308dc4ad80271182229c3da8901087e0fb43348315006200542b484850c9d00c648082bf004e23044538653124a0d5c269803115aa348412980bf174a107a018c2bf004e194c0188204846f009c46082e3158224944ad8901087e0fb404f866918ca08ce21f835710da104a0c6c825122e068419a87df00be22640bc818d04662ce417182410b6a09cc70a8447082a395c0344233866a009c3ef882500be063408789f5017e06840bc891711320af415f82bb10c613340b58273063e061c2238a57082a094c3a9418d904a1f7c0bc8027104a1f7c0d0891700be22640c6886302d6133419a8273063e061c659823714ae249411d845f0992131c235802f003618c428d834e831b068415d8a05015905ce190802680eb1044671403794aa00da017c269005e01d4051842d10fe06840568ded1049028e6a8802e80eb00bc2c4826908be0d4c0cc4039800200e2017c34d081a01d40518173046609a42c4818d005e0e442c48d3d061d00be00583d7075e18bc11d857d04660d84134829109960c440d482b5054a15440178916854b08cc13482a506a2245a152c23304d20ebc2c48687086a018a0c6c58904d2209469e880a82e7028c119826900ea002c2c484e5061e05cc69e882482e734f41c84147904a20743e6880a822f0a14169831081470e7c1cb4075873e16c41cb400b873e002c2d883b3072d002e1a6800b02e623ac45c82690b120d8419c83af086e23e403a836309160cb203ac3af073e0a441058311103a368c15a8233005f317c43b400b86c2002c2a78d711021002e1348173073e10c41c08a61046615b41b08075075e0d3421b88b50cae22cc52d8a110b120ce4005895513c9002e181802f075e10dc45a83e30f26220c0c6832d0916107405f8775001619bc05186fd0d0a051c1528116886301d41cf834d1a921036229832c80eb05cc1d7840d05fa01d2206c589182e01d219cc8c1122e203c479417386c209a41d7839f0b12)) (q (ReplayFast.packedGroup 6 0x16e1428929009a13340b58047009e193c14d83d105ee0ccc067812d0506061c0d4843902ea1084460826f02b500fe002801910fe0ddc0a6806d007e091c0c889290aa20b944d2827305c6295c0e382b5118206a4142829905360a0c0bd8157034e0fb4074403f90fe0ddc036814d125209cc2a8818710660534494855100da09cc0c3804d00b632cc0c68863050a01a44948551000212fc01f809707961d243a3872b0e3202fa04bc551097e00fc25d88a70f6a0954560858b038e0ad415b8c6f03520a0c081890080d301340c3833500be295c2dc810f048201a202dc06d0b6a142c49440058032016c00281070099023e31a8641022a076a002c01900b600040cc804d029a023c2a8809716de01b42da827304f6061c0cf8045017a063405780b7000a0ba41af8369015502de2a88b6f18c2165c2c885a3016e0b9416f8bcf18e209040408ca10da502de2a88c610b4616442cb82a310be213c25f84bb07a608cc040848d10ad02be1398187029a025c19a805f02ea295c2dc810f043e094c034c447082a2fe4034402784b612fc104802718d9023e1318001033201b4139844f031a0b0a02dc14d00320134433821710fa15440908bf109762124245802b033205ac1428421008e013c32783d1063a0ccc1598bc2805712fc10480e11412028c0168b1515aa020200cc7bf0fbe1f1400c814d0f8e1dcc3ee8551011e00ac036827b04e6067c089818d00b61f0a015c2ad1c9631c410482e5179e344c12086d30292340409a802b023500663e28019009a0ddc517812f0f86011c09d829a80331efc3e28199009a05343ee8377015e025c5178bbf03fa1f0c0ff82ad023a108c1308c31003102be12a854d181a165c3ee802d19b62efc104867f04b60334308827f0dae08ac11386d30976053c56040a381c20e3a03bc29b04ca055a02cc3cd03be081a026c04d00b22094236807680b3016433d804d028d01de026806185fe1efa02cc04d0f7e0bfc100804d101601641568061075e20bc3434061809a202c02c82ad0f7e0bfc0a68061104203744c1880880c3180c014822f1011013602c80d31bda0134069806100b202bc03b83af124a028c02382a4815f01340ca80d300c2016423680af124a02dc026806100b2034c2368195015e051449240af88da180c01480a38d3e218a04ec46d12510136069806100b20534467804d075e37b43d6889f055a0b9416f824104a60ad4057885f099a0a2c14d83d10d9e11ac5c5404d81a605340518551011e016406980610146233c14280db02ca013432a82b3013901360698061029a016415680a30aa2233c06d816505ca094c12082851a260b7c15a8c7119560c442eb82b309a601341b585130da606fc6124165829a227c3d6802910be0d9c1208253015f19c41568d1305be1a0415c859118e21b4a014c285008e10a4266816b05360a2c01483d1008a193c06784df087202ba06dc14d055a1f1c3b987db01ba344c3e18bcf0d6a2d04638839a81470164069814d119e0594702805901a6233c698892302ca1f7415980db014610aa0b2cd3101a601844918145016f0b2405b4145850a027604e8310816f11ac05b409d85a60b3404e83db081a05120a9c05f15f608d206ec285008e10a40b582b307a2054a030c0d300b205340cc8001032a05943ed87dd075e018406981990002053402c81650fb606541d7828904ca392c15a831c80c30ab42a8893b00021dcc3e3837d1422296c341868701ba039418184f10cde19c4336827f0eea1f0c36b8bcf00c2072421481ad056505960008195055a084a069c14d00b2034c43f816508da06620b2c26910f601dc03d859b008607146438873086e0b6414a40d382ca0ebc06941e988d607a422f839683d30b2421b416581a6053402c87c5046e066443e8551024207a20a2c165028a0e5a0f4c46b08be0e5c164832d05920b74260816481a721ec0a680590f8a08dc0cc814d01a602d42cb81e90d0e03b407982a70f1e2124122c1e5008e0a6211bc0e1142221cc132828910ce1e1c0d8886b0882284443982238216100407b89ba83d305345b580d2822f0a9c424407385aa045a02cc0590f7e02b417f4059829a01cc0f48059012e0654000812280b30164105c1d310fd01660a681e900e6016405683af0b4a15440c88199038a0a44159820b10d60f5c272862f0476157a105c5a50322163a02cc24f10f615440c885150b4a01620f4c1d303d224a206dc14d01b622fa0f4c87d04c601ca0cac0430fbd01ce0a68073024600040ca87db075e0fec1c5839d06f60b2421b837d14b60bf42c383d702ca0b7419641e381de044a0cac00107f6010c1bb859714561f0c1c5839d009e0dea039c1d3029a21fc0398123075e0e2c1ce802f072e0b2421b887314b60bf443583d704460b74166830680e705340ca887b0246165c433855100e507462a8859700e701cc343419586b6048e0568198823b00a408e809c80e731b433f8209060619bc33881d0809f011c145401980e60064091811f08fe0c2c02781e506e505b60ad8426829b053443b415d883e18020acc30705320c74146829082a7193c18882c9066505360a681590552054a0acc159029a0aac0a9c959103905360ae814d02a609ec139819f022605b4335867110b6063608f83ea82db15840a6815304f609cc0cf811302ba) (ReplayFast.packedGroup 6 0x29632382870c72127424c8419083e3482051c0050cee05342a88653035a21a4594805107ca2cec368409f800a00240d08867029a024404c804f001e074204cc00500120684027820a812b067c0778272812300140048024810f03945ef405d94222c543ba86cb07b9013e00480050342202c0028035001206640a681a1009e0544007887f00f615240708d2f0802101473982930f0e219c19a83f701cd013e0048005006a068440580090332001407081a10f0e219c329814d0aa2028c5088a7903fa21cc2c885a31a5e06c46968b15080a21ac39e86cb0eea0be439885db010d002600283a7015a025400280910cd6013c007809f087a110c01a80090f0e21ec439886b00be117c235810d0d060e5c04c84af00b900260028653029a19ec1568afd1c962f3c5f28d13195631c45b782bf014e1da428b80fb00121b94726409980be05342a8800509a607bc50f8dfd0bc606b4180870d05f61bac24c8098813f02540028091029a003c22f846b07862fc4565887b109212bc22a816b063e032c0954095812201a60a6859700d10246002800308da21fa035c3d51179013e002814d009e202c6a3800280bb0ab408b404f800a013c1e1880a80970ac43c74031800a00960d0880a803f068443e400f800a00940a6859b14f2003c0a68025000a02440c883a50069003e012805d0c060cfc0a6859b003e02440c8824b032a04f40e38deb0096003a00fc09100d6053401280050682000c433878710d621cc00f8031033102460028003101501ae0a6805d004a00141a081910c060cfc329859b092627a40fb85e1132a01ac57f401f804a0534002805d0c060cfc2cd801f17f607d412885e11a9901ae12886410836143c56f406994f20012012c069000a053401282af130d0096012812300ca0fec002814d004a000407c82fe80d30094027c00500060542012c025009e21ec0028cc70299013e0128005000621ea012c04f004a0abc5228004804b013c032805d000a000c012814d10ce1e1c05a880b0aa230bc0f68bfb194a01a428c809510d60244035808f047a2fbc15a8ad70d350256002819900f30d5c20340698aa22fec0e2897d0b4e11640e0817513ea06b463a4025800a0fec0d08867009e01740a68065004a202a027c04f0cf605340028cc7042d013e002800310fe034c002800310fe017403280b50f0e219c329814d009e14644058551003e29b40f6830510d61394034864f07c201bc439828f04b20ca407e8bf30da501be2f283ba80d30cc41dd404f816a1e1c433805d000a194c0a684d30a6e273c2d385930a72202c0f6804e80cb00d4002405d874e0012027ce5709762c7c24985e70409007e2d3801e804f154425f84bb17e230bc4fa8ad502162fe401385a307961d1c36e86fb00de04c40608cc0809b19c43e1403381ee00ca01bc0e1190e12ec0858873091603dc0c086008047219c3c383bb1a5a15b43ba86c516da145a00fc303182d0016002801f015e0bfc01180371042008614f8020806f202c0cd82fe8047007c405804d015e0bfc002877b101a01941b28477104224c42328a07019a2c842b6804f10120a845028b4305ca1e9401182b7193e037c1d580a909f10086232868b1a66375a00fc005029a02bc00f802100ba00dc0008ded01a500de59f803703321a2c2328b90806f0064643887305122cfc43d868b0b122e440e28453023100962a8819101c227ec1818a0915aa2c541828722804302bc00f80050cf601340a68021004a00040cc806506ca227c23b8285006e217c266804f048a011c0228b8b02520a6a01bcb6f05422d045a18a0505ca2f3c2ac82b5013e1cbc3af8068804b019443d4021815e013400f814d000a00840008ac104aa0b9466d819908ee00dc16382a1050a0ad423284bb019a0dec24583d9004a08a411282d909a601e201bc005015e036c010c01f015e01340a6800500420d9401b887305120fb425d8a07091621ac392843f18ca0c7a01bc931185e24bc07d87870e7a0fec433855113b6281c2b687750382062c27b402190ce007c057804d029a15440cc8021126203845048c8715d22c54085886b10e612ec1f0863701ee2fe4245835d0c010086002814d009a02bc00f81990aa2180c0108037012a05342a889310f0e219c69783bb140e12fc69684bb0ada21ac1e380a50316027c10d84f102c102961da814d0aa2083c4e782f90c0a183428881cd0646336201bc1e70b120cec1f987210a160f345b54021829a0014057801f009a06643c385510c0611144398021012a07e4052886b06b200dc52d83df01660ec2010c19900b615446978931125e219c3c383bb0d1234b42b680210355016e34580b90675007e057800510fa00040cc80bf00b6007c49140bf815e21f40028255017e05c443e80db8002034e1b28198819f05b414d40bf815e21f40008199000a0d943cb804f0d3e218205bc2b104e502be00280ab850a001a04bc0eb03c5016e14f8922807f1a2c05c825e803321ec59f82310d150016026803b000a21fc01f8ded007e001400c887f00b60dda034c551185e0004034405b850a24a4026814d0aa230bc00088a70f6a016c43182a1140a1ad458782e5179e2d0415a84190ab2027c395875f00d301a404786f3017d023e02f8afb02e901a62a882a116821ad428b89e9194e2e0c27a808f0d89))) (q (q (ReplayFast.packedGroup 6 0x29e2fb80ba813704641dd40278cd6291433f85890136044c013409b8eb20aac10b4027801206640748197004e07f2044c2e905d600dc44140098012146407c809b0112029c2268382813705241f88117001a03f2043c131025a021c09d407f878201fc12582f9158601ba043c07d05e2104413d40378ab62f2a004c00901f2146443f8087006e02dc04d8925154e057204dc0110135021e43f8087124a0344412801d006a09544608ad3154e042200ec011104a230443f801582e609ca004c009006e032c00a887d1046248c4678114802b03e405b80a1037203cc01b80150fb609ac3e2401581f202dc05081b901e600dc28c8015003a0b640f980f4803b02dc235801c822b01b409f40f3837a024205bc0f90899026e04d80b70121032e0648273014604ca064c0f300950056068803b005a005205bc117015102460658397012201ba00fc0b710150026043851901f2056c05081b9030a03240a6801f0baa07ac004833d01e903260dc80a1006a003c06481bd022a117c00e415b810e056c0ae810502d221ea0aec0f900da055c38f401f803e07741b8885e82b71334018804b81da012a0abc3f10235045601680d181ce03440918132810f021c045851901f202841f78114810f03e40458087026505361d3803b0eb20052099c2f50291021e04380a30149000e09980028297197c0014125824a000a0a4c5c10005051e1bc8002828b116c001409b8136000a0a0c16f000503d607a800281a30344001413f9a4a000a03ec07d000504f6108800282030404001413b8b96000a09ac491000504c6106800280230044001412f836e000a096c525000504ae219800282530eb40014017802e000a009c0130005048e0d9800282430fe4001411d9ad6000a08dc3090005001600282e0823333c4001411786fe000a08ac7a70005014e029800282271594001410d8e72000a081c275000503f624f800281f30b5c00140f78be6000a074c4a10005039e27580028117022c001400d801a000a072c1630005020e041800281c72eac00140d581aa000a06fc3bd000503760c7800281b7379c00140d39bbe000a066cd8b0005032e18c800281930f1400140c1995e000a05fc585000502e61b68002816b308c00140b3977a000a058c489000502be00285aa8153225c00140a78b6e000a052c5050005028e0d2800281430674001409f8ac6000a04cc3170005024612480028113172400140878636000a03cc501000501be283800280d31424001406589fe000a02ec4e30005016e270800280a3154c001404f8142000a024c5bd000501061898002806f000c14882d701160acc24d81f30c9e0cbc1f88166806310bc001402d820e21ec015c107004f281c435401f9092070c43d401584c6038a007c0030022030a004c00305ae07ca002c4ed000700141d3800310ce0022001c005003e374c0014009802a0664004800f000a009c43f802b0c062d243458465067500ae0048005006a007c0a6800f004e21fc4058ca50aa230bc43d802d00560cd44fa805f0126035c08785b504e60c7c07b8187088e19a421d8465011e057c1a1402b829a134c43f8009006200dc0158b4d09e500de00a800f029a02c421240318ada276a016c00f004e21fc002880b006a146401689f501ae16d430f89da805b0014004807910d5009e0028035101605340028009097e29e41048389004d00ae0048005194a003c71e84be804f05340048005003e15440348015001e009c61784bf16de329472b80d90eea062c044802c803f00141d3801f05de0ba40a68015033201b4139880d030e154427b401f802a06641b280310056001401b8035000a00245b7895b0976123c00f82bd1b9900de01d8008806303c4004402b800a000c43f401f829a0014004866b0cfe168c72b8209068a1b4c37c8d211a2e2b5200ac009000a05341fd81a1003e194c018855110ce00541f38087006a28240708ae912b621ac25d810b07c200dc4394015801e007c1fd8015005600140d0887f0f0e219c329814d001200c42a880651a5e010442486771656013c269814b04da1b1402880491a42145c1608cd480a300144ad8008809f001400f8653029a00241fd802b00620684007887f10ce01940208849165619dc2a8804f00a221ac17e805f17ae2a6c675834906562ad41db8733058211644e2869680a300141fd81a1009e21cc015887f002a01bc0fe404f800a0fec0d0800f005621fc00f8867001200c40328653029a010442486770aa234bc1f18493051e21a469180c90d920bf402f8cea8083025421183bb081e1e3a01bc48b092e03dc0ae4015800a0fec0d0880b00ca001400f814d0012180c01583fb0342003c433878710fe2d2400a814100b600dc435401f800a0fec00f402b808219ec00283fb034200240a6821710ce00ac01a404187f600c2016c009000a12ec25f848f152e0202004c0050012068443e80090332001404c8a79000a00240d08099009e00b403481fd001e1624211839d07160e5c145840f08aa0b2c3c7813f05ce067c10c402d800a00d40a680910aa200243298d2f03421e1c433804f109219dc04c802d013e07f41ce838b0cfe08245228d2d03620e5c3bc886b09de13c4020805100ba028c52c87750d8e0292028c78710ce194c28c84e50bca173c33c887303520c8c62b805114dd) (ReplayFast.packedGroup 6 0x43a00dc335013e01040408069030e07b200ac87d06ca03c2004c00910f621f43e288670026202c00a8199003605441d78c8717e2095c424828904ca011c18e401b800219540708545141201aa00ac87b0f8a023c40540098026005443d800f00120dda00acb3f007d004e00a803d002604140008013007a005401a83a710ce1e1c43d85dd0a7a202c0b4824f10fe01d4236819901c206ec10e807913ea00041168400802700f400a83a7006a004c01c80570036007c412801d04aa010403a801708be11ac5ca401f8002005401e8013006a00e400d80110cd6334c15682e505761a0411d8255101216240f0801e8037015c492866b055a0b9434082df0476162415d885f099a00c40f0804a802700f400a803510ce1e1c43d880b0022006c0cc80e1004e0ddc0978b49080a004c30d402780020e9c0138203097d006e000887b00ae21fc335801b1636122c016804108be005c2c1402d80020e9c29e87870cb2024c435813900fe21ca00dc00110f61774204802d003621ca01ec015006a00f40288039011a0d9402d804f0089016e01a8015007a014401c8365124a098c410405190f6202c127804f10fe026c5a481d2809f00041d3853d0bba145201ec015001e066401e83770022022201ec1d3169204ba00ac001006a0e9c32c8603002a06640d088670f0e01440a8866b00c2151401e80e102ee2a8c56a8b1514f210041578b55015e19042f181f70a26060c0a781af058900f600a8061074e0684301805102a200d4004803d00fa09f201ec0150332027c01e80d7012e017405080a505f2100c4bc83e1028a095a01ec001002a0684433819900c21e1c01a860300a20544004866b024e09a406980bd007a2124031818918e2321458c8774807b027c1c9811f007a2b2c02d829b04f235e4038403d8162039414e40098332004402780bb0062003404a800903be025c0378067007a21240f283750251014600080150342219c1d38199006a1964030854500a22824070806b990e30bc1f385cd0215014600a81a1033201ac1bb83bb00b6014413e808704ae19a45208d7907c2283c08d408787520002028c05b0092066404f80db021a037417c870114b6014412b406b802a06840cc8035074e19ec03080f10eb22824070840504fa0be404f80b8802b00043018035074e00540a380990a6a029c035808700be05cc0188247039a061c6f680c2814f026472e8099006a00540a3800f009e0ab457e82e5047600c406b80c902220784404805f109d02661d38035002a051c134887f10d6202c03e8011009e00c4064841101c5005600a80a7013201141b282a9009211dc232839700b615b40818ded05ca1dec4068811047e09345f38ca5036a12fa022c001074e00d43da88a7104a15146f6824700da09cc09f86a305c627c40c380a3057e071c0f68045083206b46f440158132029c008812500ae230400a8824814f026443f89db12b6016c5d88872813300d404c81071cba003a04cc67b006a0e9c40580f10eb2023e008812502fa21aa045c001070204da044c27301ae03ac077814b0181021e1e4882080ff000402f85dd06d60c9429f807f18c6075c14b83b8810702243e3407f80020f3c32081ce80fb29e40c98a4480f32d842524075800214f42ee865506d62dbc101861480af021c03e84cd0295014e1f6813d051210fc63240518cd235e2013c0010cd62b840d18a79029e16342ce80e1190e08e2012c001050a196a00dc13d01da035c21f83ed062a010425f83b51486044414480570eb229e41aa80110b12038c179400d8176017404a82f680130044027809f01ba01a404c82f0800f016c1c14001801200041ad88f0800300040048199001a006c28c800700c2282413e401b801206640a483e10a32001c030827d0036074c00481fd0ab603e403a824f16fa01fa006c00102920f8428c80f901ce009400682f90012066428c8271000d003603c80a501960032012c00900020664073814907c21464003803901361a241ff82f901ed006e54480be80270be4066400180120ddc0008013001203e40cc801b00a607f410a80110106030200dc00902860002009c00901f206641bb803501c20d4c52282af002202ca000c01b001206641bb80610026014c0fe802500020024030805303fa09f42ab851901f21f14045805f049e14540e18ccb0bae21240d483fd08410096004801b00c2004c1bb805303fa066401280018002037c587402581ce002403085570a3203e404581c3049e212428a80470bae029a009c00906ee066407c82170002037c3438589149a0be400980b6803700240d08377006a009c012801b04fa01440fe87890117002402cc1990022016413940518ab619ac329851901f2022c02881cb0352131426583230bae00dc0c182f9056a02940c3808e803700240cc8377003607f406883528037048c073800906ee066407c805101d2018c00d802f01b903a60048a4506ed009e004802706ed026604c819f00d103462c4859f0225032e6048120812f025c1e640bb81d600c2041c0d70061006e00481a100361e240fe401b81161e3c07c8071072614741fa839d0c3e006a038c873005e02ec52d405381f20acc04583af00e20f5c0418053048501c614880f905660ebc03840bb85f201e203ac0f9027604d41cc8075006102de0fe808b00f1)) (q (ReplayFast.packedGroup 5 0x4c0238016801b0004002800b0006002432a82ad05ca392c5b782b5044214d400b80190036020c617805f04a600344fa401b97e2202200ccbf1109d005e001830f0061005600082db056a054a004c0ad000b002400180050c960024001800500ae1f7c06f8bf10d0e0b943e18589047603140184009800a000c0838009002337b45538821002600844124009800a000c083805700122304018817910490036612810f01b2106437a80fe8013015c0028003020e004c0928bc3124a0024150802910c500261df8002800f0aac442400580da0fec0098365000a055c1338285015100160018365001e0aac4ac803a8007000c30187c500260014004800d00220664070801510fe25b423880170116001c737401780260a1200ac2af154500460068009000a000c236821510fd00360028013001a21fc4b6807a801b000400187c5001a066400480e100220014301801317e2321c060884904ae19241328426801b000400880050006180c005805501aa04ac22f8aca80170044020845f0886040400b80c9184e0242004c001000a21f4001853d0c06004c40581d310fe002412781c30a2a21242eb8285008e108403b80248013003c02c4005800221f4001853d0caa1f144338013000a066400480e1190e24c45038b150216031c2514009800221f400281990f8a000c29e86031016085c004821d049e002c0c381ed038e06bc0d689310045002e009800503320a1413980d7012e34ac08e400980220034139817f0275001600087c50006004c00a880b000a0a1400483ed00a6024c435805f0066043a004c001050a30bc49886030f0e219c439892f01f600244248047019d002600081d503121dd2002c0130f8a000c00a860300ae2f0c43f802b17e212ec02088490916005c0ac82790002004c0ec400380021f1400980030332001400480e10016024c50882570512099420083e1160610ea005c1990f8a03840098a1104ae0a14132844104450026000887b002600140018199001609f41d1800905920cb2005c013005e0f5c04f83af0c4e0b24004c38b074100160018199001221ec3e28013000a002c0fd887f00921a2a005cb3f03f621fa002c019042d000e000887b10fa1f140098003028e024c435833710e60c94405803705f2002c00087c5028e21ac0098093066e202c02f828510e60ebc05a800500ca028405182f50c9d001607180c904e5000e0098009000621fc3e280050029000e43d8b3f08ca276c1428003059201cc0668429028205ec0f84005800221f4405854507f621ec43382af0d0631c425f8c2f0d0e19b42c485a909761b2c002874d003621ac02f8dfd010a) (q (ReplayFast.packedGroup 3 0xc0038005028e0fa405640058002000c002800980721f72003c00100061f7401c801910c2015c4948bf1001d000600080030072004c00380ab06ed001e0018001007219ec06f81991546035c0038030800300040028003032a001c0008005032a000c02180df05be0ad434180170099000600080030012004400540018006002400582a912b200140098a1d05ca208411f824d075e392c5b78c7103d20ad44068001101215e45a18416800300040098285151a196a005c0010006001400480130016015c00688c10f6a024c19b8901104a006443182a100022c3c02f83250a860b945a08253168637f40aa83468033) (ReplayFast.packedGroup 1 0x300020024002800700020272003c0010fba004c000800b117e00341428003000e091c1558014801b0004411400b8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462740 : (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) p2462740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h16 h44 h58 h64 h90 h91 h92 h94 h110 h122 h125 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3977 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1091,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2858⟩,⟨⟨(R u7 Z306 7),(R Z4078 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1384 91),(R u110 Z2377 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u91 Z531 91),Z4145,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1728,(R Z2588 u122 122),Z3489⟩,⟨(R u65 Z853 65),(R u101 Z1901 101),(R u101 Z2738 101),Z3902⟩⟩,⟨⟨⟨Z35,(R Z3995 u84 84),Z35,Z35⟩,(R u7 Z1137 7),(R (R Z2195 u44 44) u171 171),Z2896⟩,⟨⟨(R u7 Z335 7),Z4096,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1503,Z2404,Z3247⟩,⟨⟨Z632,Z4161,Z632,Z632⟩,Z1763,Z2633,Z3609⟩,⟨(R u90 Z908 90),(R u110 (R u101 Z1940 101) 110),Z2769,Z3923⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4013,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,Z2254,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z398 1),Z4112,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1568,(R u110 Z2463 110),Z3317⟩,⟨(R u110 Z696 110),Z1837,Z2654,Z3668⟩,⟨Z982,Z2028,Z2792,(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4062 u124 124),Z163,Z163⟩,Z1224,(R u110 Z2358 110),(R u121 Z3037 121)⟩,⟨⟨Z453,Z4129,Z453,Z453⟩,(R (R (R Z1630 u16 16) u64 64) u160 160),(R u121 Z2519 121),Z3382⟩,⟨Z788,(R u37 Z1875 37),Z2679,Z3818⟩,⟨Z1051,Z2064,Z2815,(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3983 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1108,Z2145,Z2866⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4083,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1449,(R u110 Z2381 110),(R u110 Z3198 110)⟩,⟨⟨Z548,Z4149,Z548,Z548⟩,Z1735,(R Z2593 u122 122),Z3505⟩,⟨Z865,(R u37 Z1908 37),Z2753,(R Z3910 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1149 7),Z2206,Z2907⟩,⟨⟨(R u7 Z344 7),Z4100,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1514,Z2414,(R Z3259 u125 125)⟩,⟨⟨Z644,(R Z4165 u124 124),Z644,Z644⟩,Z1788,Z2642,Z3633⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2773,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4050 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1194,(R (R Z2275 u76 76) u124 124),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u91 Z1590 91),(R u110 Z2473 110),Z3322⟩,⟨(R u7 Z719 7),(R (R Z1844 u44 44) u164 164),Z2658,Z3691⟩,⟨(R (R Z994 u28 28) u148 148),Z2033,Z2796,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4066 u96 96),Z247,Z247⟩,(R (R Z1234 u84 84) u96 96),(R u110 Z2365 110),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z465 u26 26),Z4133,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3388⟩,⟨(R (R Z810 u76 76) u96 96),(R u37 Z1882 37),(R (R Z2698 u84 84) u124 124),Z3824⟩,⟨Z1058,(R u57 Z2076 57),Z2829,(R Z3965 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3987 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1123 u94 94),(R u110 Z2161 110),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z322 71),Z4087,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1472 u157 157),Z2386,Z3226⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),Z4153,(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,Z1751,(R Z2615 u179 179),Z3545⟩,⟨Z877,(R (R Z1931 u46 46) u166 166),Z2758,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),Z2217,Z2911⟩,⟨⟨(R u71 Z366 71),Z4104,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1521 u26 26),Z2427,Z3292⟩,⟨(R (R (R Z674 u16 16) u46 46) u142 142),Z1814,Z2646,Z3644⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1999 71) 101),Z2780,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4054,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,(R (R Z2299 u46 46) u173 173),Z2999⟩,⟨⟨(R u65 Z428 65),Z4120,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1595,Z2488,Z3328⟩,⟨(R u71 Z736 71),Z1854,Z2662,Z3754⟩,⟨Z1028,Z2050,Z2800,(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z285,(R Z4070 u96 96),Z285,Z285⟩,(R u92 (R u90 Z1328 90) 92),(R u110 Z2369 110),(R u57 Z3112 57)⟩,⟨⟨(R u90 Z485 90),(R Z4137 u124 124),(R u90 Z485 90),(R u90 Z485 90)⟩,(R u101 (R u65 Z1692 65) 101),Z2560,Z3420⟩,⟨(R u1 Z823 1),(R u101 Z1889 101),(R u37 Z2706 37),Z3868⟩,⟨(R Z1070 u69 69),(R u121 Z2100 121),Z2834,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3991 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1128 u94 94),Z2188,Z2887⟩,⟨⟨(R u71 Z331 71),Z4091,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2394,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R Z625 u5 5),Z4157,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1755,Z2621,Z3599⟩,⟨(R u90 Z895 90),(R u110 (R u101 Z1936 101) 110),Z2765,Z3919⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4009,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1175 71),Z2221,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z370 71),Z4108,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1556,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R (R Z3312 u96 96) u124 124)⟩,⟨(R (R (R Z678 u16 16) u46 46) u142 142),Z1822,Z2650,Z3661⟩,⟨(R u91 Z958 91),Z2023,Z2786,Z3937⟩⟩,⟨⟨⟨Z155,Z4058,Z155,Z155⟩,Z1202,(R u101 Z2313 101),(R u57 Z3010 57)⟩,⟨⟨Z441,Z4125,Z441,Z441⟩,Z1608,(R u57 Z2499 57),Z3359⟩,⟨(R u71 Z745 71),Z1868,Z2666,Z3811⟩,⟨(R Z1044 u5 5),Z2056,Z2807,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z292,(R Z4074 u96 96),Z292,Z292⟩,(R u92 (R u91 Z1374 91) 92),(R u110 Z2373 110),(R u57 Z3123 57)⟩,⟨⟨Z494,Z4141,Z494,Z494⟩,Z1712,(R (R Z2566 u58 58) u178 178),Z3430⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),(R Z2722 u181 181),Z3898⟩,⟨Z1076,Z2112,Z2847,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3978,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1094,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2859⟩,⟨⟨(R u7 Z311 7),Z4079,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u91 (R Z1393 u89 89) 91),(R u110 Z2378 110),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u91 Z535 91),Z4146,(R u91 Z535 91),(R u91 Z535 91)⟩,Z1729,(R Z2589 u122 122),Z3500⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3907⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3996 u84 84) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1139 7),Z2197,Z2899⟩,⟨⟨(R u7 Z338 7),(R Z4097 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1504,Z2408,Z3254⟩,⟨⟨Z635,(R Z4162 u124 124),Z635,Z635⟩,Z1765,Z2636,Z3610⟩,⟨Z909,Z1958,Z2770,Z3924⟩⟩,⟨⟨⟨Z87,(R Z4014 u124 124),Z87,Z87⟩,Z1189,Z2260,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z401 1),Z4113,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1569,(R u110 Z2464 110),Z3318⟩,⟨(R Z699 u94 94),(R (R Z1839 u44 44) u164 164),Z2655,Z3670⟩,⟨Z989,Z2029,Z2793,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z164,Z4063,Z164,Z164⟩,(R (R Z1229 u84 84) u96 96),(R u110 Z2359 110),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u121 Z2523 121),Z3384⟩,⟨Z799,(R u37 Z1876 37),Z2685,Z3820⟩,⟨Z1053,(R u57 Z2067 57),Z2817,(R Z3960 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3984 u84 84) u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1109,(R u110 Z2148 110),Z2869⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1451,Z2382,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R Z4150 u124 124),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,Z1737,Z2594,Z3506⟩,⟨Z868,(R u37 Z1909 37),Z2754,Z3911⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1151 u151 151),Z2209,Z2908⟩,⟨⟨(R u71 Z363 71),Z4101,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1515,Z2415,(R Z3260 u125 125)⟩,⟨⟨(R Z647 u69 69),(R Z4166 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1791,Z2643,Z3635⟩,⟨Z918,(R u37 (R u7 Z1974 7) 37),Z2776,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4051,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1195,Z2276,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z418 65),Z4117,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u91 Z1591 91),(R u110 Z2475 110),Z3323⟩,⟨(R u7 Z722 7),Z1845,Z2659,Z3696⟩,⟨(R (R Z995 u28 28) u148 148),Z2034,Z2797,(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4067 u96 96),Z267,Z267⟩,(R u57 Z1253 57),(R u110 Z2366 110),(R u57 Z3106 57)⟩,⟨⟨(R u90 Z472 90),Z4134,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u37 (R u1 Z1672 1) 37),Z2537,Z3390⟩,⟨Z811,(R u37 Z1883 37),(R (R Z2699 u84 84) u124 124),Z3825⟩,⟨Z1060,(R u57 Z2080 57),Z2830,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3988 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1124 u94 94),(R Z2167 u122 122),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z327 71),Z4088,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1473 u157 157),Z2388,Z3231⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,Z1752,(R Z2616 u179 179),Z3550⟩,⟨Z880,(R u101 Z1932 101),Z2760,Z3915⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),Z2218,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z367 71),Z4105,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1525 u26 26),Z2430,Z3293⟩,⟨(R (R (R Z675 u16 16) u46 46) u142 142),Z1817,Z2647,Z3645⟩,⟨(R Z942 u27 27),(R u101 (R u71 Z2000 71) 101),Z2781,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1199,(R u110 (R u101 Z2304 101) 110),(R u57 Z3000 57)⟩,⟨⟨(R u65 Z431 65),Z4121,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u91 Z1597 91),(R u57 Z2490 57),Z3351⟩,⟨(R u71 Z739 71),Z1865,Z2663,Z3756⟩,⟨Z1030,Z2051,Z2801,(R Z3952 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4071 u96 96),Z287,Z287⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u110 Z2370 110),(R u57 Z3116 57)⟩,⟨⟨(R u90 Z486 90),Z4138,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3424⟩,⟨(R u1 Z825 1),(R u101 Z1890 101),(R u37 Z2710 37),(R Z3895 u76 76)⟩,⟨(R Z1072 u69 69),(R u121 Z2102 121),Z2837,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3992 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R (R Z2191 u44 44) u171 171),Z2890⟩,⟨⟨(R u71 Z332 71),Z4092,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2395,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z626,Z4158,Z626,Z626⟩,Z1758,Z2624,Z3602⟩,⟨Z897,(R u101 Z1937 101),Z2766,Z3920⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,Z2222,(R u57 Z2923 57)⟩,⟨⟨Z386,Z4109,Z386,Z386⟩,Z1557,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R Z3313 u96 96) u124 124)⟩,⟨(R u110 Z682 110),Z1825,Z2651,Z3663⟩,⟨(R u91 Z961 91),Z2025,Z2788,Z3938⟩⟩,⟨⟨⟨Z158,Z4059,Z158,Z158⟩,Z1205,(R u101 Z2317 101),(R u57 Z3011 57)⟩,⟨⟨Z444,(R Z4126 u124 124),Z444,Z444⟩,(R (R (R Z1627 u16 16) u28 28) u160 160),(R u57 Z2503 57),Z3372⟩,⟨(R u71 Z746 71),Z1869,Z2667,Z3813⟩,⟨(R Z1046 u5 5),Z2057,Z2808,(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z293,(R Z4075 u96 96),Z293,Z293⟩,(R u92 (R u91 Z1375 91) 92),(R u110 Z2374 110),Z3158⟩,⟨⟨Z497,Z4142,Z497,Z497⟩,Z1724,(R (R Z2567 u58 58) u178 178),Z3443⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),(R u101 Z2729 101),(R Z3899 u84 84)⟩,⟨Z1080,Z2117,Z2850,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3979,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1099 u150 150),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2862⟩,⟨⟨(R u7 Z315 7),Z4080,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1447,(R u110 Z2379 110),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨⟨(R u91 Z538 91),Z4147,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1732,(R Z2591 u122 122),Z3501⟩,⟨(R Z859 u89 89),Z1905,(R u101 Z2745 101),Z3908⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3997 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1146 7),Z2200,Z2903⟩,⟨⟨(R u7 Z340 7),(R Z4098 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1509,Z2409,Z3257⟩,⟨⟨Z637,Z4163,Z637,Z637⟩,Z1773,Z2639,Z3613⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1962 7) 37),Z2771,Z3925⟩⟩,⟨⟨⟨Z88,Z4015,Z88,Z88⟩,Z1191,(R (R Z2272 u76 76) u124 124),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z402 1),Z4114,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1574 u27 27),Z2469,Z3319⟩,⟨Z705,(R (R Z1842 u44 44) u164 164),Z2656,Z3689⟩,⟨(R (R Z991 u28 28) u148 148),Z2030,Z2794,(R (R Z3945 u76 76) u96 96)⟩⟩,⟨⟨⟨Z180,Z4064,Z180,Z180⟩,(R (R Z1230 u84 84) u96 96),(R u110 Z2361 110),(R u121 Z3039 121)⟩,⟨⟨Z458,Z4131,Z458,Z458⟩,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u121 Z2525 121),Z3385⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 Z1879 37),(R (R Z2695 u84 84) u124 124),Z3822⟩,⟨Z1054,(R u57 Z2070 57),Z2821,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3985 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1114,(R u110 Z2150 110),Z2875⟩,⟨⟨(R u71 Z320 71),Z4085,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1462,Z2383,Z3211⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4151,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1749,Z2606,Z3519⟩,⟨Z871,(R u37 Z1911 37),Z2755,Z3912⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4003,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1158 71),Z2211,Z2909⟩,⟨⟨(R u71 Z364 71),Z4102,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1516,Z2418,(R Z3261 u125 125)⟩,⟨⟨(R Z651 u69 69),Z4167,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1799,Z2644,Z3639⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),Z2777,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1196,(R u37 Z2291 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z422 65),Z4118,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u91 Z1592 91),(R u110 Z2477 110),Z3324⟩,⟨(R u7 Z723 7),Z1849,Z2660,Z3752⟩,⟨(R (R Z996 u28 28) u148 148),Z2035,Z2798,(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4068 u96 96),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u57 Z1254 57),(R u110 Z2367 110),(R u57 Z3110 57)⟩,⟨⟨(R u90 Z476 90),Z4135,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u37 (R u1 Z1677 1) 37),Z2541,Z3412⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),Z2700,Z3854⟩,⟨Z1064,(R u121 Z2093 121),Z2832,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3989 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1126 u94 94),Z2170,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z328 71),Z4089,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1487,Z2389,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z605,(R Z4155 u124 124),Z605,Z605⟩,Z1753,(R Z2618 u179 179),Z3555⟩,⟨Z883,(R u110 (R u101 Z1933 101) 110),Z2762,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),Z2219,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z368 71),Z4106,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1553,Z2432,Z3298⟩,⟨(R (R (R Z676 u16 16) u46 46) u142 142),Z1818,Z2648,Z3647⟩,⟨(R Z943 u27 27),Z2011,Z2783,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,(R u110 (R u101 Z2307 101) 110),(R u57 Z3001 57)⟩,⟨⟨(R Z436 u89 89),Z4123,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u91 Z1598 91),(R u57 Z2493 57),Z3352⟩,⟨(R u71 Z740 71),Z1866,Z2664,Z3757⟩,⟨Z1032,Z2053,Z2805,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z289,(R Z4072 u96 96),Z289,Z289⟩,(R u92 (R u91 Z1372 91) 92),(R u110 Z2371 110),(R u57 Z3117 57)⟩,⟨⟨(R Z488 u76 76),Z4139,(R Z488 u76 76),(R Z488 u76 76)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3425⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),(R u37 Z2712 37),(R Z3896 u76 76)⟩,⟨(R Z1074 u69 69),(R u121 Z2106 121),Z2841,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3993 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1132 7),(R (R Z2193 u44 44) u171 171),Z2893⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2398,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z628,(R Z4159 u124 124),Z628,Z628⟩,Z1760,Z2627,Z3604⟩,⟨(R u90 Z899 90),(R u101 Z1938 101),Z2767,Z3921⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1183,Z2250,(R u57 Z2924 57)⟩,⟨⟨Z387,Z4110,Z387,Z387⟩,Z1562,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R (R Z3315 u96 96) u124 124)⟩,⟨(R u110 Z685 110),Z1831,Z2652,Z3665⟩,⟨(R Z966 u84 84),Z2026,Z2790,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z160,Z4060,Z160,Z160⟩,Z1206,(R u101 Z2320 101),(R u57 Z3013 57)⟩,⟨⟨Z447,(R Z4127 u124 124),Z447,Z447⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2506 57),Z3373⟩,⟨(R u71 Z749 71),(R u37 Z1873 37),Z2674,Z3816⟩,⟨(R Z1047 u5 5),Z2059,Z2811,(R (R Z3957 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4076 u96 96) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u91 Z1376 91) 92),(R u110 Z2375 110),Z3167⟩,⟨⟨Z500,Z4143,Z500,Z500⟩,Z1726,Z2570,Z3446⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),(R u101 Z2732 101),(R Z3900 u84 84)⟩,⟨Z1087,Z2126,Z2855,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3980 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1103,(R u110 Z2144 110),Z2863⟩,⟨⟨(R u7 Z316 7),Z4082,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1448,(R u110 Z2380 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z541 u76 76),Z4148,(R Z541 u76 76),(R Z541 u76 76)⟩,Z1734,(R Z2592 u122 122),Z3503⟩,⟨Z864,(R u37 Z1906 37),(R Z2748 u125 125),(R Z3909 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3998 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),Z2203,Z2906⟩,⟨⟨(R u7 Z341 7),Z4099,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1510,Z2411,(R Z3258 u125 125)⟩,⟨⟨Z641,Z4164,Z641,Z641⟩,Z1787,Z2641,Z3632⟩,⟨(R Z913 u84 84),(R u37 (R u7 Z1971 7) 37),Z2772,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4016,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1193,(R (R Z2274 u76 76) u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z410 u137 137),Z4115,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1579 u27 27),(R u110 Z2472 110),Z3321⟩,⟨(R u7 Z716 7),(R (R Z1843 u44 44) u164 164),Z2657,Z3690⟩,⟨(R (R Z992 u28 28) u148 148),Z2031,Z2795,(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4065 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R (R Z1233 u84 84) u96 96),(R u110 Z2362 110),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z461 u26 26),Z4132,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1659,(R u121 Z2529 121),Z3386⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 Z1880 37),(R (R Z2697 u84 84) u124 124),Z3823⟩,⟨Z1056,(R u57 Z2074 57),Z2824,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1121,(R u110 Z2156 110),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),Z4086,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1470 u157 157),Z2385,Z3225⟩,⟨⟨(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),Z4152,(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z571 u16 16) u28 28) u44 44) u140 140)⟩,Z1750,Z2613,Z3524⟩,⟨Z876,(R u37 Z1912 37),Z2757,Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1167 71),Z2214,Z2910⟩,⟨⟨(R u71 Z365 71),Z4103,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1520,Z2420,(R Z3263 u125 125)⟩,⟨Z652,Z1813,Z2645,Z3641⟩,⟨Z924,(R u101 (R u71 Z1997 71) 101),Z2778,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4053,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1197,(R u37 Z2294 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4119,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1594,Z2480,Z3327⟩,⟨(R u7 Z725 7),Z1852,Z2661,Z3753⟩,⟨Z1023,Z2049,Z2799,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4069 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1256 u26 26) u27 27),(R u110 Z2368 110),(R u57 Z3111 57)⟩,⟨⟨(R u90 Z483 90),Z4136,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u37 (R u1 Z1678 1) 37),Z2547,Z3415⟩,⟨(R u1 Z819 1),(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37),Z3866⟩,⟨Z1067,(R u121 Z2096 121),Z2833,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3990 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1127 u94 94),Z2185,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z330 71),Z4090,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1494 u89 89) u94 94),Z2392,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R Z620 u5 5),Z4156,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1754,(R Z2619 u179 179),Z3557⟩,⟨(R Z889 u26 26),(R u101 Z1935 101),Z2764,Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2220,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z369 71),Z4107,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1555,Z2435,Z3304⟩,⟨(R (R Z677 u46 46) u142 142),Z1819,Z2649,Z3651⟩,⟨(R u91 Z954 91),Z2022,Z2784,Z3936⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,Z1201,(R u110 (R u101 Z2311 101) 110),(R u57 Z3002 57)⟩,⟨⟨Z440,Z4124,Z440,Z440⟩,(R Z1603 u96 96),(R u57 Z2497 57),Z3353⟩,⟨(R u71 Z742 71),Z1867,Z2665,Z3810⟩,⟨Z1041,Z2054,Z2806,(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4073 u96 96),Z290,Z290⟩,(R u92 (R u91 Z1373 91) 92),(R u110 Z2372 110),(R u57 Z3118 57)⟩,⟨⟨Z493,Z4140,Z493,Z493⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3427⟩,⟨(R Z833 u145 145),(R u101 Z1892 101),(R u37 Z2716 37),Z3897⟩,⟨(R Z1075 u69 69),(R u121 Z2109 121),Z2843,Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3994 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1135 7),(R (R Z2194 u44 44) u171 171),Z2894⟩,⟨⟨Z334,Z4095,Z334,Z334⟩,Z1502,Z2401,Z3245⟩,⟨⟨Z631,Z4160,Z631,Z631⟩,Z1761,Z2632,Z3608⟩,⟨(R u90 Z907 90),(R u110 (R u101 Z1939 101) 110),Z2768,Z3922⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1184,Z2251,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z389 1),(R Z4111 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1563,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),(R (R Z3316 u96 96) u124 124)⟩,⟨(R u110 Z687 110),Z1834,Z2653,Z3666⟩,⟨Z976,Z2027,Z2791,(R (R Z3940 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,Z1212,(R u110 Z2356 110),(R u121 Z3036 121)⟩,⟨⟨Z451,Z4128,Z451,Z451⟩,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3380⟩,⟨(R u71 Z751 71),(R u37 Z1874 37),Z2676,Z3817⟩,⟨Z1050,Z2061,Z2813,(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4077 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 (R u91 Z1377 91) 92),(R u110 Z2376 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z519 u27 27),(R Z4144 u124 124),(R Z519 u27 27),(R Z519 u27 27)⟩,Z1727,Z2571,Z3488⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R u101 Z2736 101),Z3901⟩,⟨Z1089,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2856,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462740 ok2462740)
