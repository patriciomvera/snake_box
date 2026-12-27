import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3440941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 4765294601) (lf 131957033582820)) (node (node (lf 2214731789) (lf 3408225) (lf 2214731789) (lf 2214731789)) (lf 7449468971) (lf 5839167571) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 1572999) (lf 118209782145171) (lf 118209782145171)) (lf 65425170161703) (lf 1008925627905638552) (lf 17114800375)) (node (node (lf 14966579355) (lf 14228652116) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697948) (lf 123709957996704) (lf 1148555359906676926))) (node (node (node (lf 4630683653) (lf 3522871) (lf 4630683653) (lf 4630683653)) (lf 3288637449) (lf 1794253) (lf 1941613)) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (lf 7583703087) (lf 48933972254741) (lf 70926084202545)) (node (node (lf 10404369013426501148690) (lf 1245251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953493657) (lf 68725718605909) (lf 8389615723)) (node (node (lf 123705863938201) (lf 15302516836) (lf 123705863938201) (lf 123705863938201)) (lf 140200686117047) (lf 8634112179769926238370) (lf 3326211))) (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 100344827939109294114897932) (lf 110016382146554406048989228)) (node (node (lf 46732801187861) (lf 3506545) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 47834326425623) (lf 1085498367919390896)) (node (node (lf 18143888236557) (lf 12886310956) (lf 18143888236557) (lf 18143888236557)) (lf 9224227824150620029082) (lf 53332690001951) (lf 16846119099)) (node (node (lf 12013838499) (lf 16644866148) (lf 12013838499) (lf 12013838499)) (lf 565315) (lf 1892455) (lf 3326223))) (node (node (node (lf 42333143932933) (lf 3490133) (lf 42333143932933) (lf 42333143932933)) (lf 130303739125901) (lf 1712209) (lf 139104127393965)) (node (node (lf 117108525670533) (lf 3539325) (lf 117108525670533) (lf 117108525670533)) (lf 6863008549520194945170) (lf 9076798001593970114710) (lf 2023635)) (node (node (lf 846764701413179532) (lf 13893025846) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115557187757) (lf 8265145767599913156766) (lf 70927023825007)) (node (lf 55528894275589) (lf 97926681115943859833552900) (lf 9076870067985174806694) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 7046995977) (lf 1925227)) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (lf 11879702695) (lf 5839151123) (lf 140203773485287)) (node (node (lf 10268893333) (lf 15301640199) (lf 10268893333) (lf 10268893333)) (lf 11437512780695877238806) (lf 6241869851) (lf 17114783975)) (node (node (lf 53328528793629) (lf 15436611686) (lf 53328528793629) (lf 53328528793629)) (lf 34638576148511) (lf 6913040483) (lf 70927023841377))) (node (node (node (lf 10000375941) (lf 3522875) (lf 10000375941) (lf 10000375941)) (lf 1333122667527847944) (lf 1925339) (lf 59930565189677)) (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 7583703057) (lf 12544200348022960848916) (lf 111225898279995991999184944)) (node (node (lf 120407060603027) (lf 14228324436) (lf 120407060603027) (lf 120407060603027)) (lf 105565331554456) (lf 53332555767837) (lf 8523833435)) (node (node (lf 106113677861009) (lf 126458065109076) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309471) (lf 13134550210374361710628) (lf 3482023))) (node (node (node (lf 1140924421) (lf 3195211) (lf 1140924421) (lf 1140924421)) (lf 102816082649251) (lf 15906480325) (lf 139104127639781)) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 103367511405016791359471638) (lf 974947)) (node (node (lf 85837127663781805736280084) (lf 13087703092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 105784551419033653416149022) (lf 14020102025499227553884)) (node (node (lf 15235113123) (lf 16644964464) (lf 15235113123) (lf 15235113123)) (lf 1614019) (lf 108203214782563847118798918) (lf 3178773))) (node (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 7584096337) (lf 9298240007367613317292)) (node (node (lf 7822230220957885309074) (lf 3441023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1387141674136125476) (lf 6510288983) (lf 2056371)) (node (node (lf 2080595991) (lf 131953610063926) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 1843297) (lf 69827243663423)) (node (lf 99517413499013) (lf 125908377182341) (lf 7047274597) (lf 3359011)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (lf 1035927981061849222) (lf 12101532535097922191368) (lf 7181459499)) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 14698602707) (lf 9372026984762365821102)) (node (node (lf 14563877013) (lf 2031623) (lf 14563877013) (lf 14563877013)) (lf 12819292311) (lf 16846151899) (lf 16577781943)) (node (node (lf 88521357631641) (lf 17047224446) (lf 88521357631641) (lf 88521357631641)) (lf 69823216672815) (lf 6913024035) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (lf 32438613270563) (lf 6241787981) (lf 62129722662957)) (node (node (lf 12013723795) (lf 3244399) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 120409073901723) (lf 15436284006) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550665770) (lf 51132995575837) (lf 17114833147)) (node (node (lf 8265006124671624741008) (lf 125358687682646) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371810785588483047582) (lf 130307766132901) (lf 3547567))) (node (node (node (lf 79174032212100) (lf 3342667) (lf 79174032212100) (lf 79174032212100)) (lf 1417261) (lf 663631) (lf 132507057823949)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 119311441649815) (lf 1007699)) (node (node (lf 88521223397517) (lf 126455917625396) (lf 88521223397517) (lf 88521223397517)) (lf 33539064438813) (lf 140202833862875) (lf 14020102025498287898684)) (node (node (lf 3557072931) (lf 17047683198) (lf 3557072931) (lf 3557072931)) (lf 1613893) (lf 131407277777095) (lf 3326231))) (node (node (node (lf 918828892453707908) (lf 3359067) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486540) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 30238650327059) (lf 3211649) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136010772) (lf 119311441764505) (lf 1126035161941164210)) (node (node (lf 6375596055) (lf 12886425658) (lf 6375596055) (lf 6375596055)) (lf 139101174472885) (lf 106390194929471084095471648) (lf 115457138711704186634616894)) (node (lf 810742502000967812) (lf 1630279) (lf 7584161893) (lf 3375401)))) (node (node (node (node (lf 872488965) (lf 3408183) (lf 872488965) (lf 872488965)) (lf 7046750245) (lf 876621) (lf 15906726059)) (node (node (lf 14027071633) (lf 3506533) (lf 14027071633) (lf 14027071633)) (lf 16040583343) (lf 1744981) (lf 62129856946281)) (node (node (lf 32437673631771) (lf 12080840756) (lf 32437673631771) (lf 32437673631771)) (lf 16711606453) (lf 1126021967331868826) (lf 16712016089)) (node (node (lf 123705863954585) (lf 16107724912) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405495) (lf 15369789603) (lf 3252619))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 5167947789) (lf 68726792429645)) (node (node (lf 29139004465171) (lf 3408241) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607889) (lf 117112082825364) (lf 132507057660081)) (node (node (lf 981886983952629915) (lf 17046896766) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911211163) (lf 1826911) (lf 17114816747)) (node (node (lf 2886000675) (lf 138553498501216) (lf 2886000675) (lf 2886000675)) (lf 12953559217) (lf 1062977070778040484) (lf 3211535))) (node (node (node (lf 15944059559941) (lf 3375445) (lf 15944059559941) (lf 15944059559941)) (lf 90673421238059478307651620) (lf 1712335) (lf 132507057627309)) (node (node (lf 99516071190661) (lf 3416479) (lf 99516071190661) (lf 99516071190661)) (lf 12282388643) (lf 8191327264458147414166) (lf 679987)) (node (node (lf 720662262378037388) (lf 102266795671606) (lf 720662262378037388) (lf 720662262378037388)) (lf 68723570810925) (lf 140202833862815) (lf 16980590780)) (node (lf 6778363941) (lf 5704818693) (lf 9076870068535266394278) (lf 3326235))) (node (node (node (lf 1433759) (lf 3244383) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 1080987069898670284) (lf 110620845065368920025317422)) (node (node (lf 118207768879251) (lf 12214255623) (lf 118207768879251) (lf 118207768879251)) (lf 846776247694688404) (lf 136904298930389) (lf 8523800631)) (node (node (lf 12819112095) (lf 1572931) (lf 12819112095) (lf 12819112095)) (lf 103915996946589) (lf 123710025113761) (lf 140204578693311)) (node (lf 1368103) (lf 1035941177349128326) (lf 132506789404901) (lf 3522857))))) (node (node (node (node (node (lf 1106053) (lf 3457325) (lf 1106053) (lf 1106053)) (lf 6912663591) (lf 5436399625) (lf 136355080093924)) (node (node (lf 5435957261) (lf 3440993) (lf 5435957261) (lf 5435957261)) (lf 4228243495) (lf 6107603027) (lf 140203907735783)) (node (node (lf 6715326495144419672198) (lf 1105987) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579116744491030) (lf 1117012018962530456) (lf 16712130791)) (node (node (lf 14966579351) (lf 14362869846) (lf 14966579351) (lf 14966579351)) (lf 9298023808193998979228) (lf 1013431976446263456) (lf 1148553160883421374))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (lf 1333091880531165192) (lf 1925325) (lf 62129722712165)) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (lf 3288702993) (lf 12544200349672429731908) (lf 62129856716849)) (node (node (lf 102815008792731) (lf 1597592) (lf 102815008792731) (lf 102815008792731)) (lf 16711688373) (lf 68725718605853) (lf 8389615707)) (node (node (lf 106113677893777) (lf 16107823216) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117039) (lf 1876069) (lf 3350935))) (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 14027432133) (lf 132507057873125)) (node (node (lf 46732801122309) (lf 3539313) (lf 46732801122309) (lf 46732801122309)) (lf 3557187619) (lf 52232641372183) (lf 1085498367650955440)) (node (node (lf 51129237069845) (lf 16644407340) (lf 51129237069845) (lf 51129237069845)) (lf 9224227824150619963546) (lf 69825498701855) (lf 9372081034554964132026)) (node (node (lf 15235063971) (lf 139653278580836) (lf 15235063971) (lf 15235063971)) (lf 581699) (lf 61029942616103) (lf 3490065))) (node (node (node (lf 42334217805837) (lf 3539285) (lf 42334217805837) (lf 42334217805837)) (lf 103915728511141) (lf 6510223437) (lf 9298240007368016167084)) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 1777753) (lf 2023603)) (node (node (lf 2214846487) (lf 116560447045686) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 9371954918371161129118) (lf 70927023824959)) (node (lf 99517413499043) (lf 125908377247941) (lf 1908841) (lf 3178785)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 7047159817) (lf 7449976939)) (node (node (lf 5436088337) (lf 3228003) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 14430150867) (lf 140203773452463)) (node (node (lf 10805780631) (lf 15301927012) (lf 10805780631) (lf 10805780631)) (lf 11437512784544503480342) (lf 6376087579) (lf 17114783959)) (node (node (lf 53328528777233) (lf 16107700336) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705591) (lf 7181475939) (lf 70927023743073))) (node (node (node (lf 11074117765) (lf 3211583) (lf 11074117765) (lf 11074117765)) (lf 1333122667527831560) (lf 1053962173398220994) (lf 68726792478765)) (node (node (lf 10403094675) (lf 3244397) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795126800) (lf 12544200349672429617172) (lf 111225344864161882050265136)) (node (node (lf 120409073885339) (lf 14362542166) (lf 120409073885339) (lf 120409073885339)) (lf 136351657132184) (lf 68725987057741) (lf 8523833403)) (node (node (lf 123705863905425) (lf 131955623329876) (lf 123705863905425) (lf 123705863905425)) (lf 140200551866551) (lf 13134568224772871192612) (lf 3490053))) (node (node (node (lf 73733) (lf 3244363) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 13758931085) (lf 130307900350637)) (node (node (lf 117108257235091) (lf 3473779) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 103367511432038389123694614) (lf 974931)) (node (node (lf 85837127663780156267462668) (lf 13893009460) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 33539064504365) (lf 105785658228184424664121374) (lf 14020102025499227553852)) (node (node (lf 8338730055520019054755) (lf 138554572243056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1630403) (lf 108203214782563847118798886) (lf 3211543))) (node (node (node (lf 112710479093893) (lf 3473751) (lf 112710479093893) (lf 112710479093893)) (lf 6936768500368374268044) (lf 6510223377) (lf 1957999)) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136125460) (lf 6510288981) (lf 1859795)) (node (node (lf 4228112411) (lf 16644489270) (lf 4228112411) (lf 4228112411)) (lf 139100906021037) (lf 106390194929471084095537232) (lf 69826438225983)) (node (lf 125906229502117) (lf 954875284410613892) (lf 7584161895) (lf 3391779)))) (node (node (node (node (lf 1597603) (lf 3506485) (lf 1597603) (lf 1597603)) (lf 1035927981531652230) (lf 12101532535098593296392) (lf 109412288176133265261609002)) (node (node (lf 11879456905) (lf 3391845) (lf 11879456905) (lf 11879456905)) (lf 16040452267) (lf 14430134419) (lf 9372026984762097385646)) (node (node (lf 14563877001) (lf 2031751) (lf 14563877001) (lf 14563877001)) (lf 105015642841255) (lf 14967070875) (lf 16577650871)) (node (node (lf 106113677910173) (lf 15301640259) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (lf 58826892337187) (lf 7315529805) (lf 68727060930637)) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 118761551708356) (lf 132507192107217)) (node (node (lf 120409073868947) (lf 16107372656) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 68725718556701) (lf 16980599019)) (node (node (lf 1335331) (lf 16644751446) (lf 1335331) (lf 1335331)) (lf 12953575613) (lf 128108474179749) (lf 3178765))) (node (node (node (lf 83572078723204) (lf 3440973) (lf 83572078723204) (lf 83572078723204)) (lf 59926672416811) (lf 647239) (lf 132507057823917)) (node (node (lf 86321931657349) (lf 3219847) (lf 86321931657349) (lf 86321931657349)) (lf 12148170915) (lf 122609976631447) (lf 1007667)) (node (node (lf 86322065875085) (lf 131953475846196) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860077) (lf 123710025195679) (lf 139105067180221)) (node (lf 6778298403) (lf 5704884293) (lf 131407277777063) (lf 3244315))) (node (node (node (lf 9961593105864873607174) (lf 3490139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709974640019669132) (lf 123709085556881) (lf 62129856897071)) (node (node (lf 47832446984211) (lf 1245191) (lf 47832446984211) (lf 47832446984211)) (lf 99517816152213) (lf 136904298930391) (lf 2023543)) (node (node (lf 6375858207) (lf 13087752250) (lf 6375858207) (lf 6375858207)) (lf 106115557073053) (lf 106390194929471083827036192) (lf 115457138711704186097745982)) (node (lf 1026919682631049378) (lf 6912925767) (lf 7584161893) (lf 3408169)))) (node (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (lf 3288653833) (lf 876635) (lf 16040943787)) (node (node (lf 14027202705) (lf 3539301) (lf 14027202705) (lf 14027202705)) (lf 8781505959783715651750) (lf 48933972369477) (lf 70926084202605)) (node (node (lf 32437539397651) (lf 12215058486) (lf 32437539397651) (lf 32437539397651)) (lf 12953510041) (lf 53332555817045) (lf 136905708339416)) (node (node (lf 123708011454623) (lf 2031683) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 15772475619) (lf 3260675))) (node (node (node (lf 319495) (lf 3375433) (lf 319495) (lf 319495)) (lf 10994736881380318609451) (lf 7315628109) (lf 68726792429613)) (node (node (lf 46731190509587) (lf 3441009) (lf 46731190509587) (lf 46731190509587)) (lf 1080969475564880016) (lf 118761551593620) (lf 1085498367919587536)) (node (node (lf 981886983952621714) (lf 12886179868) (lf 981886983952621714) (lf 981886983952621714)) (lf 138001528610971) (lf 53332690034775) (lf 17114816731)) (node (node (lf 87650737709102135901454371) (lf 139653010145376) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12953559201) (lf 1044961022799544484) (lf 3244303))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (lf 90673421238059478307602444) (lf 1695943) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 3441021) (lf 117108257235077) (lf 117108257235077)) (lf 12282388627) (lf 9076798002144061571222) (lf 13651140118577370775602)) (node (node (lf 846764701413228692) (lf 12886392886) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570810909) (lf 140202699612375) (lf 139105000063164)) (node (lf 3557072901) (lf 6778560517) (lf 8781695141208057757862) (lf 3391773))) (node (node (node (lf 927837191354318982) (lf 3277151) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 1008921229322190992) (lf 110621361578709332567638062)) (node (node (lf 118208171548823) (lf 12214919222) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 123709622493337) (lf 7986798679)) (node (node (lf 14966595743) (lf 1597632) (lf 14966595743) (lf 14966595743)) (lf 139100905971869) (lf 123709958062288) (lf 1148555360443678942)) (node (lf 3691307043) (lf 8486466157489704943750) (lf 136904835916005) (lf 3195179))))) (node (node (node (node (node (lf 1204357) (lf 3522861) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 5436383241) (lf 136355549880550)) (node (node (lf 2214731785) (lf 3473761) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 5704933395) (lf 132507192058031)) (node (node (lf 7895918115861830975622) (lf 1597575) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437512784544503578662) (lf 1794139) (lf 16712130775)) (node (node (lf 14966841503) (lf 15033958496) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 123709555343520) (lf 9408965512754617893054))) (node (node (node (lf 78582687194285503361908741) (lf 3391803) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1333122667527847972) (lf 1794243) (lf 68727060930667)) (node (node (lf 5570224147) (lf 3506535) (lf 5570224147) (lf 5570224147)) (lf 7583703085) (lf 12544200349672429731860) (lf 62129722499121)) (node (node (lf 120407194837147) (lf 1245263) (lf 120407194837147) (lf 120407194837147)) (lf 16711590041) (lf 53332555767885) (lf 8389615675)) (node (node (lf 123705863938193) (lf 2031695) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117023) (lf 13134568226422340206660) (lf 3449251))) (node (node (node (lf 1630343) (lf 3539273) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 15906513101) (lf 139104396091627)) (node (node (lf 10182981046450943836164) (lf 3359091) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3557187603) (lf 103367511432038939215151174) (lf 1085497268139327664)) (node (node (lf 51131384602653) (lf 100067638165556) (lf 51131384602653) (lf 51131384602653)) (lf 9224218816401005428890) (lf 69825364451415) (lf 2072701)) (node (node (lf 11476983971) (lf 131956831289446) (lf 11476983971) (lf 11476983971)) (lf 680003) (lf 61029808365639) (lf 3358995))) (node (node (node (lf 9887797112474236461060) (lf 3359063) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304007577765) (lf 7583965261) (lf 8855504637150434525356)) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834773) (lf 53332287348821) (lf 2056419)) (node (node (lf 4228128799) (lf 125356540198966) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 9371954918370892693662) (lf 70927023726655)) (node (lf 125905692565667) (lf 117111747289221) (lf 62129454243941) (lf 3211553)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (lf 819750800901554310) (lf 12101532535098593296452) (lf 7315742763)) (node (node (lf 82209907429036952849055752) (lf 3260771) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040468655) (lf 14698586323) (lf 9372026984762366017742)) (node (node (lf 10805780629) (lf 16107044871) (lf 10805780629) (lf 10805780629)) (lf 93696104730988573316399126) (lf 104576584825608357357961242) (lf 17114783927)) (node (node (lf 1297054836638056464) (lf 2031808) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 69823216705583) (lf 6778806307) (lf 70926889525345))) (node (node (node (lf 13221601413) (lf 3244351) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 1679437) (lf 68727060930661)) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 119311307530437) (lf 111225898279995991730552880)) (node (node (lf 102815008776339) (lf 15033630816) (lf 102815008776339) (lf 102815008776339)) (lf 136352328220824) (lf 68725987057693) (lf 8255266875)) (node (node (lf 123708011454617) (lf 16644735060) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866543) (lf 13134568226422339960868) (lf 3514795))) (node (node (node (lf 139273) (lf 3260747) (lf 139273) (lf 139273)) (lf 1053937981860438178) (lf 15906480269) (lf 139104127639725)) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 119311441748167) (lf 974899)) (node (node (lf 85837127663781805736230924) (lf 117659824472116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064504349) (lf 105785658223678075989245982) (lf 14020102025499227422780)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 1728707) (lf 108203214755541699262988326) (lf 3227927))) (node (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 7583965201) (lf 62129856929895)) (node (node (lf 7822230220957885309060) (lf 3506559) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1387137825643986964) (lf 123709622509781) (lf 1859763)) (node (node (lf 6375596059) (lf 138550679928886) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 106389051217826615441096736) (lf 115457138711704186634747998)) (node (lf 125905692565637) (lf 1026932878448541828) (lf 7584161895) (lf 3211559)))) (node (node (node (node (lf 873787397950718084) (lf 3522869) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288653861) (lf 12101532535098593280008) (lf 16040960235)) (node (node (lf 14026940553) (lf 3424613) (lf 14026940553) (lf 14026940553)) (lf 12819226791) (lf 14698569875) (lf 9372022478413690945710)) (node (node (lf 7969714099905612644488) (lf 10470227996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653868811560468630) (lf 14698569883) (lf 16712130793)) (node (node (lf 123705863954589) (lf 15302418532) (lf 123705863954589) (lf 123705863954589)) (lf 11732412989545260630046) (lf 15504023779) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58827831877675) (lf 6241755205) (lf 68727060930605)) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607917) (lf 118761551708308) (lf 132507192107185)) (node (node (lf 837756402579759250) (lf 2031768) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178115550791936065562) (lf 68725718491165) (lf 16980599003)) (node (node (lf 2617548835) (lf 131956428636256) (lf 2617548835) (lf 2617548835)) (lf 12953575601) (lf 130307497435301) (lf 3244301))) (node (node (node (lf 83572548509830) (lf 3457357) (lf 83572548509830) (lf 83572548509830)) (lf 59926672416781) (lf 778319) (lf 139104396091597)) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 122609976533143) (lf 811091)) (node (node (lf 103914654638229) (lf 16644472884) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860061) (lf 140202833862871) (lf 16980590828)) (node (lf 55528894275619) (lf 6778626117) (lf 128108608413863) (lf 3277083))) (node (node (node (lf 1302673) (lf 3277149) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 132505178579089) (lf 69826572574767)) (node (node (lf 47832447049751) (lf 1245319) (lf 47832447049751) (lf 47832447049751)) (lf 12685058197) (lf 123709622509721) (lf 8523800679)) (node (node (lf 86441664369572614550798358) (lf 13893058618) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472877) (lf 106390194929469984315408416) (lf 115457138711701987074490430)) (node (lf 1026919682161262724) (lf 98531217821735768159698950) (lf 860261) (lf 3424553)))) (node (node (node (node (lf 1409392645) (lf 3473719) (lf 1409392645) (lf 1409392645)) (lf 7046832167) (lf 12175328519692063703106) (lf 16846250155)) (node (node (lf 7674638256168252833928) (lf 3359079) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1450033) (lf 51132995625029) (lf 62129856946257)) (node (node (lf 50031738724379) (lf 12483493946) (lf 50031738724379) (lf 50031738724379)) (lf 16711688375) (lf 68725987057755) (lf 2056315)) (node (node (lf 88521223381137) (lf 2031811) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405471) (lf 15504007331) (lf 3285391))) (node (node (node (lf 581639) (lf 3408201) (lf 581639) (lf 581639)) (lf 10994736881380318601250) (lf 6241755149) (lf 59930162339885)) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 1761367) (lf 1085498367919587504)) (node (node (lf 1286173) (lf 16644276252) (lf 1286173) (lf 1286173)) (lf 7010609527555859234970) (lf 69825498701915) (lf 17114816699)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 869299194305052832) (lf 1062975421309026468) (lf 3260687))) (node (node (node (lf 42334217707533) (lf 3424597) (lf 42334217707533) (lf 42334217707533)) (lf 97318390292621) (lf 1827023) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 3473789) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 9076770979996205891734) (lf 2056439)) (node (node (lf 846764701413228684) (lf 12214362166) (lf 846764701413228684) (lf 846764701413228684)) (lf 68723570745373) (lf 140202699612319) (lf 16980476092)) (node (lf 6778429477) (lf 55531042086981) (lf 9076843046387410583718) (lf 3473693))) (node (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 1080978823360118928) (lf 110621361574202983892762670)) (node (node (lf 118209782161559) (lf 12483354682) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680295) (lf 136903762026649) (lf 7986798647)) (node (node (lf 10671579287) (lf 1572943) (lf 10671579287) (lf 10671579287)) (lf 139100905906333) (lf 1013431976446263456) (lf 1148555360443678910)) (node (lf 6912532515) (lf 5436399685) (lf 136905372803303) (lf 3309867))))) (node (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 5973254153) (lf 136355549880548)) (node (node (lf 3288473609) (lf 3490145) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 6107619411) (lf 140203907735727)) (node (node (lf 7896026205551422750854) (lf 1695879) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437512784544503578646) (lf 6376104027) (lf 16712130743)) (node (node (lf 1318945) (lf 15302393956) (lf 1318945) (lf 1318945)) (lf 34638576148527) (lf 1859683) (lf 70927023841393))) (node (node (node (lf 13221568645) (lf 3440955) (lf 13221568645) (lf 13221568645)) (lf 1333122666856742920) (lf 1925315) (lf 68726792478821)) (node (node (lf 82814444134824463330082835) (lf 3539303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672337) (lf 12544182333624451366932) (lf 111225898279995991999184976)) (node (node (lf 102814874558611) (lf 1695896) (lf 102814874558611) (lf 102814874558611)) (lf 16711688345) (lf 68725987057749) (lf 8523833451)) (node (node (lf 123708011454621) (lf 2031823) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309487) (lf 13134568226422340206628) (lf 3457285))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 14027432077) (lf 132507057873069)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 103367511432038939215151126) (lf 1007735)) (node (node (lf 85837127537679366701088780) (lf 12886376500) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9224227823600260169882) (lf 69825364418591) (lf 68726792364093)) (node (node (lf 12013854883) (lf 16644882534) (lf 12013854883) (lf 12013854883)) (lf 811075) (lf 61029808136231) (lf 3490067))) (node (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (lf 130304812884133) (lf 62128917192781) (lf 9298226494919463764140)) (node (node (lf 6641530511650192507012) (lf 3408255) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 5973401685) (lf 2056403)) (node (node (lf 6375612447) (lf 126456051843126) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 9371950412022486253726) (lf 69827243663455)) (node (lf 125906229436579) (lf 125907840311429) (lf 7047274597) (lf 3277089)))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 12101532530699875680264) (lf 7449960491)) (node (node (lf 9731940489) (lf 3342691) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 14295916691) (lf 8855513644349823500462)) (node (node (lf 10268876937) (lf 16107233392) (lf 10268876937) (lf 10268876937)) (lf 12282388647) (lf 14967070931) (lf 16577781975)) (node (node (lf 1297089471455674384) (lf 16913006716) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 69823216705567) (lf 7181492323) (lf 1729453183866896480))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (lf 32438747504683) (lf 5436448837) (lf 62129722662989)) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 117112149942421) (lf 111225898279994892218925104)) (node (node (lf 120407194820755) (lf 15302066276) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 68725718556749) (lf 8255135803)) (node (node (lf 123708011454609) (lf 138552693194836) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866527) (lf 130307766132933) (lf 3522821))) (node (node (node (lf 84122371432581) (lf 3293515) (lf 84122371432581) (lf 84122371432581)) (lf 1053944579064422562) (lf 1062963875027648652) (lf 139104396091621)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 122610110881991) (lf 1007715)) (node (node (lf 88521223397525) (lf 125356405981236) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860085) (lf 123710025195735) (lf 14020088513050138345532)) (node (node (lf 3020202019) (lf 16913465468) (lf 3020202019) (lf 3020202019)) (lf 1859779) (lf 108203214782563847118569510) (lf 3277079))) (node (node (node (lf 918828891648401540) (lf 3539287) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707655931444491223180) (lf 62128917192721) (lf 69826572574827)) (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 136903762043093) (lf 1728691)) (node (node (lf 4228112407) (lf 139650191573046) (lf 4228112407) (lf 4228112407)) (lf 106115557138589) (lf 106390194929471084095537184) (lf 115457138711704186634747966)) (node (lf 125906229436549) (lf 1026937276495052932) (lf 860263) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (lf 2617548809) (lf 745549) (lf 16846266603)) (node (node (lf 11879587985) (lf 3457381) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 8043744303020015894674) (lf 1974385)) (node (node (lf 1269787) (lf 11543969836) (lf 1269787) (lf 1269787)) (lf 12953510069) (lf 16846119067) (lf 16712130777)) (node (node (lf 106113677910169) (lf 16107044931) (lf 106113677910169) (lf 106113677910169)) (lf 11732696719070832476190) (lf 15772459235) (lf 3227907))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (lf 58827831894059) (lf 7315497029) (lf 62129722466349)) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (lf 132503030833297) (lf 972894631594852500) (lf 132507192074417)) (node (node (lf 981871590655615122) (lf 16912679036) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 105180088500219139439820828) (lf 16980598971)) (node (node (lf 2885984291) (lf 16644833376) (lf 2885984291) (lf 2885984291)) (lf 12953575585) (lf 1062977070778040516) (lf 3162383))) (node (node (node (lf 1155085) (lf 3490125) (lf 1155085) (lf 1155085)) (lf 90671650296583557193433100) (lf 909391) (lf 139104396091565)) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 9076798002144061571270) (lf 811059)) (node (node (lf 6936696433977169445004) (lf 139650057355316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33538661785629) (lf 123710025162911) (lf 139105000063164)) (node (lf 3557138469) (lf 6778691653) (lf 9076870068535266394310) (lf 3293467))) (node (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 132506252353681) (lf 69826438324327)) (node (node (lf 10256777031044682629126) (lf 12080701492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12148056213) (lf 136903762043033) (lf 8523800663)) (node (node (lf 10805829787) (lf 16644522042) (lf 10805829787) (lf 10805829787)) (lf 139101174472861) (lf 123710025179345) (lf 115457101795695841518534718)) (node (lf 1026919682631049348) (lf 963883583311200390) (lf 925801) (lf 3457321)))) (node (node (node (node (lf 2483200005) (lf 3506487) (lf 2483200005) (lf 2483200005)) (lf 7046750217) (lf 1679555) (lf 9224444023324234498218)) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (lf 3288719405) (lf 46734814781461) (lf 62129856946225)) (node (node (lf 10404368998033204142098) (lf 1573016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711606425) (lf 53332555816989) (lf 8523849851)) (node (node (lf 106113677893785) (lf 16912449603) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117051) (lf 15772442787) (lf 3293443))) (node (node (node (lf 1122439) (lf 3424585) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 7315496973) (lf 68726792233005)) (node (node (lf 29139004465157) (lf 3482023) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 52232641470487) (lf 8892402629997261095088)) (node (node (lf 18143888236565) (lf 102266124582956) (lf 18143888236565) (lf 18143888236565)) (lf 9224227824150620029098) (lf 69825498701911) (lf 16846250171)) (node (node (lf 11476967587) (lf 131956697071716) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 1062977070777794724) (lf 3293455))) (node (node (node (lf 24740957888517) (lf 3473749) (lf 24740957888517) (lf 24740957888517)) (lf 103915460059301) (lf 1958095) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 3506557) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 9076798002144061472918) (lf 2023651)) (node (node (lf 846763051944411276) (lf 13087719478) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115557187765) (lf 140202699579551) (lf 2089087)) (node (lf 55528894341157) (lf 55531042021381) (lf 9076870068535266164902) (lf 3490077))) (node (node (node (lf 1140957193) (lf 3375457) (lf 1140957193) (lf 1140957193)) (lf 4228243499) (lf 1728595) (lf 132507192090855)) (node (node (lf 100615985488019) (lf 1572871) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 136904298930329) (lf 7986667575)) (node (node (lf 12819095707) (lf 1695936) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 123709958062240) (lf 1148555360443547838)) (node (lf 3691372583) (lf 5973270597) (lf 136905372803301) (lf 3326251))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba25c8c2bf14191e0e06089148f031e0c36e8780971f1b242d34b8d822e055a5c5c74d0da2128a5c4c4690d5d2e1e36686cb16d12e1640782ea95a716545b9480f901e2b4c3a64b8381de14e426d4b818c3609325bfc12702b52df6160834f05dd2dee243853b09892de638f87890ee12dde033819d02c12dd6060818c96e71c2434185d694cb1c242ce86f090d329944344b718dba19543aa4b6f89ba137c248856296db27bc46a4b6b93de1fc25b4c2eb143212925b3c72516cb14b43a6485190a210721b3c2d106ce0be25b1c1dd0be608aa5b0c5890bd22bcc59285a696bf18843ad4b5d857e0c225adc6e109652d662358412969f2d3c55f874c96af0d3c5424b558da61b5c3a78b53912e169a5a8c58f0b22277a5a7c52709492d3636884a496970afc4174b4983ba2d1e15f82ec93f70d3c4fd4b2387ae2c8a538c2ed0db212923fbca710fed2d163a78abf09492d0e3a58b41946e1aba59fc3f30b992cf615982ad00f529fe2d2889794fe225a59dc62d0e951ee63dc80729673110c3624b3789e212ca599c6e716652cd637384b3022212e2599c5851663110c2594b2f830204ea596c06d04e51ea63d487f6965703e405a4b29888a1d723fac8cf0fe92c9e2fc85b89097212c20e4b2591261fca591c5890b492c861eb85f10b592c7e0608b1d8a522c5a58dc5a90daa129a58bc4eb162d2c6658789d094c70f5c5314b1787ae12aa58ac3770eb92c4e3988b1193a22644587c32712712c361e884aa96170dd43ae4b0986ee067c3ae8b07889a058243ac3e30b79213643a879d883a1e744264b0580da09d2581c1ff070e0c12580c6e50ea91e9640788110f4a1ea446d88970e9e1b3c2d34aff89ee295257ec34b0582283250ac19914292bee2fb846908252be637e820306092bde0ee85ac95eb169c367874a95e717a4101822495e31bc41a3848d02fa04da432c2030bde089a0fbc8e510c907ce0f9800703ed20be1ac82e88f931ef4459882e8f23025c03d40c5800203143c888d10f912bbe24684b895db0dc43ac4aeb8cfe166c2eb4ae98a9e124426b4ae7839a0ba2572c48d0965238e47188e510152b8e32185970b6d2b8606d84b695bf1b943be4a8b8e622a2a423c2b9056201ea3c9c793108e107256ec5890b4d2b6e469879495b31c7c3a54ad785820d3c1778ad593fa1d2a569c8cf11b52b4630a869105320a4c19f4a9f8eba1d643228655153d2b3e0c085130ac51dd624084c68ee71dd43638772959b1cac1984acb8d9a1b4c3b84ac98d9e1b4c563c5a9158b279c1744ac392aa07744e04ac1833e06844c24abf91b62176467885c957b1be41c5830695771b4c3a647df8fbe01ec09183a906811f7e11f87de957319c43534ab78b3216e255ac84908391f7e1d3833e8f5b1eb43ef4ab3875a0ebc03d4ab1930e193c4c54aaf8aaa1c2c3bf4aad84860d12555c0d71553122c25a4a77873629da553c53f0ee12a961b687589547095c12d860d04792a863988758953f1cd42154a9d86ee1d6254dca3511a92a661d183a500f5292e3c685270ae92276525889c952f1c0438d4a958b2a16da549c1e305f11f6e46c87da952318843aa4a8f88921d52546c7310ea92a2e341877c95131cf41a34a878e3e18ec3a54a858e4a1d321fdc7030e0a0fea541c6df0b712a0636e834094df096c537874a94ff22fc46e4a7d87421c343be4a7b85da29e64f385a894ef0e7403d4a75912e22fc42f4a73851605e403d4a718f522042537c8dd100722fc4014a6d8d5e16b4535c8b9112723644494a698cae1d5a533c48d096929963d2888294af1bac2cc8a57096d298e24084a694c31c2c26d4a5f8d0624e252ec35b0a661d3a52dc5a90b12262251dca3b101d25ce06889729477233c400485b9476216a52cc65d0ead1fee46987fa94af032c00a4973891e02d244ac8cf112923f64b988fd0029295638185fb0e35294e3b68a51946a21fa527c8170fe129360c081369497239445b4a4987161dc2523c073083a1ee44698848895b1bac25685ba948b17fc38d4a4388921d72520c4f9096928fe3988756910f22244434a3d8ade235e46b8a3b91b2220251cc48b09b928de4fb88b8914328d445b4821919e22823d8c7b1104128d647288e29467228446788e894631cdc3784a2f913a172a516c17d015e040a515c5950bb128a6474881b919e206a513c8e9144b233c4344a23891a1bc2510c2030b95287e32982b704ea024436248158f62205250ec48b09ad286e310874a943321844094a178196123c25a4a15835601ea462c8c50db5284e07182f894231bf42e586d7061120e603382748f8320e43d1c0730f461f02507c06700f528360eb82e894170d64504c1df05d1281e2ff8a0683d7194c0f585b8940f194c2dc4a0583ba0ba2501c2c114031d3c4ffc2eb13fb276c46d48618f5a21824fdc2c105d527e613a8271037e093a4fbc8d911ad27d624a86f093e71bf42c481d90406169c2e589f1912227be472889c902f239440b49ed829a052402f811b023227ae00080730f2a234c3dc479980021e5e3cc879693d3169c4f3c81113cb22fc44b49e3857e0baa4f0c8d910b5277e000841d0f2e233442549dd86e21d5a4edc7a5101d2766392874a901b236440649d7834a065403d49d5837e0934213c4270029081610286730b95274e26386d9060d) (ReplayFast.packedGroup 6 0x1cd4199811702b60574014844d002203aa4bac92706ea2fb247ec97511f92fde3188b2097eb1b943bd48fd97e223f25f6cbf117d92fce307800180021ff411c4bf18eb21d7439987350cc200225f7c7590eba1ccc39a866117892fb63ac875d0e661cd43308beb8026004443648fd8eb21d7439987350cc2004c00888fc97d328d4395876f0cd617842c382b697cf21ec23d4bc58026004442b4ba5845e27aa5a8c2a50d5d1f063fa88ba88a7114c3e083c295af17ec2ca8ad18b7616e455ec44900a12ad638185fd0e352a2638185850e36295423085e30bfa24bc49986310d5d023602d846b01192a060ec822a933b1be41824999858e07fc11783050d8e0cc24cac17d015e041a4bdc36900ce09aa4afc6e709692526344859b0c3d248e1218bcd0025243e16f8bc50021242e15f88b305d6241e4068818920b1d0428c490389b2136c38783f491f7165c37848f785ae0eac54448e585be0b7421248d985860b143cc48d391a209c422584b891a3112425c48a38e82228c1a043a982460ea419e48cf85ae0eac466c73d067d232e1b082ad0566231a464c6e31501231e53b807b02460cf245fc2dd068922f637784b891670afc18348a9857e0c122edc5db0dbe177a451c1330849223637782dd11170f2425c488984e209ac3238653002600240fa487d92fe091c004897f0486091c439c01110611f7e1b487de90e31c9456b4015921e0052436c8f510e5215e489887090ab23ec43648319202215a33dc8f710a9116e485883088571cd433d43f9920e10aa1e5c04507950efe48183be87d7116c1f543f788b60fda1fac45b07f10f0e22983c307e910ae482842a8027004c2154009801210aa008c011085500564cc801490e7248c00a4871933a0052436c95f0029215e4bd801490ab252400a4831932a0052212c42500290f2e1e58014877f0efc00a43cd879a005220fc41f00290f261e48014879f0f3c00a47a190621e823ffc8310ffd1f6641887d88fa320c43e8441d90fa1072039c87d00e5000643e80008faf21f43eb47c791661f1a3cdc8b30f351536466854c8fdf23343f747cd919a1f32419c8d315691e5646987948f5f23443d74175906605d2012c83300491fe641987f8900b20cc40247e9919e1fa241fc8cf107d1f8646c87e08f7723643dd482591b220923e2c8890f891efe44487be8f6f22243db408d911202323cfc8890f3d214e444886c908722244214613917e184a3e1c8bf0f851e9e45f87a6909f22fc45e4841917e228a3f5c8bf10811436472850c837723940dd40a791ca029a36dc8cb0db51fa646486da8fc3231c36d46139152184a2a6c88b0a991f1e446854c8a1b21c428647c590e61432220c85308811f0e42a84408f7f215c220441d909e10720ddc7e903751eee3f581ba82eb1f840ba40a78f8a029a3dbc7c7014d02363e1808c80e71efc03947af8f6e01ca3d5c7bb00e500963d780248f4f1e9c012479f8f560092000c79f00011e6e3cd80008f431e8400049ed86a227b21fec4e907f919f633e8ba48fbf0b5c3ef467988ae19e254fc3c716a1295e1e48a9e88bf117c56849f3879e295a347c5e913e5081637e82048cfb0ad45d3467b891a14622c9c2c71579081e01d82068a9b0f1c2c9454b88ae19ea2a4c4570cf911f622a854c88f711542a443fb88aa152a1f0c3c107c10fd601e83f481ef00e407b43eb87960fea028c3c907d500fe01f805080ab00fc02a445988b211f223cc45908f5041622c84788083010408241078082041a081c0410205084e0218212841f010c107456388be1a3a106c0430419117622e8562892f0f3424b43ed87920fb21f7c3c907dd1a3622f868c8d23117c348469388be1a4a2d0c3cf0b41159e22e85668ac311742b0456588ba15921fbc3cb07ed1a5622f86948423010c10843f987960fe2029c03f00a52e061498b80959f11745674a2d808228b25f2c67117c716242e54be1969a1d325efc5550afd1ef63de807295b703dc0008adb0f952e162998b848f930b1416181db0f310e563b786a905421db4354817305521f241ca47958f2a00025eec0ef09b92f6e35386af0cde0aa45234bd9821e02725ebc9e50b592f5646d874a905320cc4144bd3866208b41364a738666202c411c8e51045025e04b8a7297a3236c3a748c58dae169a15bc8e511890abe15b82af00f5223e00085930f4220c44474bcf84860cfa5e6c73f067d212612281ca8f2f030c08f80010f2e1f4a33cc41d0cf2212446988ae9797136c37585d897930ce41354bc785ae2f1639f8247067d2f0e340877c978307744974bbb8ca616fa5d2c36317762e925dfc1c70de115162a38545148d2ef624f84a297771cf41cf83630562211c091833d06821b8c16e8b810ef92ee634186bc87fb15ac1fe84c48fc701cc0c687b711a21f8a5dbc6890ef92e161ad80c11709137e10186710b9d136626c86e109bd2ed638f874c976703bc023811497630a841548baf872e1f263e480728f7b22cc3de4adf88de0aa435643438d062b7c5b9433d86861ba419e4bad857e2be25d5c71f057e2e125d4c71f0ee12e9e1b08ba5873e0ef2517c8e5145d2e8e1768ba18fee08925cfcaf30fee0bb224fc6d5093e16a25cec0f909b52e6e24084a4971b2e34199480f8e3e203a5ccc385172f19ac3b74b95870a2be25c9cb550f4a)) (q (ReplayFast.packedGroup 6 0x2ae2074c0e9000a03b267cc5290902129426289e110cd33de1018ba299eb29d42514cf3856e202a678c4a90daa16a2677c5ed040619c41848cd70b9533b624586f099d7193c3ab8a570dca16da674ca29181932f665e877a99cf2474193897099cb07940f684268f9f1bbc25a479b86120c143cd816f0f9e03da671ca1905d5338638284ef1439337e1eb85f5162e29d42d64bcf85ba2f3a66ec71b0bfa0fd266dc2bf174533661018af90b9e335e420881c99ab12cc669c4b519a300c41f64ccf838e0832666c5510afd32263148c889997121c24489de9993092c0e54cc785b20b6c1e44cc583b20a943188b6085930b24165879499871bac25b48a18eda22843534cc195b232fe51b86a8997b19ac2e44cbb941a075c40887a910c932e615a8cb786e60ef265acca70c7632ce4f288dd0e9532765698683193932c637b853f0ed932be3a58a370d4d32b631681dd0e9632ae4fe82e898571bdc0fb8a35098a30ac3b64ca993fa2d5a653c63b12c1329637b86fb12ae2b4c4a84ca38e0617742eb8ca1852e083264fc70509e61c6a64ec4cf0f011f6619980a306620ccc306811f0fb2214255ec5fb1579326e31a82a516853266429881e957b1c0c2ca85dd0bae1a2c1068007037a307c55e85ba94a7294c2b54c9785aa0b4c42b4c95907e236a649c2150b95324605b84a6983b0b1c1c58af914523072647c389070e1eaa646c49505aa1bc2629c11d18a520e61598838991712142534c898b162582643c16302e215ba13dc28504f60892642c58b0b492c0e1638b0299071b542e64c818d021ce43bd4c7f909616343cc4c4b906631746258a4698fb1c442ce820b0bb131ee0e8879498f30d3c4a34c7787161dba19bc38b066d31d6039880990120aaa456c641083a22b2426c66f0edd14de426853698e705a41994c718a5e31be319874898db0f141e084a288a3114422b86a683a716340e94b0d8c421d1c58685bc98d712443784c69839e07ec1124c678b3216f2632c22b036a08a2631c389060d312661c8c490c5e20ca457c8af0a913186335861e97d71cd4399892700122faa62fc64f0ea9116e399873514bd00563998735002a116a4d1c2a30455268652f865513150056327865b1346004c00480110029116e4df89a10caa004c004845a90e721cc4a04c5d87260e443dc41d383a6169a5f5c9270e661cd45f54c5b831615d262cc51b0add0f3e1e683cf0de1315e23385250ad531562528435094d314e241851b0a7a1432628c16502ce1dc2627c45708aa1db2626c3c5078e0ada625c6750edd312661c85ad07ba20ca623c66b0bb1311642085c898870c744b64141828224d2620c84f102130fe29c8c3d8ce21bd43b64c3b815603aa61cc6230b16169a61bc66f0c461aa261ac285040d113e230844e857701e403a82ba986722843544c3192c60c744c0414182823062617c11b06691e4e12d825900ca08d43c987b2985b0c744b44a5f92fe297a615c3f10cd6175a614c8411021309e2c485e90b4d2fa632d86491297252c5f4496183b2169a42ac961002600240088854984b29ac3544c23854a2502610c72b154d307e2ca85fb0b7130763958c0c9837175c2ee82970d21306660a891a982f02f406189de944f1db451384c4982b0c7448f4a6d854a18c42348a6c98270f5c2d44c118a361494428446b88d6118c5ff4c0f8b2a1fac42786af0d5a188433585b70bae0f441f8840c954f1bdc5534c0d8dea19c43b74141828224da603c6fd040617a46034c0b907e22ea604c203180f16242e64b1b8bea0f5c58d4141923a050449a4c05934e1d743228655178a300e39a87588caf0dd432b875c978b00245e24bef934e2fba600c6210eb92fbe5f88bee97ff14f42a18a46837708c42c881ba97fb0a8c02d825a97f713cc5ef445b8022116a5fcc48509492fb64a5875d0eb2191432a873517d3004c00880090cf52a261eb85f50b59297e0098011001220c24f6c7f9108921ce3ac87350eba1984326897f17e2004c43949998df207fc33a83050e5b28a43b74141923e0c8c4ba891712320d2c1638a0d1022213c0a08385071624e458987010eaa1df4310866b0e5a24cc15285f70d511cb633586210d06193c498868f125d050648c8975122e0d2c1638929141a204442787a9102621844058823102e249c49288f3124223d457c899912621c0c5f68915018205043968529125a297c0eb892511e624841528a8909c613cc49586ff090217dc48588a9094e08ac07a8bfa8e5b204c3d6880b104605240a68119023a016c03187a313da2144118872d066105064ba891703ae0d2c1638a0d1016205c51a881113ca2be44988bf901821c0c4118999109e1ea4409886111ea05044968bfd14bf24cc55a85fd09e624ac1fb86ff090222a40fc8be914be176a5fec1d7124a23cc49082a51512138c279892b0dfe12042fb890b1152129c115816317f703cc0fd83d9009a27aa0a0c80b102e0b1c57c89310e06208c4ba8917133228d449288f31242062c0c487bd0f461f3c5fd893916261d543108141054a24cc34183b30ef9050640888031016208c12c825b046a050403183330e5e21425fdc2c70df21cac2c98771066614fc08d80f697f31c0c3ae87590c421b9438e8b130df21dbc454866b03f217642fe85fb12662c844974bed86ee1d743ac871d0e66) (ReplayFast.packedGroup 6 0x1d525edc6f917b533263818d1298170aa46054c4f8be634e2625c6511a0d29b60ec8a6c808b0fac0224133801604ca334c59f19910ff629387890e3e1d3446a84e503ee120437b853f11b6217425188df110e0ff2331c663084619a21cacc4f07292f6e6278c4a88a311445ed44138bde104a264c6ff099128de3c68a369a8317bc6a04c0b8bee302a65dc2bf197529b62fb8a6c9a7b0f046d3446b88aa11aa694c4571a5134b622a8d3c93a71bfc4e94d1b8076357a677c6fd1ad1227637d889c99bb1be46774cd98dfa33622a2c4550a8933063c38cc0944f1bdc5134bff88aa2ffa5a7c4e5169d2b762f68adc86871c241a14ccb800e346a64ec5f919390f161e28cca811b062c04648c786c6231a491c2dd12452d9e3c38d4c86ab0d545b34c53854234b2022c04519b91cbe3978c5283770b340dd488d85be2232099c74102652c8e2f38b22964f16545934cc985ba332241cc3731071114e01e84529ae71c4c6d44bc58c9e35ca4a4c739129126ee4d38bc48087010c4dd43eb808a0faa1fac04507e927b63fb82e8882721944f6841295cf20345734dc58dbe2b426e1c7f9044935960f78d650b6d37062f4858904060afc0ee85a91122226c40b89ef102a1fe418488a90b960ba4112822701ea0a1c1a78087175d36fe12383449b7b19343ab4c838f1a1d425b9c4690bd61032264c30916e620742648841190536ee17582e9017e31ea4f5c04d009627aa587c70113221c045874db9809621926dbcdab1299228e2218458849b26b424589b2826704cc16f800f000a10a4451824d068936d60708856894f0f5c253467b81c2033c33d4db38c421a9a517ca2f10fd36c66d589889a2716542eb8c1b0846185468943f7808a0fda6d7c6ef09ad36b60ef86310f0536ae2f586710f162ae26d4c4930202138259fc5e70b122cfa6a8c6d11aa1369e1ea83db13bd369638f87890ed927c64f885c89b471e344c24d4f8dfa353c1864da186b2077c1774d9f8a7215c25c5c9e113ee2e2a0becc83099102be057817c946f18b429386a9146e1d226a6c71f0c5a353234ec4e50a4e14fc38f88db110623a43a4856b0d3a32c26cec38b18410936148824c9b370e8c6ccc6870ef9365e31687829b2b1be462e87b90a861dc23c1c5890bca169a352c34906ee1e0c17746a38f1a1c7c29f86a519621a8c34f8d208d4b239c47689f7110e1d24352856a97c316242f285ca94af193c52b87570dca16f20bec17d008108de42582370f5526ee2ea83f4918b225446282ee9373204c4ed886111b62f8216cc2d9079526d64dd89b90f0e26d26c9c005001e07d26c8c0c11251363e1ad898e96cb1c7c5b2485b90b615aa55cc3f30dee13a429f8ab90d9e1b545134a7385821c94539882e8f23269c324865b178905de0bb87909b1b269c32a864517890a561488295039531ae39d870b18d5362e1a883329b0f004c6c34d89892a02ac28c4d87802200241fc82e1079d284e5a6874886f30de45094d858e42189c3a54d8388d215aa63fc58b18fd360633885ca9aff03f43898d7989e228e26a2c7091af134ce2918d4495770d6c17882e9017202fc36982c315761e643a585230a6a34ca6bec51f0a7a15aa6bdc68114f935e634583a30ef935de25a84b3016e0f4453c82f08fdf1fbc3d54a8b8e122a2a6bac0b905d507560ea87989ae717e454a4d6f834635ba6b8c67f0b3617626b7c19300f535b6225805095a717e4569497799ce25da6b5cc83098935a657c82030dae172a6b3c6cf0e9d359602884231a0d358e24584ef09693586390862b0e9535362f28d4c87f721dc1fd4d5f83fe07ec4f54d5d8306040a6adc2b50ca616dc2dc86c503da110c0284d59902e27bc18485cd01de0fc426e4d578f0e1db26aac3d9094d353e66b85cc96e71bf4437886b0f62210418486d70b99177e1018d4f18190d0e341834316e6177c2ce8d53852a08326a8c77114a215ba6a7ca29061530ce619876e9a9b30343388c328e5b1be42ee85d703f219ac39688a89a97035c25d4d3f8e462dec69f874c9a931b8425b4d478a3a3516391874c9a871d343a5843b0a3a212a6a0c6fd0406219420085cc81db1d2451b80ec9a7f27dc433486990d215aa69ec5410a76291a65ec539197934ee1528b409a7318b40ee8b630fe620344498d37918a0ba256ec62d03ba2b725a0cb410ea134d636787489a67189c4254d318f0e2b62697c5f303ba0892696c5ed0ce61ab2695c6250e421d2a694c6750cde291a3e4c2f10f920baa5a7c4810a4e2d3a51eca3d0e99349e23485eb01d9302e026846d1a4a302c356489d8bd60fcc339889c9a4b17ac1f984129a47221c1fe84a29a431d2446bc8d70ad521a643484c497cb17945f24d1f816e12d268ec2d90e22082c18a4d1b8b3216ec2dc865b00a1346623485729a2f137426b81830152040a681c81f1036214c4748d029a2b165421186491a27307c680cd010b6d1ece3d787b300c9216e42d84a29a1b1c9c6864d1189021312687c48b096534363948a469a171ca43b64d098daa16aa683c5ff0b6e110c36286bb051a1a52682c1dd184d340e26386d1154d305e28d8525182d3406019805099ff0fcc2e4489d913a1ab267ec4690bee1ab267dc6310d5124fe15f8a0491fb23f449f489d913a172255cc5c9114a208442988e9098a1b4465840ed8f16))) (q (q (ReplayFast.packedGroup 6 0x232c13581e3155a05840758889124629dc0878105013926d61b4800d000e2ab412188cb04d209ac0f188891c1605e46fe82dd119a38543a281a7033e35bc1cd829b179e248c335871d085a26d4499892d04d60734138862111e624bc49c8929124217cc2938a370e92235446d8a35112a30e47078df70d921db24dace03139a1d143c689b4892f09a40bc8e15039a078c1b4800d000e2ab412182bb14ca188416e8b2d0e7a0cfc559891f039a06740b080b7092e2fec4c089850a4e337a24bc00f092d2cb64a3891f1c420da44c0899112b61c7c590889b112a205446d8b490e9202dc2938ac102c1299618e894885770da4006824304d209c446589490575253637b894c92930c7c48f43ef919e38842f9862d0e7e2f1c30f83850cd62644354871f117230cc4498b8e8577090c134836904e200344658e1d0576113c1f7898a889f090c134836904e200340038aad0026248c4a48b2c87df113c121800d04d20da413888cb1c3a0a740bc8007155a382c0e181cd1c2a108c532873d07dd299616e8369048605e470a81cd001a09a413888cb0c5a0cfc04b898112b638245904497892e2992704c89b102a3822227c1e304860034134836904e2232c4a343ef851a17641f78e210bc6113a710c7871321113e31689811642225445d844f0d5d3876121800d1196078c0e183690bfa0abc2ee83a90e3637ec1944e15801a001c5568e151c1a273c70e8e1f864e24da70ec00d000e2ab470a8e0d131d30962f98c251a09386e36b86c9060938561b4800d048609a413888cb1c2a263a70cc73f0e7a1a4270bcb830ee10a3614686909c2b0da4709c7370ead384663680bd0f29234e5798a4f175905e61348369001a234c0bc898d14ee068c0b080d7126938265a48dc1816e0582469c00d048605e46e0817906d22f3c0068007155a090c373833d124638244694269801a001c556836900da09a44914e0f84e209ac31081cd0b4d38260a7898d04860da419e8123001a2cf41de4dc191962632507c9c1139218b44e74995932a26424ebc7370eb1265638f8c0d11ce224c6cb898692cf1bfc6e043a793120de64a3898712b6372c56e4311937a25445a4896682f30da40068007155a090c16e817909f2283c373833f04d2382c1bc8e070dd60e9c70489d7132a0c42705c1e5036209ca4ebc3ad0756275c0b080d7073e0ca24cac2dd04860cfc1a2817f001a159c4ca8097051615f404d807a932b090c16e827104d606f41d8431189f20c420bcc3a71c120b741bc8243001a001c556836902f2035c27e8a0f0dd61b9c19f834504d2381c049827104d606c40de899516ee2aca4cac4fd07620c46300871a812705fc04b828b00f6024c08a83111329381e16e824306d20cfc1a2817f04d200340038aad055e22220bcc369001a001c556817912462f3c121833d0dce048c703891e90eb079432f88749c0f2cf4469814f07790ede38f8aa682f300340bc82431196247a1d3c48b09de283a0d8c64b1c0d05e61348e0905ba0de4121800d000e2ab41b483a700a609c413588890b6206f40e18601076e004c0bc844500ee02746b7891e82f329dc55983b1067605740bc81b087631bc422f83b092f70fdc2f043b78e7e185437883b18bc2122c1fb4269848600340038aad06d20b740368067002629dc559859f117e1cfc0bf87df07620a5414c82690c3d0e9e70482dd06f2090c0068007155a0da41db88cf07520e641d3807b00ce25ec44481bd03861c6c27783f70bba260c6d8c985131636c44c843b7800e014c16e837904860034556836906520edc53b806704e22224705809c9c1b198432680129c1711140824e098dc21c5c507488984e21964444437983c60de2703c65f00252cb61458b2c9c0b38144de85ed137d38162f485f31389380e3c489b49b970afc6e58af8965b232c1d84a0f848600340038aad06d20b747018b2d03ca166414a84b307c6004c32588bf04e605fc5074b2d9c0612cc121836905ba003400383ed0892112c59682710386025c14588cb02ba0cec0bf86f10e0e1c041d84e03848600340038aad06d22f3c491833d12be01b409180d7096611241388b3d123d38062fb85f5137d37fe31685ac9bfb06f40e2820912f6231a6fdc4f707ed2d660268b58933b0e2c4ce4df9817e2362556c36902561d044728aac9bef0aa41508bfe919b0e7c4664df587360cf2612c671184937ce1eb8a6c9be30fa445e4def805a01ba6f6c73d1b3537ae36184450d7937a61a981df14e5379e58987589bcb1dc4143876c916b01cc45a4de38dca1dfa5e1c7391785284e4f089f7142537862f186bc9bbf278453848bf8e7e22fa6eec96b1bb70c9c48d4bcd8c8616e25bec72516fa27f43a74b9d8e8204ac1a046198c322f323a1c4931739109e1e78427084a1d0a6ecc1db03a21e626ebc7090bb6175c372859d14fa35141064dd58aaa13d42bf4dd38e021a0c56b8c9d0b2a001c6a985d8964b2c945904dd195962be2540c5f51501373e2458d17096937360ee8589057e1bf410183091032207444987a9108235066a085a89b9317a46e44dcb8f62226a6e4c5890dfa080c5a48c290b99311e0fc8c469b8f24dc6d4c327131d369e095815e9ad3091c323867f0c3d357e29480c1090213945b44905825624126a6c6eb0b6d34e6587871a9a27330c2db4d079626) (ReplayFast.packedGroup 6 0x1b244d349a98be6169a4d3c6310be625824cec6cd132b347c175497f8bfe327a4b7c6cd13da08aa3eac7d5023d25962b784310ae5254629f8d02929f2c8c493ca6b0d4d248e1b2875691a70dac3ad48cf87e62dca466c46f18b503b623485eb0a4e1c7c3c680ec917f0fcc26248778c661d42134c269134d1fbe31985350ea11a4e1018be48d1b37e4178449d8fde081a22fcce91759113e1eb862d09462afc3a4426984d225fa222c1c504190ea60eb82f086cf080c181433b858e2672196c1dd044d0c2e04f830884d30c9c493426583ba2b1468241e389f234e2087c7371549041627983f681fb2c842f88895117611a435340d581aa0a34082894701aa03f4082831081fb099406ac369001a001c556824304d2382c70a80fd08460b7406a88cf07520cb4702868d0616043c1c28bcf0dca0cec14e83a706ce078c1398319039618840fc898b089e111445b89ef138e27444e086f517c1113e3548445938e19c44e843679c2a0da412180d5119e003413480fd07520cb4211868d021e0e9c19d829d000e2ab47058366874f38844c54367930e26244c8898b0d26251a19dc369001a090c13480fd01aa0ea4196830b070a2f3c36e8423119e1a34087817905ba09ac0de81e3062a0a6c03d833b16ee247a19dc007001e0424075432d855e1964138430b86d209a412180d5119e03f42118e15001a001c5568e0b0d1a043c18581e3065a09aa185c45f06150cb614e8987131226445b3898a821f0e64087430b93120cb44c540d581fa108c0bc8369001a001c121826905ba003c06a88cb119a09c41358659088a078c346810f14ee068c0b089cd01d5043e121836904d20034465826b03c606f407e8271088a05e4003800f0536231c6b7809d02c2043c07540d584860da400680d506160cec19e8123055e262a185c0d501fa0da41218269061609c219dc0d501fa0da4121826906760c2c139433b801a025c14e838501aa0da40038aad048609a470581cd03c61274703833b02ae02dc4a389871312256c15f8b9e861719644c540d58616078c1b380d5123d0c2e1b4800d000e2ab412182691c16117c1b4800d000e2ab412182691c16385418582710c421a5c70289871312256c1d387830b12080c37e838511222f3c4f7873d0b9619c44c8430b86d200340038aad048609a47058e15053a113c1858bcf0e7a38844c3898913221a4e3168c2486170e141d340fd9c2a0da40068007155a090c1348e0b0026248c2cf88bf0e7e0e14091830b04e609c430f81cd03c60a7446582af051603f434988cf074e12764e28969137e234c4a9444f929e25444a2862d16c103f6185824306d200340038aad002622fc09180fd089d0c2e134824306d2003418581e304d6232c1858497931a0c46192891e86170da41348243001a001c55680130c8e0c2c24b8e0b08be0c4224bc369001a001c556824304d2382c70285f3020a261a22fc369039a09ac465898707df07744a3431186160da40068007155a248c1c28e15048609a47058311128e0a344c4832d119e0de2196ce2113290c46185800d000e2ab4310836904d2090c49183851c2a05e470582dd119a04141cc8a770622253c4b289bd13862eb438f878719d10c460d183110f0616b41eb89a88623224451a831112a20cb44ab43119136205444883ef1b820c421f7ca35102e2eb44b7832d8e3e1e1c606430b801a001c55680130c8e18841b482690486248c1c28e0b137e262c4658105073209ac70289c512d207340f1858912a6372c2d3430386161b34181428d820a0da40068007155a090c1348e0b051a07744c342bb9022276c4f288db15e90a36146810506d200340038aad048609a4705898713160cb414e826b05762632196c369001a001c556824304d2382c0828987051a262c70a862d02f226042ce82dd131a0aec0e581f9164a34ba15dc1bd020a1c0c24b428d820a0b8c1348243001a001c55683691c0e222436e873f0026196413981bd1c3a2632132c105131903f614683690486003407e82dd0b3a082c0e58265000e2ab41348e0b0e22041415d8986851b0da412183a9001a03f415782dd0b3a082c0e58265053a001c55682691c16073446781051c2a181c63e828d13820fbc4c540fd85ba090c2ce820b0396078c1b488cf020a00340038aad04d2382c1388889093a0fdc532860718fa117c70c82991a3a03f4196449d848609a41b4800d000e2ab416e859d0416072c0f188891c161c442ee8a650c0d04160bc8269048600340038369001e232c13581e3136a041418d8dfc820b2f645fd82dd048609a41b4800d000e2ab470581791c2a232c13581e3020a2c642b489b5039a09c431088cd1c0625540d9896b168e0afc4e089d1135a266c48889a51016204c40889db0be61e1c37c8a350f52279446d8c71187237fc3a4849d07be14840ae8c4910a2045c43b87a10f6e03cc0788bdb08f60aa45d482ff1a5d380e121826906d200340038179119609ac0f189b5001e0c9c6fec0eb02c12f661b4800d000e2ab412188cb04d209ac0f1888917b130ce193893297f709a41b489b51b812f664998b8f864e2722596c92f064e270258cc369119a1c7c58c4105936a00340bc8007001e090c1b48269119609ac0f1816101d609c40828445139b0ef45ec8a76820b26d40068179000e003c121836904d2)) (q (ReplayFast.packedGroup 6 0x26744e08ac30bea29aa4cec6a5025224d418d896b0dfe26cc50a89d10de6093426d8555136e157c4d689a7139e38e453d83bd06922a2c470881513392a2e363874d0e9e1e3431089c90bf22ee253dc913053a2cf4423894313920d642fb878d08d218d45a04a158d4a24d453d8128934f1a943798935157a392c4b586ff136628544db812912261cc46a289b51bfa270417186cd1586269c08884f1135a38dc1eb85f511362264563881510c20d241768b1f161224f43ae8a8b073e2a644bb8b770696250a545c7310efa2a2c3bf83bd0d1219942af8b3c934f04a455e89a707662a824d3c6a517f626b41718129126a2af43988dfd1586392c4b586ff13662704379877d15161dfc34489c90ab626ec5848b49102227944d34b09816e0304584893c97f71a9455e8dfd1c9625ac37f8bfb136537f67258dfc9c9f18dc031825a9bfb1a943798abd12d61bfc4d9812905c637f2725c6a50252390618d893498f7271c37e8a3e973f17cc5cf4b758d4a24444cd8afb18f601343f28b7495f713ac352891113362bec63d883707852d4e5a9874a9c0f1cec2ad87849c0b1b341a78cab16ad37561f48dd383da16f264dc6c706b2326a55ec6a5126a04a44e88a7b8df228fe18d896a936b06a40cb807a8d4b04a419386a5063a29ea352c327136a2af44978dd50de60c7448d86a5126e28fc2f185fd126618b45cf889b112a205445d893f069e339c39e839f155e1df4496866b08d21e343534a3f8d4a24dc55e8bc1136a24bc379871b193e13bc49689290a4e27a67028e368d4b2af45e089b5125e375439885f50d4a27a449483d71c562b1a4f4c719125e17d4398831d12362f0436486f31b9e2a742e889151c960e7c1d98ce7147e0d3431089e9127d1a962fa87310d9a2a5c277892907ae381c3528758936b0c744da4abd9baa1bcc2fd859514aa0c7419384e3136a327c277892d157a24a472089371c9e374c4994e4f8a4e0fc42ca86f308d21e342fb86cb0fd6213c607840d054a0f4448b85bb0b6e07b40f286210c96197c1e586a7002219ac71d4e41864e0c744da82e30de637f2702ca751c813756193831d1c7904a6094898c942b15544898e050d1628546ea4e4d9286196432389ba9c8b1944721c643137538ee39d855b0ef52fee398848b157d2f9641e840c97c3197c32589ba94f7246c37e8930937b004443649b592361bfc49541299c7604a45f2428d8bfe34e2094ce3b0252247c5f084f7156a2bfc700898703ba2b1c1eb8a7b130104a67218e3b123e2f8427b8c5b136a247c5f08e2b163204a44c28ac11ba904a64c785f7097a11a43c68129130e26f45fd89808253309458c8b73051a263c27b86f30bf6165465183f11c9a260429384eb0d961fac20683d10b7616dc0f6865f0c9620c452f80f909260b7c06381288d971b2c36388dd10be39143a44e4d8916035c37884b705be0fa44184e4b8e621df2724c0d3018e215a11bc6c70d9a0ccc198811b023a04643cc82368b0711cc2c14e39897a149c4d6824d09e238e2105c20b0bb9381e364881113ca381c2d24e4791f6333a5fdc4eb17f531ee36682eb05d2007c05e8c7a958f1b243668ac69c8b128c3108e22997f32fc3a54e439c7638fa720c6cb07ae13ac2514e3f93221be44ad4e3d92721be448d4e3b9292263271bc6c91c6d38e629684b501ae24f271bc5f5182538d606388309c67260c37b89909c1338244704e318ab61dfa717c3d7135936d60678db49c5b19344dd4c2585c6309268bcd17096d38ae1a487589c531ce447d4e27886a1032712c3ab05ae0c5216dcccf0b750b6616d82d89c470f4454a4d87801207c2667c3e907c60fe4008801307912e7e3648b9e94fb366c2ca86830bf21bc42ec8a7d199d269e36485f3134e169c6c389429c3b0aec1744e158e7a0b5c37849a1931619144d04e0d816e0f4425d4dfd8e6238342ad8dfc9c1b1cc43ac83b30efd374e3418c9d1ba617641d18e0b837a0832704c8151419381e3108a8c9c0b1cc43bd4e038d0617626feca8d0eb2192432d83651a0537e61be8a589b97196c52f4dc193061bec4c44d878c420dd451f4129825202d26b7c0ef147135a625d8d5d8b5e1d52134cd5d09ad035613480d4851b09a41464d2f84d238320d8c269036122261348888812709a40494d1f84d2382a0bcc26902f105de134817694af09a452b4d0384d2361a675c2691add33a61348cea801309a4004401184d200425f8c26917e1243e134890e967b09a459e48cb84d2232a463c269118d004e1348012812f09a404b4ab384d22aca54cc269153119f6134867c855f09a41574b6f84d22dba423c269108d28561348a148fbf09a43ef4a7784d229da03dc26900f533464f482e898b70b8c398873d184b25dc63c898e97f71b2c3638527089d2f964ad86fd13112f864ad86ff13052f661508452973f077431685a696e7263c1ac8940964b197c5924b6781c20f9425d4b2583da0f9c2df4b199b1e24ea57ac93b069a25da562c4b3006212d255fc4b3096a2a3c6684aad93ca1692288c5110de129ae36486cd096629ac25a480f901e0ba2552c59b0e7e35a253dc4ef09161b243668d63096629ae05b83d114f527b61a78cac937b260c4c389bd016e358a4e6c7330e6a26ea4e2c31d12c526f636486cd03ba17cc31689e905d926d655a898a934f) (ReplayFast.packedGroup 6 0x100c3f18c5d0f461ebc2b9856d0f2a201c3c587630eca30442c682ab0db618a411986128cef0e441c9853f04060fcc2f7899d10d607dc3f5884110fe2d642e787e318ba1d9433b89649593260429f895b11fe25e44be8bbd1312001c4c381dd0bea0f5c4b78ad71032239c3c488a9131e07e42ee85db0dca19ac3bb8e2b15912ef61f98bad193226723ecc53f0a4e1f641db4ad78bea25bc40c88e711522ef43b94aad90be1b3c55640078b2a328c2ee8007037a2b5a5dec66b03f2176a5dbc1ff0cf12e7e40b8a351ba11a9624986a497372d646964b9783be0bc25c6c0db10612e1e06b84b496eb036c42b4b6f92be35a25a7c00900a12d064308c90966f163c2a24b098da61b3c6684afb8b2e187a570c98f12822dcc65a4ac781ae2a2a55ec22d03951a3634682c51ae92abe2c485e9194d2a2e1be895f0eb5083e16b820e94fb14f462c4a7b89ee260a530c0c119f1254e6db895291170f3444547678d9e1d9c2e54a3d8b120f5c67a85a8942b03046af86d3169d27a632982af04e9234e39b88d2862b022c3f1420f862a083a4dec72b172d0c5618a81c5067d083e18a833f051e083a4d3c52901822e6a346cdd90d1925962b789650a3620ca4cec53f1a211a3634682e892df0f5c44989e103ba25ba035c06b02c125be2d480d91636162c2c68c1681b30f5c44989e1177a2c5a064c0c901b2215a4abc31f131925363c58d8291af379433c876c8fb3120447388ed13c2214c69147938bf633223bcc87f0ad51bce38f852d14791b3624689048d9731cc3ec420b8b3a082a364cb6f09b206040bd81568d8f04a44a689568d4b049c05a45d1806216ea2c1c37514b1135600480131379134e39c873b00251276310865d18461aba180c03b0939013e069804f033a0452110c3e915c104a609486a5126a31ec3528935122604a417186f3134e273c50a89d1044206a40cf81ad032e26d454c893d136e1a2c6a28a6b0f020d6c373873d0e7626ec2b0897709a627241808847138237ac2f18ac3158e0f441eb8b371359134e29c852d030e1e341aa88df110e11a42b843019226211c26a42378abe1e02110c6a5134e273c49a812905c60c6c4b586ff1366088427884f5135a26dc293823713822b0c4f442378d4a24d4094831b12d61bfc4d9822109e226b44d389cf09ea26dc293811109c628544e889130d8e1b343798237070a0e7c54c83b3076a25dc26a834f13922e1c54585f70f1a11a406088d5193624f4411894300ce2e3211bc6a5126a04a418d896b0dfe26cc11084f1135a269c4e784f5136e149c2718a1513a2170436386f3060232745c389c90f1a11a43a688e111b6237c40a883f110e292c2b5816716e908863528129126a0c6c4b58a1513a2269c4e782e30d9208dc1cf8977069e08844e08ac309a508863528913025228544e8823715320ed41d986c9126a0c6c4b586ff1366269c4e786f309aa272411081090b062f7c4db45838d4a17dc36386cd0f1a11a45c28c9b127a250c033816089ab1a0c2fc8e3b0d7a37ac72142218d4a24d450a89d102520c6c4b586ff136608dc4d389cf073e25dc1a783b50d92235c35286f3126a28544e88129063625ac37f89b3046e269c4e7839f12ee0d3c1da891315321b2426c8a610dce12443bd86890ba208844dd42378d921a940948935063625ac37f89b3142a27444d389cf05c61bcc11b89c115860c04269c93f1022279471b4301869229f41de42378de61a9450a89d114d604a449a831b12d61bfc4d98a7b137610b436489a7139e244c488899b134a1b1c366899d01f6134c14e8a7d155e2cf4423873d128627244bb81d7141a18d42fb896f101620444ed804b009a208c3d4880311b60894634874f060208dc290879289a71a940948935063625ac37f89b3142a27444ce86c9134e273c1de834909a614e426a855515a626dc3bc89c889a704a41de83490de61a9450a89d1126a0c6c4b586ff136626742698a6b14f626ec07d86c912261dfc3c084d70e7a1a0c34585d112ee272403d82218442160c4db42218d4a24d409485f7063625ac37f8a1513a2269c4e785c10de6149c275878d08d22a2c3658e0511c21fac607881504422bea269c6e709a61dfa53dc73b1c61267637986a5142a27443648129126a0c6c4b586ff1366269c4e7899d155e1b9c26d855f0aaa29ea557c6a5025224d418d896b0dfe26cc50a89d1134e273c379877f155e157c53dc9b70a4e29ea53ec913069e0d644bb89430e7a2cf42af877e933b1bcc53583bd069226744e486830bf238ec6f589ba933b1bcc4ce86e709b6235e29c855511ad2676379877f155e14e446bc9b70ef3149c275878d08d2235c54546c98d4a04a449a831b12d628544e889a7139e244c17186c90d8e1b344ce8385073e2a641d983b512ee0d3c3bc89c1158617d449f880b1022208c4f28331173e329c2d3822d1392250c3108e0f0d06024436047798d4a04a450a89d1133a24d418d896b0dfe09344d689b30ef22af453047798d4a269c4e78129142a27441cf8977069e0ed41d98385126a0c6c4b586ff13661b1c36686f30ef2156c2aa8a7d136e272471c878d08d217dc5458e05193623540e6894310462f845e9499d8d4a04a449a831b12d61bfc12689ad133a2af608484b494d71ce45db499d8d4a04a449a831b12d61bfc12689ad05c6)))) (q (q (q (ReplayFast.packedGroup 6 0xd241b68d5f127511462fd85950e060aac60d8649183d020e4c0898d0ec2255c4ad838b064a251c1c8839304661274228876b0105127e24f8b48828f173c4a08c231106229a041c53d0a7226044b8895b11fe25e44be84eb0bee11a42928989028e261c2fd800707e22ef444287dd1022217c041893b181e250461181d719fa2d1c46188bb018602f43fc883f044a2d6468d45258bee13ac15f897111fe25e44be85c104060fd426c80ef1b9a0c244c38819103a207c3ed880d13c2213c4438cfd0106308c607893a893b1c1415f88ff12f225f44c58ab50e3626242f185ff130e0fd40ee85891b9a0f5c4b780ef0b52227c26e89e517c611fc3b486da88a326044c6876112ae256c1c58971064a251c1c8839311fe25e44be849d131213ac2fb89a70a52149428d893b06da384c3108451117222ec460896f107e221c4c38d190cee001a4d3c98111fe25e44be84eb0bee11a44de8881110a25bc5158986893b080c24e494f90fe2164405856b062a11bc53887aa893b17b4338873708d21f64294893b06da384c310849d129e261a24eca59093a250461188c31107075c6e147d988d213ac3388a53137a1b3c517476193021d844c787890fb2220c4c589810ec22634119895714c21c144c785270e3e1e244ad88ff12f225f415f89a70a7214f43a189e90bfa29544c381dd14ae203444989f716921d2405e80c30c7231fc3f085f5093d295e40c88e7116622a43b780ef03f219ac5e54a3383da20c24f4c539131e1c7c15f8b85127624044c48bad18e620644c389f7176a0d245b98c2501aa27a441849a78f121c7c15f8b850a4e23fc4be8ba911de23b43d88887116622a40ff84eb17a5220e4c08761131e149c3c4898d0466255c44147d9930613943ec488392b623fc4bc897d064a251c3b3898914aa261c0a38c5714651d9e3b38bfa8ec326044ab898d0466220c3c5898b156a262452b86dd0e0a260c530848109ca1e2c4c5895b057e2eb440c881d101a278442089a712762f644c385e90b122f8c3b087e097b325946fc83490c25295e4ad88ff12f225f4192871b1936251a441c98d110629824dec4eb1299220e4c089bd0a5226344ab895b11fe25e44be82330182220c2a1853f13061c145ec8767131213ac234814714ae261c0c585fb000e0fc45de881d1022217c4548b4717f2076c68d4c5990162d2252bc989130223fc4bc897d09d611a40a38575130e2214515c5fb000e0fc45de4883937a2604060895712b62634119888313162ad44c48b9f10162d1c5a489e3039a261c1a48a56910726044ab89bd0a52256c4bc8a2b1306139444189a6945726344ab895b17f62624381823318b2329a4dec98d127629844c6895712b608cc4de8a2b193a262c55a8989040632440878970993b256c5fd89890e0631664c0895b11fe25e44be8c9d130213ac4ad88ff12f225f45fd84691312315c4c385fb0b2a001c1f88bbd103a23ac4548c470ee5315e23485f709d625bc1eb8819107a220447384151166253462b8773009a058c62c49bd9302256c29f89830e0a26f45ecc98b156a1c6c4c485ff18e6261a4dec98109d614fc4c1895b11fe25e44be876708d226240a389870bf6001c1f88bbd103a23ac4de4bbd8bee1fac427840d093a388a4dec5950bf61c144ad88a9021e07e44b889bd0bb1051e23485f709d614fc2a1896f07ae051c41e840d05522f62515c957131a26044ad8233194e260c2728bbd14561c0c4c44ca792ae26344c0895b04661c14515c8ff12f225f45158c9d93162ad438d89891937178c2ff8bad130e25bc40c4a2b89d623fc4bc897d17f617dc68c898910fe220440b8a3512de22a43b9898703f219ac2fd8a2a993334a4686876e981b120424280f697f302f45fc4a3387ae13ac4418d51094505fe0bf81368ecf1d9c51986d315f128ce33885ed181a1d9c5198cee93d301a40f689e907ea03ec26c4c918e560cec514877093eb0b7c4fa496f89d625ba63dcc7b09ad1d9e40d88e9103a210410185ed0ece303263dc6eb194531ce0ee82bf04062eb42f4858910322074406889310822d243b3849f0fc1051e275814698b3146c6944c1787ee001a5fdcbfb1759303e39b836d14b12fee338881b11d21dca0a3c5f312de0f5c234883d11721054356840d009a19d43388452824312145b440838a52030453884a50fa61eac242818b024215d4041814697c7080c5f14bdf84060cea5e9cc8706292b5e0f381ef10ad1ebe3718dae8d4b031c35242338f5e08ca564c203167d08ce119898492cb17fc67442338466138c4ab893b131a13dc6fd89830a7e2594530c325128d25964c0895b134e0304530886307e620544c48b49000e261a441c85910ba220c4b24a71818229c425284851bb1259651a88170ee22e7c56587730ad625343938729060a118c5db48078182278a119c2330f5f13f44c6445188d211423b1c02d07d9001e38185fb000d0c562b783150ad51c5e0698e3482ef035448086a5106207b4034827304ea05840af823f02ed1a9616f80f90d4919de1f88b590fc5184e5068940846708cc4c242ab8bba175c0de8ca0846704f42718957131a13dc6fd83250e2e1c644be897911fe256c4a3898113060afc29f848115920e4c1c886771312001c4c381dd0bea25bc43387f311021dd44ce80f305fe0894113804d0096) (ReplayFast.packedGroup 6 0x5e646d889510ba34242514121817a0482049c0bd1915020e22b84550ee5005e4c2823312ae005c4ad898d010605e419289470496024c25a43678c5a17cc3a4889715ed024e4ab895b064a251c4c782bf0b821c7c3c4890112f211fc24589830a7e29544c381dd012628d42e282b7070a0e2c2c5897106ce14b4295851d1276235c24e8b7319590d9e4c7871f120219dc24e8b19101d024e245898f057e24044058a0b127e250458c8093184905e64c6817914c10bfe47682ff11d505e64ab895b0106005c4c6823302f212d4125c98f0f12035c125852d1275092e05b80d716322eaa0bcc98f12ae256c15f89890e3e1e24245898302f20e2c4b883b1130e36c412585ff01ae12bc49d8d4d0a5a0d9a1d8c38b12e20e1423f898f057e1c7c48088ff12f225f40ee85e90b121a64570880b11aa127455d893a8497122c4c1848f091a1b9c3758989131e1e244808db109760fa4667888b0c86092c2f78c6115710d9e329867682f31e241db8a291759020e4c68a6102f2020c4c6895712b6005c1198367071625c41d8870302ee12d4309c0cb1719114616f86f08763255c4ad8233002e2634041817906ce0e2c4b882bf1306262410183b1016e11445a48dc91016205c34c84c10611114639b898708a2317c4c543b18466005c0bc84b486cf2e1c4c1895b07622ad4381898b0f1612d406580db106205dc4b88af5184223bc40a893f06ce261a1d8c9830a7e26241018bad103a207c17fc84110a6071627485ef07e635aa0bcc0831306005c4c6895712b608cc37086e7091a05e43c58325131626843478947156a1d5c4c3898906922b24614893e82f326345308017091e123437386e10dde1bac041898d12ae256c11982ff070a0e2c4b88179016e036c25788310c322ad44c58613130e2d24408884f0d920cfc3ad81c507611b262f9836b1282308c3188b888c331b844c189890d92261c34784518d2e36c20bcc95b071625c41c282bf091a1b9c3778451130e07743648989156a262c2f984bb07a218641b58179128220443188bd68c331d6c224861914bd1d8629f84e912991b261c58971057e1b9c23f8699101622440bc8b5f1a091a662f4858913de0adc3b48be288a31b844c1868f0d2e0fdc2288db085ff255c00b848d0dc2020c4c1853f131a256c11982ff016e12bc34c89871692202c2e28b9f13111a6634787671312184e2fd8a950c92372a17fc9570dc2020c4c1853f131a256c00b82330d32261c0ee82ff12e2308464888ef11ce080c40a8893131224fc57e8ab515ea25044c58d4b158e17cc309469992b61a3c3b38a5513111a3e522898a85ff0afc24686e703ba0bfc4c48ab5131617cc2e2880b112205e425d8e130c270f4431085ac8b8b1b843758817146a22a43b981f90cd625ea17fc2bf0ece2e7c4d0880b02f21d5a041c017131a255c4ad823309161c1419289470b8a0bfc1c2838b12e21cdc6b180b70196036c41882dd010605dc2cc81c91312261c1a38dc9159e0fc467045c58e0a1e2c38d898b0bc617f42ff83f51312261c5ee8dcc85ff255c1198017131a0c944a38aab0e0a122c4ad8613016e032c06d883105fe25c457a872b0a4a202c49f82f1130e07340eb8599128219742e242ff8916020c0bb85991312261c17f8c588c27005c6b1898c8b8b307c2dc89890bfe1d9c4c54525902e28d470b88b2893f23ec16f883082f30d241b58612812705e41b480d70dde1b9c246848f093a0f345b380690012091c1a2809304d600cc25d449d82f20da437786e7091a123c1e6833f16ce091c004446b933e1c7c626417f867e05fc1a2436787ee114218ac4490cc90bfe40b8b9f17060d9a0bbc59d01070b7451840178466255c4c6895b13021d841c58971002e1e2c3c487651316263c55a8737064a26244a382bf093a260c2928a6912ca1d5c4a089870c421a3a00bc98d14c20bfc4c589810106263c293871f12ae256c3b08391072623fc4be898d057e2e1400b89830a7e1394240831510fe07dc51a82b7133a36942c385c513121c0c2fe8c2a802f255c4ad82bf1302020c4c7871f170a24ec3b0838b12e2149c33b836901aa094417f898b07220e4c47f897912fa263411987050d4a20c400b80d300d205dc4c381dd093e26242fe84eb0bea0f5c4b786990fe620f429c86c90ed60fc42068b5908d6346c31380bd19bd1dae3828c7a8d930894113804d18e91a66275896f11020c5224fc2bf040617a424f8819113e0c2460480ef07e21b2224fc5e90b12077415f880d1126127c3f041778d4a035441880d306d2194c0bb4677931e25045b98e090e990bfe041898f12ae1d844c0898d04662984293871f12b60e441c988ff12f225f415f8b850cee260c29f84e509020ff434e86a3129e0c543fa885d144a28d444084a50eea36944fb82e705fe1d2434c82248cef1c7c15f8b850a4e0e441c988ff12f225f433b85390a7a1dac3ec898703ba17cc3168a370e920aa446d8c5d112a31223ecc705057e149c38f88ff12fa29544c483f50406136426b84eb01de11fc1848cdd103227844fb84a517f231c40618a9e8cef149c38f88ff12fa19dc4c381dd0be618b43a488e111b6237c40a8895110e2d242d684a1062919de3828a550e3626242f182030fb1020e4ab895b0ec20e2c4b88981131a1cdc1928947057e020c4c187590a4b)) (q (ReplayFast.packedGroup 6 0xe141c5833f12e133be32f864b0021334e531869f15e5296e4c682f7128e00bc05b81cd14b6334c4c78cf305e220443d485f71a2a24ec67785fb1312335c01781cd001e07940738c23063e0894101895a99df340405b82f7128e073417889db11b600bc69189850a5a33bc3a84d2385ee251c05b81cd05e2276c46d8d01005e13e454b899115b233be31a894103ca335e41880cb123d334e52d8cef0eb1296e34b82f7128e00bc05b81cd130e17c40f981f51b2606f40df81c30382334c30087191a2a039c086831f12b62d2440889e514b63334671898e999b20444f289010c5a37fc15d83d11c42368c2c28cd70d161a242bf8ccd0ab2297c239807a9a2b035c48f4ce38eb21d7439a8d2e99a717c44a380b719c6035c06a832912e20b04176881113ca34346008d050b5a26241e88cd3041534364c78c250c5a340415d4ce3928e02dc0738111063e256c5a4880b13de338c38d4a5b96322bd439b8a5a9a131d6427c86dd0e3534066d1878703c533e66d5898299eb13bc1fb4cf385ee251c0178b1916e6033c0f2883099df1ccc39a8a5f0cb61d72671cb0f0e061c1c4c4869312b5296e0bf848d144612cc38183d114b5335e38185e119a70fdc668c4ef1a1d29d653a831898b30a9462c4cc989f21d5437384b2942327bc40b86710bda080c5084cc1857e2e123b9c76d0ee609e46864cb58b8a04a44a34cb3930e07644a048b58e120aaa44bc8970b5904ee247848d027505c60b888a88a970774115445788ae22d42a54c478e1a1cf462388f6995b19443624ca78ebe0a3234cc64b0d3132963308e2c97a7333c5e94c9d96ae27f44fd4c9b89de2ad41fa84c48287050c3a74c278c7607860ef8c2683ab07840ea4c99836216f2648cd350b4d186e16f861a99171d2436789a88c370354093849317f6186a63fc07b156636620a6c14d087e1d3a63dc1df1641256615f82c112b11386248855b09c12f763928bdc8abb15743bf4bf5956a17f434185db0bb2133c5fa4c7595f2335c6034c739376191c4a14c6185822da2547ca8f0cb62a5230dc5a10de10a4e30d82930ac52aee1fc8011157531662f981d90449073e0e781fd0375315e0c085130ac1312e4cd8911134a26ec2168a4697c32f844a14c4983ee22fa47ec97f182e23f2526c513149907be06f81ef05f1311e5c0877c8f8b1c8c29087c49857315452348778a5e21da441c7231105303e53985a8859b0b341188acc9813193c3ab4bfb8e7e36fa016c44b00592f8e68085b897bb0b0467989fa959f2b3c3ae4acb8e3e2cea516c72b0232150c5658d8a82ef05dc5164bc589de327c6878b3f1ab92d7e2ff8703178a2bac667873518bd2cfe37387330e6a2d7a518c4f9167d28b651882df079513862708a2d0a312f6607280d110ad2f5e31f862b10a12f4e32885b697971c0c2fd85950bae0aac65185b90b7612b416e8bca979b1d043784bcb8c2a1bc45dec741199d17262c785c8975714fc0e24b9f8e0a28e23edc6f90fb5172e09485ca970f2e1c25a4b8d81c205825c3c4b3158a033c1e4450789f22ad2262c4ef0e0a373a243c507090e13125c1c59717992df60fc88170f652dd60658b7496e32dc450b885696e30fa406d84ba96cf16542fc8b270b6e082c5b2c03307912d86373873f0e822d7e66784b2967f291436e8c5e8763012c1d84b01927e241c5d646c789ee13fc36385c495c3033c070886c959f19545f54ac99b5624aa4d3c707134d2b1e2a284c49577002400983ce8ba30be42e88ad09573058c62886d3060d25ee724897a956f28d440b816d02d22b2c183413382662b5a3e2c4830f8928f60618e108de71e2437942ff8bce28f201bc6f905fd006601b801894c71bf45314aab8e622a72041c08319311496094852492df17d44b745df8dea177a543c51d1a7d071637d81c48de70d6c37949998722266217fc38b192101fe37d82fe803301fc00c4a1586b62852539c3c718fd29c61a98a72921704a44854a6b86d22dfa22ac2c508a9298e2f48be294c31e245b24a598dfe2b2252bc1dd16c11a4e37a8692946f17bc6e64a2f869e2df234ec7870d3928ae2fd8d14944b04a465248bf8df622fa505c6fb167d22ce3868e14876f1e241db48758b3221d2454c12911651ece09488a88e271c4c3d949e98e16381a4dec70b1c751d8e3868e248e231c24535420b8e22082a082c737124501160828044888b112c3b1428f851e11124d3c711138d267605e82c505d525ee0b0806910ad255e2dc8ad10cbe192c004494f89ce278c50c8a628633139c53142638632098a42ac66110a9098e4b285ff0c9e25fc58083f70b7216dc0198051084611c46258b710d8a305c131820b03e10c662ff864f12fe0c645808c171aca16e24a6c12b02b123f62118c4a91d7386c2e648d98be2236209cc139016923661eb862d196637fa45fc48109ce22fa441c5210e991f7631a867119811f6e40b8a350676311c3b747d983ce2ada016c02d00a11ece249810109b505e60bc87488eeb08b412c401980321eca3b5c7590e6e23f206cc5f501b1172e2e2891e85070a0c2e547678cc2297a364c3491c561cd44d0875c8d33165c2dc468f901a377a090c2c5024119de46c82e88c331ca429e8770887710d421d85ac8b8b005c4c84455817a338c04943b1809a346a125ca0b13fa2a1a119ccd31a1d) (ReplayFast.packedGroup 6 0x1b1c3af8b1d07e617bc0948203057e132417480f51016204c40889ef10861ea42e685cf16b209ec2c7845685ff1da417f8a25930625fe27b891e85ff1da455886c9184a072458c80d5131e0b8c3b484e31316261448f84fd0d8e260462d84810a4e289417f86ed05be261c5198a068ed3262c47f897d12f2247c192831f128e256c5188a97132206843b4898712fe295438d898313121b7c4f58a6b839a075c503894093d70fcc2f78203057e04a4174880b1022205c4f787a915f20c242e6886507260e44079859113d51da648f8a3103422a5c4c8831f12b60c944a382bf0252262c49f880b102e27bc64f8ab5130626241018af90b12301c531830909821da415b41a1864a251c02283490d92309458c81c901aa0684520ca6b106201a40b04a31923e2a5c52049f186d227c2512ca410e020c944a38045131624041a48c25163207244f8cb7711fb2acc63f877f03020d023b2c1290b1217a44f88d048a0f1b2461243ef9482247a022c98b07de261c0228949123e22cc0888ca687df25244d08045016e256c4c58263131217f41f78343123e37ec55a43ef85c629fa022c0b7131601144c3891f064a13fc4a3831f12b6098c55a898884c72d2440889e50f5217d40ee85891b9221940f1c4010b5107263648b72808b02dc4c585ff12fe260c022898109f2005c518850703c629144c48dc10dbe1c1c5418a0712b618844d083f3131e2dcc4f1880b13b6205c4f788db15b217bc1018bad0eca173a022c311131625fc4c184e70902126402285ff039202dc47f897d12f2251c512894912b6001c15f898907e617bc10184c9123e03d427f8ca7051a291413186df1b8a263c47e81cd0e3e2f8c5a38ba30ca6190c40588131282297c15b8861053e0a8c282858f185507264c5802f006207244c283ef130e17fc2dd86df148a2ac627f891e87df0fbc4d0c311128d0fbe1f789a11632034c48f49a195e205540ee80b7057e0f5c1f7898f05de204c43083191306268436a84a9123e14cc069893a934302dc0e4898514f2178c64f43ef83922614018802f016e262c5588311128e1b244a4895b057e26844c08abd156a26242c483ef07ae179c53cca7905dd2af6279894f1305268627c8cc91342123456241c9862200bc01881c9131e2ac405b8947123e036c069898112762af458ec31f12b52ac64c58987156217fc2df41c983922bc64c08a2f81b6247a0e4c3110ad212644a385cb0ebe262c05b8af1163a25042938031005e075c5998987170616fc2dd828d0c42194437286eb022228bc00480e9065225c409581c89667251c4a480b712b6247c5a480d3102624ec4308b1e963b250429385ff130e32cc31d8cde95e31d1418889471292256c48f898b005e00c4549898701a624ec58c8b1f10c620544034abd9692286458e4a938bfe2eea169c2d3152529fe520832894b716645034a41864a32d2487c73f177923de52086e116de1c6a462ca7f0e9122ce71f85c491172e2c5f2478385520a8452347638c6a0d743a8466d81aa245a2e4c1d7057e080c5d0882e874f0b1c41487b1060a0cc40fc8abc87070354036806700d229dc445888d173a243a0b6c38f066605b43b843818cda172215dc2c103be0d2c174426786d233ac11f8df483930b5c47b83ab11660d040e48369188d097e37286e708b6196c25c80170b7907d627e891e8387298c0aac94912b5005e4c6891f002e05544c38a5b05ee00bc06580d709fa20c469c81e50b62341c1c1401782aa261c52d82f7005e005c48f80cb01ae20c40f28382802f247c3af8155130e0bdc4a3812909fa005c1d385b50b622d6c38d415594b60d2417b8947025200bc05b81cd0b4607cc6c9826702aa070c3af8af10b8a0e9c4c785f50576262c2838c9f063e26244c1895b07e637220e1c5f505ee168c017899102aa364c0e180e709fa2a5a0e1ca5b05ee168c0f98267005e07d468381551b260d244a380b7039a0da41788d0d1a5d055617b802f0b4607d40e181bd14b607cc1338d93128e0d2405b81cd0bc62314683898f04be039c1788d2f02aa204431689e50f06262438c8ccc84bf296c17b85a303e6099c01781f5038607040e68d93118a2644683898f0bc606f412f8349128e02dc06b84fd07021cf43b1895b021a2d246978ccd102218b44c489e51a0923161a4894702521d7c57885c50bc602dc27c83a7131e0aec4c58507008a0c7c4c4895b1b9228dc1f980ef173e260a1d3c4f90eaa1ccc39a810d1666297a15dc6970ebe0e9c38f862d16760aec46288da95e3345407347638ec61c341d58af094b70bdc4a38cf3130e296c4c58129005e02dc0e6897d12f207cc0fa8d931a5a1d7c671898f1a2a24ec0738b19002e0bc4405881113b627bc3d488db1a6a34cc5da8d850a6a20cc4c688ff12fa0c7c283895b13122c042f48af304063174043832c9a6b263418f850712b62624580876514c50e361c6833105021dba696c2f719e6364c01781f503e6261c52d898b1a5a34be17b89471a5e2c6406a8c249a5f0bdc4a3802f016e0734178880b13de3454073898d13162c3c27e831f156a256c084898907ea296451c89829a5b2c4c5344d238e12380a679ca5b131626344b28cf305ee251c094802f016e0734178880b102e247c06584fd1062329c0df81c1132217142838a45063e262436e895b175a))) (q (q (ReplayFast.packedGroup 6 0x2f161ad8a6082fb07dc4f7817c82ff003c12180d502fd198e1288662977b122c34a86f097730ba4075c9e70b59000e00180ea950b000c542414f8006053a4e3c003138d0b1600182c484cf000c133438380060e0a5b2c00316c92e1e0018b8696cf000c5b3449d800612724dac0031369109e0018426974b000c6754ba18006331a5cfc00319c90f3e00183ce91cb000c4724b3d80062cf2446c00311190f2600183c8884b000c21243cd80060f32465c0031195107e001841e918f000c46349038006240a04bc003012d2a660018a988cfb000c33e42af80060aba423c003108d29de0018a7693e7000c4f9407b800601ea4eac00313a927c61a889f0968b16542fd85ba87530d5c1d4401586ee2a7400a875c918b37744ad48b58a8631442b746d986b6278a134c26909b91b4e34383a30f011b4629980c106b61b44177881313b6218446d8b4d0e9d1b4636986d91689002e293878d0be20f5c316800b0da21b5446245c1854a1722149c5c10525008e45a802292cf259c0114b8d9a46008a5c5cbf500452a3e547802282ef05dc0114b779796008a5afcb5f00451f6e3ed802295d72bac0114b6796ce008a107c5c1041d0aae155802296df305c01147938f26008a003c00700451c4638880228417082c0114aa5954a008a396c72d00452d4e60d8022952b2a540114b339a3a008a593cd71004528ae515802295ff2c9c0114ad395a6008a55acca300452ab65dc802294ab307c011491398fa008a47acab500451c3e57f80228e13295401142098412008a2eac5d500451a1634280228ba7174c011468b8d16008a344c689004519fe33f80228b3b167401146018b8218022fdc5fb00451c0e38480228d2b1c3c01146838e06008a301c5c10c05084e2e082128ac717042b145e18bc2008a2edc5db004517662ec80228bbb177401145d78bae008a302c683004516862e085a08b37166c01145958b2a008a2fec5c10d2908462e0821087eb17041fa45f98bf2008a227c5fd004500362e0860480170f5c275878d0a4e113c55684a280070034001800b11ea20c23a5c39f0e7a1d2a47ac8f5064e244a597ca0913ce36b2578c34d100d111e2238458815702ac51d4a4d8c761e945aa8a0c899b1cf43be877f099a2e0419f833d05be2932266c00f05ba29341a040eb82c203ac26641b585d21cac0da4a858dda23940188dd288df11bc15486ae9133237c44c8c8a93730dd46de49899372278a498c5271509008e4c4893080430f84010802305dd03ae074814f0156048c0a980eb167a00bc5e483bc829f053c1334ae98c6a34ea562c7370ed70d943ac436b84a20cbc1b5876a957b0b041a782e884970d641254ab38caa2c524e3cceb04ce08fc0a88270931326244e34ab1891613c425a4989864e262254bc1cd101d2a4e160833494eb193c58a497385aa25ca537c63516a129263958a48948301243d34a2d8dbe378a4c8ca7517ed1d2e385877c858b123425782c4871f0e3c51645a580d22e32266c36904ce0572162c6eb091e32641e642c38c5a17c42d2401d931e011431a89910e3e1e1c1ac874b11c21fe440a81d7054a29bc12888ff12f220bc1788b4b05860b1400e87950fda17dc65f84cd0ce230d238bcc2516e6035438b8369148129fe3a08a5e948303545204a6b8be229a6022898c8b8b04a424884d715d2156c2e24a3b8a262cba519c12905821cac15b4a3183ae0a941778a3b04b5289624980f909b91d8e296878d0ec527c63958333159a046408d8ba492cf17f43418dd692030fcc63a48fd959a25da47bc53f1167207440f884110a60712452c62117c506de1ba8a6881ef0c24182816f01ed06d61c6801f159a0ccc3b7860f036e0284000409f871a007c1c5859306762b343b7809f036a2fca3efc95905d11da6526833c8b97172c4a043f987f2004c004801107920f3425946c98dce1cd439984b911a200241f643ef9c3a2c2436b8b52840319cc10085ce85eb01341548228828f051c59f87550cb619242d78ae514bd051e54b83ef008a17dc54b899111ee2f146848b3f130638cc38d8a5505ea1d543838989128e19744ad867104060fcc0a3461b8e5631da283c65f0c96297a266c94118460bfe0eb822484f70fcc26441c98cd61aaa022c0451341068639282b6808b2524022404f899a0fda022c04505c6262c4ad8329009e1da413d86c6809f178c2ff85fd130e26240ee893f0b12202c40889ef0f5227946a040459292141c3648b19039203544c7834905c601144c5890112b60ca40d088b30ebe1c0462d827b0ed2329c2fe8987131228dc07782ff07ea260c30d84dd10621bbc02788fc85ff0afc48088ff12fa259c1f983d107ae31d44c08385093a12da13dc98b0e3237ec13d82fe84971e2412547678bde282c5b582268b9719343b34343899e0fda17fc343131109ee4d0876913162404171827b039a075c0ee8941130e194c5358a830dca1bb417f83490d92309458c8a1f11fa1f7c363832885ff1da4512876905fe11560fa898085ff0fcc2f78769131609ec0e681dd130e075c4a08a9307a22ac44c284bd14d61bb437285870ca62a0c09484e3008a240447f897d12f2126422a85010b96376418f895b04060afc2e68d5f114e229449d87b1108627c457c8b59191e25c213dc76915621da417f8a2505c6138c47f8985123e) (ReplayFast.packedGroup 6 0x248448a891b12560d344f54b3f8f1633f20a0ca41028225041938916956f1c242798b6e82832cfc520873719ce1ccc39a851106962adc5f4825f14822c4c39b8ce70dca1d1466485fb0e120c9c18e85b716de110c279875d07760ee40a086c50f1624ca664cafd1016205c5ef8c99864e329a55bca4116261cdc6738b3f039a1cc448f86c70e120c7c6458c990fbd2906520898c924b249455b4093924a024a4f5c92513d50c0649283008f0724943c14773924a1dca4f8c92513e12f5e4928bd693bf24944ef4c0f924a303a1d8c92507610066492801894e7249453947e3924a1f8a663c9251a7930464928c10997f24946ca4cb5924a350a659c9251a351b2e49286ca878b24941e24baf924a2eba647c925191d31764928c5c948f249452348ad924a22b229bc9250a6d1076492841c8f3b24943ce4833924a20ca428c92510a11e8e49287a28f7b24943de47b9924a1ee2039c92500e5212e492884a8f5724943d54bb1924a2ec254fc925153d29065f48a410eb92b6e1c584eb069a2f2c06085291abe202c409890b0242205c411886106760ccc25581fb02320f6456d4a4184be315c59f81cd16261cd439987370e3a0d241bb83750a2210b44bb89ad1286255449e82c101820bbc4058811104639044b5838b0666046c5204ca38aae160263dc4710b09312e002800f03e12906492891113360ccc19882cd0232047411782351896277c02d83d91481315e190893498330c5c4b54be98e661cd459f865b00220024009883118322fa41918ad698332cfc39a87330cb60024009865d05c607c259fc7350e66315c59f865b14be0c9c5f54b3f8eba315c59f825f0ea6295460c8c7b1301306659f8c570dca1d4c2de8a5506921cdc4bb82c116261cd4399871d0dce1ba460c8ca3064e297c49d8c9f07ce322c1be80b71282145c4058b909947247c1bb89149833328c060834905820bac405881717be3062653c31d1235328e0608349193f322c4f18c99920e2f7a645c31f064e256a62bcb130e6e25dc62b838b190325ac63fce411319315e39a879118ae0d243ae4c57939a1b9439a87910b7a0f442168b3f04be2c4c4d6873712ee1c743ae8925131a24444cd82c106ee0dd449e89430182075c177880b1022208c6c58331059a047408d823513be017c02587a6967f125c4a5c94712aa16c61938918892f1cd424b837106461e443ae45179046205c2c9838b067603bc199833103f2045c11681cb016a107a17bc33b1239097e39a87330dca333c12f85bd0cb6297c62b8be906461e4212fc7330e6a333c3738c7f0a2e12e412f82f703ce034420f42f792aa315c4c6425f85ee16c43998735199e2c4c2ff85fb167e334412f875d18ae0dc44a945178e661cd46678c7f05ee16c400880131062315c4a583710eb90bde3998735199e1b9c37285bb0a2e0bdc25c4c7f8dce31f601784b898eb04f40734c578e661cd466782e30a2e315c1718c750bf52cfe27c8b3e98f70b8c63a892918ef0c9c4d64c7596261cd43998ccf0a2e315c2ff832712662cfc6688ac909f1315e49a87330e6a333c59a45178e6a1ccc37285b70b76196c32e85118026361a001c0031972019c53b450f8a1e144228ac5150a2e1bc25f2c69714d12f761d285590f0108ce245823297a715fc04c857a96d31c2c2aa8c80959715ec2c2817b035e2ae603d88470d0a1b0a2a2c6f90a892ade1a88be4949b075c52648998c5a22621c6c72b071905b6395816c93db1c944f64a4982ca2ae24b7c92512dd26961ad8b6892fb10845e9495182522f72496c6f9156d1bde37b8950899b0e7c26642018bda080217ac5f705e9231e3188c7a8c371be430d474b8df229222b4c787159514062b4850088f315a423c445d8ad211722b0c5690ac115962b485648afb15f449645818b0224b22bfc57f125915ee2bd892c8b0b161449641ab835624b20d7c1af125906560ca892c83330664496419b833624b22a7c54f125906b60d6892c89db13b449644f589ea24b22bbc577125911ce239892c88ef11dc49645798af224b22abc557125915662ac892c8aa7154c49645518aa224b22aac555125911c6238892c834b069449644fb89f624b227fc4ff125913ce279892c89f313e449641a7834e24b203cc07900ea231a33ec67d034e2e94369873d1b361b8c1b181a317921a1c3a58c56924b26944be892498b7204442786aa94c724fc6148a6292fb0c9c4be4c51820a25da56ac35915a91fde3fb82fe94130d5c5044c4799ea1c6a615c2bd05821bc43a08976893b035424e8b868fb70e2c3ed425f8e6a1ccc667825e8a8b1dbc3b683910a890e9e1c583a68f9318b42f981dd07dd19de3e48dd9018619da465c361119609aa5fbc3d719e12d565aa8bf68abb1cec2ae409f85820d3c392812916ae327440788d5102e208c51a809e899b37b461584cc986b19ac2f041a1858e0682144c2891c1530ae5d2867c96d303042998b68983f17e42ca8b8c98371c0c302877c982f16543784c07869e27625fbc7a505dd288e341859d144605fa5fac1d917ed26de302877a925b24b44db455d9532157403d49f381b627ca5f2c2cd13e12f2e160834d05d12f2653b8340972f0d5c5cb42ff854a0bfa011c5950e1217ec6fd831f0046332c55a4985869a0bba496c92d064e2612049c093018629ca06ec0dd1561)) (q (ReplayFast.packedGroup 6 0x37067228a95199e36c6593867f0d2a0fdc2ed41e583ca245a5c5c20303f22e2c60f8db11b47368c1938dbf8bee24ca6dec013001200441e54db78bee272a6d8c20303f22e2c60f8daf8bee27224a1c63506b2250c5a54ca999522af25c5c5f5040607e44e08b8b1b4717dc0224b8b8e0638044b38b8b07ed366e0f589169b331c144c14d598dfa35626cac7c1167d159e27c81a70afe161425d8a670886159c03a818102b605641b98dee8fbb0a943ee4d938a8205942b94c6f8a5631ba6c2c2c707162b326c0c59103fa3602675c70519d52eee5dd891694531f6c46a46158e560e2c5ef8a290eed0c2634185fb0c290c0e293874885930c0c16483088e1f0c7c3874cbd8df60fcc0fb89ef197a22fa6a5c73d073e1df268ac62d1711342e15a8916993f0a7415283bd18430d8448b42af855e22225f6c6210c62234e469891685930b2462e44e589ca128a570c3c90b752aae1ba891694871e6407a87aa88b7116c3aa4a1d89da28724dfc6290c7a20ca4a9c53d1a15146e28d84a285070a1c14148d186a21cac6c582cd1a1906960ca81a48e33323c3d943a78e560e9a364cc211305005600a89ad002a327a075c3f71869005648b80eb00290dee53586311b0d03ae1bb837b128e0db44b880eb123d19ee02e8986820f07e45ae40eb931a011427e8d4b028e0f444c38a6b03be18c407582ba802b23445218015020e199649a832112a9041e3648d750eba2a746f381070e66038c33d8665089233441fb89530e311b265f680e3020d00565218015020d078629f8036820f35d43ae86c9153900565218aab11a2245c0838de7158a339c6ba875d153a1884399873515c2004c224865519a20fdc38c801510220aec4df89b0802b279442781e11a4e005238cca9d0dce1d7439987350026112425986550dba1b94555871916a52b8606b8ae0820f290c4688917020e35d44e041079556043c4bb81070be2300660289c8820f0aec408884f1802301408389c908d22d42521cd151b0a290c3ac4d8783be16b2521ca4308b5361625c86e70eb12346468875908b605043ae8655035213e44c648d1834e1d644eb86e70e661cd4468801300220fe400484f910ad23463ae8b2911a211342c080cf147605722b0c51303021582292c48b0d2a14926c1c48b09da12d26bdc4f1120535362cc82dd0de10c561b18d4c83531d643ae86e70e660c54259409d83520ae404e472382de2ec2185c7210e46212a00dc01b003e089a165c2cb06152c360e68b0c9aeb05043ac4c178282305a219c4370866105268bc7ef06b634cc3468d2b109529f63698cf30b0122d639c8d7a8e5313b4687408b8a7a1ca453e8de5011622d43f141d583aa212a26fc5ed09bd18562ca85d716a60aac30a8a5496f7080c5ae49f1863a311c155485f8bf62a523f5c70509de122c18e8d1682fb1bfc0fb89ef02fa2dec2e680f3153d118e2f783f304061bfc24084a310b2217c0fb89ef02fa1fac5bd85cd01e6103420885910b1e118c02589de92831cd42468abe922f250448b494393fa320a4a0c943064e250202dc05f00b60b1c4f84d7189da28e26b5c6051ad30fdc2f043fb90660fea6b2c66b0bb1357e08e8119148d304e36b86cf066526161608984938716242f38c12937f270c6d589be93e30b344f84d5d8c5a320a451cb751359041e4e4878b13a1025625d88a300ea025408a8a1715620c6c083448f8c422a520d5c1ab033201ea1e6c48f079934e640a8abc86ff09441bf45c383f2178c33585c30d2a34e20c2c42108e216040c285669aa324641a789369a9b069c6a688470246056c07180d7065535360d38d1b077a29dc23b85810b0a159c27d812b0656038c0ad4a8390aa1602263c5950bb6175c7058a828913122407984c68cdb247448a866d15c115be0ad802902b9022e045856e9a8b16542dc408b811615aa5f3c79d17cd34f631d8d3c97131e345c4405188e20142096c2df179204b403d4d438f4a24fa6a0ca77077934fe04e807a9a7b077c1f74d3b8bf634e62ca85d896bb04a45ae4d3583f22c9a697c385175934b627984d68fa71e343e4433787161cac16380010f320cdc56687d30a160d3408f41a5834a01ea35dc5b708861aea691ca77067d34762a8864c9a37064c1ce83bc96d7066c2ab857c93b30d4c4ec4a0b844a2dac5054d0d823604744ef4d09993e26b250fc5ff143d33d615786c099e7066c0d7807a9483290462f4c0986e229046044cf180ee11e2675c4f30e3533961b181a707792e0e3c48b8299b7279c6134a038e4a280a666c1a70b012e0e1ad852d101d2ae627983f6936f050462f4855835e066c55c42db97060b6a326c703136d097e326885483eb13e438d405d80ba26040fa814680bb251c12f865d1282011424c805d123e0c7c387895b0bda080c61181d719b5017624c825f0cb6192452f85050cba2504310804512f223fc0a080bd0182030c49d891f021e0c7c3ac8ce712b60d2457e8c2303ae202c40888171006096412d8231046a1e644ef805d191e2eb4387c70f16dd332e1018154892f120427384a484bf1d540a0c4970282097c5208c9f93022fa619389288283290439886dd0282332c4a38be90e361b1c48f4be994822c4c39b8ce717d217ec3ae834906fa24ec0608c9f123d332e0a08be91615050652081410b6316c44a34cc991e6) (ReplayFast.packedGroup 6 0x24546c88990806b0c7448d80eb1aea0c8c48c82bf125e2b14550875d0eb2247449c86e50dd21b9c38e8beb1652113422486610b0a12cc48b81f3034e06bc1a582bb01d2015440580350a2d112e1a58b2e887f0c8c48c40eb86ea245c1b88919063a0d9448e834912360cdc49981d7054a0eec38486831c0224bc31882bb10221ea44f2884f05fe2d8c46389a91b0e07e420289290b0e0f443558d0f01d50eee10185ed06c30bfc3f9880d17210cde19b8939123e195c48b83c5123210fc1a4837706ca245448e8935063a0eec48d838b06c223d42c28b0108e224bc5f58c5e86c3246c48f84f309f224ac4948d91129e0d845b7892e887f1d7432a8beb0eb10f165768371159d0d860eb89851016205c18e891b07162eb219bc73118be24bc54686550c8a13542a8864d0b12188419b875f06c215ec49a8b0f19d613e449589290bce2c8c65e889086c3195432284d50aa21cc43af86b30ef62c3c49a4337926a1cc43af8b0f151a195432286b109aa15443bd43158ca21aea184c5550f010bf6329891684cf1b7437186df0d062ef44d9418f8f7a1f9c0c7414f81aa068c5d28267029e08fc093815111962d9445e84b90dce348a0baca35102e150c1c98c87125a29240ba42b5856a0d841de42d5864616c210fc02b019104ce6238308800b04cc6d18004843b24cc0f5c327008904ce0028697008a00141918005064e04cc49b8327136e07aa099c0050406178c34181330e350866471877682672e2c0fc82030bc6001419389390b620afc10c81330b2a07ae2fa892e826716c419386830bba17646238ab90d0a2fa45c187890a4e24544078ba506920d641a78917000625da002c005026317d44e0411f81aa36d42d28b7f10ad032655e809f0a3a170a028c321131900160028dae80570afc5c140058896032410185951716263410e82190bc607ec0ff81f900760bec17e811f12ee001448b81eb0ca60ad41b086c5065611dc0d68d40800b25dc4e8871f131a178c17d825105aa014402989ad0b2a0014015895506be0b442e8402b857e20bc01589db034e236c52e893c800b0144128800500e225540f8802b037e215467986b30d720e6c14d407186be04ca015c2bf105e0d6440889db1006236c12d8a5d00ae0cda002c00515ae00bc0158955057e20bc4ed88db14ba24f40d3894c80a71654246805307d231f42dd40538e8210844728bbd07ee0c542ed80710d0a1ad43598cf30b0a160427d855300a634fa028c2510e82165410f8955057e20bc1ac8811100609641168a951a8a00cc472838308ee014453b8bbd068e0fdc09885db0d0a01ea1c1c8550d8a16042a98846866f24f4095836302b90b56128897713a21c7c28285a3131a1be44cd85e305f618845eb862b0c7e1ffc425854d043e255415f882f06b2202c40882b710062a8c3a084210b2a263454a8d4517c600cc4728bbd13660c541e2805f1279087e1af81331a89047e17e8b8b13a2112c38f80c90a0a080c2ca899b043e087410c85e303f600ec163838b023e23544708817104620544028593157a03bc4aa81eb122e0d4c199811701460e0c12d862117ae2a546a287a107a22b5c01282d5092a02dc05a411f971627441c582c7131a0bf434b844b0e3e032428282030b2a168c37c899b043e087410c85e303f607fc01d86a5102e208c51a85930ede245c0f58653056a255435e834f157a19ac566833310221ddc0518169097e1d3c30688ad04720cdc21b843f0ffa1e9c3eb80bf023d12fe51a871f131a245c32982b50d7a19ac3bb85390d0a33cc2ca81eb12aa1a5c28285a3133615fc33c8611146612fc4d984ed1ab519e60b480a30e3e08e433c87fd0a6a1f5c08f476f902e164c411838b058e1a5c38f85050b46263437c899b06a6315c566833312aa08d40b48abd1022200c33c863f04b610f43a74679946a212c33c879d0a9a1ddc43d8a33097e11ea352c44b131a08644058abd0cc90e0e1c5898d1336016c1c181a71279140e27d893487070e2c4c6899b00ae016c49e836f02b90bf65c589d108960324101898d0432315c2ca898d1336178c0fc8955057e2e0c49e82fd0a0620bc55e8b4705d2245c4bb80b706920e0c6d345038a0a1be44058a350b8625dc1b185028b87276c46d880b1046205c15f87890e3e0e2c1a78b57180e164c29586ca8a071b34095853916f236941c2866b1192176217ec955057e1e2421085950bc626b4293880f06b2245c3298be28193178c10181f91b8636bc10182191716274406489ad08960bf43c4898d0bc6140c1fe89350642255450a834f06b224f44bb8917033e2a9406a89bb1c922c940368157024e107a281c20304322e2c4e880c9089626342f181f913661a5459389bb18ae26b4293878905f6255415f8b83101e24f41a7835912ee245c59280d5083e1a9419542fd8a4e1e2438f8595131a1be42f1834907fa1d344d988d50d2a170c51a87db0ede25dc17e835f101e2552225c9cf0bee29044e440c98432080c0fc8dc50bee03220acc63515aa20ba064c98d0bc627247228dc9137611c436282b5122e211c42a89b7139e26b42ca8a951a8a0f4422585810b0a155c0c1818109c60d0c4d985030bba120437186e102b225543ec8ad7019202d20acc2bf134a20bc49e8813168205626e4c59508462f8a6e2c5e3040607e46e1c5f71392))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a5c2ae807501421b1404c847701220a343bf85390ab62a34398859f066e199c101891512ee190c5e581cd109a093a146c31d06960fd419383b312ca19f438084e081430c7411b826311660d2c1fa875f051a0c9c38086210c9e0bf435981d70e621dfc27084e3126e028427c8ccd17d21b4448a473183ae1a5c29c85510ab624dc2cf8b4b0406190e40581f713de071449543b9863a08dc13188b30bfe1d7c146832705c61c046a586c30d7a193c32182fd077215dc266877d1a06156c33ec0a1126d1336372873b09a60024008851115c10ee63bd873b09a90d2e3af828d0e02259c3028c1f12120d0c3bd86d309a6083211bc327063a1c041da88471a160ee4266823712ee0d2c14e81d70bde1f7c40887a9044a080c48d423792ce181411b83f684c7098c1fb89670bea07743af8697064e326415f8203146e00e44958a591202282c3b380f5114e09e40268815175e0aec0394263863a0c9c48d831d064e326c5f485a30cfa0ed4423855f0f02098c302467d864e0c8c2d888b305f6326c5f487010bea0f5c1318605089e2ab44848d4b137a188426a897715ee18344f38afc84c719f4131893701821cc454e89148cfb2f0413189c30182226c48a88150cfa2af44bb49098c0a113c6f548b3864e24ba050c6970b3e0afc17d8385073e2a644bb807d12321c941a78b01175a080c40c880d104a2e444f187df06620ccc05081cd125a26c44c98909116637641f985ef0a82336414087aa925b2a641d988c692330fdc4b3424f849e09ba42ccddb14d1167e64c8a6885f31e3410e42d38b3e091430f4291858e321c63140bb890a02ec25241e9989a216463640e5917a07a425c40d181ca034421341e985a60be40f483cc85170a44145826a922f1e1c60e487d8e6621f2471c323062112de1e684b6836306c42dc449b889212ca1c6c49b122d0cde1c68916804f009c48b42b5866e245a0a7c14f122d094615a8916823f047c48b407184a201c2029c25100a50abe1578916835309440d4401584a2005212fc25f122d234667a89169197375448b48c7943e245a001c003122d133612884cc915b288c48b417f82fe245a288c2510a2122261288c4a858b0b1448b487d9372245a1b5c36b122d21ee542891690eb271c48b45a58b4a245a426ca5b122d141e2838916909333bc48b45738ae6245a169c2d3122d20e66718916836f06dc48b4809994a245a34cc699122d20165fd89168fef255c48b47e792f6245a3edca07122d1f6654589168faf09445b940d581aa245a0d8c1b1122d1f4644489168f7b2f3c48b479d90ea245a3cdcd1f122d1e5e6ad89168edf2e7c48b47379972245a393c839122d1aee1288c228d7321f448b46b197e2245a352cb3d122d195e32b89168cf32fbc48b4667974e245a330c2511701197e5e389168cbb2c1448b46599616245a033c067122d0906120891684c3098448b425d84ba245a156c2ad122d091e1238916848b091448b464b8c96245a32ac2510ccd01a603489168487090c48b437d86fa245a0f8c25103e101be128806e8ca709444ea464d93f2245a139c273122d09be137891684e309c448b406d80da245a323c65f122d1846330891684db09b448b427584ea245a306c647122d179e32c89168b07197448b41e983d2245a0f6c1ed122d0ace159891686e70dcc48b436986d2245a2b1c4f50afd0a6614c85628ae7167c424406b81c201aa2a6c0bd0f2d145e27f857e897f2e3c4c5449d864e262a24dc1410b05125610e89c8850b226c43180c1163508fe11f891682e70a1414387b282e305cc0b8426b84d6245a114c7271099022624e8916810b1f8c0428089045110fe2418c0d078b1f44428438d967a32da0b6c2bf02da0744174437586ea0e343fb891682db0afc17489e303b605b2013c03f004e330c6ea41458ad615cc0a287e2871b0d241ba8a0d122d01ce0398808859727dc68b40c580360b2c062416d85961e6a012c6dd0049020e0fc85da804b24d40128933092a24a40a0892f071a245c31881af0e6224e43c5849b122a0a9c48d8737123a0e2c5f5842d1c7a1c7437388f3124217cc0ec80830b5a0f4466884b31256138c29f816c804b0e3448b8737123a126c48a8351054e246c39889390716050449786e5004a24a41e2891903be24d464d8cc917220fdc227880b16fa1772012c935035e126c48a8529071a245c39b891d06a20a9c48d82c70e6224e41c58beb085a050449788f31242076427583d7087e337c255862910b2218c411805b11a2012c012443f818210fa24dc38d17d6005424a8ab3126512560a0892f071a245c3988939035e0eee3c58df2871f0c8c49a438d97d61984585416d8f1611a4318835103aa228445b88c3118219bc33a8823146a2014443838f17fa05b219bc3750eb10a9e60a893483e70a9467d41d58c622d420b6c4690f7a2ffc52387e71a3235f40c6408386a20b1c448889b104628d44028d8b02da0e3402d811d01060a9c12d41af806a24d2075c54f0afd00d601a891e81d31b5424d84850906075453c4055918e279c15d403580aa24bc6ba837112320dd448b8349006a13e419b8933063a246c1dd8ab680ab01544ba891680ab00d427c892909e624ac19b893300aa2fac21f83371266077c4c880b70182245458a81a706ee2c1a02ac92915da1d6448c837703be) (ReplayFast.packedGroup 6 0x62a145c18b079a2e1a0d2c6330a56320a044c0d506d202245c383cd01c201a42d284bb034a00cc145455d86e6062a29bc8d511c2205c40a816c8a2322c43d5854915bd13861ab80150315134e0558580899b27dc13144a99bb22af213cc2a50c6a09e2243c35b0a6603045aa447589d2233a165c35b101a0b2a228c2a503ae393a218c1a7031509e62fb8b8884ef25dc0ee8bca8317062c49e417382e61aa413b82790f650ee60fc8d6485ef13b438942ed9842319c12182dd121e348c159826c855f121c29b84311c4d0a1617e8afe84c7267444188771a5619dc425424f990e32ca125c6710f0e1c7c09482bf040628445bd8cdd0bbe1fc445b88d51036163c1c982f519fa31bc4748df70ee5078e3e0822483172454193893a82f3203444982ed1c1a2bda074c003126a25dc0cf80d981aa39245bf87e68107000c602407f99e21afa035c471195900d64238ce4801308fc13640038d2e011413180091272000c041826308a224da001c08301b20dcc685800904c600d418e83230b62000c03f891b193604f43c488f312422f040648ce70cda03540a78d1b16fe159443686cd00d201ac15740d984c600d418e83230b6201fc1a580d9049624ba06cc0830006126400a8263126d01fe18e88c50006078c13183f7010629d42ff831d064616c40948035001224e44798921125624dc29f871f0f1203a410188f700fe0bdc06c89eb06b205e206cc1d705fa0362074c6830b2a0a14074872c82f30bf4266408384c62454131831d1236020c00181e304c60fdc2ff83230b620c7401a8009127205e45af859507722ad40eb824e82f324ac274853f124223cc15f85ef040609ec32188f700fe03cc3d982f707222b1449b835b0e3e1e243798dbb031632fa041c08302f1113e1c58b008107098c18e891b0006098c18e8c9b125e0c8c2d882bf07ee04a401a82630012077449c88f3124224ac1dc853f004a0ad45628357141225dc4f5880b0e560e2c40b844f146a1ddc3d9866b01050ee649c81b7805624da0bcc2631229000e13181b70006245206cc363039a075c3938d0b14ee21d41de400384c60c8c2d88451126e12a41ac8003125e11d46858035001224e43c48be90a4e1c7c1dc8363063a246c09484eb07ae036440c88e702f2188443a84cd04a234bc22744cd9a160d8c43a86bd17320942001cd0b07720d8c191826305fa21d4001447587720d8c19185b104c611d2254c0350012098c49c8451126e1e245f4852707720d8c18e83230b620d2c4078475839a2f040eb87db118e17fc17e8bbb1a161bb42cb8a770cba2e745a743b98012098c01a831d064616c45f4891b069625dc1dc893911e6248422889370a4e1e2404f81d71aa2203a228c263004a2a721dcc263036e24521a5c2bf118906de5f483230b620c7401a8263001206dc49c891b126e0afc38f8789170906de19185b104c636445f480350a520c74004893911e6248448d8025057e06dc0eb83a91026218458b84eb125e2d343278adb18a10a165bb870883c71c142778a4481d30e2c4bb403584c6002434b893911e6248401a8937008a0c8c18e85b1123603a449484f911ea078c49785ff19d624ac142835903ae27aa142c26301d224a427c88f50d2e002449c804503c624bc2ff8ceb12560fcc2f78a450dbe0c8c2d8831d12360afc01a8937124223cc68582fd0fb61af40e6866b13d633641a4835b070a11441de41e383c61a5c1318045064616c401a893706b20a120f1c2630d2e002402280e9125213e447a85e90b120c8c2d881dd063a246c1018e3d127e202c40889ef0f5227942e681e306590a1613180e912521a5c0048045064616c418e8035126e0a341ad866d122a326c2b340e98d2e098c02283230b6200d449b849906960a1449780e906920a341ad8ce7122a069c00142af89aa091c15742858d2e00241318939008a0d2c6858499064616c418e891b057e00d449b8e3d0e3e17fc55b82fd19d61af449587970cd612041f985ef0b0e311436d40e98d2e098c022834b1a1600d449b83230b620c7448d81dd127e202c40889db102e208c4f288db066e03a448a81a70e6e0e1458087b31152113c34181f9000a2c9c14283d715ed0a161c286970012098c49c8045064616c418e891b057e00d449b871f12421884362847708e229dc26a89770a0a1b2a074c263006a24dc34b80091272011419185b1063a246c49f89db11b6077440889e5066e204c4308815057e1c7c49088f30a66030452e862707ae17d414280e909510d2e24c826307720d2c4974451834e24521dcc2630d2e002449c8045064616c40eb8035126e0d6418e891b124223cc2ff8ab719d627ac495434b84c600d449b8697008a0c8c2d88359063a246c5c8881113ca075c31d8a88866f18e41ee852f1ace16aa146c34f11c616c2131c69703d5002634b80090089093e0f2884c846f0f3422840a18bde33fa04cc10d0b09002616a812904c60c7411b88b30bfe0d2c2f780090ca237ac362866b0d0e11d42218a9900f616dc2df8587145a07340bd83bd19320d2415f8a2118520ba2004c263116617fc17183b90d020264372873b09a61334004801107920bf42db409987721a0413188b30bfe0b8c38080991576002400880130dda0f242db85bb0a220bf204cc6870d020c7411b826311660d2c2ff83270e02)) (q (ReplayFast.packedGroup 6 0x1bc4e7824116221c7c0948911133615e41de82510e6e0d244bb818b0716077449f880b1022205c41188a90f662c0c566833302d2028c0fd83b10002047405f83db0f4e01640308a4684832f94001806f139e2f74184847108ee01ec54c86d30aa226ec39c88b517861c444b586df0a9e1834120861e86132f945ee88470ebe000c03789cf13361a5c36086c30c42178c184838507420e7c4b58977069e16ac21d842d0bce077c69e8b4b14e21e3c40887a50a1223c44f284c3106510ee001843b18e516ae2a88a7c8877000c03789cf069e18842d1899b0d2e077c32a8d3d169629c4304878f10221e9428488f113ca10ec419430980062f945ee88470d821b0c18487810aa224d400189b30bc618843af8be5035a0c6c1de896b069224fc15f8545102209944dd89e5183611242f38d87166a38ba2a7c1df19b62d2a2a2cb11127e202c4f7854514b21c0a2a2c93f1016205c5e183850f662c040fc859b1ad5114e2a7856286331cec68e406f80de06ba075c6850d7901be2a2873517ca2a7403784f50a8a2f9439a8aed000616ac32b8a41063101be2a28be5035a1cd457680030b56195c520842101d616142bf84770a2601bc18cc18b1382252c4d98319135901be1bb815d0ade01ba18cc0c108a6286418c45ab8006151452081af09f625022c6c231046a277a2a2c003131a000c2a289b70261159e40588231b0915162a286450e661d522a2c0031b1a26ec3ae8b151482195c1a4836506e2062c4e089771296077c16081af035a31ec27184fb135a030400e44c38b1618a42d344a78662362c1178d5e87f313ec1fc449d8d8a180c30244918762268c659445b8d76262a225c95b146e261a1b5c1290df22512177c62d0f1a20444ed89e511b626a436783028497002c53440e381c6062a087c3531261035e68e8b10803b0f5c1778a7910261b5443084a6802b000c24e80d7064e092c0878b11002a0074192897911fe03f464543258d0613fc192871b191616c419385e30df20afc4bc81dd07ae098c1b589770e560e2c439834906fa0ba40c5880b1022030440b882313ca29e45818d8506662c8461c858d04720474317841d883a1ff2131c1dd17ea015444d8977102a0ba41a489d6821f035c588801d0496043c4bb82630ce20c9c4398349063e298c4ad42638582112a087c24b002a00745f6836b04c6226c40a83250b62043c0c5845381822e5a131c5e50b122582125c015003a092c0058da881fb25bc41e85f309d60f5c2348415009a10344738881103203f433a866f04361e8c2298c110ec1086e3c5812902e2292468c40fd92de20f42f984eb07ae11a420a88e7117220640ee878b025203f467e89530c4618bc10d878307261eca125cda91622005400e87870e3e0c942d8831f064e256c66087c903162b0438b40d587ae0d9a044cac10315007600e8327064a1b1a01fc80b11aa098a00ec003093a092c00a808916221c7c3a2849900061e1c06a8683064e0c944c389470bf61e4c2ca831f07ee256c00e8cc103162b0424885070fee116c42f81e503da01dc5b2803f01f2031c08a4491958216543c3871f0e8a1084248854f17c61c5c482862112e228a4698445b8b2a17ec34180030a0e1fdc5f18e0b08461a4469d40d58112092c1fa8745002a2c4422d84e7064e0c946cc8983128e007418f87870e3e035222dcb1107ea00542618707064e25e447f83251b32256c4a383f30ce21e1c605845a89870c9c5888745002a0c944a3801d098503564ad8cc1183a062c06a897088b7120433886f50f0e1c7c15f845a89870c944a388ff12f219c437a87870e3e322c15f8cc1183a062c4b880d5130612041f98c0b08b7137c44f882113ee1f844748c710b1e151206ac0d506d22b04512883101a601a40b0424b9622022438f801500060be4293832712f223fc1928a69130e251c23484eb0e1204a41fa86711b56322c52989830a721364077824a811336a419383250cf5005606b8089002a36a20f5ca6908d217d40f58b1c802b130c2fa81dd0b4604a42b384fd1622000c18f832712f223fc534895b0b56250404c86210b96005435d84e1172206a40c5880b10221d4c0fb87a91006279455f82ff150211445fe837b187211fc24581ff0802101c563898281331d5422d895f166a110c04c45ab96220c7c193895b14d2159c26185a30b7e17d427e84690f1616ac0f585df127e2d2405b8a670b961f644698af48bbf0c9c534878b063e256c27e880b076e0dac4b841eb89c207ac0ea45ab87ea36ac2d58a368b7f13f437086dd157d130e2b384fd01120c9c2614361840613841b044c3931e051c4c343b787161cac51a85250d9107ae6208b9081af0c942d84089811213f42b3408981ae07ac193898116220c944a3812911fe25e43c3871f0e8a0c7c4ad801d02f21f244c38709183a25c4044818b0596206444f88e716f6137c61e83f1098614e4670898282f330940448b1881af000c2b380d7092905161ac81d7101d035e00182f916221c7c3a285bf0d061c2419283270e36322c4a388ff130e178c23482bf0c5a07743e4899902f22c6444088b911ce035c68a82a9028a2aa44c141458a7e13a41db8d93028916fe18f8b11064a0c9c4a3895b0b7e169438d45bf91fe25e438a83f51b56092c2d5cd6f130516966d58d988acf0c9c4c0456581ae) (ReplayFast.packedGroup 6 0x27dc1998117021e069c0ad80df019a2b5c568410f8f12043a03cc59505a217440f78ad700e203340938e45152a35b40af4035831626b467489cf05f60b8c15f8359172204e4405881113b625dc40b87a91006236c5ae87b302de0e141c882230a4e069c672803505620cac091807902b615bc063865315a1088e0eb835903161c7c407874f0f1218fc6728035053a01e4111822d0032095a0f3c005131a2c440f3894b0512062c1b18373027225da144c1e71296014c1a48005135a36bc4c68911133617bc58885e30182053c40389771016204c40889db06ca308440b88610f52236c4e781d716ba1ecc530871f0a6605bc1c88a5d0c4218ac31f828905e6088c14e82a30d7a291c33f850513750bce205843f09490a262f1847100d6215414e85850446138c20484aa841b16542848be283cf0d242f7859500a626b46d7898d1622178c604836f06be273c0c589770e3e14cc10689b303ce2384530874f0a1222920f3c00503cd0836299871f000a178c24084e703ce218c47084a30e9e0f4424741e78f620cea0f0c33b069e205c01f414f8676241c57841398676241c57e413397be25da097c31b131904064708815127e28fa07fc321129503260c583730f1225ac488899b12962b0c064811f029e25da073c71f0169014e02985ef1b5e1a0c09885e30bee29a418e813281a3192c46540b583ae0562029cb1102620bcc38f85e30d2e000c53485ef0b2a014c6a28a95039a0fa4068894b01ce1e2407f866b0cfe333c2468101185604bc5d0849112ee04e40f283c9016a26cc6588d3911dd04e6001894b039a22245b383f7069e1e244078e39126904be08081310bc6000c2f78053152a1a5c53480d101fe19fc66785050d0a039c4a58d45039a16544cd82f3162225ac155802b07ee062c5d2811f060a2d2c5de85c3121e25da08fc02b03161e24488899b01920dcc08f8976820304c42f180030bde014c34b8a6901a203fc342866b16220bcc0738789129635140e6871f134e099c4b5853f19620014015803711de062c4bb881506c62e945a5811e81ff039c54a83e31a8a03fc34a89a707ee01fc2ed40ff952a0f8c1f48d450b2a175c2ec83f7037a01fc24583c903e22e840808d0b177a1afc4878479012201d405a8ccf08ba187438987d109620dcc09c40b58202122c28a850f016a12c438940e7952a0fa46a2859501ba1af40738d0b07ee07c434a81bd0bb1037654a83e90b2a1a1433f8cf3199e12341c1847700f6154c2bf84fb09da12c41fb80dd134e2e845b380ff0a2a02d206ec0030655034609885e3000617bc0298a9507d235142ca869714d2079c56b83cd17b2037406884b51b060e0c2bb83f708ee039c342807b025e14644b986dd01fe0aaa073c6bd0bb6175c4d3828881a32a546a285950006333c6e0867f0d7a03442eb884705120fdc2ab82f681bb2c4409882f30f12000c2f785e300a635140f38bd9152a0fa41e68c9715ae16546cd869714d203740388977062e25ac00280e703c2099a073c515055625cc1fb84d1096903760018d45152a0f8c6678dc10cfe0c5c03fc28900fe382a068c6dd134e02a6147861e80a704c40018e45091a0bf431085ef0d2e29a41798b110bc602a437186dd134e25ac0028053039a16d406881e717b212e2068c96b12960d645a589db11b62b643c4893509f62d6a029c00312d6391417e8b110e3e03444a581d71696202c4ed881711b60cec3d9854f12ee0e143c4893500a613ec0d6828f0afe144c1a340d18006315a054c1310006391424682fd0bde165434b8a6916220bcc2f1820d07ee0c3c378850f0e8225dc06885bb07d202a406e893481530bf41a980031c8a123438f894b03ae0e9c3c484ed1b06240c2bf80a9035a069c07343a7858232ac2a740d192ee18843a28b11039a16d425c8729016e03441d3430f826217bc2ca85e30dd20c142dd81c1061e323456b430f891a31f40f84305857a04c41798b1107d22e8464b88e512d6252c1b58977000a0e2c1ac8b91120e0c12106c0031c8a123431085951622175c2ee86b3041a07342da82ab037a12444bb830f091a000c28784b9150602dc5ec83a78f1221c44a5420d8b2a175c35986850cd617740018e45091a0bf43108b110e3e1d142dd83e9041a2e84248820b0a1e25dc2138d7313662a0c3c48cb111ce27dc4ec420d891a000c4b5820d0df2071c378850f0e8225dc1a983a711de186c3c48a8282633804001813085e70bcc2f78db705e6178c2ca85671a8a19242fb89c90d06311c5a945678b2a0bcc2f185f714d2272434189f085e7000c52089ce81a3079c17980d08a9f0a1457f8359143514260358471108e2154651449185ae2f321fcc7550cb619241fc443b8aae01ea20ec359172109060018933156e24a449785f3090d01060078041166503661b48ac101b108e619883330472047420e40e986920d641ad834f01d2062a030c1dd070a2f94001806f139e166c33f824116221c7c21d8a7712ee2af4184880b045a018440b861f0f661b7469a443b88ee0ae43604309869e159c55e40618006178c33f859b03ba0afc30481291222266c116861f0dba1cfc4bb834f157a202c4098811102e208c42187a90f6622a4581833303f207ec0b480a30bc20ec41f8822b053a1b04230840f07b612440004059800625ac15f8be51a16))) (q (q (ReplayFast.packedGroup 6 0xfd44c7894912b60dfc4c184a909e636642fe880d083a27dc10182bf0bda00744c3812912f223fc338871f0f0e117c0f08999072631c4182838512e20d241c1858f07ce03bc2ef84dd09b223bc47686ef0dce14e43fc834105ea045c3e28a4687cf117c1c283930ce2080c094897911fe2dec508881b0fe223a417a876d17b614e428284d70f5e141c37384930f7a0cfc41886b903da0f9c2de44a98252229c41087b111d22dec07785de86ff17f44fb88e3128e0afc1928129008a25e447f848107e6139c1bf86710e3e1e1c4cc8c0b144e31c459b87e086ff238c4a382bf09ce12044d28325123e022402285ed04060fcc26480f501e617f4406812912f223fc28b837f10de21ac3d887f910822eb417a82010f5612a45d745fd864a080c1fa80450bda238c4a381291032227c43388e7175a2dec1c280ef0bbe260c1f988bf06e6179e2e785390cd615522efc4f309b214e40d386710e3e355a11dc9e114262c3434741fd913a1ffc0fe823b0f7516fe1f985ed113e16fa2e8c4eb07e611a42f6852711160f4c094848110d200fc18289ef0b7f20f41c082011735145600e85a5130d0a5612181cb0e821ef41a282950a2a1c1c10944e5824e2012189c313123d106e24084e4864b247c00e8313130d092e48f82bf163900764718947008a247c192824b083617444c784eb0b7e007444d8815127e322a00ec3d703ba17cc5fa8b210b52188436b8757003a03041be45d184960c944718947008a0be43e4441b8496247c47189470836226c40a893f1639106e471894703ba270a125c349064a247c47189470b4625e447f824b07ae25bc4c7883d08361d642dfc8e3128e0c9448f804512f223fc589831f01fa256a20dc04500061804205847514f61c6a192c91f008a0c944718947063e256c15f85f3131e18b40ee848701122c8444d881508360ba22dac59b0a9a156c2f081a707ed0c9648f88e3128e0774022831f12b60afc2da83251626098c4398349127e20444f28a91164116d615f81dd0be63314101887306920df4531826501821a7c5d145ab94322c7a2d2c8e300b915e602e898e8533156c14c85588aef2c3c0d38d2c86ff14e40d388bf130506562bf8bd3032a01ea0c5c5090aad04f609e837e826f04f409b4135827a04d20abc157031505760ae818a82bf057c0c5415b82b6062a1bec37d031506560ca818a832306440c541938326062a033c067031501a6034818a81a7034c0c540e181c2062a0d1c1a3031506760ce818a833f067c0c5436d86da062a1b1c36303150dde1bb818a818f031c0c540cf819e062a036c06d031504ae095818a82a7054c0c54125824a062a091c123031505460a8818a824f049c0c5445d8ebe11722b7c75f0bf9159e3af86908abf1e14588455b8ef62c422acc77f1621155e3be8b108aab1e0458845518ab22c422a6c68916210eb61d68b10875f0ebc58843a5874a2c421d1c3a3162114de2ad8b108a37157c588450f8d162c421cfc39f16210e861d08b108a131a1c58844ed8d022c4226fc60516210eae1d58b10899b1c0c58844b18e762c42253c7391621128e3858b10893b1c3458844918e7a2c42247c351094d118e274846282eb1be40ba405b86a2016a244c0c10a9906a66ba81a881cf1e1c0734483878e223a0bcc7d702f111e62f687dc88a31bd430a444785ba22b221fc34f1405109e1ac8a4c88371c5c58c4417858227b21fcc14107f1028637d80a08817169458742ed83ca0bb2204c35708a10fae2f88d1483ab17cc0ea41f38be607ca1f1c6f51b0106c60f281b0874f1e3463743918906146a1c1c6fd14410dce37a84de86df0d6469e43698e8227d20bfc2dd02fd0d7e37f848880470fac62340158046005218cc733063103462cb80d086a7000c722434791c6014217cc00305f1024604884468633192457d43178bda25ac4d6894b0182088a0f3c80d13ee0ba43a881cd03cd0c4e38784fd0e1105b609488150f6205b2187c1290a6d0a061408bf2860b2034266414d8a6a053217bc91100062432179c55116210b6649a82d1800624ca167c99b0006265a163c0bf0172277a144c0031269095e39a8aec84470afc0eb82a519ed06d651a882305820d3c09481b513f5071e18d832112d610744a540359b5e00d42f185ef0b2a2e34381860515a608341fb848b038e26ec72282db15c638a45b4807f07d20b620e3cc6b13d2071c1898d52841b108c4be4039807200ec5ae88f883df0da40c541e78c4235120dfc417083619020d3c5551621065e6038051129506163d58a470f3208d41678c2e82c3123427d84b482732c444e483191c99043e4e48075162211dc24e88d081b3149c29980d9031500061638c13066a0e1c00040df82c2062a066c1290e4a0b043f4407985c60caa01ac131006a000c00a8dbe80e311dc3624035931a00d4029ce4112d500d66d7898d0bde014c2f1800503ce33a44e78035162201e41ae89ad0a661c7c2ca80cd0c4239143a788d511c2205c40a833b172225dc4a582d100e21742066cb11006a03344238ce9139e01e409e859515fe2a545f181cd0066110c49a8321032e252c0f88889057e04e45c181bf12ee08342c081850ed103362ca8a9516722f8a01ac03500f316543cb403583162c4467489cf0e3e16544d68035129601e44bb838b058e0cec1a98819104a) (ReplayFast.packedGroup 6 0x26046c78c250fae05e406780e110621e7406641798132238c4a387d7184a0d24057898702ce00744c0817914ce060c66784ba8307034439f817f079a127a050c10b014210b4057898702ce00744c084bb096a257c53387cf07d20f3452f850703ca0b4c2b982971292084a0bcc6e10969042e04c898f11c6251c02280030215028647189470132263c02280030142042e2f680db88b617240aa40a1885a238c4a38099003a26040508d8f184a033c0708831019b0b740a3873f14fd02860bc80b70132263c4718947003a260402283f50306083c3c6878705d6202c40889ef0f52033406d86a10142042a06dc0450bda332c11240cd91c6251c05b81830132263c0bc804508ca083c3c38b0f05d6204442788131086202c4f785ed019a18cc09482330d56036c10b85c7081d036e4f780450bda00744c08017015e261c47189470252059c2e6891f07e6036c6458983058a3562119c5ed0d42324a107c0b70306238c4a389ff0132263c0228633041e1d420c1c8e30496251a0bcc6cf0b0e00744c08017019a02644c780450c6602bc4c388e3128e059c0c1834902f2363c612852b08ce0e9c06780e111ba20c43e182dd0486015c14a879a8307011436786d7016e02644c7863311c6251c0c1843d1401060e36780cd0132263c022863308ca083c0c1874e841f02644c7801d130214d4102c565123d060e3df88de819b02644c780450c6602bc4c388e3128e059c00e898107a210e406685870dae070c05b80170b7a060c572850683071f5c51840cd923e322c057898702ce247c04c898f008a18cc1e88435030610e44718947003a260415f80cd0f1a05e40e180b7002e032c06d89e3146220c416289db17a207f604c898f0e3a1c946a689708387059c00e84bb130103360228167123e02644c7863307a210d40c1842f11c6251c00e8981038603343a88d8f03d7159425d40cd840601142f68099131e238c4a3812902ce00744c088ff11aa236c46e881713de213c5bd8bad0b9a1abc077816f07e22ec451c80cd0982260a0e1c5ed0e3e19c43a48b6d0705060e04c898f11c6251c0b3801d1302011458787071a921e1c38f895b016e15943a489fd0db102be0228099131e18b42f285a311c6251c0b3801d1302000c3008d051a02225446d88bb180e25c43e4834902f2363c3eb840b1a4e2e24248818305ae0eac18f81470cbe083c1a085a119da02ba0c1c8e3128e02644c7804511fe112c3918378828f07bc121817f02560d1209ec167003a260441883cd019e12d2085c983091615da04cc01d1302011409e80990306042c2778cf88217026400e8981028e0c440858946830700744c08311128e026427c81470217042c4c3417d8916126c119409981321a0c00e8981123e13f438d4099929204f4022801d13020c442d2817d01321e2c277848b12b6251c4c38d630466343c05b849b07a22d24536880b11a60edc4b8409989de122c1198329093602620bec95b003a260418889470bc616944c38683008a000c1fb817d09f2250419480990c42172c2708b9108b606a440887530f5227944278abf05fe2a041bd86eb03f2101461a86aa82fb00744c08311128e16944c3813d008a1e2c0b3891f03d625042e588d312e20edc405827702fa21ca0b3c01d08a904f60aa89a105c619ec5898759003a260408585a3123e13f44a08b13069224fc40889e502ce04f42e58754827b077402285f3069224fc40889e51872213c40187a905c6000c318837b08b631a409e82ff0456096419781ff080a08f435587fb115d059e00e898109fa01142b2837d09760f441bd410b83ba1624022816702162034449827717da26a20b3c1671a0a226c40a817d10e6059c682889b102a05f415d89d712e105f61be836d057625c20b3c0450c4218c41be875c82172064022810b0cd619c45878b130aae0e145d681548217227c0e1408589ba060c22e405d924e16b200ec91f003a261c471805d010a15e202ec05d008a0c942f6801d130e238c4a384690af20d6417c852715d1017602e8587064a238c4a38129008a25e447f8515131e247c04282f90a4e13ac2348167130612041f985d1021621a463c89e10a8214ec24b841b17f2030c17382e507a61f8418587210f321e0c0fe885082cf0c941fa805d0dd61b7c2c380450bda238c4a384f7063e135c4ad8539057e080c6ac8778810b0c941fa805d0dd61b7c2c388e3128e011427f831f12b60afc1bf89830aee13740778cdc80bb00744c388e300ba0212085c4eb10ce20f445f847507a616fa042c045064a17b400e898711c6251c094897911fe263c4a4895b057e080c08582f90a4e13ac2348085175a2dec0b781e102ce260c24083f308c6174443483d307b231e42df817d176208ec3f882e70449078623484eb0a4e080c07686710e3e2664319862514a62ffc6fb8d9505e9059e25e88e3128e25244ad832511fe25e4022801d130e263c101810b05f213ac234808516f603bc29383f502ce22042b5853912fe13620b3cb7b175a05bc10182bf0bda04a44f089f7060a08ec5fc8b5705ce03dc5d887cb0f9a089451e882d0fe216441cb89ef0409021629385ed1032207440f82cb0f52213c4438c530ad6292c0b380848217238c4a4895b131e0c941fa837f130613cc0f081a706521364085851683c301144718947064a)) (q (ReplayFast.packedGroup 6 0x4ec17d83a1063a0dfc1de829d0d4a342c56185511392283c07585550b0217cc248866b08c225dc355834f02ce22ea09dc01d08621574071813b0656060e00e8431038504ee00e84310aba038c19384f905ce15fc2c285510d4a04ec0c143a391c630621bfcc43139d0b9e24882e7065509ce00e837d04e60dfc653893486ff0c9c51f437d91c60dee1a3893484e700742ae843105ae252c15f837b126e24d416c89290be618b41398977051a0de21bdc94b003a157421882d7064e273c4d6837b0d2e342c07483bd070a0e7c06b83a31602019c09c80610c990dee4e782bf003a0b5c4e48a0f0be609cc4bb834f06f30f5c056427389220e7c1de8c9f0d4a295c2a884cd0ab107be0f78273040201ea1b6c3d101590d1605c80a6865f0b5c0988bf682ab129c2768154865306bc49b4325899a129c2da43138922051a12ec2730402097406f418b89220eb40c543118a1e157a185c39f06c60cfa018c1230061070e27d8565038504ee019847302763352173cb0f073e0b962ac83bd0aa21a9216bcb2d130d051e16e814684c304ac019815d14ee098419e40638a62018c1e98c5508ca217422042cd873e155a125c6ab0cd6092a162c3b104550aee0d684528307035c1de40e5873e1562071c0e303060392158c4910aaa155c2518560853301b406f42979792048c03d4295834601ea139c491075e09ca100c491075a0802139c1ef02460d0212ec06700f5092e1d0849d0aad08f626684df01ae036c102423b834e1562119c9c90be22702109c4cd0a9a129c05485e0841f175c0aa83f6840b137c2ab4201847e0cfa0fece1905be049c1a041c383d6060e22280de82cf276c0b3417991c2236c40a8167912a34da0aac1a70946156a09ec1df172504360d384a31439042e40c889f11d50426266855681af0e941d1807a819b036c06b84cd019903ae24e83a10ab1036e26686e50962129c066cdbd0bad028625884a71375010605080411bcd028602084df099a2c4c1d9855681370ac407540998b3a2efa024c3bd136a0caa020c0410091023602682a3011901264a58371010501064db8131000626dc4e0805301060d944bb82c11556077c1bb8349000624444cd806f14120e2c395880b1026204441189e51b0a362c16684c3045e046c08c811d198e16b431e8253181e0104024808c812f14a4022c3770eb901063dc8a47137e3212019c06702b900c60ae825d06790076007898c802f1594558400f91fe011400e89810132263c0b388e3128e04a400780310066010405b8017168a261c3168a6b012e12cc687847f130607743e4878d05e2202c40881f713ca2bdc0e98c39123e07ac0868c8b0a4615fc663853901e6132c1ff835e812f00c4007801d1302010400b8b45130e29ac0228099131e18b405b803311c6251c0ee8b54808300c40e140338062059c00e89810976026447189470062003c0b3801d130212cc37383491b1e30943eb844701c20f32018c03302ce00744c0804100620f945338a5e8083025c22283d107da112422180a10082238c4a38167013200744c083491b1e30943eb813d0486051c04d82728083261c53580cd12e2011404c898f0c5a003c471894702ce00744c081dd0f9202b43c687870dae0afc2bd85511aee256c64581a7079a0eac02040cd91c6251c160898714d6011404c898f0c5a02b60ee8bb88143025c4c38a6b008a02644c7862d07a2238c4a38167003a26043e780ad016e20c416e897113f620444f28af6806700cc04bc00f062500ce1e889870066238c4a380971136205449f8154812f011404c898f0c5a238c4a38a6b15ed00ce050842311c6251c0b38099003a26041a48d8f184a1f5c12383ed19aa111407080330dde037c1358097067d02be0ee8d42814302644c788e3128e059c00e8981008a1b9c38e873f0c2e129c4b88c250f0e0b0405089871676238440a89948143003c0b3801d1302295404dc01712bd003e0b3801d1302003c050895f013502860078167003a260425d800f015e261c0b3801d1302299c667409b923e0c7c02285ed11c6251c04c898f0006256c0bc80af130e10a40078167003a260428387cf0136285c3b7409b81a21a6404d83cd0e2a23ea04dc57305a60a5c109400f8132263c0228003001e10a404d80a10f0e2c3c06640a1808a026c2f583f5001e141405088e3128e04a404c898f003a26044bc88ff123e159418f895b0212080c16581831032227c3f983f3175a2dec17a8381040205bc52340cd89620bcc14c409b803a260404d8613123d026e00e8981001e12340b3809b07a212ca04dc00f003a260424680450816238c4a383f502ce247c2b285c5019a260c46d883f08e9003e00e8981040a02bc4c3800f0b2e108c00e8981002e02dc471894702ce02644c7800301b60fa4257810b0a0e247c0658831048a0c7c4ad86d913b6236c066810d0b0a024422c809b04dd033606680af130e02644c7804505f214b420581fd0e99060e00e8981130636646b8417988b6172206dc0450bd602bc4c38099131e238c4a380030b7a036c283400f803a260400b80af130e059c667800f0a0e16f44f9891e801f00744c08a2f003a260466b8179003a260400b80af130e238c4a38099131e000c007859918ea16ec2f1845b0b92322a0bcc01d040a2602066c0af130e238c4a38099003a) (ReplayFast.packedGroup 6 0x140fd80ad0b4e2c241ee858b047104e601d8138827b04ec4d64107870a035c3d988a900fa093a043ce1f139d00ee00e803b071e0d1c01d4083939e000c4e5405f89220b3201dc01305ae252c083813d007604ec0b985f30c620d5c0ef8179031500ee1258b131296041c1ab82d703be04a404184cd00260b6431882a50be6059c584880108122ff412d825900be09244bb8277058208c411a822f1016204462687a913ca31644d4803b0daa06140438d0d0602081c0b787ed068a1e52125c13b027b041c4a5824b139e004c29682d70c760d5c098813c84970b5c041801d008227242f982a50c622c4c488899b1296041c1ab81df099a004c0b388bb10022ff412489770582021c1c285570cd611a43554249803a2c4c3b541858c62077c1ab8b91102227944d486d50f5231640ff85f319120a94634880b057e059c400825b00be10245fe88271612021c6868385071215640c285390a3e1432083c2d71296004c1258107126a05cc49b82f9032f0d643e4417385ae04c40b94107803a0c9c125894b139e0d6404184cd003a004c16b810712ee12441cf82050fa62722083c2d70026007404181df0c760d640e38249135a15944ed88db102227940cf84cd032e1e344e484df020e155c59a83d10262361a083c3850766041c6f4424993b6236c26682ef0a4e27243a784df0e3a1c94124425d86ee1d62125c01d06ee379a124c2cd12ed05ee1cf849106c605ec1de86e31192068c19f82b1052e0924330418b8ec624da0b9c00313960be41b7408381060b5c49a82d1198a05ca0bdc491073e0d8c0c583bd0ab205ec14a4083803a0c8400e82d70106252c19389cf04ba309a041c2d70bd2252c00e8013162604ec04186311b5a0a946628469112a25ac45d824a8107252c17b89c9056a0d5c041836512ee28fc1608b0114c632ec1328287071201343148456856b0ddc60042af87d6273a139c31b035d097644d8191902a071a0b9c2a7123504960c8812502b5031e06980c710ad0596034885682c70afc0b987e302ca058c1834241899a0812049c2d7026213ac1eb8b1b0722024c2d4419d833a097211dc6eb091635a20f7c12b137506760ce81ee835f21644b541098a1e04220cac0df09a6057209bc0331876037a009c013003a04dc18d81ae826f004c0d78137003a0c8400e81ad00260c9c0ca806f16260b5c4e4896b12960a9431882bf14ae133402c85590aae1544179850f137601ec239858509f6098c4d64195802604e658982b5003904de00e801316260ecc3ac4117894608ea055c067006602ac06f410f896212345338d89026a1462083c11702b503fe2188363077903ae19e82df026d029e218855d0779021e31881d902ce2c2441388010662102411a848e80b31334253854d0aad00e617d80390f6608941138389010d014e03380df0066031c0888a3b0329004e02c80a7139e014c009801d126a28fc49a84fb003a03fc16b863b03b20afc41781071022279409880ea80b3029c00e8935147e004c05389cf06fa252c1ad812900a624d427d8ac312220b5c17d893f1016204440b89ef0f5204e4310862d0c4e283c02c858904062c042f48b7b15e60a0c196816f010f021c0394059803a342c16b84df0d82043c06b80590aa904e61be894b05ae0d6c49f881113ca2b0c00e8d05020e272407581391a16137c6f0410785ae0d6c49f881113ca3414266880b102e007449a81ad0d2e17cc6ff89a9187202bc0e985870a4615fc0d389b312220b5c30383f7198e17740798106814f0074193832900a6029c00940eb859e07741ad83ef015e169c3c785230a6a162c41988f0814f0074191894b06b60b5c58781f50bc613e418e83271236248447982d917820afc49f862d172602b440588110a4614d41e8881713ca26a466884bb18720f6c36a8a73125602dc41980f3014e20ac4858b5d023605ac0ff839680a7004c02989cf135a0dec299894b15860d6c060801d126a28fc16b893f1026204443089e5065d014e00e832300a5039609d832880a7004c6e3801d05ae014c4a58003185a2714071c1dd0be618b4243405589220392029c003092a252c17d82d706b624fc40889e503ba00743168d97064e0902009c01d04e60154071801d1296004c4e7805305ae18ec4a58359003a10c420e881113ca24d427d81eb0b0a15fc1e88443034e0bcc57b89bb136617cc2a289c880270b5c07181df00aa00740018b0f063a07d433185e301d625b44b483590c76004c1528167057a256440084910eea0c2a075c01d0862015427c857f034e2c3c0fa85e301c60c9c07582d6802710c427c857f05e6069c2a88b0f03ea178c2c2831d06b218ec056826507a212ec25983f701c21bac37383cd0426004c23980d700f6143c2ab40eb857e077c094849905b224dc490892b0c620a941ac841d084e313c056880b10262044203840103ee210c4f284c3055d015600e80eb074603ac640894b01d6038c00e82d70b3e0c7c61885f300a90c7e194831f12d90156152863b06b2077c0b3880104b208b41eb8055015a25dc15e8491061503ae00e80eb04e70c8c62b40eb81c60b5c4a582bf01d6273c4d683590c76070e16b813106f103ae071801d01d60c9c194413b864e0072075c2d70c76252c1ac801d02620c9c15f83791251038e00e843105ae157413980e31296)))) (q (q (q (ReplayFast.packedGroup 6 0x5fa019c78701a900be218855d033a0ed453b8067006604dc06f8339005e09aa0cec4310062029a0bfc013003a24d418e88e30b62000c19482d712ee25641468a0513b6236c2b489328063157401886a480d3037c0ad806d00d2049c09589bb02fe215a0b3c7470d95038e16b832906fa252c07182d8829f0b5c317862302730b041a680130e5601041c5814f1b0a09f40dc413180260b5c4ef8795045230dc1548c5c807b007401e8167007a0c6c16b8041007a0c9c0ce84fb0642252c0d681a9035e2724009871f06b6266c5618131027207520dcc1b90471075616b817d101628d44118817057e004c38f835b025201042bf85850a7211dc0e3897707160c2419d8b030eee06e43078238827318e409c41c794ee09420d4c0130642252c1ad81a905ad05f61ad893e807b00f40a9c37d129500f616c81d5025204c400983290e3e0b5c34b862d0f0e071c1a7897703b20bec0a98add0ce2224444a8765146a22ec01e839482a701042ae83990cbe10c418e860702a60a640f7815a82a701042ae83990cbe004c03982431666244c105833d0ace0fdc268815302fa0ab413841d98652071c1a7897703aa0b8c020866d086215740c184f906550756194835b05b2071e16b8329002606a63c387c8833b273c5558678832b1964601825e82ff1cfc0bf418781e6290a0c1c95f028e037c25d815b00d2049c1e44073819e01ca0b4c06d1375059e020855d0305021604284d682cb01ec11f833c81cb1bdc18640418082004c072878705ae17cc0b2801d06de0b52072c16701ca05920b3c01d02ca0b5400980410f160b5c2f981d902ca0074318816909320c9c23481d502ce24da0b4c01300821e2c16b85f303b218c423483bb03aa26bc0b3c167117505960c381690082004c0b282d682d305a400e80410d2e273c0ca819d06e2140c0d4419d803a05a44e7819502c61264488899b00821a5c4a584e1065206b427d81a90afe0d9429c8977147e0b5c0ec80410c62004c02d893e832b007433282d7008218c4234869704660a94009878b0d5e22ec0ec8169139e12640b3c4e102cd016e1c5872b0df2202c4088823146a200c02d874b0eee1a8412d416386ee10c4022875913ae2734594816283171e2c5538a510ec105a60208697046624444cd8013003a0b5c31889ad02d21c7c3c3800b0316252c0ec82a517ea2364448889506ba28d446d88bb086231c43a48a6f03e630dc290846108da34a441981951832065e37c8c5d1751065600985390a8e15f44d984f51269062e0ef835911b105a60b4818786f6252a0b4c04105ae26b400983bb139e0ca400e8a3f05ae010415f826282cb1e1c0cb4163889a065209cc53507aa225c3a740af86a216346c2404185b229a4190816305b2004c534894b027201040b481870e3e0bdc16782d7035a0c6c0d782bf02ca26b427d813100261c7c16b863b06ae077c094841d015e059c40588110a4614d440088e9102e27942bf8bfd191214e44198c5d0f662edc3bb4169802629a45e2816911c1061e16b8a69155e226c0b4c815038e24d20b2c63b018229744fe8da0808329a40a88083129604e41ab8a6913923004020836512ee0a24139815f8026113c16b413994d205440af894b02720d6416b863b14d226b40b2813105b20b5c27d831b03d60d2c1b6416585ae004c3c485f506dd057e0af816382a229a20afc94b027229a40af8e41035d057e1ac82d70c760afc0e1413994d2020c09c8151800630ca09cc2b514d1048e1a08123108d0426289815a815b128c25885370ab1004e1be801280fb054419e407381c2215a02ec5490d4d01664fb8893192100ee063807c8027252c16b80ad00760074009805911e624d416c8003161e0be418e862d082e1f2448d897702720d241ad8491073e0c4c02f81090ab219ac0fe886d00d2017429389290cda358c2b0815e80bb14e417c862d0be6077444c888708d21a9c02e85710ad6230c0c384070ff2327c2a54059929602b400e801305ae0c9c18d896b00e614b41ad893f13b6236c6ae896b129600ec00e89c91a1601644bb8491073e30843de824101270124108823f0a120a6a02cc9c90262007401d8d0b05ae02b41ad893f13b6236c40889e50f52204c430880b1046205c009852d057e24444cd81dd02521c94581874f0c42189c31c803903f2080c0fd84cd09be08e404986c1070a26b410280590aaa08ec37284b10bc226ec1a18b3080e702b401d801d00260b5c2ae819f00e61e3420b89770626031c0b1852701be06740c589ac82c70b5c056891112d600ec00e855d033e01cc31680130f1a105c09c84cd12ee0e7c24885f30d2e266c0ee81290e8a22644438607001611a40b181d30b4e161c367874911aa238446e8817102a1fe44278b490d4e0ee4062416388d217cc48881291122225440b88bb055e1a9c154866b02c6367c2af413983ba080c52b81390f661c8c5ae407d8aba0acc35282ad024604b40b2815680e725ac15f8911133604a4056803b003a0b5c4e48d0b01d20ef449f8385073e035c405881112ee01f440b88230f521c94581833311521ecc09880a302d20ec4039854a840f02dc4fd866c831701a444641858dc6017a0bcc4cd0b3615342ec4173862201ea09cc5891032207444987a91082334c4d440ad803a04e40434005869a077409487b31606) (ReplayFast.packedGroup 6 0x2b644bb88d5071600ca065c10103a605f2012c07902a60b8c4b580cb03fa087427d81ad03be009410483f705561b840bf81f1037a176c06e86b30b0908260ef84fb03fa122c0bf81f1037a114c12441df89f607f410e81df045206dc2c2857f08a611dc359855307ee01ec10485da8197054c15f86970e3e04a43c480cb039a00ac2b2819f04d60d645a5880f1016276c71c852b0a3a28d446d89b31ac214fc46b426b80561e24488821f032300f44bb40cb84d609f40c888e080eb032c278869501f21d0c533811508ba01d4013428983fa2b2c2bf84770875056638f878702b10a1e1b1812b02b908fe3a0823e80f301e40a94285894e05f2002c9b7000909f62a78004841b083400241bf87f20012068c0d10009037606e80048017002c0df427786320012139cdf1000900d601a800483cf079c002427185da0012135c28500090996005848280d701ac0024027804e00120f6c1ed0009098e1a9800484bf160c002425997c20012127c8cb000906c60d8800483cb0794002424b871a0012124cdc10009090655b8004847f3534002423d982e00120a0c141000908ce18a8004845f131c002422985b60012110cd450009005600a8004800f001c002421d8b2a0012108ca8f0009082e43d80048043002c01041fd8bf200120f9ca55000907be5b7800483d717ec00241df95fe00120eecb4500090766424800483ab391c00241d38d3200120e1cbe3000906e65bb8004836f2dc400241a98fee00120cbcb61000906565688004830712b4002417f844200120becccf000905a6689800482bf1e44002414f9456001209ec797000904e600587c6826f2eec00241318c960012089c649000904062dd800481fb16bc00240e380160f8206cc6470009035632d8004819316cc002409d8b6e001204ac5b90009022e2de8004810f1664002407f85fa001203ec64f000901de00284cd0b2a17e417e84df050a083403f85d880c300142ca85bd1a8a333c1098043064901660d684fb0aca15740ad8a17030628ec04a857c8083001426685950bf2083426f8aeb0199009600285f905fa342c06e86bc802700142ca85f9041a133426f823d01b617642eb855b00ee382c1fb853705b5002e2d18005800a007418e8c7f000b002c0028929001604f2002c013004a001416b837d129601640d7878b008225b41ad87c8808300740208aab032901661be894b003a010402c832700fa2aac0308c0310fa135203ec0250026001416b81dd036d018600e80410c22196202cc37d1296004c1b58059003a0094005800500820b5c4e78aab18021e2c49a806104ee25dc405872b0716205c51a88a9154e1dc4077824d136614e46bd406186fa252c020801d00b2273c55589d680b30b5c0098025000a2f14470881502f9009600e8041004a266c1678061063a0162030c55d0cb2300c41c86b110fa184400883be80b3238c2d8895d057e0b5c0948013078e0f044cf846b11220b0a01ec55d00d100ce2e181b4805f15740c981a30d4a29dc03d823f00fa09c2012c033005e01042ae803d004a1d6201ec0410aba0c9c33c402f800a004c043803d0f1200ba01ec911064e23ca017c04106fa252c6ee8013010e0b5c0ee8005043e00f40178041001624a449a892b0cda358a017c19f00260b5c0ee8041000a00bc193811e807b00146ee84e9010e0df402c803d05b10166002801306fa252c16b82bf0a7e1c7c1b585f30c5a26642348d2111421474295866f106601640cb8a4718ba23bc47680f50f62214c4e9405985ae17cc00282a908de013446187f916c500f60098005008200bc19380c8805f31dc005c02f0006002c10e403386360a9a005c02f11c616c401980c1000a0b5c0ee800b12ee16ac4c2400b805e002c47185b100660304002852905ae07745f68cde80670104017801d001615743ac83270049002e017800b1b8d00be49a801d147e0074020800b139e00bc32b89c8805f266c488837d1296001400982d712de03f444f869280170b5c002802f00160b62017c13b126a2634002852700261e2438f874505ae266c48883471586252c094802f06b603a44e48a0f05de17cc1b3889906360c0c02c83dd07be221c4b588db168e22e44738895017a12840e9808b026100be1a3894b000a149c00987890e3e0b5c080874c800b00f4684801d005e0c9c020801d005e06b40028061006627240e3806708ee0274089858480670014020802f002600740d6806101aa273c06c871f068e252c01982d681ab308402282611011018601783471586007418d896b12960b5c0608b491026204443089e500c214cc1974061800a273c00e8041184219e2002c02f003a28fc0208013003a00142ae802f068e25dc561894b05821cac4cd81ad05ae0e2c06a89cf069e2af4184815f101620444ed822d102e208c4f288db0b260cdc2b489c91a160ef4071874f0c421b2c03082710a0a05a2071c2d712ee00bc1a3894b01aa273c1a7801315862af44ed88db1022279419b880b102e164c411838b000a0b04395899b0a42059c0e140d580820074002855d0cf10016017834712ee252c00e82d704ee202c40888171046279451f8041005e0d1c4a582c113360b5c009838b01aa00144e7814f00de12fa06ac2d701822bc4299880b087e208c3138639027100be01e8935003a010407188e3005e)) (q (ReplayFast.packedGroup 6 0x75c20e89431016272440b84df03fa00ac0fc87b3070a081411980a0804b273c010832b12d6252c00989ad0a4e00944e4878d006e03041ad84eb131100de4e7802513921e340948013135a149c4cd891109d617dc01a8977069e32a401f83050242205c44088b91bb22c0c14885110f5618942374035833e157418980c700d100864b5894b057e004c4d689cf0a4e1e24195814512d6273c3c48013135a1c7c66082bf0a4e266c488809f0aba25dc01089c9006a011401b89b2808b11a42fb84eb0e3e1e240948527090214fc34e86a30fd2216c69088690fea21741ec862508022fe46328264806f00dc0f281ed018e215c249812705be2caa01bc695033e087401e80c70222051c16e824303961b9c3a085d5010900d60cf8013043a00f406980c7005b07940ca40278d2a12f423485f709d61e2438f8cc10a4e2ed401f8305061e238441e8881117207e40ba80271495008600981fd00fe342c0748a97004100ae266821d09be07f42ec4027843a17742ec83f10cd62d6467e82a10fc5009626f81fd00fe342c35e4023825609840d1819314ee0592010c137005a09d200bc4dd016209a2009c0230276004c09780228027004c011821d0042005c27d8025099a01da012c0230026008400b84fb129600144e48025093213844b5899b122205044c68755035a058c0df8ac50c4215fc53389770a7202dc0eb805b075100860288022802f004c00b815f004d005e00b84cd0026252c00289c908d200940a08023043a123402e83f7005600d40eb82a51a0e12340128499002613840a08023043a188407e8aef016e2dd417880991022178442781c8802f004c4a58005139211a4012896b133624440a0898d0f1600840af8045006a0a9400b89b300f62cfc357866f0c6e00dc4918976806f14fc3c5872b0716367401b818b11de07ec28f8082802f0094009894b000a27243c580168043004c4a5800513921e2c4c6846912d6266c48880250282141401089b30a7e00d4152807b167e1abc33786210c6e01143ad836512ee367401b88ef03f6020e40a82c7075101ee15281d709d214fc45b88c31182205c0fb8a350ff2221c1af821b058a0bfa010c01312d6009400bc02309e2008400b8ab112ee02dc395838b075214944054077837e032c17980cd0332043c0444061843a044c109402b843a00aa02ec48b09e214dc0668017142e10ac26d80fb026900ce06581be8057177404c808a804f004c0a087548043008c10e84f10d2a122c066817f004100964c6824b00250086011821d09e21a540bb8084802700740418012803f0d3c39282c10f1a14b41aa82cb1952327446a8881003e074405c8823119a15d43cc813f03120cd4199827f0f55004e4c680250026009c0a9802309f6008426681ad0196273c4b589c9006a107440887a905fe07e4192857f0b0a05f44dd855108e612cc03d850f0475009e0fe8032802700844e7815312d60094009898c80430094010898d004613ec10e81ad019609641278061005607940648b75096d00864e78153004a03744c6897700ee27244b5899b12220b8c26680230932087401a80210aca067c2ae8109053209640508d03049e153410982d3079a0fdc1e586f109e203e4059811502ae023c013402188d20d3c3c682bf025214b41aa82cb195232744708819107a22e400f81d1017220545818dd91b761e844588837106a04040928021083210dc02e4125882a103c27483c28213157408440dd804a00742668491004608741cf8c210f7a2dd406e8259049e08dc42b40dd899a087406e411f835a0312084c023033e159426684b1024a042406f806701ae05ca080c04d042e1c6206ec49118420e7c3de848d06d21bc41398424819b12341b4823f02fe1092065c2f30afd0316248839f18420b92045c21d0bba32842eb4025931a0094041c31b004500964cd8024804724d40078083028224d434181eb043a0c7438d802305562ad42ee81830131020e49a868303d6000c10e88e3001e07d418e893705b20be438d80231b7e0aac2eb81b908d20254335891d0c4235443928cae80f32e440d7404185f21e2c0414033843a083426f8041019a05541fb4013802610744e48811109e09e2015c1ed03ca133410e82ab0796076404e817d094e15340548178804b00744e78079004a25ac01589c902a60afc07384fb1392016401981e5036d00ce1ad8787057e1c7c4cc8033016e2dd436c81b31016276c41188db15b234ac3f7862104e225dc1c58238806713ec10e816104b2032c045817d043a06dc3e7895f048a072c2e982d2805700944b5807913921e1c0a982bf122200cc0e6802b02b2087c2b2819f032100ce4e48153057e039c019835b14c214b447088df102a221c4f18761016e01d655889b2806715940cf855d00660d3c021c06912ed00ce01a84690f0e0afc488871f025212640198ad9168623544708817102a1fe417489e303a2085406240338f0e15940cf855d00660a642348911043a12643108625049e022c1e880dd09c613a4533824d1366099c4dd80851c7201d4021809f10ae19a44bb40dd806a0afc48881290932037446a88e111b6205c40a87f9107e0ba44f1841503a2085c06240dd8aba067c2b289110e3e2ed465a8e39023e01a44d98dd912ee03cc1c586f70b2500ce488821d0442032c31080690a0a) (ReplayFast.packedGroup 6 0xb631a8359195d00a600387890dea186454d8d46804f2dec52782fe804b10c41cf8313092200ec07f4023886225ac01089770aba00c401182588043245c003401386c600540bd84910026142435a82b9025a1bb416e809516ca027200cc0070a4e080c3c4871f01d20ff4187874c802b0d8c0c2801382f60e7c2488122802312e437084b9117a1bac373848d079a093c06880d91575003e2b082930679001e00c800f00260064008801502821a0c0f5821d063a0c8c38d8241049608442d884e3029e001c0278dbd006e08f4615802106ae364429482eb1026218425583d103ba22240e08ac505c1008601580118032003c00c832300320c7400c8013048200642d88025004200dc0088357002636442948937004a00642d8868303d60be438d84e31312246a010c025002200dc49b801903d6004c0f78ceb004a16c4010835b05b2246c49088f3004d00460088a650031004600c8011001e0c8c00c40118032004c007802500220902012c3270031004600c800f0b621a0c0f5801300221c6c2808007099e01546738959004a24dc2d882f90e4a02d416c40258032003c00885b1006e24dc010c0190d0607ac38d80130a02001c267805512b2339c2718129043a0be4293872500420d3c65481e9017a030c0f381cd1236206444081a9020e02b2008c019008200440148937003216c40f585270e3e0d643a683fd11c2205403c891b124223cc013892a8023006402080130b62003c001800707e200dc49b82d9123624844798dbf0a4e1c7c2758469013e25dc00881ed03ba07cc1e88621004a1032008c55d003207ac008802d01b201b420f802f024e057201bc013125100a600c85b10006004c4b189af13560afc07340218a4e3272008c01903d6087400882df05ba0f2c55a401180321a0c10e802109ca0da40084021803207ac10e80210e7e1d040d88dbd1569008600c8683028e0f3a00cc98d126a0c6c00c8021006e2632010c021003200a4042804500c226ea022c98d004200a400c82f3126a0504266855b0a1e06ac2c084610cd61d5412f86210ab2252c02289c9073e25dc1528afd0bee316a00cc98d18ae00a40108013135a273c4b5894b065606b400c853301820d6c4f1881310c2125c4d98051834e158a00cc053065625ac4a582bf0052008400989ad008a27244cd89110bee016c31a835903ae0a9420e881310221ea440182ff00a208ac12d81f903fe012c0268325137610b400c80650f6a1e6424280bd01e21edc0b5890a80b700840d68029099a047c2ae805b00ba044414c89ba80a7008419581ad129600a402289c9099a25ac25882f30ab615642c0866b0a1e0e7c06b84610bee014c31a82a518b61072029c1ad0aba014a014c96b133624440108013043a2634014814100de092c01589c9010a00dc4a582bf06ae018c0af89bb0eae04140e1860912ee178c1c5872b054a075c5068375101620440fd88230f52200c6c5822b0812012c686406380422634014824b005600dc4a58013135a03044b5893500de27240a0899b1222141415d8ac50eaa26cc4bb86210902139c031838b09ce12041ab80c1100e242c405881301e6208c4308d55015d00de0a0825702be2772014c98d18ae273c38f8013135a25ac4cd891112960afc014803712ee0d3c1c580690f0e039c01f8b85013e205c41181b50a4201ea034c93512d60e2c4c68021139207f4131809b0e3e25ac37c807107ee08bc335867f137611c40358a831a1614e410c841c806f00a44a5896b057e1c7c4c68013135a008401b878701ce2e1412c8431065600c661080690062031c12181e504d900de014894b002626b44c6896b004227240fe8263013633cc1958037083a204c430808b137611c40358847011214cc0608497136613d45b5408986c60222045c1fd043a19fc6d8873f0151022601081fd04c6026c679807107ee08bc33f89bb08e231ec0358a830222211c0c0815a80e333cc27a8288806f342c03881c68053252c4b582bf0e3e004c4d6899b122214140148977069e0e2c01b878701ce00fc5c2809f102e208c0da807b8a5e164c4ed86cb17a900de4bb8421002626b410e89c903fa24d401b85330182022421f4037804226340d6896b12ee0e2c2828013135a1be422989b3090200dc20e81d710160c245388817034208c411a8593027203d407987d4806f07f403d4029929625ac15f871f131a004c4d680210e8200a43c380e7170a308401b8431050e04ac0ad806704162f22014c421129625ac38f8013135a2634010821d139207f4074832b0052201c4ed88db14ba022631081c2805306b40fe874106c60a1c095815b005204444728acb08ee2f22030c061064a17542a68179051e09da042c14101aa1d52041c50b091101160fe804480f7004c10e813c80ef33cc062405b843a1534253813100b50176218857f0aba10c42a880ab0d4a035c053405b81520c92028c1fb03a20892016c013043a00b2018c2b314ee00c2022c045043a137c11980da808b133410e84df041d00de1b1802280430dec010896b002626b44cd894b057e001427589c908d217dc01b85290182263412581d7054a0d5c5d1868f024220643f9888104560ec40b881890ad900de010898d0057050412e402180422632012cc950e9100861be8013135a273c293896b043a252c01084cd004a))) (q (q (ReplayFast.packedGroup 6 0x205c4308bad092e0e1401689b2803701fc0d684fb019631ec05089bb09da0b4c0db4013800e25ac01589cf002617ac00d80238b82001a00dc007002617ac34b802b139e25ac15f81ad0252266c488802500b225dc4d68203069e01444d983f30902139c13d80f5002a278c4a88c611016163c290852f03ee0fec6884015800e17ac15f83f30022080c273827b01e603d4392834f018600543f8880b05ea2af40e88186802b001c0618481057e04a441181f713de0adc68883810b22020c0004013800e00ac4e7896b035a266c48883f5139217bc0748203002a2e440eb85c91976202c151829f0096205c5bd8bad070a05bc5d7802d0376061c4d94009926a0c6c0038005126a06b44a5896b0036008c2f580130012273c1b08499062d0026003894b0bd61c7c3c38009198226b2004c78709f60022009c0070ce2006c4b581291336244412589cf0e3e0d6c3c382030596117c44f88e707260dcc3b683f3061e004a011c007000a252c49a801b12d60afc0d68129133624444e4806f139e1c7c1ad80230bde080c2e4841d03ae32ec151829f1016204c4ed89eb008e012c40b87ad11b626cc1648bad09ea03bc1c981150f56063c3d180b70f9a053407b80a3014a052415b85230b1e2142011c0070036272403789cf06b625ac15f81ad1336244403f8d0b0bde008c4bb8251038e30841c2839b073a11dc5d688d1103215bc406824705d207341364023800e0d6c38f82bf17be0e2c40c880d104a1b643468bcb1b0a0ccc05f80b910f207441408119023a114466c83f308f5006e01589cf003600c401589cf0046006e00d80070056273c4b585ef0b92107414e880b102e2eb41c280ff0265006e00389c90056273c4b582bf035a01fc685855d003603a41c28bad1032203441282e9039a09d41368067045a071c47e4031800e0d6423c402d834e128c27a84d70dce045a013c4fb0065006e68580a6802734cc69587ef17cd002600386710e3e18d41ac802d1a62118446a857d146a30fa002c0051222266c4a58469126a00241258ac512ee004c4d984e9147e006600383f303ae0b042f582030826004417f827b009601343f881cf030d004e0038009003200ac1258935000a17ac4a583f50946004c18d83168027001c6bf8d7912d603bc1018026801324d4002894b003228fc0098007139e1e34234899b1222080c16588190fe622e45bd8bad05ea314c0b78baf003e13a400440138636001c4e785eb12d61704003896b139e1e344cd8911006a25dc1a780090ba226b42b2800b89d2001c1f9834f04060afc3c685eb025209ec54380f3001620ec422883d13de20543fc89f70b9a278c00d81a5153d002e0038203057e17ac13d83f3002211a4692847516b2012c1e8800b030d004600383870ce63362005c1b300210026003834f0406266c48889b3061e38e45ab4005801200144e44009800e0064488899b139e252c4e48935063625ac15f85ef01d2080c009852d0012075c20e8cbb0b92202c40989db0096013414f88170f5a236c5bd8af902de2ebc3d5872503761e643a7811b017209540a54009800e273c00c894b139224d418d85ef01d2004c296896b04060afc094899b122201fc68580091016204c408881710461eb43d48af9070a002c4bb8725160600e40e681db03a200c408d80b902960cd402b822d04dd00c63ca87cb0041002e0038d0b092230843de80928013001c4e48d0b00fe00644e7894b126a0c6c2f780e9002625ac15f81291336244434686d905d2201c05b80b9039a07446848dbb00121f2c4bb8021001613a403a4021800e205c5ca80208017001c39280b9017e22ac43c852d057e20ec43f88d50e9e002c018804d191e2eb440c882506620ccc1408119027e33641f9840308fa15b2018c007017e02e43d08835040610cc16380e3153e182c208838307e605b44534021800e080c40b81f713de03dc0e283f30bcd004e003831b12d6080c15f899b1222067c00a801303ae107465d85c912ee202c4ed804b009a0a7c39281bb102e208c46d8b7b15f2061c64789b30f3238e4051874f04a60cd200ac007057e157403f8d0b077a0e1406b8bad00ce2064573827480130e7c61080090091004e00a817b0d6e004a00cc0191296008449a831b000e092c23485eb0f1619c44b58007054a080c35687c105fd0086003802109d6252c4cd891100321bd44e4807d049600ac04b810501820d5c4bb82c10e5617bc0eb89851016204c41189ef0e5e073c43080bb095612941e983d90daa16343cc8a93011a0cc408c82830f55006601089cf1296006449a831b000e1e244cd89110dea25ac15f81e0803300844e7894b126a0c6c4e4899b122200644b540219c820082014c08703ca0252010c0070042252c01485eb12d60d841254029800e00844a58911133625ac60082bf06ee0d94555897703ae0e2c5ef8819103a203441287a90752219405f804d1249008600380211222266c4e7894b12d60d6c5e2820311aa0c3c0fb89ef17550086003832b033e273c4a589ad12d6159410180310aba00a44e48021008500c600382bf0f12266c488835903ae27ac01b880e80530afc3c4899b122200c44bb834f013e00a401bce39136500c603f802f04e201cc01e4029800e0e2c01487890e3e1bd42748aa701ca23bc473882913ee2ed456c852b02cd) (ReplayFast.packedGroup 5 0x313423488f3125613a400f40179842003a00ac005063a001c0028009064e12f42d8800b06b60be400982d10bd6248447989290042246a005c005064e002c01589368017001418e80050b62002c00b8327001b001c2f580231235002e002824b064e24dc003800d000a0024193831d0aba002c21880250b620b9c4ac8ce7002e17ac146892111e6246c49589290406139c240801504f631844a889fb01ea1484297858f10160fec624400d8016001400184f900190096002800909e6069c2bf400b800a0c9c1258937000e00142ae831d064e005c2d882f9004a003c673828d124223cc48d892b00161744494400b800e13a410188f3124204a400580b7040e3274405880d0a5607dc4f785bf0389003e003800500122c3c001800e804b001c00b8469000a0be4004855d063a0c9c58785eb0b6212f4009892111e6246c49484eb0a4e00841468ce7073e017c02a866b0a72146c2b586a5110a0ef44278db3005d0086003852709d6080c15f8129007e0c3c090888310ee34ac1e28020801f0e7c02f800f00a9005e0a880048027001c0028009161e0fd42778ce109161fac29b8017050a0752004c005064e00142d880090036004c01883288027006c00280090b62004c0128d91065224a438f878706b614cc3a688e1102a0c744f1891a804b001c00d8005001216c418e832912361c7c3c3845f183a0e140ce8ce68027001c00d8005001216c4094800307ea0c7427c800d065224844798ddd0f0e0b2c40c889f11ce2dec1b980ef07e6177c495400d886215742bf85850122037c0ae80cf01c228ec1458197028d002600380050b62006c33885eb00120a9c48d82a503ae080c0f18b3e8013001c00d85eb08d21e2c3388013000a16c4094824b124223cc49b89290e3e0034275852701da294c31285430a7a37dc419884b167e1f9445b88b9118227844fb888717f22f1452580091bb2063402583d9018602043cf401b85a20012009c005063a001c002800307ea13145648932801b001c38f83a70c6623744278d268013001c3c5867113de28d41f1895313bd001649a831b000e24d4002894b0012006c0068013062e001c006801b0bd625ac0d680270046273a006c01312d60afc0d6824b139e00344d680511366120427389a4801b001c009824b139e0d6c00d85eb0d2e25ac15f81ad093213ec06582590406003401488a302d205f40e981cd05d2202c40888170f522dec5d982268037001c009896b0252266c48883f5139217bc0378203139e0d6c0128d09021a006c4d9841d0b9232ec1f9880b05460a7c025881713de2dec2e68591030d0096003835b018214cc403880b1026)) (q (ReplayFast.packedGroup 3 0x80c011835b02521b6455e868d017e02e40e88dbb00260bd43f887f3104627bc4fb82cb0702173c2e6869b02860002009c0070f72323c0c381190216353c4128c128013001c006800b000a00245878003073e0314610805f00aa01dc0cd829305e603ac100400f800e0014006832700120fd427981a70aee13643738493022e0e94081400d800a0c7400283270026003400285b1000624cc49b824b124223cc495891b08d213a400c8ce706ca003a009c007001a002c00285b1064e004c6c885ef003624dc48d822304950036002831d000a0c9c00a80050b62002c17c8129000624cc006801719ce25641aa872511aa) (ReplayFast.packedGroup 2 0x1d06fa001418e8005001a0c9c1948007000a0c9c001800f126617ac00585b1025224ac1f9892111e6246c01182030012339c000880b1022203440b89ef0f52042c5bd85cd05ea03cc2c88c8f0f3237646dc4001800e0fcc15f80110e4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h32 h36 h58 h60 h92 h100 h110 h122 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3530,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z924 20),(R u36 Z1822 36),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R u7 Z336 7),Z3759,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1145 7),(R u57 Z2067 57),Z2834⟩,⟨⟨Z535,(R Z3910 u32 32),Z535,Z535⟩,Z1359,(R Z2271 u100 100),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z746 71),(R Z4070 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1549,(R (R Z2485 u110 110) u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z982 20),(R u101 Z1891 101),Z2753⟩,⟨⟨(R u1 Z392 1),Z3787,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u20 Z1189 20),Z2132,Z2868⟩,⟨⟨(R Z625 u5 5),(R Z3946 u12 12),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 Z1432 92),Z2335,(R u57 Z3110 57)⟩,⟨⟨Z797,Z4121,Z797,Z797⟩,Z1586,Z2537,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1053,Z1931,Z2776⟩,⟨⟨Z459,Z3831,Z459,Z459⟩,(R u57 Z1242 57),Z2185,(R Z2909 u128 128)⟩,⟨⟨Z654,(R Z4002 u32 32),Z654,Z654⟩,Z1496,Z2389,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z845 65),(R Z4155 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3390⟩⟩,⟨⟨⟨Z265,Z3713,Z265,Z265⟩,Z1112,Z2011,Z2799⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,Z1282,Z2222,(R u121 Z2937 121)⟩,⟨⟨(R Z704 u110 110),Z4040,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1528,Z2430,Z3213⟩,⟨Z884,Z1737,Z2646,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,(R u36 Z1834 36),Z2700⟩,⟨⟨(R u7 Z342 7),Z3763,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1161 71),(R u57 Z2080 57),Z2843⟩,⟨⟨(R u92 Z575 92),Z3927,(R u92 Z575 92),(R u92 Z575 92)⟩,(R Z1365 u28 28),(R u37 Z2285 37),(R u121 Z3036 121)⟩,⟨⟨Z762,(R Z4074 u32 32),Z762,Z762⟩,Z1565,(R u57 Z2490 57),Z3267⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u20 Z995 20) u28 28),(R u101 Z1901 101),Z2760⟩,⟨⟨(R u65 Z415 65),Z3806,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u20 Z1201 20),(R Z2142 u58 58),Z2881⟩,⟨⟨Z632,(R Z3951 u12 12),Z632,Z632⟩,(R u92 (R Z1441 u84 84) 92),Z2342,(R u57 Z3117 57)⟩,⟨⟨Z801,Z4135,Z801,Z801⟩,Z1591,(R Z2565 u58 58),Z3335⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3663,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1060,(R u101 Z1937 101),Z2784⟩,⟨⟨Z469,Z3837,Z469,Z469⟩,(R u57 Z1250 57),Z2194,(R u57 Z2920 57)⟩,⟨⟨Z675,Z4021,Z675,Z675⟩,Z1500,Z2404,(R Z3179 u58 58)⟩,⟨⟨(R u65 Z856 65),(R Z4162 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2615,Z3412⟩⟩,⟨⟨⟨Z290,Z3719,Z290,Z290⟩,Z1121,(R u36 Z2028 36),Z2805⟩,⟨⟨Z489,Z3883,Z489,Z489⟩,(R (R Z1310 u28 28) u58 58),(R u36 Z2228 36),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z716 7),Z4046,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,Z2435,Z3226⟩,⟨Z907,Z1758,(R u20 Z2651 20),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z967 u84 84),(R u36 Z1842 36),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z364 71),Z3775,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),(R u121 Z2102 121),Z2856⟩,⟨⟨(R u92 Z588 92),(R Z3933 u60 60),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1373 92),(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨⟨Z785,(R Z4078 u32 32),Z785,Z785⟩,Z1571,(R u57 Z2503 57),Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R u37 Z1907 37),Z2766⟩,⟨⟨(R u65 Z427 65),Z3821,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1217,Z2158,Z2886⟩,⟨⟨Z641,(R Z3955 u12 12),Z641,Z641⟩,Z1469,Z2347,(R u121 Z3132 121)⟩,⟨⟨Z809,Z4141,Z809,Z809⟩,Z1604,Z2580,Z3339⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3670,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1076,(R u37 (R u7 Z1962 7) 37),Z2791⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,(R u121 Z1268 121),Z2205,(R u57 Z2924 57)⟩,⟨⟨Z680,Z4029,Z680,Z680⟩,Z1508,Z2411,(R Z3184 u58 58)⟩,⟨⟨(R u20 Z866 20),(R Z4166 u60 60),(R u20 Z866 20),(R u20 Z866 20)⟩,Z1712,Z2626,Z3430⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3733,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1126,Z2051,Z2811⟩,⟨⟨Z505,Z3888,Z505,Z505⟩,(R (R Z1314 u28 28) u58 58),Z2253,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z723 7),(R Z4050 u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1539,Z2459,Z3234⟩,⟨(R Z911 u84 84),Z1765,(R u36 Z2659 36),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3574,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u20 Z974 20),(R u37 Z1876 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z369 71),Z3782,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1175 71),Z2117,Z2860⟩,⟨⟨Z602,(R Z3942 u12 12),Z602,Z602⟩,(R u92 Z1424 92),(R Z2325 u110 110),(R u92 Z3098 92)⟩,⟨⟨Z791,Z4096,Z791,Z791⟩,Z1580,(R u121 Z2523 121),Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1046 u5 5),(R u37 Z1912 37),Z2770⟩,⟨⟨Z446,Z3827,Z446,Z446⟩,Z1228,(R (R Z2168 u110 110) u122 122),Z2901⟩,⟨⟨(R Z649 u69 69),(R Z3959 u12 12),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1487,Z2382,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z823 1),Z4151,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u92 Z1643 92),(R Z2589 u122 122),Z3384⟩⟩,⟨⟨⟨Z258,Z3707,Z258,Z258⟩,Z1098,(R u101 (R u71 Z1988 71) 101),Z2795⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,(R u121 Z1276 121),Z2218,(R u57 Z2928 57)⟩,⟨⟨(R Z700 u110 110),Z4034,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1518,Z2418,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u20 Z877 20),(R u36 Z1727 36),Z2642,Z3449⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3753,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),(R Z2058 u100 100),Z2829⟩,⟨⟨Z523,Z3905,Z523,Z523⟩,(R Z1339 u122 122),Z2261,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z739 71),(R Z4065 u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1543,Z2470,Z3253⟩,⟨Z917,(R Z1814 u100 100),Z2674,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z926 20),(R u36 Z1825 36),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u7 Z338 7),Z3760,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z2837⟩,⟨⟨Z540,Z3913,Z540,Z540⟩,(R Z1362 u28 28),(R Z2273 u100 100),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z749 71),(R Z4071 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1552,(R Z2486 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u20 Z991 20) u28 28),(R u101 Z1892 101),Z2754⟩,⟨⟨(R u1 Z398 1),Z3789,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u20 Z1194 20),(R Z2138 u58 58),Z2869⟩,⟨⟨Z628,(R Z3947 u12 12),Z628,Z628⟩,(R u92 Z1433 92),Z2339,(R u57 Z3111 57)⟩,⟨⟨Z798,Z4125,Z798,Z798⟩,Z1588,Z2541,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,(R u101 Z1932 101),Z2780⟩,⟨⟨Z460,Z3832,Z460,Z460⟩,(R u57 Z1244 57),Z2188,(R Z2910 u128 128)⟩,⟨⟨Z659,(R Z4014 u60 60),Z659,Z659⟩,Z1497,Z2392,Z3155⟩,⟨⟨(R u65 Z847 65),Z4157,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2601,Z3397⟩⟩,⟨⟨⟨Z267,Z3715,Z267,Z267⟩,Z1113,(R u36 Z2022 36),Z2801⟩,⟨⟨Z485,Z3880,Z485,Z485⟩,Z1288,Z2223,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z710 7),Z4041,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1529,Z2432,Z3215⟩,⟨Z895,Z1755,Z2647,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R u36 Z1838 36),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z343 7),Z3769,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R u121 Z2093 121),Z2850⟩,⟨⟨(R u92 Z578 92),Z3928,(R u92 Z578 92),(R u92 Z578 92)⟩,(R Z1366 u28 28),(R u37 Z2291 37),(R u121 Z3037 121)⟩,⟨⟨Z773,(R Z4075 u32 32),Z773,Z773⟩,Z1566,(R u57 Z2493 57),Z3272⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u20 Z996 20) u28 28),(R u101 (R Z1904 u69 69) 101),Z2762⟩,⟨⟨(R u65 Z418 65),Z3813,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1206 u32 32),(R Z2143 u58 58),Z2882⟩,⟨⟨Z635,(R Z3952 u12 12),Z635,Z635⟩,(R u92 (R Z1444 u84 84) 92),Z2343,(R u57 Z3118 57)⟩,⟨⟨Z802,Z4136,Z802,Z802⟩,Z1592,(R Z2566 u58 58),Z3336⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3665,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z1067,(R u101 Z1938 101),Z2786⟩,⟨⟨Z470,Z3839,Z470,Z470⟩,(R u57 Z1251 57),Z2196,(R u57 Z2921 57)⟩,⟨⟨Z677,Z4024,Z677,Z677⟩,Z1505,Z2406,(R Z3180 u58 58)⟩,⟨⟨Z859,Z4163,Z859,Z859⟩,(R u101 (R u65 Z1698 65) 101),Z2616,Z3424⟩⟩,⟨⟨⟨Z291,Z3721,Z291,Z291⟩,Z1123,(R u36 Z2029 36),Z2806⟩,⟨⟨Z490,Z3884,Z490,Z490⟩,(R (R Z1311 u28 28) u58 58),(R u36 Z2234 36),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z719 7),(R Z4047 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1535,Z2456,Z3231⟩,⟨Z908,(R Z1760 u100 100),(R u36 Z2653 36),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3569,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z968 u84 84),(R u36 Z1843 36),Z2722⟩,⟨⟨(R u71 Z366 71),Z3776,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1171 71),(R u121 Z2106 121),Z2857⟩,⟨⟨(R u92 Z592 92),(R Z3934 u60 60),(R u92 Z592 92),(R u92 Z592 92)⟩,Z1378,(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨⟨Z787,Z4091,Z787,Z787⟩,Z1572,Z2511,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1030,(R u37 Z1908 37),Z2767⟩,⟨⟨(R u65 Z430 65),Z3823,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1222,(R (R Z2164 u110 110) u122 122),Z2888⟩,⟨⟨Z644,(R Z3956 u12 12),Z644,Z644⟩,Z1470,Z2348,(R u121 Z3136 121)⟩,⟨⟨Z811,(R Z4144 u60 60),Z811,Z811⟩,(R u92 Z1633 92),Z2583,Z3372⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3674,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1080,(R u37 (R u7 Z1971 7) 37),Z2792⟩,⟨⟨Z477,Z3868,Z477,Z477⟩,(R u121 Z1270 121),Z2209,(R u57 Z2925 57)⟩,⟨⟨Z683,Z4030,Z683,Z683⟩,Z1509,Z2412,Z3193⟩,⟨(R u20 Z868 20),(R u36 Z1723 36),Z2627,Z3445⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3739,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1127,Z2052,Z2813⟩,⟨⟨Z509,(R Z3895 u12 12),Z509,Z509⟩,Z1322,Z2255,Z2999⟩,⟨⟨(R u7 Z725 7),Z4052,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1540,Z2460,Z3235⟩,⟨(R Z912 u84 84),(R u36 Z1773 36),(R u20 Z2660 20),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z976 20),(R u37 Z1885 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z370 71),Z3783,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1177,Z2119,Z2861⟩,⟨⟨Z605,(R Z3943 u12 12),Z605,Z605⟩,(R u92 Z1426 92),Z2330,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z794,(R Z4097 u60 60),Z794,Z794⟩,Z1581,(R u121 Z2525 121),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3652,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1047 u5 5),(R u37 Z1913 37),Z2771⟩,⟨⟨Z447,Z3828,Z447,Z447⟩,(R Z1233 u84 84),(R (R Z2169 u110 110) u122 122),(R Z2906 u128 128)⟩,⟨⟨(R Z651 u69 69),(R Z3965 u32 32),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1489,Z2383,(R u121 Z3143 121)⟩,⟨⟨Z833,Z4152,Z833,Z833⟩,(R u92 Z1644 92),(R Z2591 u122 122),Z3385⟩⟩,⟨⟨⟨Z261,Z3708,Z261,Z261⟩,Z1102,(R u101 (R u71 Z1997 71) 101),Z2796⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,(R u121 Z1277 121),Z2219,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z701 u110 110),(R Z4035 u32 32),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1519,Z2420,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u20 Z878 20),(R u36 Z1728 36),Z2643,Z3452⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3754,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R Z2059 u100 100),Z2830⟩,⟨⟨Z526,Z3906,Z526,Z526⟩,Z1341,Z2262,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z740 71),(R Z4066 u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1545,(R (R Z2482 u110 110) u128 128),(R Z3258 u128 128)⟩,⟨(R u20 Z919 20),Z1817,Z2675,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,(R u36 Z1831 36),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u7 Z339 7),Z3761,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z2839⟩,⟨⟨Z541,Z3914,Z541,Z541⟩,(R Z1363 u28 28),Z2276,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z751 71),(R Z4072 u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1553,(R (R Z2487 u110 110) u128 128),Z3263⟩⟩,⟨⟨⟨Z61,Z3591,Z61,Z61⟩,(R (R u20 Z992 20) u28 28),(R u101 Z1898 101),Z2755⟩,⟨⟨(R u1 Z402 1),Z3791,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u20 Z1195 20),(R Z2140 u58 58),Z2875⟩,⟨⟨Z629,(R Z3949 u12 12),Z629,Z629⟩,(R u92 Z1436 92),Z2340,(R u57 Z3112 57)⟩,⟨⟨Z799,(R Z4126 u60 60),Z799,Z799⟩,Z1589,(R Z2562 u58 58),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3660,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1056,(R u101 Z1934 101),Z2781⟩,⟨⟨(R Z462 u12 12),Z3833,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u57 Z1245 57),Z2191,(R Z2911 u128 128)⟩,⟨⟨Z668,Z4017,Z668,Z668⟩,Z1498,Z2394,Z3158⟩,⟨⟨(R u65 Z849 65),Z4158,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u1 Z1677 1) 37),Z2606,Z3401⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3716,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1115,(R u36 Z2023 36),Z2802⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,Z1294,Z2224,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z713 7),Z4044,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1530,Z2433,Z3220⟩,⟨Z897,Z1756,Z2648,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z964 u84 84),(R u36 Z1839 36),(R u37 Z2710 37)⟩,⟨⟨Z360,Z3771,Z360,Z360⟩,(R u71 Z1165 71),(R u121 Z2096 121),Z2853⟩,⟨⟨(R u92 Z584 92),Z3931,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1367,Z2299,(R u121 Z3038 121)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4076 u32 32) u60 60),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1568,(R u57 Z2497 57),Z3278⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,Z1905,Z2764⟩,⟨⟨(R u65 Z421 65),Z3816,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1210,Z2145,Z2884⟩,⟨⟨Z637,(R Z3953 u12 12),Z637,Z637⟩,(R u92 (R Z1446 u84 84) 92),Z2345,(R u57 Z3123 57)⟩,⟨⟨Z803,(R Z4137 u60 60),Z803,Z803⟩,Z1594,(R Z2567 u58 58),Z3337⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3666,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R Z1072 u69 69),(R u101 Z1941 101),Z2788⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,(R u57 Z1253 57),Z2198,(R u57 Z2922 57)⟩,⟨⟨Z678,Z4026,Z678,Z678⟩,Z1506,Z2408,(R Z3181 u58 58)⟩,⟨⟨Z864,Z4164,Z864,Z864⟩,(R u101 (R u65 Z1703 65) 101),Z2618,Z3425⟩⟩,⟨⟨⟨Z293,Z3722,Z293,Z293⟩,Z1124,(R u36 Z2030 36),Z2807⟩,⟨⟨Z492,Z3885,Z492,Z492⟩,(R (R Z1312 u28 28) u58 58),Z2250,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z720 7),Z4048,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,Z2457,Z3232⟩,⟨Z909,(R Z1761 u100 100),(R u20 Z2654 20),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3570,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z971 20),(R u36 Z1844 36),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z367 71),Z3778,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1172 71),(R u121 Z2109 121),Z2858⟩,⟨⟨Z594,(R Z3939 u12 12),Z594,Z594⟩,Z1393,(R u101 Z2320 101),(R u92 Z3087 92)⟩,⟨⟨Z788,Z4092,Z788,Z788⟩,(R Z1574 u32 32),(R u121 Z2516 121),Z3319⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,Z1032,(R u37 Z1910 37),Z2768⟩,⟨⟨Z436,Z3824,Z436,Z436⟩,Z1223,(R (R Z2166 u110 110) u122 122),Z2889⟩,⟨⟨(R Z646 u69 69),(R (R Z3957 u12 12) u60 60),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1472,Z2349,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z814 1),Z4149,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u92 Z1637 92),Z2586,Z3375⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3675,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,Z1092,(R u37 (R u7 Z1973 7) 37),Z2793⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,(R u121 Z1271 121),Z2214,(R u57 Z2926 57)⟩,⟨⟨Z690,(R Z4031 u60 60),Z690,Z690⟩,Z1510,Z2414,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z873,(R u36 Z1724 36),Z2630,Z3446⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3746,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,Z2053,Z2815⟩,⟨⟨Z512,(R Z3896 u12 12),Z512,Z512⟩,(R u92 Z1326 92),Z2256,(R u57 Z3010 57)⟩,⟨⟨Z728,Z4055,Z728,Z728⟩,Z1541,Z2461,Z3236⟩,⟨(R Z914 u84 84),Z1791,(R u36 (R u20 Z2663 20) 36),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3577,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z977 20),(R u37 (R Z1888 u5 5) 37),(R u101 Z2746 101)⟩,⟨⟨Z386,Z3784,Z386,Z386⟩,Z1182,Z2122,Z2862⟩,⟨⟨Z609,(R Z3944 u12 12),Z609,Z609⟩,(R u92 Z1427 92),Z2332,Z3105⟩,⟨⟨Z795,(R Z4098 u60 60),Z795,Z795⟩,Z1582,(R u121 Z2529 121),Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3653,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1049 u5 5),(R u37 Z1914 37),Z2772⟩,⟨⟨Z450,Z3829,Z450,Z450⟩,Z1235,Z2170,(R Z2907 u128 128)⟩,⟨⟨Z652,(R Z3977 u60 60),Z652,Z652⟩,Z1494,Z2385,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z840 65),Z4153,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1656 u128 128),(R Z2592 u122 122),Z3386⟩⟩,⟨⟨⟨Z263,Z3710,Z263,Z263⟩,Z1105,(R u101 (R u71 Z1999 71) 101),Z2797⟩,⟨⟨Z482,Z3877,Z482,Z482⟩,(R u121 Z1279 121),Z2220,(R u121 Z2935 121)⟩,⟨⟨(R Z702 u110 110),Z4036,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1520,Z2424,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u20 Z879 20),Z1729,Z2644,Z3455⟩⟩,⟨⟨⟨Z334,Z3756,Z334,Z334⟩,(R u7 Z1141 7),(R Z2060 u100 100),Z2832⟩,⟨⟨Z529,Z3908,Z529,Z529⟩,Z1352,Z2265,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z742 71),(R Z4068 u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1546,(R Z2483 u110 110),(R Z3259 u128 128)⟩,⟨(R u20 Z921 20),(R u36 Z1819 36),Z2678,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,(R u36 Z1833 36),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R u7 Z340 7),Z3762,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),(R u57 Z2076 57),Z2841⟩,⟨⟨Z545,Z3920,Z545,Z545⟩,(R Z1364 u28 28),(R u37 Z2278 37),(R u121 Z3029 121)⟩,⟨⟨Z758,(R Z4073 u32 32),Z758,Z758⟩,Z1564,Z2488,Z3266⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u20 Z994 20) u28 28),(R u101 Z1899 101),Z2758⟩,⟨⟨Z410,Z3792,Z410,Z410⟩,Z1198,(R Z2141 u58 58),Z2880⟩,⟨⟨Z631,(R Z3950 u12 12),Z631,Z631⟩,(R u92 Z1439 92),Z2341,(R u57 Z3116 57)⟩,⟨⟨Z800,(R Z4127 u60 60),Z800,Z800⟩,Z1590,(R Z2563 u58 58),Z3334⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z1058,(R u101 Z1935 101),Z2783⟩,⟨⟨Z467,Z3835,Z467,Z467⟩,(R u57 Z1248 57),Z2193,(R u57 Z2919 57)⟩,⟨⟨Z674,(R Z4019 u32 32),Z674,Z674⟩,Z1499,Z2401,Z3178⟩,⟨⟨(R u65 Z851 65),(R Z4159 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 (R u1 Z1678 1) 37),Z2613,Z3408⟩⟩,⟨⟨⟨Z287,Z3718,Z287,Z287⟩,Z1120,Z2025,Z2804⟩,⟨⟨Z487,Z3882,Z487,Z487⟩,Z1305,(R u36 Z2225 36),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z714 7),Z4045,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1531,Z2434,Z3225⟩,⟨Z899,Z1757,(R u36 Z2650 36),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z966 u84 84),(R u36 Z1841 36),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z361 71),Z3774,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),(R u121 Z2100 121),Z2855⟩,⟨⟨(R u92 Z586 92),Z3932,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u92 Z1369 92),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4077 u32 32),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z1569,(R u57 Z2499 57),(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1025,(R u37 Z1906 37),Z2765⟩,⟨⟨(R u65 Z424 65),Z3820,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1212,Z2152,Z2885⟩,⟨⟨Z638,(R Z3954 u12 12),Z638,Z638⟩,Z1447,Z2346,(R u57 Z3124 57)⟩,⟨⟨Z804,Z4138,Z804,Z804⟩,Z1595,Z2579,Z3338⟩⟩,⟨⟨⟨Z178,Z3668,Z178,Z178⟩,(R Z1075 u69 69),(R Z1957 u110 110),Z2790⟩,⟨⟨Z473,Z3861,Z473,Z473⟩,(R u57 Z1254 57),Z2201,(R u57 Z2923 57)⟩,⟨⟨Z679,Z4028,Z679,Z679⟩,Z1507,Z2409,(R Z3183 u58 58)⟩,⟨⟨(R u20 Z865 20),(R Z4165 u60 60),(R u20 Z865 20),(R u20 Z865 20)⟩,(R u101 (R u65 Z1704 65) 101),Z2619,Z3427⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3724,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1125,Z2031,Z2808⟩,⟨⟨Z493,Z3886,Z493,Z493⟩,(R Z1313 u58 58),Z2252,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z722 7),Z4049,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1538,Z2458,Z3233⟩,⟨Z910,(R Z1762 u100 100),(R u36 (R u20 Z2657 20) 36),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3572,Z35,Z35⟩,(R u20 Z973 20),(R u37 Z1875 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z368 71),Z3780,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),Z2112,Z2859⟩,⟨⟨Z599,(R Z3941 u12 12),Z599,Z599⟩,(R u92 Z1421 92),(R u101 Z2322 101),(R u92 Z3088 92)⟩,⟨⟨Z790,Z4095,Z790,Z790⟩,(R Z1577 u32 32),(R u121 Z2519 121),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1038,(R u37 Z1911 37),Z2769⟩,⟨⟨Z440,Z3826,Z440,Z440⟩,Z1224,(R Z2167 u122 122),Z2892⟩,⟨⟨(R Z647 u69 69),(R Z3958 u12 12),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1473,Z2351,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z817 1),(R Z4150 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u92 Z1638 92),(R Z2588 u122 122),Z3382⟩⟩,⟨⟨⟨Z247,Z3677,Z247,Z247⟩,Z1097,(R u37 (R u7 Z1974 7) 37),Z2794⟩,⟨⟨Z479,Z3874,Z479,Z479⟩,(R u121 Z1274 121),Z2217,(R u57 Z2927 57)⟩,⟨⟨Z699,Z4033,Z699,Z699⟩,Z1517,Z2415,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u20 Z875 20),(R u36 Z1726 36),Z2641,Z3447⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3752,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2057,Z2817⟩,⟨⟨(R Z515 u12 12),Z3904,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u92 Z1328 92),Z2259,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z733 71),(R Z4062 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1542,Z2466,Z3237⟩,⟨(R Z916 u84 84),(R Z1813 u100 100),(R u36 (R u20 Z2666 20) 36),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3578,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z980 20),(R u101 Z1890 101),Z2748⟩,⟨⟨(R u1 Z389 1),Z3786,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u20 Z1183 20),Z2126,Z2863⟩,⟨⟨(R Z621 u5 5),(R (R Z3945 u12 12) u32 32),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1430 92),Z2333,(R u57 Z3106 57)⟩,⟨⟨Z796,Z4099,Z796,Z796⟩,Z1583,(R u121 Z2532 121),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1051,(R u37 Z1915 37),Z2773⟩,⟨⟨Z457,Z3830,Z457,Z457⟩,(R u57 Z1239 57),Z2183,Z2908⟩,⟨⟨Z653,Z4001,Z653,Z653⟩,Z1495,Z2388,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z843 65),Z4154,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1659,(R Z2593 u122 122),Z3388⟩⟩,⟨⟨⟨Z264,Z3712,Z264,Z264⟩,Z1107,(R u101 (R u71 Z2000 71) 101),Z2798⟩,⟨⟨Z483,Z3878,Z483,Z483⟩,(R u121 Z1280 121),Z2221,(R u121 Z2936 121)⟩,⟨⟨(R Z703 u110 110),Z4037,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1527,Z2427,Z3211⟩,⟨Z882,Z1732,Z2645,Z3456⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3758,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1143 7),Z2064,Z2833⟩,⟨⟨Z531,(R Z3909 u32 32),Z531,Z531⟩,Z1358,Z2268,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z745 71),(R Z4069 u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1547,(R (R Z2484 u110 110) u128 128),(R Z3260 u128 128)⟩,⟨(R u20 Z922 20),(R u36 Z1820 36),Z2684,Z3525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
