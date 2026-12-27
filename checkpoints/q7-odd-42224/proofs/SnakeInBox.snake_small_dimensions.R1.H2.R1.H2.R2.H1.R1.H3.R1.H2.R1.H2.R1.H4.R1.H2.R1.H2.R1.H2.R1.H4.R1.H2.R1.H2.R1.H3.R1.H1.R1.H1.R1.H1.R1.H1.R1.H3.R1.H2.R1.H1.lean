import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879702695) (lf 139103322218715) (lf 3522857)) (node (lf 10805715085) (lf 12953526453) (lf 13208400242012121219110) (lf 3359067)) (node (lf 4228112411) (lf 117111747322053) (lf 1657385143260282928) (lf 1376296)) (node (lf 127004935774371) (lf 1522266157712302098) (lf 141304358887615) (lf 127004935774371))) (node (node (lf 11074084997) (lf 3288703017) (lf 1826911) (lf 3522869)) (node (lf 1946329093) (lf 9224227823600260169882) (lf 16040960235) (lf 3424613)) (node (lf 106113677893777) (lf 1477224663142154248) (lf 2056371) (lf 126456722931776)) (node (lf 8560081976655523119240) (lf 990909030104334484) (lf 3227907) (lf 8560081976655523119240))) (node (node (lf 110510650499205) (lf 797232803100295312) (lf 12986944728738600452128) (lf 3547567)) (node (lf 153933775536136) (lf 17114341567) (lf 8389501005) (lf 3441009)) (node (lf 15235113123) (lf 7315529805) (lf 17114833147) (lf 15235113123)) (node (lf 129205167038635) (lf 6241869851) (lf 3326221) (lf 129205167038635))) (node (node (lf 95118293049477) (lf 169328347856932) (lf 7181492323) (lf 3195211)) (node (lf 1286173) (lf 141300197744817) (lf 8523735143) (lf 3473789)) (node (lf 3020201989) (lf 1712209) (lf 141304224768237) (lf 3020201989)) (node (lf 1062946280693907620) (lf 51133398294557) (lf 3277083) (lf 1062946280693907620)))) (node (node (node (lf 1089541) (lf 12819226795) (lf 139103053766813) (lf 3309867)) (node (lf 14026940553) (lf 105565532881064) (lf 1071984270166999238) (lf 3277149)) (node (lf 2214846493) (lf 112163609419908) (lf 974947) (lf 1409068)) (node (lf 15503581351) (lf 1744981) (lf 1153061708313116862) (lf 15503581351))) (node (node (lf 11074183301) (lf 35737416572945) (lf 1576312652513886238) (lf 3522875)) (node (lf 5704425477) (lf 69823350956091) (lf 16040943787) (lf 3359079)) (node (lf 123156108116112) (lf 128106595131529) (lf 137454121795762) (lf 123159530176596)) (node (lf 1400875) (lf 1777863) (lf 3326211) (lf 1400875))) (node (node (lf 109960827576452) (lf 3959857203) (lf 123709890961569) (lf 3342661)) (node (lf 18790744072) (lf 140200551866543) (lf 8389500973) (lf 3359091)) (node (lf 29139809902627) (lf 5167947789) (lf 17114816747) (lf 29139809902627)) (node (lf 11068262641749675245580) (lf 16846135515) (lf 3260687) (lf 11068262641749675245580))) (node (node (lf 385041) (lf 169328347742228) (lf 15772442787) (lf 3342667)) (node (lf 10478164982626875768844) (lf 1153027620231119008) (lf 13503584176538450182190) (lf 3383707)) (node (lf 99517413499043) (lf 6510223433) (lf 140754468946140) (lf 99517413499043)) (node (lf 1062946280693858444) (lf 53332555767837) (lf 3490077) (lf 1062946280693858444)))) (node (node (node (lf 1409392645) (lf 8781505959783715651750) (lf 139103322218701) (lf 3457325)) (node (lf 1812111379) (lf 11585104749883086422042) (lf 1071983720075411622) (lf 3318163)) (node (lf 4362346525) (lf 15503794375) (lf 1007699) (lf 126455917625396)) (node (lf 26940786647049) (lf 1531274456545771540) (lf 141304358772929) (lf 26940786647049))) (node (node (lf 1122313) (lf 91880723694654925561987088) (lf 140202833862875) (lf 3326271)) (node (lf 99516339626117) (lf 69823216705567) (lf 893035) (lf 3539303)) (node (lf 3422855203) (lf 181426532859980) (lf 8523849851) (lf 138553498501216)) (node (lf 58827831877675) (lf 122060287918278) (lf 3514795) (lf 58827831877675))) (node (node (lf 24740957888517) (lf 3959840787) (lf 9445746397716005191840) (lf 3260743)) (node (lf 32437539397651) (lf 35738356162593) (lf 139104127393965) (lf 3342711)) (node (lf 29140078370853) (lf 15906513101) (lf 16846119099) (lf 29140078370853)) (node (lf 11068532857727317475340) (lf 14698569883) (lf 3375385) (lf 11068532857727317475340))) (node (node (lf 1187857) (lf 828761849185206420) (lf 195720318304292) (lf 3293521)) (node (lf 8117288054694580748428) (lf 1613893) (lf 139654017663206) (lf 3539327)) (node (lf 99517413499013) (lf 12396644407632368042000) (lf 69826975096895) (lf 99517413499013)) (node (lf 4228259887) (lf 68725718556749) (lf 3211559) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 3288719401) (lf 121510330736797) (lf 3391797)) (node (lf 3556941843) (lf 1126004372998078634) (lf 1925227) (lf 3490145)) (node (lf 4362346513) (lf 44535120437257) (lf 679987) (lf 1523770)) (node (lf 1333091880732491784) (lf 121510330785941) (lf 141304157438144) (lf 1333091880732491784))) (node (node (lf 4899086345) (lf 106114751766697) (lf 1843297) (lf 3440961)) (node (lf 98966516703364) (lf 12953575611) (lf 68726792478765) (lf 3285391)) (node (lf 11476967587) (lf 15705260236) (lf 8523833451) (lf 11476967587)) (node (lf 96218878664867) (lf 123709622493385) (lf 3178761) (lf 96218878664867))) (node (node (lf 86321394720901) (lf 1532083) (lf 1859683) (lf 3424585)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 138554371571884) (lf 3375485)) (node (lf 3557105701) (lf 15906611405) (lf 208915598884972) (lf 3557105701)) (node (lf 130303739125901) (lf 53332555817045) (lf 3490073) (lf 130303739125901))) (node (node (lf 5435957257) (lf 1564857) (lf 1892455) (lf 3391829)) (node (lf 990879889489035404) (lf 4899512325) (lf 7315529777) (lf 98967321215016)) (node (lf 56627600613411) (lf 123709085524113) (lf 14093884496544902398014) (lf 56627600613411)) (node (lf 7449468971) (lf 105180088500219139439820828) (lf 3375401) (lf 7449468971))))) (node (node (node (node (lf 141839281831940) (lf 12819243183) (lf 123709890977949) (lf 3162411)) (node (lf 11879456909) (lf 12416622761) (lf 13208400238163494748198) (lf 3490139)) (node (lf 6375596059) (lf 112713432342661) (lf 202317522141232) (lf 138549740404776)) (node (lf 11745435815) (lf 1745107) (lf 1153061709118554334) (lf 11745435815))) (node (node (lf 13221568645) (lf 35737416605713) (lf 69825498701915) (lf 3359035)) (node (lf 3557007381) (lf 1564735) (lf 15906726115) (lf 3457381)) (node (lf 123705863938193) (lf 1477224663142137864) (lf 1859795) (lf 1572928)) (node (lf 8560118005452542083208) (lf 990910679573102740) (lf 3252619) (lf 8560118005452542083208))) (node (node (lf 110512261111941) (lf 864788446912544912) (lf 1585320401457250336) (lf 3178821)) (node (lf 153933775536136) (lf 140200686117039) (lf 8389500973) (lf 3457393)) (node (lf 8338730055520019054755) (lf 5436448781) (lf 16980599019) (lf 8338730055520019054755)) (node (lf 1053937981860438178) (lf 6376087579) (lf 3162383) (lf 1053937981860438178))) (node (node (lf 112711552966797) (lf 169328347856916) (lf 6913024035) (lf 3244363)) (node (lf 15944730714125) (lf 141300197744801) (lf 8523735087) (lf 3506557)) (node (lf 3557072901) (lf 53331750395977) (lf 141304224653533) (lf 3557072901)) (node (lf 8707655931444491223180) (lf 68725718605853) (lf 3326235) (lf 8707655931444491223180)))) (node (node (node (lf 872488965) (lf 16040452267) (lf 123709890928845) (lf 3326251)) (node (lf 11879587985) (lf 1531963) (lf 1071984270166999206) (lf 3244383)) (node (lf 4362346527) (lf 1630279) (lf 974931) (lf 105565196386356)) (node (lf 1035923583082487970) (lf 51132995625029) (lf 1148555359906676926) (lf 1035923583082487970))) (node (node (lf 13221666949) (lf 4362477609) (lf 1576329145255452702) (lf 3244351)) (node (lf 5704687637) (lf 69823350956079) (lf 15772442795) (lf 3408231)) (node (lf 123158188531856) (lf 8560262142083443769540) (lf 8523800679) (lf 1736788)) (node (lf 25841543503907) (lf 14967005383) (lf 3350935) (lf 25841543503907))) (node (node (lf 1155085) (lf 3557187619) (lf 141302345375905) (lf 3162439)) (node (lf 153933775536136) (lf 17114325167) (lf 7315497005) (lf 3228023)) (node (lf 2751766563) (lf 7315628109) (lf 17114816731) (lf 2751766563)) (node (lf 11068532859376786292772) (lf 14832853147) (lf 3293455) (lf 11068532859376786292772))) (node (node (lf 148437157003280) (lf 101716973625493) (lf 128658297348258) (lf 3178833)) (node (lf 88521223397525) (lf 1153027620231053472) (lf 140203773485287) (lf 3408255)) (node (lf 99517413531813) (lf 53331750363153) (lf 139105000063196) (lf 99517413531813)) (node (lf 1433647) (lf 68725987057741) (lf 3522845) (lf 1433647)))) (node (node (node (lf 2483134469) (lf 1450033) (lf 123709890863261) (lf 3522861)) (node (lf 10109185075051814354963) (lf 105015911211163) (lf 128108608430249) (lf 3342687)) (node (lf 6509830173) (lf 15436677319) (lf 1007667) (lf 1474612)) (node (lf 1333091880732508196) (lf 1531270608053633044) (lf 141304224555201) (lf 1333091880732508196))) (node (node (lf 2751537157) (lf 97318524526761) (lf 17114603743) (lf 3350935)) (node (lf 117108525670533) (lf 11732417495893935505438) (lf 8389501035) (lf 3359083)) (node (lf 2886000675) (lf 1794253) (lf 8389615723) (lf 1884262)) (node (lf 58827831894059) (lf 15101272277) (lf 3522821) (lf 58827831894059))) (node (node (lf 42334217805837) (lf 1482931) (lf 9445746397716005126304) (lf 3342663)) (node (lf 50031738724379) (lf 1441187619047604256) (lf 138554371817676) (lf 3449251)) (node (lf 24741763391493) (lf 14832738501) (lf 9372081034554964132026) (lf 24741763391493)) (node (lf 11068532859376786243596) (lf 16846119067) (lf 3408153) (lf 11068532859376786243596))) (node (node (lf 1140957193) (lf 99517749035156) (lf 195719646969892) (lf 3227987)) (node (lf 990879889489084564) (lf 5167980613) (lf 131407344877742) (lf 123155772080156)) (node (lf 810742502202319010) (lf 123709085556937) (lf 69826438225983) (lf 810742502202319010)) (node (lf 7449485359) (lf 51132995575837) (lf 3227943) (lf 7449485359)))) (node (node (node (lf 78582687194285503361908741) (lf 4362477615) (lf 139103053717661) (lf 3424565)) (node (lf 5704425491) (lf 1126004372998078618) (lf 7315742763) (lf 3514795)) (node (lf 6509830161) (lf 1477224663142154308) (lf 13651140118577370775602) (lf 138550948364346)) (node (lf 128105521225897) (lf 990910679573217476) (lf 3162371) (lf 128105521225897))) (node (node (lf 4899282953) (lf 97318390276241) (lf 53332689952801) (lf 3473729)) (node (lf 116558702747780) (lf 106115691405487) (lf 1024109) (lf 3342703)) (node (lf 12013838499) (lf 1679437) (lf 8523833435) (lf 12013838499)) (node (lf 102816082665643) (lf 1794139) (lf 3178765) (lf 102816082665643))) (node (node (lf 95117487743109) (lf 1466531) (lf 843875) (lf 3457353)) (node (lf 12483526811) (lf 1441187619047604256) (lf 1957999) (lf 3391869)) (node (lf 2751766533) (lf 14832738445) (lf 208915598884956) (lf 2751766533)) (node (lf 130304007577765) (lf 68725987057755) (lf 3522841) (lf 130304007577765))) (node (node (lf 5436088337) (lf 1515687) (lf 65428391780423) (lf 3424597)) (node (lf 2214846491) (lf 5704884293) (lf 202317522370640) (lf 105564391079976)) (node (lf 1324083581899038754) (lf 1728595) (lf 14093884496544365527102) (lf 1324083581899038754)) (node (lf 4228243495) (lf 105181121531399715726917660) (lf 3408169) (lf 4228243495))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 139103053766869) (lf 3195179)) (node (lf 10805715081) (lf 12953526441) (lf 108203214782563297027211302) (lf 3178845)) (node (lf 6375858207) (lf 117111478853765) (lf 202317387923504) (lf 139649252048936)) (node (lf 15503532199) (lf 14698586323) (lf 1153061709118554302) (lf 15503532199))) (node (node (lf 10000375941) (lf 4362477613) (lf 53332690034719) (lf 3391803)) (node (lf 5704491029) (lf 35738356244527) (lf 15906726059) (lf 3506533)) (node (lf 123708011454621) (lf 114912455614661) (lf 1859763) (lf 139650862661696)) (node (lf 8560118009301034123400) (lf 1777875) (lf 3260675) (lf 8560118009301034123400))) (node (node (lf 110512261177481) (lf 864788446912512144) (lf 1585320401323032608) (lf 3227973)) (node (lf 18790744084) (lf 12819325103) (lf 7315497005) (lf 3482023)) (node (lf 1351717) (lf 6241755205) (lf 16980599003) (lf 1351717)) (node (lf 1053944579064422562) (lf 104576584825608357357961242) (lf 3211535) (lf 1053944579064422562))) (node (node (lf 918828891648401540) (lf 1387137825643986964) (lf 15772475619) (lf 3260747)) (node (lf 10477894764999764770828) (lf 869299194036617376) (lf 69826438324271) (lf 3539325)) (node (lf 95119098552483) (lf 5436448841) (lf 1153060609606910172) (lf 95119098552483)) (node (lf 1062946280693907596) (lf 53332555767885) (lf 3391773) (lf 1062946280693907596)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 139103322218709) (lf 3391789)) (node (lf 14027071633) (lf 11585104751532957909034) (lf 1044962122311188646) (lf 3277151)) (node (lf 6509830175) (lf 21878079559) (lf 974899) (lf 116560312827956)) (node (lf 1384489) (lf 51132995510293) (lf 141304359002337) (lf 1384489))) (node (node (lf 13221798021) (lf 3288670225) (lf 1576329145188302878) (lf 3277119)) (node (lf 29139004465157) (lf 69823350956063) (lf 9224444023324234498218) (lf 3424615)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 205617131085926) (lf 139652204838996)) (node (lf 32438747504683) (lf 1728711) (lf 3449251) (lf 32438747504683))) (node (node (lf 24740152582149) (lf 3557187603) (lf 9445746397716005191888) (lf 3211591)) (node (lf 1269787) (lf 1144019871287689390) (lf 68726792233005) (lf 3252619)) (node (lf 29140078338083) (lf 6241755149) (lf 17114816699) (lf 29140078338083)) (node (lf 90673421184014633310388236) (lf 16846151899) (lf 3326223) (lf 90673421184014633310388236))) (node (node (lf 1433745) (lf 101167217918116) (lf 7315431461) (lf 3211601)) (node (lf 86322065875085) (lf 9445602264933327044768) (lf 140203773485231) (lf 3441023)) (node (lf 95119098552453) (lf 5436416017) (lf 140754468831452) (lf 95119098552453)) (node (lf 3288719403) (lf 53332555702301) (lf 3359011) (lf 3288719403)))) (node (node (node (lf 4630618117) (lf 35737416622125) (lf 139103322218653) (lf 3244337)) (node (lf 1220629) (lf 138001528610971) (lf 15638249672) (lf 3408225)) (node (lf 53328528777233) (lf 1646665) (lf 811091) (lf 139650057355316)) (node (lf 1333088032240467976) (lf 12544200348022960848916) (lf 141304291885280) (lf 1333088032240467976))) (node (node (lf 4899020805) (lf 106114751783085) (lf 17114587355) (lf 3375425)) (node (lf 117110136348821) (lf 11732696719620923834398) (lf 8389501035) (lf 3391851)) (node (lf 87650737709102135901454371) (lf 1925325) (lf 8389615707) (lf 2064508)) (node (lf 10994736874783114616866) (lf 14564368585) (lf 3547567) (lf 10994736874783114616866))) (node (node (lf 9887797112474236461060) (lf 12550840499) (lf 9445746397715736690848) (lf 3375433)) (node (lf 50029859659795) (lf 175926223028272) (lf 138554371817644) (lf 3187075)) (node (lf 3020234789) (lf 15906480325) (lf 2072701) (lf 3020234789)) (node (lf 130304007577771) (lf 9224371956933029675162) (lf 3424537) (lf 130304007577771))) (node (node (lf 3288473613) (lf 101167217803412) (lf 1603340847549022244) (lf 3342675)) (node (lf 990879889489084556) (lf 5704851525) (lf 139654017663150) (lf 1277980)) (node (lf 810742502202318980) (lf 114912724066449) (lf 14093884496544902529118) (lf 810742502202318980)) (node (lf 3154468903) (lf 68725718556701) (lf 3309863) (lf 3154468903)))) (node (node (node (lf 9463472261) (lf 35737416605737) (lf 139103053652125) (lf 3473717)) (node (lf 29139004465171) (lf 1126004372998013082) (lf 7449960491) (lf 3375461)) (node (lf 6510092321) (lf 12101424440460528091144) (lf 2056419) (lf 116561118134336)) (node (lf 6789194545579406164104) (lf 990910679573217428) (lf 3187075) (lf 6789194545579406164104))) (node (node (lf 9740205152083120300036) (lf 106114751766673) (lf 53332555735073) (lf 3506497)) (node (lf 116560313360516) (lf 140200686117051) (lf 893005) (lf 3375473)) (node (lf 15235063971) (lf 5436448837) (lf 8523833403) (lf 15235063971)) (node (lf 102815948431523) (lf 6376104027) (lf 3195149) (lf 102815948431523))) (node (node (lf 95118293082253) (lf 12550824099) (lf 876643) (lf 3490121)) (node (lf 14631010459) (lf 175926222913568) (lf 7449960551) (lf 3416479)) (node (lf 29140078338053) (lf 15906480269) (lf 1711436586065690716) (lf 29140078338053)) (node (lf 130303739076749) (lf 53332555816989) (lf 3195163) (lf 130303739076749))) (node (node (lf 5436219409) (lf 1564839) (lf 65427854647335) (lf 3490133)) (node (lf 4228128799) (lf 5704818693) (lf 202317522370608) (lf 116559507521576)) (node (lf 1324114368627269666) (lf 6107603027) (lf 14093884494345342271550) (lf 1324114368627269666)) (node (lf 7449468967) (lf 105181121517887267174711324) (lf 3424553) (lf 7449468967))))) (node (node (node (node (lf 1327236) (lf 11745452199) (lf 121510733455517) (lf 3244331)) (node (lf 11879456905) (lf 106115288703145) (lf 131407277777123) (lf 3244381)) (node (lf 1318945) (lf 117111747289221) (lf 1007735) (lf 102266124582956)) (node (lf 15503515811) (lf 1794259) (lf 1153061709118423230) (lf 15503515811))) (node (node (lf 13221601413) (lf 3288702993) (lf 69825498701855) (lf 3440955)) (node (lf 3556941829) (lf 35738356244511) (lf 16846282987) (lf 3539301)) (node (lf 123708011454609) (lf 128106595147973) (lf 1728691) (lf 1638472)) (node (lf 8560118009301034107016) (lf 1827033) (lf 3285391) (lf 8560118009301034107016))) (node (node (lf 92368641532036) (lf 1466419) (lf 141302345474265) (lf 3293509)) (node (lf 18790645768) (lf 17114325179) (lf 8389501005) (lf 3539313)) (node (lf 24741763391523) (lf 7315497029) (lf 16980598971) (lf 24741763391523)) (node (lf 1417261) (lf 14967087323) (lf 3244303) (lf 1417261))) (node (node (lf 253969) (lf 1387137825643986964) (lf 15504007331) (lf 3293515)) (node (lf 10478164982626875818004) (lf 1153027620231119024) (lf 69826438291503) (lf 3359103)) (node (lf 99517145063587) (lf 6510223437) (lf 140754468946156) (lf 99517145063587)) (node (lf 1062944631225090188) (lf 68725987057749) (lf 3440925) (lf 1062944631225090188)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 123709890928797) (lf 3440941)) (node (lf 7674638256168252833928) (lf 11585104751532957909018) (lf 1071984270166769830) (lf 3293535)) (node (lf 53330676293663) (lf 21878325319) (lf 1007715) (lf 123157382692916)) (node (lf 26940786663461) (lf 1531274456545771588) (lf 141304359002305) (lf 26940786663461))) (node (node (lf 7231862348606289805445) (lf 4362477585) (lf 15101321435) (lf 3309887)) (node (lf 46732801187861) (lf 69823216705583) (lf 1941613) (lf 3457383)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 2056315) (lf 1835104)) (node (lf 32438613270563) (lf 1827015) (lf 3482023) (lf 32438613270563))) (node (node (lf 24740957921293) (lf 3959840803) (lf 8302034753247350751392) (lf 3227975)) (node (lf 32437673631771) (lf 1581121) (lf 139104127639725) (lf 3277175)) (node (lf 3557072931) (lf 14027432133) (lf 16846250171) (lf 3557072931)) (node (lf 11068532859376786292748) (lf 14967070875) (lf 3490067) (lf 11068532859376786292748))) (node (node (lf 1425552) (lf 101167217918100) (lf 195720318304324) (lf 3244369)) (node (lf 121506572230805) (lf 1153027619828400288) (lf 140203773452463) (lf 3506559)) (node (lf 99517145063557) (lf 6510223377) (lf 2089087) (lf 99517145063557)) (node (lf 3288719399) (lf 68725987057693) (lf 3162407) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 35737416622121) (lf 139103053717709) (lf 3375413)) (node (lf 1946329107) (lf 855786745484361882) (lf 15638003880) (lf 3440993)) (node (lf 53330676293661) (lf 44535120453641) (lf 811059) (lf 123157785346106)) (node (lf 1333091880732508168) (lf 1531274456545656852) (lf 141304291655872) (lf 1333091880732508168))) (node (node (lf 2751602697) (lf 106114751783081) (lf 139653010940122) (lf 3408193)) (node (lf 117110136283269) (lf 11732696719070832476190) (lf 7315742765) (lf 3211631)) (node (lf 11208532131) (lf 1925339) (lf 8389615675) (lf 2080894)) (node (lf 10994736881380318601250) (lf 15101272265) (lf 3383707) (lf 10994736881380318601250))) (node (node (lf 9887797121270329483268) (lf 12148170915) (lf 9445746396616225063072) (lf 3408201)) (node (lf 10404368998033204142098) (lf 175926223028256) (lf 130307833036972) (lf 3219847)) (node (lf 29139809902597) (lf 13758931085) (lf 1711436586065690716) (lf 29139809902597)) (node (lf 130303739125925) (lf 1810525) (lf 3473689) (lf 130303739125925))) (node (node (lf 5435957261) (lf 12819308711) (lf 195720318058532) (lf 3375445)) (node (lf 990878240020267148) (lf 46734143692805) (lf 7449747505) (lf 139648446742556)) (node (lf 1368103) (lf 123709085556881) (lf 14093884496544902529086) (lf 1368103)) (node (lf 4228243499) (lf 68725718491165) (lf 3326247) (lf 4228243499)))) (node (node (node (lf 10000343173) (lf 26941055115281) (lf 8265136760400524181660) (lf 3506485)) (node (lf 46732801122323) (lf 1126002723126591642) (lf 109412288176133265261609002) (lf 3391845)) (node (lf 53330676293649) (lf 1477220814650114056) (lf 2056403) (lf 123158187999296)) (node (lf 8560118009301034123428) (lf 972894631594852500) (lf 3195139) (lf 8560118009301034123428))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 1585320401457348640) (lf 3522881)) (node (lf 2214764553) (lf 12953575599) (lf 892973) (lf 3408241)) (node (lf 11476983971) (lf 6241787981) (lf 8255266875) (lf 11476983971)) (node (lf 129204227498147) (lf 6241869907) (lf 3244301) (lf 129204227498147))) (node (node (lf 112710479126669) (lf 1482805) (lf 811043) (lf 3162443)) (node (lf 14631256219) (lf 141300197744825) (lf 8523735147) (lf 3441021)) (node (lf 3557138469) (lf 8707854109071898083468) (lf 208915598770268) (lf 3557138469)) (node (lf 792728653582860428) (lf 68725718605909) (lf 3244315) (lf 792728653582860428))) (node (node (lf 9731940489) (lf 104465954128038) (lf 13208400242012121219142) (lf 3539285)) (node (lf 6375612447) (lf 11953868503918762827780) (lf 1657385143260282928) (lf 126455112319016)) (node (lf 11342766243) (lf 5704933395) (lf 141304358985967) (lf 11342766243)) (node (lf 7449600047) (lf 123709890978005) (lf 3457321) (lf 7449600047))))))
set_option maxRecDepth 524288 in
private def p2296178 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba431147bd81161ef2472c28904fd238e28b847091c311c428b82648a371ba428d48df837a0a62302c54f053106fe0df81428b43035c00185a10bbd177621083b080031b5c2ee860501ae00040da48dd8ba603121e4c3c9078e161a3ddc7bb04c50d6e1ac835b03c9236e2ad88d98eca09a246bc52104fd2356219858a91a705b40ce4887910e156a468c2590a9e070414c42338466233e11d806e919b037414d48cb89d61612316c5310ab51726316806a853b1ae42e44297853a148414b48c987920f2c14d45ff84ca17fc0c948c7830609fa30dc5310c35231615f806e9187224c2d68260918308fc3db48bf859601ba45ec50908e12046286850b1159186e30d88110ab522ee25481c2917305940de81de916f06f40a148b58492099a459c5310af1166e36a859b0005191636686449163119c2944047810a007c02348af84720b9a456c2630d931b241c848ab883622a61c183a0914f0fbc2ad48a5850e09d2451c0a3113519a6334833091430954139489f82b2066244ec0c910760b7234fc6dd0d3d226e065861904c52266257856a912f0e0c1da839c912b10141ea4329881e0ee41d1404980460ca402448938a26145c2ae88918d4611c2447c4dd0e8d22361f38390911714441c8486385ea218a444c2650f7714641c845ff8f7617fa443c7ff072122162ac88838f0e1412440c2e50f8f08f411a806e8f7f11bc351c7c70d4517663df85d88bb712ec2ac45d58da617522dac5b50bb517162e2806a90ff1864065487d88b611fa43dc74f04cd21e605a826e8bdf037c07a434f8a3e115c1a7839a8b3b01542dd859d0bde05f22d7c5af0bfd21de1418875830a09fa434c16b10d121ce140826c90e3044c05283e9088a0e4427c851508e121be01480ba8eab1d540cc45fd8da617f23aac7550bf921b61b484448cc7198c198486b82220b5a434c28304d91dc606585ff0d8a175a33cc7710cf1219e3d885fa90cb0514136486388b611ba430c5410e6d217e17a847690bb02ac42dc11d0189214e0bb885290b3116c25f847090af11cc28a839290ab08ac16e4853854609fa428c113109f00ec065484d847207a2425c14504c92126055839280bf017c07a484782fe09fa0a9c1530331199634485a78662169c33248458a3e0c041da839a9087081c09f81c490831a6c2ec483f818a20f6169883b8eaa175241cc203010e01ba2d6c61b0c3a16b42d786df0d4620de2ae850f08e11b6e1b483208d3f1a7c36d883588e2143c2ac4833823a1e342ac4825880a2092418c0ab04d105d612c82b9053505ce0b9800502e920be1e580dc905b0954136407b80f6064c0cc81fb105701ac2e1859d0cd600ec1b8482980d60adc316c5c90d7218b2413c08b00dd20961c283a0885f10bc1c383b08dcf1b9c3748616894f129c2944823875e0cb2410c3010735207e045820500dd197e2ce865f0661207622d8470903708bc40cc36f0a09205e2988558902b092413388138eca1562408c6d30dbd203e25084f5041e082c14c480d8156098c28c83928afb116c29584808af715f4283857a901714f414648098a1a144c2bc48078a1e144c402c47310071d3c130480182b21c4a3ffc6df0cf71b4c33d47fd84721faa3fdc5130ab51fe603785e9837617a23fbc37d07be0e523fac4e109f51e462c787908cc3198419845e9858a0a622d8c5b10bd11fce2a3854d0b291fc62c687ef8866161a3f6c16502851fae0b2819c8b6f16dc311828e8fd306f414f47e788360e0c1ce47e5857601ba3f1c52307391f861b984568fbf150c2a283388fbb1b241c947db8f4a0b723ecc16904e51f5e0b4826c8bcb1b742f247d585ba1f4e3d282688fa30d541a985648f9f15042b246518d721942150c54d05411f3629884c90ab11f2e29b855a8f9314442ad47b983a61ee42ac47c78d8a1b823e2c2c10b091f0e13287c18e9e11ca3dfc69b0dc51ef6101806e8f7716bc30e45eb8b6a17aa3dcc6e10c231b1430847b7846e01ba3dac50508ee1ece35f87b18dba1a7a3d7c16704d91eb61f780e88f570c4424647a98c6e183636e860c8f4f186c369860e8ebb1d7434f47a58e7e18da3d1c6d70c091e863ae85e48d431b4c350479f8c7216b42ea80c48f3b094c139479b89ba1e6603583310b8a1b5c33047978c7e0b723cac40f07391e4e20d85688f2315042b3478f881a0e723c6c75905b91a6634d86988f1710fc3c4c6db0dba1a523c3c7570d7d1e163c186bc8eef1ddc37346ad8da61ab23c1c6e90dcd1e062a385288eff138427e477d82220b723bdc3830a511de620d856a8eef1ba431a46218b6a18823bac38307611dce06386198c321dc636e85d28d9319f430f45b987ea156a28dc6c90a3500f6035803d0b861b542dc476f816a09ca2e6c6530b5701ac2d585cc8edb057c130476b824201ba3b4c12700dd1d9e124855d04c61d963a186de8cfb16c433e47638492098a3b0c1e903ca04e40e2475b823a1d6a3afc75905ad1d7636e86368eb70b5c2ad87598c6e1d5e36e86da8d531ba435447558da618e23a9c00300d6167c36b85c48b47000c2d0c5a30b411d46238874f8c3a1d3636286a28e970924130463f8b6a18fa3a4c6dd0cf11d1e00183310b421b343314745881a15923a1c5ad0c351d0629b85588e7f1b7430c473d824601ba39dc16702de001a39cc22505a9) (ReplayFast.packedGroup 6 0x187c420891d0c3a19cc30b878303f617fa1bdc4b108ba11c20fdc1fb01890d0e1be83d9072107ee08685ab03f6138c281843b0af509ae395853d0e260924055856b095e200413286170c3e18743c188410cfa1d3448e885708e20bec284851508b6117422f839107b219a42fb81e10432247c2d58251856215e20f0c2650c3a19cc27e85ff03fa05f20eec22b0ec6252c39f811d0c6e1cbc16a858d05521cda049c0a50189017e38c80930ad2150c2a2833910c214bc129856d120e12bc38481dd0e460a04137826d0052017a0eec15504420aa43c289090c6e18e430687b10bfa074c0e5847708e2064c0d781ad002a145c0be890b0c4a17c44a986f48127094c38c80930e460a042c7826f04da1cdc014853d03ba150c2a2833900bf02ec1408253122604dc13f88c501be017a0eec25304da09bc2b58029017612bc0a28253122604f409b852904fe0a8c31983ad09221ccc491845b12621baa049c7190e5608ac0ee870912c612fc0aa86370c7218ec31e860d0f6217f433981d3039611c423b81930a0a0d0c03b81af035a145c28a845b05fa05f42f885bd0b3e015404b809283bb08ac16782530e321cac0ee86f50222029416e86350c721e0c2ea85fd109e1c9c128851d0a3e15042a188610ac2165c154896503c20c4424884db0af610841db83b083c305dc0c48187032607140a281e103ce020c12242518456044416e863d0d3218ec33986370f621d242f286350c46071c2b584af099e134427e8339077609ac397858d0e6e0aa429e84df09c60e1c294845908e211bc0a5815b05f619a430585a9036a0944146426b814a0fa449580e7087e0dec066842107a90776135871903ba1ccc395822b0ad612bc26784d10fb20ce404a83bb0f0a1cdc2c6872f023a24a422d82a7054a216c2e985d70f6219cc23784fd10360bec3cd47858552138424485ef8f0a13f20eec1dd04d7150c2a2833900c617ba0eec1dd04a615ac26784d10fb20ce4135891308ce061c0a1852903b20f4407a49658eee1cca4b1c90905ba0aa408e89618e6e257e2c6872e92bb1e94130495b855221aa4acc0a30222252a4abc1590e95255623986a70d4a188433e82650a3221224a9c0d10b3d253e0a888310c3a184430f81d30396014c028894e8cbf074c0e580550362197c2dd40f181be03c24a8c7c705dd1dfe2b68569095e1dfc430494f815609240d781b10cc6168c1bf809381a2024a3b9c03b0ee624424a6c763055225124a5c7db0ec5252615489478ec604744a2c7a505ad250e30f894190820312333c6670c3924fe0a887d4925324a416d493d85560ab42d247718ee2227a49dc7b10cad24e63538472926f047416e493582aa11c2499c4a109e524c63d88470925f1ecc27e492d886e0ec2495c0a507d20e42494c6390baa216a244c53d12450836244848d041a13d23dac221097e0da43da492789b613f23bbc53d05520b543bb8922924b0d84229436386d60d8c48f49238a5613842bb49218cb21b0248fc423084e1e6248ec0370236032a48dc03b03311f663ec891981f201840034135835e118c09a49178066065210fc21f009e074a48ac37f072107763eb891304de09d407c852103ba15aa489c0b1000d244605582628cb7196c2eb490f86ce1e62486c5230761242e10e862505aa033431b80f50c1a012c0e94625843a0b5414786250c6d242610e82d4920f15a42b685430a8a241626883388db700ec36d4903835a1d4a480c155103923fe110850491fb14142fe86c08b9b173418748fb82aa216244ac2250a09208e41d80ca902b05540cc46e989d6122236ec3ef022e039a36bc05d03bd1b5628f839c8da7086c25987988da316ac34946cf837a181419c46cd8aa20f52150c259058e0a82365c823089d1b1612e80068d87092c12685a28d731ad41ad81e506ae0e8235ac35906aa0e82359c259058e153414c46af88ba146a34dc25d053d1a4628f839e8d1f149c1d046838b46131c331407b81fa01ea340c537102919d62a288948c67083c47d45a98c6616a2318c6330c61182e319860a8bef18cc2fb45e38c66178a2e0c6330b810cc6348833080d71a4403546478d22191a338c6910ce11986348868e80071ae4001452d8d9a14b21c0c6cd070117ce36685f28c9f1b34327464b8dae19822cfc6d70b3d16f636b85bc8b671b542d946038daa180a320c6d50c95006e320801a8c03190430046138c82184a32cc6d30cb1172e36e85ca8c4b1b7431245c78d36171a049c69b0125197634d865c8ce71b1436146678d8a1aba32dc6c50cb5127e374849e878b1ba41e241358dd204d2296c6cb0a5917b6368852c8b9f1b3c296449f8d66127a2e5c6b5093d0f1634083c48b8f1a0c1e243818ce60e022e1c67507010cc63338330826b17b409a40938b9e024a035c5cb00d516ce2e1806a8b4b171c035401b8b66006a001c5a5000516a62d4800291f7160425084f48ff309643fc434f88160d3a44ac385112917a612c85e88fb3095c3ec48ef858e23ba3ebc2570fad22ee10588ba905f03bc41748f986f201ba47bc4e111eb116c24048f38866114214ec29d00d523c6012808e91df15342c545c9849a092c0ab85a2856715dc27e82190aea13f4082822d0b920aca476c0ab0ec523ae1e780de8b3f167c00148e9807e0672473c2f5063d18a632086288c47)) (q (ReplayFast.packedGroup 6 0x13842404a5387c6294a538c5130ab129be2cd864305fd1f06206839d0736025417887c104d129b62f985a483df07cc0f7848094d7098428b84728cd7056423b46418c8219aa534c311091d207e16082e9103e0b9a533c621149512e629984b90ab1299635188168f931d5c3a483e70f922232531c621029e0982369c22f09821b4a530c11d14bf0f9c21f4a5d896a052c3a34a5b816a1e522f7c5ef0aed296604d80a90b3d248628289210645295e04a80c094ab248c27085ee92771d5c2fd431b88de24ec18d4a538a6a156a528c55b0ab20d2c1ed8662943308a450c487f90fe09a2527c26904c2293605386c2949717142d2859f0d8602641314a498976056444f85fb0e7e1ec4471c8e304c1291e25d8a0a948b04844628a2494870f9c36448839106157a364c0ab0d921b9436f86210cf61eea364c0ab0ff6156c48885110d91201e0ac8477100e2732520c159032528fe17883a0947712cc51d4a3d84361b4c3cc8a3b8a66156251cc4e309be1e623c5c78b0ab528de3c188b28f131e242ad4a3582da01840f481df094a0712519c55b14632504371455386660cd423385530a5128be25d8884945b02ac40845c984c617241344a2b8d46218a43ec52b09c221f242ac11d10a928a6351855e944f12ec40b4a258f8e0b9a511c369088528865048984943f248c287847e943b16cc2dd8054942b14e450a4a1b8556086c16d4a19823e0b7250bc3830735285629d8798942700c41904a1188ca14a2507c405073915d629d8574921f0dbc4874a0d81462142505c159103928263d28262940f12fc27e4707920e1c1a502c0a304d1280e2da80c89403047416d47b7940223143db82e69403048411f82ee93ff0bd43ee49fd82be09a23cbc4770f2e1a9a3eec0ab0fb925ae088896b072127ee28d861693f300ac00349f78c720b4a4fac22b12351d563aa82dc93e70a0c13849f18a4e0e724f7c5430a5127b61da839e85b3089426182d90eb215624f5c2d70f4a23b24f4c0a70faa0b74006882293cb081c4f249e782c6099246fc25d11bd279609f81c2905b05ac41649558e7e1d2440647dd82b2255428b85150fba09922dec0e701d2040402b85bd0b8925560ac895492d725ac33f49e387360e744f0c02b061123e647c845693bf0ffc21884508d231a441a986d493bb028c13149af896e26ba4edc25b000d276621987748f1b1e342af49d7902e27563c384fc933f12ec0ac88310c3a1cfc3a186730c6e1b7c4cf49d38baa1a5a4e8c22b05ba18dc3ab84bb0abd273e33c84c9139b1d343708558939715643c384fa939312ec0ac85590eca09824e3c8ed0eca1f2a33cc4c91269031e1c98679018d178e146828f0936035c2f18668938b0294088884e93870df41ef89c1871e156a4dfc4c3044222124dec3e7136b26d42ab477d84561df2084c0cf0212039a4dbc3e7136d26ee25d803b05ea0f9c1b48557064626e632c86de8eb70f9c3ad49b78a6e0474115878d0ab526d636f867b072d0e3e36f867b071d26ce10e883293630cf433149af88ba24d24d6c05d01f103ee15380fb05ad26ae0fe81f3032526a629b85b881f703ec14749a78cc6117c2d149a5843a24da10bc21705560b524d1c7a30b89268623381870915267e11584fd133215642af82dd05aa14cc29a83f1021607fc3cc499d85220a3408080d693370df41c749998452199608c82dc87f319941fc499787e213042ab497d88be25f24cac2c10fdd054e01981529327042c16b4991823216924c7c03302b606624c6c199025a065a0c8c1910191262e01b898982fa065a485c37b121612f4325498781361d1a236c4bd096211b433485a906fe026c1c94985823a0b5a4c1c2a9130308ac16a497f8d86198a4bec14b08e121ce129887292f7168c49e497981c202ea08ac115088925de08b82d68d1304b40be43bd877a0e441a2868892eb00ec0ca497387b210fa4b8c1450f3925be129828104dd25b619f833d072d25ae2da80c492d3216c420863d05ad259e10c85030a0a07f42368192868b0e441a283928d13169c34483fa92cb17c40be486f81c2094c140826f10de09b24b1c10b054e0b5a4a9c53d126203121dec37d077a0e424a7c037023603224a1c37d07b2108c1e2493181fa03fc2bc42518a7a109c12849298a7a0abc271857692170dec23b82fb0c9521c631088ec80bf017c38047d9815625323cdc2a909111e160af826680bf017c39a477f85ae197e31c85d5019118ce151857682e305c40b480068baf001405e41dd8be605f202fc71900be07720fdc111018907860fd826283bb07740f0826b90c215a20f0c1dd0e5609ac2eb81e08c4b1384295857483c31c4c2b684af049202ac2b489070a86151438489110672054430e833b0b5e1844339889f1236072c01b81af0efe14140f083710ce217d2135c1dd04d6175e110857b920e1c2222cc311092109ae0ee856d095e1cac3898249015609ac48385430e12244440084d70c3e187419d88410cfa16bc3088199123a0d0c019894f0cbd07ee30f81131281077639587130156077439185930e5e163c39b824904d6150c2a2856103f60ce221dc94304c90d7e05e80f883f70cec38980ab1002099430f861d108219f434c874d123a215c1a1837b05e219a40fd8221043221c4384891f0b561bd4031810d06be0d8422141fb84ca) (ReplayFast.packedGroup 6 0x143628add04661b3c09e845903b615540de87fd028a1acc57147fd854606f40ef82130d662b7a3d7c7fd148e1ebc38a47fd82b21c4234dc6b315c911660ed80050d8a0ce4367813d0aaa116411581bd08d209740b481430d6609dc39b88f50e6511664008ae8864f056c17e8ad2848b077c0a182010489081630e87430e9a1b7c41a41db83021c0409e81bd04ba119c0c381430ffa076c1028213028a1acc15d869b052a1162102c7fd04ba119c0c38181092e26842468205064e0eb429447fd84ba06f42338187028605a435982bb03022b740f28889092e1ff44d04889837a09742338187028605a40c08add03ca1acc15d831109221ff64078327041e23923f9c4a108b10aee0758add037a001436287c703be05a415d82b90d9e02f41ad80f8857706f43e38add03be05a4075813d024a1dac15d88df0a5e1cbc0ef814503ca12bc389872b0f7b02ac1f385570dca1b7c310867b11111dee0de869f0546237c297855913921b7c28b86a115d91c0e36f86b98a2e1a84238469b8d6612ec2a788d1095a0a8c26d86b909fa14c435f85ef0f6222f209ec0050d8a04f456b87348bbb2b24505413d827a1cd22c0c6a90f0621f4312830b0bb90c9e2a7854d09e90a5610284f4827b06f456e81e50a8e079c12e82990f7a03ac0028169027a0d7a0eec327092104f60de8add03ca1f1c2a381e704ba0a6409e80050d8a105420e8339095a159c2c0859681df077449e40eb95b61cd40de8add0e060604380825d052a03ac23380ef028605140f284af0d351ae634f87248d370a8c34f82b90e450a5612e870301d62b743de869b052a1ae234fc9810d3e18da35cc4670ef503be0c3870281d71c0c0c3825d15aa001436281bd0e061b3c46f851f052e06043f986b901d603bc47247f38f8e23920c0c1810ff91c0e56d80050d8a233c46f86cf0a9a018c3f982330dfe1c145788aef0e052bc600286c5119e1b3c03181bd04661fcc46f854d15b6077c0a28ae295df084c45cc4e1151d08ce11988b895db07940ef84af028a11c23f9c8cf0e66237c2a6873704ba2b544008adb14ca1cd2077c1bd052e001436286cf00c6237c28f87c705d607943f98355076603ba467c8cf15b6097456a8aed15d1233e56e88cf11712bb6400870095d712ec39a4ae985460b1c5744ae595ca1c94523871495d31cdc3998ae50e692b9e2a3879295cb14c449186eb0f622a12571c7030e0a299437f4ae1881e113a56fc7050f5e1bfa523c9810c6e1ec4523469b837a001436280f50d36106419c4add800a1b14031805d0672153c3fc4adb800a1b142a38ad9883615ac56bc4d1099e0ce256ac1690edd03be1cd80ef073d2b4e25d847695a300b40034a7194e2098a3eac0a302221f52567c56706b215a23fdc73f0eae1fec13147e984aa09ba362c0d90aa21b143f44acd81560e4248ac09b12292b2e1168219123d2b26270892e84d71054135478f85ea1e3a563c15d0d852b1617a8a72958709243c24ac1899205543dc45b7819a16da55fc60103312af63a488888d37153c34d4abb8aa220e606c829a8c0b129430240598242016407c42ef85de20e41744a37930a28dc31a4a938c42293a526c5311476205c2ad84c707b61e6245bc73f0eae09a41308a4d14a1055e13f814304120b320a4c1570292168a433c86710bd1ff612e846702ca22da366c0d90d990c8605283208f6b0a143fe478f82aa1ed208dc039023513661c1878e89ab135419a84d8947b08bc51e46cb876e1b2a3d5c2850f5529de29189f88f6f0a143db4a35800a28d24e1c18d00bd1b3e12e86ce92d714d44e14135849e04d24a1c23b152514ee29d89428dd31194374436b8a9e29da0c5c13f03150c861fa896a82370dac08d83210cb7196c0644ab9899e159a55bc7650abd2ad61c1872a95670ebc1d3832c91d3094c1408a5704dd08fe11f88e8956302cc00344a7830a096c4238467057e0e0c2538490955f02ac17a839291a70ae44694a9382da23a2469c25904fd1eae46087aa8ffb08e43fe80070086234a3fec84715261ff254ac1a5033e059400347ab830a124c3d58525030a124c54a4aad8d5a1bb42444aab84b2060c162827e95531a6451149f9873627e41ce485982be2162528ca3b14a12a9e011819c954b12fc0af887b10392a8e1e0828e9543141c2ac4a9f8e76149c138402f860e00ba54ec39f073a0bc41eb8a2908dd0d4e1cf839d06a60c22121c19f0346090a54dc183059609fa54cc4bb139a2a120d2c19f00420692423c25b108d2a5e02e80f4952b09fc0d28a93808a231247ac52b09c212ec3d784fd05461af413f86a902ee23d2548c4bb07ce13f43c3855689cf14ac15584e70aed1ebe29884bb14a9095e12b87ae951f12ec4eb4a8d8a8e095414d4a8b87ae15a2532c4bb14ca2a12544c76b05c90cbe188832e950f0ae41734a85897620722ecc4bb0a621762541c52b11ed17662ab84f78a5613da061c5d9018513de27086d90d5223d224fc4f7093d2a060538035019506ce33181b30b491e3e1d9878e94ff10c42a58586928b251413441a3833e021c0d14a7d81ba0a7a467c203119d229e29888a6894f129c27a48578e921ec442b4a7b8e7e1d5c13085130ab929e61c183b3081a278a534c49314d129de2a8833894eb0564126809904c929ce1c9851508dd269e22e89a68903))) (q (q (ReplayFast.packedGroup 6 0x44c37a87ff00b2148412d856b000e12bc059846f05e222aa02cc18504fe0ea446284a7000e02cc02c40038a0e143408e82a9000625221fec52b0e66043438081850a1a09642a388d3027a09fc29487230546119c08e800712861c240af895d05ad035e2aa872f021a1c04283850d050a1c8c08e85710e3222a4154800389e2029c05180990c6a18dc31e86230e7e1a64146828f0e9604bc45e859b00060f0434285e107fa035c21387fc8ae315c43954899821a1c041428723109b04743b9c50d087515c60868701050a1cbc2b7852b0aaa1dec2cb857101462b9c37a4571821a1c041428723023a143451082630ae22aa430f41e18e5e14ac3958ab50e66226438c872b111a2524391810d0e0215bc29585550ef60c5455a850d03c21cac2aa87ff07361dcc4968309028a057c1aa8357109a1c22496c39b00560e72454c28512921c8a44cc2590a8e14a423284670f6627e2446c09501461f9c37a47d187360e743e889e08fb708943ed89108e0b1c1444648518a161434104c209155d20162858acd0cfe16d442e4619913211ba21dc9410c3e098a1e6c2f1100908361ce839b00560c044ed80070672119c1e68528821b141c28689c904be200408683890a5615bc286877b08760ecc397820d0ffe028c30c8850841b15bc295810d0ef610ec1d9872f06d2063418a849700761cd412f880107122ad439985090a1a22a4239847105e212bc1d0856b012a14742a18265041a187c185865d0db522a628686a70d4a188432e82650646025417888a88877043439a825f10020e2455a850d0ee61ffc20680a308761cba3b9c5090a1a0e6c3b9839c8ef71cd41c48ab50e661c9c1da83c7081a1dec1cd461b8c3609823b9c09505e21f0a21dc113087510f6014800682e71424286815909761d44132410d84be200439581730e5e142c28680ab04ca187c33e8acd068a212430e86730e9a16bc420837b018a0d0c48e810d087a259c3cc41738ee61cd40b987230b2624b44728708925b02ac286815104ca18743a6890d8a1212fc49a48e5920e1044200833910a7150c55c47738a1a2444398c7430dbe289a379caeb102d0cae1818373065505ce44481730e69082633f86211221080e53c83550ad905ce37988e5059e0634295856f04be1cbc39987310ee61cac55a84d9073600ac144800704b6119c0c3852904fe150c2a28547059a0ce40ab820904060d541ab81e502e51dee26c802b06220c04003842f0672096c23389ee8ee7143448887430c7218742d7818d059e097c14489830ee6096438c47738456290442989808e632394397850d07660edc395872701561dca379c6f30e6a0f5c2068729945a1caa379c3d711ca142c28687310ef61bcc20d8729015622b23bdc50d014628243be43c78e662ad4395872706221dec3ba892d079a0f1c294839b073a00ac4ed48e582b2228a467c5070f16156c2b8875e917b0474283850d129a0aa427880990c6a18f43118699051e10fc1e18003084e178406b48a3823a08ac286895d05b92226283850d1391186630c82648fff1cac37a841b0e691ff621f833f08851ece20287af882e0ce23bdc4670a460c441da8775125a0f1c53b474f8f6613ea01ec2590531003e007803c8e4b17cc49e4721823e1c7e11782dc822b0dbc08a471d8132029c2d446d387821b4a260c4c10abd1c5619f87988e230f5c44c470f94da05f2023c04706591c362a3856a8e170bd44e047058ffe155a37fc4c107821d1a367c11311451b1648684908d3f05b401281e88d3702d44b7457d84fa1242278c2a905ad1166141882c86bf200c238435b8f4e072a15dc21d02a2072a122c759102d08ce3a7874a842308940edc4bf125e216209ecaab00dd022e16a87590f9900160ed81bd15ba0974359869b0546237c28e8211042600140b481e7028612bc0bb813d01161af435487330afa1cda09ec4fd01171ccc2708736800b04f40de86b315ba0aec19a84f10d8a0844109869b0546237c297823301d61b3c002845907ae0d6c34f855b0dca18843008269017e0662002c1bd000a2b74359823305760844075833509e21b1434d82a311be147412e814503ce09141ac808b06bd1b3e3828aef0dfd1166109855515c6001405e835b020e03e21adc45906b51a7e38887150976175e564881c88b30b7431b87570bb50d6e390872508b21c2a108c1bd15ba0aec34d82a311be14bc19a86b309e21b14119813d0aaa03ac0ef835b028a04dc0b48ae30422175c07c81070e7a06f40ef8169028a0794257869f0e3a1c2c3de871e8d3f06f40ef8169028a0794257822b0f1a1a7c1f3877b0e191a7e0de81df02d205140f284af0ef61c3a34dcadd037a08cc35982bb066a04f427886c50d3605a40ef81e7042612bc39b853114aa1cca34dc69b09761a7a34dc14503be084c34d87af0ff91a7e2aa8ae30d3e1b3a362c2b90d891b3e57287208d8b06f456e87c703be05a409b82bb06b603ac00282110ed60d7a34dc21315bd116625d85dc85772b7411984590d360aec37d469b95ba06f434d816903be1f1c12e81bd000a1b1419c84690d3605a40a186cf15ba077c1098459027a0974359818704ee1c9447a87208d372b740de84590d361ff60a281df0f8e0564385469b88b2001436286cf054604f40de87fd03b61a6c39047fd800a1b1415c86ce88b3) (ReplayFast.packedGroup 6 0x1ccc39387350a0e2bac24a836915322a8451789cb028a1b7c109847b034e196450941f3858205cc39a82850a0e14345758a991542057c37287090c421ed4131818301461bd43b5888082af05cc3998285058214342c7854104be22bc37a870901462a9208dc20d0f221cbc104873508f20b3c0b9818d0006141c28681570a5a173c39386150ca20c3c5758369110a2a844e5811b0dca07cc310876d046108260b985410b1e0e0c1608209079a161c21a83a70672105c3e84157830a0e0c1da831109260ec424686e9086a119c00381570671083618987330e461cbc1068555023a141c3b98095014e02641a7872706d211f41f583db15d62a640a7888f139511f6283878910d90d3e1c185550a120ed45758a9c865f298c37243138e461cbc10684790aaa000c28685ed109a029c04c85a915d6053c402420d8e460c4c3c883890e6a1ccc2a0872f023a1424197872706d21dcc04a80a30dea1ffc45582f1041a11ec2b584af0e9e11ba197c389156a1cd408e80030a1214341da888d04c6187c30e87430b621a643a6863905ba1c8416b821b065e0e6c1788618865f1cd41c483d70ffe105c20280e70672040424c88290b56034c349831b885a243c22043138e4611e439a879102e6000c2e78651061e0824393872f06d21e4439a8541023a143421d820d8e4e1cd41c48509012a028c37a87ff115615ac17884af063508261c183b50622124c1d886e9086a1ebc10641738e021d44104817306260b041eb859114fe1fbc2a4833908161ca2189c75102e60b0410481730ea2164453f848f08661fbc2c4854906720c4c197872a8627147c219859107660d3c18984ef0ed10f362a4847c82e7123c10480030cba0f3420786f7014605ca32ec003091e0cbc39643cd876605640b985090a1a02541e683a286270ec42268373062513ee20583b90fc10d3e1d9834e891f1d4410480030e6e1cd42c88541132911f627587c484bf163c3c9420980061cdc39782090156097c285850d0a8211f212fc7510156000c39b850b0a1a097c23ec73507ce22b212fc58f0d0908263a8872f0e560824393803b0d9e097c3938369007614244008aeb092e11c435386a50d42180432e86c1032a1b6c27d8177061611f426d848f0e651b3e00187370b1e15043c986cf0de9082639587510fb60ed4001873704be1434446880104ca18743a685090411212e003810d8832043240fc569159e101419c47fd8b1a1ff2402c20504c11ff62a0840d0ad11d463a8873511121c02101c72b156a0ecc10147958822100419c47518e021e543c8858d04be200428685410ea21cac05582650c3a1d34285861f0cfa2b341eb890d0af51d46284850d0e8a09842578750860f1cbc183872a8fdb153412c85288fb7222439a47c194061b923cac70104be1c8c397880111451e4600187368e0b0f9c382477b8a0e176a37fc73d11f11b3e28686ce8d0b2a2c408467f903e1f122f0c0950189129e3a186df0bb50ff625789ca865f02ac0b9432b844a24da183c50d1222187c420885c841311c4257879083c328ec3cc415780860c0c197410d81660c1c1d1405991920ce2001c52b0e660434380850b0a1a016406b8727041214ac399810d0e02061400187350656016412f85090a1a1cac55a83b30406055c39181e10dca1b7c31086a104ce1e140a28709047206745758a9d08de007c17880b9081e0e6a0abc0590e562ad41d98203021a1c0400187350872141c28682630c2e1d0c0ab86230c721b7c38c895b0c5a205c51d82a906962a8c1fc432b821a1c04295873300b2035c393850b0a1a08240018735021a1c04142872300b2141c286872b156a0ecc10182630c2e1d0c0ab86230c721b7c38c84f112c618b440b82a902320d2c146828f05aa126c1e081ed0f31080e04a80a30f2a1bd20abc7350a561ccc3a186df0c5a0f5c49687cd0e120604003405980061cd439780590e32055c391810d0e0215bc0f086e50c421d8c05186f50b2a1eda0f0c6f30e69055e283850d023a252415484f1014e026431a86370c461cfc3ab828d051e09843168817025e126c37f40598a561ccc0868701030a016400187350e5e0964469827f0e460a8c4c286370eae1bca02cc72f00061cd40868701050a1c8c08e88cf07ae290c55a872b113202541d082f10e6a142457587bf102d000e0868701000614ac399805901ae214439340d7830a124c1db8311085e1234232846706720cac003405980b2000c06b8723015614ac399810d0e020614285850d0f56230439382f5155e031c33f80310c42212c0ce40d78e5e000c2b7850d059e047440287db0b2e0f5c2bd405980061cbc0558898800715542958733021a1c040c2856f0a121cac55a877b062a000c1d9840d073624b402c800704b6119c29485470406164c0ab81450f8101660868701050a1c8c3958ab500060ecc206892d111a15bc29585550ef61ccc0c285070a1a016438c82a90ec6185c3a186230c720a3439c81a90e12001c12d84670fd901661d9840d07360c542a38a7906aa15aa001c56f0a5615543958ab50e66043438081850e5e078406b83fd0e32000c39184a7012a028c37a87ff1156016412d8007005a15c601188c10339129e2aa872f156a035c1fe871900061c8c2958733021a1c040f0856f0e56142428682630c3e1874420874d018a)) (q (ReplayFast.packedGroup 6 0x3c3af81450f3a02540d5807907b20f940c889850c6a1e0c38c853d0fc10646007875f059e15bc0a281910e6a1e7404a87af00f306ac03c89848ebf0aa438c856f001e06441518735028a0b3c12a8273151a151c41785ec83230b3c2b78389112a0644389474f92261bd20c8c74f001e0a0c380811d07ce18b4372863f0b6a064449b474f801e05143a741578e12055c37a474f8a621d6c154871904aa09c404a875e801f15bc1678389001d1166054885a801f225400787130e9e1e8422c873507ce18b4372863f06551166154870908b21c623d0c6ef0e691d3e007874f0e011d7e3e487b48e9f1cd41f3862d0dca18fc42a470787ce14c425d855715221b8c2b9869914c11bbe298875a8cbb082c3b0400f801e1cba2d4c01f01750f2e12983978e7609c2065c3e9014a04744bb80cb00f318f434c811d00f106ae08e891d045220f20abc0051225032e31c863d0baa1a643a780ca80f3111432e86350c6e1e0c3a4888b12da1f82007c00f05520a8c451807907d21c6437a825302ad002e0058a1c80f301e400782a90546228c38c825307221c0410e81aa82af151c0ab439184a622a20d5c547151a033408e839103560b743d080e68723151c05281ab8dea055e2cb8684821f095414c407d8ad2151c3834079801e0aa415188a30e321c244688547151a17b41e58157083e165c567404d84a621a2007c04d0dea0fa4052811d001e25dc31a86370c7a1e0c2f287490d3203a41cb888b0cba0d2402787e0801f013437a83e9014a047403c86f10dd61bbc31f85b50e921a6416d8a1b01960e5c087807d10da08ac00740798e12013437a83e9014a047445181ab0c6e18e431e87490baa1a6444580cb0cba043c22287eb0aee01e451c41ab8dea047416d895b04561c6422c8700809b165c4298709044a038408e82db0c6a18dc31c863d0f0618342ea86990cba1fac0d583d70ad222442b6852f0e3212bc02687e08357047431e86990fd6197431b87490c1a18d43c18225021e11141b7875f0fc214bc2888539122a159c1c88669095e02a42e085a900aa06ac0e64853920e214c0ab404d83a6072c0268073036206bc4c380ca91530a0c21e45bd814a174c2ea85e50e9218e4074839705ba0b5c10b8999002a0d2410e85bc9147225438948998506095a44ac7bb0e4522462a385688fc315dc3f085788187030c453488f927a01c403743818d860e0428d488d8c6e1d5c5134889829e058c34186c30132288242ec6350c6e1e0c39f880904c9216e01980ca909b1cfc3fd826307be25fa3eac15f0fa9172e47682a90e8618e439c43f38ad22b3c42643e18156179439f861901ca244441883d707c20fcc00985130a2e092c126856b0b4612bc2e5485192222b1c41845cb8b96198a426c8c9083d172e26f85ca9023047405589688fd70f941b384448fc3109c51c441d883a1f6e268856a8fa708ac16d86370e7e1ec447047d18e7e2af23ddc72b0f761cbc52187348f771cbc395811d0fb21c643dd87af87ae1eba3dfc0ab10b61cba3ddc72f0e5602ac30c87b58ba6216a3d7c5470bd91e4e3b684c9156d1e4627086a90f06287a3c4c385141d05360a6859e8ef705ac13a411f897e0da444a410f884e043a03ec11f05b601f4222477389c2076a075c0eb0a4e147c1c28007053204340e083388ed3119c12e87808e5b045c1f7872c8ebf28e450a85768ea30e1c06e44838616120a367c15b0d9d1d3e03c84448e5b1d7c3164027804e0c22394c21d01151bde298899714711ba612a87808db7001400346cf85fa11ca1a9c353005a0e7a343ca230e4d084627082108d0b15a42b3860502ad1946124865086bf144c287835e8cff05443e989088cf3116c33c4347868e29ba32ec42312e519464fd874a8c331cfc3a487ba8317081c0c546158d3221b20dac9a3036917b62cb8568821f043c21f45cf8a8e159a2c4c6a308ed14b63d2874a898b087449f448f84e205bc1a9443d84ae09bc21e826c891b150c508420d88ce083223ec0b7000d11ee0a7859e881713bc165858a8813119c24843fb8a92232a029c4c500a6074a1e6c8910ab10e3e2a584350b150d3e4ed8007030e09fa1a2c1570de90c4e4a1823b0fd6001a183c40b067108360c3848c836706cc3bd41ed93aa15620d9c2f50f7d05ce154871882370e3c316400383da046c0b980030e6e16440d9843305820a142c385890a42152454d84f284070ddc19c41ed83da1cd428682030e5608344884203840607b6391811b00061cdc219850b0a0e14342a0858d0ffa1fbc39582a3058e0b2c45f80ab12221c6403886170c3e1d0c31185b10cfa18e4147828d155e1c9c1db837908aa1134083873d07ae104420082d30dea0e5419c81ed0212034c17d84990f31097e2a0858d0b0506ce0d982030e561434488861f0cfa05cc08d850b0463035c557872684071cd41c4811b0a1a080c131820d8e861b7c3bd41b382361e442c685410aaa11e421c80030a16141c28687fd0fde14b439582a3058e22fc34380ab12221c6403886170c3e2044311867d051a0a3c1a283c10366033c1fd420989d6119424841f388ce29da0d3c58f0a8219fa08dc11b0f2205cc397872b015607cc0d3872283e7046c18341a790220f9c1f487350dea163c3db41578812107419c411b823608343c881730e5e1ccc142815703e6) (q (ReplayFast.packedGroup 6 0x961c88700804308ac077856f059e01cc2858021004a1cbc2cb8a010c6e1d243d8892b0dea214c0234025804201cc29587330ade08ac07785550712028401284151386041c16d86370f6200ac023c90d0e1100ae39e818904a605c4139891308ce06e40a1402580e615bc077852b0e66008405087190a1a094c0c6855507121bd443586550c6a18dc39386230f620c441db880b0352243438488e502e209cc05d802b004a011c0f3856300bd011e22580468143094c11580a0804301cc29587330ade094c0778389059e0a8c15487190a8e00842cb868507e501ce0d1800f045603bc2aa838900e604f438c853d02961bd420a89c3020e1cf416d81890c6a18e43c185d50bfa15e42bb842109b60644393884f123602544b8419186220edc36240c9807603220a5c1a300e604f438c853d001e094c115886b0caa18d431c87270f0617f418883b70af215dc21084db0762148c248817704f621940c9413d80e6068c0078253045603bc2b780a18a8e0084162806f027a1bd420a873d0ad606cc257880f02960284393815510cd02861bc8311076e113c21784910142119c003833906060104559414b84ee061c48987e8827b0b142a380e102220b6c31c85d5138a1c9c18883b7085e29f409e856b08220ce423284a90af904f62a3880f094a0ce426889e50812070a039c22b0e6601cc3bb871880e71ccc0d1800f027a0b14037807101de10e411587af0e1201cc37a8157082a1cf44d6407389c208ac088814b05b618d431d80730ce60c343208190827b04f407741b38dea1c240ab89ac83470aa438c81a30546003c077856f00410326064866d0be61e92010c2530a8e0a6454681b30dea105455d856b095e18144078339083a0d441aa870913ca0554433872706220edc248832d08ce001c48980210f3906ce070814b0e4e0c441db842f01b9052e05282f5138a17dc2e9814b02b61d243d8839314e60df423641a385521c6407782a3027b08ac2a38a8d04a61ccc3d7870911be23440b8846b000e09cc37480b10ea103be07f800301de1c4a054c4bb0e160fc405440ef81fe14ac28485070ade0b3c12987350e6603bc3808185050609fc39d813d059a083c5348aeb03661c9a09ec283030a04f40d184930e4e226413a40ef81fe1cd411580ef0e320aa416a86370eae2bac55040ef81fe141c39a85b901de17343f9c70902ae1c1e0b888a081df08ac07f87350a561c1c07745c786fa171a050c4650fe5006e050801a8f2308843d7401b85f2006a328c0030ca11a162a3868480e714ac3c8400b80e6002a1abc0051231009e1ab80268de71ce431b873f13f90d060e08a7c813f027c1268262832313f4281834106e103fe03c8734812704440494079832201e451385310db21b943c1863f116615dc16b80ff09c604b20c8c2ad055601e4379812d8dca1b7c31f86210cf62444418812d00322032096c24b025901e642b85cd00f206443894161800a2aec14c81bb0382001c39e81610671215e42b807882c301840b0485785520a8c0c687130e3209541418875006a1cca3bdc70902ae1dea2e6c225011501e639a870110ae08ac298800f08722bac07780790b99215e39a884d89c22a3c11580349077100c366471f894611aa373c6e711d902a617a8a7308de026c05489a68197042c065412d8d86292c3d2871e806b138425d8531102e299445c86d9045e086c354878311ee15dc096803482f717cc0bd471584aa29f232ac9c51076256a191c03b0c6a195436c899912c6085c191862d14761c523afc1110ebd17e60ac80ab045617e42fd85fd0f061cfc3d88a7504ca144c28b824b0aee1b3c2d184e313ee1e96085899086d70de41b9836b0ff11bde4c087a5106119b64c689888bef0bd44fa88570bf516f608883f50b7a27120cbc6e50dbe1b84300867b0ce6065c42685048b9b17bc16d84e3021604642e686f707be155a03cc22b0c7619cc28286370f6225f419386390bfa14c42f784e30b9a155c1ef899709be003c21c80790cd2192c2fb866d13160dc22e6c22b001e10e437286df0dc218fc300867b0d4219cc16d897d0a0a042c08c884d0e1e065a03cc531045617bc27184df00760bd4433892102960d941b685cd0aae0f7c33187990b46042c03c45cd8dca1b7c31f865905b60c7c08585cc90cf219c4fa47598dca1b7c37086010cf61a84339898f032e25f428280370eb217141f882fb14b2167c1bf839481df12ec11585310ab21b9431f82dd13321b7c350867b0c020ab4155897d110a21340778196909b02fc4b68758907308ac44682d490470dac41c83388fef04644cc80371045156e05583df11b602ac1ef855b0dca1b7c310867b12221fdc415c0190d851d6601b882a85ef1b241f880ab12aa0bdc392c757147621322dcc77d0eb216e20b0c41301f100d6392817a803701440b08035003624e2456c01f033922ae3d082749147211c0034899812a12ec17a85590dbe19ec3508a7290d31f342648a2a90b7089450345898f9a13240aa8588907f0bd425d89cd15a520f65158558905f0f7c2ad47e193ca1ed619b854f11991ebe0aa84bf0bad1e8639d87008ebf0fd40528a32819704642e2400f8e5e15bc1678389112a003c3894079813620fa007c00f028a1e7406580790e021bd444c891281971d7c06541ab8e020646026870880f3) (ReplayFast.packedGroup 6 0x106c1a0411b8a7a033c2138809051d017e01780010e562ad41d98a5b0dea10341cd89f90ade29e4013833506aa15ac28e85470e320aa443586350f061224399805f0e121f5c0b481e703d204fc14a848b0336125a02fc02f00022ad439583b314b61bd4206839b14f20d542b585470e320aa44358727044a017c012410d8552057c296873881ff2ac41ab40c7844a1f52045c0010e5501e61ef837d110d00be04580790e5e1cd4017871905521bbc39580c70e5a1c4c37a80b7850602d41e5402f811601e4397811d0e6a14c4017872d0dea000439580b70e26000c16b8a370c6e108c3ab88b714a228ec4448816816f09641418878805f022c39380790e5e047439a856f059e0a8c05b8713112a08a4384834b0dea0014144806308322ac407c8007025602140b6802e816f0964141887711461ccc0b781950e5602dc138408b8e4e1c0401d80790e5e047404580ef8e320aa43bf408b8e6a01e439787010e4e022c39686f504b214c40a187091376261439586370e7e1d5c528814906b61c4a045c7010076047432f82ab055a00ec08e8a190f82293203cc73500f21c6404580c707221c4a063c2a901770084278896305aa046425d82930436205c0b1814f14ce1b92045c0790e3210e439a87270e02022c15485310e262004010824913fe052c1a8874b02e6258c10b82d5100a185c32884b50c46117c091828c811701e438c82a90e6a1ca438487270076094c045872b07260b5c31b86390eae175431683d707060ecc52b839c811701e438c82a90e6a1c9c01d84390a62195417a86f512d60c8c311878301161dfc083810b023202ec286850b051e046c06683d701e6025406340bb8a6222cc2bb84290d161a34327829d061e13941de85a681170bd44b5803b0a6220f427384c7096a192c065877e80f302ec39a856f03321c4c07f82450dea03bc39980790e560ecc04581b30e11022e3e6815f01161b9410a834f0c7e264a03cc735000601e207fc0bb03321c4c0018735054608a438483b10e66060400382310dea0a2407f872b076604321d8c735017606640778712860f1bd4181c00510960a2612c88d110450916183827a8463044405180c50ba61cfc181826884530aac15687cd02be1b941a7863f0c420b7452787a483331cd42988283033200043958ab50766296c41686f50e12044416c41998506096439a8727054621dc39988a3032a1cac55a83b3016e123a0cac53110d21d7c3bd40bb8e021cd439380bb0e521c240ca8713100227fc13d872b156a1bd41d98244832b1c0439a80bb0e521c2412c872707c21cac55a83b307620b5c31b8757102e18b425783d7142e27e4013823081770964393870100760b3c15182ab01760a24389880104fe06640bb8229032a24f42fd873f029102ee12c87270e021cd41f080bb0e5509de0aa827687c30bd42de85890fe502ee0d180bb0dea05143b743bd85e6131c18f89b90ab10ec6384839382220dae37a835b82e21dba010c02106a30444051894c8043092415480030a6218d431b86230f061cfc3ab828f11661d8c40b87cb02060f0c04c80208293293c0a480990b9103ae15182a901d61c621a7c7cd04461b9454985a48697028c51888a68607053c0b183028633028c43f4307829e058c08880a305ae18dc181c73f0eae098c40b8a3b14a6093434142cd845e0db451742938976205c381880483331d540cc87a50bf61cfc52740eb81d6091213dc1110146251213bc21d0ea909160028206846305a40de81e6840f103c4fc41b5816a2a7c52d41b38706103c50b892d000e0c244ed80050aa5068e25d82450ef9062e49680b882e71464402861b096a0efc1fc414b85e6131c4034143899226ca05dc4bb017627d20a0c3ff060d04f6270847e8247087411481b481df000c42640bb9276205a050c17104e501ce0aa84bf12121d7423b405f897e055431b86390c761ec42fe867308ee066418c8504806b14ac01a40218696178a007c4c708dd0006010800300be003c38c88ed0fb214f42e582490c2e044408586230f06202c14789290aee15e41e180cb09be0002010c0210e25017e0b9800f80420284039805f004203bc1c4800f0e261bd4055813d01761bcc38440bb882a151c3fc80bb0246017411d80f501f20a4c05e80290dad04f6077800f00be008438980ab087201cc2aa87010456200409e82db0fa618dc42e84b10e7e1d241328519077904f6077800f00be1bd420a80210e2602ac03987010cfe1c2411585f9113e1f741788107006227fc393836b0d9501ce01080a10546017c07785470042003c38986f50156096414c81a900e604f405d870902be12fc1ad82688177096455d85470ff200140b088d1047602ea09ec2591576151c10982250e1200140b088d10177001c482869e80e71c4c15182cf0e020a24115880104fe05dc0c582070bfe0d3c037824b049a0024038897a80bf017c05280210ade0e2416787130f7602ec31a86370f061cfc3a482630a261464039892304621cca05dc11100e60b5a050c0030e2501ce0108713022203bc2a3825905460a6c066829903520f842e9809280bf017c01087130e02200437b405f80e618dc39f8021014a044407785470e261c0402f85c90bd2223a039c77d0e01017e3898701098a1c22023c4ab028211aa015c70104ae244c45540218042))))) (q (q (q (ReplayFast.packedGroup 6 0xcd40a081f115d613f20a0c04b025a28ea07ec0fd0189017e299846100bd04fe36483f107be02ac28c89110e86031436f810b03c1032e009871281931c4c521872e80f71b241f880ab023208bc4f482dd0e4a18da03cca3b01561b2403c83f10281012e19c833b0f31004e000873700261c640b5804b0e5e26dc380404b887205ac0098719054e0a94025852f0e0208ac0ca807b0ab205dc3ac407b80261c6415282a7009605ac380854b0a920ce419d813f0a5e16e437a8413045610cc21c81950ab21b94370863f0b6a19cc16e810700f6032426d857f124a1402064c73304560644064872680f70a9411585590dca18fc16e87a50be6032c153819700f605e452c8180827f17ec2fe87570c72031c51d813e82d7012c29088a880f71b9430084b303da22140cb84dd0d1201ea0b1ca3b01d605063cc8a3d0cc9012e02580b180021cda025c0130e320a9c15282a30e3214dc00080b10dea044405289a907ea1b94371863f0bd61a6407480e70096034c0b1872f0282111421680770da1058e129843902c605bc3be870102d621dc1418a9b00de13cc11d84a10952078a058c7190a6e155416780b10e5e04741f3878b084216642c340b18e3214dc05841958aaa2baa0c0c7f700f21e62058c4390aaa02c41158aeb0ab21e1c0a741638e1210e40b784db098608940f6414f924e05ba058c7010f420a0c13a80b11145050e264855e80cf0f3c06e401380ce04443f9806705a20464085811100020a2c009882880d3153439b401383ee07fc26189d5018e12e407586690b82004c30686bf09f9004e0e781cb00260152033c143029e058c16e86370eae031c25c806909861564297800105ba18dc306825505460a640d481cf0396004c14586690b8218c4033805482df2354397406987e213343c6406780d2019c15b4163844a053e3f981438ebe144419041418f921a5452f41238a6a0f7c2e3410d897611ba075c3f10981031e29a882e817720ac4184075849e06bc405402f805e269c2398a5d08dd017e12489fb0ec500be1ef899a804300842b782cf00be1bd401780750e12165c4294075817600be010855501160e2402f87ff0dea00bc1dc8075018e1c4c001856b021a1c240758173083a133c38c83390a7a09243c480950ec6185c3118783051e15e406684210ce90436010802f0116017c37a80c70e260ee4108810d0e661c641c18769040d031e0178021011601d41dc85550712017c3ff86f504a602d43b7856b06521f8c0a284af05e20c0418280a1000e11dc26b8709026e1a8425086c102461ccc0ee89a080bf017c010808b0ade0b3c2cb80bb0e12241c20b87b30fbe2ae205dc72f0ade053c0458389005e0c54195863b0ce6048c1e3405f805e008404583b9081a0444070805f0e26028c063894d0e121c6438684cf09a20ce41c2818b0f11017e02f8073845608940d5405f80be094c0178021011601d41dc840d02220b6c31d867300e61c242b584af099e134419c84fd070a13844fc88b10e6501ce088805f05b618dc30686350f06094c0178021011601d41dc840d071201cc38c879b0e6607cc55a852880e712fc07083910e02055403981cb05e206a41cd83850e2901d61dc840d0a3e20843ef405f84a6022c01082a3055205041c887190e121c042a38225097e05543be82990c6e06a430681ca806b02943cf82d6804302ec397811d01161cd429880350e26017c384814f00ea0b5c396863700421bd445b8719000a200418182c5000e09f4037870104f2250a03ac14f0e6a00d4389805f0e12022c05d872f05460aa403a83070e3100d601a870904a61cd405d872f0116050c396836a828700d4384814f01161cd415182a90e320c0c0b186f4806b1cd405d872f023a14c416c873501761cbc29881430e02094c1518034829f022c1da802e81771cd40a7871300be1c24017808b077205bc12286f502e602ec38c4173881e0c0c00282c515621cf41ab416f8e6a053c389805f0e1200bc04583b905460aa438c830304621bd20a7c0250e6a022c0a78709028220e20b1c39103461c020a0c02f07720a8c154871911a205040b188df0a3e15440a4416388fa1c1a0a7c7350f9a1b9431f802f01160ee40a7872905ae1c040888283036a1bd20a7c2530e6a1f34372863f011614c4151814f0e0200d643b80350e65053e10e8ac105ba012c08381110dea02d420780f880eb0aac156811d00e9052e49b87a9039505261cd8301067104fe4cc87988247138442d4075914e028c07786e502c6053c31f86210bd6292c49b80750f5903be45380a311b1017e11485cc805f1c9c02f87130006048c38c82a90a7a0924017872f023a261431a86370c7218f431187830e7e175434c828f101609442bb8579150203bc24e81f908460d8c222813f025e1d2a09fc5a10b460fb4331402f805e022c26c8095070610341d9839b00be1c4c0918719049214f4154802706a2098c4a686f50c2e041c2db80f4824715bc167802f0116048c09f87090a8e17b43d984cf0b2e173a09fc05f0e2600bc04581230ade0b3c0af813f054609ec37a859715cd04fe1c182590f02151c14c84ab0b2e207a091c547070610341d9856b07360d5453c409381261bd2077c0990189017e1c882cf0ade00bc02f808b0e5e04743808727007609dc38480ef0a8e09542f684050f66) (ReplayFast.packedGroup 6 0x92429b83390832018c063807101af17142cf832f0bb5031e09580f0818b1d8c049894b0e860fac1ed807881630e9c1814091849214dc16b86350c6e188c39f8757051a0a3c3b1874b0f961564097849b01220f04053868281372ae440f402b881e001407f400980561bd408887090e02026c004858d0e5e0cac31c85d507221c4c05180c4801300ac380809b00021cac37a81110e12002438987fd01461cbc3cf832a80131c24015870100021cac04d82cf00121cbc12982830dea02c404a839681630cac31c85d503f50026129870105062a6c2a084330e8a0024499825e81371bd408887090e6a089426182dd0c6e1cfc3ab83910e26028c53840938f961d943b1407382be08cc42c402b8e021c2401584bf07221c4c039872f02be024c38c874b0e8618e419540938d6606a4112814a80e7057c000872b08361504070856f0b1a1d1404984af0e321d2c30f861d0e862104308874d0ce618e4112881d03a6072c39981b1035a01cc083810b023216ac35d84e901361c9c1dc84fb13be1bfc19c82cb07f5026e23b84ff067a0be450e407380021cac07082d305460a9c2c28a7f07f613bc19c873d00de0cec27d8071143a2a04393402b8e121c042b7873501621c4c264815f00e600ac297854d01361c62039c15f0992000439583d7081e10642038a7b0e5e0ce431b8695023a031c24c893705ae1e4c2af8223042a20a408081050a26145c28c86d90dca1b7c1e284410c421a8452789b108e900ae38087090e6a02c438980730e121cd4058871302be132401587190a6e026e409874a80571cd4058871300020b1c397870909921cac0708383076610cc0b7802b0136136c05b81db020e1ccc227840b09d6080c03740c7849214dc2ac88330db21b9411182150c4618fc31080fb0ec61d2c2e280a70132053205bc78d05ba18dc31d87570ce6156451d85010a6a0cfc1fc40b1800202dc395407389920cac112863710661cfc289876c80bf057c40e403587662762015c4311075000600080b0801704fc16b40098e02094c0c280090f2a1f3c0268877117e2a6c219825f0f42090c26b848706ee14a41d2844c801313ac24682090756160a000c0010222002c01a40018016002401580010b1a2044397400180be00ac000800910c201cc049c2c7012501ce03988ed0c3e21043df40738e2e0474039409f82be217a039c00b13d61c62015c7130dea002402f800110c2002c129872f0056047403982d70c6e18e431d863d0c1a1ec42ea85fd0ce61a6422c87eb01ae027c38485e10141027e0aa84bf11f6032c42d81d312fa26ac2ce405f800200242c6826b0de9002639a805f0e261bd4055809f0c6e1cfc3ab883111da03ac38c87250012057436d8708813f002c16b82d50e72042c10d8709018e1e943a18a4f013e244447681310b461c6400486da8177196c18f405f8e6a02ec129800b0e5e04743ad82d70a6e18dc31e871900be1a64359809514c209cc2108171027222ec47740bb8dea00ac005843904560b5431b863b0eae19cc05d87190a6e03265758558817715341638aeb029d00ae38082830055026e112870880bf1cd43e4872e8017000439b80010192218415187f100be026c0058001015603742e885d30baa1cfc3a486190c721a5c04f8831122223b41a183e505ba144c28b851904961c640f88849003202ec35987470c5606a415b8105088612c424f40dd81ba002a04dc2a30002032443087f10e5d00e651180390135037605580c481af0dbc40d87110889026e368842c812716142b483c9159e159c2508338802712a410584f280170324009871305460a9c152800110c21fc4039872f126e18e42ea8093000221843f8872f00e624dc31c85d507221c0408e84590c7a1a643f586370c1a094c07080c5113a253c04a809b0016169413980a10b46051438481af0391032e0aa819280f7051c0bc813480271c4c38c807b0026017e08e872e80271cbc009805f00e624dc31c85d50546095414c81a9018a025413980a1028a1c2425f814a8193004c39a407b8026017c15187ef0b1a1cd202fc5410a9a1c6a009c0010e6e017c00980c880bf032c02f854d0e320a94153812c80bf032c02f899f0e01017e151843902de136c0c6805f0e4e035c399807b0952037407e812281bb0a8c15280dc827f1fec31b41238196048c096c8ed0e86031e36f80c70259048e065843900021c6441482b705420464117862b0c5e033416e864f0cc218f4186842b024604fa03dc43300be1c9c1db80d700f61ccc0c684db01960a8c19c84f3077610bc0f5820b061603f409fc003000204b43a186ad122223b428b824b056e12140bd862a825b18e436f816280f70a8c19a837309e607ac036820b00f603f615380dd807a1c6203dc33b0666032c05580fd0dea037408882a100f61c64117894a81fb0cec05580010826113c083807b045e0b744a586370e320adc39f87f90c562144384407b815600042d288290a6e23b44a5855b0e8601e636f8a3c80bf10cc06580ab05ee1b2403d86370ba61afc1eb83f50dea03f40a0805f09d60ce41c386cd0e3214dc152812d00f1017e17b86bf09b60a8c399805f03d607c415284f309fa1c6446884c30e11017e05582f70ba603f436483f107be01ec0018001027e20a402f87988283032c05580fd0d920f7c26d85550666)) (q (ReplayFast.packedGroup 6 0x2892127c12700dd091629b8766802314dc25f815f0d0228bc3dc801106ca0db450e413982722b42121c2530a5108ee17f86450cc508de08987d111b908ce31088b4846302ac395422f824e2312070c177001502e607080b8845307741964225948a2542111c3d107a614a210dc1dd024e080a0b3c28302ce05fc42388c5118201140ce42178706278a10ac8c505cd05260a48211835615a2081c4bb0205013629e804c812714f4049409f897e027a09ec52b027905260cd8148841b10e42ca4129887204a2104c439083d081e21c8436840711543974201889e1cba0ffc4530e5d07ee228872e83ef115c3974127824e1cba0f9c4030e5d07c6200872e83db112439741e787661cba0f0c3b70e5d07761bc872e83b710cc39741d788261cba0e7c4110e5d07261b9872e8373103c39741b5882a1cba0d9c4470e5d06ae206872e834716443974125824a1cba0d0c5930e5d066e1dc872e8293147c2a18545029106665738718818312ec0ac80c0832314dc0c84197906212ec2d64191849227220c2c8930309043617a810d0729062e12989f281630cf417f80b106e106263f0803c830f130c0af80c0830b16b4133418181a6039a0bdc285150e0ae41748237104d05263d9814882e72b44553407580ea033a07fc13501fd02fe11080be82df0ba41008826800b06f40028a7c82d7151c01e4163884e24c421f404788f2011a009c4790025058623c893282bb11e438f415390ea1cca0a7c48d0e6505361fd87328297083439941478f561cca0a1c9a10e6505060c48732827f061c399413b86221cca09ac4670e6504c60c28732825f124c399412d88f213ca095c4910e65048e245873282371194399411988f2125208bc0a713cd04460a88a04821b1454086410b8a820b042c78586807b0ae401e410586de08b428241038dc61a9441b41018cfa222a07fc25b0a5103f6001838081f700ec18c40f18a6a0f6c2ab40ed898623fa075c22102a503963d8890c81bb0ac408d40278eae1ec40aa802681b7054411082670f4e074a06bc3ef0285033e29e828f1016033c068890281970bfc0db860b0c91031e26581d3069211da062c17d05fe191c2fa40c1900a0d7c28b83cc817f05440c940b78a6612d42ab40b18c8a19ba049c2b1051e040c2bc409184921db202bc11705b90136157828d03f215da01cc6b904cd00d611080ca805713243a04027899220d2006c137027609fa005c253050209fa004c0090e02002c006804d0e261634000872b0a821554167838300ae00ac04a80a30dea1ffc20e87e707420ed40138309006a03e2015c71300021cac02b87190b1a1cbc4a3871300021cac02b87190b1a1cbc08e856f054a0a9c015803907ae1ecc24c894b0ec608bc30f85ab0b621a6434980e701a60c6a01cc58d007101e607080da80730004397811d0e261cac02b871900560a9c15283830ade01e41ce83b500721c9a03cc0010e5e0474389872b00ae1c6401582a7054a15bc07080010e560e0c38980390e4e0ed40c54039849204743b1889b0c3e1a6443683dd007100ae15382a505461cac1c185410aaa15bc37a87ff0ad6133c56b83bb00560e3c4a58763042608bc30f85ab0d321a4c2168079073a0ed43434079956203b412d81651162077c0dc84f280af0e0c2a082c70bd21acc3f688d111be1ecc386846b15ae075c0ea8185071e001c0378487007e0682026c701009a002201ac12b00da08ec51a402b886a19d2006c00b059e1664006873500121c041c8871300021cac02b81070222042c37a802b0e3214dc0588095017e103c01a83b308660c2c1d18ae105e20d8419285db0e4e1b7c32c831c80af003439a80090e020e44389809105ae1c6431b854d04b20b1c39f875700ae025405181610de9015e39a82630a260322006c73500120004395800d020e044408e82d10dea1cbc01587190a6e0ecc2198ae106c228ba006c7350e02002c1c88713059e00342a6854b0a921c642cc83390a5e000439580c7012a0ecc348400d80160b3c2cc80090e021cd41c88713016e028c02b87190ade003202bc763054e024c4a5874307ee0f8c03c400d87221c4c0e3828b0e6a003437280a30bb6144c21d400d814618fc31085b50bd60b7413482630182086c117824b049a0034414859b020216ec07380e507ee015a05bc73507221c4c000872b0dea031405380990dea10e415187350e560ecc0b7817315d6136c38c80b70a6e092415282a7045e035a062c3b302e61c6429b80c68017000439580090016150404d400b80021cac06e800a8163092429b87630126185c3a186230c721b7c14782d50da61562005c0090e02031439a83910e26024438c854d058e161c16380010e5602c421986f50e5e028c1f7800a818b000439580c501bb041c088811d0dea1cbc20783b311e5031639a83910e26031437a80a301ba14bc2a680c70e310376151856f0b0e1fbc210872f07de1fec04986370d2a1c8416e8441043613e4414855f02021b942f586dc818b0004395873507221c4c062852f0a9a152c2a487190672092415282a70832211439380c7014e026457582cd0b8a11ec40240c7894e1d8a062c0010e560a8c1c88713059e16142c387ef086a1cbc05887190a6e0a9415380c5012a029c04c80c707f612a425084ed0e6601bc02e823b03c6051454c40c78e32) (ReplayFast.packedGroup 6 0xb9a00bc7b1002d006e1da801a802f098453588e30496093400b8346803704ec103877480331b541d181390531005651386d90dca1b7c30986a1002900460128701003601240368011003a1cac00c818300de0a1416088a30e26000c0c18177007e069c1728735020e1dac127808d0dea019c1f787190f961b6437186a90d3221b439383b5060a0cb422d848280331cdc380801100da012400d801d0e5605dc14280430e6a011401888af05ca0e0c45187130e02006c0c180490ed61bd4051801102fe05dc00c82471506199c131401982da0a1400c805b0ac20574294404582ee060c00e80430e6a1cac14280311512011412c85470311011638487130dea1c64051827a80871cdc011c4f7144d00760c1801d0e6a010c127828500460b92021c73514861c4a00ec713015605fc0c18177050a010c38c82b904b205ec2a38a89003a163c172806f007a0a6c37a873701020fa402281c3009607a4023822315ad012e0a287d10d562a0a022c2b904b21ed2021c38903060a1402182c10b1e15043e2801d0f6e05840968335066e08243e740438e2605dc39b8a8310e21ac200ec05f00dd006e38080490022012c00d872b003a011415182c105721c6438987370dce122200ec04b00361c4c118870100920a140368011003a276c08c81a4803b276c12c8719008606740b6827b0e11006e025870100920a140368011003a1cd4018801b008a096c4ed8173009a0b9420d812903550116142827e80370a140188713003601140ce827f0a4e096c4ed8ad1005227b200dc2850e6a01c41c4872708b6234c13f8719048e149c4ed8943047e00a40168709028a0d4c02683a707ae0b943d987ff0216041c24c80a30e6e099c3e1801b0c3e0bcc15782b10b6206043cc405f824e0684176401b8146092422d815f04ce006c13b861680631c4c15c871905821cdc29e88c505461cd404286f10dd6188431487b110b21c24124828f019a00c44ee86f48063106c0908a96803b012c380804900da004400e802385821cdc29882b90e32155404286eb0eae032200ec05f0e121c4c14288d30e3214dc13f85210a4e276c0b6819d0062007c011801d008601341cf872701120e9c03f87370b16136c00981e306d20ff203fc555050a15bc03f86f5041a089203fc0a300fd02260d981ed05d9021615182c109121cda02fc7130712000c142845b0992234c38c82490a6e017c34e86a70d42188c28d86210dbe2b0c2ae80a3014e02641df80fd0b86177c38e81af1339017e02f871280971e8402482530e020a14036819d010a09c402589130b510216024870100da0044142819f02ce046203fc113018501b638088c10091012e23e818a80230044024c27d0e4500463808131050a012438481470e4e012c26a806d11820e0c00887b309ae0d5435a804d073609fc00c83a905820afc27a812b026a001c014823e8023230408182850262150c251814f0486091c4ed8011009a00b455340118e26057c1428011034e1cda026c9db0d1e00a4456404b8e0201b4042887300921c240818719050a04c4389815f0096054c29389db00fe1cd402685710742025411e407f850a1c4c0af804b02a614842b5871302be040c38c824900221ecc03f8736810b1c0403680490e12040c38c828502620514044800b02a6211c38982470a4e276c56880290742004439b804d0e6a1ecc03fc58f029901361eb84bf0b5a1d2a008c719097e013439a80110db2205a026c3d70712155404281ab0ffe187c089861480231e0c311856f0e321c4c00184bf0e6a01fc1028785009a024c11380a3002102260a2870100da012438487a10097040c38c82c10e6e231403882a3097e1c4c001824900fe02140258616810b0244389404b8a7a188c3c1828d051e013404985770af206a40d880cd09b610841e186750096150c08d84ac80ff1c4c38c824900061cdc39a8289102e08f422f86d9014e026431187830b46013404985a480db1c04024870902061c64036871304a60a1421e406d8e5609240af823110f6027a024c285026208e403688c502a6276c0b6819d003a07a4142806d118a054c4ed8239026205b40ce801d003e0a0c024800b0e26149c097872702061c6403f873504d6037c25781df094a1d0419c86df06b21ad433d86a101ee1cac118810d07ea1bd203fc28502a6276c11c813102da067400e801f006214944238283025e1c9c08184cf15ae0b940ef8825020e0714105872b02560bd418580ba80db08e4142813100da250c4ed827f0582001c1898165026a06fc042807f011213d409583ad075e0ea40f482ef05262b5c2b0856304460f52149c4d3041a0d6410042898e6a2bac23886a30e810a0e11c828502622a5213ec02100121cda033c54d058e096414c829b00ce004c2c588ef0a92210a13dc249154908f638987190e6a2bac3404103850a04c446940b7816e25f42ab850f08de1b3c17d874680b708f402d81e882030f9c05581590976040c08087bc82b7056c48b4019918a231c03740178032005c13440cf83561592058c6730e9a11dc0588504802b1e0c3118531097e055411089bf139e2b0448689af12fa031c23b89d70a2e145403b8929002a024c51c8a1d019e03441f18573078909e6013863684ef188c03a40d181a2034c3a341e58cba0792135c333066e134a12fc2b90502))) (q (q (ReplayFast.packedGroup 6 0x12bc096838501fe11f40b0879d05e205143cb41318f66053c1cc8184823f069c0a641118312044202dc7010e6a1c8c02d802f07de04744e8405b8e4600bc02d80010e56002438980b502521e72088c0d90535037e51f847280cb06d4098402f80ca2184017815101bd030e2b38acf0942030a032c02f03060192087c8eb0379026605283f505ea26d204bc069021d019639a8097071201945758701005e05440ef88010e26028c134861d0e9a282c38087131002028c461826907c60fdc30e85af0e9a19ac4be837b0c9617c40b8823b02b605bc4c7409780ca1cd43958097005e05440ef40978e02023e38981590976025a032c02f02a2077c047402d833607dc4f883a303ba0724139802d00c9023e047838901321c4c3808735006713240af822103860714524860f006e00ec01981d3069a01542df86450d860bfc0dd408f805e05440ef802f0e261c0439589ff011e1c9a04cc02f00ae05440628172811f05ec02b815103c2086c10181fb022207240d8819301320ce2017c04b005d0236046806e805f1c04017811f0e6a21844b08210805f00bc391811f011e12ec3be86370f621d5c01385db106a1d0429781450e3222840c481ce823f1c8c000872a8237062408d402f83ea1bec004811f005e1be20fac1f50e6a1c8c0608713000200bc395414d816a05840a6879c83eb21844b081b50ad107ce000872283af01a405d400f8f621d2428a837f0d9e003a0c1c28503ae03140a88285049e060c46b80de83e3033c14c41ed918a04620f4c1a70706225c00d80b30a8a03fc00340bb84ba02ea07ac0d9037a03d43f2810382060a5a0c5c0cf031507060da856c81bf05ec0e0405f80be08bc06f41e78162077a0d2c1a500c603e20f2c5550345078e05a87e883af23040eb41df818a00720edc05f0242043410a40df85ce0ba406f824e80870da4021413183fe23ac07a408d80d204c404641d984a6023e0048712808301041ba808e83af03140a882ec811b023414c414983ce0522053c56b0a86029a0eac1a7016a225a0e7c11b08f9071e4be870e838b1d0c35088e28387057c4614111822201ba0e0c0c5032506fe062818a82eb03640ba402f816a00ba0dec05d01e906ee0ac88030cd502ee05d800501b20a7a0a4c3830292085a0a9c03b02b2028c0898a0d0ee2054c2e985d507da1ec434b837b1596288a07ac0f50de903de07b86f481e703cc37a41b5836a1bd20dcc1d70de906c60f986f480bb017437a406180c21bd2059c0b30de9048609086f4834f106c37a406380c61bd20d2c4190de9036606c86f4834715bc10641998ade13d20c9c5870e6d062e2c2873682a3068c39b413185921cda088c2c30e6d033e15e8736818b0b0439b40b18b1e1cda04cc5490e6d00664f8801880cf14ac033401785020262002c25d0009002609880210e6e005c4af80b10012000439580c50c3a04444ab81990de9031601087370012005c09880010e56150406784af016208740a885af0c221d344c7819313ea0aec06389010cd625f40fa80c4802f008439b8017001104c639a80210e6e030400440b180021cac2a08131080a008439b800901621de438686f5034a1c62058c0210e6e0024098840501621c64448801712bd02c625780210e6e00241c4895702b218743a18639133216bc115885513ea263c0584131831604c438c86f500421cdc00481a5845625620c5c0e9067200840a3c18b0e6d03a620b814681a3039c074805101a10076140801d0015067e38087a11149067621a873683170b1c0854189858e1cda0c2c5270141060609d832c8047289c36f86a111ea008c40e40f981f21bd2024c0490e2505fe34d86f482fb0e142a2824280db1494036826f005209b2091c141024500be084802e82f7076c39b413384fe0504037412588ba12dc238411f8df6000437e40b5816a1bd2084c1b90de9025e1fa80af0309014e110815100a5015e09286f4806b088402b863b0ce618e42fe86370f6218342f2800102aa12fc08f898f018e11dc01a80850396087c17f81fd026612743218a6f0476180c2d9809707ba04240db417992ae1c620b9c10d05d505c64ba891b02df08640be40cf92be033a0b6c095071a09d40a28ad282d3023403741678a7e1aba00bc159023a000411588550eaa18dc01d873f002d024e0a8809282cb056411b41618d1e02820a9c86d13a6213a097c543025d053604f8ad082930d541ac839a8047063c01141478fb61c2209cc1e50e1104d612f8708800b0014384413195b21c22097cab90e11026e04d8708825b2b5c38440a181421c22094c1710e11046e46f870882332204384410d8f8e1c22085c8d10e11041e2f4870880bb0174384410383b21c2207dc1d50e11037e11a87088193070438440c3838e135a030c0610e1102ee0de870880cb071c03240b7838e0902053c7610e11018e0318708813f05a43844099857200744694093822603ea048caad150502360dd87088113077c38440858442281a00dc56f0035020625f88fe80ff1f5c384407183e2073c19c406d826a001a033c46302f2120202fc9510e11016e13c89a4809b0f9c3a487b10eae245407880b6809706340084049814627f2023c4230ae901161138818808723f448d403f82be11da018c1a1029100be1c181e7073900960d0856c801f003c017401d82de) (ReplayFast.packedGroup 6 0x400a808b0e46002401187350342151c01682b9007a093c175810b01f601c40124023802200bc0478719005e0044000853d002a022c39180090062026439382530502017c011801b02520b8c17088c504ea07744bc801f11e100c60ca802f8012000400a808b0e461cd40d0812f00e215ea016c547020d008646281dd021e0784100401b8232049c09940158002005c00480150e2600664b7828100fe11f200ac0110182002439a81a1002900162a78004802f00843914015835615ea005c45b0002138440e85d70d3a1a8435487830d8221f40f780470fea0c341b3836f001500361c1801b076a10143c4892d0171002600080210e4600340048011002a1c6400b8713050225bc43988d3026e11f200bc009002703040084009801a002400080210e461cd400981a1035605242b640138022088400680090e4e00040108723097e0da428286c70b6a004c389896f016a00ec08988e8802712fc004872706d2004411085050d8205540e2400d80121c9c000872b001a14c40088155107d003639580090e4e000401087230e6a0034008818d0f1e125c0d080130e2621cc4b7801d005200640a1800680270024393872b13fe0042006c0090e4e1cac00084bf09c2116c431869d0d4e1a8435486010d8204f4008822109fe0c5c40a4009801a0c5425f8001001214c42ed86e50dbe1b8430986a10ce6004c1c4801102aa088400a897d010a2b040e589af08ee031c27180510195004e00480010a6200342ed86e10ce61b7c35086e50c261b6418a84bf0e5600440aa8221002a26fc10f832712fa02140e580c7024a138c0db86070c12168c338806b0662035429d83708013000401087230e6a002400b803100260a04036817d0035006600080c3041e150c0cc401780020034010872310de002639a800100421c8c0048031062a0034008871300120e2411081550e6a00040108723097e006438c8547007a06a40e5860f0c1a1a8400b86bf12fa19ac056809d01020d9c537401984421c4c0008773001a000c0aa84bf0492028c02485ff038a036c30e86270dda013c3a680dd1252071a004c00d0e26004411081550e6a00040108723097e1cac05780170c1e072c0d480090032003405784bf02aa088400b860f03a601440e5821f0c4e000412488b5035a06bc03a861d056216bc3878a40801308840aa84bf0e261cac05780170c1e072c0d4800100421c8c004801982d61c6200bc7430071003600080210e46003402b802f002e066c0848011002a030438c871304aa02d40f1827301f2006416f802c802f00040108723001a015c017872b006600440c68791002a1c6401a801711a60ae409f814105ca1d3c05b8083010e09d40ee80f915a206cc0c040358e5600cc000802105021c8a019c001005e14c425f871302be176c37286df0dc2184c350867300220884193897d135e03b404280150f72072c06384e300ee01540db86030b750036000802f00421c8c0068011018205fc389402f80020084391802f00ae1cd40d081b5038215a444887df03920d74032402f801a000439a80110f2207a2006c00100421c8c01784bf00661e441108873050225bc3a7806d027e003409d88d302560a8c38c84db0a7a02142f780e50d7d00ce380828704ae1d3c0cf402f8e26057c395823100260044418815f097e187c30e867d0b5e1d343398343017e25f4042890b03fa2592009c0010f220042005c64d0ca6192c2d58539084e1892004c15f1416002411986a6801302740568249000214f40af8a0b0d3a1a9c311807b0c2600242d1821f035a01d415885a4800300040058013004f04a443940138e26009c009802f0002028c08983ef0976157c37286210bd6039c066824504c61c641238069019e0a6a015c0b3000d009e008801300160004017810103221c640eb80690e5609640a38111011a0ce4090800701660692009c01300961cd2009c0130e6a002c00080b110c2026a009c0130e2600443958159014600bc1f482368027000401a873510c2002c09783450ad1002e0088221097e05540098001059e00bc019800b07de035c013889311061b6437286df0d7e0d9c31186130d4202140e5847106f625f40fc850f0a2a13a435b86bb0f46192c31881b701a60a3c1e284250569002e015800100260314005813f0e9e25ba019c001006600d605887348067077c015c02b0e2600cc39a802f07de13240e140338e2600ac008815f005e12fc0898093014601240e2861f0c3a179c307867d0b5e1d3402980eb12fa11c401f89af0a2a00cc495871904760f7406840338002218405880c3031500ae0088713005e00ac39a8101006500ae00088610162010a009c05b00260004017801102aa1cd45758679006a088435386a10c26180436f86c1005603c404280450a0a1c6426e8367019e025c33481a90b820734075805480b7004c025c1e70001004e3898013030e1cd2009c0010e26218405880730e3206fc12c801303e1010e06181be806b13241f78a290cf100260e880e30521000602587010e4600bc02d8079006a1c8c25f822b02aa010c000872b00121c4c0ea872680f31c8c11580010e56016c004871310c200bc08f8ab504860474050856b025a05740ce811b00f20f52050c0090e2607643d9846908fa028208ec72300121c4c000872b03b2047443081310ad6)) (q (ReplayFast.packedGroup 5 0xdc55f86c6801f002400d8015003200440d3857b0e26000c00e8249000214f40028007003e12bc096856107760e1407f802b104a0bc4335869d0d4e1a843c186210c021b041288929022e29d400781050b3e169422f80fc803f002400d8015034e15ac3ef80630022063400e828b000a00040f4801e8043025406f401f892e04342b585430a3a04e409180a6803b069c38c807d0a8e1c3405d812d005603d406c82e3020603da00dc735002a0024009c01900261c4a00ac0070e55003e2f885c5006e08b43364007800200241c4808b0e46001c0138712800f00140038011014a0fa40b24007800a0e2400780110012000404587230e6a006c3898231100227fc39380070e320924132861f1082247400186170f06254c3ee801505f60e2c1eb83d91386048403781eb02ce1e6200dc87312de027c3a74015800a0e2400780110e6a000404587230012000c0ac823113fe1f743e8872705f6174c375891d000e1c6412489531252099430f861d0cfa1d341a1837b0f31001e2a3802d01760ae40ba806f0216001c086805d0242010419c400f83e60014000800f014a0f9c00a80110a6215540d18aeb02021c1402687130a160df434a86eb02c6045400e8a390c65003e004801b03b60a040078712803700140f28000802b00140008531098e0bec4de400f9486001600a872b005e000400a808b0e46008c0048011001e001400d87131002065a00dc025026900160088009001e008c000801501161c8c02b83d7000a055c4008713005e0fc41ef828b0a62155457587dd05fa0e2c00f845b0035007e00084710d421b0434e80030f06146c125824d0e8e137c159401b8012003c0118001002a022c391805707ae00140ab871300221f74178810d13fe1c9c05e80610052007c0f0813b011208a40b4400f805e1c64007801b138e1c4a00dc001002a022c3918009004d003e38c8011005e0004011800f0e2602ac3988762801f0f5c38c855500020054045872300ae00241408aeb001e19dc34e86bd02da008400d8ac50e4d008600084e1150a13f4109818f05ca0a8c048400f8012000400a808b0e460f5c38c87830042006c00740218f061aa4000848915060a8c070401b8502094c02b80210035003e000801501161c8c004828107be0f5c0c6853100ae1c9c24b803b001e195c473830b00621224151811880630a040a5874f01f201740f6402580ae09540ab8005037206c419c854f01920a6409482df04e9003e17a800e800b03e4079806300c2036419c8005000d003e3a487b1001e02a2011c025004600440478001002a022c39182b904b20fd4004828111a605dc2ec801a804b) (q (ReplayFast.packedGroup 3 0x1c9c00680130e6a0c5400080050022002400b80190e2605640018383076a002c25780150e3205e429e85810c2d004e00480010026005a006c0090002005c00c871300220564007800501de1cd40a9800d0e4d00560048001002e096415c85470e1a042c0748058801b002400080170032003c0068004801f000400b8009000a000400d8015034e006400e87130492000c0088801001e007c40e85dd0d3a1a9c10c822d0d521e0c310806704a2045c53a8752803f116c001824900020014257856b0a3e0084128801e80431bc437586210f620084132401f896212f400084e10a7a00144948625008e2b2c48f890f0a06) (ReplayFast.packedGroup 0 0x3872b00220024000801700321c4c007800502a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296178 : (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) p2296178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h56 h58 h60 h64 h75 h91 h94 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1161 71),Z2358,Z3515⟩,⟨(R u71 Z362 71),(R u91 Z1421 91),(R Z2616 u52 52),Z3733⟩,⟨(R u7 Z719 7),Z1749,(R (R u56 Z2883 56) u64 64),(R (R Z3996 u60 60) u124 124)⟩,⟨Z947,(R (R Z2086 u33 33) u43 43),Z3246,Z947⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1195 56),Z2382,Z3570⟩,⟨(R u12 Z451 12),Z1499,(R u101 Z2729 101),Z3778⟩,⟨Z798,(R (R Z1843 u44 44) u52 52),(R u121 Z2941 121),Z4074⟩,⟨Z1019,(R Z2168 u122 122),Z3321,Z1019⟩⟩,⟨⟨Z180,(R Z1231 u120 120),(R Z2459 u64 64),Z3620⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R u91 Z1586 91),(R u56 Z2767 56),Z3828⟩,⟨(R u65 Z856 65),(R u37 Z1908 37),(R u121 Z3132 121),(R u65 Z856 65)⟩,⟨Z1058,(R u37 Z2285 37),Z3380,Z1058⟩⟩,⟨⟨Z290,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2499 57),Z3663⟩,⟨Z652,Z1641,(R u56 Z2811 56),Z3877⟩,⟨(R u50 Z883 50),Z2011,Z3186,(R u50 Z883 50)⟩,⟨(R Z1124 u94 94),Z2336,Z3446,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1169 71),Z2365,Z3524⟩,⟨(R u71 Z367 71),(R (R Z1446 u76 76) u124 124),(R Z2641 u123 123),Z3746⟩,⟨(R u12 Z759 12),(R (R Z1761 u97 97) u114 114),(R u57 Z2920 57),(R (R Z4014 u60 60) u124 124)⟩,⟨(R u91 Z961 91),Z2117,(R Z3262 u123 123),(R u91 Z961 91)⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R (R Z2404 u39 39) u43 43),Z3596⟩,⟨(R u12 Z455 12),Z1557,(R u101 Z2742 101),Z3784⟩,⟨(R (R Z806 u76 76) u79 79),Z1860,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4133⟩,⟨Z1023,(R u107 (R u75 Z2205 75) 107),Z3327,Z1023⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u57 Z1242 57),Z2474,Z3641⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z1594,(R u50 Z2771 50),Z3833⟩,⟨Z866,(R u37 Z1912 37),(R u121 Z3142 121),Z866⟩,⟨(R Z1097 u30 30),(R u101 Z2310 101),Z3386,(R Z1097 u30 30)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2532 121),Z3670⟩,⟨(R Z678 u30 30),(R Z1655 u94 94),(R Z2832 u39 39),Z3881⟩,⟨Z895,(R u56 Z2028 56),(R (R Z3207 u94 94) u122 122),Z895⟩,⟨(R Z1128 u94 94),Z2342,Z3456,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1177,Z2369,Z3531⟩,⟨(R u1 Z392 1),(R Z1472 u30 30),(R Z2646 u123 123),Z3756⟩,⟨(R u12 Z770 12),(R u107 Z1799 107),(R u57 Z2924 57),Z4029⟩,⟨Z982,(R (R Z2140 u44 44) u58 58),Z3300,Z982⟩⟩,⟨⟨Z141,Z1203,Z2411,Z3612⟩,⟨Z483,Z1569,(R u56 (R u50 Z2754 50) 56),Z3792⟩,⟨(R u1 Z819 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z3106 57),Z4151⟩,⟨Z1032,(R (R u107 Z2217 107) u123 123),Z3337,Z1032⟩⟩,⟨⟨Z264,(R u57 Z1254 57),Z2484,Z3647⟩,⟨Z605,Z1614,Z2799,Z3857⟩,⟨Z875,(R u101 Z1934 101),(R u121 Z3150 121),Z875⟩,⟨(R Z1101 u30 30),(R u101 Z2320 101),Z3432,(R Z1101 u30 30)⟩⟩,⟨⟨Z334,(R Z1338 u122 122),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3694⟩,⟨Z700,Z1712,(R (R Z2853 u103 103) u120 120),Z3886⟩,⟨Z907,(R Z2033 u39 39),Z3230,Z907⟩,⟨(R u7 Z1137 7),Z2346,Z3500,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1189 56),Z2373,Z3564⟩,⟨(R u12 Z443 12),(R Z1495 u94 94),Z2700,Z3762⟩,⟨(R u12 Z775 12),Z1831,(R u57 Z2928 57),(R (R Z4062 u60 60) u124 124)⟩,⟨(R (R Z996 u28 28) u52 52),Z2150,(R (R Z3316 u120 120) u124 124),(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z159 12),Z1219,Z2435,Z3616⟩,⟨(R (R Z487 u73 73) u76 76),(R u91 Z1580 91),Z2762,Z3823⟩,⟨(R u65 Z843 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3116 57),(R u65 Z843 65)⟩,⟨Z1050,Z2260,Z3351,Z1050⟩⟩,⟨⟨Z284,(R u121 (R u91 Z1274 91) 121),Z2488,Z3654⟩,⟨Z635,(R (R Z1630 u30 30) u64 64),(R (R Z2805 u114 114) u120 120),Z3873⟩,⟨(R u50 Z879 50),(R u101 Z1939 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u50 Z879 50)⟩,⟨Z1112,Z2330,Z3437,Z1112⟩⟩,⟨⟨(R u7 Z341 7),(R u91 (R u75 Z1373 75) 91),Z2594,Z3708⟩,⟨(R Z704 u94 94),(R u50 Z1728 50),(R u56 Z2875 56),Z3981⟩,⟨Z921,Z2055,(R Z3234 u64 64),Z921⟩,⟨(R u7 Z1145 7),Z2351,Z3508,(R u7 Z1145 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1163 71),Z2359,Z3517⟩,⟨(R u71 Z363 71),(R u91 Z1422 91),(R Z2618 u52 52),Z3739⟩,⟨(R u7 Z720 7),Z1751,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3997⟩,⟨(R u91 Z948 91),(R u121 (R u107 Z2093 107) 121),(R Z3258 u123 123),(R u91 Z948 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1196,Z2385,Z3589⟩,⟨(R u12 Z452 12),Z1553,(R u101 Z2732 101),Z3780⟩,⟨Z799,(R (R Z1844 u44 44) u52 52),(R u121 Z2942 121),(R (R Z4076 u60 60) u124 124)⟩,⟨Z1020,(R Z2169 u122 122),Z3322,Z1020⟩⟩,⟨⟨Z183,(R Z1232 u120 120),(R (R Z2460 u44 44) u64 64),Z3632⟩,⟨(R (R u12 (R Z568 u11 11) 12) u44 44),Z1588,(R u56 Z2768 56),Z3829⟩,⟨Z859,(R u37 Z1909 37),(R u121 Z3136 121),Z859⟩,⟨(R Z1072 u69 69),(R u37 Z2291 37),Z3382,(R Z1072 u69 69)⟩⟩,⟨⟨Z293,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3665⟩,⟨Z657,Z1642,(R u56 Z2815 56),Z3878⟩,⟨(R u50 Z884 50),Z2022,Z3198,(R u50 Z884 50)⟩,⟨Z1125,Z2339,Z3449,Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1171 71),Z2366,Z3525⟩,⟨(R u71 Z368 71),Z1447,(R Z2642 u123 123),Z3753⟩,⟨(R u12 Z764 12),Z1765,(R u57 Z2921 57),Z4019⟩,⟨(R Z966 u67 67),Z2122,(R Z3263 u123 123),(R Z966 u67 67)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 Z1200 56),(R (R Z2407 u39 39) u43 43),Z3609⟩,⟨(R u12 Z456 12),Z1562,(R u101 Z2745 101),Z3786⟩,⟨(R (R Z809 u76 76) u79 79),Z1865,(R u57 Z3010 57),(R (R Z4137 u60 60) u124 124)⟩,⟨Z1024,(R u107 Z2207 107),Z3328,Z1024⟩⟩,⟨⟨Z247,(R u57 Z1244 57),Z2481,Z3642⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R u91 Z1597 91),(R u50 Z2772 50),Z3853⟩,⟨(R u50 Z868 50),(R u37 Z1913 37),(R u121 Z3143 121),(R u50 Z868 50)⟩,⟨(R Z1098 u30 30),(R u101 Z2311 101),Z3388,(R Z1098 u30 30)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1328,(R (R Z2537 u97 97) u114 114),Z3689⟩,⟨Z679,(R Z1656 u94 94),Z2843,Z3882⟩,⟨Z901,Z2029,(R (R Z3209 u94 94) u122 122),Z901⟩,⟨Z1129,Z2343,Z3458,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1182,Z2370,Z3534⟩,⟨(R Z410 u11 11),Z1487,Z2683,Z3757⟩,⟨(R u12 Z771 12),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2925 57),(R (R Z4031 u60 60) u124 124)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3306,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z155 12),Z1209,(R u107 Z2414 107),Z3613⟩,⟨Z484,(R Z1574 u27 27),(R u56 Z2755 56),Z3801⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),(R u57 Z3110 57),(R (R Z4159 u60 60) u124 124)⟩,⟨Z1038,(R u107 Z2250 107),Z3338,Z1038⟩⟩,⟨⟨Z267,(R u121 (R u91 Z1265 91) 121),Z2485,Z3651⟩,⟨Z609,(R (R Z1627 u28 28) u30 30),(R (R Z2800 u114 114) u120 120),Z3861⟩,⟨Z876,(R u101 Z1936 101),Z3155,Z876⟩,⟨(R Z1102 u30 30),(R u101 Z2322 101),Z3433,(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1339 u94 94) u122 122),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3701⟩,⟨(R Z701 u94 94),(R u50 Z1724 50),(R (R Z2855 u103 103) u120 120),Z3973⟩,⟨(R Z912 u114 114),Z2048,Z3231,(R Z912 u114 114)⟩,⟨(R u7 Z1139 7),Z2347,Z3501,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z61,(R u56 Z1191 56),Z2374,Z3566⟩,⟨(R u12 Z444 12),(R Z1496 u94 94),(R u37 Z2710 37),Z3763⟩,⟨(R u12 Z776 12),(R (R Z1839 u44 44) u52 52),(R (R u57 Z2929 57) u58 58),Z4063⟩,⟨Z1014,(R Z2164 u122 122),Z3317,Z1014⟩⟩,⟨⟨(R u12 Z161 12),Z1220,Z2444,Z3617⟩,⟨(R (R Z488 u73 73) u76 76),Z1581,(R u56 (R u50 Z2764 50) 56),Z3825⟩,⟨(R u65 Z845 65),Z1905,(R u57 Z3117 57),(R u65 Z845 65)⟩,⟨Z1051,Z2276,Z3372,Z1051⟩⟩,⟨⟨Z285,(R u121 (R u91 Z1276 91) 121),(R u57 (R u50 Z2490 50) 57),Z3656⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z1631 u28 28) u64 64),Z2806,Z3874⟩,⟨(R u50 Z880 50),(R u101 Z1940 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u50 Z880 50)⟩,⟨Z1115,Z2332,Z3439,Z1115⟩⟩,⟨⟨(R u7 Z343 7),(R u91 (R u75 Z1375 75) 91),Z2611,Z3710⟩,⟨(R u7 Z707 7),(R u50 Z1729 50),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3984⟩,⟨(R (R Z938 u3 3) u27 27),Z2064,(R Z3235 u64 64),(R (R Z938 u3 3) u27 27)⟩,⟨(R u7 Z1146 7),Z2353,Z3509,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1165 71),Z2361,Z3519⟩,⟨(R u71 Z365 71),(R u91 Z1425 91),Z2620,Z3742⟩,⟨(R u7 Z725 7),Z1753,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3998⟩,⟨(R u91 Z952 91),(R u121 Z2096 121),(R Z3259 u123 123),(R u91 Z952 91)⟩⟩,⟨⟨(R u65 Z66 65),(R u56 Z1197 56),Z2386,Z3591⟩,⟨(R u12 Z453 12),Z1555,(R u101 Z2736 101),Z3782⟩,⟨Z800,Z1845,(R u121 Z2943 121),Z4078⟩,⟨Z1021,(R u107 (R u75 Z2200 75) 107),Z3323,Z1021⟩⟩,⟨⟨Z186,(R Z1233 u120 120),(R (R Z2461 u44 44) u64 64),Z3635⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R u91 Z1590 91),(R u56 Z2769 56),Z3830⟩,⟨Z864,(R u37 Z1910 37),(R u121 Z3137 121),Z864⟩,⟨(R Z1075 u69 69),Z2299,Z3384,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1312 u28 28) u58 58),(R u121 Z2525 121),Z3666⟩,⟨(R Z673 u30 30),(R Z1653 u94 94),Z2821,Z3879⟩,⟨Z891,(R u56 Z2023 56),(R Z3205 u122 122),Z891⟩,⟨(R Z1126 u94 94),Z2340,Z3452,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1174 71),Z2367,Z3528⟩,⟨(R u71 Z369 71),(R Z1469 u30 30),(R Z2644 u123 123),Z3754⟩,⟨(R u12 Z765 12),(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u57 Z2922 57),Z4025⟩,⟨Z970,Z2135,Z3293,Z970⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1201 56),(R (R Z2408 u39 39) u43 43),Z3610⟩,⟨Z457,Z1563,Z2748,Z3787⟩,⟨(R u1 Z814 1),Z1866,(R (R (R Z3024 u27 27) u43 43) u60 60),Z4139⟩,⟨Z1025,(R u107 (R u75 Z2211 75) 107),Z3333,Z1025⟩⟩,⟨⟨Z259,(R u57 Z1245 57),Z2482,Z3644⟩,⟨Z599,(R Z1603 u79 79),Z2773,Z3854⟩,⟨Z869,(R u37 Z1914 37),(R u121 Z3144 121),Z869⟩,⟨Z1099,(R u101 Z2316 101),Z3390,Z1099⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1336 u94 94) u122 122),(R u50 Z2560 50),Z3690⟩,⟨Z683,Z1657,Z2847,Z3883⟩,⟨Z902,(R u56 Z2030 56),(R (R Z3210 u94 94) u122 122),Z902⟩,⟨(R u7 Z1132 7),Z2344,Z3477,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1184,Z2371,Z3547⟩,⟨Z440,Z1489,(R (R (R Z2694 u114 114) u120 120) u124 124),Z3759⟩,⟨Z773,Z1818,(R u57 Z2926 57),Z4033⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2142 u58 58),(R (R Z3311 u120 120) u124 124),(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z156 12),Z1210,(R u107 Z2420 107),Z3614⟩,⟨Z485,(R Z1578 u27 27),(R u50 Z2758 50),Z3803⟩,⟨Z833,(R u101 Z1892 101),(R u57 Z3111 57),(R (R Z4165 u60 60) u124 124)⟩,⟨(R Z1046 u5 5),(R u107 Z2251 107),Z3339,(R Z1046 u5 5)⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1268 121),Z2486,Z3652⟩,⟨Z612,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2801 u114 114) u120 120),Z3866⟩,⟨(R u50 Z877 50),(R u101 Z1937 101),Z3158,(R u50 Z877 50)⟩,⟨Z1106,Z2325,Z3434,Z1106⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1340 u94 94) u122 122),(R (R u50 Z2566 50) u58 58),Z3706⟩,⟨(R Z702 u94 94),(R u50 Z1726 50),(R (R Z2856 u103 103) u120 120),(R (R Z3977 u60 60) u124 124)⟩,⟨(R Z916 u114 114),Z2050,(R Z3232 u64 64),(R Z916 u114 114)⟩,⟨(R u7 Z1141 7),Z2348,Z3505,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1193,Z2375,Z3568⟩,⟨Z446,(R Z1497 u94 94),(R u37 Z2716 37),Z3775⟩,⟨(R u12 Z777 12),(R Z1840 u44 44),(R u121 Z2939 121),Z4070⟩,⟨Z1017,(R Z2166 u122 122),Z3318,Z1017⟩⟩,⟨⟨(R Z164 u3 3),Z1222,Z2450,Z3618⟩,⟨(R (R Z490 u73 73) u76 76),Z1583,(R u56 (R u50 Z2765 50) 56),Z3826⟩,⟨(R u65 Z847 65),(R u37 Z1906 37),(R u57 Z3118 57),(R u65 Z847 65)⟩,⟨Z1054,(R u37 Z2278 37),Z3373,Z1054⟩⟩,⟨⟨Z287,(R u121 Z1279 121),(R u57 (R u50 Z2493 50) 57),Z3658⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2807 56),Z3875⟩,⟨Z881,(R u101 Z1941 101),(R (R Z3183 u30 30) u58 58),Z881⟩,⟨Z1121,Z2333,Z3443,Z1121⟩⟩,⟨⟨(R u7 Z344 7),(R u91 (R u75 Z1384 75) 91),Z2614,Z3713⟩,⟨(R u7 Z713 7),(R u50 Z1732 50),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3990⟩,⟨(R (R Z943 u3 3) u27 27),(R u57 Z2070 57),(R Z3236 u64 64),(R (R Z943 u3 3) u27 27)⟩,⟨(R u7 Z1148 7),Z2354,Z3510,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u71 Z1167 71),Z2362,Z3521⟩,⟨(R u71 Z366 71),Z1431,Z2621,Z3745⟩,⟨Z758,Z1756,(R u57 Z2919 57),Z4001⟩,⟨(R u91 Z958 91),(R u121 (R u107 Z2102 107) 121),(R Z3260 u123 123),(R u91 Z958 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1198 56),Z2392,Z3593⟩,⟨(R u12 Z454 12),Z1556,(R u101 Z2740 101),Z3783⟩,⟨Z804,Z1847,(R u121 Z2944 121),(R (R Z4111 u60 60) u124 124)⟩,⟨Z1022,(R u107 (R u75 Z2203 75) 107),Z3324,Z1022⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1235,Z2473,Z3639⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R u91 Z1592 91),(R u50 Z2770 50),Z3832⟩,⟨Z865,(R u37 Z1911 37),(R u121 Z3138 121),Z865⟩,⟨Z1076,(R u101 Z2304 101),Z3385,Z1076⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1313 u30 30) u58 58),(R u121 Z2529 121),Z3668⟩,⟨(R Z675 u30 30),(R Z1654 u94 94),Z2824,Z3880⟩,⟨Z892,(R u56 Z2025 56),(R (R Z3206 u94 94) u122 122),Z892⟩,⟨(R Z1127 u94 94),Z2341,Z3454,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1175 71),Z2368,Z3530⟩,⟨Z386,(R Z1470 u30 30),(R Z2645 u123 123),Z3755⟩,⟨Z768,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u57 Z2923 57),Z4027⟩,⟨Z971,(R (R Z2138 u44 44) u58 58),Z3294,Z971⟩⟩,⟨⟨Z87,(R u56 Z1202 56),(R u107 Z2409 107),Z3611⟩,⟨Z459,Z1568,Z2753,Z3789⟩,⟨(R u1 Z817 1),Z1868,Z3105,(R (R Z4150 u60 60) u124 124)⟩,⟨Z1028,(R u107 (R u75 Z2214 75) 107),Z3335,Z1028⟩⟩,⟨⟨Z261,(R u57 Z1253 57),Z2483,Z3645⟩,⟨Z602,Z1606,Z2788,Z3855⟩,⟨(R u50 Z873 50),(R u101 Z1932 101),(R u121 Z3149 121),(R u50 Z873 50)⟩,⟨(R Z1100 u30 30),(R u101 Z2317 101),Z3408,(R Z1100 u30 30)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R Z1337 u94 94) u122 122),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3691⟩,⟨Z685,(R Z1658 u94 94),Z2850,Z3885⟩,⟨Z904,(R u56 Z2031 56),Z3211,Z904⟩,⟨(R u7 Z1135 7),Z2345,Z3498,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1187,Z2372,Z3563⟩,⟨(R u12 Z441 12),(R Z1494 u94 94),(R (R (R Z2699 u114 114) u120 120) u124 124),Z3760⟩,⟨Z774,Z1825,(R u57 Z2927 57),Z4058⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),(R (R Z3315 u120 120) u124 124),(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u12 Z158 12),Z1213,(R (R Z2432 u79 79) u103 103),Z3615⟩,⟨Z486,(R Z1579 u27 27),(R u50 Z2760 50),Z3820⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),(R u57 Z3112 57),(R (R Z4166 u60 60) u124 124)⟩,⟨(R Z1049 u5 5),(R u107 Z2254 107),Z3341,(R Z1049 u5 5)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1270 121),Z2487,Z3653⟩,⟨(R Z621 u5 5),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2802 u114 114) u120 120),Z3868⟩,⟨Z878,(R u101 Z1938 101),(R (R Z3179 u58 58) u64 64),Z878⟩,⟨Z1109,Z2329,Z3436,Z1109⟩⟩,⟨⟨(R u7 Z338 7),(R u91 Z1372 91),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3707⟩,⟨(R Z703 u94 94),Z1727,(R u56 Z2869 56),Z3979⟩,⟨Z917,Z2052,(R Z3233 u64 64),Z917⟩,⟨(R u7 Z1143 7),Z2349,Z3506,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1194,Z2377,Z3569⟩,⟨Z450,(R Z1498 u94 94),Z2722,Z3776⟩,⟨Z778,(R (R Z1842 u44 44) u52 52),(R u121 Z2940 121),Z4072⟩,⟨Z1018,(R Z2167 u122 122),Z3319,Z1018⟩⟩,⟨⟨Z179,Z1225,(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨(R u12 Z557 12),(R u91 Z1584 91),(R u56 (R u50 Z2766 50) 56),Z3827⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),(R u57 Z3123 57),(R u65 Z849 65)⟩,⟨Z1056,(R u37 Z2281 37),Z3375,Z1056⟩⟩,⟨⟨Z288,Z1288,(R u57 (R u50 Z2497 50) 57),Z3661⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1639,(R u56 Z2808 56),Z3876⟩,⟨(R u50 Z882 50),Z1957,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u50 Z882 50)⟩,⟨(R Z1123 u94 94),Z2335,Z3445,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z361 71),(R (R u91 Z1389 91) u123 123),(R Z2615 u52 52),Z3715⟩,⟨(R u7 Z714 7),(R Z1734 u33 33),(R u56 (R Z2882 u52 52) 56),Z3994⟩,⟨(R u91 Z945 91),(R u57 Z2074 57),Z3239,(R u91 Z945 91)⟩,⟨(R u7 Z1149 7),Z2356,Z3512,(R u7 Z1149 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296178 ok2296178)
