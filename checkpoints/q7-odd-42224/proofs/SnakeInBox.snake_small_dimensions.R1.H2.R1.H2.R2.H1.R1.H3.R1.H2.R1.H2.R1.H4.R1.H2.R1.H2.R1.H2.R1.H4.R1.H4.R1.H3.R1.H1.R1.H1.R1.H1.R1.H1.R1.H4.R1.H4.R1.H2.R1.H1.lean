import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (lf 123708011454623) (lf 4228341791) (lf 1925227)) (node (node (lf 1187975) (lf 98966247473176) (lf 1187975) (lf 1187975)) (lf 3691323431) (lf 1679437) (lf 140754200477912)) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (lf 8707655931444491223180) (lf 188022797303830) (lf 3227913)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 12148170917) (lf 6510338139) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (lf 11208532131) (lf 1441187619047604256) (lf 7315693613)) (node (node (lf 3288604689) (lf 100066027552796) (lf 3288604689) (lf 3288604689)) (lf 10920688686960707141640) (lf 15906611405) (lf 16846250171)) (node (node (lf 7822230220957885309060) (lf 13087752250) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3288719405) (lf 136904298930329) (lf 3424537)) (node (lf 10478164982626875817996) (lf 1107989974220161174) (lf 12986944728738600517664) (lf 3195211))) (node (node (node (lf 188423) (lf 10470088732) (lf 188423) (lf 188423)) (lf 29140078338053) (lf 1613893) (lf 16040935630)) (node (node (lf 1812127763) (lf 105564391079976) (lf 1812127763) (lf 1812127763)) (lf 1044931881915941000) (lf 6510223377) (lf 16980484317)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 68725987057755) (lf 3227943)) (node (lf 6375596055) (lf 12550774941) (lf 6778806307) (lf 3473751))) (node (node (node (lf 92918464454789) (lf 1695751) (lf 92918464454789) (lf 92918464454789)) (lf 125906229469349) (lf 180325813190664) (lf 2023651)) (node (node (lf 46732801122323) (lf 11543371820) (lf 46732801122323) (lf 46732801122323)) (lf 1053937981860438178) (lf 12544200349672429731860) (lf 3252619)) (node (node (lf 119307280507017) (lf 15033172047) (lf 119307280507017) (lf 119307280507017)) (lf 12282405043) (lf 123709890978005) (lf 3178801)) (node (lf 35736342732825) (lf 1135009372759752860) (lf 130307766132901) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 106115691405495) (lf 15906726059)) (node (node (lf 1302663) (lf 10201096216) (lf 1302663) (lf 1302663)) (lf 96218610196643) (lf 6241755205) (lf 1024123)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 729173) (lf 3244303)) (node (lf 981886983952629915) (lf 1396149973036711974) (lf 6376087583) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (lf 1351717) (lf 12953575585) (lf 68726792429645)) (node (node (lf 9731940489) (lf 13087506460) (lf 9731940489) (lf 9731940489)) (lf 97318121824421) (lf 663631) (lf 1711436586065690716)) (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 1794139) (lf 3195163)) (node (lf 10805813397) (lf 1531963) (lf 141302345474265) (lf 3342667))) (node (node (node (lf 1368199) (lf 11543830572) (lf 1368199) (lf 1368199)) (lf 88253503491431971867082756) (lf 5704818693) (lf 24696946736)) (node (node (lf 10403094675) (lf 13892911144) (lf 10403094675) (lf 10403094675)) (lf 58827831877675) (lf 6107603027) (lf 210014908956734)) (node (node (lf 18143619751945) (lf 14227767363) (lf 18143619751945) (lf 18143619751945)) (lf 797232803100295312) (lf 68725718605853) (lf 3457321)) (node (lf 12819112095) (lf 12953493661) (lf 15369789603) (lf 3277149))) (node (node (node (lf 756683911430455428) (lf 14228185172) (lf 756683911430455428) (lf 756683911430455428)) (lf 125905692565637) (lf 876635) (lf 2056403)) (node (node (lf 29138736029701) (lf 125355869110316) (lf 29138736029701) (lf 29138736029701)) (lf 1417261) (lf 121510330785989) (lf 3326211)) (node (node (lf 972865490711134356) (lf 2031695) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550856883) (lf 123709890928845) (lf 3473717)) (node (lf 53330676293661) (lf 35738356244527) (lf 1062977070778040484) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (lf 123708011454609) (lf 105015911309471) (lf 1941613)) (node (node (lf 1695919) (lf 116558433779736) (lf 1695919) (lf 1695919)) (lf 783718705347707014) (lf 6241755149) (lf 1007723)) (node (node (lf 99516339626117) (lf 13893025846) (lf 99516339626117) (lf 99516339626117)) (lf 11745452199) (lf 729113) (lf 3490065)) (node (lf 51129505521691) (lf 11437260579116744491030) (lf 122610177917086) (lf 3522881))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (lf 55528357404707) (lf 17248559265) (lf 130307900350637)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (lf 128104984289447) (lf 1958095) (lf 1711436586065690716)) (node (node (lf 84022336846697872777953286) (lf 12885450816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4362477613) (lf 6376087579) (lf 3490077)) (node (lf 2214846491) (lf 9224227823600260169882) (lf 8302034753247350751392) (lf 3391829))) (node (node (node (lf 1677795333) (lf 12214919222) (lf 1677795333) (lf 1677795333)) (lf 125905424130211) (lf 125907840311429) (lf 1007715)) (node (node (lf 14161207443) (lf 16644374568) (lf 14161207443) (lf 14161207443)) (lf 10994736881380318601250) (lf 14698586323) (lf 141304224751809)) (node (node (lf 10330573011789929414664) (lf 15301640259) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959857203) (lf 68725987057741) (lf 3244331)) (node (lf 14966841503) (lf 16980123805) (lf 1603340847750594596) (lf 3440993))) (node (node (node (lf 9887797112474236461060) (lf 15301927012) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8412526037914533249156) (lf 1794253) (lf 1728691)) (node (node (lf 46731190509573) (lf 102266661453876) (lf 46731190509573) (lf 46731190509573)) (lf 11068262641749675245580) (lf 990910679573217476) (lf 3449251)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 139103322218653) (lf 3408183)) (node (lf 53330676293649) (lf 35738356211743) (lf 2932834) (lf 3539303)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 35738356162593) (lf 68726792478821)) (node (node (lf 3288473613) (lf 138548666662936) (lf 3288473613) (lf 3288473613)) (lf 22542605918217) (lf 15906513101) (lf 8255135803)) (node (node (lf 6641530511650192507012) (lf 16644489270) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 6510288921) (lf 3227927)) (node (lf 51129505521677) (lf 135802505322663) (lf 53332689952801) (lf 3424585))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 811075) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 94569274638376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1044931881915957412) (lf 5436448785) (lf 16980599021)) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (lf 3288670225) (lf 16846151899) (lf 3178789)) (node (lf 2080595991) (lf 16980123835) (lf 9445746396616225063072) (lf 3539285))) (node (node (node (lf 2751602697) (lf 12886007872) (lf 2751602697) (lf 2751602697)) (lf 99517413531813) (lf 5973352517) (lf 811059)) (node (node (lf 29138736029715) (lf 102266124582956) (lf 29138736029715) (lf 29138736029715)) (lf 129205167038635) (lf 1744981) (lf 141304157438144)) (node (node (lf 84122774184073) (lf 16912449603) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 51132995575837) (lf 3391789)) (node (lf 35736342749209) (lf 16979959965) (lf 128108474425541) (lf 3539297))) (node (node (node (lf 253969) (lf 16912539772) (lf 253969) (lf 253969)) (lf 30239321546787) (lf 1794243) (lf 136905775456473)) (node (node (lf 86321931657363) (lf 12080242740) (lf 86321931657363) (lf 86321931657363)) (lf 11879686315) (lf 990910679573102740) (lf 3514795)) (node (node (lf 50031738707987) (lf 125359358771296) (lf 50031738707987) (lf 50031738707987)) (lf 169328347856916) (lf 9298167940976811278492) (lf 3522871)) (node (lf 87046201075363972919787536) (lf 34638576148527) (lf 136904835899561) (lf 3457387))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (lf 88521223381137) (lf 4228309039) (lf 7315742763)) (node (node (lf 1302673) (lf 100065759117336) (lf 1302673) (lf 1302673)) (lf 3691307043) (lf 5436448837) (lf 136905708339416)) (node (node (lf 117110136283283) (lf 16644472884) (lf 117110136283283) (lf 117110136283283)) (lf 1433647) (lf 188022797254678) (lf 3178765)) (node (node (lf 102815008792731) (lf 16913465468) (lf 102815008792731) (lf 102815008792731)) (lf 12148056213) (lf 794719) (lf 3277119))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (lf 11476983971) (lf 1441187619047604256) (lf 8389501005)) (node (node (lf 5436088337) (lf 102265050841116) (lf 5436088337) (lf 5436088337)) (lf 1333088032240467976) (lf 15906480269) (lf 16846119099)) (node (node (lf 1237015) (lf 12482895930) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 123159866671256) (lf 3473689)) (node (lf 10478164980977407000588) (lf 1107986125593821334) (lf 12986944728738600452128) (lf 3244363))) (node (node (node (lf 319495) (lf 11274616839) (lf 319495) (lf 319495)) (lf 55528894341157) (lf 5704884293) (lf 16040706222)) (node (node (lf 5570256915) (lf 11274838056) (lf 5570256915) (lf 5570256915)) (lf 1400875) (lf 114912791199888) (lf 1153060609606910172)) (node (node (lf 18143619768341) (lf 647235) (lf 18143619768341) (lf 18143619768341)) (lf 97318390276241) (lf 53332555816989) (lf 3375401)) (node (lf 6375858207) (lf 16980074669) (lf 876643) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 1105999) (lf 92919001325701) (lf 92919001325701)) (lf 125905424130181) (lf 1477229061658411016) (lf 2023635)) (node (node (lf 15944596496389) (lf 13892943916) (lf 15944596496389) (lf 15944596496389)) (lf 1053944579064430763) (lf 12544182333624451366932) (lf 3260675)) (node (node (lf 119307280490633) (lf 15034081376) (lf 119307280490633) (lf 119307280490633)) (lf 12550840499) (lf 139103322218715) (lf 3375413)) (node (lf 53328528777241) (lf 1135012671294636188) (lf 128108474179749) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 106115691372719) (lf 16040943787)) (node (node (lf 1433735) (lf 13087473688) (lf 1433735) (lf 1433735)) (lf 100616656707747) (lf 7315497029) (lf 8389615723)) (node (node (lf 99516071190661) (lf 12214362166) (lf 99516071190661) (lf 99516071190661)) (lf 4228243495) (lf 5973385241) (lf 3260687)) (node (lf 981886983952621714) (lf 1396149973036711958) (lf 778271) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (lf 24741763391523) (lf 17248559295) (lf 68726792429613)) (node (node (lf 10805715085) (lf 10469629980) (lf 10805715085) (lf 10805715085)) (lf 92919941079177) (lf 778319) (lf 208915598884972)) (node (node (lf 2080579607) (lf 125356808634426) (lf 2080579607) (lf 2080579607)) (lf 26941055115281) (lf 6376104027) (lf 3244315)) (node (lf 14832345237) (lf 11585104751532957909034) (lf 123709890961569) (lf 3440973))) (node (node (node (lf 1122313) (lf 12080021511) (lf 1122313) (lf 1122313)) (lf 88255274378863047984037892) (lf 6778560517) (lf 202317387923504)) (node (node (lf 12013707411) (lf 116559507521576) (lf 12013707411) (lf 12013707411)) (lf 58827831861283) (lf 5704933395) (lf 25636356158)) (node (node (lf 48930482233365) (lf 14228676692) (lf 48930482233365) (lf 48930482233365)) (lf 864788446912544912) (lf 53332555767885) (lf 3506473)) (node (lf 10671579287) (lf 16980123829) (lf 15772442787) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 15033171975) (lf 24740957921293) (lf 24740957921293)) (lf 125906229436549) (lf 12175328519692063703106) (lf 2056371)) (node (node (lf 46730922074117) (lf 16644407340) (lf 46730922074117) (lf 46730922074117)) (lf 26941055131685) (lf 117112149942421) (lf 3350935)) (node (node (lf 972861642219094152) (lf 2031823) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282388643) (lf 139103322218709) (lf 3506485)) (node (lf 35736342700049) (lf 35738356244511) (lf 1044961022799544484) (lf 3424615)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 7084274890716363292816) (lf 864796144299262110) (lf 7315742821)) (node (node (lf 927837191354318982) (lf 123155503644696) (lf 927837191354318982) (lf 927837191354318982)) (lf 819750800901554310) (lf 100344827939109294114897932) (lf 1007707)) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (lf 12819226795) (lf 6510288981) (lf 3522835)) (node (lf 51129237069845) (lf 105015642841255) (lf 1843297) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (lf 55528894275619) (lf 1153027620231053472) (lf 139104127639725)) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (lf 128104447402121) (lf 1712209) (lf 208915598770268)) (node (node (lf 87421443301523) (lf 13087801408) (lf 87421443301523) (lf 87421443301523)) (lf 3288702993) (lf 104576584825608357357961242) (lf 3522845)) (node (lf 2214846487) (lf 12953542837) (lf 9445746397716005191840) (lf 3424597))) (node (node (node (lf 2751537157) (lf 12482723847) (lf 2751537157) (lf 2751537157)) (lf 99517413499043) (lf 125908377182341) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218878664867) (lf 14295916691) (lf 141304224555201)) (node (node (lf 10330573015638421454856) (lf 15302418532) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3557187619) (lf 53332555702301) (lf 3309867)) (node (lf 1318945) (lf 12148121757) (lf 1603336999258325028) (lf 3473761))) (node (node (node (lf 774704907479523460) (lf 2031623) (lf 774704907479523460) (lf 774704907479523460)) (lf 8412526040113556504708) (lf 1925325) (lf 1126035161941164210)) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (lf 11068532859376786292772) (lf 990910679573217428) (lf 3457285)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 139103053717709) (lf 3424567)) (node (lf 87045020344130017658339344) (lf 4362592311) (lf 24025776166) (lf 3359083)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 2617548835) (lf 1441187619047604256) (lf 68726792478765)) (node (node (lf 2214731785) (lf 92369446043676) (lf 2214731785) (lf 2214731785)) (lf 26940786663433) (lf 14832738501) (lf 16980599019)) (node (node (lf 7822122132367603810436) (lf 138550679928886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715651750) (lf 136904298930389) (lf 3326231)) (node (lf 51129237020685) (lf 135802505322647) (lf 53332555735073) (lf 3457353))) (node (node (node (lf 13221666949) (lf 10200743943) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 1614019) (lf 1135037413930598604)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 8560081976655523119240) (lf 794705) (lf 16980599005)) (node (node (lf 711652314142883974) (lf 123158187999296) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362477585) (lf 9224371956933029675162) (lf 3309861)) (node (lf 4228112411) (lf 12550840493) (lf 1859683) (lf 3359063))) (node (node (node (lf 2751668233) (lf 1105987) (lf 2751668233) (lf 2751668233)) (lf 95119098552453) (lf 5436383241) (lf 679987)) (node (node (lf 46730922074131) (lf 105564659515436) (lf 46730922074131) (lf 46730922074131)) (lf 102816082649251) (lf 51133264076821) (lf 3162371)) (node (node (lf 119307280507029) (lf 16913031292) (lf 119307280507029) (lf 119307280507029)) (lf 3691405331) (lf 68725718556701) (lf 3440941)) (node (lf 53328528793625) (lf 864793395117523100) (lf 130307497681061) (lf 3375461))) (node (node (node (lf 647185) (lf 85772107743256) (lf 647185) (lf 647185)) (lf 2751782947) (lf 1925315) (lf 141303956185305)) (node (node (lf 99516071190675) (lf 13893009460) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 188022797303890) (lf 3522821)) (node (node (lf 10404224882845128286226) (lf 16644833376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387137825643986964) (lf 9298154428528259072156) (lf 3359035)) (node (lf 88521357631641) (lf 34638576148511) (lf 16644907236) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 4228309023) (lf 13355992207901063921706)) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 3691372583) (lf 6241787981) (lf 140754200363224)) (node (node (lf 86321931657349) (lf 138550545711156) (lf 86321931657349) (lf 86321931657349)) (lf 3288719399) (lf 1777753) (lf 3162383)) (node (lf 102815008776339) (lf 99517749035156) (lf 6510338079) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 15235080355) (lf 175926222913568) (lf 8389500973)) (node (node (lf 5436219409) (lf 105563585773596) (lf 5436219409) (lf 5436219409)) (lf 1333091880732508168) (lf 8707854109071898083468) (lf 1135045110511911098)) (node (node (lf 30238247673875) (lf 13893058618) (lf 30238247673875) (lf 30238247673875)) (lf 3288719401) (lf 136354006204568) (lf 3490073)) (node (lf 10478164982626875768844) (lf 1107989974220062870) (lf 12986944728738332016672) (lf 3260747))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 55528357404677) (lf 6778626117) (lf 7315529777)) (node (node (lf 82814444134824463330082835) (lf 13087604776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32438747504683) (lf 1728595) (lf 25636585566)) (node (node (lf 13745439023113) (lf 1695811) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766673) (lf 68725718605909) (lf 3408169)) (node (lf 10805829787) (lf 16980074653) (lf 811043) (lf 3539287))) (node (node (node (lf 92919001391241) (lf 1695879) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499013) (lf 745549) (lf 2023603)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (lf 1053944578930204834) (lf 12544200348022960848916) (lf 3285391)) (node (node (lf 720660063086346376) (lf 15301640271) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 139103053766869) (lf 3391797)) (node (lf 35736342732817) (lf 1564735) (lf 130307497435301) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 106115691372703) (lf 16846250155)) (node (node (lf 1433759) (lf 10201194520) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 5167947789) (lf 8389615707)) (node (node (lf 117108257235077) (lf 13087719478) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 794713) (lf 3293455)) (node (lf 1286173) (lf 1396146124410372118) (lf 123710025195679) (lf 3473729))) (node (node (node (lf 78582687194285503361908741) (lf 3359103) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29139809902627) (lf 141300197744817) (lf 68726792233005)) (node (node (lf 10805715081) (lf 13892812828) (lf 10805715081) (lf 10805715081)) (lf 128104447402149) (lf 1712335) (lf 208915598884956)) (node (node (lf 3691192343) (lf 16644522042) (lf 3691192343) (lf 3691192343)) (lf 3288703017) (lf 6241869851) (lf 3277083)) (node (lf 8117288054694580748428) (lf 11585104751532957909018) (lf 141302345474209) (lf 3490125))) (node (node (node (lf 1140924421) (lf 12080701492) (lf 1140924421) (lf 1140924421)) (lf 95119098552483) (lf 55531042086981) (lf 24696717360)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (lf 10994520702001000833058) (lf 745555) (lf 210014908956734)) (node (node (lf 84628054144109948558278664) (lf 15033172035) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1466419) (lf 68725987057749) (lf 3522857)) (node (lf 12819095703) (lf 12953428125) (lf 1876069) (lf 3375457))) (node (node (node (lf 24740957888517) (lf 15033491552) (lf 24740957888517) (lf 24740957888517)) (lf 6641602578041397330052) (lf 1695949) (lf 1859795)) (node (node (lf 46732801155093) (lf 138550008840236) (lf 46732801155093) (lf 46732801155093)) (lf 59926672416811) (lf 121510599237829) (lf 3391749)) (node (node (lf 972865490711134344) (lf 16912449615) (lf 972865490711134344) (lf 972865490711134344)) (lf 12282388627) (lf 123709890928797) (lf 3522869)) (node (lf 53328528744465) (lf 4362592315) (lf 1062975421309026468) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 8264866511433774596240) (lf 860289795624386718) (lf 8389501035)) (node (node (lf 1187857) (lf 125354526933016) (lf 1187857) (lf 1187857)) (lf 1384489) (lf 14027432133) (lf 1007675)) (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 53332287332377) (lf 3178773)) (node (lf 18143888187405) (lf 100617327796375) (lf 53332690051153) (lf 3375433))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 565315) (lf 139104127590605)) (node (node (lf 14027071633) (lf 16644276252) (lf 14027071633) (lf 14027071633)) (lf 128104447385737) (lf 663629) (lf 141304224768237)) (node (node (lf 100615582834835) (lf 12885549120) (lf 100615582834835) (lf 100615582834835)) (lf 35737416572945) (lf 16846135515) (lf 3178785)) (node (lf 4228128799) (lf 12953542829) (lf 9445746397716005126304) (lf 3473749))) (node (node (node (lf 22541666230281) (lf 12483354682) (lf 22541666230281) (lf 22541666230281)) (lf 125905692565667) (lf 954875284410613892) (lf 1007667)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (lf 102815948431523) (lf 14698569875) (lf 141303956119745)) (node (node (lf 10330573015638421438472) (lf 2031683) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3557187603) (lf 68725987057693) (lf 3326251)) (node (lf 35736342749213) (lf 16980025517) (lf 1603340847750348836) (lf 3490145))) (node (node (node (lf 918820095555379332) (lf 2031751) (lf 918820095555379332) (lf 918820095555379332)) (lf 8412526040113757855876) (lf 1794255) (lf 16712130743)) (node (node (lf 46732801122309) (lf 12080144436) (lf 46732801122309) (lf 46732801122309)) (lf 11068532859376786292748) (lf 972894631594852500) (lf 3482023)) (node (node (lf 32437539397651) (lf 16644735060) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 121510330736797) (lf 3473719)) (node (lf 87046200935750735069642768) (lf 4362592303) (lf 24025776166) (lf 3391851)))) (node (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (lf 2885984291) (lf 175926223028272) (lf 8389501029)) (node (node (lf 3288473609) (lf 94568469331996) (lf 3288473609) (lf 3288473609)) (lf 10920688686960707141640) (lf 15906480325) (lf 16980599003)) (node (node (lf 7822230220957885309074) (lf 105565599039546) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1450033) (lf 123709622493337) (lf 3375385)) (node (lf 10477894764999764770828) (lf 855784546461073558) (lf 12986944728738600517712) (lf 3490121))) (node (node (node (lf 13221798021) (lf 10201653272) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 1728707) (lf 1067481769849749676)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 1044928033423917192) (lf 6510223377) (lf 17249050861)) (node (node (lf 819742003801809030) (lf 125357211287616) (lf 819742003801809030) (lf 819742003801809030)) (lf 91880723694654925561987088) (lf 1810525) (lf 3326245)) (node (lf 6375596059) (lf 12550840477) (lf 827491) (lf 3408215))) (node (node (node (lf 79790579942186610048679940) (lf 1597575) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125905692598437) (lf 180325813190724) (lf 1666398938913718322)) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (lf 129204361715875) (lf 51132995510293) (lf 3195139)) (node (node (lf 88520954929289) (lf 14227767375) (lf 88520954929289) (lf 88520954929289)) (lf 3959840803) (lf 68725718491165) (lf 3457325)) (node (lf 53330676293663) (lf 1135012671697354924) (lf 125909316706469) (lf 3391845))) (node (node (node (lf 647199) (lf 92369177608216) (lf 647199) (lf 647199)) (lf 30239724216359) (lf 1925339) (lf 1153058410315186392)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 11611185293) (lf 1540282755513466902) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 1826911) (lf 3391803)) (node (lf 106113677910169) (lf 4228341815) (lf 15638233256) (lf 3375473))))) (node (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 96111964126363120197550110) (lf 16846266603)) (node (node (lf 1695889) (lf 105563317338136) (lf 1695889) (lf 1695889)) (lf 88858040197222780681601030) (lf 7315529805) (lf 2056315)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 4228259887) (lf 6510288981) (lf 3211535)) (node (lf 981871590655615122) (lf 1499191) (lf 778331) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 8338730055520019054755) (lf 12953575601) (lf 7315497005)) (node (node (lf 82209907429036952849055752) (lf 10469531676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1333091880732491784) (lf 1695823) (lf 2072701)) (node (node (lf 1677910035) (lf 116560715481146) (lf 1677910035) (lf 1677910035)) (lf 4362477615) (lf 136354476007576) (lf 3522841)) (node (lf 10805813403) (lf 9076653868811560468630) (lf 12986944727638820388896) (lf 3293515))) (node (node (node (lf 1237127) (lf 11543085063) (lf 1237127) (lf 1237127)) (lf 55528894275589) (lf 6778691653) (lf 24696946768)) (node (node (lf 10134659219) (lf 11274936360) (lf 10134659219) (lf 10134659219)) (lf 32438613270563) (lf 696403) (lf 25636585534)) (node (node (lf 18143619768329) (lf 1695939) (lf 18143619768329) (lf 18143619768329)) (lf 106114751733905) (lf 51133398294557) (lf 3424553)) (node (lf 10805829783) (lf 12953493677) (lf 15772459235) (lf 3359067))) (node (node (node (lf 684626317392527492) (lf 14227767303) (lf 684626317392527492) (lf 684626317392527492)) (lf 125906229502117) (lf 876621) (lf 2056419)) (node (node (lf 46731190542357) (lf 123156845821996) (lf 46731190542357) (lf 46731190542357)) (lf 1053944579064422562) (lf 12544200349672429617172) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 15302516836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12148170899) (lf 121510733455517) (lf 3424565)) (node (lf 53328528777233) (lf 35738356244535) (lf 1062977070778040516) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 105015911309487) (lf 9224444023324234498218)) (node (node (lf 1695903) (lf 13892780056) (lf 1695903) (lf 1695903)) (lf 100617059360931) (lf 7315628109) (lf 8389615675)) (node (node (lf 117110136316053) (lf 12214460470) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 6510288921) (lf 3326223)) (node (lf 18143888236565) (lf 1396149973036613654) (lf 123160269275294) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (lf 29140078338083) (lf 17248559281) (lf 139104127639781)) (node (node (lf 11879456905) (lf 116558702215196) (lf 11879456905) (lf 11879456905)) (lf 97318121824393) (lf 1827023) (lf 1711436586065690716)) (node (node (lf 3691175955) (lf 138550948364346) (lf 3691175955) (lf 3691175955)) (lf 35737416605713) (lf 6376087635) (lf 3326235)) (node (lf 1302559) (lf 12819325099) (lf 9445746397716005191888) (lf 3375445))) (node (node (node (lf 22541666164741) (lf 12214255623) (lf 22541666164741) (lf 22541666164741)) (lf 99517145063587) (lf 125908377247941) (lf 202317387923504)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 10994736874783114616866) (lf 679955) (lf 141304224751841)) (node (node (lf 10330573015638421454868) (lf 15033983072) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691421747) (lf 53332555767837) (lf 3195179)) (node (lf 14966579351) (lf 16980123821) (lf 1603340847750594628) (lf 3408225))) (node (node (node (lf 42334217805837) (lf 15301640199) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113757855906) (lf 1679555) (lf 1859763)) (node (node (lf 29139004465157) (lf 100067638165556) (lf 29139004465157) (lf 29139004465157)) (lf 59926672416805) (lf 119311307415701) (lf 3416479)) (node (node (lf 972865490711117960) (lf 16913129596) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550824099) (lf 139103322218701) (lf 3359031)) (node (lf 53330676293657) (lf 35738356211759) (lf 1062977070777794724) (lf 3506535)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 8265006124671624773776) (lf 1581121) (lf 7315742765)) (node (node (lf 1140957193) (lf 16644243480) (lf 1140957193) (lf 1140957193)) (lf 26940786663461) (lf 14832771277) (lf 8255266875)) (node (node (lf 117110136283269) (lf 125356540198966) (lf 117110136283269) (lf 117110136283269)) (lf 16040452263) (lf 5973385241) (lf 3211543)) (node (lf 51129505521685) (lf 105015642742935) (lf 53332690051105) (lf 3408201))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (lf 24741763391493) (lf 680003) (lf 139104127590573)) (node (node (lf 14027202705) (lf 138548935098396) (lf 14027202705) (lf 14027202705)) (lf 792726454291169416) (lf 6510223437) (lf 17249050875)) (node (node (lf 100615985504407) (lf 13893107776) (lf 100615985504407) (lf 100615985504407)) (lf 4362477609) (lf 14967070931) (lf 3277089)) (node (lf 6375612447) (lf 12953542813) (lf 9445746397715736690848) (lf 3490133))) (node (node (node (lf 1677860873) (lf 12885426183) (lf 1677860873) (lf 1677860873)) (lf 125906229436579) (lf 1026932878448541828) (lf 811091)) (node (node (lf 15944596496403) (lf 100067101294636) (lf 15944596496403) (lf 15944596496403)) (lf 129204227498147) (lf 981901281160872082) (lf 141304157634752)) (node (node (lf 88520954929301) (lf 2031811) (lf 88520954929301) (lf 88520954929301)) (lf 3959873587) (lf 68725718556749) (lf 3375405)) (node (lf 53328528793629) (lf 16980025501) (lf 130307766132963) (lf 3514795))) (node (node (node (lf 918828891648401540) (lf 16912449543) (lf 918828891648401540) (lf 918828891648401540)) (lf 1368103) (lf 1925327) (lf 141303956300009)) (node (node (lf 83418980732527781374738436) (lf 13087703092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532859376786243596) (lf 990909030104334484) (lf 3490053)) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (lf 169328347856932) (lf 139103053717661) (lf 3506487)) (node (lf 87046201075363972919820304) (lf 4362592287) (lf 2932774) (lf 3441003)))) (node (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (lf 2886000675) (lf 175926223028256) (lf 7315693645)) (node (node (lf 5435957257) (lf 98966515908636) (lf 5435957257) (lf 5435957257)) (lf 1333091880732508196) (lf 13758931085) (lf 16980598971)) (node (node (lf 7822230220957683957892) (lf 12482797626) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622125) (lf 136903762026649) (lf 3408153)) (node (lf 10478164982626875818004) (lf 1107989974220161190) (lf 106389051217826615441096736) (lf 3539273))) (node (node (node (lf 73735) (lf 10469212167) (lf 73735) (lf 73735)) (lf 55528088969221) (lf 1859779) (lf 1135037413930401964)) (node (node (lf 3422724115) (lf 102265856147496) (lf 3422724115) (lf 3422724115)) (lf 1044931881915957384) (lf 663569) (lf 17249050845)) (node (node (lf 819742003734659206) (lf 16644571200) (lf 819742003734659206) (lf 819742003734659206)) (lf 106114751783081) (lf 53332555817045) (lf 3211559)) (node (lf 4228112407) (lf 16980074677) (lf 7181475939) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 647175) (lf 84122371432581) (lf 84122371432581)) (lf 99517145063557) (lf 180325813092360) (lf 2056439)) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (lf 129205167022243) (lf 12544200349672429731908) (lf 3227907)) (node (node (lf 119307817394327) (lf 14228774996) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 105180088500219139439820828) (lf 3522861)) (node (lf 18143888220177) (lf 1135012671697289372) (lf 130307766132933) (lf 3424613))) (node (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3154452519) (lf 1053962173398220994) (lf 140754200477928)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 188022394601494) (lf 3383707)) (node (node (lf 10404369013426501148690) (lf 16644866148) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328347742228) (lf 6510338139) (lf 3440955)) (node (lf 123705863954585) (lf 4228341807) (lf 16644907176) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2acc2704b458d562d0e504864e96830a2c5104b3f825a0e2a3b0c5f90bd50cf619e876100fd2cf63f085ce94f7078c2d347e194f61f8259dc51913e12c5632f851b0daa1a02533c51916291c9653387248e4f1874355472190321c8237ec6fd0e4d1c1e383807e96731d940aa4b378b7a17c259ac3e50865264633485b9092a13c237fc6ff025a2642599c78b0ee62bda37ac6f50e912cc632f8b2f8da219fa4d6c66b0cbe004c06389ad07460c541d04b2d93560a9a3a3c8190e8d2cae24f85ec96530a9c21189ab93561d1a593ca6f09c51e8e3d1846a964b078420f4b23866e016c153815516431d24402872293bf277c3d84b1f8b2e053a58ec4470ba92c6e13b829e963314540f7814e962f111c5274b1583c62c42589c5171623016c0aa4b0f8a421a02586c0ed09c505760ae82b6961718d42f44b0985160e7a3e4c44f0bd91e9611b82a68dcb1f2423586e50f490b9e188822305cd2c1e3eb87249337199c2e3899b0d852c161d1839f02460f94581c14f1603106c57fc9ab0e411bc63b387690de21bd441287e10d6219442e84afd86a2273257ccadf04c62be257dc36107452be615e85e90bd6127401a845493ab07fc4ea4af785020e2257ac5bd0b9d0d160428345082a10ca579c9bb08392bc62e886510d552bbe32a8a3695db19cc1d884d10396061a575c28105452ba60f78a170d552b9e2b5851b09f12b96076837e8f77160c32684fb0ffa09d641787ba84df09bc005827495c7082c1a384328f071c2c3fd87828e2b17e413182bc81ef001407b86db10361c52570c44f09e12b7e13184530bd52b761f9841c93bb27743bd4adb93862b2a56cc4d109e12b5e4d7881e95ab043427a4ad38b061b2a568c35106ed2b3e2de85d0959b207436e4acb8d121aaa564c35106fa2b1e4e186aa958b2064412498b87e6262a04ec09d0136108a561c4c709f92b0622f809f08b92afe076851706f2196c2714abd8b7a17ca55dc69507552ae632a86c8956f26941bb4ab5920608f44bf4ab3904a1ece40c87b295630ff41c54aaf8caa1ab23d0c4c90a8a1392398c7a108d51be637c8730955b09841c246ef8dde1ec4271471b8e3611ac375c6eb0f512aae2c186c895531e1c553c695105b160c37f882d0d912a96146840f07392a8e17882f70c060b42550c66d09e52a7e4fc881e944f0afc11082c08fcf289c3f34a9d88120e8254dc28d01252a5e28f8a96953316f45384a97821205aa54ac6750d052a4e12e82c09523292421249f38dfe27ca547c6370bd12a362128a8b94920dfa544c49d09361b0a543c52114892a16344862b0d552a0e2ad8a818d1e1ab253fc9b50ba529f633085e894b30bdc52c86aa94f720144134a79868209641604a7785160dac1d14a75841e14840b64a738ba6297652e87e094e326942e94a6f8fc220143da4a6d851a2986530840b14d719941d24a6985160dac1ce4a678fae20a2532c30f14c707240494a6188160e7252fc33f051a0afa52ec37d14b71bd43b447338dfa1cca52cc8270ebb20143ae4a57867e024a3eec8230fb929561e5898294a713442794a518d121b1a51fc66d0b9228fc27a4a4f898e138a526c55b0d611ca640e87288eb3208c3ac475b8ece20643ad4a0d941a1ec2525c34104b20ada524c98f0f11291e12e82b68e9f20743a7494b92960062522c6cf0d09290e3688684948321a44af8092947f03f400c47df90321f7a490c92110aa006251ec93d041e25e251dc899110e0f2c4404a3991e624143688902946f27fc20e4a358cea1a02519c5f90d0928c64f18420945f1b14516c9f90f9928ae32f8680945326bc3a14a27905e1ff2512c3fd0d911dbe0a7876f105e1c72511c07f08d61c1c40e87a08af311f42bc4a21873e0e8c0e6813a943f19941c24a1d8ede1bfc3c3841e943715b42794a198a3615ac2794a179376109250ac78f0fab1f5c3ea4a138cf6178c27a4a118a3e1a0a507c5a110432084506c8230f9d282e1f9841e941326e43ff4a078f1a281637a88030c91280e32486c5140327e43fe49ff8d8e278e4f1882c8fd720643f547798dfa1de24fec5f90bd127ee2a781e90b4127e6417882c93ef1fac40c883293eb0d841d049f38fce17ca4f8c5830b4127be0f0842493db15f436247918f221b1437e883893d720cc3b9c8190ee527a627e89e790661efe40c87be93cb134433949e3905e1e1a3b6c6fd0ed927860a887658eca277e411871e93bb20bc40f49db8f6e1daa4ecc0fd09a613ca4ebc55b0d59275610680929017202c32e49d38be619641c649d18a7a1aa2387c07f0dd61c3a4e7c5550b41273611a83769397090c1bb49c98882138a4e3c23d06ed27161a886b106f2270e4ca88248f6f1be43db49c186a20de24dfc4c709c126f620f89bb8f1226e64118820936f147c34049b58fb626ce41787e693631e1c4d7c82f0edd26b600c8291018e0e8a4d5c8190f1526a60d2819f00da05d40b989a7800a01fc36e881d0e0d1b8600286df8dc21b7a4d2c769134720143f049a1869e0de24cfc6fd0f21267641187b09337158c2b7847e9333001423586df102e1e8a4cbc56b0d852656378876693271a3c35549918ede0e2a4c7c8230ec91d86382881b0ec126364958927088e137a23dc47b0031262e14085f30cb20e224c4c4b70aa6169a4c3c5430afe16824c2c3310839) (ReplayFast.packedGroup 6 0x2fae4c183cb12052fa616289a697cf09e45aa4be58c4224f41e5890097c32f845f1c91d125e0f2c4784be186ae0ff457b84c7025a1ddc3e184fe97af2f5c38e805b02a12f5e0968bd697bf054438e8bd7935e27d25d6c8f7175a235c48c891b117a220c48388a10a160ca40f084250f1e1f543c389f917be0fb45eb4bdf8d9e24542a789f097af1a54364857d0b0616cc48a4bad97ae2eb4285887c975b2eb4285887e975b0ca42858bad11092f5e5eb889d114621ec44d8bdd86522f6e1ab83e716b72d6c20e4bd797ae22fc5eccb1110f92f5e4a3887f110a2f561948bad86ae0f9c599cb3308392d764d78af696230d5c1f38ac996b62c924d6c5eb0bd2256e24e845492af0b1c55d494781ce07844a383e711b20ca44a9c05b129f10944a5caff02a9251e20f89338f161c8458848f7924e23f444888cb12ee244c45788e511ee24361e589388693020c1a448f783c20ca45ae48df8396033c09f48c58cd213ca454c94d12c221ac4d3488b864e1854511486984ee2eb41c6485d86d20b54126828b044e19841d1839f026e103c049806506860ada099c0fd026a04cc0b28aa500ca024a420c34f10320de44c78770905f171c339437186a60d5437041858942127427b413386e2134c099818501a5208e33484f4903b19c427b481b913608f44594819869e0e2a40bc34f0711205600a880c9027160c5c94739806e01d236dc6db0dc21ce43d186290495204600789ac901f1a3c564401990da0062402c8791009200e41e88028ff721d43fd47f990a21fe23fbc8590fed1fd642687f4901b21a44a547f390821fca3ebc8710fad1f2e42287ca8f2721243c9447f90ca11fa3c2c8650f0911fe42e847e802f005c23f400d801a11fa00ac01508fd00664a78018900b256c00c4803911600623fdc95700311fe648680188fef24cc00c47f591ee00623f9c8a900311f5e4a980188f97231400c479391be00623c2c947003111e623c8018887b10f400c446f88de006221dc43b003110fe21f80188dd31e14374473d8f0a1cf2397c7850e5d11ae3e5846a80ff1f2c03f40058f960012371c7fb0dc51d0640b87408e33205c38c4731903a1cc236ec81d0db91bee40d86fa818b1e4c062402d8f2600b23a6c7930e991d7e3c9875e8f4f20643d3479990321e62389c8230e251c2641187088dcf208c373477d90461df2382c7d70e09029e3eb80a68ddb1f5c37647c38fae1f0a3cec7d70f391c36402870c8de7201437947ed900a200a3e3c8050fd91e6e402879a8e2320bc3884533905e14ca32ec8110cb91eb6409865c8f57205432e47a7901e1972389c80d0cb918163fb86048e231fcc302470d8ff21812384c7f50c0914ce3e3853289271eac24947058f5a124a235c7a708d5031638980c4814f1c44053407f8e1a01fa37dc70500fd1bde384807e805b1bec01646f38de600b2376c6f700591b9e376802c800b1b9c00246e38dc60012374c6e900092d8e2218b62979f143427d49ad802a26b25aac04116a92be60068af8868b020c1a24b6188722d8251fc43f147d2ac62858bce932315a44c8499b887e266a552c369154927d61ab8ab0850f010c1434131808204c202ec03f00b9190633a89f488ab10ec22a4069808a01a2033c04500cd130e25684c28277011c09d413f808e04fa09ec04702790a4602482908527012414944d7887a135a22bc43b08ad12c625886408c8712c43214591895e16422c7c4af0b1d2f1625784ad17892f4e259864c97a32d643564bcf898e04b427e470b8e1601fa566c005159a1c5a5ccc55b17311e0e1aa835304761b82203c783080d2f3613b8bcb825a0e325e4c6610bd91b7636e800480c3018415b4bc78efa208c4184bc58b62258a3c0c7930f011dee417877a94cb02cc5324bc38b92089a5e0c6590ba1202e417880a977f03844d3475585ae089a36fc17d000a1b7c39546eb859e11ac3758754969b2d341bc4bbd8d5a270c1bf4bbb968e1ab2562c92515892ee643e823d11292ede2c5858714451cd603f870510361cd25dac25d0bdd1056042808308292e660798b98976712bc25685b697630a042fb4baf8d121ab22bdc46d08ea15ea5d6c12302d11e0e3c1807e8e171fec3854bab847a23a25d4c34f15ed2e9e2c18928974b0d3c5cc4ba386f61d2414f4b49898e2d2254dc3a1073e04dc54d47678d121d9a5d0c40d0816024a5cfc243046a233a5cec34f1399295e1a38a568173019405c4b9b898e13fa5ccc76706f12b1642a80928ecf1d9c56286ac972f098c2f44b9586a20df22bfc4cd0afe13ea5c9c6890d911b6e40d86db00092e461828648971f048c27f4701902e1c025c6c45d09f62e2e13a8794971326cc40f4b8793661d0a5c2c3791707276c2704b818aaa1ab23d4c7a908d52dfe28a80ed16e92df636c868096f708f41534b7982a62dde57f842496eb05545b9c76506f12dc61a7838c96df198c2784a6387460e8418a8a6296db0e74155838496d70e1433884f496d3195432c86b116cf1f842e84b65898e142422384e314de173a5b1c4490be22d862e185c513312d7e2a684e096bb0f9c1ab841b16b726c459f4b598ca613825abc34f06ed2d560948125134d2d4e1a7837a8f631ec422f88230f2d2d4613b83a2969f111c57a4b4d8cb613825a5c2750e85296e572874994b61d225a4c6b1168f)) (q (ReplayFast.packedGroup 6 0x318403c8bed19022fdc33a84d718222354340832d0a0a148c02d84c7190e1924326861109661b0c2da868718a9135e6408bf717da0f2c1eb88a501ce0f5446d832d0cea1a0428284c70a46016c26b8be5127a08e42238b271639135e1e586750d02216433f850509ae1b0c3438c57990e315c3264c878ffa200413a879909f631042304c85898e1e7c3e287f108c2117c27d84ff0be212d42248587024e2d8229bc74d0dfa31d226bc3d706c21ae431a85e10bae0e1433980cd1442135c08d8537001616d4148808509852fde5fb88ee99032fb419b8c37120e23c433a86810a0a3204641c78b0e421d1c02d8c7499030cdc1eb842503c2228a63fc6350c5e307a63ecc4718f71e1c4fc8c798d2a0fb45554c47866e311a60fc8fb183d31de11c85d098eb0d8415382a5045209dc1c283a301aa048c0a84c7384ee31c61cf83a3039a31be063813a98db07bc0f088b098d7244400b800d002a1fe2630c6cf0da201e45f68c61123a23c4494833703de14545d383d7084a228c3c7854f0faa1682634c42511461e244ce8c5c98cf09d438e4c65862a08841484c618da201e45f68c37121228e434a8c60987330e43264c638faa201a630cbf30a2a1b44263858318c62aac1f28641024613f463087bc98c72fcc26386d1106231864ce8c5d18bf0f5c4524c5d8a2a039c2a784e098b70c541484c5993f2313e34a86c6987f278c20e4c018f1e1f543c587990e4230025f6c88511062fb461f8c4e98970cdc6254c4f8cea30dc44383cf10fe1a0411a832d0a0a148c2638695189e315e25985b518ab15f4629c6c518a3279c27d4c4f86a21934404876d06fa03cc1e8887a989b111c2e94c4b95a231264c78789188f0fb420e4c458d2a0fb451b4bbf83e208b411d8bbe987f1b444438c378d2a0fb461ac337146d2fb64418885110230d45f686750d0230fc44984c70a0a30dc34a83ed0d8e20dc41a87c318871fb427d864d188315f425985b4987f1a0461ec5930a4530ee3ee87ff0c9130e640387d50b4d30de19683d510fd30d644183610cea221436886cf110e224c34a83ed0a0e160c36488370f862b0c09183a107460c541488013001608841c283d7023501e603c8899185a24ba558c12d098e14543b1876b04ea2c1c3db8ab0963f1e644004ab195622c7c2704c33879222da616cc2d18630ff45fe4c2f8f3220ca616c3fd13531a545d6407980f226a448e8927110a0f3c5f188d9069e03b411a837b0ed62c1c6164bd5801a2f52616c12d00b6145c0a849a980f226a41fe893f112e25d41e58c2112052fd60068bf498570f3c4754c258b0216145114c2380aa07b40aa4bd780b60a9a4d4c07913522f5c1fe8c2518450cae195806b05ed30a622486f2984b0d5c61283cf11ca08d41ba8c278ee22cfa1bac98f06ea0f4407288ae984b0d5c5ee8c12980b00346024c23927230860768c1d825a210260bc4cb09c12f5e1fe8c1d079623f460b83570d2a306447f8b3f0ee620cc364857d0b660f445eb4c1f802e005400687f4983b306449d8c1706ae1a5449c8b3f11e61dcc41986c90afa16cc1eb8bd69837005c00a800d0fed305e1ab8c1717e530661ab8c178d2a2cfc3b98833155530461e788f2975b27ac36349a9910e0f2c1fe8881079e21fc1ab89cd16ba1d8a37cc76b0df21d8c3bd819f034a05cc0bb806b00de1c3c4d487a9058e1a5c1d54a0b87aa240a373c11101fe1fea03cc6e7069e01e44bb8899125e03b41f38bdd138101e61a78079124e221450588d918260ca44c7878915b9282e1a783d91826228c4c781e10f12282a03cc34f07ce2eb460b8c111826219c4a4895d11ca2fec11a878706ea26bc3bd89f901ca03a403c4c1790fe30565fd8c0b8f12263c4e64bad869e2eb41ec8c111816304e076837898230f9c5eec6ff0ec52eb61f3834f11220f6443d80f306f2263c3c48a3b866e1072373c6e7125e241451d88ed17ba226203cc9f5024a01e24a3c621163901e65d68079128d303e2be85b294770f9c1ab889907a62b2445b46e78dce0f6451d4c0d896e288a605c3e7115e2c9434a89fe981300143a982ce947728ec3734b5b85922662373cb5b0dcd301e1eb88fa96b72d6c1eb88f096b72d6c1eb888096b70f9c1ab83d716b62352600c1ef1801301600a80170f25300e34a8aaa9803145402d84bb1626118c26e85a697ff0cdc2114bfd86ae2cfa5fdc32908392fe64fc86c696b70ca45ad46e7870e1b9a5f8caf714520a7a4a3c3fd06ae251c4fa4a3b947622641ea8880947728ec4978bef87aa23c25edc7d517b32e9c2d04bd5802e00544904a3b9622227c1ea88b692a7005c00a87f2928f2f9c1c44815802e2052373c6e7117622fc45e889b11a62f6447bc3cb11811b9e51d88f70dce23b446a887f11ae2fbc44e8505128d1b9e51d88f70dce23bc48d888311422fdc0738505065207844a946e794762f6c44c888511022f545f6423781e201b42248053046e1b9a5edc8f717b62f5a5f3c27d17cd2f5e5f88be317ae22da5f8cbe317ae227c1e588a497af039c282812d17ad2f861e588fe97b70ca4282894717b6228a5d6c3570d2a2aec1d686c9058e1b7e29886de947723dc5d68a3b17e22f84477891b17ef0f2c4844be18a162f825fac017002a1fea5f9c6d10d9e24ea5f8c8bb11820f2c4694bef8796236a5f6c3cb110d) (ReplayFast.packedGroup 6 0x270c5404c778c5631da4efc9df02a134c62e7865709bd34be1d680c10e5f0eac1d6860302fa1cbc3d44d2d81ce07845894d2b8c4a34a435584b3103e16d413a857d09f534a6312832d1689349e3e187769a4b28043264a2f945e1672691c8e7079a22c2690c89f079a235268fc50b149d34761b083849a3712a465c8b1f08c127be19b89ee937f142c4df4c1987fa306268cc51700b6187422386ab104a1e6422f49a986ae0ff44d48af69a2f285c3564d15904a1ecc26f4cfb92c233ea689c3370c91340e26584e287f733e468143eb87d60fec20f4d1186be132c38943fb83620eb2094c35702520fea687c6570be9343619286489a1709dc1cf4d098f4617043704d078e62333c3634d058c362362681c323144607641fb841e86470c8c1fa841c9a0315f42d84cff86ca200a67ec4c909bd33ee435894d144533e619a81eb084933de45883d311cd1b960ed812902a5157e372855e99eb0f241e3889c837306e41d64cf3916203fc088801899e3155c31186a899df0d9c3fc4ced886e10d426f4ceb982232bc5114ce9866222e2673c05702a9339613a84fe8f4b3394370804f0f4933961158279053d2f9e1c48be70715338e0f586f699c317242f6423f809e08fc1534cdf854e086c15243fb87f60e2a66ec96f002e003400a880499b707bc20f4cd9896616c240ac95f1029335e0918b5099ab01540ef815499a7048c1d04cd1865a0cdc46d4ccf880a100c3834ccd879e2b9411a88d899970dc43d14cc981fe04444904cc786a60d54662c23b0dc22f92661c05503d60552660c1e70b4d32fe0f4841e997b239c13389789977010401f815298bf0f2c62f4cb98952193265bc4850906139a65ac43d087e19ca659c4a90956169225bc4b70a961672658c4e10912138a655c4c902ee151c6558532995f10dc21a84e2995b07641f5841e87d30c8c1f4841c9957132429584e08b03132429f85810a6532a60da81b70d9107de39a81f6994f12ac3624ac9886e10e440543758d2a0ffc363407980f222fc46588d311a20dd465488bd07ce0d5c43e8ca71592310a54cc8c91531329e45e83e7194d32a645f8375117a23041e583fd1196329e43e8c211175329641a87c70be1328e3d38832994327e461c4c9d81da32021bac8bf06ea22ec43e88f707ae226c0f0837511760fb461c8839133e108462bc33107aa22e2621c3d711350dd6465837510f92a660068017002a1f2a1bac375118219d454c4c3987da313a54cc0ed153227043b587b70ec609d41a88843118e1a0428284c709c2138c221844909f613fc295812716c22c9e34a880a95331b3c64e88cc8df32a641be43758da20f3c45c86750d0214141a880ed06ea233434a86f9063a10cc1f286c710721e043b68abb05d60df237cc4c718261d8c3b4827518850dd61a886d10cea1a041e788b90a0a03b44618843118e12ec1ba831d064210cc1e883e51136153c0f185a70df21f341be877b05d62aea1bac6d10cea1a042828c3907a2226a03cc07906ea2c9c4c14c3398f2278e4f1841e964f246c4978b27186630dc4a04c01866e07bc6008424986725dc619889918ae327e1968c9e98af1a5433a86810a0a0f2445b805b187225f42638c569873078c2a784bb18713176631864c986730cc196833711da0f1c4a04c33986631144a04c3391321b544be8515098e32843d78c5d186532862c1827513f22b0c601812307ca190264fc3c711d92c9e48d892f12ee2414593889918561db433a896d10ee1a04282805b190930ae1a88c12964f22644bb890501da24bc6158b27128130ae36a897d125e24141a8889912ee03b461583789927131c3894c2b8ec627e434a84d78b061b121bac375125a135c44b8975120603b46158b27127d30ae44b89751856240c1a880ed079e0de44758769046a324a615c32d185532760f78c809933184c2df85d0964f0cdc59344d789ae0f2c49f4c8b8b06280a641cc4f0b33280432444d7986e24b21bac07909ae249c44889130b3223f41a88c83127223f41e788e5065a08d45eb83750e89320e61b892697db0fb45fd4815801a20525bbc3ed1649166649388910b320f5447286750d0214141e583d7065a24e445781e1190610922ccc6d10d9e24e463e897089af01e426b8bed16ee16646458c99063a0cb446d88d906a2304c219876318b30f9462c4c9981da325c11a88d911ae0d4433a805b0a2e304c3b1876b0ed227e458386f502a20a94091827719320e9264dc351192b32546094c9987ca313a646cc8d0d85325e5728c958ed2324e37a8bd69923235c647c6750cfd323632f867e983724dc60d4c8b879e215c49a891d06a2016c28b8c130eda3212644ca49083932064e0898f0f1231a61f6841e92a700344a94bab846a2eaa630c76b0f6e2c32608c041007e05425bbc33701da304402d8c6107b2228c0f08b771625318646c823515ca31263a482a698230cdc0768b2696ff049c37049db846a2f5a2ccc6d1182224743688599065a236c1a884c713b516661a88bf30b32016c5bf49db97e61b441ec88a51826276c62e459997e61a5436881e3114a0f6446d8afd0ed21fb43b189f90c9a16643624c118d9e03b419b8b27125207bc60884c7189131563c389f90d9531260f783d918d1304646c8bf7846a2a325f2c3f507ee1bda593cc491381148e3f285d289af))) (q (q (ReplayFast.packedGroup 6 0x138427d899d0f7928ae515892b15ea249c36784c7192e142463086110d8614f46d0898c94572bd44938a2b0d9e0f2c1e883cf11e2228c46c80f31b2e17e445f832d046a33344428521146a241c1a78281174533361e588f1079e236411a805b189233326cbc6cf15ea249c2848a2b079623c42638c8f1486241c290834f110a04b460984ff1acf1f0c3b54c978cbe2bd44938a2b0d9e0f2c1e888f1114603cc59886810a4222146b38c97117d359e2fc8d691255325e57a892714560f2c47883cf11b208d402d8ccd17c71da437a832d054d2c161968bd695eb1b3c515851b146a241c35384170ad62f8c1a78a430d022c5433186c309e2286430884410bbe03541bc892b0ed2268c57a4a2b8d9e2c1451589270a361a12515c6cf160a28ac308891d18c224ac31b88d9066219fc33a8c97120d34b60768840992f281c56e4c618b7a131c2848c61088e14f42e78b2394de137a582ca2b0d822c8c49386cf0c222474630892b0c6e17e446c88bf0662365c198885312462c1445183d711e208d464b4c618a12131c2de844716ca173c3ed87e304ea1e7427f84fb08ba117c2be84b3028a16bc2908884964728ac367851b0ad61a0433184f11432177c24e8d52960b2c146964b1b8dea2c6a515c6cf1646249c28d856b14561b0a591cb2318c21b3c49584c71ace1a042828521110a111c6ce86c30cd636842718b0d01aa0e144784da18f5e367e4d98b369b3b24ac2b888a31b37039c6b44d678d9e24ac32f86c30a7a16f46b38d989aeb202c3b14c618d9e2c8c6cd86c30cbe08a449586cf0d02141429084c7110a111c6ba88a307ae31844784d75898e35d407384e29b3708a4591892b0a7a35d46ccc4c709b214244c64d758f6a268c626c5bd18992c8e3678925133635d44938b23117e17e42f4826104ba0f6c2b88c8c9aeb1b3c492899b0a3615ac36186690cbe35d427885e30cf931866308ae496471b3c48e83371646365e4428b0f0cea241c1f98aef1ab12cce19b83f316652c8e48e814109b20a543538517193e228c1eb857107b223c446c80ed046a2c8c6cac1d300f1364e08580fb1241364628d868098c7153c25d851303d2318a6bac9250d3a1a6c6ba87c917a92d061b28b409b1f078c0a74d8d8bd217bc33084ef0d05362e1f989069b131f0c3f74d8795f6316c3204d8584c217e41c286650cfd318e2d38c630c9d360e33a86bf0d01360619b8bd69aff35c42124d7d89762e9c5c64d7b91b20cb43dd4d7984aa09a423d4d75924a18bc31a8bd4935726ac1524b6b870a2dac1b383651ae92cb6596842497b324a42828bd89aef19c42794d7588a610ea357cb430d5d35ce0ee841e9ae31fb43c64b4781ce156c5a38a829adf0cc4312842113761aaa4a5c3d311b500860748a8d084a00844a54d6d8622088c170474b81ce1d2c46985f91ad226026b5c34f07e60e2a6b4c4470b7a347c6b3cd370f5d359661d85ce9abf34dc3c34d2b931e267455f474b9abe1d2c36a8941193f34b43908c418f1627ba3a5cd5f0e962c1c3ce87b70f86016c0738b1303a6145c26389bf08c213ec29e8c408e97016c28b80e70f1e1dac3a589ef1282327c0a88123025a246c33a8c2b125e2a761b48a9c993f25b443b8b058e3e267438e82750dfa145c07384c7137e347c6588b9b0a8e11240938b611a551d2e3a5805b0a2e039c4828c9f1282078419b82a504ee0a0448d867506c22c1264fc90500b6145c4b68877193e1bf46424c9f8e96016c28b80e7193e054433a812d1235358e5b085f09ac309dc2fb4c9f80b6145c0a88c9f025a31d448d4d5f92fa153c0f1851513e2153c0738d5e88170d8468e86410746088420582909abf1f3c4ce89be9abb14743388d5b8ada04242794d5985022bdc6abc5f71aab1f1c3ba4d538076115a027c04f01c605526a8c6550d8d353e26684cf1331162627f8501099e1b842c442df85be089a6a6c36b06da10ea2c4c7a30b121bda6a5c12b024e269a693c35906b61b72680cd010cb2195c57b8d2709f5340614085f50fe21fbc3bc87c315ee196c27d4c878cda13d250bca170d65300644289271246247c42983f1123a016c28b868918021894311861511b20f1c47880ed098e3214629858b0b0e1cc43d48d01064a0ce43834c018d12145c02d8c011a9624a42638c8718a631043234d4b8d12153425d8583145d35261e488a2998f1b14500864698031b5449486890a2a153425d8ba7145d0fc64938c0112520fc4478805b066e248c48f88531a92267c3a6876d19f210745eb8cc71825352628b892310a63212680c05b0e9a1bf45eb8cdf02a208ec09386e8971716cc2dc857d096613ec5c5846087e3340434483f09a571fc42f843f180b60cdc491891f10a634ac4838281054a1d1437a89b90f1a1ab43558cf119f210742a286150e620fc41f787069a57145c02d86750a6e20ac69586ad11b2156c1e988a29a030cdc33b867b0d12016c28b8d01133e1d3437e876d15ba1074152890718ea0f9413b88f1073e0d346094d01901220e432686c5096634026a3c61d1a8b2b2c502ca05104d350e39087d0980330044934c7798ee18ac6a0c9a3104e1aaa69fc6ab1a7b28243234d3b8c3a08f469cc6ab13860dda695c5110c4a1aac695881f0cae34de4d985f09a6b0d840a98155024603541d18d1d04ee08a414e4d339856) (ReplayFast.packedGroup 6 0x2214429891f1246378430e86230c2a189449588d90bf222fc19b8d251b4237941918d7b0be212fc3f58bb71b91349669284d301fa284a6f2c6570b76371c33a85050d06007c49788551bc2187449585f9117e144444283370c2a188c3088417124a214c48f89230bda3684229841d064635341f283a1073e048c09a813704ee24842fb828f0fde024c3e18095176e140a6f1c10f04ce2daa6f0c01f125e378449585f9117e0cdc6a24de1803e24bc6efcacb1b3f367c40f4ddd8b261b626e3cdc71239376e30e892a9b8f1b546e34dd98e9a342c152414b903e20ac4fc899f0eda33e41918ddb047608b40a5837906e21bdc5f28ca9083d052e06c814b0dc237626edc37f06ee03a40a583711bb32f9420f4dd78fc21aca6eac11509e536d66da8b929ba7164c5308123174e14346e7c4d71b6b279c2804d939b2634726d0c78d0fda1e244dc878713f2247419b801f125e214c48f89230d122b2c356848f0c2a1b1c32686c507ea0fdc29584bf1445358e3a3878b0e8a26e400f892f1ac624a46bec555175d358e28d86810daa27bc48e4c2f8cea36425afcacb07e626f2530c01f125e249442a8b5f03a607f4107820b040a24a404988a30a1a12ec530855504ee169c3e687cf136626e42fa86510d592d7e00f892f185e1414290851f1252249c25d854d0afe1184025816501aa2e9c57a457f803e24bc493854d098e214c49187950f2e09d44d9899d173615fc5af84df017a110c0148d62985f007c4978a3502da1b5402589290a1a12ec3448461185e135a692c25504d224825d1cd890a012b0e2e485eb0bd218d422a4a2b897616923b7c76f103128566da8cda93d31de43ec47bb8d8e1c0e32885f08e031efc41986ca8df728542d2461f936617da309c39f07460f9409189e90d9516066d085e680e31bec38180708a9705b40b780c7027d14fe33783a0896f0cec212417b93f2135a02ecc3f0d95007e3dd861f0cf6373c5158ba3123a24a4429891f124635f430981dd03de07a40f888850a3e249c25d84c702f612dc37b87070e021ca400f805d0e6112de1fa83271a4a1b2a0bdc54b088612dc50684de80bb1a4c29f859d0f9a09d42c08ac3018205ea00fc4c709761a4426b8831106e20d44ce879d0fda19346ea833708c6138c00f805c8c2712ec3094b51869a2d426e8c4d707ea36963488dd098bb0cdc21247d3898e13ea309c5a50fb2267c6d287d30fda1f443cc87cd13f226cc62e86cb0c9a0fdc18e8337066222fc46c8dd70096193419b88bf0c8e214c48f892308c611042458dd31256184c511869309ad375e15f82c104ee097455e892a9bab193419b88bf0882111c4958dd38c9a191c1988611176a23626e2c45d0be2370e4d987949b4b0fd4193842298bb130462e4c979b4a1f6230fcba3123a325c5158dc50d06373c4948ba709760fd41fb8853123e248c6e186c50d221a4c62e86511446187c49585f9117e0cdc6bd4c5d83e20cec62e85a49b8720dc41a87d50fda169420c864c992f28ac6e78dc28c3f12ec2de861f088a325a6e8c6931445370e4948ba71b85373e5158dc69b9b043427a803502d5372e2b284f29b9320cc3624dc78a1a24a2606c4c1181937164948675120e2e9c1f9850d1252370e56988370f8620d43e38dc189f636fe32b85f09b7b143c59f865b09f936ee11e8ace9b5b0fcc48e4da1807a11525f7cba709f5201e2de8da08f7728ac4948dad117e201c25d867f0d0217e4282892b0f7622144db8927088e131c6be8b8c8f772e8c48e87bb066223645f78ba3123a28ac49481ef100e1a0428284bb0f760cc446c83d9114603942c18daf8b4a1f343ec82750eda13ec32d8378900f28ac49484bb145624a45d1891d0cea241c1f98ad3106a1fb441b87d5174e197c3dd833111b2191c30886c307b214f445181e90b451eee51589291746247425d87bb0cea241c1f9864d14022b4a3ddca2b125212ec5d1891d0d0214143dd888503de193440387d51b5d1eee3408505145624a425d89b70f7535ee6bd864c9b7328542114db783d203cc2128db594920de26d9c4bb1b65271e1a789c69b5b36b44838ba3123a0cdc515892915ba1e343f68da89b67144c2d34db1933a13826d6ca2b125212ec5d1891d066e36b45d1891d066e19326d7cba70b4936b633a8ba3123a28ac4948809133e1db43a68425083a07a41f288a307b20f5c46c88f1046a273414f834d1a1536ae19b8da9897619326bfcd7f0c91369e0f78337097635fc3274da5933e10923ddc927098e1eea6d1c5bd097636763238d7b8fce17c25d1ca2b125212ec5d18885145624a41e888a303c60f2c47880e5079e23642878929174e16943e687d90fa627e43b687ed0d8a191c326865505de0df25d1ca2b12523674282851f124e131c5d188bf09760f3c6bd4da18f7a1f043ee879b0f8e174c22f82990be935f65158ba69747367428f8927098e2e8c2828a2b125217e449584471af936765d186d1145624a451a8907174e367445f85f9125616f42868d979b2e17c26ceca2b12520a0428685f71b2f1fbc3f587c31066333627d865309ad325e2e781218fbe2004323411d823a00240904ba38da2323c48383cb11e228ac4948a43174e0f444518ba301e60394493851f11092e8e2828ba3110a147c493854f15e92e8e1a7812d06f2359c2804af5898e)) (q (ReplayFast.packedGroup 6 0x34428d84f7125214f425d8b4287e320844788daf117e15fc442805b1a3a03544a788d9065a0fc448e83c91146318e49988550cea1a0400f892f18c6249c28d8929097615545a14c63926615fc442801f125e156c3598a61904a1ecc4df43f18afe22146d788bf10aa20844788c8f003e24bc20b83df022a06ac0d483f0929f20844788d1d01aa15fc4428daf117e19d442a86810a0a0f4c1e388a3123a078419b894e926715fc4428daf117e19d441088f110aa1a04282801f125e189430e8e0511b224ac48e83d304ce228c68e89ef03c20354499457f8cea208447888550d02141400f892f136e14844938929098e12ec6fb892b0afe11742208a610c22189446c826719c2364a530c855104223c433a86810a4224a44db89271b5e22fc706815b020e2984451891d066e318a706c01f125e19d441088f110aa1a0429089290a0a26dc49384c71bee24ac25d854d1b5e22fc68e826711b238261968b429b5f215433a8681003e24bc716892b0c3a36bc4938b4f0fc61edc70488850a4224a46ccc54d1b31382641088f110aa323c716892b003e24bc30e8daf124e2d3c3ef88250fc61edc3ed8275088e19d4340850506c2347c06a8d1d055a0e8c35581230ca613fa6d7c8551c5a24ac33a86810a36383449443fb866e14447128b1f1bde0fec5db87909b4303940f08b3996720dfa6b1c675136d343606a853d09e5330e1bf837701d20dc2630c7070dee1b74600c37101b20de25bfcbc106ed282630e8dba9043208448e8a09124e215433a8681136e141428d8885125207bc2c18dae9043282449388550cea007c4978a35136e146c442892916fe23641e688a30aaa078c4104b7f9412249c42a8a350a3624a4647801f125e1a2425d8e2f1a5222fa410c51b1041282600f892f1ac614147048521110a2e0c00f892f10aa358c2828c61125638b445f8e090a422214491891f10a6282448e8c8f09b214f42ad88a304123002504c05b01da2e0c2a2855714b62dfc6d08151045a08ec3d18cc31a96185470e8a091a1938b633a8e298bf219fa5bfc0ed00b6296c6d08151045a08ec5bf4e09803e37844974b4396861aca630c01f125e18746b1850510aa131c6fb8c61125137de223861d0b9a13642a6898d0f6a1ecc4d188250b9e19443544b8381da2e0c41588250eda1ecc5a64b8381da2abc3568c130ca62e0a6e4c53d175d368638f872113721e2c6fb4d6390aa28d2692c7df104a2b2a66ac707047608b41aa86dc90ab3824494801f125e1b5448e8d63117e38bc66a8927098e37244428d2510a6247c42a88f11b422b2c41588250eda1ecc5728c13161a0d4c1aa84470892001439d824b1be70cc46a24da1803e24bc30886250c3a2364495825d0bde17a422085bb199334ac3f485f090ab007c4978d63117e3354493868910aa09dc1458ddf0bee24ac3f48261137234743568cc90ab6228a6b1ccd5124e007c4978e0912521b5448e8dc9110a349433a8853123e248c19b805b1be60f946b188f106c214dc1cf882b04ee26ac6fb4d639c1224a466a8927003e24bc36a891d1b922214429891f124638b44158da11bed33567148e091252146c26c801f125e1a2436a891d1b9222146928675123e248c3418e2f117e0cdc02d8df307ca335447883610a6e0e7c41582771c3a1ab456582a50c46358c2af4cd59c1224a436a891d003e24bc71788bf1be60fdc1fa8e2909b21a246e488851a4a214c48f89231c5a20ac70e86ad1596188c1fd8a230abe1e2c072872119a938be00f892f0bf2377c4954e2d8e9a1bf44cf8e0912521b5448e8dc9110a3494429891f12460cdc02d8df319f20c8c6c08cdf07ee1c1c11d8d4b0dba03640a84e2b81aa0dfa714c01f125e1a246928e249c4f1d3419b805b0a6e2dec4784e25899a161c6294e2381da039c6a488f09c430fd41fb8a229c13164c00f8e090db1387630a8e1c9c3f0c9c4458a231c3b1a2c3554e098b2637244428d25003e24bc5d386890d8a20c441b89b90faa3824703862511460f3446c4e1b974e1a24362478386fe1e0c1bc4e198b06385e70b881e941f283c3564e1793f21b125ecc9f917252bfe20f8aff02a5208600f892f0d122f6441086ac9c2b00c401c82bc9c2700d401e82bc90ab19d41b08855074536be25d8a2b1b5e1f343e882750f3214040a284609c2338344954e0f8d12135a706c01f125e368e30e8da29c1717e412e82b89c13007c565892e9c0f078c4e74e05803e24bc3128e03878e2362700cb67159521566e48361003e24bc33a885514420e7c06383e51a3a096413088d9125618ac6ffc6891bfb2b2c6fdcbf9103d186630c8aca9b6336c43e74df98c3a2d126fbc68915961ab467886150a8a0fea52dca5b1b0137d641086b29be318746f84df3882e0cdc6d0841c9be32a7c5654dc99b921b5448e86750a421a0c00f892f0d123494429891f1246377c49585f9117e0cdc6a286151bde188c58f8bb718a61b1432b8ca4963f016425f8461163e19326f7c3f51bdb09fc6f5c6c713ee17da6efc61d1bbd37a65c48aca9bcf2e9c34484bb145d379605e81309bc3131c494854d174e1a24356881f04ea2f3a6e9c6a9104216726e4c01f125e1a24494801f1ba61b626e3c53d0aaa13cc08488a28e331c640984d259a4a14244934d259b8e19d42828683003e24bc34484170a22) (q (ReplayFast.packedGroup 6 0x247c491864b17b607b40f188a307920f3447888d9069e0de41bb80e9028608bc40c840318c12f6e2c98bdb1051192e723801f125e1a2435588270fda20ac37e8d49049603444838dc70b36192a71bc0ed1c6e23c2723c50f0495391600f892f1c8718745654dcf8a9a14545c14d8b91b218ac4954d499b9e092c0688907025a142c6c5891d13bf27844788e3713be38dc125801f125e26fc2ad8d489c6f38dc12549e18a1604b41a780ed13c2304a6c5cdcf0496142c0688907025a0cc446c8d8b1a5a23c41e988a303c22bfa6e7cdcf1ba927de4fb8b369bab249c494851b1c5e38ec341891d0cc63752717ce351c5e22fa6eac0d1120e092c4938929003e24bc344851b07e638fc4788bf90496007c4978787103e107c35681e10a7a37544514e41903e2b2a71fc34f0d122eb459f4dcf8b26092c0688907025a007c4978ba70d12143c6e74e119c6a22fc5a18e1091170cec311888a9c7b352448e4e3b8daa1a1271cc27d04f2269a686c3791a1a1ab271bc0e71a91386e00f892f0daa386a71ac0d1120e0a04718824a9c6711242714e31825a144471184ff0cb6195c1c68e279aaa17d2711c7c50f821de43e389d29c1b134c50d4dbd803e24bc34480d1120e092c0968929174e2aac41c88370ef21f0c6de4e0383de2aac0a986fd107137de32d84fe9be31b2451685a09bc304b45cd4ddb822a286a6e3c12d02a536be41887dd0b9d359630e8d6494530a94514838e9b5b036c07586dc97df15145114b818f1610722ccc5990d8d2cce1a78b32931b0d3c4cf876d0ef22fbc20e494f821213e2434c9b90e8915fe2de8d9c849722142bf88bf04960344483801f125e1a244a788691b5a2b2c40f898d13f22e0448e4dad929e21a400f892f1b261a0c33086110c4a187446c892b04b217a26c9c01f1b2624ba4c6c81f104e26cc3f68dae90d3253c00f892f11e221a448e898d0f5e1ecc4fc88251596007c49786890d8a36b43428d938bf2376a434c8f101a2241c00f892f0d120fcc20e841f10d217e44958a2f9be21b1a434c1d3063a0d3c3448a510ec60ddc1bc822901aa0ae45d68868931b253c00f892f0d1226344938e2f0d0a1a0c36a86631252371c5d384bb0a1a28ba4c6c0d1120e0d3c4a7801f125e1a245cc88a3040a263429e854d12521b542dc86850b6612cc2fc857d12561874663498d8a12253c263898c968717e4341498d89b2007c497898d0bf21a1436a8de0929f007c5a1892e849722142bf88bf0f0e1e3413a89b313f21fb412588f11b2624746d785210a3e253c4948927098e2f3a6d7cdaf1466379e59b892a9b5f1b5449484bb1c0a191a6d6c6d5174d364e0688907003e24bc3448b8187e61b1a4a7c521174d092e0688907069e1e243c389af0afe22fc442824b102e0e34091894f1b5a1e3c3ea87891372007c49786d512521a2425d8d931b32249c6d38b811145369e102810902d136663c489b90a9a1ab26c9c929003e24bc282851f174e249c2a6859c929f007c4978d8b123a2d0c4c780d1120e0d3c1bc80d50fba1a140b585f9056624ac4a789cb11b1362e0688d8a84970344483834f0f1226e43ee899d131e22fc00f892f04960de406a8d93125636642de861d0b9e1acc5a784410a7a13e44934d99803e24bc290851f125236644934d93803e24bc2fc8b430d09253e00f892f0682382c49585bd0c3a173c5a78441124e147c4a74d198cc613d2125c0d1120e0d3c3c4801f125e247c4918d19123a1b5449486891372263c1bb8379159638743568027043615041254d1981a2241c1f98d188e7b1a34356424b8c3a1894311824b0e7a1ea268cc01f18c624ba689c6ad0d56123c2a087a298c71e1c528c9f914a12fbe1c48ba5852e0dda5c5c689069e2e941c4829706ee1d8c4ca89f9104a2e2a5d2c6890ee21dcc4dc883317171ab42cb8b9296cb1fa44ce84de9687148428f8de1124d15fe2bf888492431a2430e83370d5626ec56e48558892110c5b0457f8afe2474068890710430fcc599833715dd15fe00f892f104215fc4938855125214345d386891242371c2628c52924320842bf892710aa24824a7c4f51267198c4db49219252143400f8de7125d215614a86d5041e26dc33188550a7a1584490816f09ea00d40348083016216442db4921803e24bc34480d1120e03540878ba511e121560688907050213cc06a810f11e20d3c1bc861f0ec515fe41080d1120e0a0400f892f098e14242bf89290daa083c42a853d0ab62e2c2d988a3009605bc53a80f9039e04fa42ac509098e007c497868918a617dc2be87e90fde16dc4ce879d0966138423080d5009605ba2bfc509098e164c2bf48218a0a148428f8927098e15fe2bf87c117dd15fe06889070502102e3e385f687e31f1c3da40d1803e24bc068892b0d120fc448e8daf117e2084478801f125e102c49484bb1a52380a205c3f1123a24cc2bf88851b5e22fc42a86750d02007c497851b124e388c68c865116c90fc6499857f110a36bc45f867510aa1a04282801f125e369c4948e270a361f9441589270d56111c32885ce81a336bc45f857f110a016c4998675104223c442a86810a0a323c1f8825704ce09ac2f1892111b20cb4068891d0a6e202468940d1904223c46a48daf117e0cb4499857f110a215441088f10cea1a0400f892f18c60354711840b124e) (ReplayFast.packedGroup 6 0x3ab600580311c2a0c36160830d052529c630e87270a2e29c441249f793ee30e2755c9f70d8d3aa64fb8c4e9d4f1a2454f86aa9d4b08a47414ea38a2e397a54fca9f189d3a861f68e9f877e007a702ce0510613a7612f8d1d00620b0225ec4bd0b493a6e12f81171a393a66222844b13313a5e1d181cd073d398e1de8e6294e31f7c3d9844701ce29c23d6c7c30f59181616486049d2b00d415b4e278f861f8a1c8ce2707212976310824314ba2b3a5d1c12d174617c26fac519097637d2698c6b1104a1ecc3ef8d309d27134c748867107093a46127825f087939fe56f84531cfe171c2ba85670019398e73186aa9d1f26e429e86b29d1b13d427984410a7a375c2e74e8b89ea13cc24d84569d13011c02483a281ff0d9c07f83849beb078c2aa8df50b4d3a1e15c8bdb06953a1611483849b13362427f4e838c3a350471b4e81857200cc15f4b0986d62c2273fcadf022619b427b4e7d89a6031c27b4e7b818e0e823f3c7e70c9139e61e2889e9cef18945654d93819e364a73ac61d1cca19241f287fd1ce70e7c738c9b304ee2af2737c7131062135a736c3f50d8d39ae1e2887a9cd30f1400f4db183d2153c6d84e5387ae394c0f4887a9ccf18445654e658d1218742cc4e638d1e007a730c9e70d89397e2638e589cbb349449e4e5b86960b0272cc0e70ab62eea72bc69507da39564ff84209ca70efc00f8c7907da28c2728c93906622392727c93d066223a2692c61d1a4a38da530c55b14c21ab2726c36b06da1fda725c9390da225da724c3fd189d391e4128a849c8b2fcc4be4e078d12160c7034e378c3a2b3a6d8cdb10b4138d6344858309ae20c441b89b90faa1aa4322859c9c3718743448e1a99e733cc68e4ca399461b1a717c62511ad2e265c486a89c3737a43544e118e4a0532703c55503c6283a702c9b9150937a640f89b31579379e1ab83fd0721375630e8dc79bd22af26dec3bb003d24b61df83cb125a0fb449f4d9783de2b1a6c9c1cb0275362e074805102a92b5e1ab8af715ae1ab26a4c06902d914ce0b4803102d906ee4fc82750d12161c2998503172606ec0984d2d8fbe2f065e0837c9a13232c28388cc9a0b156c4df42718012004c1384bdb857202bc15e4bcb81e603944484ba783d2160c3448a6b8aaa283a4a9c8ad12a50e76535839c96cf1fac41987ef0f8613ec32986c496bf14342c18d970ca2195c6294b2b92d618bc31a8bf4958f016c28c815489ab1a7c3518cdc8947128c59540c989aa032429d4a93802a003408c4a7991ae08d445e4a7189c6195c2e749df84ee0ada48fc4bb0b3916fe2df8d08874b0d1c19f8ba1012604dc1d2485396ce2a1239ec5490e791b9609b816c8cef05bc0e3816a8c9713cc27880d5088229c41bf424b8e821bda0bdc3050be50526119824706e21b740a3c0dd06f1050e06e86dc81a308f42ea409d925a007e00f892f0d1238d445f80d1120e052404e85f90cee19ec4958143123a0fcc6fd8e4482871b547088928813b050c0258e35117e007c4978147013a2474312861d11b224ac1a08a92813b051c00f892f0d12050c12580d1120e214c48f892307e605ec3c3881f15ba336c04e841f0d5a37540ec848f0a8a387a0bdc0d1120e0fcc0a38143009638d445f89af0c960c7456e8789131e1b9413b82bd045205ec5ab88f082f738d445f801f02f624ba372c0d1120e092c096838e8c9703444838143009638d445f801f125e0b0415f8277102e23c40bdc26104b2362a0a3c0d1120e007c49786890286012c71a88bf04961aac40f89af0c960c7415f827702f624741f98b5f028e0e3a0bdc01f125e052434486ab103e1b54494801f125e1a240bd464b803e24bc0a486890d5620ac4cf881f13f203444838add1c3624720a4c0d1120e007c49786890c9624741f98bf901a2241c325891d07e6050c0258e35117e092c3c387af103e2b7466d841f158e0c746ea814702920b0468f8d2d11e2111c130892a8c97050c0258e35117e007c497864b11e21b944ef881f158e29e416088d904c22a144954ac7803e24bc3448e35117e364c35549df9c6a22fc4d989df0bf2379a4efc275135e192c47886e51c6a22fc06889070286012c1258685057e141413b812d1bee0e32372c01f125e0c747028d448c9703444838143009638d445f824b003e24bc1a7864b0682236431289df1596207c41589af0eda0de41bb814504520e3413b82bc8c971b9432588d88dcb050c0258e35117e277c15f82770dc9277e0688907069e007c49786891c6a22fc2fc8d9312562b1c4e546e581a2241c1a78143009638d445f824b058208a45ab8763135e2f2a325c0d1120e0d3c0a1804b04960f3445180e506f21d8c3b489af13462f3471a88bf057e382c15b8d93125608a456745518d16186c35541ed83de10920a1c0d1120e007c4978143123a35241f98c630839050e71a88bf0286364c32589291c8e007c4978689049603444838853123e248c5d3812d1b7a1014201817b0e3a1f3440f81531c0e1ab40f688a30a8215441e68d051445192e12580d1120e38ec282851b124e04b44ef4143828624a436a801f125e1a24355882b0dfa092c0688907025a38bc34285050a36054471b89268287007c49786890d5620ac37e824b01a2241c72386e51c8e007c49786890d5620ac3b6881f135e0344483824b10a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa44348d809d730d8475c4c0b9816244404f88fb13523d561d9809c9817302c04f88fb08ea11dc2368f5512c60f244a981e3013e23ec51a8f5512c6141433a805b078e160c4718a2b065a14dc3ec4f55813e23ec02d8c2f12be144443084a7190a1bf47ab81d31ea93d5e25684af0b6a0f2c1e4857a9eab30bc4af847508ee11b4104895301ce053409184290c813ce6223861d09be2ace55986a885230f1c471409f813e24dc1488c0b911e1dde7a28dd885233ae40a0877707ca0a54048808f18160dac1b6813b05220e72605c295028219d4048808f0742302c1cf4eb99d9224423bbc7771bb32d7c4b14d33877202723bbc09f126e3d144478dd91a66244459f812d0eee2c1c04f89371e8a223c288805b02a605440e980ed1766365628d895e9a67027c49b8f451bb2223c14a8c2f12be03b428584c71d7224946998b8500b614f46ca8b749a6711d423b84ad095e11b45a38f391a653ae623a847708da0ee44b7868917320edc4a94dd9852a0244047834d06a20d3c04e89111d72102433a83a1181704ec0098290813f027c19b818711c63c7c4b78c4503eb0f0c04e418795de302c20e409f9042244433a829501220f941f6809d06d2027c4b7818704460e7a04fc82112220fb404e836907ca19d419b809f03ea19346ec880883eb12fc19b809f1a8a1854311868907ee0fd44a28861094e288c0fa859b976e1b120fac861094e1c2c39b8337128a20e4418899f0eda1d344dc8425054e337c356873d0b3608ec63081f4813f351430a86230d120fdc1fa894510c2129c25684af013e288c7a9864d1eaa1b1441c8831133e26e421286ad03a6166c29e85b512c53d564a28861176d3d4e34487fd0ffe27e44dc8d718d8a14ac356409f8136027c2128d710c993d162908f449ea3048c28049ab882e0244047892508260fb41cf841d04ee26aa7a7c13507453d3611a837e9e9713dc2f1803d08ad3be61ab8ef89e933b9c1534f478ad616ba7a2c20f17653d0e3ee8b4e830f0da434f84750122023c1d883c5030e033c0098291074d3d06048836106ca0a4a79fc67500962d0c2828cd302a53cf61a783f307113cee33a896a9e7314f44a982090b690d6e1ad812507193cde08887849e6b08f46dd89a515a13cce36982090ae216d24fec5c913f90c6618c86429e632d7c47f8f2b11cd3cbe5af89789e5b0d3c55bcd8504862ada4fec25113f93cae6c287df10023ca631083310c913c9e74b8eb101252c7658e87df100212ec32341bf837e053a61dcc3b159d3c964b980ed1129294652887629e4729244d04f21935e0e3a590c05b0a2e0a94590815095e31da44ca89a3104a2bc2644cc8906fd3c7e3448c348ecb1d940a74eb98cea3ae278ecc3b1b753c6e29085b099db33b407086dc9e3303b444b4acd959a379278bc97f0c3a260a78ac56d0b613c4e4fc88129e230cdc45d4f0f8bfa1a0a3e4c2550c721f22786c33711993c1e3188f069e170d3c59f4f0996be24ea6dac8cd11a622f443e8583025a36d2783c639002d3c165af88cc9e072aac48a4f01919e34944694eff9202245c599893c9dfb18742ea4efb81ca078454649c7883a29244e34ef987fa0e222bcc98f13722abc1bc447388e615e277bc0ef06e13bd607684e09c8f26547234ef395b60dfa677c36519dd3bc629086849ddf1d341534eed8ed61edc4df4bd987e6245a314ccdb17b21e1a30cc6890c322b2c35686290a82288a775c55503d2160c2868df08d4b156c263850917750c4e74b839f044e0c4c2094479996a11ec23c86a49dd318942ad84470a1234c2617c6d5185d3b9e11d822d0dc11cd639a81f49dcb2ae457b4ee38a9e03cc263850717093ade0328164963f0ce458f4133801e04ca5a0c01116812176008885c85bf172c16f4e998a9a38663448e190d59387e19d8e1e9a0f329c68341bb899a06ea69ac6751a6932162848c8496c710d45b14e39886a3a625d1c511174530362548c0c9a97010c71c4cab8082352a5dbc4ab176d1a6634c8caa984b12ac6124ac380162b0a712c6931c492d060098b409a9f10dc6a74a639d12298a4adce2d12b537862848de090230024408434386863ada16fc36f05bd356e28e8d5a9a4333d46904c0591c630125eac92517a92fd64b58bf489ab1a8426a4739893e1ce2111c22305213b8619b829e9dbf16f42638509088e17d41f8c3f109c53b7609181d302d13b6e28484c70b7a111c2e987db0fc609d43ce87b709fe117c2718123009603540b54ed98cc226b276bc7f10e9a0a7a76ac063061a1c52769c10b04be0e12767c51f1d9d3b4675f87da9d9f002433a8663021a37360318dcd0cee04fa766c169015a01a26c7c12d0a1e363a765c4bb08b9343e1c68e230eea13fc3e38d0e943b287440b4ad78d1e0f9c56b4ec9850238c2763c05900a6269a762c9c30d653b0e0418065027e05b25b9c51116e6053a6adc6631ab53b0624a84c29d7f09d44d98dbf09fd3af61b687fa80c30d1c0304ebb81da111c27141218976048275cc40906d20e7a75bc25b00c127262dd8657139217aa75ac3cf11c9076e0ed8a2a824318840908d8494bf02345368a5f001204ea510ce891441297e042806714bd3ace5ed806705793ac61b4828d081e0e7a757c5831ba536161218621159d256e2fc8a331c5209846c286611d5a17ac2f484ef12b5) (ReplayFast.packedGroup 6 0x27e0f884b681231304660405d80ba25aa043cb37136a2d3a02ec689010e2b2c40f89f90d8a024404f888f00ba24dc06188fb0daa083c70c409f9192017449b809f12ce17e406188fb010e2b2c415876d103e27e434481110cea244426b834f12c6304c6ca8e3a8223232402e8937013e259c34480871596207c4fc86c51c521b54048c58312c5021e464805d126e027c4b385f9010e184431288e304ba0d042f782c1006a0244033409f818623ec2de861d00ba027c43084a70d122b2c6928d47103e34fc12189b313f202940bd86c50d8e070c19e40c38186377c4b340c39192017449b85f90d1204445e28e2901861b1c41889b90d56189414841119192098402e89370d4e11dc2368a7d078e18fa061c8c900ba24dc1d989250d4e21941f283fd122219045848361018e10bc74e84788123017449b8b5f12c61b547a2405d92a60444488805d077624941f3868f06ae02444b3861d0d56207c3bd83ab075a20943ef82e906e6027c4a288610b7a38dc2e7880b005608740618005800a1cec124409192d6232402e82610222244404884170d4e17e453e868907e61b1c5ea883907760bec3bc89251c160d5c13b838881232324043896b0bf2044402e8a6104c23ab43418091057a058c0334091919217e434182611d5a02442368293044a17ac277845497ab23242fc809108ee11b431f8e8713fa0a4a464c09f1191298602e8a6112ce25ac5e2c09f119209842fc83850cde0d941b38f4115f21e12530ca611bfe2492530c68900ba0d8c04f88c914c22ab44b34a6180ba0d8c75283848223017423b847508da04445ea83bb12a7238c17cc3310af5044679d86a7082e01741d48dff12ce3d644478361013e2324130838501aa1a2423a847708da044414582f912a629843c281170d4a257a530c0d50d1201740818a6112bd0be607f8f368223105c7ac8361013e23241308385012211dc1d180c705f20f4c08882e317861e1217cc361013e23241308385082e0f7c17c8bc51c290be61b0809f1192098404387850b92089c17c8067056d3d661b0809f119209841c2810b020e03ec1ef87850516172411383a305f23d5e0ac82b69bff1a2430e86ab13c7328440f4541864e318202ec541124a23ec1f68c3900ba278a685c6750db238a22a0c54107ca0fcc48883691bfe259c30e8acb103e25ac4d986751a162af26ffc09f119237fc565881f12d619d45a183a10a0a048c75f4dff813e2324308862511c609746ff8a7d0bde3d5c20b86a7013e232436c8e2d12d53d5e04f88c9011e11b44b58b430742148428d813b001211526ffc09f11922f162fc896a8a831a242a089e30d8d150647d805d8d1237fc02e81dd9bf62eba02ec53d03a6251443084a7178a07742cb8541111601725e2c62511c6027c464861d12ce09743088689095a12bc4b18bc512d63c6c2fc851b111e17bc4af84410d8e34ac4184f158d1237ea70cc4ad095e16dc2da85050a42146c29e8e19111d269e10d89a69def188c359409f813e25aa75cc6230aba1aca64bc6250d5530361408abc9407364c1ce48699dee0dfa1fdcee706e203841bc4213975a2ea204fc09f042624da0d5c3b70139027e4348b5f013d052e0f78337192e28aa04fc14b181a223c04f894510c2129c4b186cf0daa25bc49b8689066e06ac28d895f0aae0fec4d5c6151a8906ae04f89630d9e25bc36a8937066e14f44a28861094e12b425785b103a610943c489b91c3a2b2c24783fa829706ac47d8c0d111e26ac04f894510c2129c25684af1d72280c4b186cf0daa25bc49b86890d520cdc50b814b1706074c4af851b1e29280e606888f0b06143c75c8f5712de1a2471a8a029eaf303444785830a1e027c3688937066e07bc64b85a09d733764606888f013e251443084a70d9e1b544b789370d12185431183fa9c332e0c4af4c0d813e30344b786cf1bb1303635389ab013e12b42578213126e1b641038f1b0a7a2ebc40f882b1366267c51d8c471d712ece1b48c0c8427084c04f49ab935625bc04f8bb3126e11b423a847712a61b544b185551c312ece5d987eb035623ec19b89ab12de2ccc62289111e3e3ae604e836907ca303633a8c0b9ac20e7a5d9c33708da11d423b8953135625bc25684af0f1620944f78425111e074c0f489631b923c6a4d5c09f0da224dc236847508ee254c367896303d20cdc212878d0fda1e1c4fc894510c2193456984d707ea0fdc3488693181906ae04f847508ee11b44d58937066e06ac4b783d70d9e0efc4a98963124a07a472b41ab935624dc19b81ab013e219423a847708da2ecc4b38c0b077a0eec4a988e30c4a281c4f7888f1426257c2ad8a050d65284e087851f14222dac509825704d63a16269843c981724944d58c37126d2ece4d58937066e351a4d5c09f0da225bc14885a7865a15ee3128d448357027c0d5893704271b546ec41ab8cea21a204fcc0b126e21a40d58c0b126e0cdc04f88fb011e021c25684af0cea0d842d3888f04262d7c4b18d910b6a15ec02d83bf1355169e33a86810a0a11b423a847712a62c3c6b1896312be07a42a784bb192e169a434c821122106ae6ec8c0b126e027c47d81ab040e223c75c805b03a60cdc0d48e85165906ae04f88fb181624dc25684af176616d42908571111e25bc75c853d07a606ac1de88e3070a249431282290d1e)) (q (ReplayFast.packedGroup 6 0xda418a8a6912d60e7418783a103f6060c32f816507620f04031847b1ad90c56032820302c90c3e4b58a5b073906be1b4839308260c3c15f415b9e12196c5af8f870a3e25c40ad897d0d1206bc68e80d5020e1a9445841af96be056c4be86890cb63e1c28f89710cea0d8428281af0ab622c467b8f37062a048c09a8b9b0f7a26e4542897904d6095c00c43158cea3d6a0d7c229098e19d43568b23103e25e413a82571736048c6c3415b96be233432d8f8707aa239c1948675077e02741f6869507ae22c428f89710a0a3d942a385591f1234740ad864115f60c5420981af1bde166430b8b1f19f53e2633a8c39106e1f0c5cd812318cb19046328afa9ecb3e1c32d83bf013a2d7c28f8971098e14147b280d509c232843d74f658cea34741148b2312f209ac12b8019026a190457d83151ec92c8e2de84471646174a7c3cb5f12f53d6e3208afb062a3d6a6d8c09d18f220dc3e18f6894630f5c45a81e91461316e06a8db08cb73c245af88ff12f619d428f897118b625f432d8f869947170c651465b8a0a233432d88b1053e0f04473465b8ab6196a62dc97b18b63e1e04e8f859e1a311262dc51f12e214144668675053e0f0c4734807888e201a5a5c369011e316c1d0429f86d20ca411a8f8517f60f941d0839f024609dc5cd8b4b053d3e163c3878b04ea1d1c5cd829f024609dc0474f33916a147c4574b4d931e26745a6431186523cca111c31104453e0e16c860e9f03107420f8f7f866a1cd238cc4cf0e322f927bec09b0e693dee34a835118d20fa41f5873507da028420e4f79865e10927bbc32911cd29ae0f48a6a9eeb0ca42124f6586c20e841df8f6508253dce1dd8f71883a107c19481e911393d967b283849e773cec4694f5b820e0d841d08f5b02c912f605e80f683cf079c25e4f6f866a2f927b6c1d503ca1bda7b5cee710d135ce1fb8d729ed3160c3e9486990d20dda7b3cc79125d2efe5df89c0946324b41ea83bf11d602741948a3118f13d9604181c902ca00cc0344f6381f6042c3fd4f5b820e0ef41c2841300663d6a7b0c3d71ebf3a644c14f5d92ee3bae3448eea8fc31f842ea4f5b810601a27acc4c701e6153c27087b30fa2247a7a3ce9912813d1634486a49e83232c44d85831d493cee74c88ca949329245684bcf898e20dc3e18bce9e6f057c7434f33883a1e1c3c489f9131e2ae44e64f27846a0ca4191841d084a0fdc0f886f706e23c1e1bb8995104a39da74ec90312ea3a6474e4ebd98f632fa75dc90312ea3a962638dd894cb299441c4bf786522fda32dc0f30d122e6432d8bba9d3b260c1ec83c511d6027411a8e9c817f1a242a686ad10561db440f89f906ee0dfc05f835301ea1b74370870717ca16145c94e9d95a229245f64e87840612ba697c24f04be1fea0dcc1b91a5d39fe1c2825f1d1538660818117196937fe2598d3e9bb303cc6d84d9b8ae62eaa6cac8ed079a22da6a9c03b0bd52eae006801717552b562298ad49983114c134c2690bd9301e10581fd01252f5613182510ff52a3e12e8a8e978b18e43188bf49757005440143ef87de0c9c20e4ba1801a005400b87d6973f159c4ea4b97840605945b2c10501f21fea4a7c577129d2c5604d82a495a7021410b4a05940a1aaa0c8c19107592a6e29e855509e6042445a4a9393722eba548c3c507b202745f688ea94cb267c51d4a638c5e17b2530c57314ad296e146809294af00540068017003127f6006826c93ab114c227847f002a005c21d499b8b9219ca4c8c0c7023125be1b58ebc92d7011c024839c92cf2d3c537891092c72d3c4bc495f92e215c445746338c662a624a9c123128b09dc1f2839c88c711042314937866207b2492c23514b5244628b8eba91f7264454c48e38ad611b237dc1ef0df6107a464cb9f175622e2274c66d09d217b2456c4f9111f177c36148658cda18442f4460d8c1a089a02ec05d1e4d218602e8a5690bb017478343a580ba0e923c2c05d15251dde02e8e7e801b0174006401580ba0052099c05d02651dce02e885c802f017400b476780ba2e8239dc05d14c918f602e8a9a895f017453144ad80ba266a253c05d13a9024e02e8092890b03b458c447789e200ec27944758aca15cc5fa446d89e213cc5448d5288ab268c2e7442f86622a4460942fb8eda304a15ec0b1016e0afa149c76706ed0a4634d869d17e904f61d6809c8187168424285a4811f0da41d1405d92d601744b784ad095e2d7c4b186cf011e257c28d8f46811f2d7c4b1813d0186223c02e896f0d9e023c49b867f0cea24441f98de10f8a1f043bc87c7167e062632c85f0827b030c447805d12de23242fc89671b3635a445680ed180d030e02e896f0d9e232425684af0a422a1c2d785f90a7a15ac4b3895f166e111c28484c716c9023e061805d12de1b443bb805d12de1b4425684af111e023c4b38b5f12c63ccc4568d9b12be2c544cb411d8fba3612047c293119201744b786d108ea023c2fc8e291c5a27f45988a430cc21994331813d0d862e5c2f383cb07a21e142768189023a034a061c293124a01744b786d1119211dc23683cf0c7a17e47168a4312220f2c1fe88fb057a223c1488c210ee6257c419851b01850af602e896f119217e45438dd8852701741dc896e8523244478588fa84931b3c340417b8a2204b475f41118e822f92061cad312c5) (ReplayFast.packedGroup 6 0x204a6c1c5831a972f3c40944558f6a194422a415b91de213c485890f1d32056c734891a98b70e241c5812f1a952b361de83d707a602744c188eb0d2a36645fd4963888e23a23fcc9af13f23b92257c26b04ae1f2a127c26b0ff107061f983ed120d069e1f9891882c709ac12b87fa816702cc0b181c1042e069c33a8b43152a1a0436c8f2f07aa2d7c4b888e7035e18843f487dd12c5085e1b081c5040634ba0d3c93f03820d840b180b318b6069c0e2c063008a043c1c2824f04c23a1474541a782c6316c03281c106c202cc2578663159a03ec09a80d302d207140d38216959b2b344bd44af82c6316c03281c106c202cc6c180fb026a12bc0b44d8382c6316c0e0897b00ca018c02283610a1a360c3fd828b00b9316e0e0836102c602cc1018c5b1a5f043c0b583851da6011c1278e91087613d262dc0b302c607044bd8203159b2b342c183611a5e25d47b088b5070a131c62d4acd8a0e25d2377c9b313f217cc32886c48d070a2c58485c906260ebc113420381f604d40b541c19e1202cc0b18f870cea104c5a1838716be253443588ff12f2080c0258065038225c450882b3035e1fac4198c3912520da402e41c18282131c28484471db6117c11982470f2a1e5c13a899d173613ec27181c1017a2b32101c0b302c63e1c5af88ff0cea2d0c4bc82031ac6284436c81af1e621fac4198c39078624a2101c9710cea142434181af0dde1fc406a899f040603cc458420390da19dc0b781d3040631a40498eb112513746084816b02d20c5403184af0ce2353427a4dc384a20ada6d8c10d0ff5104e02380490112022c4b5808f0825360e6d88974915b23144564b7d95a21d8c4ca877b0f163dea0b1cd8302c619d40598b7c9b072d7c49d88cd02c602cc6c183d7039222c44b883bf12520fb434a83371872166441c8837106a267c3e187c70fda108432681e5090e21ac4a684c70a1213ec6f78d878be2170c5db4d8396be24ec47f8163119a19d419b8c3712520da41e188e7030f08d40c383e5073e09dc7708d6d970e17da66ac3bb04ca094c74584d308f133361148eda83930f5c33a83611d12043c6c183bf070a13e4279803d09a610f41108e97073e104c0e4808500d205ba4fdc50713f51c6613a8f510e3131f62de84c71cdd2efe1ec88d495f708f46254ad3866e39d2551c3c311a92a6e61b801e94ff0b0c1134a778f1226e43c84a499afa2736415830f933e1db4187471b8ea2263c3ac8329046a0c444e683f517ca0d4c0358aa280470f044754001846a0ca47ba81f10e0e1d3c000882b1ced0006000876d0ebe008c1bf4715846a2a2c5fd453f98f223c20b1c16312f50c3e0c181479ed60d540a3418386463db420f8f6f0849058e49f81630e3623420b1c16303060354087810912d2255443988d1120622d40f4853f130615546be857910561e243b68425064635cc38a418382c602cc0c1830f13051e4631286b2861f1a242c1830f116a385c6be430f91a21a242c1830f03a60f0447587911ee90c3e0b48123061e383a0c1c141078a060c45a416382c628c67af897482c7058c4688a279462240a0b1c16312d2255443988d112ea056c04e416386e61f9c4ba858302c51f9e1e288b48e77270448e471b98fa027238ac37f06f20cd466a453f920603545fb847b878623aa187c583106220dc4dc87c3175e2a6c26285028047008c5514183870e1434439895512d211ea0b1c5071d75056e63c8839133e1db463483231ae62efc5684131949231a208fcdc308bd02ce0ad8f870cea147c5af893b12e20c3c53b80b315f609dc08f8d6d1a39047e114826112f216f42238a7f157902ce0ad8f870cea2d7c49d830f14ee147c4b884c7129a25842828387028223fc05980d502c633343778e2507e225e40c18131023d060e70a8039007609dc16085ef0bee0c7430887e681673e1c28f8b5f12e2056c33a893b061e29dc263886d129a258428283870282060c45880f30dde38941f8897901660064098c0bb06da0e8c1d0827707ca17dc3f487ef0fd62d9c4ce87c31066162c6588b9b0d8e04c4348871a8167018c059816487e3131c22383f1166d02ce33a871504c60a3416080b30e7614fa377c4c70bf206bc4bc87e9088e1bba187c51f12e221ac4a68505024604d40b08b9b0f821efc3e387ed106606bc187831d0be2193432885c3097e12d4736859a861f289c15f82c1003209dc1318abd12f106be2fc8b3712f1060e7c3851f16be25c4263886d0cea056c18a818300120db479b83a30742059413b828d05660aac0498411030224a4069869506a219b44d689790b7a0c3c55e418382b63e1c33a8a770a3e2d7c4b884c70032060c0318929035e1a541a885f912f219762de834b966e0c3e3e3865c83f7381463c41af82ca0c5474381fb035e0c3a059ce290bf20b0405986d9151e0d2a0e4c1c915a6104a0c1c31506d22a940c184111d12024a12fc24f04be00626b6c0fb0216006218fc41f083a028418f8734999b0414666473f8dba1cfc143471993f21c6207bc02701ed333607c801894b7093c12f87f6928b042c1c2471984ea26cc27d86530cae1b244a285f48cb7018c082831502ca07ec049447b83d2160c23d8839106e267c3e187d5083e35cc28084fb03ce1c6223dc583199a07a42c187c504ea267c3e6841f1ae6079c0618dd08307))) (q (q (ReplayFast.packedGroup 6 0x60598001117a0fcc03b88d300fe3bac44d407f8166000445e83f300ee234c2d1815b09b203c40a0818d102620e44cf876d0ef201fc1de801f13ea107c09181d3159901fe42188c311760d3c1bb8d6b1e7a268410d812f01ed000603b85a302b603c4059800100fe02a41f987f907e605f465f889f021e204c7b98839003e1de44fa8edd083d05f648288b71d7a3dcc00f40a9923623bc45081e90aaa3bac0e083bb11ae0ca453b842480ff000403b815b0b4603c4059807f07e602a40be8f130f0d05f607885a300ee0004059815b00fe0fcc5fd817d003e0fcc50e417d877a059e1e088d4815324142c183bd0502316c00f407f909e242c4878851123623bc34483bd03823c0c41c8831133e26e45fd841d1ae60c8c46b83351bc6186448b400180ee02cc000807f07e602cc03b800100fe02a45d48786815332fc29f88b680ff213c485890f12362924450400180ee02cc03f83f307da0fdc1fa81c112361a241e088d700021e244dc8c968003243c485884f11ae0004793407f82b6063403b85a309b202cc0a08167069e01fc3c38789135e263c1c78d6b1e7a09e4054834f06ee268411d84bc815325643448ac880ff0d3c0c68bfb0a7e21dc4b680a90b06007c7b3869518b60fa4634841d1ae620e413c829703e21db43bc878106fe1c2c03f8d6b07560eb405e872d0ea605f423482ce8a7f10745c5841e81530f0405441679236299440940a997f6107420f8b8b11d901de059853f117a0fcc0ad85a301e201dc45d83bf003e3af462140778b0622f41f980771136315465f4077917a0d3c1f98109129e15dc1e2801f0d2a31e441c899f0ef21e046348d6b075a074c091817102ce06b401a80a907b2127c03b453f8b4602cc38d8a0f003e070429f8b5d1d7a0f5444f4b5d98f23af441c889d133e2fb229fc01f07ae14fc41c899f17da2efa50ec2810b06316a507c3bf11de160c1f983c518aa287238dc5a30e36283c00f83f3131a2f3a507c3c507860fcc7b887f98f0e160c3fc471b8b4602cc2c18a0f03820f1445081e918ba1e244c781c107da243c485884f028e1c6c513c3c311ad283e54d8583141e07a41e288a0943b227c0f48f110845262e41c86c68b4702cc2d188d11232260c1f9898b1025168e4688a270166168c46889191306160c60145a391a202cc48c83f30b4607a41408a1c8b4702cc48c834f07e6305445a83d911d5132e48e83c51149056e784815b0166132c45e88cb07e6168c0f48a6111763cec2c188cb07e634242a781e916ba37c22d1c4cb1e76160c2d14bff9b4a1b1a2d1c4cb1136132c05988bd07e61b2c41c899f0b4527ee0708c168b4726141ec88b88997132c4fd85a2957326e46be49fb8b060fcc5ff87f90f0d168e26580b31226160c0598e170b4623bc4fd83bf038127ee36589fb106d283e19b8c550845168e2a7890f1216213c0f480f3061e1f6441c85a3066e13046db8a8d06a60d546628ab88997160c50784ca98b71a5477c89eb0d91300e1f9898d10722e4a5e7c83918f12b360838168941f0fcc365898b907220d43bc87c71315132e05989131142160c26543fb8d121534356882b133e0c8c3b686f707f602fa265c50701662f3c0e08acd09960ef447744cb9236153434483f507ee243c485884f0d5a283c41281f10f662f9438380bf045a08ec773837119da132c5c24bcf979e352c48d4a93952620c25e7c3d711de0c441ec88d682b7056c49f4a9185023be20adc8d102b62a441f98c7b12e927ee3ea858313f529860798a319e46107a0adc8b514620f5c0ad49b1877e02720adce9d11a103c6078851f02b625ea2d0c56514c1056e078851f127e03c428f88d1016603c428f815b09b23ccc48c850503d20fcc1acc583066e36e451540f182b602cc2d0893b1162233448a83f312e221ac4a68961136225f42ad89bd175e3d140f281d5103e20ac07880df135e267c62d818306b21b824d8c91507e62f3c47f88cd05020fcc1df83d51252239c5fd89b11df12f3e466891512e203cc4d08763175326bc5d445a182b6141405985a1121224e445285831a0223cc6ec85831b062f3c4a08c03077e24726ecc3fd123a0efc7a34d019eb224e22d0c15b0a0a02cc2d088bd1196226c1f9854f03d223447a088bb0b06360c6f888d316bb1a5474f45a182b6141405985a116ba37641f98d009bb32e9c48d4d019eba31ee0f4858318f627ea5aec8a11e6622dc1f98d828b4314145ae85a107e607044898583098e37641df88ee8b4334042d04bff83d22ffa6ccc0f3134116860f489130a9e160c2d08c7b8fb2267c5ff4b5d8a0a39a445049bd937a2eba1c7c04100860e3a548c0b31231056e0ad851f12f6056c28f893f02b6147c0598a9111a2147c5ae8c7b07e6260c4098839133e2fec1e988ea98f7147c48c424f84ae093a5aec51f1232240c1f9851f1b32260a548c15b0a3e23440ad851f078a027463d8a90806f00dc22b415b831a02cc0ad8915119a24ec1f98b3311fe0ef470789290f0e0d5c5ae415b82b63c120d3c27710721de440b415b834e02cc0ad8909127214147024e6987e634020adc15b07e61414680c5831a01056e489815b1c2f3a6448d4acd878a07020adc3d702b6244a0d3c8d1127e02cc0d38e17159a25d270bce9d127d383e5fd8cf69c0b0a047b4840b88161f026ccc98d1072) (ReplayFast.packedGroup 6 0x2d744738295171625f41eb89a711612e2e20b84d9013e2d7c47f80f711262d345ae88e7065202fc20e8789137218947314b6b83d61c1a5aec3d507a602fc4be4b4d882e03dc5af889309b2027c47f83ed12520efc1dd83bd12fa239c4588c6d0d120ca42ad8d16945b28b45154b198faa32ca574c6e711692b361e088b495870f945ec87d70cea39ea517c8eb077602724dec3d511ce0cc46228e9e934f0efc494869503c223341948e54926f2e6c633815085970b2c38440719a4e2f9a00ec01d00e11b665af88fe8c330fb41f4c3bf110907b618585f2813f027c784417d8bf20fa204fc09f134e05f407b889112e225dc41683f312260fb400f83690cea0f94344895d1292219c36c861903da232c716839f159a25ca0f6c337047607b457487890c2a263c4dc8d1318023b9a30cc3f312260fd41fb868912ba25244338937066e0cec4658be51c5a330c4b98995104a186249bc1ed15d21e2430a898f1372330c689482d8d1227fc66d40bf916231b42ad89bc813f05f44d380f7013e007c34a83ed126e3274615882d03d607643b1899512c22534435897d13f220941ba8cf117fd027e0be86d9134e28bc1f283f307ee0fd404f80ed1586373c28a895910ee25b448d867506d202fa561c09f0db225f448a867506d22b0c7168979073e2b3630e82771b8d2b0e435894d12c2233478683fb045a08ec3918acb1056267c3b68cf918c11c8e07686230c2a12143c48cf918c2288c4ca8545104a2eba242c98f0af20de42a28cca87f71a240768ae5151a26540f58825175e33c470e8bee817f0fec4698e2d13020e8405f839e87f707bc19b81ed151a00843c4878b045a263c3908c2318c102fe0918277090a2af43e38722813f1b6407b888d111220ec4498899110615341b48baf1056267c561887d013e0fec05f4ac38cea38b444a839f04ee386a1fdc23b07f528be0be89a701ee24dc41680f7126e03b436c897d0d123c7c4668a2f122a2aa64d08a7797f21d8a517c6891c5a28bc4bc493791263a6444c417d82fa25c407b8891134e24dc00f897107da2244532c1ef186524de0f783c3078a29944728e51115e0f941f989371df60394489878b048608d433a83690e4225cc46583a11686048c282814e94cb22bc07288af197e1e244c7878713f235441bc4a158f12263c577837882fb269c07b817d112629941e183d912520fb450a4a6581da239c1988a63003e0f144588c6d142a3bec2178bf7084a0f941f983f707ea08a4117824304820d341aa88cd0f1624544bc88a90e4219d42fc80951d623cfc72d4a6398560fb44ca878b13092856636841f0f0e1e244fc898f1aa2304a3e7c76d16a505f64d387cf03de327400f8a1507860f141f983e514c61e2449b817d1139298e28a80ed131e2d34609854f069a228444e89370f161c8433a8cd3163128563e7882d83de03b420f8a150f0e195441647cf934e03dc3e783ed003e0f1453147cf81ee29941ec851310f62f2c0f4854f1b661f343e789f9133a2d643634a6581ee21fc0be887b078a2214554898494c705f443d49f18b8e17a24d3c975134e03dc4bd88971b9e260a4d3c0f7112e25d44bd81ef193a02744d3854f0fcd269e07b889712f625d428a81ef134e1ecc3e889f0934f03b44df45a386e20dda21bc6910d8d10d621b843512922c34444431f8e5605fa05ec027103202f420e841f102e028418289a681ef02cc0008b5f10da0c7c07b88ff021e3a4c4bd851f14c614fa07bc31f16be03dc4be8689127602cc48a834f12f6147c5308763103e343433185a294c31a24530431f96be03dc4be8689127602cc48a83f312e20c7c47f8dfb175e2b2c2ad862519ed263633783848f57002c4c646db978e2aea18fc00116be02cc48a893b01ee25f44b8886b129a258414a8141098e1a241a78b9907e6328c53087630f0e207c5ab89a1063e2b2c5d7802701c215142ab86db16c2086c3d587791e79136e3b1881f1342136c5d74a6187e62fe218fc3f3083e0c7c0d98ca913d635aa07bcb5f000202cc53080f711fe25ec28f81c514c721b40878e9306ce0d946e6801881ef29845af893b016624541f9886b129a25840008f870a3e1eec3b18787130a239c07b8979166e298c3f588b110660f1461c892894c7107420f83ef014205260ea81488f7726cc4fc87ba94c32d7c49d80b3122a0fcc0008f8714c223fc1df8a6312520f544bc8695097a239a530c0b316be25c449d891507e621ac4b08141069e2984494891f8d2a30e4622883906760c9c4cf876d0f02107c1bc83eb123d29865af80b3122a24ec1a7897107e621ac4a68961078a22c40798a6106f207940ea87630ed626544fc87b70f161b1c1f786531b4a14246584a638bf20984561898d003229261b380fb0709287634a865c941f0cc4622498d8bf23b524a7c5c714c5247e07987348ff3391c4e5471b89a2372a33bc6650cc614fa2d1c6d9136d15de1308b6a838b043c0e28d2f09a614fe1c282611cfd052638386f7029221a2283c1231bcd12f619884af8c421662234c78713090fa62e3862f0bd10cd60708d0284f312ac36541f187aa235a0bec5830a0e3a920adc677027e05aa07bcb430bf218dc12e8a7c81e326344c540a9877a22c2000c001127623340598821122900060008f0880ff160c286891e80ef19c426984af0709)) (q (ReplayFast.packedGroup 6 0x267c29b8b9293c70eec45c49bb87a622ca3d0cc03121d1cc63c48745162a1092388c05b05490b366788545064e0764166429f8d120fb41fa83f7053e0cec5f287a113760b36445833b0e0e1d3c1988e1f0e62207c41585c30e221db4166835318251e8607685450f422ef214fc29f1377155c1fdc50b17050a7e07683fb03d610943c4829f0a1600821fdc3f707ea0fec3448be50f4226ac71047a181da1514356882b104a1db43d98c130f421c9601583708e47329c5008cb882cf00fc0218d6d05490496092816711a60bb6410891a82cf04943448167117a210c46188c707e61b1c41c8831133e1db43bc89b91cee275c44d82ed11762d5c40c841f134202f60d980bc85db0f4c45c4167824a059c19b8821109e243c48588ef1e3e35141fa83f70e462084487884f12160bb445083370d1202fc4418521040e1c943c387890f1a27e44dc87ed0d8a2f9c3564725866e3514311861505da02fc2c98425182e028c04d864d10121ffc7a9874d0f460a9c11d8ee701c20a7a29bc323083e06dc7c0416790420be45f788d6824b19d409281671086230c46388d30d1214dc45d80ed0a2e2e0c2ab854513c620c461c86c7003e0f941b483a102461c944dd49e38a2e2e0c2ab80ed1a56112414f472587ee106470f8725029d26ee3448d450c2a247c7108a36923f07ac02b8b788a6f1a244f186ab103e27e461c801f0776121617c88b8853f26e470e848482cf049433a8337188a007c1b48167053e24140768b1b193e22da14fc96d10ee19d428b805b0a6e32120b3c369066e19d4344829f05f21c0c48f816701da3c7c1f283a1073e048c13b8b2082cf0be40b3491f8d120a7c19b889f107e22ac4538f1f1a8a0fd41fb872387f608ec11687228e070eec1de889c853f27bc4dd89d6824b02fc2c98125053e22ec42188c711a60be445c85231752007a291c35107da247a14fc1250cea148c43b895912da241419b8c45003e142414f88ed0e060c3c613c3c1116d305e19b8323147610941fb87348e071f143f888090e06309a58dc3c1163623b25acc3371cee08d4777882a96370ca438a823507ca0dfc1cf8b1b0ed1148e33a8337188a007c1b48689186a0f944de411182220a1a176c689061e20ac4eb412585da34745ac8267024a234c45c89e31be504961768d1d16b209ac13382570cea148c0928805186e04d45a5801e824b1a2419b8c37186a351400f83e50c4a0ef4092889c96b30bb468e82291e022d644c08337134e31145aecdbd11d92d6619b8d47186e351400f862515a70eec47442ed95a60bb433a8361073e0f942918c43066e305a569cad305db21f4469810705da226a569c52304ee2b4c19b8b5d07ca1074619878716b21bba569c10715a60bb444e8bef986e36f2569c3290af5148e44c8337186e22145f78d44848b22645698894805b01b41228051005a148a0c0c031056d034e09c818101a5345634a8dea9a27385475949e38d12189445c83d30776226c00f89e313ad33163448cc4861b0c347094d098a422f3a681c4b5176d2f3e13085f916862f3c7568a1e9a032a143158cf3904a33b63ef8b4e99b73ca43108f430ffd2f3e13085f9179d3366032816e827b37ec4eb40c18ca234da047c6c7107220dc41a87810f861f1c5cd85f10bee048c32c8b6104ee0304047813c96a326cc2de8abd16a2202a669c6cf161d332e33a8521168533162ad8d1513ad32fe223861d1a823bf2641c6211905328e45983d311d131ee4758c6787a622d262ac6a71e2d310e19b8c3316b21b2c61dc8370f8630025acc6930d22194c328896d12b202fc1c3857d0a12162c3dd85f11af61e1c3d787ef096612d421087c30e62074c27f87171e36379429e8b58986719d405f8521049225b44ac88770d8e20dc41a87c30f8e1fb4613c3370a1230042c58def090d308e21c85f0982f1a2436388350fda193425988370f8620c44dc8839133e1a2405f86ad084214f40e98f1b0afa3006263850909f5021e31080868c27151435643e9817e19d412484c70a0a21f41b0888d111220ec19b87bb0ffa0fa41d186130246162c2058b9b04fe1f043e3848687d309dc2fb87eb1066313c1f44bef8776189443f44879c4a193432485f1090e12fc2e18a2297cf19342be853d19b12f3e76c8b42977f3d1445a4b8b87da007c1b483e517152ea61e0889b01e63d125c5c675137b26f41d04b5d86c219d432089bd873e048c13b840b8a12102c5cd49a7847225ae3108c3a8d0725ac31e8065041a05ba176c0d51e8908861dd88d6824b1a241b086750c820e7c09a81251a3a08843c9826b1cea23a2092c0d50d4902fe5af841709b2027c47f80bf12fa26f44bd40bf96be02fc48a868312f502fe5af841709b2027c47f80f711262e2c05f83bd12520634344894d12c20d5c17687870f1226bc3bd89b913ea04a41d686ad0d56049429685570e5d0bb65af841709b2027c47f80f711262e2c05f83bd12520d5c5ae88e7083a309c344877d13722aec17686aa8d072d7c4d388cd082e136404f88ff01ee224c5c580bf031a2d7447383610cea2ea43c489b9150a25e4130868319e52ea620b84d9013e2d7c47f80f711262e2c5ae898511cd2e2e1f68929077e0ef44be88b10d123a8a5aec3bb16ba0fb44944b4d98da107a4d3cb5f12f62d7c20b80f71126136404f88ff169a) (q (ReplayFast.packedGroup 6 0x2234441852307e6007c1e283c310f621fc5e58be6871f0fcc3448aa8853f0e3c26d8517018203b40a08079011e17e426c84c70f761c743c387af0ffa30444c28b0d086a32c4220829f12da23b412e85ef139218442f886490fd62d9c19d83271066162c5ff429f8d122c3c14f44db871e0fcc0608b8b1236243c427890b053d0e3e58b8abf070e02fc04780790bf2030426c838f113214843dd8787130a27ac476438f8d121b1c41c883513f2267c3b687790f8e136c20f89a116ae20641c78c23161e02f255fcb1700f2023c2fc80bf09b22afc05f808f00f217e454a8ccb0a0a226441d8889111a1a242638e251e2a314c3dd8acb0b161e1c445841c962f0fcc03c808f0bf202fc26c8b8b157f246c44182f90a42235c4f5cb4304ba07c63d58ed8818301e404780bf01821b3c71681250a16191447783f3025a07c400f89e793d630e2322c6cf12b5049636785f912b62a1c44040c1818205040478079024a19144f38a27931a09dc32e49e7920a23bc3448de113ce1b1a4c6c5f904c23acc689898d15f119767188deb0d12246a322c3f30382246c47783bb089b0be446b412581822e2c28b8e250f76207c3c3808f00f2107c20e81e103b20c74198812511ea212c47c8905059b222c56541258bf2098438182b9003e047e13b8d14818301e404785f9017e1364060811f0a4234245a1890511de198434483f31bd60be413b88d515f209744d6411f91322204441868904c20fcc6f587bb04ee1e1c15c831d15b9030603c808f017e19d4665889911021a241308361171637ac6398d1c811f030408f8901011e245c5ec8c210182023c5ec8917017e049408f890112ca21bc2c98523003e0f1445980f30f7607563b189a0811f02fc09280c1023e240426c896510de1b3c33a89f50492225479285051c4a131c5c587bb0ec61ebc6098ae5157e32c432a802b011d047e0608125082e0f541df8e4f188a007a060c125023e111c0ea8d2b0f7a03046f084471a5620c461c801f1e56289a060c11f024a075407685170cea030458b41d5817e0b340ea8521098e3b6c121844d003e1a541a8865c889b14241e283c3113a03cc1f841d58b2620ec444888d1106148c1f9801f03aa39aa166c6cf0b2619d44fa868110762234282852307e2007c0798e6a83e30f14551889f066207840738b02823f07c428b84c7088e047c59b83f1028a36220f8c125017e0b3428481f107e6111c2de87bb1b8a1e1c3ed8add0c8a2d3a0f8c8ef19b607c2166c6cf13ea22041ea8cdb10fd030616680c10f5d0b362638b170f5e09d45c78b50853f0a7c0dbc68918060b32092c125017e06dc00f869507da11344808b6b180729dc6154b6b92ca21bc2c98522889b11346018905185626f66508762889b02fc2c98c0310ee25b42918904836f04941d4844d130221bc4a88965120206dc4de82cd81da1a2436388391062267c4dc8579083a0b3420f49bd92ca2544437829e836f1a244b2886f017e164c4de86c7107220c441b899f13721f0c20e841f13ae0cec1938735036e06cc2848500937b0f944de8bd88d2707645b54691869e304a25bc37118c22c6c25b444d980621dc4ac896d120a3cac4768c17078222dc0eac0f302921ee441c86c70caa194c348869306f226543c5841d083e0cec19381d5144611342ac84e48293267c3b6841d083e0cec1938148982f0f941f9891b137b19d41b489bc98072ef403c4bef8a122c5a5dec295022318743448acb1a4a351c69f881f06760c9c25489b313f22af4363804304360fcc08849f78e820a1a092c125003e30e441889b913ee260473b8a83194504961dd83bd024a22dc4598d0111390496092898107d30be4474412599b623b434489d70c3a33ca03cc3e9024a1a9c05f84d9177a22ec5f781411806007c64e81d303c201e2601c3e9017e04945de88bb17de0f141e1889b11720784198842f885e109432c8d5e97df2ef445d88c710861b3c2c9887d13ea22f41f98523003e0f141e1889b117203cc5f3cf2313092ef61df801f18ae311203cc07911352ea633a8248962b20844774a9b87862272546c37f124b1da44d18d8487d30fa40928a8d124a2a6a03cc57100f124961e283c3193e249444e4a8d87d204945d48f11188a327c73c801e938f18d46024459866e2c5208fc11f166d0fa605f81250d9e0fa44e384590a4227d441080bf0d9e164c487884f1216148c00f83c5114203cc1e188d70e2a08d41fb83f5066e02fc18780f3101220e454686490c9a074c0f28627096636944f685b688b302fc30c8675066e2234444883b0d9e164c291801f06d21164308864917de202222cc69f066e2234444883b09b212b41e286c30ce621ec29e84c517960c3c3dc880909c2139422c864c938f2f9c36789f50b260cdc5de83f3069e2b744e38c150f1223a44c78b57134203cc1ec881a977b243c427890b122e08f45de8c4b0fca007c4a38a2697cf20ec444888d112a2ee4625801f17ce1f945f7c30f1cd52f9e4a383c310fd2ef619b899f0e9a0c3c60b805916f50fa609283e9104223bc5d4cc371d3d1866410888287d302fc09286cf13ea220430c83e897070fcc6104b0f898e2c3a3d0c4ab0f412c3e2558c5293eb19d458749eb93d627d25c0ca370f152c860db8734963707646714b15970228de390874718e914de40f882b13f2) (ReplayFast.packedGroup 6 0x85e09281910a3e02cc10b824f0d12208419b88510b32378c717424f8166208419b8e65122d085e08781c107e60d8c1c283370776351c46b89170c4a093c32489d91d1e1ffa0c8c0bf024a02cc20b891307e603dc0c888cb1a1225cc0888977077e0f5404e88e51ca2320a0c8c821122504960598373017e224444b888307e6186443e819111320efc44286950832049475588948323064430c888307e61a2443e8111112a2d0c13085f90cca0e1468981fb84ee37aa0c8c61910fa220c1f985050a36224c2c1819111320f5c43d81e9077e22140e4ca2d18f1064628d889310263bac418887b137204541e9887f150a225413085f90eee0e1407f8cfe816702fc20b819103f607244ba88d1042e147405941c983f6064405f8417095e148c28f821711a609140e445238cea25dc66980b2895f0d8433a8e89017e07ec0c884af1ac6147c50982170222233a257c417119603dc665811112e507ee0c880bf1122225c0fd8899048a10665af889283f719d443e81fb1686044444a41fb8cea0d84282851b11262d040fd8523155a22520c8c36106e602fc0c886df0fce25d44c1810f08320e141df892d013a1a54194841701ee14742b589d902c612bc4bf47e7817e064436f83610cea3a2414a841701ee27d42908cd312ee284c78746df817e0644448889711320cdc1228e531125148e08b81031005091628d8ba88407123c39741fb8b061a24535887b077a0f4c44281fb10fd064620b819101ee02fc10182450cea25d46ad88b4848b080c20b819101ee0d8405f82450a460e1412b826704d6169c63d889d0f26239428f8e0c8407105c0c880f7052a0d8405f86df0cea25d419b810f0a3a351c1c2897f04d6058c09a8ecd04051b7e0c681910d4e0a541b080bf082e3a241228523070a095c133826b07be2d2c09a8163196a10ec406851f1045148e05f8191048a0d8474486890d4e169c291809d07da0cdc2cc8d471cae31544b988e903a6147c68e826502d2094c09a84788a470cdc6a38ad2848b105c3448361021e042c07d880d066e39d42d3897311ca095c2e483bb0626249c13b83ed1bd5064605f8891112e064443d83d30b4e21fa0c8c6750d121a9c1b08417048a0cdc17c887f04ce0eec68e8885022e040c1f68c4f1cae200c41c8831106a1724189878113721f1c13b85f30cb20644356443597b6017214fc29f054d062602185f4817f10d40c487e7017e0274233cc2b0d2a29da21ac1b700f2240a1f5c3c303c227bc6748424864f279c04e41b780f206dc1eb88b5017e06dc03c832707aa23ac19881e108461e1c4fc8c4f13610c9e1f689b083671cd40d98ca90caa0e2a17ac4670c4e01bc16882f4817f062429187e7017e1e1c3c4877b13f2263c193819d00f2027443989550d2a0d444e08ad10d920eac1d680f5043a1b7a193c1b700f222d41eb8902817f062421a87e70a4602fc2c98079083a0cec193841f013a21cc4b483ea886b148c0c48079083a0cc421a4a8f99b2024a4ebc3c51535269e20e841f14760cec19388c7108622fc1f5c73507021a541a886c9178e0faa36fc1bd0dbd148e4eb85230f0e27e461c809c8a4706dc4eb8189083a0cc405f859300f20274439896911d60f5429189028703107c20e80a11641038e1338380805b038c016414b865a269a01fc5190295007601f801c8f57098c3d5405d86d20172302c6170c090e061c08cd48d2f09e45ff45bf8a1e380a016c44b00590c4e1b5831287e314241f8409787fa316a00ec097003910e621c85be80bb3a2402e46058d2e181232dc0070cb5034e1b680d294c7082c75b47c98b921f222d0c56b0b41127e36a8ef0806f127c01b4a2f86c233ba50ac65506f11f9e4eb81b700f21f9a4ebc1b7031201e44eb4a0b877e2a8a4ebc3bf0786240c47580f30e4b26141988a148833282c475419d81c206661aa837883130fb40db8079013a1f9c03c81b7125a240c07981990f0e1e244d9898f0311066603c892d120614240cc833b03ca10920ccc07910e625a45f280f3098e25541fb83f507da067420c81990caa36942ac8b84833321cc07984c7013a25540cc87b90eda21a41bc8371048211ea0ccc0f312d221cc4aa8cb109c2138c2a381991446170c39287630ed2202c3ae837108f6185c12082f68e4b21a43928378833b0fb404e8425066211ea012c76d0e6621a41bc819d004a0dc20dbc07901bf260c03c887312d228bc06f8955036e01e451789eb11d625a443980df017e164c78a89d70a460272517ca2f01bd12de1a984b6945f0fb404e807905f223ac5178a6313af1a244eb8acc94c7207c41589b30eda0622517c0f3159906260c48378942f07ac19d8422886b31ec481413d8d8e16f46d740df80f2037c09e843493d70cc45798e76886b3c5421a84db9cee23aa21ac8b507a6240a09ec6890279037e1fa83ed00f2255443989691206027426383bb077a23ac45a83311cee18942ad882b142e1d7c7b685090ab61a246628bbb0052037c0ca86e114b2087417a442f87da0ef404e429f807e3df2060ca2f1205023e6a38337022101e60608079011e17e405f829f0d9e38b45438435170602fc03c808f0bf20a7c36784ad1c5a10bc46b44ad8c6e12b4547442f817e023c060829f00f21b3c71685f9150e10d45318331003e0f1445081e1085d10d62c984d91076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d45088337188a02741b4818711da0c642b0856909aa0fbc66e422380ee02cc07880bd03ea105c07b8593024a088c30588bd07e629843b18787103e2d5c4d08add083e2b2c5d782ef032e22e444d83c1134d182e46188c7108a105c07b867514220be445c8309117e0da418c85610ad22a6435083ef905e18c42698d7909d10c2617c868907da0d4461c87bb1bd620e440f8781159638745d783ad0756188c296821f06121baa111c077016603c405e81f504461e843448337104230d40b382f91216070446b824f07822282111c417024a19d41118a10863327641b484210c32176425883190c160fbc1d0461993b20da421085d90cda18643188f828c3313444ea84f9021a10f43e480168bb313c42ec8672884319a435086a3082727542784223882e104c3448337186a30dc0b382f91a8a0f941fa809d0c2a188c1b483a1073e04d413b822308420fbc30c853d0d5a207c4dc89b30dde1cc46118bb68c332b5427984f10212113c2ec843b15da1a8435180168843237409985f683eb105c07b88bb03ea24143678d63162907d645d8689082e23d44258125066e208447786751bde04cc2fb85f104ee195c2e18d450c46065436387bb106e1e1c3fe881f0f8610843268baf03a612fc29e8bb713b2140c09183a30a660dac3fa419587ca0fb41cf836911e104ce34489b30fd61ff441986490c9a1b1430a8623097e2eda05ec0f1082e02cc09280f7017a04cc1248980826702f403b80b301e2065420b80f7024a07d4124813312360d3c1f9841701ee21dc4ac896d1e5a23b430c81090782286c04e84c51439186645b838182921fc459b42498d9e15ac1c082488267105c07b86750826334c59b8f2b0fd623b44198c39013a3ac43b984a70266192c40245238ad61b3c38d8ae7118a2a243198996871f1e244c78aef06ed07d603b8417016603c40ca80bd071e03dc2c98f2b03ea231c42188c311a622f445c83f30786027461c8839133e05244d341f59e5608f44108c4b123607d446b438f882e049429140bd80ee02cc0788195082e04943448619052a19dc437895112ca1b7c48b864f071e1b1c41c899f0eda1de420f8b57017a206236fc41701ee25944a882950d120e1c33a82f911d21b7c36387bb1bd620e441a881f04ee1e043e38acb175e38742f886230a7a19642e289d90ebe02741d683ab0a5a0c244fb87a28ebf1dcc02e83430fad1b7e33a83e507da2c2404e83690d0604345614677977a186201bc0370359192e031810d02dd186603b80b3011e233c20b81251dfe148e33a8f0e87df19b433483c115d9065620b8125120203dc0ca89050d9e15ac4db83818cc6197c236432b962a22ea0cacbbd1e22351a078c417016604940ca80f700f20cac489838101e225dc1f785f9150d0fbe41088ca81e30fcc03c868901e2232c2fc8b4313d61b1c472883104ba26e47338a7c81e31a241f980f0870301e420b832b12260fcc4a4895d10ce03dc2c98973166e1fc43f5899f029220cc1f783810d950cae03c894912ba219c20b80f70cea334c4bb8689065625cc66588cb186e30d449382f9049e239420cc3c1115d0cae03c84170cea03dc6698977177a01e433a841701ee334c4bb88cb032308f40c8419580ee02fc47e41258a4203da059c077024a21f4059819511320cac20c85f90a46220c1f986cf095a21fc2d6c9850aef1eec3c3432b80ee22040598195112a2264291888307e63cac755887f0d2a0caa291c675049210620cac0b3024a21f444080791122065444a85f9152a220c530841b869e1a243b1881f16ae3434565822910c906560888125910202cc09288990c3206544498337186e22146d48809133e10940f48e6a86570f0c44241958cea01e444886cf0ad619f40ca8c37110a0da434f86c30bae18d431789e51755065603c88910d9e15ac44a829517722234444883b0b7a192c33486c30c2236ec79a87e5110a267c3b6875f078a0f0c1bf887b10fe051c194832b05ee2f940ca841a803b0cdc3448625046a34a45ac8a59096a0072127c3371a8a1854311830f101220ac326873d097e38820c8c6891a76187432c8e00824b22040928b33110504963448c350cea2204446888910760f941f6888506d20e7c13b82f910fe17dc1e087f1061e21ea059c0791122146c20c4077817e105c059812500ee25d443a8919021e03dc28e8191130615ac4ec84f30ce23a4c1c283d511a2058c475897f0652148c56e4191824a02fc03b8975082e03dc28e810f10ea06444688577022225fa0c8c125017e01dc4ba8689082e02cc48c80f70a3a0fcc43a819112fe378c475821793fe2fea0c8c0770166248448c4077824a02cc20b8191042e01dc07b851f021e12bc43c88d31d261e3412784f304b216b44db4077882e01dc07b45ad8b5a05ba127c51f021e19da03bc10f0d12147c12786df0f1a37ec03b478d9686098450f4077821e211403b8de309e622e429e87908dbf07041f98363155a22f2127c64f049d09660318e8a849f043c344851f02221b1c467887110623a4c4dc84f309ea14f4359862511d209641c28a1f06ca0d9c4db824f0fad193e0888bd8842f04940c880b3082e0a5410b8001021e12bc17645238c4208e43c4878b0f1a1f743a387ed0baa0a9c22d864e895f334c3318a18849f16b412740e381c60e12127c03502dd) (ReplayFast.packedGroup 6 0x27450788ea80bb02cc0dd88d10142225c05e80771206105c07b851d019e15ac0fa805d04520f0c1b788eb04820cc40928157123215dc56e41578ad60f0c475851d03ea0dbc2e4821910ea25a4439828b044e0b6c25387bb0ffa193432483af096612d430b815714d1049605981bb11a2028444b80bd082e03dc28e80cf0ad607d42e4805d04520fcc48c828b024a089a0ddc0b300ee240c067805d046a23ac1e181a7986e0272067c0b300ee240c4c180cf013a25a44aa8308834301dc0598903013a0d441f6805d045225bc1458227058606ea067c1a10166260c34480a1019e069c29e81dc834f02840d080cf0166260c3448077120601741148897082e03dc05e851d03ea17241b7824d123227ac47582d5044e069c363424d8166225c05e841701ee147405081f50342033c4c1877313d623aa067c0b31306105c02e8229112e03dc05e851d07ca0fcc48c836905f223ac3b981f50ac215a45e28bf509d2171c35082d915aa183c1d887fb0c86033c55241f581e227643fd41a1882e02cc36b80771206260c44b80f7017a14744b4887312aa23440fa81a1013a0fb462381e50f0e22d44fc8207181e2e4a0d0c0b300ee240c468805d046a23ac4c1896910e625541e088b5034207920fac0770166240c4c180bd082e225c07b896910e6255429e856d175e273445a41a1816601dc481805d046a23ac4b4887312aa0f0412788b4814301740598077120625fc12188eb01420f0c04e83ed03650286059807700ba25fc55a81111305017603b80b31206017404cc09d137a2b4202ec05d00ee02cc481809912320fcc5ab89950f16261423d4099813202cc44b80bd00ee240c20b80f700ba15ac28e89d9014203c44b787fb051609442e48227058604940d0809d06a206ee36d8c38834302cc04c805d082e225c07b80a1017a15ac28e89d901e21fec128896f0516172411381250f761ff43ab82c3043221d44b488730ee60b6c47584a706620bcc17883c50c9a189c30b83af116a12cc534806d02af16c40918d4f0afa1c042814125851608640598897052a0e1c05e841701ee15ac28e887512d221cc4aa83e507da0fdc1fa81a114d20274084813702b2055c3b982db116a0adc4758093063a02dc04a85b117ca1c1c2be87410e9e0a1c2fb86ef0fd61d5c41982f51b4a1b12050c05d01320494059897f014206ce754809c814302cc44b8099017a105c07b805d0ad6147443a836901420684208840f094e2a3a050c0b312fe017404c80771206225c05e841701ee14742b589d901410496059897f112e02f403b8903082e03dc2b5851d13b20f941f6809d06d20684050c10d1e561fec3b988ea8133026405980771206234419b838f1475026605988d1066e0fd404c87f1101220e405040f188a606ea050c87312aa19342f884b5097e19442e1859a81330fd41fb8077016623444818417112e03dc2c9896910e625544cf830f01e23dfc62e405d80ee02cc48180bd082e225c07b859312d221cc0928099036622d402e891916ae263c050405d81ee15b428e8109154235741038d5b10ea3744341816f026a0e5c03180650ff60174189824d07b906ce04c80b313061a2403b890303ea02f40d98099024a02cc4c1868900ee240c44b841701ee14744b4887312aa0a7c356853d13b20a4c176809d14a22b42176c41701ee147443a8411081e129c049806502da05bc1cb80d5021a32243fd831d1b850a4e20b80f70a3a276414980d5021a32243fd831d051609447ab8a68853f207c41589f9133e1db4736841f10d23db2149cd77034107d648c8a7716ad06ce059898303663c5c56541bb821a13e20d9c0b301323c544c14099824a02cc44b841701ee02f428e83e507da0fcc04e891906d2026445a8d5b02121a0a04cc0b307ca04941f6809d112e0fcc48c836900ee240c4c1841701ee02f428e896910e6255404c853d13b2068406a810d06fe1fec4ca8773104a136a0d0c51d0d06198c279409987ea0fdc1f983ed175e0a4c40f882b06a60d544cf876d0e660dfc43480ef0e562f947b686dd084a1c5c04c81bb02fe0682092c0b313061a2403b8903112e105c07b80bd0a3a13642c9896910e625544688125036625fc0f288b516fa14dc084856d013a2b2c35684f91436123c22784d117ea0f0430088eb0abe161c18841e58d120c3c4c541b3816623444c180b300ee06444814187807a10ea092c3ed013a02cc1fa83f700ee23444c18903112e105c07b859312d221cc4aa833701e220ac5658e1d1cee188c4758acd0e7a288c02c81e5165903c61fa83f7133e1d34187829f084902f605980bf12e902863c4877110622b7420f881701420c140d940b380ee105c059812501e202f40c385f901ee2a1c2fc8a9503ea17e454a82ed12360fcc3dd8787130a2b74476831d1c1609dc6ab881685db17e45a18661152a1a2417683f317f2106a176c5f905f2235c12e85e90c222b2c6a2881f063a26cc6b08e0a83eb23bc48283f30d121eec6f5878704ee2b7418e83311c1623520c3c077016603c405e81f5082e03dc09281870d9e358c111c223117a0fcc3dd8787083e26140e988b90c6e265c34d869d11f5088e19b8821186e02741e1869f14f2265c30886350c5e192463588090e361db4715418780ee02cc07880bd03ea105c092822311a60bb443c841701ee)) (q (ReplayFast.packedGroup 6 0x2a6054851102820b3417c8db481533c1428884d90152063c78f40a996be23fc0548511077a07840ca81c0839323340f7858303910c261f6882d1f090be641682ed9d922452166c3f3049b2d7c48a423f8d4627520c7cf05031e00fc176886b129a0c3c02d879f0f8a1fc4415845f15962ebc24581570abe07ee2e185f0831f0bb40c78ba710d6233402d81828383107c3c3878b0e421d1c78988cd11fe016c1dd8f771a6906561f28ba711fe233432083bb0246239c1948c6d00b62de20a4c099017a146c0ca85f9152a07040a4402587ea0fdc5f2802510562b2c2a8873d0c5a288a0e0c05d03f60fb40e041fb8d121b1c41c883113f2267c4dc841b083e1074565890f1216213c0ec888b0a2238920e0c05d07e6243c485884f05f2235c12e824d114207840e08d45084a18446af85bb0bd107061fa83f70381065602e819503f60272110c1e101ca3202101c35107da1a243c387890ef627e44c789b9075a2e4c4e08acb150206f429880d9040507ee1f68220832b017411080bd00ba05240fd83a90b260fcc45e85a7032a093446b41fb80ba07ec110c689186a1b1c4638843118620e44188511133e26e4712841f083a2b2c0ec888a83f70ea42c9805d03f609341fa83f705f222e446e884711c20cdc18781330a22202424341fb870e06561fa84d90d1206543c38789136627e44c789b91846329c3628acb175e3874311852b0f46157c3a080e506f219641a985f30312051c143419587ea0fdc0ca88c71086230c44d81e1084a070619d8be50e0e1ca407281e10a2238944458acb103e20ac75f8025024e05fa0cac689066e27bc67c81670e46351445386230c2a0c3c710882b107235c20a4c0bd0a36026402e81490bf22a540ca809d038207ec4778689175a2ff20fdc51b0bf22a540a08a26832b065428d85f9152a07ec47741bb825a06ea0fdc3f30d121b1c41c899f15ba107c19881e111aa0f0444f41958a3617e454a826106c60eec1c28d8d0c2206520d3c1e116050656344844d07e637f20a4c149013a065461b88ba832b02741f6868900ba069c24286c707a620e444d899f16ed05260a48195065506ee4d78275037506563448195117a0fcc3638839133e2b7419889e2832b169c4108220829301740a488bb1e2219d402d83690d1230d41f28195074209dc09182a50e86144475f41498cea0da41dd8485029209dc1cf83e51e3d052602e805b066e0a943a3878b13de169c38140a9815223fa05ec09900ba02f404e83ed029201e44a4895d061105260a081fb029102f605e8079047e0b3418c8e3f12250c662fc80790d1219d44f58deb11ca09dc12e8434859b17e403c894912ba219c1f283f307ee0fd4489867506d22a541cf83a10a0a09dc0918e251d7e17dc40f82cd026508fe03c88cb047e3c7a187c99f0eda33e45f2824f99863b9c06c8782830707840728da116ea055411d8182847f01e4465805b16b2239420c807912922574433824e83f71a2403c88fd03f626320a4c0bf1e3e232a05ec07911fa0eec17c88e481432d7c4be4099814202f44c0805d0132091c1198149013a1a541f6887712b225b43638839133e1db46228a17195a15020a4c0a1017a260404c824311da017411f814885eb0394420427d984e07840728a30829321dc4ac896d078222dc0f080e50292107c41c87890d8e263c50a423f8132090c476824710ee25644b6805d07ca0fcc1fb83f5049a246c45b867506d203941cf8277157a1fc44cf876d096e0de204cc05d013208fc48d83f3069e2f745ab423f8cea0da479588ed078222dc072823f06fe0f947398762849b0fb41e0809c82230fdc1fa8c60814302f4050805d049a044413e88cf1e5e19d4438896512a21a2402e81410a360c2417c809d11d20da475882f507ca10446f5809304ee31c4510834309a63a2a17ac3690a220f041d088b30246078407282ef9d7e1c740a742ed8d12329c4b0883703de2c6216cc0e505a90446126811085ab055469b871c853f0fd46558be506e22dca149c33b097e37e213ec91717b238fa126c0bd049a09f201fc583007d09f602e85111e3e017402d896512a221bc14a83ed07ee0fd404e827d047623241e088b303c203940aa8b7503071c841b8878b030509f602d89651b4222cc1e0801d11d109360c880bc847f07840728a8b083d02f605e890513022cdc4d987eb0ffa20cc7948c3916b90776580815280e3016c514827d083a2bfc48f87870f161a4c4d78747047e01c2071c329165902f6047890100ba028405e88cf1e5e1444344814101c6245c5ec812d0d8e20e441b87790f8606ee6fb8b3e81c7146c438867506c22d041f483bb01c6045c0818478817b017402d85110d1206ec4bc81ef0b0602f4314891707ca1904091815316f21c8419487d111d2273c4dd41bb80ba016c28881bb116607745ec83d313d623a20eec51b1bb6198c02e842f08b106ee0f081bb122e2f640968afe837719d419b8b8113dd068613a8588831f2e9c4a641578a56133427d412587e638fa067ccc306e235d205ec3f3025a16fa059c62b10a5028603c897300f2023c4bb407781fa36c202ec0b3112e01dc481841701ee02f428e80a1019e15ac07881f50b9206ec468805d013a06841f6869506a2246409283d9187222d441c899f0eda1e0420f83ad031e2682092c0b300ba) (ReplayFast.packedGroup 6 0x28602d803f066e311c3c3878b13f21d1c63c8b7b12f1026603880790d2a1b3c04c88bb1196146c2b580a103a616cc2be86c91072267c3b68985138222e406a85228143146c640813101aa148c464409980e2016c04c85110ad6146c3678695066e02840e985b30afa30fc364409980f223f457d897280e301c428881c900e214441eb805b0d2a31b419b842303ba1e1c3c589f90e421d1c69a812d1e0501c604c83d7048a01c405440b59d922282054c89b162222f2038c2450a221a5402d83371a3602840f088b3107e229c450812d00e102862b5851b0d9e108c3c3878b13f21c8436481550afa03542d985af15ce125405a84c281331a5403c8eab12e5023e0728b38809f023c1df80a10a22013a01fc03f11fd013e1e283c318da107c3c3878b13f21c8413c8cbb009e026446488cf1136030c466404f809e282a050c69f0d9e146c05086630bfa19f2047c3bf00f2232c04788fc807f07bc1ac4025800601741f283ed07e60274012803f1d42105c03c80a902fe0494126817d8d3e1b3c1e289970786228430888d703c20cc46bf4125882e01e4054817f0bf21a7c0a0867506d20f145848eb11c5a2a541d0818318da049428280cf0246364c17480e5029e0ec438f82e1131e05f4114837e82ff244c04f86cf1c5900fe02e800307da02741f9818f117a05fc01f8914833719842f3417f80ba000c1f6809d1d42063c1f9802502a605fc367851b0445063e1f980251d42054c0bf869f028219d41b483c503063c1419b851100b6346c5af833718da21ac4a688b101ca3bec58f8021045a0a7a0c1c6cf0a3615ac4cb867d0c6a18bc2eb88ad13ca1e120bfc69f11de19d41b486d90d9e146c2b589970cfa31fc26885d882a701e446588fd078a0f0c45788e503c203945fb40c18a32039459c837f00ae1dac3b487d5134628ac4c48c99184902a605488fc804b0f141f98ea1004a02a41fa81490181030e2c180e516720dfc028876b0ed22c1c3ea89a3029e030c4c385a5024e10e422d85d2818331b428880cf018204420a4c51b0491049636781118786037e5af88e681830cc421280210f161c8406040cf96be22c2060c0e51df605540a78243045e015c4a88965195502a6477867516be23fc3678d90804b3a8403c88fd12e6219c4ae89490a220f1445785bd004a078416c4099866e0262050c6cf11c5026602d8c6d084a2cb43c5823d10361c844bc80e51b2d023e4b9823d1196016c28883c51b4222ba027c8bb1202016c05440038132000c48c83f300ba260c0928903011e23ac02787870142107a047c3f313d5013e28881ba803b045c08187fa8007026402e85110006260c344896910e62554631841f083a07643638831106e26e43e18acb175e123c0ab8e1e8007026402e83ed013a260c4b4887312aa037c4ba801d12062d7c00188eb159a14440f080e5004a2dd432c82d4804b03940f0805100ae0a7c1a985c506f234dc3b140038a220fd4001808f009e1db401281eb1636330c120822f0221009637e80030a22362c012404f8f8a20ac5d78157009d00961fa899f0dfa10940a9832f17ca0094655408f800614441fa805100ae2f940128cab02221b843b184cf19c900961b88689045e17141bb80cf132a1334412804e800714440f080e5000605545ba8da10e420d4c120878b1ef20a7a001c0e503c20fd41fb83ed0d12014402b8be50e160a7c012872d000608bc2e2817f099a033a00ec08f0132007402e851107da02741b483e504c20ef41c288b501aa045c08181e10ff629a409182ee803b02644c1801d013a0fb402e88d10d1225a44398955018223ac0a488b507a6240c0c78c6906462c6c53b824e829301741f68689022b27fc59240c187da1a244ff8bec809f2b2c5d78551091e157a011c7b109c5007604c88d1130625a44398955003a030448181e5116a01744b4887312aa008c5fd8c1506221c543c4835306aa161c07489b90dd2013c56540c181320dcc1d480c10132260c3448216809f18b430d87a8803b0264468804f12060174439896912aa0fd41fb805b0a22060c45a802300ba02644c1890311a2016c439896912aa14440c1801c809f02641dd88eb077a013c45a40ff8d4220ba027c32901320174288805b130625a4439895503c22de421281270f121e2c3ac89b90e421d1c0aa804f15962ebc2a8873d0c5a066c3d486e904560a7410f82f081c715142648bba811f02644bf8099011e260a05ec243016502a611c80e2814307846334099815202840548099017a01e44bb851b0bf22a5448d805d025a0c9c03c89770a3617e454a851112360fcc0dd87870282197413b898d120a261413e88ec817b02a402e88d3017a246c76488d2817b02a402e8c37013a144402d80bd120a03fc19b87bb0f0e107207fc511066e016c43b895912da0fdc1fa8b1f17ca03fc6c08cdf04763b9c65580d91d7e1c740a840ff8e861d1c4d98801090d02f619b8675077a28dc62088b68153026402e80bd029202a4101809d03820fb441683ed0bf224541ab8125167e23fc4d782610f0e2ddc4588777022a03fc1c283650031080e0e08b5f028224541f9812d024a23fc4c6820304ee3c843c34203877a2d320e0c4171a1506562fc8a9504c234742778117020610fc2f540a9829202f402e80a9061202720c7c22106a21a243c38ac90405))) (q (q (ReplayFast.packedGroup 6 0x5a40b5826b041a01a216aca13136d0b460c787b3104a35f215dc99d13722f4214dc3570f021de41c483ab04ee29fa0dec401075a06f436442798aca366a138c351139509be1b08aac849b17e45da418391b633444ed409f8d9e027a010c281121219d413b83610746048c5cd8807127a1ef44dc899d04fe09ec3ae84c70042016c02982990536221c0c1824d1281008614089090cea09dc1b083a302462e6c403893d0f7a267437a84c70041060e42b893109c2035468e826b04ae099c3fb88db0176189437086b105e61d44345868f05a1008627080d51a3a08a41338cd1054d000649f826f127a091401c8001004203f408487f704aa0f8a010c00112821a2412288f304de24f401088c101aa08a442b89351262221c1bf87630ed226544fc86f5104a2f5c16a8acb175e387419c8325114a188c2a48a230d8e070c362400184de24f401088c1048a23cc01c80d504520004443837f0ec61dac3b4827d160e1bd416a88a50232299c065893b0306146c2b58070800309c4137893d0042147c00082f10bca1784115867c84e309bc49e8021048a00e413880fd02121fdc12a83e30d9e0002138c26f127a0084460824511e60354114888706fe1dac3b48b070dea0b544528a6717e609e44a0426f80420914479803901aa08a42e6826f04e20bfc15d80f705e20b844a042f18b2615ac5f9824f0d850b86344861d0e4e2bc46968824857723cc06a811906fe0f644ca8941019b2094721402184520084128893d1e1224fc28d8249018334944a0402180721fdc080824511e60354114837f132a2094010894107c60974721893c804324fc01c87f7019a097417f83c3123a24f406a824511e608a41bf876d0202229415d802101810aee06a824511e608a41bf876b160e040445280fd110e032c15682bb0a3619e463882e08183030464642e19276363c48440c181aa0dfc3b189f90202229407e888710ae24c45f9837503c60302139cc191211033649f80d5048a23cc114837f0eda00e43fb8101114a09cc1ed80210d3e033417086c305df2d7c5f942e18bca0a7c27840218ad6008216cc67514210b5601c82290212040444387f717ae0954668427981aa0914479822906fe2654412876b160e00e439e82d51276155453386b3110e189407e827911b50b5612288f301aa08a41bf8995104a38743b486f50ec627e401c8857126a24c428d8acb0d122ebc312848f0a7a236c12a87f7019a03f406584f1110e177413e8bd70ce60ce4192842114461b1c200891c859b1b3c07b42bb84923c2214fc51b1e110a766c28289936a2cda13ec675121204b4111427984aa1fda127c65f049b334c07b42458452091401c81030fee095c12988db118233444b5893c848b040c52d423994de2fba115c6630ad613c2111c9b3135e0a044e942218d8a1b2c1838da4804324ec07b888703c61f64010421f806a0c3210bc1c70275080e25a84bf0d2d07be3e287f11b8107ae27a8b9f09e5079631889f083c318744b941dd8c3a37d20ecca81138627020e4c243159d07062de8ba2823f047c4d041bf90ba17b20dbca0d09cd06d6096876e836714e42c841a98f2a117a0d3ccdf054a09fc65541958a7a05f20c7c0e71a0905fe1a78351120d0176347805c82fb0d445c24155848608d44bc8e2d1199054e49483e7122905260da81be82632554439896917ea1204511412581da1a44285811f825a1d9208acbc511d504462ab8ef681bf1a3430940c3994e1a244b640a786ba255a050c289044d02662c085e880bb0d446ba89c0809f151467e403f801e001c401402587120e2c142828316a9008629e8b3a80070094010809d0006017401f88eb07b222d434a83ed022900fe0108a0f01390086012803f00060f0c1e288b500420094481805d01ca1c944754021804a00fc481805d00060f1445a83c311d625a4439895501ca078428883311df61094010822f0f1e0a7c02b84bf00d6029a01fc3bf00050096012800300ba00fc027809d0b5a037c1ec8c6d0aee31a2027c3c30b5a037a01fc03f014217e404c804f004a000c02e84170d9e146c2b584ad0cfa01c43318997143213c431a85e5018602741ed81a90b72130c05880b7023e0aea061c51b0d9e17e433e86631432035471680c3183a1b3c716817c81870f144778aa3113e14440968331034d028604c80250006017405080c3013a1a545328eab12f1033e6aa8b368187030c1e280ce81873cbc5af886b129a25841c088fe8143013c0a480028133000c01f804f0132009402e81410142263413b8049077e0f5c04e80a9049a3be44d78787169902a633a8b4103290286001803f009e00941df809d01320f5434a8f2f097a037a04cc6450291013e027803f004a000c02e841700f2026447e86cf014217e40bf84ad069e2cfc47289af08d1028603c88fd12e6028445783c5036502864a4895d10ce0e02027c03f0006013c32281b716be25c2027c025000601e44b983bf036500fe012800300ba013c01f809d186e01e44658f050d9e146c2b58071132e311431b8ce880e319a434d869d082500fe01f83c5113615dc1f5403f877e054c0388511007e02841e28c6c81430cdc02d8b29046a0442038c69f0d9e265c3088337140e1072027c0250006017402780710139026604f88fc80e301c404c85110142233425d85830df5) (ReplayFast.packedGroup 6 0x2dba0d7c979000624ec1e788e70772007c4928270805b1a6c01686c30c5e25e4001893b079e068614e88e6805b000c49d83cf11ce0f44458886b129a25841f486610cea24540168893077a0684466823506190686001893b07d606bc08e8978805b24541a78601000624ec435894d12c203941768511025a23345b981df07d625e412185bd13962104718802d14e61d8c2018283088a06821f5c62f0bf2179c2768a4287d3000c49d83cf11ce0f4445889b7112603941b783e912f1047608e87e887d3090c546436f81ca38a446682db846a3d3402d8be282bf1a541ff833681430dbc16d80a081730d1c05c4007800e057a16ac00705a906fe00381be830f001c0c340a9800e02a21f3c0071d250e960038c0686bb001c70c433b800e218217fc00708f1076e00383a48373001c6a6419b800e35e2049c0071969022e003843c8113001c2374081800e1d9a024c0070c79011e0038a3e808b001c049403f81ca2682008c57d0d99003e2a684470c3a0fdc329865705fd001e0088007001e0cec43a8011000e003c01f85211006012443a8011001e001c01f85211006020404580890a36290400187f70daa131c28281b907ea1fd4076835d12221f5c71485f91bc23b643e282290f9d00fe0088007001e0fac0228875007e0044003800f0daa38ec2fc87d708ae0fb41248d91100a2dbc59b861d0d1214f45c440458022003c0038875008e01140ed8a75100601261f487ca807f0f9c0cd861110ea06e402480450022001c007840f0a0a148428d803f101a000c42c86d5082221141fa884d01da0d745f788710c6a17e443c82bf063a3512208c01107ce21d429083e9007d103e0088007001e0fac044847107ce066c24c84a110ea1b542c885ae87ef111c289854d1e72115426f419b83360f9e0088007001e0cea0cdc3e7108a0044003800f03360fac43a851b0ad211c404486d50d0216445b784950b5d066e43a81b90022001c007880d098e0fb42828521007e000c42c86d507ea2134076835d17de2c3443884411c5217e40cd43f5800621640dc812d10ea0124022895b149621c4424862107df3b445a743ed8022003c003880d10ea0114023800310b229d471d803f0bf221c46b480ed01ce21341e487f287cf0044003800f07ce0faa1f4cec903710f9e0dc801107ce21d40228011000e011c0078a7506750f9e764803e874f12fc32641b990a20f9c43a81b903b621440088007001e30bc19dcb5f003106e60ed83e9109a0e9c1a88011001e001c40681b9067620f443a8047008a0044003800f14ea006477183d10fe50cee428804700920fa442683a70022003c003880d073a0f9423341db8022003c00383ea83730e9c43c800310b20fa4426868f10a201240228011000e011c007839d07ca21d40dc880d1d3221b453a8c03007d06e642c8851008e01241ce83e5074e0d44347804510b6218c0088007001e30bc00c833b1556160c3f98839106220dc54b878113721f0c3ea803f075a1aac356850f0a5a123c0dc84fd099e076c39743e990a2001c5178e88874f21440458089010201240088007008e003c562836907d20e9c20483eb80061fda1f4c85107cf19d443a42218e7a387475c898f04410f763478c968443051c3d141e7813611820ebc4bb00fe160c2a985a503ce075c110864c82bf301c0af8a6c81c71a3407143db8c4a38221dec51f0d09023e28c805b011d0ec634a8a24807b00f42f18e8a875f013437942398472251a1c7c54f14f506fe26884eb037d0e2e1d689dd0d550b3636882cc8713217467041bf8cda134c0df843c870318742e742f18b4e25020ccc68905e1036606c819886cf1a54164870c86bb04b43d7827517350d661a88b2685ef08d4196837d0eb60bda1aac2810be90cde19b86cd0cae31421a9c695075a2aec0b9817517d10d0e2998d4882b73a2c27a800902b50cee4098ab910610cde65286cc865f0d9c081853e85eb04b417a432b88fe005c0068015087610f4278432984fe17da193c33905490c8e1918f090ad61b3c03886c30c6a18bc2ef86c115b2306a191ca451e110c6631c863118350c461a787f8861f0ddc1bf835101ca132a186c281069e0ddc3b18769135e26cc37a8af7071a17d45758405080604bc2e28ec68613359c6f042d185a22292183c3bd114908fe350823e85ff2cf435442f9952a05ae764890881f703ec0b5893c81f703ec4a08689004224e428f810f10b2378c3c688db11821894178c32d140905ae07d894102d6242401089390a3e043c42c8e430c3a207c4d985bd181a3a3474988c082d703ec4a080211272043c42c86751ac6347450982291cb9056e01a815a81f7008449c810f095e03da010c0f7004225040b580fb19a500860b582f10a4203ec5a18689118200842ad88a507a6236c6688625140900860b582f101f614845a188c1175e207c41389b30a1200842fb42f19d3224ea170c339064a288a11bce43052e37a20b5c93d02d603dc29082371282334c3328ccd070908de49e861d19e6390a0b5c0d507e224f207dc4d90cea2424332852110ae24d44988bcf0a12230414085f708161fc43f487ef024604bc3c0899d0f8630042c3816b01aa041c07d810b114a1fdc10c8f4512820efc1ea891d11b60ff41ab8695046e0eac37082c90f461564313844300de32dc382416b870a)) (q (ReplayFast.packedGroup 6 0x65e25584a90b3a32cc0cb88ab07a20ce20cbc19706f10ce62c9829a86631a5449142e78be217dc32c8ba48537000c78442939e9a2302116c67504e5088636386c508062eda016c3fd0535009e009800b023100161498003127600141988928800b00b400288cd12c22534435868f06a2009c3b18769132a1dec4fc87ed104a387435686ab0c460dd436281bd0a560b841d38cfa821714442304027800a23340168ad1045a27040138961129a21ac085822101ba1ffc4188375189e10044548339074d042e08582e900060b9a110c9b9044103d63c18ee701ea168a00ccb6900310b9e691893a82bb0e94146815d14d90b6607986a48327111c27286570701001617388b1005a0d8c494868f052a2534435800511fe0d445cc89710326207c415836f13661db41fe83ff13822b4448a80e501de037444982d912f208cc39f8abc85b325ec16ac5f905b1064e01682e711620d8c494810b000624ec1a08a8113261cf475c8e1d1c8618444bc825d032610041ff8cfb012a25ec12685f91c161ce40f282d483270d443478c4f10721db43c089c103260eb21b7c68f1bf50d8e001893b06630ed408542e78216000c1e6893a819b265406642d585ce0c02152c36d1e9d042e085829391fe0016002897a84bf18ac347855b169108763d282a500aa1bda0d0c20b19b106661b08a6d14c60e940408b6d02c9042e4bd810b122a19d401688e7129a21ac0d08979033214140c24199805a18945a181991199061631286891596351440f8d3f06420ccc4d98719096a361a0a9c0f30ab62e12085c34f005a239c312810b12f6054c4bc8adb1395054e0168625069e054c56d837682a7224c0168625069e08a411a88cd0bf22b2c40f882b135e1db41bc8c1301ca25c44588777179a3aca085c97b005a239c312810b119a2b6c5ce410b82160fcc01688e70c4a042c1a786a712c221ac49d815312f217e41fe8689159610142018929103e20ac41289f90eda1b142c3837706f208a4120822f01aa06144b884c701c21e9c5b088a90aae0ccc25c86ae830b284428f866314fa13cc0c2863f076e11ca0a9c2431a4a00b2085c8e7005a1a243128dfc820f1bfc40f40f7903e0a5c30f40a9826e0d0a00cc6f106f900160548893000a0d940098019119a097c1c2810f12e200b408388b10ab6002c07b85c90bf226b207bc971005a25e430e8dd7169d00661f4836e800b02a444983eb149200644a28363003e042c68e89150cca00b4002897905aa25c43d588cd0b4e00b44738cf7078e156c56b893a800b02a444983eb149200644a286650216347400d83310d0200141e3843111ce03dc0b780631199001605483eb1126292400c810b1a3a25141a68363003e0a4c458802d0d1e1c9c41287df1056267c40f877b0c3a006c1b986a710d6253449d83df02a60ba41c583ab02ea28ec71b821d00090a4e016868f0e4e207c3bd861d10d625840c683c919ee24ec0a982931ade0e2c1d581b1058a1cd2198c02d0c3a02a444983eb149200644a28363003e1a3c282851f12e2111c698855b116233dc1e4893b0662281207bc32d122a00b430e80a9112621ac4a689610d122b2c07b8c77168a207c1d983c90cb2170425f877b003e22c41fe835287d70fac4bc802d045234921f5c0a9112600b42e6826104d632f4466801907d6245407b83b3003e0fd61fe83ed8d121894196859887d719d409a8c64815302a44b8800312760f1c473802d079222c434486250ab62acc0c7424b8cea2d02054c0a912f2000c49d824b02960f1c473424b805a1874001893b0d1221ac4b083b3078e351c5658e83003e239c1998321103e08c44d989f9157a1b1c72486c5050e070c12540a9828200b41f580a9131a245413b800312760ecc344801f07fa37aa1f5c36f119a0fa601683c711ce18941968d45005b00b41b7c003127500b64be8be1005a25ea023c10d008d061e0c38e9485e7029c1a942ed8d7e10ca0f8c081009106d62018b91102d06be040843282e310b419d8155826e0e7203cc137008900b64be802d12e2055403c8bf282ab00b44b88079005a25f449d897102aa25e41e788e7098e0ee400f85bd06b21f6c6c24155927634cc4b881710a7a24ec1a88155112603b41e783d10d82239c45881af045208d4466836f0bf229f20d7ceed06f905564b881b506a214f44358961035e0df40aa83cf11cd06d607983d1116106be28484c70d2a0d443b1876b04ea202c3db8c0109be27ec2c3885482ab08a411a8155119a38a42fc81f082e324ec435894d0772007c1a881af0d860f3c1e8861111ce22c407981710bf2233411a832d05ee0df4037806b0ec61da413a875d05e60b141648bb7180105c61dc801f0d8618bc31a8a5707a222c434a8351191e24541fe8b2f0d0a198c28283370afa14ec0b883ad0efe26546cc41af92760ee400f865f0d3a1a6c52b83cf09020f4447388b106a238a4466823501e60df43b5879d0ec626cc13a886b129a1a042828c0103f60ca45db8059097e1182016c97d000624ec722802d0b420f3c47381af04e2224c0da8e29119a016c11a83d1116203941968c491e9906d6001893b005a16840d7827111260f3c47383b9003e0d44435894d12c219d41e889150a2222c41fe812d01ca3c2c0da8d0f17be1dc40ef828300a21df41a942718a3e26dc1de8071111e) (q (ReplayFast.packedGroup 6 0x199c263850909c611042ff85e68113022446840bf8012004c136408987960a441e783d1090201c401182290d3a1a6c34f86870cbe19ac1318251011202ec04e897511d6240c45a835101e60df43b187690ef626cc05f83e507fa302c48c40bf80f621cc4aa83ad0756029c0b98177058a0b24098899900d611241d740b9995e131c6588bb6802f0d5c1fe828117e1003634d869d0046178431a8015001a005c0388815017e1fdc05c8c7f1662058a05cc0230cbe1a7434d8635001a005c31b86b506e609b47148b2a813f1b4404f40238172008c001807103e2095e211893883e3008c0f886670d7217b422086b701721a7c04e83510006197c19a88c107a2095c44d4335804607c433386b90bda110435b869f013a000c32f833508420d2444388a51a560f643a2818286930f441e7887b113a34ac11a832d0e8a2f5a19ac44106a2095e079868104ae1ee43b6837884af14140798a4e83e302e434e8667165617fc2f440b980461a7c04e80710d3a1a1c32f866703e2095c4ba8b2b0522255443985ed0902128c220849509360ab41e888b5079e03cc47580b912320ff44c5807b06a21db43c0837d075a0eac053824102ee05d45ad40b992ea03cc43989550d0e02e444b851716be0cd441886c50afa14941f9433580f60d444c7899d06fa0cd45868241045e195c26489990592185c38442ad96be038212bc6d11c5107c6001869d0d36199c12b402380061a7434d865f0cce1a9c01181f10796095e49f8c1b0bf22c2a0f8ca391c52240a011c00300e21a7432f86670d4e07c412b8a3911fa31fc479890311760f442f6889f0882008c340425787961a7c04e8003118226a448441f1800607c41e5893f000601c434e869b0cce347435c83cb07ae20442f6824f1836114408d41f1800601c434e86670d4e28e447e8c7f11e6240c45d83d10bda28d444f844100472d7c28282991102016c07384c7004502e605c865f0cd607c2047c08d069101c634e869b0cce2754156869b0d3a27543348435011e15cc27b842500e2095c081808880e301c420e408f8d361a744ea843500e2005400b80030fee023c1e58c1e886b1a7434d8669007200342b984f6885f000c60d40718d361a744ea866700e21ae42f34119831a0462038c69b0d3a27543338071055b1ae42f640718bf21a6c1318251055a0984217847500e110be34d847504521a6c34e89d50cd213dc06a869f0cbe19ac481809d112e1fec06383a312320dfc1fe8763135e3c2a038c07104f32d7c173408f885e10940478278885f0f4421288b484f30dcc13c408f831a0dcc0a0842f011e2342217c69b0d3a27543348667053613dc3c280270c6a17b401c83cf04d9023e34d869d13aa199c0f1842f0bda08a4047442f8d3a2caa212cb5f053608ac03844238846050446583d1115e2f2c16d8eb488470dcc13c889112ea197c36884218d02107e5af829884f31a6c32f841d0da226dc13c807116be08aa20ec69b0d3a27542ff869d0d36199c2f385eb0c6a18dc00b89fc83e70f4c0f4c00311b5025e100804480f7025c4ae8509012e257403d896d0d122c3a04bcb5f03d225a4124809683d301ec4b681e903e625921c5c20f02d107a64b4807b045628d451981e9121d01ee03d88f900060f2c49a42718d1e0e2a0dec6950379082e36882708173082c05c441b8536257a10ac593042910662c985268827164c2c740058b6e0012208c5b10009103e2da800487ef16cc00243f38b5e00121f5c5b90009083610680048423084400241ff83fe0012100c20100090fa62b1800487bf158400243a78b560012107c20f00090e362c6800486df15a400243638ade00121aac56d0009081e1038004866315c400242fb8b520012173c51d00090a6e2b580048533148400242498daa0012115c51b00090826104800483831b3c00240e18da60012061cb2f0cfe1b3c14d407d8daa01f203dc9690382030c463807b12ca17e400180e1126901ee03d81f3895207ca061c07b0d12030c41c88350eda1f1c173872281871a9c06141c1838201f20f9c61d0afd070644681f3038201ec4b484ab0a0a146c4ae800301da300449a8af50f8a156c3b688ab138206aa0f9c9690daa025a0e0c969012e28d4487834f038107a646382810bee1fac41980c28383223425581e91c7617e40e0896483d3223409684ab118e0a04711838d0a061dd432b87c706a901ee03d81e90a2222320f4c96903d207cc24f809683e707a403d850512da07cc284895c83e725a4367856b136e198c32f822b111e11b20f4c07b0a1a001204bc003126901ee4b6809712ba01ec4638969095607cc4b285f903d2223400189350da2323c48787d3069e0bec3e241f3895216f42238dc483d325a44b6809712ba01ec46385f9150e0a6c4b485f901c3127c03ecb5f000901ee4b4894300fa01ec42f84ab09521f4c26387c50f8209d43b6879b0f8e1fb43e681e9171a11842fb85f1111a1124140827b05321964487837b0cea03cc07084dd19a61b8c00287370b3e36ac0f941e9895612a402d84610f2a065e13a89b31b81025e4b68197000a25a428d84ab000624d41dc8c2f1246243c04b8281118e290c2fc8248832f25b42c981970f9a27e4198419792da32cc1b1819706a202741e283b9115607a449a43638ec627e44b6859306630a6c65383b90661) (ReplayFast.packedGroup 6 0x92434040638ff609442fd403b800e05bc01c81350452018c070824913061fec692825112fd00ae53683a5005605b40038a6d074a00ac0b280d50a0a107c4aa887316be0b9c4ba803b073a09dc1548edf086625fc070825d13060614475403b883e2d7c1738975098e001c53683a50056059443989550a0a035411483e50102102404a809d07e225fc130825d04a2240c4758b9706a222d41be87630ed61dec3db8e3305e500ae00382ab00ca02041ce400782aa01e4050816d16be0a64173897502aa001c03c803b023a02840b2816d0a0a2d7c14c82e7020a102404083e501aa0a2c13b84c712aa21cc7b18b97013a240c45a86950bee0d443f887e90eda1e044ce871306fa0eb42718cb10b8a170c015816682bb1e9c302410581aa09dc21983a1056204144bf8edf12e90416330810482ab047403c800700ca0abc0d740a1823a0a3400380a0823b001c18a833b084e0552050c137072e2b8c0224079854e0572031c0a10865001e003806305160a3403c80d516be0924070825f064d0286372833a80f30e940d0807902d1018e0b882b700ca02041ce8137008a056401d8049070a04d433a86630cc2018c00387fb0142089c16982dd023a0ab44c1411d91d61a9c1f080d312ea07ac12c40d390e625542848184800f2d7c003850500760a6417380e112ea260c34481b30f5e04740b08277051a0a2c20581230742198c15980d503320594481806301e61fec06988b4856725d42638bef09c225fc2ad88b516ca059432d82b31db105860b8839d02c20ada08ec3e5010210b46f5806513bd04166a98ed8807719bc1b583f5020a0adc160815d072a0e4c219816d02ca19ec01d811d0bda0aec193c07712e90aee35e80d504bf2d945df898283b7156c15d411d8cf617ea01dc03b0371041619d81fd07ea04dc0b280d50dca19940ed82b10cde04740868105007617ac1b085050cca076c158834106d20c9c478890111aa23f444f825f120a2cbc48143278cca076c158827706820da41fc892b0d2a0c9c418897f09ae0a62193c9b912fe0da43328b2f064d0fe61b4834d157a16f43f487dd1b0a236447286951925047633281db056209dc1a0836b06da0d8433781b90fea1e4c2f587d7023a2af21fac66507ea0abc0ed43f580ca02040ae843300c62d7c124896e86f7240c04e89831e2e203a19fc0f304710c9e4c0892b07ba23a218ac2b702ba01940d7430789f23b04058816e83ff08340ff80448117134c04542fd899e04bc27e42db9c7a0ecc18342a7867e0e920a8c3d1113d053e1df83cb1239008e0a7802302a108ee47783c9114103e611d80e916a5015602a832681a704d407c831501a60112014c02b00520dfa151c29b0d8506ce4d98ebf0f76254c2fb412981520a8c489812911ca06cc46583b3124e0f2c1fa8976836725d44ad81b2854725d40018939036604a44728e2d11960cb41e5857b12ed04e62068139073909ae1b186c28367000c49c81b3079625da12bc6471402313a0d9c973025223940d989271b3e0f720d9c003076624e20b3c17502ee1142094c003078e24e2092c2010157084402240a9800624e204dc68f138902261f48363085d01ce04180a880e302c4002405981ca0b6a029c35106f21d8c4d7812915622cfc09289e107f2008e04d81f68043131c28484e0801b197c044800d002f17e4061400d8006014c47b80590112000c011805300e20084443851700b6099c668826b0d361a74217869f003e0034114865f0cd6005c48486b70d760f5c5af8c8f0bc602fc3a187950542042c13b84b31d2e12940d980730156103a05fc65f0cd626cc75f8cd70bed01c61e5805280b3014c00180711219014e001807100a6095c47e40538112000c038865f00a6016446088f3013e19fc011808900061a7c34d869d085e00342f180bf05fa0f6425288a5096603cc127873b110e1dac02d879d021502fe34d869d085e2d7c1b14059879e014e34f8089003e000c01182290cbe19ac35380bf00a628e446a88bb065a0164210888080b3050402d801711de288413b85f7170e0a82029c023017e000c02984551181014e0448071013e1a7c00f802304521a1c32f866b07a20a9c1a8868100a6059c079837d00b21d8a0b3c41f10f501663408351159226cc5af829910760c346b0805880a703b41a8837b0ed21bd43b58b070ec626bc02d82a304ee09ec0298166854f0d4444d80f306fa1d8c13a89b31ac2108443e8a211bc222f20b3c89d01e6108443f805b0a2e054409183a31522235a02cca211105014e57e87690dea0d443b18ac90ef626bc548842106a20cb45eb8167054e21ec441805900a60e7c1f2835288ab0224001869f003e0d44011822919a2325412788868113022410ec003127d01ee03d821c85e701ec17941d780f6075a186c07b06190b8603d82e086a701ec1a941a780f6069a228c07b1331009603d8024887301ec21c440780f6101a19ec07b0679113e03d8e38889b01ec630443f80f632aa0fbc07b03ed10f603d8cce887701ec511443580f6157a212c07b19d5108e03d846a883b01ec3d443af80f61c3a1a4c07b0e150cd603d8706852301ec3d1426d80f61bda131c07b16c107c603d8b6282c701ec5aa41319e3225d2044c0710796240c34f809d06a2008c11483d1116a25d4079837d0ed61edc0448295001a))))) (q (q (q (ReplayFast.packedGroup 6 0x4941e883b907ca0e641c98081116a02740728695007600e44bf800d0d862cac26886730bae176c1604031912e00c41da816111d500c64818897013a0d4401888b500ae187c40f40579c3a3ae439e895510e6187c3ca85f70fe21fac3c0883306ea06f421d84bf00ae042a018c61f103e0f741e688ea805f240c44b802f1306142c076887312aa038c01888b5079a23ac0d5862501da05a41ee83ff0802209441387b30fda26fc2ab80610876019e199864880c3170c1b340318d12397a017cd33051a00c41f2802e8063240c1a8889701da0a3413b887312aa00bc040809507a20f3c45a88eb00ce090411783530efe1fac2fb402f96be009e0708165012e10ca00ac11d043a028408d802712ea240c098802f002a020444b803107ca102404e83cf11d60254030806792060d44439895506fa1d8c3b583d10ef622d4179806d08920144376406191a2047410e811b1206009c4ba80a1026200bc00a88970062145c1f28409013a1a541a88081012a21cc4aa8229056e02b405883cf11d609045af80e107a222d4179877f0efa1ecc41886cd0afa103c030853d0cae3bd2030c4c70f4d00c6204809d07ca145c4c18169189e23ac41881db0301005644b850b098e00541da809d079e260c1e68b47116900561cf84c7112e142c501890310e625544758031035e00540e9853d1dea0f441dc87af0f7222d404e83590eda1ccc2e285c3172a06940cf824100de059a025ce59116900c64c180d311d5005632f8663073a240c0d781c7042e0ee421886c3013a004c475803b12fe0054317853b05ca12c4209831b015500be08d802712060284098897511a2087408e88970cde0db41b4836b12de3a040c3851700c202041ce80670bf62f5415b85ed009600c4017813705d2053435e8104829b1844091809d1306264c41586fd029a074c1f081ad0396062c238847d0c7d04de468811d043a0db41b5896f030e046c481802712ea02840988369013a3a0444b85170bf619bc5ea85ed0c2223ac31b89830d1e2d242ad818080c325bc1a6817300c225fc11485bd088e29ca033c53d112e25d4098851706da0dac4b781871d020da404e866f00ce260c34785fb17aa17b43088b4880cf0e741b6821705d9009e08d88d1043a04740508897004e260c09b81a100ce0db4338839d042e10cc17680e107a210640c24067873a0e7c331865f035e071c10b804518de002452f8067056e07ac070829b054639f424e8f4a83d7071c1e88214835f0ab421941a1912e04dc4c18b5f02c905ce1b6896f17aa01820b2c21101c210ca09bc98312062d7c204809d0d2a02041f2821101c20f441e788b511d6039401c82b7057e00ec4bf800d0bc20a8a01cc29b01620fac20785050afa0cda013c11b11a2087420b811d0142225c439895502ca23ac01383e50102102404a809d0d1204dc01c82110856068420783eb0afa14140b9812b02be0cf40998dbf18a5068615e80b1148e17ea01cc8eb007215540c041378a7a102404e8a8118b2207a01cc09d15022a9c40f402782ca23ac4818897073a048c013839f0ce225bc12d82b7009600c401a803909ea14140f5813703030f3445a413781ca04da013c90302ca23ac1da809d06a20e7444b8663079a22d40728171004e06840f584f5088206bc0c041eb85f60e9c21941af8882012c44b81a98a2206620d0c39d004e240c44b88b501ca0ed404e8351030a13dc2208181009614140ccc1b30351060615b822904ba1be44bf4027804e031c3fd825b0301061623b899109e505ce3478e610a0105c62878e0682d32a7c1ee4165912e058643989550a22061209dc43304120f8208dc8d1043a046c09cc26112fe08a46928a54823708741b088d1023a028415b813b070a00744ba83cb1306225c3738ae90062046c09c80c714da0e7428584c7031e01141f287af015a02c413a89f90856149427d881302b315f4002413b843a0d8446880a10026002c5a08661044e0f1c1c283b30792046c0ac82e3011a04ec53641598016004c08e88d1043a0adc15c847d0c120564534840d010210a42158591016217ec5af8bc909de00120acc11d11a20adc050813b0106019a0aac5cb0c1a19ca09bc1e31c2235f208ec31d0142225c468821d06820cec1a388eb081a04dc481815502720e7409181cf038e14440ac8e970cc204720acc8970a2219bc08ec11d16be3afc07087db1b0a25fc5ea81591d82130c31a85ec82b3103c002829b0a4905561a088eb068e0cec18e827705520ac40aa866f12de04745af80e1040217dc3f487dd1b0a25fc2f485eb15be1b04760852507d50556206811d16be038410085f70fd21f746c2897f02aa3b0426186350bdd05560aa83a114fa1b04595838d081d055609181cf0816103c14d8974826f234410e834111d60c741e5811d8af6260a00ec01d1a3900e64b7881d00720602082c2170865028646880070439005631a862f0029018e0bb817308750126032820d02d900ee1a88a5c8067083c173816e80571b4434040078092001c01982290056048c282813517aa25fc01d827912e9012620f803280772e6c7138c4c806700cc01d8b5f041d00ce0158135000e08a40198065056a05640408a9512de1fec02482510cc625fc7458edb12e900ee5af816f005604dc19d803b072e0e6c15f8007007200ac09a806300f3) (ReplayFast.packedGroup 6 0x145c47a884b0b0e162c05d801b0bee1fa43f787c70f3a042c22f8483097e110422487eb010220d46274081801e2204093884b04c6048c34a867511ea0f941ff83a108760204337836d06d6181430887f504d2008a040c43b059610fa00dc12311ea09dc13d827f07460e741b6836b01021fd404a801b087d02ee02d85171d7e2e6c20587950f8209fc085845f0f8e120c25f8d8681732d7c00788810a2e000c479824911ea212c71685f91c5223bc3308de1025a1ef43e087bf081626743cd87c7106609dc141828501b617c40fd8af91d6623c4328825107fa1fd436680bb0b0e02e40f88ac080e33b2445d400f800623cc5af824911ea212c0078299041e1a1451a85f911de22ec1408bb101421fbc48287c3035a23f42058c01024615f40b68071068506b614d820a830b153435440eb813a378400188f30f7a267406d8905031e061206dc003077223ca027c447098e26743ee8bef09be013c1c080eb01b6155c21c415182a206b2007c299001d05460d7822b11fa0a6444089051ad2039c0a841af8b9a00da0b1c3b5004500de480803702c5003e00786750d0200de5af8036801f071c0078037849206b2007c901038e06bc00788fd097618743538ddd0d1214342c18dd30a7a155444f82051b4e042446f803709f1072e04181fd039e0d0a0e3c90102c7000c47986810cc6197c0b18ddf1209058e4808b5f02c62cdc03087e91e8623f20d7c003147106b600188f2834318840c5c3c3004502e62c5850b0172061e6d6833480f70a04312832d07da192420184050ffa20244d7874d06b601ea0c2c3b7113d02ce30e868f082e0a542de80b30e4e207c41389b313f21fb43638375031210040824181849200e20bec3cd004502ce2de861d0d1e02f40b480b31a8e375469f884b06160ff42008231014a047608e828682b322cc0ac817d1bbe22da0bec41718bd05ce28b812d07dd05660ac88b282c718840b04159913e056445b8b370fd21f746c28161879e008a0acc89f0c3a264c41287df02b236140114159882e0ba430e8993104e1fb440f89f90ef60d4441f829502a706f41ba8104829b0ed41e7892e828f1a541d680a702cd00b634a802c82731db43ee8bc0826f04dc1e88938826f008c5af83d107ae23cc1e2891d06a204dc1158323156e24f209bc3d1127d04ce00a89188263173c4d289a0824b282c6cc89d6823b1d0413641058c920414323411b88921142082c0a50679038e1b5899a812f3ae439e81471c3a0a4202ec6891c6a322a02bc27b0be5008e5af802280ab0a045b8404b80aa058a01cc22b0d01008e475802311da07a412480570096141411588e5098e01741dc88d900721b0c1e5853d11aa03b40be403991d6008c47681e9077223641248057001a23a41e883cb113a00e446a405d8c2223ac025822b11ca131c0f4805700ba038c474405d91d6012c02b805d11ae07a401188ed0cea0ee446c82490456239426385051c52025c45c85290796016c46a83d101da0d4444e817d126e2dd460985590256077c3b1876b13662c1c3db81fb0652109202ec61111d6012c11588e50a0a07a41248057025a3b246f083ef11721f14474895b0eda1a4446a404b91d607a41248a3511ae041432f811b00ba008c47681e900ae05041e5804b11a901760f488eb004623b41248a3511ae041432f811b00ae0ee41e588d911aa0ff461088e500ba290a08dc02311da23ac0f4824900ae0a8c1dc88e511b20f2c1fe8c2111a904160f4807911d5025e31789c680bb18d4082402391d607a412480230d0a015c02e88b90bf223a430e85bd146a235c3448b371b3a2e8c3f484b30afa26e44e883f280bb008c47581e90492015c51a8ec911ad008e47581e900ae141411588e5004622e402d80971d9219e446b805d11aa33d40c787b30766209454188d880bb131c46e884701da24dc091812b024e2a7446c835100ba27045c285c30ed2155c2a282e105221bd47a4402391d607a4124811b045623942638505082e015c42385f912b6324434488d5025a314c75f840b069e03b42c5871d050a054c011411b91d21874475822b11ca131c0f4805701c735a44b380e71a41025e47581e90492015c7648c9080d708ac51a405791d601ac5af887f11d60a6404b88e500ae22e400188db041e28d446b80ad8502102c2fb81230fde0d0c0b687c301620564600409790fe025c05688ed01c607a2082c62f0bbe30142b28ad881c723ac6b188d700ae22e4069c9a91a6502b643f809711d6358c46b80571172000c46d828116be358c46b88dd108e02ae10780a18d1217dc6f583e5080610cc18e8132812f23ac035c00300fa236a02bc8eb00ae17e447485bd0006236c5af820f049201ac4728963012e23b430e86891aca04f418e8b34812f001c46b85bd077223641ab8695098e0d2a035c249053223a44db86630cbe377c4768061853611b202bcb5f11d60a64342824903d1012e35e88e911d621fc00188db07720f4446c889d0073039401c867511ae0ff460e403981ca1a045af83f104562392018c2e7071500be036806b06ae0bca00ec3fd1ea90056468821d005e04e410e88d1002a00bc14580a1112e0f2c4c18689003a25d428584c70792012a017c8d10142047410e801504ee00c44c183cf04ee00bc018898312ea240c44b88eb16be0a34070829b004e)) (q (ReplayFast.packedGroup 6 0x2294453883f049202aa03dc003114a2d7c14c8078806b014c20b887b0096226c5af824900f628d401a407b8096226c02d88a7107e141411588af016a03b458f81b3126e06a438e87430256112458981a7064a07da025c053009622cc0ac88a302c6188420b8b370fd21f740e482db001d012e025805316be002e2fc82491c52323c519866104561d844d6800b043d012e025805380062292025c261001e17e441f841700f6007c02588b71486030c33a88a116be0a64115887b00a622ba025c5f90096228403e8c8e80f702e42fc8003114a0ee445b86890c4a012c56588a1103e323c4fc84d70491012e130800f069e02e41148f0680371a2414086490b3201ec3fe8809080600b44d982230eda1d34007801b01f2012a0e7c1630139071e09181d2827b024c469410786121a42029c0ed00a5040e016800e8013002403480c6813331343f1879d0fb609d42238edb0a12131c600829908ba1654591405d8b96085c307402d83de000c02e802d010224e404c81f105a22502060cb3b1a862b1a02ec09903de03040e38003005a02044a0815f00ba1554100405d8a1e0172060c1db03de02740818003005a020404e80c106c209ca060c081013a08b406083848207000c01681f103de25046ee8081045a229408188c11c5207740af41038206368c0af41038b92155404081e30a32016c59d8df509761f440e7879908c5030608b810305fd024e48d8ec9113100d605a887a805b07bc01a802d0006020404c89410d12024c4848a35129608ac4528a710251024e00180350132250430e8689126202040ed809d1c920ff41ab88391cca04f412b8779014a112c0124035805a000c0f7815f03b6027401a89091352256c4604035805a28d41158505005a04a400184c703de020404c81f3128222945a3823e805b08fc00180c10492070407d8081128200b4484894b114a00d454188250f66063a01ac67506c209240e080a9006a040c08b81fd012619cc1128c70805b070412489410d1203041fe8107046e02a40818117048a1fdc393836502be17240168839189d08de541820183e62292083c24907fa0d5c08380808183092400182010452071c0af824903820302100c2491a3a000c0408c2d121107f633882370402022c0fe8384840319c41008384846f1344338824906ba13ac10081d302be076c04e868f0c3a19c411b86ab18e239c440f42378402092434786ab1056000c338866d005a242201ac249000624e41158249000602043348237118200d4303825d183618ec29a84f10bbe0be212ec49d094213c211bcb431bbe057a01ac0030cd600d40af8237121226a411fc1db013908de73a82371a4900d600180810cce071c2f68441047e027402d89a903522422011c035004505460a880228147028c011413b85d204ea09bc2e9026d096e6608022811f0ba404741bf837e008a126c24d0045096618c802283070ba40c140d781ae008a0f2c1e5004509563e480228337066c011425385d2334211cc3450045089e1698022842f0b5c011421587b2008a106c3410045082e1808022840b18dc011420184a6008a0fec265004507e61e0802283e30f4c01141ef878e008a0f5c2e907c5035e2e58754818b0d7c0ba80d7099e03143e284fe83d30a640f3c00507ee125c26141db8776008a0b7c233048e3022063c16d018e05ba01ac069006a321c66041d5825223f20e9c3890045025e4dc8096828f1eb427d409987aa008a036c89700da000c443406d8382076c115889103ce225400683d107960ee41e7887b110222140118bcb00da1b0c29e836303a600842e387b901321db42fc8b95046a21f2036c1c103ce22541dc8885079622041a881db045622441e8887b17960f3c01185050c2218d43178bab0a5207544418e2d10fa08d417b837d00de01b43b18995028d07560ea8351098e20ec13a89b309fe04bc0f884e30f721ed43d9876d0f362e5422e8241096a051e3bd883b111201c40a383fd0366220a0f3c16103b608ac44883cb11020f44121887b179608e20edc1c1146a220c1e883cb07720f3c43d8881110a05fc011802b0cc60ff40ed803b112a28cc6ac887c83b703545e5829b09e5074e1f483631755073e30886250bda071e1338022835f14ac21a41ad930217e4469419986921cdc0fc417984f60a820afc003127905461fe83b5013905363128d388247095401140eb865a08d45d882811dad036e14e89808177053401140b984ba008a02ec61d00b9028e268831909d1020607d888680e3170c30240578146079a027c00f120500de1ab83fd1575006e2e28056801f2d7c425800f1102006c4808151006e141411588fd166e013c3f4401b801e220400188f316be092400d88fd045628d44778a3300e1006e0078881000623cc5af8249003622ec71688ef1bc21efc4198e4901d5006e06d858b001e220428b80b9120a3894344800311e623d4425805b1d9202ec58f88ef024619d40cc8a9d00361104221844911e237ac2fb87e90fd6020206dc0b9120a1a2461d86c48173003c4408517000623cc47a884b098e02e445d805b1d9223bc33a83b911e21a5406d84fb03de0cdc0af87c108021e6c3e3810b08be17dc2f881fb090612fc224827b0036196421d83350dba36b40bc80c481b7003c44080b911763b244778675000623cc1dc88f100b6) (q (ReplayFast.packedGroup 6 0xea40d0818b05122b3c121814f001d01ce00783cb010101160028011000601cc007804500f21a2430e8185103e209441389b313f21f7c3f685bd1b0a28240c486c50d8e191c324858503da130419e4079808a0044002807900e6003c1218621163901e60018941039e0044002804500e6003c34a835118f90116008800500e6003c001807900fa25040b1809d008a234c11e83510d2a16f46ca80f3098e35d45ca404580220014039800f000601f44a080790492058c04e83510d2a083c4ac8877000e083448d8239086605442de81e91b2a111c2be81d101e61b340228a73107220c4181824704661e043ee8d11006e2d3c3018c0880fb001472188250c3a0014676801080f300140088073001e090c04c4073810e00b2002c41f000901961e8801a805707e400d40098b4e00b2002c00900561a240088005000624f412486850bfa001c51e84c70a12314c2be81e900bb01940638ec2800b00442848004807b0f2400d40058d120044002853d0ab6006c103803d049228cc51a83eb07ee12cc2be81cb0b22331c23886250986058c11c403d802200142ad801b040e15142ab853d0d12000c498885701f623cc02e8b43118200f426381b318a61ff440f857d0b16387420882e117a500f646088f310ae24c401e890880bb000c42b89310d1219d448484c7007a314c460857d0bf202546ff8410800b004434484d90006017433a80051262215c07d890911e60d3c01e88c10bf21eac76c8229029a02e201ecb1f0079001634481a70492083c33a81e9000a020c058854a80d306ac00d405d80f22d0c008800301f623cc460885712621a2458f803d121206cc40f86ac807b131c344834f17621fa43f589b90e2620cc67885c3044100ae0088e9900132d7c015801100060704004893110ae03ec0af88f30d0a1a042fc8675118224245d8834f061a35643f8823507fa1db4092891c801300ac0e08011041e28d400483b91466027448b869507fa142419b857d03d210545714009841e058402e8069027e031c01e800880d302340e6808f004d0176107834302da00f604280af004e0ee420a402b8022000c4a0898116be09241078a350d0a28cc48d80ad0359004602e802b00d2147c0088295000600f44a0402b80e617340348011052a00ac16689b6805717f432f851f0056290c19c407380d2147c008829500ba00f400189410646057a034c05d0006392c4bb8011000624e45af8299146a034c489401180ba000c00889771c9624e44658b5f053228cc4b98b370fd21f740ce816080230174001851f00222504191824f16be00ae28f81c112660182008c0110056147c01ecb5f00d100ae28f802b0cbe198c3688a3316be0182008c05d007a147c4698007123601cc05d869507fa01f44db83bd1466198c0d6815b16be2cdc07e820f0fd63b0c419801103d101ce03e83bd053a06b201ec51f00060504007802d0102043c1d9803d0796027446980070f1a246c4c083fd0c4212ec12b405d883e1a9c0018b5f014224e403983550212276427984f914a635dc4628663088202cc0af80f113aa2d0c04588c105e209640cd80d700ba0c5c32140b3800603ec47986890c3a390c40f8825104e26cc4fc87df0fda03440594073800603ec479868900e624f430e8e43103e209441389b313f21f7c3f68a090167000c07d88f310ae16f436286c71b0a07b40e1810480e7000c42b89310d1201cc46082d5168617e44848095159634fc40f84bf096a26cc4fc81fb044102563088625017229f2039c0030166247407d88f30d1201cc0be890880e7000c059891d0d4e0bc414a801b10ae24c43448675017a276407887f70b92048c1b580f5062607fc13b80731bd617dc02283ff08021fa404a89b9075e3ae439e8e1d083902f629e836f07be2ebc60d8259103e171c12d89b30f7617dc1f28277073e0a941b587f68167000c07d88f30036215c4988689012e1fa441880030d8e0f945d88bb3121102865af86890492083c0508d63136e01a43318ecf14663a2c07e8ec303d215f4362883113721ab429e8b6f1d820faa050c0a116be00f41b98249119628cc4b980b30b7a027405e816281432d7c124820f052a01a44a48867146a244c14080a0834f15f454986c480d309244db86631ac61a1410785fd15aa069c07e806902da04fc04181cb03d101a6034808301620fac00283df0b21069e107803309e601a41ef808301621644002403d84921a1400781d5136e043c3328663070a00f468c419d83aa28cc6c2897282fb0ff410941598212006a095c17d003503e61aa801a806b26e401a40f5851e089c5e140198ab603cc00c40df8a1a3b2a04bc98f012d02d6104801a815722645fe892e8037006c45a407b81c20a8a029c21b08a1012e12d808a806b067406f81111c3a03d4148401b96be000c4528035003622dc02588af083600e411583b90cc6197c5b78a4309e6007c15183cb01aa05842ef800f007622ca025c003114a012c44d803500a60a641078a35015a2282029c87b003622dc00188a50096226c0b083cb07720cb4007801f046a326a01ac01b116e1b44029401b8156012c44d8035001e00b4312832d114e20fc00188a50c921ff403d887b003608ec28881b2815700d4007802d0c4a012c44d832d0d12322a01ac03516be01ee025889b00f619d445082810006) (ReplayFast.packedGroup 6 0x619c80170152025408981010fee04c449e80130b8e000400d894101321d8402381c6813304c449e80170152025408981010fee0564009860100020354014808111e6006c4a08931088213ac04c89090cea39340aa80ff04ee24744e087630dde06bc0ec4099910e02044798857069e0de43b1876b0a2238c4583879d023e06ec5608149050a07da04ac131127a004c2e380170152000404a844108a613ac0028131127a005c0548001013207942fc88c101aa020447988870232016c0658ec90a22242422f86750f3e03fc3b6873a8133006c040814c812b04c449e801b128217b43b08259008f169c4604013802e02a400080d5026224f404f8c1b13aa0264009825901a617b41268095008e006c4a085551182030444340138132005c05480010026026c08688868137006c4a08625026224f404088f3013e005c05480591bea230404a866d0ec1004e00d89410c4a0264098893d013e005c054801301161fdc04a80fd1bea221a009c0990102004c00281188133005c0548001026224f404088f302b20404089813f110e1fdc2e482550ec223040938749024900ae04c8a52805312d400d89410c4600a42488d3d0d6500a625a80290036250431180a3013612d400d89410c461574015891d0d1e34fa04dc09b020a230204dc0170152027c098893d013600a425a80fb1686198c279833901f103ee00d89410c46157403780a38e0a20a40a7409b8136195425a801b1282188c69f409b81aa006c4a08623010223cc56d83788113134c051402981121234244801b1282188c232808111e624c442b80fb01ca026c014882b02d100a6072876d0e6603640148379034606941b881b1063d05a600d8941029f188c56540fb8912006c4a086231d8a1104098893d01f6049e04088f3013e005c05484f909e2035400081130cda1d8414981be81f7006c4a08017015203e4287868901f5028e0cd80a281f7006c4a08623090612247574081813e005c05480fb024e23040408e9b01ce092c3fb4081824e230407d8081121204c449e898d028b09dc71841318036377c4a04127805a0416129801b02d5030e3ca8799136620042fb83050c99027e00b829f0151006e5af809f11e6005c054822b05360704191893d0b7a006c331865f0cea2dbc27982a31212110406a86110261006e00b801b015103060f180c0813f005c054809f053e0c8a04fc2ef127a020400b80a916be2cdc11583bf0fe228d448e87791862242201acb5f0037070401c4017818624f400b88c1003623cc26c8035013e001444380ed0a2e049c2638104824f08d40928749024d0416006818b040a24740ca86c280af1fa45d84035802e230400d88f3128224c442b8035000a221c00b88c100b6145c00d88f301da1c7c58987970f7a1fa44988857021630040fd832900ae340a07ac7111356193413f84bf0875030e0618088802f022400b893d0187006c47980a581da35a200bc005110e006c47980a51282005c0838908814b030c05285f9159618442f785e90b76110400d88f3000a332444340c3803623cc002888701da02942fc881f105620944d9876d0f661a444848a950a0a27242f840a58112029433a89090452006c47980ed0a1604b4056cb531d7e1d8a052c0b9045217e400d88f301862504002888701da02b2044c005110d021e3108b4f0fc61e7422385171ad204140a2845e8037020401680871212006c49e862102e5006e04080871212006c07d895b131a09dc04484bb1bba317c0a780f513d23be2043c01b0102145c0168087127a17e44ad826104de035404484bb1bba1af462f85ef0a9e03d422081b6811300b40e089410c4a0294565401b82de23040b4817d0102016c01682530a2e24c442b8e25035206cc2208447088611243a187fd127a192430886250c2e250400681c10d86053c044801b129e0314114817908a105f607d84d9187905be4608169005a094c51a816b16be07020b5c57b128105a60b58080814b020401680fb104e1fb441287b3103e27e44d9893110ae1a242d386c70d8a23040e185f904c2263428b864904ee191c2f980a5064227242e28186820b1884082414d831a07aa03ac18d00e9006e198801a8227044c00d41018202006a09fc575003504de121816e824f000c18740c5824e0312092c003030504261f3853e80fb003403e41058a120fba07ac515071d039e269832e81bb3ad405440178cea005a06bc0031c9502be01680ae806b263c01a40d38cda13ac2f640d181de037422840418082010c5b8884e818f165c0d740bd800a25fa05dc0e501da04dc00d40b389a20b9c1ef84f2815f000c0f7893e815b189477940a180ca260a04cc567003501f615186350c5e01f204ac36f15c1014e4dc8e1d01b21ab42bc86b3155e194434680e90c460ddc02985f480230eac1d682cf02ee0042047c12d1225023616382c908a1020e073869880c70eac1d682c500c501f614d82e7065501ce02288d1005a0f2c4698625076602741e4801b00e6232c002887d1bea08ac1248a35117a01e61fe816880e72344016807311a6189400188c107920ecc00d809d0ab61a3c35888250f6600140c7887c80e70f2c022c003118100462118752800b0114001814100e60044002804500f2027403e8215003603cc1f8407d8b7a36143ed84c706b101e602280050006)))) (q (q (ReplayFast.packedGroup 6 0x4aa035c01500c319d40c0405383de013a026c00511a100ee0b089828073006c0954029800e0714087867102b5006e00b814b0006000400b802900361a242de8099136627e40c48abd0d8e1b140f681c3076602747418d4700f208c4199811c803700a403980030002006c00b8b5f0492001402585bd007608ac01c806b01ce198433286630cbe0424030811707660e0c48d8805013a2cdc096835707fa1fc41c8878104ee29fc01b403b802e006c0148b5f000a012c043809e8053005c02782431a4a013c00d80030002005c002803b0096036c05183b901ca00a201dc04f0242005a014c03b0139006e00b814b00361a2400b887312aa000c0008621026600a401e83b31596027440f882507fa0d5c3bd89f90fbe09c41d580a7086e06f41ba817502ee080c2278df905d63bf2014c01b013604ca00dc0030002260c00d80170c4200a41968f1c805301344c180030002005c31081330796013c0148243069e019403f889701ca0ddc02987691346174432b8511025a13fa03fc29b00060004070834f041e0b9c1dc83eb07ee02742be807f06fa0354183407f8ec627e41d84029826621cc4aa80170c42013c121808d012217542e88c99088a112c2e085830a1a00a42a1843901a2014c17e4029802e090c310807f00521f42048c87312aa1f6c3f187df13f21f54400850d03ad013600b8975009a1a24774804d002e25d43448091048632fa026c0030002260c00d801712ea260c02680a38006019400040a18796246a04fc0d70251026e00b8311009d026600b86211c8102460278003007a0002046c00301420002038c55d088a1f84358406d811a00da02ac0550eea1f1c606406380e21fac0fd405d84220b9c02e4019847a187400c40538f8a04e43de404d84860cfa025c06d113100d60018001800224fa00bc97f009a00d44c08053000624f405e889512fe005c02680351302012c4808675049200e40458972802f25fc0488917009a012c480800500c6005c44a4091922e057c026804b120225fc0a8800505ea225202ac12d00a9022e2ad83fa809b2d7c01a8981009a1a24001893d016a25fc124862500c6207c6a289f9063a2cd43634063806a39dc4c0404d8256057a01ac15f006a1b444bf403596be058405e889512fe00d43088417009624044a8886f017614440268973098e0ee4495806506a2031434a808306fa090411786e90112161c0378063083901be2ac806f088632c425a87b3092502262638af5028e151c2ac82628107144406284c70ec61dac4ca83590f6e01c42e280831a3e32c408d40818a2203141a884c718262e143b1876b0a8e15641ac87b704c6112468f404d845600e435c866300c100d64bf80050096240401a869b0d8614f4032889501ca01344b98517020e26fc48b81b30f5d013601a869b16be01ea01ac081174201344b985730d86197c01a897e809b02045d0804d12fe0ee44958695122e012c480806506a203cc240895110de28d42828b5f06c600140b086c3112a131c05f80c50ec61ebc1be89bf045e09042a3845100c7098c0ae404d81022e840b083b912560ff434a804b120201941a880f3090225444378d990ec61dac3bd8abb075a00bc05382c902ce018c120804d08921bb2040cb5f0d3a0fa4361404b809625fa029c00502e22252025c02d00a62604025893d076600f44958081000a22540b88249045628d403c89168103014c4c0804b127a0ecc495868f007a00b431289730ab61ac441287b300a62604002818f1129014e02583cb1279012e20b815e802708ac0094047800a260a015c3fd00c500a64ca87df16fd006e1e5804e802f20ac3b6803e8003006c4a0809f002e02a44988857005200040158601008e1a1c35088c51046247429e8441175e207c41289f90f320dd43628bb7000a2b04288888680570004098893d013e006c4a08017015200ac27c84f5190e14f42688c1b06de12842f385f9097623041ed8255009500ae0008029026224f404f8017015224c442b844113aa294c01580130a7a12ec06f850d0f2a1e6406189b30fa207ec0488c250b39011e0148131127a0204479801b1282005c054893110ae001444380471182026c0448ec9121219d40294089800204c449e809f0036250400b80a909f213d429e87910111014e288805b0c02110422981b9013220bc3ca879f0f2e1314045827513661db437e809709f6086402980d9018e055c6c584508137026c415874d0eda001404088f3008e221c460881f04fa04c449e8017015208a41bb834d105e134c092819a813720943cc882b0e9a001404088f3008e221c4608131127a171c23e805b024a09642f684410133144422f4047800a221c098893d0b8e006c4a0808111e6027c49888570bf22a54484834f008e026440f882b104e26bc3b687ed13420ddc074822903ca08bc32481b50666113420280248133005c054801b128204c449e85c70bf2011c04f8a9512122b7c00086b3132614f448e84f3011609440a282de808f184431280b90bd1004e1ef8a528003001400988c1000214a406a80290036250404088f31262215c44380470ec61da44ca89f90dea1fb44128e1d012b1a2436286c703860b8407a404786fe0de43c18659052238744d5881f052e27ca009c08111e6001404f8131127a17e454a80d5121226843b1817b110d) (ReplayFast.packedGroup 6 0xfb2003c00316be1a240008073002e0ecc005809d123221cc4aa83571c9220e441888350f0226e43f680371d7207bc31282c900ce00aa001c03d0003000c0028000800700040078b5f0492000c003804b1cee169c415887d0eda002c01c822916ae220a003c00300022d7c124800f082e001c0088065017601640068061007228d4465884311860ee4282801f098e0d4434a8083018a018c1be801b045e022437085870522189c037400d801a0004007800316be001c008806500b2105c05d8013119622f442188c30a2e36641a787630ed61da44d7877b160e01c41dc801f07fa0094017824100a230a2009c00d0002003c0018b5f000e0044032841701760924005806b045214141bf8763135e010400983b90102007a009c08f1d7d0036000800f00062d7c003801100ca01641248029001a08ac14d807b077201ac016801f117a0cac34a83fd0026134423b81190a22023419b40118002003c008807d046a1d144c7809300c22b944bb40118002092400788d3001600e40358229123614141158977025a03b40564007800600045af8249001e105c35386890c4a39dc03c8d45103e20ac25f831d064226cc4fc876d0d8a1b1c1f281c3000e00fc09d83a9080e010c2fb4007849202d4219400380022d7c007800302562f2c003804b1e8a2242003c00116be0044095800302c2092400389770e96234c64780928023021c00540078002003c001812b17962d7c124808b1292219c0528913007228d4465850502c6025c00f87971382027c3b1400380022d7c124800f00c208ac035812b000e012c444883b000600ec43e400780022d7c124822b025601ac0308161001e04f4003805b1d92213c48580970a221fa43a287970ffe20c40fd8e2508c212d404a4007814a22f2000c04f16be026c0088015000e08d400c806507720274000897501e62e543b18509036500060708029001a083c173829b000201341f584d100aa130c0588085016e05b41cd80268033169c4c14007800e17fc00a816102c6260c04e80210062008c06a8077003218444c98d4501ee203a011c2e7016600cc03f802300be00643fd40218d1200544aa887312ea131c2848c53163e06cc712858b103e3874088843b07fe37b2008cb5f0136013c48c801101d62d7c20b809b041e24640278069002201144c180e1005223441dc809d0d2a0ff4024897501e6015c02e84c303ce15f4366883107d62674010405d868e10540b2405787fa1a544aa88730a0a0cdc2c384c701e60d3c5c2855900d901260708029041e0b9c14d805d09860faa022c04f028221cc3448e770c4a01e440f8d45097e12d44fc83210d8e10140cc809110e61a2473b881f13f21b1c21e86c510561ccc412834f12aa0b9c04c853d06de0f7c5fa86011a0e14bc29887a7033e17140778142802301a448c895510e605844c180110077025c02b401182c2260c344834f01222344043820d02c2260c344895505ce058c04e83fd1c9220e441887790f0226e401b8e1d1596372475c82c30c220114026820b043200ec0088075050a141c0244069923201944c180690255026e02788970146005404d898302c20164032409b809e028c00a85a70d12225c00a805b12aa21cc09580970fd21e5c41886c50a22026c08540a3912e013c48c80a3130601941dc809d07fa0bd2052c03f02f61d8a051c04f1232225c09685111d7e1d8c40f803f1cee04aa04fc05b1366308c085819701372c7c0fd83291a050266344862500f22b2c259881f082227e44f6407183be339a00dc0ef04822e5200cc01900e2006a03cc6251a7d01a603c8068804314f4010406d87fa142426380f31b3221043b1876b025e1dec3db8e3300d9024616c8974811b15f40644029801a00a4135407d846a2c12000c07d0001002e00580008047008c00040878172000203fc115000101c6091800080d728cc000405581c60002006c00d000101360fa8000808b03c4000403b84aa000201cce2d000100b63178000805318d4000401b8bd2000200cc5c90001005e130800196be0002001c919000a220a000c01b0052006400080dd12ed000600c8029003625d4016800f0006000443381e1002e058c49383511326207c413877b13f21fb40a94017805200644ba801b005a003c0c880168033006c00b8019005a003c01c803b014a012a01dc01b003200b400780030002005c344861d025603cc2ad8a4d104a1ecc3ef81928073001400cc01b000600040b1801b00060004095801b015e027401c804f0006000400b81610032260a01cc01b0006000409983fd02c2260c78b8ea6805300d401c80050052006c01d801b03de001455a8d25002d00e600d8039015e013a01cc0170052064400d803b0206006c01d80610072012c0148055002d00e60b0891a805300a40228029009a00e2018c0fd026a00c201cc02910fa006c0b088d311a201ac0f7800f117a04ac00b80cd007d00a603f8005043a01fc00282e70036005c01c802902c23c5c4aa88730266260c027834f0d12390c40f88250ef627e43ef8087013a0ff401b837504e210dc0ba8177026e0dec03885d101de10e2043c01b02c501fe001801b00fe000403581610036058c04e801712360ff406780aa80ff006c00081ef00d6006c00b8e43103e20ac3b68163009e27e400d817f013a0de4724888301ca)) (q (ReplayFast.packedGroup 2 0x18452a400796be000400281ef000e092401c85a700e5001e0028387026600042d381ee800b001c004800106e600145f54009800e0004050800700020dcc004828116be012c029832d0e221d0c4d78c311ea90026003800100e6005c5af800b14a9001e0038001001a002448c400d800e00040578001003a) (q (ReplayFast.packedGroup 1 0x41e58003000e011a001c00716be012c0008009001604a41e5800b000e001400189830e96323a005c00716be038412489828013001c5af8001000a) (ReplayFast.packedGroup 0 0x6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h43 h51 h56 h58 h60 h63 h64 h92 h94 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,Z794,(R u63 Z1569 63),Z2700⟩,⟨⟨(R u71 Z319 71),Z3942,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u51 Z926 51),Z1905,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z473,Z4028,Z473,Z473⟩,Z1125,(R (R u43 (R Z2195 u35 35) 43) u59 59),Z3353⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,(R u94 Z1319 94),(R u63 Z2385 63),Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z840 65),(R (R Z1630 u30 30) u64 64),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z342 7),Z3963,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z993 u52 52),(R u101 Z1939 101),(R u121 Z3149 121)⟩,⟨⟨Z492,Z4052,Z492,Z492⟩,(R u56 Z1186 56),Z2268,Z3434⟩,⟨(R Z676 u30 30),(R Z1390 u92 92),(R Z2458 u64 64),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z881,Z1712,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u1 Z398 1),Z3984,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1022 u92 92),(R u56 Z2031 56),(R u94 Z3204 94)⟩,⟨⟨Z546,Z4077,Z546,Z546⟩,Z1219,Z2332,Z3501⟩,⟨(R u7 Z723 7),(R u94 Z1534 94),(R u57 Z2497 57),Z3721⟩⟩,⟨⟨⟨Z179,Z3918,Z179,Z179⟩,Z905,(R (R u36 (R Z1843 u35 35) 36) u52 52),(R u121 Z2936 121)⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,(R Z1072 u69 69),(R Z2140 u58 58),Z3322⟩,⟨⟨Z581,Z4118,Z581,Z581⟩,(R u121 Z1265 121),Z2356,Z3545⟩,⟨Z770,(R u94 Z1551 94),Z2580,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z800,Z1580,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z3946,(R u71 Z327 71),(R u71 Z327 71)⟩,Z944,(R u37 Z1910 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z479,Z4035,Z479,Z479⟩,(R u7 Z1141 7),(R u43 (R u36 Z2225 36) 43),Z3385⟩,⟨(R Z649 u69 69),(R (R Z1363 u28 28) u59 59),(R u43 Z2395 43),Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,Z864,(R u94 Z1635 94),Z2770⟩,⟨⟨(R u71 Z361 71),Z3967,(R u71 Z361 71),(R u71 Z361 71)⟩,Z997,(R u37 (R u7 Z1962 7) 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,Z1193,Z2276,Z3443⟩,⟨(R u94 Z690 94),Z1447,Z2473,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z885,(R u36 Z1727 36),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z3989,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1032,(R u57 Z2070 57),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,(R Z1231 u120 120),Z2339,Z3512⟩,⟨(R u71 Z739 71),(R u94 Z1538 94),(R u121 Z2523 121),Z3746⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3922,(R Z190 u100 100),(R Z190 u100 100)⟩,Z909,(R u37 Z1885 37),(R u121 Z2940 121)⟩,⟨⟨Z454,Z4011,Z454,Z454⟩,Z1076,Z2148,Z3327⟩,⟨⟨(R Z595 u92 92),(R Z4126 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1274 121),Z2366,Z3568⟩,⟨Z774,Z1555,(R Z2589 u122 122),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,Z804,Z1591,Z2753⟩,⟨⟨(R u71 Z332 71),Z3951,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z966 u115 115),(R u37 Z1914 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z483,Z4040,Z483,Z483⟩,(R u71 Z1167 71),(R u43 (R u36 Z2232 36) 43),Z3397⟩,⟨Z656,(R Z1367 u59 59),(R (R Z2434 u107 107) u127 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,Z871,(R u94 Z1648 94),Z2786⟩,⟨⟨(R u71 Z367 71),Z3973,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1003,(R u101 (R u71 Z2000 71) 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z514,Z4065,Z514,Z514⟩,(R u56 Z1197 56),(R u37 Z2291 37),Z3456⟩,⟨(R u7 Z707 7),Z1499,Z2483,Z3708⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3906,(R u36 Z156 36),(R u36 Z156 36)⟩,Z894,Z1757,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z428 65),(R Z3996 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1049 u5 5),(R u121 Z2096 121),Z3303⟩,⟨⟨(R Z570 u28 28),Z4091,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1242 57),Z2343,Z3521⟩,⟨(R u71 Z751 71),(R u94 Z1542 94),(R (R Z2563 u52 52) u58 58),Z3760⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3928,(R Z269 u5 5),(R Z269 u5 5)⟩,Z914,(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨Z458,Z4018,Z458,Z458⟩,(R Z1097 u30 30),(R Z2164 u122 122),Z3333⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R u121 Z1280 121),Z2371,Z3574⟩,⟨Z778,Z1559,(R (R (R (R u51 (R Z2615 u35 35) 51) u52 52) u55 55) u59 59),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z811,Z1614,Z2758⟩,⟨⟨(R u7 Z337 7),Z3958,(R u7 Z337 7),(R u7 Z337 7)⟩,Z973,(R u101 Z1934 101),(R u57 Z3124 57)⟩,⟨⟨Z487,(R Z4047 u60 60),Z487,Z487⟩,(R u71 Z1175 71),(R u36 Z2241 36),Z3425⟩,⟨Z667,Z1385,Z2444,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,Z877,(R u37 (R u1 Z1678 1) 37),Z2798⟩,⟨⟨Z386,Z3980,Z386,Z386⟩,(R Z1018 u92 92),(R u56 Z2027 56),(R u94 Z3193 94)⟩,⟨⟨Z531,Z4070,Z531,Z531⟩,(R u56 Z1201 56),(R u101 Z2316 101),Z3488⟩,⟨(R u7 Z716 7),(R u94 Z1530 94),Z2487,Z3715⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3910,(R u36 Z160 36),(R u36 Z160 36)⟩,Z901,(R u36 Z1829 36),(R u57 Z2927 57)⟩,⟨⟨Z443,Z4001,Z443,Z443⟩,Z1058,Z2117,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z574,Z4099,Z574,Z574⟩,(R u57 Z1250 57),Z2347,Z3528⟩,⟨Z764,(R u94 Z1546 94),Z2570,Z3764⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3936,(R u7 Z304 7),(R u7 Z304 7)⟩,Z919,(R u101 Z1898 101),Z3086⟩,⟨⟨Z467,Z4023,Z467,Z467⟩,(R u94 Z1104 94),(R Z2169 u122 122),Z3337⟩,⟨⟨Z618,Z4147,Z618,Z618⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2379,Z3579⟩,⟨Z783,Z1564,Z2688,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,Z795,(R u63 Z1571 63),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z320 71),Z3943,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u51 Z932 51),(R u37 Z1906 37),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z476,(R Z4031 u60 60),Z476,Z476⟩,Z1129,(R (R u43 (R Z2196 u35 35) 43) u59 59),Z3372⟩,⟨⟨Z628,(R Z4165 u60 60),Z628,Z628⟩,(R u94 Z1331 94),(R u63 (R u43 Z2388 43) 63),Z3610⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z849 65),(R (R Z1631 u28 28) u64 64),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z343 7),Z3964,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z994 u28 28) u52 52),(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨⟨Z493,Z4054,Z493,Z493⟩,Z1187,(R (R Z2271 u100 100) u107 107),Z3436⟩,⟨(R Z677 u30 30),(R Z1391 u92 92),(R Z2459 u64 64),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z882,(R u36 Z1723 36),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩,⟨⟨(R u1 Z405 1),Z3985,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1023,(R (R Z2060 u100 100) u120 120),(R Z3205 u122 122)⟩,⟨⟨Z547,Z4081,Z547,Z547⟩,Z1220,Z2333,Z3508⟩,⟨(R u7 Z725 7),(R u94 Z1535 94),(R u57 (R u51 Z2499 51) 57),Z3722⟩⟩,⟨⟨⟨Z181,Z3919,Z181,Z181⟩,Z906,(R (R u36 Z1844 36) u52 52),(R u121 Z2937 121)⟩,⟨⟨Z451,Z4007,Z451,Z451⟩,(R Z1073 u69 69),(R Z2141 u58 58),Z3323⟩,⟨⟨Z587,Z4119,Z587,Z587⟩,(R u121 Z1268 121),Z2358,Z3563⟩,⟨Z771,(R u94 Z1552 94),Z2583,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,Z801,Z1584,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z328 71),Z3947,(R u71 Z328 71),(R u71 Z328 71)⟩,Z945,(R u37 Z1911 37),(R u57 Z3110 57)⟩,⟨⟨Z480,Z4036,Z480,Z480⟩,(R u7 Z1146 7),(R u43 Z2227 43),Z3386⟩,⟨(R Z651 u69 69),(R (R Z1364 u28 28) u59 59),(R u63 (R u43 Z2401 43) 63),Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,Z865,(R u94 Z1636 94),Z2771⟩,⟨⟨(R u71 Z362 71),Z3969,(R u71 Z362 71),(R u71 Z362 71)⟩,Z999,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z500 43),Z4059,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1194,(R u37 Z2278 37),Z3445⟩,⟨(R u94 Z697 94),(R Z1469 u30 30),Z2474,Z3674⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z887,(R u36 Z1728 36),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z421 65),Z3990,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1041,(R u57 Z2074 57),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z559,Z4086,Z559,Z559⟩,(R Z1232 u120 120),Z2340,Z3514⟩,⟨(R u71 Z742 71),(R u94 Z1539 94),(R u121 Z2532 121),Z3756⟩⟩,⟨⟨⟨Z261,Z3925,Z261,Z261⟩,Z910,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨⟨Z455,(R Z4014 u60 60),Z455,Z455⟩,Z1077,Z2152,Z3328⟩,⟨⟨(R Z596 u92 92),(R Z4127 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1276 121),Z2367,Z3569⟩,⟨Z775,Z1556,(R Z2591 u122 122),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,Z805,(R Z1603 u127 127),(R u56 Z2754 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3953,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z969 u115 115),Z1931,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z484,Z4041,Z484,Z484⟩,(R u71 Z1169 71),(R u36 Z2234 36),Z3410⟩,⟨Z659,Z1378,Z2435,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,Z873,(R Z1657 u92 92),Z2788⟩,⟨⟨(R u71 Z368 71),Z3974,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1006,Z2011,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z520,Z4066,Z520,Z520⟩,(R u56 Z1198 56),Z2299,Z3458⟩,⟨(R u7 Z710 7),(R u94 Z1527 94),Z2484,Z3710⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3907,(R u36 Z157 36),(R u36 Z157 36)⟩,Z895,Z1758,(R u57 Z2924 57)⟩,⟨⟨Z436,Z3997,Z436,Z436⟩,Z1050,(R u121 Z2100 121),Z3306⟩,⟨⟨(R Z571 u28 28),Z4092,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1244 57),Z2344,Z3524⟩,⟨Z758,(R u94 Z1543 94),(R (R Z2565 u52 52) u58 58),Z3761⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z3933 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,Z915,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,(R Z1098 u30 30),(R Z2166 u122 122),Z3334⟩,⟨⟨Z602,Z4134,Z602,Z602⟩,Z1288,Z2372,Z3575⟩,⟨Z779,(R u63 Z1560 63),(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3801⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,(R u1 Z814 1),(R (R Z1627 u28 28) u30 30),Z2762⟩,⟨⟨(R u7 Z339 7),Z3960,(R u7 Z339 7),(R u7 Z339 7)⟩,Z976,(R u101 Z1936 101),(R u121 Z3136 121)⟩,⟨⟨Z488,Z4048,Z488,Z488⟩,Z1177,Z2261,Z3430⟩,⟨Z670,Z1386,Z2450,Z3656⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3895,(R u65 Z70 65),(R u65 Z70 65)⟩,Z878,(R u101 (R u65 Z1692 65) 101),(R Z2800 u120 120)⟩,⟨⟨Z387,Z3981,Z387,Z387⟩,Z1019,(R u56 (R u36 Z2028 36) 56),(R u94 Z3194 94)⟩,⟨⟨(R Z541 u107 107),Z4072,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u56 Z1202 56),Z2325,Z3495⟩,⟨(R u7 Z719 7),(R u94 Z1531 94),Z2488,Z3716⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3913,(R u36 Z161 36),(R u36 Z161 36)⟩,Z902,(R u36 Z1831 36),(R u57 Z2928 57)⟩,⟨⟨Z444,Z4002,Z444,Z444⟩,Z1060,Z2130,Z3317⟩,⟨⟨Z576,Z4100,Z576,Z576⟩,(R u57 Z1251 57),Z2348,Z3530⟩,⟨Z765,(R u94 Z1547 94),Z2574,Z3775⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3939,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u51 Z921 51),(R u101 Z1899 101),Z3095⟩,⟨⟨Z469,Z4024,Z469,Z469⟩,(R u94 Z1117 94),(R (R u43 (R Z2191 u35 35) 43) u59 59),Z3338⟩,⟨⟨(R Z620 u5 5),(R Z4150 u60 60),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1312 u28 28) u58 58),Z2380,Z3589⟩,⟨Z785,Z1565,(R (R (R Z2694 u100 100) u115 115) u120 120),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z796,(R u63 Z1572 63),(R Z2722 u55 55)⟩,⟨⟨(R u71 Z321 71),Z3944,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u51 Z935 51),(R u37 Z1907 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z477,Z4032,Z477,Z477⟩,(R u7 Z1135 7),Z2223,Z3382⟩,⟨Z637,(R (R Z1338 u92 92) u122 122),(R u63 Z2392 63),Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z853 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z344 7),Z3965,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z995 u28 28) u52 52),Z1957,(R Z3155 u127 127)⟩,⟨⟨Z496,Z4055,Z496,Z496⟩,(R u56 Z1189 56),(R (R Z2273 u100 100) u107 107),Z3437⟩,⟨(R Z678 u30 30),(R Z1392 u92 92),(R Z2460 u64 64),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z883,(R u36 Z1724 36),(R u56 Z2875 56)⟩,⟨⟨Z410,Z3986,Z410,Z410⟩,Z1025,Z2064,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z548,Z4082,Z548,Z548⟩,Z1222,Z2335,Z3509⟩,⟨(R u71 Z733 71),(R u94 Z1536 94),(R u57 (R u51 Z2503 51) 57),Z3724⟩⟩,⟨⟨⟨Z184,Z3920,Z184,Z184⟩,Z907,(R u37 Z1875 37),(R u121 Z2938 121)⟩,⟨⟨Z452,Z4008,Z452,Z452⟩,(R Z1074 u69 69),(R Z2142 u58 58),Z3324⟩,⟨⟨(R Z593 u92 92),Z4120,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1270 121),Z2361,Z3564⟩,⟨Z772,Z1553,Z2586,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,Z802,Z1585,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z330 71),Z3949,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,(R u37 Z1912 37),(R u57 Z3111 57)⟩,⟨⟨Z481,Z4037,Z481,Z481⟩,(R u71 Z1161 71),(R u43 (R u36 Z2228 36) 43),Z3388⟩,⟨Z652,(R (R Z1365 u28 28) u59 59),Z2412,Z3617⟩⟩,⟨⟨⟨Z61,Z3880,Z61,Z61⟩,Z866,Z1641,Z2773⟩,⟨⟨(R u71 Z365 71),Z3970,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1000,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z503 43),(R Z4062 u60 60),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u56 Z1195 56),(R u37 Z2285 37),Z3446⟩,⟨Z700,(R Z1470 u30 30),Z2477,Z3677⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3904,(R u36 Z154 36),(R u36 Z154 36)⟩,Z891,Z1729,(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z422 65),Z3992,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1044 u5 5),(R u57 (R u43 Z2076 43) 57),(R u63 (R (R Z3237 u55 55) u59 59) 63)⟩,⟨⟨Z568,Z4089,Z568,Z568⟩,Z1235,Z2341,Z3515⟩,⟨(R u71 Z748 71),(R u94 Z1540 94),Z2541,Z3758⟩⟩,⟨⟨⟨Z264,Z3926,Z264,Z264⟩,Z911,(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨Z456,Z4015,Z456,Z456⟩,Z1080,Z2154,Z3330⟩,⟨⟨(R Z597 u92 92),Z4128,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1277 121),Z2368,Z3570⟩,⟨Z776,(R u63 Z1557 63),(R Z2592 u122 122),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,Z806,(R Z1605 u127 127),(R u56 Z2755 56)⟩,⟨⟨Z334,Z3954,Z334,Z334⟩,Z970,(R u101 Z1932 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z485,Z4043,Z485,Z485⟩,(R u71 Z1172 71),Z2236,Z3412⟩,⟨Z663,Z1381,Z2437,Z3652⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,(R u37 (R u1 Z1666 1) 37),Z2796⟩,⟨⟨(R u71 Z369 71),(R Z3977 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1012,(R u56 (R u36 Z2023 36) 56),Z3186⟩,⟨⟨Z522,Z4068,Z522,Z522⟩,Z1199,(R u101 Z2310 101),Z3469⟩,⟨(R u7 Z713 7),(R u94 Z1528 94),Z2485,Z3712⟩⟩,⟨⟨⟨Z158,Z3908,Z158,Z158⟩,Z897,(R Z1760 u100 100),(R u57 Z2925 57)⟩,⟨⟨Z440,Z3999,Z440,Z440⟩,Z1054,(R u121 Z2109 121),Z3309⟩,⟨⟨(R Z572 u28 28),(R Z4097 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1245 57),Z2345,Z3525⟩,⟨Z761,(R u94 Z1544 94),(R (R Z2567 u52 52) u58 58),Z3762⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3934 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,Z916,(R u101 Z1895 101),(R u121 Z3029 121)⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,(R Z1100 u30 30),(R Z2167 u122 122),Z3335⟩,⟨⟨Z605,(R Z4137 u60 60),Z605,Z605⟩,(R (R Z1309 u28 28) u30 30),Z2373,Z3577⟩,⟨Z780,(R u63 Z1562 63),(R (R (R u51 (R Z2618 u35 35) 51) u52 52) u59 59),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z817 1),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z340 7),Z3961,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z991 u28 28),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨⟨Z489,Z4050,Z489,Z489⟩,Z1182,Z2262,Z3432⟩,⟨(R Z673 u30 30),(R Z1388 u92 92),(R Z2456 u64 64),Z3658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3896,(R u65 Z71 65),(R u65 Z71 65)⟩,Z879,(R u101 (R u65 Z1703 65) 101),(R Z2802 u120 120)⟩,⟨⟨(R u1 Z389 1),Z3982,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1020 u92 92),(R u36 Z2029 36),(R u94 Z3199 94)⟩,⟨⟨(R Z544 u107 107),Z4073,(R Z544 u107 107),(R Z544 u107 107)⟩,Z1203,Z2329,Z3496⟩,⟨(R u7 Z720 7),(R u94 Z1532 94),(R u57 (R u51 Z2490 51) 57),Z3718⟩⟩,⟨⟨⟨Z162,Z3914,Z162,Z162⟩,Z903,(R (R u36 (R Z1839 u35 35) 36) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z446,Z4003,Z446,Z446⟩,Z1062,Z2135,Z3319⟩,⟨⟨Z577,Z4114,Z577,Z577⟩,(R u57 Z1253 57),Z2349,Z3531⟩,⟨Z768,(R u94 Z1548 94),Z2577,Z3776⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3940,(R u7 Z315 7),(R u7 Z315 7)⟩,Z922,(R u101 Z1901 101),(R Z3099 u122 122)⟩,⟨⟨Z470,Z4025,Z470,Z470⟩,(R u94 Z1119 94),(R (R u43 Z2193 43) u59 59),Z3339⟩,⟨⟨(R Z621 u5 5),Z4151,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1313 u30 30) u58 58),Z2382,Z3591⟩,⟨Z790,(R u63 Z1566 63),(R (R (R Z2696 u100 100) u115 115) u120 120),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,Z797,Z1574,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z322 71),Z3945,(R u71 Z322 71),(R u71 Z322 71)⟩,Z938,(R u37 Z1908 37),Z3105⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R u7 Z1137 7),(R u43 Z2224 43),Z3384⟩,⟨(R Z647 u69 69),Z1341,(R u63 (R u43 Z2394 43) 63),Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,Z859,(R u94 Z1634 94),(R u56 Z2769 56)⟩,⟨⟨Z360,Z3966,Z360,Z360⟩,(R (R Z996 u28 28) u52 52),Z1958,Z3158⟩,⟨⟨(R u43 Z497 43),Z4056,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u56 Z1191 56),(R (R Z2274 u100 100) u107 107),Z3439⟩,⟨(R u94 Z681 94),Z1393,(R Z2461 u64 64),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z884,(R u36 Z1726 36),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64)⟩,⟨⟨(R u65 Z415 65),Z3988,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1028,(R u57 (R u43 Z2067 43) 57),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,Z1225,Z2336,Z3510⟩,⟨(R u71 Z736 71),(R u94 Z1537 94),(R u121 Z2519 121),Z3733⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3921,(R Z189 u100 100),(R Z189 u100 100)⟩,Z908,(R u37 Z1876 37),(R u121 Z2939 121)⟩,⟨⟨Z453,Z4010,Z453,Z453⟩,(R Z1075 u69 69),(R Z2143 u58 58),Z3325⟩,⟨⟨Z594,Z4121,Z594,Z594⟩,(R u121 Z1271 121),Z2362,Z3566⟩,⟨Z773,Z1554,(R Z2588 u122 122),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,Z803,Z1590,Z2748⟩,⟨⟨(R u71 Z331 71),Z3950,(R u71 Z331 71),(R u71 Z331 71)⟩,Z954,(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨Z482,Z4039,Z482,Z482⟩,(R u71 Z1163 71),(R u43 Z2230 43),Z3390⟩,⟨Z653,(R (R Z1366 u28 28) u59 59),(R (R Z2433 u107 107) u127 127),Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,Z869,(R u94 Z1647 94),Z2784⟩,⟨⟨(R u71 Z366 71),Z3971,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1002,(R u101 (R u71 Z1999 71) 101),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u43 Z509 43),Z4063,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1196,(R u37 Z2287 37),Z3449⟩,⟨Z705,(R u94 Z1475 94),Z2482,Z3707⟩⟩,⟨⟨⟨Z155,Z3905,Z155,Z155⟩,Z892,Z1755,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z3993,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1046 u5 5),(R u57 (R u43 Z2080 43) 57),Z3302⟩,⟨⟨(R Z569 u28 28),Z4090,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1239 57),Z2342,Z3519⟩,⟨(R u71 Z749 71),(R u94 Z1541 94),(R (R Z2562 u52 52) u58 58),Z3759⟩⟩,⟨⟨⟨Z267,Z3927,Z267,Z267⟩,Z912,(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨Z457,Z4017,Z457,Z457⟩,Z1089,Z2158,Z3331⟩,⟨⟨(R Z598 u92 92),Z4129,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1279 121),Z2369,Z3572⟩,⟨Z777,Z1558,(R Z2593 u122 122),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,Z808,Z1606,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z335 7),(R Z3957 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z971,(R u101 Z1933 101),(R u57 Z3123 57)⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,(R u71 Z1174 71),(R u36 Z2238 36),Z3424⟩,⟨Z665,Z1384,Z2439,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,Z876,(R u37 (R u1 Z1677 1) 37),Z2797⟩,⟨⟨(R u71 Z370 71),Z3978,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1017 u92 92),(R u56 Z2025 56),(R u94 Z3188 94)⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,(R u56 Z1200 56),(R u101 Z2313 101),Z3472⟩,⟨(R u7 Z714 7),(R u94 Z1529 94),Z2486,Z3713⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3909,(R u36 Z159 36),(R u36 Z159 36)⟩,Z899,(R Z1761 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z441,Z4000,Z441,Z441⟩,Z1056,(R Z2112 u107 107),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z573,(R Z4098 u60 60),Z573,Z573⟩,(R u57 Z1248 57),Z2346,Z3527⟩,⟨Z762,(R u94 Z1545 94),Z2568,Z3763⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3935,(R Z296 u69 69),(R Z296 u69 69)⟩,Z917,(R u101 Z1896 101),Z3083⟩,⟨⟨Z462,Z4021,Z462,Z462⟩,(R Z1102 u30 30),(R Z2168 u122 122),Z3336⟩,⟨⟨Z609,Z4138,Z609,Z609⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2374,Z3578⟩,⟨Z782,(R u63 Z1563 63),(R (R (R (R u51 (R Z2619 u35 35) 51) u52 52) u55 55) u59 59),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z823 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z341 7),Z3962,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z992 u28 28) u52 52),(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,Z1184,Z2265,Z3433⟩,⟨(R Z675 u30 30),(R Z1389 u92 92),Z2457,Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z880,(R u101 (R u65 Z1704 65) 101),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z395 1),Z3983,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1021 u92 92),(R u56 (R u36 Z2030 36) 56),(R u94 Z3200 94)⟩,⟨⟨(R Z545 u107 107),(R Z4076 u60 60),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1213,Z2330,Z3500⟩,⟨(R u7 Z722 7),(R u94 Z1533 94),(R u57 Z2493 57),Z3719⟩⟩,⟨⟨⟨Z178,Z3917,Z178,Z178⟩,Z904,(R (R u36 (R Z1842 u35 35) 36) u52 52),(R u121 Z2935 121)⟩,⟨⟨Z447,Z4004,Z447,Z447⟩,Z1067,(R Z2138 u58 58),Z3321⟩,⟨⟨Z579,Z4115,Z579,Z579⟩,(R u57 Z1254 57),Z2351,Z3534⟩,⟨Z769,(R u94 Z1550 94),Z2579,Z3778⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u51 Z924 51),(R u101 (R Z1904 u69 69) 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,(R u94 Z1120 94),(R (R u43 (R Z2194 u35 35) 43) u59 59),Z3341⟩,⟨⟨(R Z625 u5 5),(R Z4155 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u43 Z2383 43),Z3593⟩,⟨Z791,(R u63 Z1568 63),(R (R (R Z2698 u100 100) u115 115) u120 120),Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
