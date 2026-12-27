import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 32438747504683) (lf 69825364418591) (lf 14227767303)) (node (lf 11879587985) (lf 12617949332) (lf 202317522370640) (lf 11543371820)) (node (lf 10330320810210796666888) (lf 680003) (lf 3277083) (lf 1597566)) (node (lf 106113677861009) (lf 51132995625029) (lf 3359067) (lf 106113677861009))) (node (node (lf 1105927) (lf 7449485359) (lf 876643) (lf 100065759117336)) (node (lf 46731190542357) (lf 1548349) (lf 2105533) (lf 117659824472116)) (node (lf 10404369013426501148690) (lf 963883583311200390) (lf 3309867) (lf 16644735060)) (node (lf 3020234789) (lf 52232641470487) (lf 3359079) (lf 3020234789))) (node (node (lf 2751668233) (lf 4362477613) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 99516339658901) (lf 103915996946589) (lf 3252619) (lf 548922)) (node (lf 2214846487) (lf 5167947789) (lf 3277119) (lf 2214846487)) (node (lf 810742502202318980) (lf 136903762026649) (lf 3391859) (lf 810742502202318980))) (node (node (lf 1187975) (lf 3557187619) (lf 893005) (lf 105564391079976)) (node (lf 30238247673875) (lf 8523276319) (lf 3293455) (lf 123158187999296)) (node (lf 35736342732825) (lf 1695943) (lf 3195211) (lf 35736342732825)) (node (lf 22542605918217) (lf 15101305045) (lf 10201653272) (lf 22542605918217)))) (node (node (node (lf 1335443) (lf 10994736874783114616866) (lf 53332690051153) (lf 15033171975)) (node (lf 3422740499) (lf 3691307031) (lf 202317387923504) (lf 123156845821996)) (node (lf 1261025489527668744) (lf 1613893) (lf 3522845) (lf 14362992726)) (node (lf 2885984291) (lf 1531274456545771588) (lf 3408225) (lf 2885984291))) (node (node (lf 581639) (lf 11879702699) (lf 7315677253) (lf 13087473688)) (node (lf 29139004465157) (lf 33539064504349) (lf 15906611389) (lf 12080627764)) (node (lf 33537319477269) (lf 180325276237892) (lf 3178801) (lf 16644751446)) (node (lf 3557072901) (lf 1540282755446358038) (lf 3359083) (lf 3557072901))) (node (node (lf 684626317392527492) (lf 4362477585) (lf 127558852591782) (lf 10469629980)) (node (lf 117110136316053) (lf 4362559543) (lf 3416479) (lf 14227767354)) (node (lf 6375596055) (lf 14832771277) (lf 3473729) (lf 6375596055)) (node (lf 88858040197222780681601030) (lf 1117015867454570648) (lf 3449251) (lf 88858040197222780681601030))) (node (node (lf 1302663) (lf 3959840787) (lf 15906480301) (lf 13892911144)) (node (lf 47832447000599) (lf 4362477601) (lf 3195157) (lf 1597519)) (node (lf 53328528744465) (lf 6510223437) (lf 3375445) (lf 53328528744465)) (node (lf 10920688686960707141640) (lf 14832804045) (lf 11543085063) (lf 10920688686960707141640)))) (node (node (node (lf 872488965) (lf 90673421238059478307651620) (lf 1585320401457250336) (lf 2031623)) (node (lf 10403111059) (lf 1499286) (lf 203416228479026) (lf 100067638165556)) (node (lf 972865490711134356) (lf 565253) (lf 3227943) (lf 15436734566)) (node (lf 11476967587) (lf 121510599237781) (lf 3514795) (lf 11476967587))) (node (node (lf 1630343) (lf 16040452267) (lf 195720318304324) (lf 117657945423896)) (node (lf 83418980840616371454885892) (lf 35738221912093) (lf 17249018081) (lf 13893025846)) (node (lf 51129237020685) (lf 12175328519692063703106) (lf 3473717) (lf 15033417824)) (node (lf 99517413531813) (lf 118761685827734) (lf 3375473) (lf 99517413531813))) (node (node (lf 24740957888517) (lf 106114751766697) (lf 15638249640) (lf 123155772080156)) (node (lf 117110136283269) (lf 8523358255) (lf 3547567) (lf 2031674)) (node (lf 14966595743) (lf 15906611405) (lf 3227975) (lf 14966595743)) (node (lf 100617059377319) (lf 12765570287955625000986) (lf 3359103) (lf 100617059377319))) (node (node (lf 1695919) (lf 1387141674136125476) (lf 8523735147) (lf 126455112319016)) (node (lf 100615985504407) (lf 140750441906352) (lf 3326231) (lf 14362894422)) (node (lf 88521357631641) (lf 123159329751244) (lf 3490133) (lf 88521357631641)) (node (lf 97318121824421) (lf 1008927826794610844) (lf 475143) (lf 97318121824421)))) (node (node (node (lf 13221568645) (lf 8707709976289488486540) (lf 9445746397716005126304) (lf 85772107743256)) (node (lf 29139004465171) (lf 4094124075) (lf 16712007896) (lf 13087703092)) (node (lf 1269787) (lf 112163408068740) (lf 3457321) (lf 1695870)) (node (lf 24741763391523) (lf 120960776315028) (lf 3424613) (lf 24741763391523))) (node (node (lf 2751537157) (lf 4362477615) (lf 1892455) (lf 10201579544)) (node (lf 99516339626131) (lf 12953559221) (lf 141303889002688) (lf 126456051843126)) (node (lf 8117414157133615939732) (lf 1679437) (lf 3473719) (lf 8117414157133615939732)) (node (lf 810742502202319010) (lf 136904298930391) (lf 3482023) (lf 810742502202319010))) (node (node (lf 112710479126669) (lf 797232803100295312) (lf 1941613) (lf 94569274638376)) (node (lf 7822230218758660702340) (lf 8523309111) (lf 3162383) (lf 12885549120)) (node (lf 1318945) (lf 647239) (lf 3424585) (lf 1318945)) (node (lf 127005875364007) (lf 53332555767885) (lf 3473791) (lf 127005875364007))) (node (node (lf 2214731785) (lf 1387141674136010772) (lf 16040706222) (lf 100067101294636)) (node (lf 118209782210711) (lf 1153027620096835744) (lf 3473689) (lf 15436636262)) (node (lf 106113677893785) (lf 6107619411) (lf 3424599) (lf 106113677893785)) (node (lf 792726454291169416) (lf 69825498701911) (lf 1597447) (lf 792726454291169416))))) (node (node (node (node (lf 1204357) (lf 32438613270563) (lf 123160269275294) (lf 14228185172)) (node (lf 7674638256168252833928) (lf 12148048020) (lf 202317522370608) (lf 13892943916)) (node (lf 1261025489527685140) (lf 811075) (lf 3375389) (lf 14227767375)) (node (lf 123708011454617) (lf 51132995624981) (lf 3277149) (lf 123708011454617))) (node (node (lf 73735) (lf 385063) (lf 811043) (lf 10201022488)) (node (lf 29138736029701) (lf 35738222026805) (lf 1941725) (lf 123157382692916)) (node (lf 10604470418) (lf 1035941177349128326) (lf 3391789) (lf 14228111444)) (node (lf 3557105701) (lf 47834326425623) (lf 3408231) (lf 3557105701))) (node (node (lf 79790579942186610048679940) (lf 3288702993) (lf 128108608413863) (lf 10469457948)) (node (lf 117108525703317) (lf 12685058221) (lf 3285391) (lf 1597498)) (node (lf 270367) (lf 7315628109) (lf 3350935) (lf 270367)) (node (lf 1368103) (lf 136904298930329) (lf 3424627) (lf 1368103))) (node (node (lf 1302673) (lf 3557187603) (lf 892973) (lf 11274838056)) (node (lf 47830433718291) (lf 11732696716321784971294) (lf 3326223) (lf 126456722931776)) (node (lf 53328528777241) (lf 1827023) (lf 3244363) (lf 53328528777241)) (node (lf 26940786663433) (lf 123709890928797) (lf 10470088732) (lf 26940786663433)))) (node (node (node (lf 1597587) (lf 11678351531) (lf 53332690051105) (lf 15033491552)) (node (lf 82814444134824463330082835) (lf 1396146124410372118) (lf 811091) (lf 126455380754476)) (node (lf 119307280507029) (lf 5704884293) (lf 3178785) (lf 15033172047)) (node (lf 3422871587) (lf 1531274456545771540) (lf 3440993) (lf 3422871587))) (node (node (lf 1122439) (lf 11879702695) (lf 7315677221) (lf 10201194520)) (node (lf 46732801187861) (lf 33539064438813) (lf 140753327849660) (lf 12214288438)) (node (lf 51129505521685) (lf 180324605132808) (lf 3375413) (lf 14362329174)) (node (lf 95119098552483) (lf 1540278906820018198) (lf 3391851) (lf 95119098552483))) (node (node (lf 756683911430455428) (lf 91880723694654925561987088) (lf 130857387475110) (lf 13892812828)) (node (lf 99516339626117) (lf 8523358267) (lf 3449251) (lf 14362001466)) (node (lf 778271) (lf 15906513101) (lf 3506497) (lf 778271)) (node (lf 88859811120685952352403462) (lf 6376104027) (lf 3187075) (lf 88859811120685952352403462))) (node (node (lf 1433735) (lf 1482805) (lf 15906472108) (lf 116559507521576)) (node (lf 84022336846697872777953286) (lf 1441187618913386528) (lf 3211543) (lf 1695939)) (node (lf 53330676293657) (lf 794705) (lf 3391829) (lf 53330676293657)) (node (lf 1333088032240467976) (lf 121510330736797) (lf 11543830572) (lf 1333088032240467976)))) (node (node (node (lf 1409359877) (lf 90673421238057828838834188) (lf 1585320401323032608) (lf 2031751)) (node (lf 1220629) (lf 12282282134) (lf 141303956185305) (lf 12080070708)) (node (lf 972861642219094152) (lf 5704884293) (lf 3375401) (lf 2031695)) (node (lf 11476983971) (lf 119311307415701) (lf 3539297) (lf 11476983971))) (node (node (lf 1122313) (lf 16040452263) (lf 195720318304292) (lf 123155503644696)) (node (lf 86321931657363) (lf 33538661785629) (lf 17249018049) (lf 116560447045686)) (node (lf 51131384569877) (lf 1695949) (lf 3506485) (lf 16644882534)) (node (lf 95119098552453) (lf 122060220711062) (lf 3408241) (lf 95119098552453))) (node (node (lf 42334217805837) (lf 97318390276241) (lf 16644907176) (lf 126454307012636)) (node (lf 6641530511650192507012) (lf 8523358239) (lf 3383707) (lf 1032250)) (node (lf 10671579287) (lf 15906480269) (lf 3342663) (lf 10671579287)) (node (lf 127005338443943) (lf 1810525) (lf 3383707) (lf 127005338443943))) (node (node (lf 927837191354318982) (lf 1387141674136125460) (lf 8523735143) (lf 16644374568)) (node (lf 118209782161559) (lf 140750441906336) (lf 3375385) (lf 15033172035)) (node (lf 106113677910173) (lf 5839167571) (lf 3539285) (lf 106113677910173)) (node (lf 92919941079177) (lf 1826911) (lf 1105978) (lf 92919941079177)))) (node (node (node (lf 13221601413) (lf 8707709974640019669132) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 46732801122323) (lf 4094124059) (lf 140754200363224) (lf 12080242740)) (node (lf 32437673631771) (lf 1630279) (lf 3506473) (lf 117661971955796)) (node (lf 2751766563) (lf 118761551593620) (lf 3457381) (lf 2751766563))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 61029808136231) (lf 92369446043676)) (node (lf 117108525670547) (lf 106115557073053) (lf 3162371) (lf 16644489270)) (node (lf 8117414157133615939724) (lf 6241787981) (lf 3522871) (lf 8117414157133615939724)) (node (lf 774711505958748292) (lf 136903762043033) (lf 3506545) (lf 774711505958748292))) (node (node (lf 112711552966797) (lf 864788446912512144) (lf 893035) (lf 98967321215016)) (node (lf 7822230220957683957892) (lf 8523309103) (lf 3211535) (lf 13893107776)) (node (lf 53328528793629) (lf 778319) (lf 3457353) (lf 53328528793629)) (node (lf 6715398561535624495238) (lf 53332555767837) (lf 3506559) (lf 6715398561535624495238))) (node (node (lf 5435957257) (lf 103915996881045) (lf 7449976913) (lf 11543199788)) (node (lf 7895918115861830975622) (lf 1597507) (lf 3490073) (lf 2031683)) (node (lf 123705863938201) (lf 5839151123) (lf 3473751) (lf 123705863938201)) (node (lf 1044931881915957384) (lf 53332690001951) (lf 1105987) (lf 1044931881915957384))))) (node (node (node (node (lf 1335429) (lf 58827831877675) (lf 122609909481630) (lf 14362001415)) (node (lf 1543675923) (lf 103366241058964) (lf 1657385143260282928) (lf 116559775957036)) (node (lf 1261021641035644936) (lf 1614019) (lf 3440925) (lf 14228774996)) (node (lf 123708011454609) (lf 46734814781461) (lf 3318163) (lf 123708011454609))) (node (node (lf 188423) (lf 7449468967) (lf 7181492323) (lf 105563317338136)) (node (lf 46730922074117) (lf 35738222026797) (lf 1941693) (lf 126455917625396)) (node (lf 1286173) (lf 4765294601) (lf 3457325) (lf 123159664394326)) (node (lf 2751766533) (lf 52232641372183) (lf 3424615) (lf 2751766533))) (node (node (lf 84122371432581) (lf 4362477609) (lf 130857454854342) (lf 105563585773596)) (node (lf 99516071190661) (lf 12685058205) (lf 3326211) (lf 647226)) (node (lf 6375612447) (lf 7315496973) (lf 3408193) (lf 6375612447)) (node (lf 56627600613411) (lf 1117015867454570708) (lf 3473779) (lf 56627600613411))) (node (node (lf 1433745) (lf 3959873587) (lf 7315497005) (lf 13087604776)) (node (lf 30238650343447) (lf 1581121) (lf 3358995) (lf 16644571200)) (node (lf 53328528777233) (lf 1958095) (lf 3260747) (lf 53328528777233)) (node (lf 10920688686960707141640) (lf 15101305037) (lf 11274616839) (lf 10920688686960707141640)))) (node (node (node (lf 1597603) (lf 11678343330) (lf 1585320401457348688) (lf 15435874311)) (node (lf 10134659219) (lf 12282282134) (lf 811059) (lf 16644407340)) (node (lf 119307280507017) (lf 630853) (lf 3277089) (lf 15034081376)) (node (lf 87650737709102135901454371) (lf 1531270608053633044) (lf 3473761) (lf 87650737709102135901454371))) (node (node (lf 1237127) (lf 16040468655) (lf 6644342821) (lf 13892780056)) (node (lf 46732801122309) (lf 35738221977645) (lf 8523735135) (lf 105565330604086)) (node (lf 51129505521677) (lf 180325276237832) (lf 3391797) (lf 126458870415456)) (node (lf 99517145063587) (lf 122060287959238) (lf 3457387) (lf 99517145063587))) (node (node (lf 1155085) (lf 106114751783085) (lf 136904835915945) (lf 116558702215196)) (node (lf 117108525670533) (lf 4362526751) (lf 3482023) (lf 15033172026)) (node (lf 10805829787) (lf 15906480325) (lf 3522881) (lf 10805829787)) (node (lf 100616656707747) (lf 6241869907) (lf 3219847) (lf 100616656707747))) (node (node (lf 1433759) (lf 33538661720085) (lf 1957999) (lf 117659019165736)) (node (lf 84023517546408279781031942) (lf 141300197630113) (lf 3227927) (lf 14227767363)) (node (lf 53330676293649) (lf 6510223377) (lf 3424597) (lf 53330676293649)) (node (lf 1333091880732508168) (lf 14832803997) (lf 12080701492) (lf 1333091880732508168)))) (node (node (node (lf 2483101701) (lf 90673421238059478307602444) (lf 9445746397716005191888) (lf 1032199)) (node (lf 29138736029715) (lf 12282282134) (lf 17181909224) (lf 105565196386356)) (node (lf 972865490711134344) (lf 5704818693) (lf 3408169) (lf 2031823)) (node (lf 93469629776035) (lf 120960776315076) (lf 3375461) (lf 93469629776035))) (node (node (lf 22541666164741) (lf 1450033) (lf 195719646969892) (lf 126454038577176)) (node (lf 99516071190675) (lf 106115557138605) (lf 17248821441) (lf 117659958689846)) (node (lf 85837127663781805736280084) (lf 1679555) (lf 3522869) (lf 15436071014)) (node (lf 99517145063557) (lf 136903762043093) (lf 3441009) (lf 99517145063557))) (node (node (lf 9887797112474236461060) (lf 106114751766673) (lf 7449976939) (lf 16644276252)) (node (lf 7822122132367603810436) (lf 3959873583) (lf 3227913) (lf 12885450816)) (node (lf 14966579355) (lf 8707854109071898083468) (lf 3375433) (lf 14966579355)) (node (lf 127005875314855) (lf 53332555817045) (lf 3408255) (lf 127005875314855))) (node (node (lf 1140957193) (lf 1387137825643986964) (lf 8523735087) (lf 11275321384)) (node (lf 100615985488019) (lf 1153027620096835744) (lf 3408153) (lf 15033983072)) (node (lf 106113677910169) (lf 6107603027) (lf 3359063) (lf 106113677910169)) (node (lf 128104447402149) (lf 53332690034775) (lf 12885426183) (lf 128104447402149)))) (node (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 9445746396616225063072) (lf 94568200896536)) (node (lf 15944596496389) (lf 3959775259) (lf 2105581) (lf 13893009460)) (node (lf 50031738724379) (lf 6912925767) (lf 3522857) (lf 123159530176596)) (node (lf 3557072931) (lf 120960574849172) (lf 3506533) (lf 3557072931))) (node (node (lf 1677860873) (lf 26941055115281) (lf 1612349146651181126) (lf 94568469331996)) (node (lf 117110136283283) (lf 12953559213) (lf 3195139) (lf 12214845494)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 3359035) (lf 8117414155484147122316)) (node (lf 810740302977712260) (lf 136904298930389) (lf 3539313) (lf 810740302977712260))) (node (node (lf 918828892453707908) (lf 3691421747) (lf 7315742765) (lf 100066832859176)) (node (lf 7822230220957885309060) (lf 8523309087) (lf 3244303) (lf 116561118134336)) (node (lf 53328528793625) (lf 909391) (lf 3490121) (lf 53328528793625)) (node (lf 8486285992611741450374) (lf 53332555702301) (lf 3539327) (lf 8486285992611741450374))) (node (node (lf 10805715085) (lf 103366241058964) (lf 7449976881) (lf 105564659515436)) (node (lf 1253401) (lf 565315) (lf 3522841) (lf 2031811)) (node (lf 106113677893777) (lf 6107586579) (lf 3490135) (lf 106113677893777)) (node (lf 1044931881915941000) (lf 69825498701855) (lf 1105999) (lf 1044931881915941000))))) (node (node (node (node (lf 1597573) (lf 10994520702001000833058) (lf 1843297) (lf 14362402902)) (node (lf 1812127763) (lf 1499191) (lf 202317522141232) (lf 117659287601196)) (node (lf 1261025489527685128) (lf 1630403) (lf 3490077) (lf 14362001487)) (node (lf 8265006124671624741008) (lf 51132995510293) (lf 3375457) (lf 8265006124671624741008))) (node (node (lf 319495) (lf 909359) (lf 6913024035) (lf 10201096216)) (node (lf 46732801155093) (lf 33539064504365) (lf 17248788669) (lf 16644472884)) (node (lf 15944730714125) (lf 5436383241) (lf 3522861) (lf 126458199326806)) (node (lf 3557138469) (lf 1540282755446358086) (lf 3457383) (lf 3557138469))) (node (node (lf 92919001391241) (lf 3288670225) (lf 130857454854310) (lf 13087506460)) (node (lf 117108257235077) (lf 12684992669) (lf 3350935) (lf 1695802)) (node (lf 253975) (lf 14027432133) (lf 3440961) (lf 253975)) (node (lf 56628540153895) (lf 1008925627905638552) (lf 3252619) (lf 56628540153895))) (node (node (lf 1695889) (lf 3959840803) (lf 7315497005) (lf 11274936360)) (node (lf 47830836387863) (lf 4362575905) (lf 3178773) (lf 12885934144)) (node (lf 53330676293661) (lf 1712209) (lf 3342667) (lf 53330676293661)) (node (lf 1333091880732508196) (lf 15101304989) (lf 11275395112) (lf 1333091880732508196)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 1585320401457348640) (lf 15436144742)) (node (lf 10403094675) (lf 1499302) (lf 679987) (lf 11543756844)) (node (lf 720660063086346376) (lf 696389) (lf 3359011) (lf 15435874383)) (node (lf 11208532131) (lf 1531274456545656852) (lf 3490145) (lf 11208532131))) (node (node (lf 1368199) (lf 11745452199) (lf 7315431461) (lf 116558433779736)) (node (lf 83418980732527781374738436) (lf 35738221977629) (lf 210015244632158) (lf 13087719478)) (node (lf 51131384602653) (lf 180325276221448) (lf 3424565) (lf 16644833376)) (node (lf 99517413499043) (lf 122060287959190) (lf 3285391) (lf 99517413499043))) (node (node (lf 24740957921293) (lf 106114751783081) (lf 16644907238) (lf 117658213859356)) (node (lf 117110136348821) (lf 8523358263) (lf 3514795) (lf 15435874362)) (node (lf 10805829783) (lf 13758931085) (lf 3547567) (lf 10805829783)) (node (lf 127004935774371) (lf 6376087635) (lf 3416479) (lf 127004935774371))) (node (node (lf 1695903) (lf 11363464594523139899412) (lf 7449960551) (lf 123156577386536)) (node (lf 100615582834835) (lf 106115489988768) (lf 3277079) (lf 14228676692)) (node (lf 87045020344130017658339344) (lf 6510223377) (lf 3473749) (lf 87045020344130017658339344)) (node (lf 1333091880732491784) (lf 14832738461) (lf 12214919222) (lf 1333091880732491784)))) (node (node (node (lf 10000343173) (lf 130304007577765) (lf 9445746397716005191840) (lf 1106046)) (node (lf 46730922074131) (lf 12282282134) (lf 17181909208) (lf 12080144436)) (node (lf 972865490711117960) (lf 117111747289221) (lf 3424553) (lf 1032271)) (node (lf 1351717) (lf 990910679573102740) (lf 3391845) (lf 1351717))) (node (node (lf 1677795333) (lf 3288719401) (lf 195720318058532) (lf 16644243480)) (node (lf 117108257235091) (lf 106115557138589) (lf 141303956119745) (lf 123157516910646)) (node (lf 85837127663781805736230924) (lf 13826097346) (lf 3359031) (lf 2031742)) (node (lf 99517413499013) (lf 119311441764505) (lf 3457393) (lf 99517413499013))) (node (node (lf 95117487743109) (lf 106114751733905) (lf 13355938164705535475754) (lf 10470015004)) (node (lf 7822230220957885309074) (lf 3959873567) (lf 3178765) (lf 13087801408)) (node (lf 14966579351) (lf 663631) (lf 3408201) (lf 14966579351)) (node (lf 127005875298467) (lf 53332555816989) (lf 3441023) (lf 127005875298467))) (node (node (lf 5435957261) (lf 11363464594523139899412) (lf 69826438291503) (lf 98967589650476)) (node (lf 118209782145171) (lf 140750441808032) (lf 3424537) (lf 15435874371)) (node (lf 123708011454623) (lf 5704933395) (lf 3408215) (lf 123708011454623)) (node (lf 128104984289445) (lf 69825498701915) (lf 12886007872) (lf 128104984289445)))) (node (node (node (lf 13221666949) (lf 1433647) (lf 843875) (lf 98966247473176)) (node (lf 29139004497941) (lf 11584825526706189451290) (lf 2105565) (lf 116560312827956)) (node (lf 10404224882845128286226) (lf 98531217821735768159698950) (lf 3195179) (lf 126458065109076)) (node (lf 29140078370853) (lf 1761367) (lf 3539301) (lf 29140078370853))) (node (node (lf 2751602697) (lf 3288703017) (lf 1612349146651181094) (lf 98966515908636)) (node (lf 86321931657349) (lf 12953559197) (lf 3227907) (lf 12885426234)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 3391803) (lf 8117414157133615890572)) (node (lf 810742502000967812) (lf 123709622493337) (lf 3359091) (lf 810742502000967812))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 7315742765) (lf 11274764328)) (node (lf 1237015) (lf 8523276335) (lf 3260687) (lf 117660629778496)) (node (lf 53330676293663) (lf 1712335) (lf 3539273) (lf 53330676293663)) (node (lf 1384489) (lf 12839352759550854397980) (lf 10200743943) (lf 1384489))) (node (node (lf 10805715081) (lf 12617949348) (lf 7315529777) (lf 13087637548)) (node (lf 13745439023113) (lf 581699) (lf 3195163) (lf 1032259)) (node (lf 123708011454621) (lf 1744981) (lf 3539287) (lf 123708011454621)) (node (lf 1400875) (lf 69825364451415) (lf 1695879) (lf 1400875))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c18781190e321c0421b84630d1e0b0c140874b0956024c39883d30e761ebc1b586570ad6059c3d9473d861e046438087190c2e12cc15c8497050209fc0498197003a1e843a584ab0e620f4c425856b0ade132426685570b3610d421b841f0e6a113433a836b08c60cbc34780410fba1cf431c47a1861e185c3808459086e165c2cd84c9099a155c2b7838d071e21441b987310e560dac1ed83bb065e195c31c87ef008219d22bac4691059102618e8373061e107c3d085bf0b82134c26485550ad215dc194838908120e9a0ffc0f30761046635487010e320cdc08c845908d207fc3478531034e15c6266859b099d14be2058102899f0c3c21b425385221af20b8c68f104a195a0a9c16b0205046639b885309621cc424f84a110aa1b9c36987010e320cdc354884704be0c3c1b5811904e2216c29685310a66124c26484cd099e155c2cd8571065e15d43d78033012602ac05386570c72016c089813d012302440a9411984be1c6430b8197034e068c3478675023209cc04980ab014e195c31c805b0436087409f822904a605c208cc52f0eae069c347819704be14ac29984d3099e14f42b881190cae2186055884c90b71cdc42984b10e620dac36987010e320cdc3548847061e097c138852d0a62132426685570b3620ac21a841f0e69214e36987010e320cdc3548737108e097c42980ab0cae1cec25582c70d1e069c1388531099a166c18784950aeb1a3c231857490a71b4c3808719066e1aa439b884710a6195c39d84ab058e216a42fc41f10bb118c219485b8d1e069c12f827310b314cc26785710a6213342cd8857861e1eba429c6d30e021c6419b86a90e6e211c42947af8f5e10d242ac7370da61c0438c83370d52211c25988490cae02ac429c25f04e614cc2c88571092e2134398885187721cac427c30f0f6921361ed884b861e0e3a424c73b057e12aa423c2a3103e211625986e690870b240e18841851e1af241fc4a1092920f60b5883490770eec24b483982c620d241bc2450fb520d6020810890670f0c24b483189620bac0b38730905b0af425984aa83ff1b4c12f87010e3220b419b4119858e016c10d821d03fe08d414f82eb0232056409d482f81e60a42416c49d08d2207c3b7868e90571c6418783290636204a412c2c7104920a607b8292904f029c1c6482580b604f410d811903fe0a7a411c2bf02f212ac410c353027d207e38c870105420aa415386570d1e1cec23484aa8acb073414744c38662130c2b2422f80b608720c9c22f032608320a9c153024513ee2c884fa903b1d5c27b481b890e0ca4236831b08952066153825f0ee1205e1b5832c902b03cc149474b8e9612aa2bac431086e107c0d381a30d16113432c4541814e09e20e0c5d30ae906e60dc80050381139e0c0825705ed0b8e02f82e309be16bc2a044bb810201ca057c001015e12ec2e584e690271114224823308f120460788072901f192c3238336901b097c15182709017107c21948098b9a12f2403c37307512016195807b065105c60b880729007029c139848f0719200620f843e8fff1d5413847fd83461a9a2b6c5c90ad91fee23984808ac315841984507899e141a3fcc0c1058a0a023fbc4c90ad60e323fac67d054e1afa278c2cf0da5131e2788331098e159a3f9c0b905011fc616287ef850209fc05c87428fdb0ab4151867a8fd70a8c32147e983f6063c0fe47978f2e16823f3c1d100e51f963bc838c8fc7030c1f683988fc31de413b47df886a166c266853104f11f760d787a28fb709e43ecc52d0992151417547d783621e8a3eac4b309291f4e12e82748fa30f043e7c4b3092d1f362cd85b90add1f2e0e8828c8f9312c437047c7839a0a4a127c24f03a207ea3e2c4cd0a61142626885088a4b16e429247c3849e01ca3e0c5b30f7f173c2cb473f8e7e1ef60d6827e8f7710dc2cb84c90b6612223dcc2b904fd1ede3a784aa8f6b0dcc1c647b38992162420947b1883e1b8a27fc5cd09fd148e2e785228f5f122c1c647ad88261e3e3c7856a8f5702d414047a98a621e9e266859b0869147e2e6851e8f4b0ad413f47a3858609fa377c6ef001d1e861b984908b3317242cc46c38d8617cc007479f8d2a12cc353479d895e17442c3479b8ebe144a3ccc3b5092d1e5e2e985b08a6f14dc2e984f28f2b017c19884db0b9a15823c9c54b0b1f16442c74791878212623c7c5cf0b111e362e885b08f1702f41404789894209fa2d2c5c90b491e1e064878585720a0229dc4d10a7517462e985d08f0709fc14080bd0e851e061fc840e8eff0fcc25745798bae17242bc453589a214d23bec52d0ef7173c27a47798ed214ca3bbc0b707311dd60cb81fc8ee716fc2484285819e0a122a9c55309c7017c26384e28ee3067c138476f834e09c23b6c09305011dae0d182708ed3133c2b84767843a08640c8820c8ecb0f0424b47638b2a1d862e985a08ebf174c29b475d811a0a4a3adc0030eb300240dd47578b92151a260c00100be12f42e684da897f000426084be8eab14c43a9c5b90b351d4612e82728a9b13442a6474f87d20cda3a6c5cf0ad51d2e1f283368e93000419884bf0b8e158a265c4cb0a5d1d1e2e7852c8a5313642e585288e8b06c413f4743835a06d400747418d920c3c1c4473f84fe0a040da873d816a003a39dc3ef066d1ce61b483dd0825) (ReplayFast.packedGroup 6 0x170c24844e58b82124222bc5a908ad13862d6845689bb16ac22b43d18b020f420c6c50f0319022e272808a80bf138402f44d989b2017a262c4dd00bd0006262800081cb0094072431f87de208a0e5c0270395072601381c881d7009407540438046010a076c029063d012e01280ec805700ac0254049805601221b8c35f06e103ee01680fa83bb00bc0ee41db805e076a201c36308050c66182831888f30d9423c440586c61012190c30706410c8e1838322911f11cc400488d86e603a41d444df89be017a404c001101213aa25ec4bd0001222e240848908e2091c3ca453d8ba614f2444c48d0865221e07b82908ee7174c3b940f981f20a42294c52904e521ae363886a8803068c30d43ff88020ffc3ca4385870a0e22285c05f02de13642e5850a8b5f11cc367441b86c60d7c20d44df8b5e137a442c6cd0da60fe4365488384ea14640f3438589160e1421a488186e60e2a3f3c291051e03c43f3487f84ae1f0a041c047010521f61b983aa90f30dac244486b8be601ca433c0df075f0fcc1d7485b86f20fd41d344d58b8e1352424c31d108f0ca41d381c10aa9210e12882f0908309cc3bc838a8acf0e6439143318ace0cc2418c0a7103d20960d181ee903b041c40e82ea903f04243be82728fa7097c15182728f8b046439147b783a20a3a3c1c3ed07391d3e2c584128e970adc13e45bf86e60c3c1c687cd0861039607280e1098116860d187d28ad70c3c3a5452d84ea14a6247838a8a331f1428c44fd896e13de1dc849689a7095412680728497092c294805e89a30ef4264c4b7092d094e30b870102e2046412986d309421c8c05e80d1001e1cdc25986e704fe063c42043a1808207ba18bc5c909ed094e354873702e212c439884b30dce1b4c3808719066e211c1d0834f02321c8c18b825f0126128424e861704e614b426484f50a8a094c31c80c3016e195c0078831046a0904122868f0cea06ac10e425382d6094c08143a18da6097c04981710e321c0408c87230e9e0cdc30b83950e6e12cc1e083bd0926211c1da86e70c721cc4190872b02d60dac40982730e6a14ac296841f0741133626884fc82e305c439881190e461cdc1c9c3bd092d05c608c87230da6185c3808737099a19d442d844d0e6a0dac20f81710d521e643c1872b05720b0c18e86e70d1e118c12084890b62134c2d08843088105c639b84cd0cea216c2268735083e0dac43586390e321c0408c87230e9e0cdc369881f0ad616fc184839307320ed4395831d0652155c264817087270e4c24b45bf8e021c6408c87230e6e133433a885b089a1cd420f86d3066e207c12f836b10d618e4433874f072a0e741da80930e5609cc295852d0743134c26485bf09ea162424881030742104226dc4db00bd15ae369825f0e321c0408c87230e9e0cdc22c8469069a1a3c1ce81a7012621b421944cd8e6e21ac31c88670e321c0408c87230e9e0cdc369861703be13342528469069a1a3c1ca839d03420ed404983210f660104373856b0d52207c137456b82321c8c38c86170e0202f4068800f04fe12540c7882508a11336435863910ce046439187010e321b4c3db804110f215ac35482b905861b9c347823b034207bc28c84cd09f2041c129c2c901be094a2b5c0930e021c6408c87230f6e0a8443586390e9e0cdc36981a3013e05c432b84c910920b1c28a86e70ad61a3a43dc7470aad21e602082a104de1aa415c82c505861b9c32b868f047620e40d0877b03dd09be12f81a304de21de3be810890eb070c1494873863a21c620f843c90d70464435872290df0324140486d8eaa09da433c1190e46219c31c886b8eca1cda434c0cf0501219e3808719066e0464391874f10d21cc40ac8867077a1cda434c15902c605ac32b86e7057e0bca29fc16b0e6105c612f852d0a7e09cc138809f032e069c0b84867883a0d1c1ca486582aa048a431c05b04352106164884090b7125439b4855899a1462429c4b1092d1fc638086170fe1082e114820a90a30754147483f831e0a3a415c08d052111fe0b180a107b6104c1c5847f091610ca1a4c34b069212aa412c44b08f208b4178478982b20bca3abc6e709661cda39fc73f03dd145e2e485168ad708ec0f7443b814220e208cc11908751026258873082331cdc2048119012615aa39fc7570a2d15ae24a84a1050110ee39b8409023210ec0cb8789092910ee39b8409107e0c3c2b584c90b6616242ab85150e6e102439f8675092a1cdc204830f096612c43738731048a0dac0f3848710560ca421d87348e7f046430b8701092a1fc439f84b30962195c31c86e70e6205841ed87ef86d6104a39ec19704fd166e3e6838c8813102439b4597832e0a0a2b1c563066115ae2b585970f5d102608c86d30e7a1b9c2cd84a10962124c140827f0e62024c0cb836b081219d43a186390182195c0b387ad87b61eb4425474382d61eca204c7190c2e1c043a1844d03ea023439a832305260ec435e872b04ca10223d9c245008207bc3d0c1090ef714642dc84f88e771dec2b5459b8232125c2cd84a5050209fc04981970f41166e24b830f02321cec2cd84cd0ade1ecc0498281058a195c050863907860eec398872b07b60dcc1c447b3871e21441e9873109560f6c16286568e770c3c08c873b032e1e8c34781a10cea113439a84630e97107c218473b8e7a)) (q (ReplayFast.packedGroup 6 0x4741a2804b08aa131a457c4ab04fe0a0400e846b03760d4c004818f01aa0a4c048813a8bc3178434848ad809a091437586ab0d2622a412288ab05420b1417581610c8522ae147866504fe0a040c7801d0375227634e889c9153151c18b851700822292453c1a1086522960f781ed032e070c14182930126037c0824893811a03ea303c04103de181c28a485d8d3a224c25546eb859605c2303c7bf099d1076358800d000e002c2e04153896212cc070804d083a1aac35f86930d9a09140b586070d9622140a982a1058a0bac321854b07b6163c20741538502024c0a984f381be0a420a9c37302a60ea40e084f28c0f12cc35f84b10d9a05ac12286070d9e107c37582a105860bac33d85450342118c3df84328dd71b3c20f827f0502065c049801d0522037c07b81530d8613d43ee87bf10ba19ea374c36b090e16f42da85bb099a1ba2303c6bf0d9a05ac12286eb05d60a84148828f04fe0a0407b81d7003a1b0a20ec04d083a181c3cf488d8f82120a378c6f1090d1b5e2c785ba8d3302e42dc46078d32010430346998966065c3d181a10cf9181e2ff84b306d60c3c3dd832f0cfa155c161874d0f7e0a0404987ae883b107402645018596046220ec245096210740cb850102d61bac17582cb054209fc3544501832e1a8c0d087a30d11107612284b1008207bc28d84fb0aba163c16586d6846708cc23c404d8c46181c280888d0c6210041b9825f083a189434c861d054e08fc0264131813602b43a4404d88c6133c187859f0b3a149c29a8769042a09dc1c4804d0262024c30c889f857e04fa2bcc4af0af20e9a446c501083a189434c861d092e067c1dc8633061e1eee11f846306d61eea357c41f061e10d2323c3d507b20cc2303c61f0a5e1abc303460b803a20fc0dd46078c620dcc323830f0c0e182c267859f0b3a149c3b4838d0712024c14082a105860b1430e8619026208523afc407078d1abe30f8497077218cc1b586470d5d1bc62dd858f08251abe303860b09121f042674647847e0914448861c8c17065c0d087a30c39181e22c846309560b0c30e452f8a02188a283c4710a9d14062598625083b0b2c31c412181d20dcc2958533038213ec3b4812085eb15642da42df883e1102090c88d0a5e0e2a070c6f100a61afc36886c90c4612cc30186070cf60974053819f04ea14ac29985310ebe13ec28387690b1e215429285a70da612cc301867b0d8a17c417082df05ea0a8415f864301c20484366412d800e191a090c463047e04b436583b9083a0d9c24440e18116058c1ed84df0206103c09a850101c20fdc09042f589660bd411a860b0512079a305c0410209180e15e866480a7014c305437d90aa07ba14ec0070c05078e38a81e284071c5434682bd03c71bf435740e587ee0ff43ca408b807605a408440538de2227a028c2d705aa138c2628265042a08440298051053a080c1028331097e03941be808a825b03a4096828b020a078c10a418d8406109c0c6412d86e603a41c5812d020508f611e804f0429184e38282bd0dfa184a451c0a7034609d2377c0070ddd228642a823f03dd21ee13a887b065d227e16c884502e12276006800b000e16da44dc00d0016001c2dc48998a3a157a44bc6950f3e225634e82bd105a224e37e8469001a002c2db4891858612ac2e382f9042e1e8a2e3c4ab08d21b6c37e800d0b8d1a6631682bd0d31208e06580b90b8519963638664902f029c13947c9835e09fa332c6fd0cc91a6637e86988e9f1fcc007470186d21e5237ec4ab08d2001a37cc1a10deb118c26746f1859213c236bc73102d61b5a377c00b001a150a375c5470a9605ac18b86e98ab2163c36bc04106d620d42f6c32f070e104a21dc16307b617b421d46af895611a43014699895611a433fc00d00161712332c4ab08d2191e006800b0d8518a602088168c2712ac23485c9801a17222f0c5e10d59182e16c87368c0f1afc2f086928c07003400585c28bff12cc3e445fd8f9e19f22fdc2d902e117e60b188390bdb0dac18b874e8bd708fc244455386b2154c07645e7848212222f1c4630911178615c84b305e5174e03182588b9f06840f745cd84c2098c25f435186a20d341ce45cb88421dca2e4c00b0b59171e00585b8801f182c00745c58bc217222e1c6130b8d17062f785c48b7317dc2e145b78bda17022d6c6030ddd16ae30385b88b53183c2db45918bc616b22c2c6170b5515862f385a88a8717ac2c843378bfa1582010c0210a850c1e018830685f717ec17d432186c20c82191c36106450bfe2ff858481db0d6417f80ec801b003419b4007800e0cda005c00b066d003e37a800e8b9318a400745c78dfa003a2e2c6af001d170e36b800e8b831a6400745b98de2003a2dbc6f9001d16b6323800e8b571c0400745a98cca003a2c8c67f001d1616375800e8ac31ba400745438bf2003a183c307001d0bee17d800e866b0cd40074305860a003a000c5430001017e2c2805e8a23171c28844ed8b8e13b22a8c5c70aa1153e2e68560897b173425e44e98b9a13a226cc5cb09b114762a7851c8a4f153c293450f8b92143a2acc5c90ab113962e784e489bb173c26e457d8b2215f22aec5910ab913862dc84e08b4f16e42db45818b72169a2adc5b90ab5115e2e9845687a3174c1e8418d8ba60632045c5d3011512462e284908a1f) (ReplayFast.packedGroup 6 0x156c2b487610382107c18e8431074e10f4402845508ee0ffa486c4b109ee1b2c1e983e71212190c2b980a1099a234c485c8dd0d9d1e8615082c5058e1a4c33d81a70f41241625888f70d7e12540cb82a1096213dc24b86cb07860dcc311830f120e190c1628904920f13dc3658373120e02841c6490986e60dfc3a049078ae615bc266875311a61abc36748d3889a125c32f83c311a6188a47bc6c711ed241634987a18f421502481c4b10929240625888328d87031405a86c28daf0f6c1b581670dad239644288e491c7238c33248ff8956238e36388e291fb058c08148fb848a05ac37488f988e61b4a47bc12d07ca12aa47ac04111e707bc3bd810691e306d40d686c28daf104c36b848891df0a04253849691db156c2c648eb848a0e82474c3b5075a0ec4473c15708051cfe39f82ea91cb0dac42448e387d204b234cc6990cf923861da83ac91bf06a413a48dd861e107c18e85bf0f6a15a42b787610ab610f423d832890071d1c3a688028a7f068c29f848d09161f9413a453f834614fa464c0c3073114e62c08538813b0e541cc801f063100d601a809d02112046147829103b2204222fc45f11910de61bc837b0e91039e07380e309811e36257878d0901236e18b858a915f09fc14081af115d23661fc84ae91af041c08480df0126079614982830386065c0f248d5856e0a0239dc38d0e760412469c0a102c220d2468c72d09fa1c9a452c63d0fe6150a17ac35706b2229417a832c919f156c2b74699858209fc140801d035e1a62466c0930f69232e1bb838c9193108445341498282052420748c7819602e42d6426984d20ddc2724225844a08840f348c583ce070c14743158ac6108c25f4289851207b20d2c7bf0e9a0c540d287ae9187185437f87949183194405c80cb001d22c61ab835d090115c621188b087a315c41e88794800306740004153832e054a198c035034a07ba0a9c89b02a611842a7400188c2116c217833100020ddc04b838c8b931c142e4467f8c5a001c33f48bf895604fc1a9889c917b107423486788b8f171c33e48bb84be205a45cc469113922de11f82450cf922d615082bd0a82067c33d48b38346079a458c19b086522be05c80cb0d8519fe316867e915b059420945078912141c1b784da8b8b02e406585c491530ae41628644914b0d5c1ae848691470b0c162863c91070d5c1ad841086d30da41ec840c9013063c14943d186020bf41c6437586ea0f541fb83d08de30dcc1bb88090095178e1ae835b095d119618083030ee5117611f850708ba11942a745078912120c1b4850682a7226c21b83130a9d013602681530ce50d5633486f082a7197c0a9865d05b219d20f1c50f0bad054e32f81e30cb6178c1aa81530cc1178e32f84b30bc51d66230856283c719ac0f1861a8de3001c006800b0ac1078e0f185e386aa1982280c30f07190d56165867483c712cc111865903c6125c12f83550cde0ee43368373014e069c18787a104ed0d562598355046a0bda1aac25f0966078c111865906d6029c2f185bd0a6a069c13b4223857a0bca0f1c2a105e5046e0b183db06d61bc2070c6d7090d0136070804d0da21d640f1811b0dc9080e2d3853083c7088c31b872104061a9c12f80a703c60a8415e827306aa1a3223fc473095d078e353825f03c61a344518355833e0df2101c23f0405088e39086370d761a9c08d86e5096a1cbc39b825f0e2a127414e83390d4e029c38986110df61ff413a85330a6213ec3b4858f0ea6022c3d7889711360c241988223047e08dc23f868d01ca138c32a805b02ba0d541b38410844709d429984fb0116220c0e182230a02040a44dc45b084210ca44bc37507aa0e2a111c15d0446138a42cc2cb0dc91d6635d86eb0dca0ae4140827f003a216444b875901a9225e41f882290b30ae4140827f003a1f7441585c28dd7046c368425b80da018c12d411b85961cda026c0e1009a1b2431786b302361a7c12f88590dd61b743098685054e1a7c3098685033e08fc1be82708dd71bac36445c9800e172242cc4b309621b7438e82a3048a05ac17585450e8e068c40686dc82371b2408d86eb0dba054e15c8152823712cc36e82cb0e450136026811a8a7f10d42cf859d0a6a1da413a848f104d140606f8292809b0134280853f014e068c42c827904ea0a8412f82f30d7d224636d889a8fb71b841dc86de86fb14c4020837c8f4314cc3b488268ae3009401181048a03091429f80a70f420584280864303461f4c3f6867b0a82118c2b885308f4317843d0866503460a843ed47d3858e19923d3c19f074117863e982a30fb114fe259853f0d7e097c05381a310b209d229fc4b1014e091429f85e10d991e863f6867b033e1f6a3a1c2d105a613122f0c0a703461d0a2cdc7a1104914fe3e982a30e8e151417582cb0a7d14263df8556898f1e9c2b74153912222ba09bc8a905d5046e0a980e1009a22b409b86950d26225c33b8497047e0bcc15082bf0c7e028408d84c70d41046e050869b0d2e0e7c1dc811b0d4504de45685e1009a224424b88af05420ae4162867d0c8a08fc28481370d7d142615c82c50c8a0284448867d0dbe131e1b9846303420c3c2cd84ce868b147426688a4826f028436c86d5073e0ee4370811b82c60f6c020836b0826164c2c68509099a169c09a81370202122424380870236))) (q (q (ReplayFast.packedGroup 6 0x238c36582c7063a190c04f85a10822161c2c981c10a6a0e9c24782728b4303fc36683f90da5130629b86bf025a03fc366816b06d6046c120867b061e200c2c4841307a60f6c3e986428237089432f84c10d2615dc36780ff0d9a0dac29b86bf0c06188c0b585af090e16cc2dd87bf0b1e104444287990d92046c2b5864308b20b142d04603844a197c2bb86cf092e03fc366836b0eca0eec36486cb061e0c741b98885108d130607f86cd06d6089432f84c10c4616bc24385b10ec215dc3678497077621cc36545af844a197c2bb88f90d9d15de2268494898303fc366836b044a197c29b86bf02d613040b88495089a16bc243412d8a6e1afc15082af0fda190c09685a0898314dc35f80ff0d9a16f42dd854d0b1e0bac20982a10fda0f4c332445d86d6121a112c5370d7e089427886aa86cf0d9c0b387d886cf09743b542e382d6059c311864307822322096c6c708d204b2130c6650cf508962bb86230eca1b2424b83bb0d960dcc07f86cd06d60d9c22c82870a6e1afc12288ab044a12ac30183d30b121d343a0422581fe1b3429b86bf048a121c36585f10d8a0a8411285870b2607042a6853505d6057c0b3816d044e0b8c32184c507f20b1c16284ed100e19ec34980eb04c61dc2112c0ff0d9a14dc35f8245090e1b2c22e8225110a1042112c5470a2e15143a382a10a6e1afc07f86cd0be21b04362815f02ce05b432182c7058a19ec349819f0ee209e4112826304c202b4260445d854203fc36685370d7e091424385f10d821b14175815f02ce05b4113864305c6136c16383f90cf610341ea845c915714dc35f80ff0d9a16f42dd854d0a3a163c30182a105d6059c32182c7058a19ec349819f1189180e25583d302320fe420645778a6e1afc07f86cd02d60d9c122857705420bac2a287470542118c33d82c3058e1a4c32181a3013e09e22bbc0ff0d9a0d9c22c88ff0b421b2421d864286cf14dc35f824501fe1b342bb867b0c06188c24b876507761b2436586d706d6190c24487d30b660f4c1b346038a6e1afc07f86030d99229e15086c3832e068c13f86928c0705ac122836b008212242de854d099a1474175810911d6235c13686928aef14dc35f824501fe1b341b584890b7a16cc28e87bf0342133c36488eb0eca188a29bc0ff0d9a12cc3ea85770c46180c36188e311fe19ec22c85370d9e113432f823f03420dac450c489100b11dc2de47c381d21e2447945378a6e1b2c30184b30d8623fc22c80ff0d9a107c1b5831d0da611cc3fd87978f2e10f2361c5770a6e12cc07f86c28f3b15bc3a9873d08691b0e1e384968c0715dc31180ff0d9a0afc321816305721a4c04f82bd0cf61f5436186cf06d6180a361c44d0cbe08fc020859a8c0715dc31180ff0d9a0afc32181630a6e1b34369888508e61e7420845778f86197c3e783c10d9214dc25980ff0d9a0dac2bb856f0ada1d4c2c586c3099e118c33d860307a6221420646c3832e068c0d086930cf60ae43ee86c304f915de3e783c10d920c3c29b86cb06e612cc07f86cd12120e341e983db0126190c15f831f100a12aa0f0c5770af61efc2ad8581086a0cac0f084408f8714dc36587cf07821b241b987d501fe1b3422686cf061e23923d6c43d0edb16942eb88d88a7f10cc4538197034619ec3d186928a6f12cc29b883b0c4514de3ea84b301fe1b3429f865f089a1b3c3cc836b083e1b2418785370d561db43d086430b42116421885990b6a1fec36945a18d8e168425547a186d6037605080dc8edb0ae415f82bd0d26190c33d825d014e0f6c0d3875d84ea16fe3bc884a8a6f1f54187844d0d9e107c07f86cd0a6e16fc349875d057e0af4321867b07b6069c263884a8ebb14dc07f86cd06d612cc36385f304ae190c06ec1630f59035e06b800301b9095e12b82f302e61f0c178425782fa095c17c45bf857209fc14081f50eba23c229fc4b3092e0ed4364853f0a6f029c29b86928a7f03fc36685bf0c860afc187853f0d2609fc45781970f7619ea2dfc0ff08761b322d0c3ef025914de15c876c89530a2c29b810486cf1d344844121814e04842d040ff8d8e04b425883e5095212ac22c83670c0619ec46986c90faa13dc24b86cb0786188c18780ff0d9e113432f81a108aa133c349859d05021da446644a98d8e04b41f288d30d920d9c25882b9057e1a4c32180ab0faa13dc24b86cb0786188c2df84a90cbd16fe226890a8953234c364836705721a4c25886030cf6067c02088b5114214c21b3c36712050ffe187845486cf0ffc22c86bf096213dc36588d30d920d9c25486cf01ff107c1b980ff061e0f4c21887cd071112a625884f70d960dcc22684970cbe0f0c1878623121a1154020869311560a04355809301d21cea1b3c4b109ee1b2c46986c906e61afc1b386cf089a125c32f83c3061e188c22a86930f420b0c321867b0342241a1b3c3ff0952234c36484b109ee1b2c22c80ff863a0dcc20f830f0b7e10c42ca859d038215741d583a706520cac1f9836701fe10541e1862291a712c41c948058cca11aa23bc51d07410ffe25883ff07261b221ffc6bf120a0ffa22ac0a70a7d0ffe48184b111ee1b1c27b86cb06e6125c1e18623061e0464096833907fe0e34413809305061a4a1ffc30f096213dc36583730be21b043628573099a0ffc36788d30f42190a1ffc56f0ea6) (ReplayFast.packedGroup 6 0x184e30986848f2f118c3ba87c10ff50c86018832081f303e4039478f857e0fbc2554775834e217a3b8c4b3057e095a3b6c2bd108512ee23984ba8ed702844264749839e111a07bc0f707650db61b6841086230c34188874882bf0c3c1b5815f10951d66163867c8afb15f42ce474388c6069c436880a8e83028446e47018f2e1202016c02d005e0a4a2cbc0930b2d1b46046839c8d9706b40da85848d83032c36046c38596004a360c1b504f9199625986dc8cbf0b0413e45f388e61db440045f1857217b642c86d08b1b075c14945798056045200bc111002e0452221c4430645153e0018009037914fe055809f0c5d14ee22684488a7312ac24988128a6f047c206451f889a126225dc31d07f21eb42458578829b053425d428585820a12288c1a304c6025413a4509871a122c21844ff87ae0fdc20744f986d6103218ac421062907ee21a809303f510fe239843e852b03c414a413381e60edc1d84129825204cc20944f187ae0fdc20644ed81e2045226cc399072a024c18487de89af1444262445f833a06a42e684bd013209ca22bc1a3086d10a600986d080f705f403d40f581ea0a5203dc17300e501e603d80790821109612e827087f70ed424c43f5876a0e621cbc3b50932113419188e8870703a418e83830756123c245828b0a7211021c1c57f0af614ec2c0828b091a1102144c4cd0a3a0a24083436981860e5a185c4310a120ca2173c30f108d0b8e1fd83f50f290b4e2c0856e85a321dc13c426d911209c2084c1730211081e3f2827883f70c241ce418b88ea11c43ca416d86d61fea0afc8cf065d054e2398870823711cc439410989a60bc207fc36b0821021e2c9858b0a9a021c17540898762239c47040878a2e0c5c084826d03dd015626c84d700a9004e08d8089092603fc29b86bf0da61b342f886c10d8a054c0c5815f02d6059c0b6862307760f0436586c906d60dcc0e482d1098a136c26a84ff0026021c2a741c987b20c2c1b4811f8f1e0e22043c3d5081a161c0e08375100e021c08f401386e60dac23888d90baa176c2ec874d0aba169c243830f048a0cbc1c680130085062e1b584110b26153428e818b08da11cc36784470386072432f824503ce229c17541c983aa0b3c355418b882216342d3858b0ab2161c2e88761090e0b3c11a82450d56197c0c58033065e0c3c36483b511b21b2a0c5c1fb0386075440086ce82a7022407f8885076a1b2418786c50d8217c407f86cd02361b4c0448885076a1b2429b86bf0776188c0b58493040e0b4c1b583f707fa0b8c47d865f0316156c3a985a7065e121c0198235047207f40a984da83170dac0b585f10d821b142c682d10826131426d83d90a22153c21282cf0d56062c21f87610b620b9a0c5c4f90386072414a818b01be12441c1810285d30ca421e87610aa90b8e36286c10be20b4c1b583fd07f20b8c2c6841307b20b442a980e5065215642da82e788b61202171c55b0b4e0ca424382390aa50b4e1b583fd07f211cc23a84710aa603941ec830b082623b4194420786d605ac124803d040e12b424342078b7a16d42dd84cd0ab2163c2f6810881d7116c3ac408981fe14dc35f84990da61b341b585f30d9e113432f8245040e02240b6803f0822164c2c5858d0a3a15642d381ef065e0386217848881131b4c07f86cd0a6e1afc24c85f30d9e113432f820701c211c4122836b05a20b4c2f886c10d8a02242c485b30822103424483d308c21e541ea82e30d91022629b86bf0da617c4362874301fe1b3424c85f30d9e113432f84f10d56081c0708471048a0dac16882d30d821d1c3df80890912118c230867b0f2a03ac17384110b0e164c0e0854d0a3a0bac15086c3086a0e840f781e70c460c940e1885b052a03cc36542e781fe14dc35f84990be61b3c226865f0d9a17c4360816705ce190c16388af0d26068c21a827106221732075c5110aa2122c21184290856072c0f385130a3607042ae858f06520cbc20880ed006601040ac83a90c46037c08a40898a6e1afc36985f10d8a1d0c28884ed0aa203fc36684990be61b3c226865f09e2081c0708471048a0dac16882d30b6216f42da85bb038214742ac858f082210340ac816b02ce188c321870101da022424584230752072c06f81ed00660452044c7bf0be21b04362853f08c21e541e684e50752022407540e1848a0dac2f886c508ba0ba407085b50b761d0c2ac858f0aa210440ac816b02ce188c321870111b203b2103c24505a20b4c2f886c10d8a12b422e85b10b7a16cc2da854d0a3a1efc2ac820702da00fc175882503de0a8439e8692840f0dac26d86650a3e108422f845b08ae15c410345f38da614dc35f80ff0d9a17cc21c83230e820fcc1d688848e8311cc1b582e9095d03860b6824901c21042174c5db0bb2163c2d3841105d2121a380c329065a0c3c01986c90186045a332c3f901ca154c186832889e314dc27886be8c07122c21e45af87360e641f483188033031c1cd8019022516861b7870089831dd421a4225813e20e20f0c1a3101504c61ea83d9026104b620f81e0823703fc36682250cbe0dac2bb84970d9e046c311876507761b24365830f06e61684424411b844a197c29b86bf0236090433d812d0fae1a4a096c5370d7e03fc366816b092e089432f85770d9e0dac08d82410cf604b426086c9076a)) (q (ReplayFast.packedGroup 6 0xdcc1fc85f50daa0dac0e481a3061e14dc1e983d5075a116442184cf08ea16542ce85990382163c2da880701fe0504188470d816602fc2d5470987761bae37586e48e0b06bc0db85848dfb06b40da85c28b5f0a0c0da85ae8dd31ef414086e904fd0c1e0d38688803303cc1db813300320c1a080c3e90cfd009e01381008dd300742e14175830205d403946db88d219fa368c0bf0166170a1b4c3ed06d11b1e3c982ea808b011408b46b189321a7622680308d071bbc33e4669910e170a325c3210895159e2b382af0fd518b637382a30da5159e35f82a90c8914e615f825682730fa427b407d827204f40a7807d030d13f6003800b001a16aa27bc00b000e003400744f38016003400385a889c3075c14744d782120bca269c147020d1346249843a83b7063c0ed44ad87d22242254c1a70346196221dc11904a6127c2b3406780ce21fa20dc0670fd90536033814c87e3019c3b840f980ce03e21d6c0670a71095e03382568213019c084407b80ce01ea1cfc0671021001e03380068017019c005436f80ce1bf21b2c06709a50036033800c86c7019c3f3436180ce204a039c06700e50d7e1538276868b040c43380fe803f0e5400f8398867712cc37143338ef2205a17fc3ff0e350b3e39383f50e3d0ade207833b08210a2e1f683e9101d07a6187882680cf019c38a41a5889a1e4207bc56b00e31f0424040678e3201c438c8067096615dc38886c703d21c2427e870d06d606943b686b10d0603dc3cb869c83d312cc03385770e221c64145841b03d10a2e25980670aee1c4438c835f06c618b425d870d10b2192c3a084d10e0907a625d870c839711c427041c786de22b207bc06705721ef41b0836301ee0a0442f827e80df06d403740678cd2019c38a41a585b21c620bdc1c7111d04de0d282788203135c0e540fb8ba211fa043c16b048a010404380fe80cf1c640338071914e1b6a033c4b300cd01be062827c80cf019c36d806f0d620b3c38c406f80ce1b6c1998071101e01bc34e8245020218b40b080fb054204da07dc0670db60ccc038880f00de1a7412281010c5a058407d41018666203c41987650e1a1c141f8816707b60dac36b841308b2164c2a6887305d501c624b806f0d3a1fe4038870d00ce1b6c316816b00de1a740808245078e010407d80cf05420a0c0cb873e8203019c36d824500de1a741b0836311c21c141d683bb0c5a01040b586e90e320b3c25686b1020203fa038c0670db601bc34e807102f618b40ac82c501f709fc140819701261eca038c35f06c62132033c0670d62222c38c406780ce18b420d828b0e19019e037869d092a077c19980670e1a01c440781630666077c037869d092a125c038880f0e32019c386836106c6010421d870511c21c2407d83f90d0603fc11f8101868a164a038c36106ca0adc3f988d504fe032c17f818f08961142033c06f0d3a13dc26887090e0a0dcc020830f00ce056408040678e0a077c038806706be0d8c20c838307a608d412c8389056a1e9443b85730502065c046851d10ea07a2080c4d10e0a0c3c199817f101e02843da8573099a13cc080438385720be2145c28b0eca1c12145c83b0e1201bc34e871906e60dac19983f90dde0c3c3418537056a0f6c3d5880f10ee03043a540fb856a1e9414088770f5602f41e3406f8e3222ac36d833300de18b420d883b0e1a1c241fc87650e0a0dcc1b586ef061e1a0c29b83db101e05e415d82f280df125c03780410d6209741b0836501f603a41c18711034621b4145438381d209741c181c70e0a029c25440fb86c20d8c38488e107fe1c12037c8ab0db60d841b1833300de1c2447084fd0e0a1c34053843b101e0a4414780df03861dec11a823f05e20aec341406f892e1c6407e839f00de0ccc148828f01f6070c0018319034601041ff81eb0e0a146c1de86d10b1e1c341e9879b87f213e2145c28b0f3607aa457c25f085122ae38c88a7859610a2446c2a30851222e16c8428875b0d841b183ac88370f0c20d412d861e0dcc1fc831d025a0e9a444c19f04f1221606788d490ef06bc0db82fe90e70a84255487181822352436c1c30895106e0c1841a90bf007417f438387820e0c31647ff834e097c15387ff1015216625a817f109b0f9c20c484989761a1a423c3fb0641210e26785990b6a0dac2404839828e040a378c6f110151dee02081ed0ef604123bec77d0205200e37881e0845b08b423c4801814e18da3fdc6e10dce12ec37147ed88d20032142c1af050917361dd8320883b0fa420e41a581521732052c0a503491eee123823701c91bc6239888c8ddf0c3c2214227844e12ba355c51d03dd14b63a6852c8b8b0b3c16586aa89df137c277804a8b430f6c05583731081110e0d087ba86030c04221405185560142188c8b111150bf617e831082130aec084418b86ba062a2a9c3570b410b8e1ad82e281cf009407340e586b603921bcc30106f1110e01286f088831c5c461426783be01320c6c267031900a60148552871b033c46343238182171216fc6830ddd0a7638a829c805f00bc221403180620c8a169c41f06e60c74187844105a60e3203fc1c305bd00ae03f802a8fcb03a447e47df86d60ca21c1c1c707051f6625d86a08f5b0ae4140829301261eb2301c1c10ec2180c1d545b7819a02ec2db47d389661e623d6c0df0201) (ReplayFast.packedGroup 6 0xcb60688282860b1e2c374401f803e0e62165c41111da0cb200fc395003e02ec18240c7816e0b2a022c0c7008910ae1e1802e87c32404017430188d20a72044c23f0601015645180548023008c0084075876a0222008c07500210c56181831480fb0b0c03e413987c204e2205c2b90f79006e1a7801a84c7098c139425d84ba205a1cdc2c709550a6632c82c10fe60a6413f43778aca19a21bac047022d0abe16187dd055d0c060d084630de10a6e37e8672836b18ec0da859085330a640d881ad036a150a14cc659036e06bc2b0424b90461952012c02509dd08c6118876683d31ef4360874e80fb1f743a0405585021ef413f87d7003a2292008c01100a9001603e802f114e1b8436e8625014e0014322856701b3058c38840058d7e0b6416e81a304be065c31286dd0bea1b5436c826b034e19f4163824b07a60f641ea800508b207a43a380d90532205a0f4c3d507b206a40ce86610d5a029c2fa86d509ea175414d810303d2037c1808569051a1dcc0ea87b0853705a42058269831612ba0f4c4f5035206740538103060207a206cc1a9033a1d3406c84bf062a0e6a125c1a70352067416e82db04be029c2fa86d50db2212c2b485730ade1d3429a85a704d205a426d824b097a0ddc3b9881708560a6c1ba850684d316243f7407d805e229c37086dd0c4a10b41e983db0c8a13742a085310ea6135433086bf05b21ab4267845908c61d64135807d0cfa09a414744dd914e1b7401786e1085a0f6c32283d30c4a029c13582a109aa198435f825f05b20a9c13a86ad0cfa14c43a9807d08b2133a03ec565000a06cc14885b90122023403e44d5914e1b74370842d07aa0f640178625014e1b6422a83810d7e097c16d82dd04ea14ac299877309f61da4210808b07a110b6453802f0dba189405386bf04be1d72134c1d5029b1dd437140d984d210b43b840058bee224402d8863045e08a41068009000a036409f814d027910ee12f86be884b0ffc337439b8ac611c426e43678e8e14b2166c2630bd904de19f843a81830b0406087ab0e090306060865e805f169401786a90f4a046439183c1073503862538398808702d40628584805f00bc2d286bd0dce1cc438b86ff0c2a03f43d28793078218b41b381df034a022439a872b083e0c741b587e30cae059c0708239049210940d482cd098a04dc26a8533008615741964425884a1ecc2958531061a07043a982cd10b6226c3ca40e186d60bac2a285470a921d1c2ac85a7084a03843ef43678cea0f0431686bd0dce09143f183670cad1ece3d484248f4b169439b47938b4a1f123c8c7bd00de1dee3d5800e8d630544201445f87821f8a044c6b1011104de26d84c508be04da2f3c46306d6179a2f6c09b0bd902b605688de855f0abc14047798d0609f23b8c09b1195073e22681cf08910ec634e83b08e9706b40da85c08e83194446087f306db0db413e46c3869a11aa2f6c3771081006e00d83188b4b00bc2d285c583fe1ab22d2c02f0b8910ee1a1843683ff0b6435f411f901611f421e402f805e07fc08f85a508761d922d2c02f0e6d127e21d817083ff00bc3918119005f00bc08f85ed0d86147c0ff42cb818e170a017c02f05961b82017c5ed023e00bc3fc839b0d86191436e83db06d620bc36f830f07f20dcc29b439b819223bc1cc402f8d8617b408f8497005e0e6c24f85a48e1304ac07f45a585220a3c07781d7003e16e22bdc46911210e6e361811f005e20bc36f83f90d2a198437181a3083e1afc12f847f0bba175429a87bf086a0c241cd87e30126159c13b402f8bda047c24c86c30d2a19842fa86d50db203f436e86bf061e0dac098802f0aae162436f832f05ba0b6c1fc803f01fe10341ed850a875f0c6c0a985a50bae0ebc23f41ff80621fec0ff86de805f03cc0ff802f05250eae25d871a823f047c38487310e6a1d0439583ab063a0f04391829101be21f42bd855b061e1f7a1d5c7090e6d0dee1bd808507551d061dd87368e7f0dcc08d85a3061e1fda248c11b0b02124238cc0ef05211c5625d86de8e230f6c294c7ef0a521622384c5ed0776047c45387fb0dbd1b0e36185ec8d9b06b40da800e8d2706b40da85b88d0706b40da85aa840f081c14045f187de13da294c7470e9a14a229dc72907821c6a1c2c8190d7d0db60db800e86230f6c055888082cb05941b642cb85961b3209bc13704e104c618787bf0e9a068c21a814110ae1084211813082830c3c3df874d070a212a08fc141023e1cdc1888721019217c4140431186fe20bc1e242af816a03142e1411f8ff20f041dd811f0dce1b7c37086dd0c8a0fe41b983db061e0dac29b411f8ff2047c3618730823f0f041dd86c30e561c8c32b837302ce0f6c187811f0fdd081e08582908283050437581d50b9a14ea0a0c7090dd605040e4c6950d520b2c349414182820f040e486e70dbe1b8436e864507f20dcc05583db071615b42c584f883930f0436186750e561c8c32b8373055e02ac0d1830f040d05061e081410392198437086dd058e1a0a0e4c6c30e6219d439182c70dde1a3a0a0c3c102821aa439886e70cea1c8c122836b03460c3c009880d0a6614c42ae88550b4e079c0e1881a8283050436186e082830f042e681410d421a7c1fc83730d3e196c1b5830f0dde14dc33b83d311720eb20a0c3c10b9a1b0c36f86610dba)))) (q (q (q (ReplayFast.packedGroup 6 0x23e2dc802d914e161200ac02d0bdd0046047886480031ccc00880010e5a0e1437184b510650046399856300021cb400888d30e3d004631a82070d4a005400088d10c6a081c35280a70c1e0fc432986cf109e097c154833280031ccc0088635040e1a9420383970d9e16b412f815b0002072c38f85a10bf6194a0e5c5af0001004600080110b5e1c7a008c0110ca6058c10386a5013e056c00083d30a51056e10386a50bee00462fd80018e6615ec10386a502b618d4008873300021c7c1c286e30a46194c04f86cf04be0b3c316857e8003081c352815b0c6a029c31686cf117614cc3b488970a621d4c2ae836b000100561ff86708003081c35280a70e1e1bdc306830f0f5e14241978015000105a616b808b05aa19a20adc7330022056c38f83c10731056e10386a50e66056c20383970b5a00440e58653062215b42c583db02d1072e18f84f282d31e6c39a41658d8e1fba0adc407005d035e1b584f10f360fe41ee841102ca056c13440118e66081c151871f01261a94387833b0b5218d406b8199024a1b8c15f862d0d9e12ac129825f117613cc22c85330a620ce423484fb0ed2149434582db05ba225c0d38243002220c40b483d10842072a121c2150426090c10283d08c5b081c35282a1095613cc3678469054e1a2a2d4c33b0b5a0a8c38f830f06d6024c427856f0ab60cbc2b6858b01fa1cd438f870f0c1a229c1fc879b01fe01e41ed86cf05ba0b6c285433b85461c7c0cc833a872f12cc01742a38d9e1ccc1cb82070d4a0a8415182a9054e1b8c329868b0966033405d81910b510e5e399862d040e1a94367825f0126197c139853309f6157431a8727080e183c39a82db05ba1a4c1cb86708d27022c334c0290c51197e1c286e30fa21cca316c733040e1a94367825f012618b432985630aff12cc2bf87650c6915fe10386a502c609cc299858f0afe03fa316c2070d4a1ccc367825f012609cc299858f070a1b8c15f84b304a60fe43c480fe8bf70fbc27945f78ca60aa436745ed84be0a7a168c04105a1081e10385628b5f0fa427942078572081a2d6c83b0e4d0ea61d486f48b4b114424a457f87f21cd22bcc0d104f9081e103857905e5081e10386b90d9e15fc17685fa8aff0bc42bcc4b30e65144e2b68512840f1ccc2b184b30afe15e413f8281003a125c10385a5024a20ac06a45a58af21254307865304ae11422bfc57904fe0a0400e878b107e16a22bdc735114e0cea2bcc2b90ac70e1437141878966061a2b0c0c3113d0e16453873484c708fc312819f06fa0e1204ac09504c5072e10281ca8a9f097c3b94017802e15e22a2c0bd0b5d119e2bd867c8683119c10a8341086d148e15f831987da12ac1ce8351000e0c621b0c5230642124c36f84bb06c21b8a21dc2a1087507b612381ec83cf067c0f340a5813e1f9204bc0a50f7e1d340a08857012e0c522a0c89107de191221dc43b04e1148e1dc83b50009144e2c58780898f131c42744ad8f5209da23bc7990dbd001600286e688370b6435643cd848e08dc3ca439b84be069c153827083bb059c15882ea839f00140b841bd87da0e6a0d5c67d116e1e9a0d2c4b1000a21120a6c1dd051d038e45381990e45034e053809f0dba0fb432240758dca01d41e6801d006e06e42a783e1058e034a03ac0e300ea06ac33e803705420f3434a8093032e09e429887530dca11340a640e38dca0f3434a803700ea06ac04982a1032e09e429887530cfa211c0e7814c80eb1b9400e85b90d7e00dc15083cd0d2a065c0718093006e0a841e68695032e09e429984fb0176191405b862503ea11343718075076a0ef436f828f0349038e0718494834b1b843f286ac81c702ec32280b70c4a17d436a88450bfe0b6c0b180e28323106c2554187896200ba01bc3cd0d2a00740cb8187032206940d585b9016e02ec32286e50c4a17d436c81bd076a0ef436f86e102c600dc12941bd8a3e1b8c03ac8530dc21b9c03a8714834b19f40de8191030e0f3434a801d032e06fc00480d301261b940d286e30eea167c29a843b04ed06f60c88187079a1a5400e8093032e02ec2dc86bf04be09dc29887530eea1b8c372851f039e0ed41904191830e0f3434a87f5079a1a5400e81ab0b7202ec2b34187879a00740dc81bd0a9e064423b80c308360fb444884ab00b61b94258821904b6048c0c3813a88ef034c1f086e4879b12b41e640518556144c28a8523047a01421e6c19701920f3400e80bd0b7206bc0c7867d0cc222dc23186250dca150423b859e8a83202c21b86e306121504236880509051506225832109170ed41ca43cd817a1a4a1d4c7cd109d05761fc85930afe1e6c07f815d02d20f342a083a8879b17742cf85f50daa122c1e684af03160cfc1a184308a83037c07482910d5914b606680bb0b71136e453868d096619f2269c1a10cc10f660a184d2870f136c3a8431587b20f541c383148a0f0c3c39d44ef80620eca26ac1a7099d077626a81dc8333229c08c41878102061a0c6c199038a063226ec1431071136e074877c85ff0bfc33641e983d219ba18ac315086913560368893052112f636087f30f7a16b2168c09f05a1038e04f82d104f200f429985310b1e1d4c07f87391136039201bc3f9013e0b4413c80370a6614c427d858f0ea6040c15b84ff0822038c18a8327086910b606880bd0b85) (ReplayFast.packedGroup 6 0x3a0b2c3c3001d057625b800e828f0ee4007412f877a003a08fc17f001d021e25a800e806f1c4c043811f006d021e09786670346051c315835b06b20ffc38183930f32003c38380870c521b642aa855f038214d4266851d074e08941d0848f0c9208fc1388681054211220a3c35b06b20d5c48080370eca20ec09bc7030e0e0dcc173412f805e04ae13480058faa12542588004823f1c4c25b81038db202564538716805f00bc03cc70306ba0d641ab841f061e0ba2017c02f001e1c5c38983bd114e132436c402f805e161c038c5d10bc61c5a017c02f115e01c2017c52b0ec2107c017407186b60d5c20688830e26101c01b80710c9204bc095827280e30d6c1ae83570d8a0e6c3408171037a11643c6403789660012017c35906ba10f2002c005114e05c400288a700e200dc39b802f01c6003c03c8095076a127a04ac8a70c7205ac3958657013e0e1c35e82d70cea068c41b4079800a229c39b803701c60fb403c83f5093e12742508321066501e6453825280e322340024037800a2234002802f114e003c1b5863901c605ac1bf86ff0e2e00dc0b282eb0a92152c2d3858f0912121c07f834308de0f2c26184290b06178404f83de806f229c39b80e304720924007836b006218e40b586ff0c2a1c5c20f8037033a06a4474872b063a039c03881030b0e164c2c481c10c0614d43df885b08fa025417e4071883e116c2378700806f0dac01b845b113611bc0384037883e08e4124816b0dfe185401b865707da01e404983f50e560c7408185870b121d843df811e82070dac07f87ef05c60cfc1a1830a80f308e4124816b04f214cc29884fb0b1e1d4c08180ff0fde051c1e58137088100de11c824902d6027c13c853309f6163c26e87ef0e720f5c2204005801e1b9c372802f085200141cd82630a6219843a98775073e0d8416a4005801e00bc3728005032610a403c867d058e00da03cc6e70c4a191404f816300f20ed40fb86df0d5a12ec0ae82d7099a20d433040798c4a058c04f825f0daa17d437382730a6613ec2c78079045e1b7a03cc09f04be09cc29585d105ba14cc2c7816307f2236440f84ff056e01e40c5422f868a18920fbc3b50dbe057426687e48327064c153842883270a842b38037800a1b9433e842907da003c3738467095622441b0805b073200dc05d822f10c608a40c981db052e04ec04881f6852f1b9c0a781f7852e106a0edc12300e6020409d415b856a0a02046c46d048501f60c0837480a308ac0ed401781e2005a007c00f0dc2229c398400f8e5e056c35184b30572003c1e980510f221eac41d866f0e4a1d9438e830f06e60e242b787530df20db2028c72f0966125c03e86510c66014438e80a1001e0f4c0ad86a30e5e0ae42598495011a09a420f830f0f3a0e3a046c15b0d460ae413f863300a20f1c337832d008201f4328871d0142003c1e98197003a0354046830f071e15a42b785d10ab61d4c197832b099e11ec18d81190efe0eca028c139001f01f4328815b0d461cbc15c84b30c121bcc38584ab00261f5422c878504fe113c04981970d12003c35b84390c6607dc3c586cd0cde010411f80510b9d07de00e84b3092e03543ad808d04d207dc1e383830d620eb221cc15b0d460ae439784b304fe113c34481970f0a024c24b83c110761c741d48724801f056c35182b90e5e12cc24b8785001e1e440858439072e1142007c15b0d460ae439784b304fe1f54227849703d2102c0fa86cd001e20a41e341e9857209fc305878480fb056c351872f057212cc09281e904fe01f40cb86890be212ac438845910d218cc38e823f0c0d0db634487dd06da11460ad86a3018a1dea196c15b0f0a1a8a007c78b001e1b341964425808e04521afc25f055209c2084c1090445056e0ad872e83cf08fc0f3431f852a019a183c0f100e5056e0ad81cf8bfe229c204415b82b60c1c17281ce860f056c370871d063e18cc05386e1061e109416a841f060e0f4c1c7856f0ea610d40d3876d0d110c1e20f830f0026097c18384ab08b215ac227859f0d1214d40d3835e860f0a8415e830709590c7e228883b0e4a13dc2278689034e0ea404980ab063e1942228c3d30026097c41d872506e60c3c1c485690ae6153c29a841f05aa19bc0d184f707de1944055844d855209da0adc731114e17fc45386e1089a19bc16a8139089e1a24009815b0735113645386e10272113c34480130eca1134319444f857a06441b7882d001e11a4005444d80820e6c2988855047e173a225c09f0566069c0ad827887630ed41d883fa88631d5421b42fd85fa10c200ac0150a71112600a84d6803f005400f4175802a05d2033c01500cd095e00a825687e300541f840f9802a03e2084c015021101ee00a807a859f00541674365802a0d9219ac01506690d8e00a836280e70054039444785662222207c3fd0286103a222c09f11f910e621c85a4829b10e40a643ad887213ba000c74900010e7e28f8000872f1634000438589c2000219dc64b00010cce1d6800085af214400042d58aee0002167c39f000107660ec800083a7074c00041d783ae00020eac1d500010a8e21c845084d31134000424388960002103c447000101ae224800080d3111400040618872113a018c4390061005630b801500d601a403082d910d5072e3b7815b8eaa1dd2051c0a311bd)) (q (ReplayFast.packedGroup 6 0xeec00e8376808f017439b805d00fa011c0328197018e037c39480810e4212ec0bf405d818e011c03281650782037c03e819700ba04a4040c31d10fa15f4357405d808e031c0b280ef00fa065c032853b0d060c3c20f86a1086a16743b4886107e2193a023c04700ba06041b1405d818e03c4033807d00ca045c02e807305de0384127827b00c21594040808280bb01f408b801d018e03c403380ef00ca01742e180610fd10176070811707e2031c078806700fa00740778083036206b419a805c810701f400e80c701de1f4406d405d845e017404140e1810e0382063c7cb02ea058408a810d0e52031c0bf87210f9605d40b0810f0e6e024c39f8064818f04343e5817502c2043c13887c7018d04360b0810d02c9058603e81f3051904363e58175021a043a094c4bb0e45043603e87c7021a00b414986a903ea0012086c06509760432040c08109761c32086c07d003a1c642d540fb81260b4a03ec2910252074403e80f109ce01ca070c16b05ed01f61728757010e043409481cd03a201f40ba816102ce01941fc87b909661a9c07086d10caa0c4407d856882d713b4033416789661ca20b0c0f3084a053a03ec17500fa0c1c0884129863e07e4023c04706c50436032829101e2043403381fd09260182070c0c70e410306153874280cb075440a82cf00ca0302064c0ab0751030623c833a817f05fc09c8776816702f40688334810b021c0bb404b8812012c33a802d010a1aa2058c4930009012e42280850162038c35480b30d1e02fc122836b06fe21bc31c804100961224060855f0b2618a419787ef08220c2421783d3091623d41d2872a8183133428e883d0b2e23aa025c041048a0dac2de85b50b761534266851d0ab2163c175883d020e0cc4314841107b20a2409483a5009502ce37785e703421c8c2de886f0a3a23ac31c40b1810a1aa442282c3094e1a3c37787230166032431c408589a20012025c085009613ac27480b080af095402b821c817f0304070863901c6058432b8193017d038607080c182d6059c31c80c10cad02fe0978285003d02ce0168675047601040b580bf0cae033c1fa872b01660a9436940b3805a19d4175881d0a8e037c0748517016502fe0b5802d0cea08ec02082b103ba20742a380df062e145c41e809307ea1cac07480b383ca1af2057c03b03d901fe1bd80ae805b1cdc05981990e4602fc01682830d9608143eb868f0a8a090423183b5025e21e439585b1063a1d8403f828e805b02fc05981990e46034405e85650059081616b80be81671b9c05987c4829f1edc07c40bf82321c8c05986e70d7a0b2436940b385721e2c3de86cb0af21612040c0bf01661612027c3450dba0ae4178814f009e0bcc391808104b208ac364828f0461013e3648723068a1b7415c872106ae013c03bc23505e1013e16a8473029e1a1425e864d0556118c30086ed00ee12142d885bd0b66174429387bf042208541a082050402013c1ad407785aa11cc0a7868508c601dc2de848280ef0b540a78685097a193415584630c021bb42938211042a0814100833d00ee0d642e8835b82ee039423f435988c616544054357868a1b7415c873c82ef0bc4179817700cd01a61908068868b229c391414f8d921c8c45386dd056a0d141b282f3029e0a4411843458e46229c36e82b505e108c616c86b2843308c410c4343858211220c2c177030a01ca19fc1650936057419bc723114e1b72196c1470641018e0ce8102802f018c00b432b833e08fc1954097813e025a070c1650812125a064c1cf066e195c196872310de03241e080e0866f117c3f887230dde19d2196c24108c61b5c204432b874222643144155897e08a2017c15503ed009e017802681d700bc0754315805e0f32185c02f06290096017802485fb00bc28542f5805e191a174c02f06f1039e01780e685cf00bc3ca42e3805e0f42165c02f09c5096e01784de80bf00bc02f4229805e131202cc8010e410136167817900b204fc031817d009a04ec0598122806f021c01b41a58966069210dc42b092d036605580d880db01b42e9420d8542159c10e821b04b608a4106800903b5040e4538890812f08fc0cf837d088d025601785e9061e01041b580970aae0cba038c0b9019601c40cc87dd0b7101e6453863880e3066433e402f805e040a037c4ab03221b0a017c02f00f2021c3898055828e125a01bc19d095500be037862b006e00bc34d8071012a1b6403c835d06ae1c4c25987990e0603dc06e846300a901be01b802f0d3601c404a86d908160ae43d5806f066d01c6333807906b21c4c04a86d9096620ec315862900e2155203cc707006e01e425d871680f31c4c04a8078856f059424b4079806e0adc0978078856f1b640a8c087092d04de202815105e500de38b8137006e1a6c45387b90db104de01b869b06b60d641ab81970e26229c36c82b909660b5424b8667026e0adc38187650c56010417a82cb046a056417c42b786ba0d641ab86ef061e210c340832908b220b42ab83d3028104de1ad835906ae04bc0a38136826300dc098429782f21582139c46309a909c620383c48493101c1e44239880e12e2117c40706e107de2038402801f106400741bd882e003a0d4c415001d06160c2800e82ef05dc00741838306003a0cec3e5001d064e1f1800e83170f9c007417f877e) (ReplayFast.packedGroup 6 0x18fc017869f114e1a543778109003d00d601787a10d3d00be354836b114e1a5434b837f005e1a843ec83f901421a4404682d50cb6010405d863f02c610442c385930ba2133428e8227020e00d406f828d038602bc0f5819b01cd02ee08480008143222c354402f876a00ba046c6a9114e1e7a024c1c9011a00bc097869f028e1a841b981650c3e0124050850111ba15bc16a87530cb61be444a801e8143024c050863f057e047c45f408d833a2272024c0490f3d00be0e482e5005d021634882b90f561e1c140827f0d6603143a585c10cba1f74377801e80d30ae40c1806880ff023432a82e503be12cc20588a905aa01fc02780850956195c40784730fae09fc0ce801f032e118c421408585ca22a4042845909660b5417288a90cae11cc13f81971085023632a808d0cad024615e801e811b18fc25982d504be0234048864f013b051c3e74091883e12cc08d85a309ca0dcc086864c811b12cc16a863f06d61e5c041c76d003d01fe3c581b50af2164203dc10302e101b61fb84ae8093229c025402b822200ac08940398b3e14d4018c39b0d7d00be3e7869480030004017866b0dba1c84332801f047e00c434f819f0c021bb40928463009216c42de85b3038214d428e87bf07422094219809d0ae218bc01c848d064a20ec13a807f0e35012600f80310d3e0124298881900250126231823f033e21543a981e7074220943ba809d038618bc193883b090a0c840464031809e12cc390402f8e420fc436e400990760eaa000c01f00020afc16286950d7e0a8400486e50d2a097c0e5826302561982004c6e507820da418481a708c610c41cd400181060004004802f07da12cc25581710632033c05d85b708d60d3424587d900d900be0008009110a1a9a00dc46311410026000808307da007c13580cd063212cc1cc839d003604fc09e829702e601ec0be82ed005e024412481230766000c004831b006201240df80d903a607e206cc637065619ca066c26b00020fb400f80bb01b212cc00984ab08b203343ff806d87da12cc255800d06a60b540dc82f1041601b40ca822b03b5033605d80cd066a11aa06cc083003e015e214839b0a62169c231826b0e6e0dac244823f00ae029616c86ba812b019c35d40018106007c4348695012a1b9429680c304a60dac23182630f2e198413480010d7e11b41cd820309010256434869501060fb43c18095073102760d38436812b22441a684ab016208e2041c08307da02540e786e4812b01bc09786e481070fb4043811f01060034005809d000e04bc2e1408387da12ac1a4835106a6003c05d8865027501be25586c3072901a604382f2809b114c034403782ae07da00fc0db01ea1a3401b804d003e19dc15c806f0c7a020c32c82d508160a0404a868505721dac2b787530e7a1aba04ac78b01a2150a041c1df003e19dc07a817103d20452037c01f0cee0ae401b804d00de196404180cf0d0a09fc0cb80948107007c3c2867680df049415c840b0d82229200fc68d003e19e405282bf0d1e01bc32c80f5092e00dc02683ff0d0a0ed41f6868709560b7c1a880830176033419a40a58c7a013401b816300de12a432c867b05520b42037c68d01ea013416a80150c7a19ec15480d90d1d007e07a80a50c7a0afc12b80a50c7a0afc02680f5006e196400f868702421a141f6817105b2098200fc65901ea1a3402683ff0d0a0ed41f6801f00de0e52052c0f50d1a00dc02680a50d0e1e64342876b0cf615cc154853504b90296026809f006e058c07a80a5070e0c5c15082a90b1609841e987810d1d00de3468117025e1a140a3803701b6057408c80e10cb2013407e84a509460b7c1ff834b0cee0a0413f8137003a1d6c007811f01a900de34680db02ba04640708659009a0b7c01b82b90cee0ffc086868482331a3406d8129022e04bc342815d009a046416f80370f1e0a8415c863d01b219da094c68d022e051c343831d025e1a1422c81190ad61d8c0a9411781b60544346410d825e125a026c0f5021a1a1408c804d022b19e416c867a821f0afc07dc17905e50136087868d021a1a1430e80fb0cb2125c41d85cd0d0e0dcc08a830f06d61a3c45383f90cfa14dc1e983db0c7a0afc199804d08d5045641d868f025a1a1a087c68f0c3a1a340b288a70bf9043630e80f50eca1a3207dc68f01f61a34453867d021a05740878685008e19e420f883b0cf61a1c13283730921043e0ae8764821b21241dd87ce81f7038407ac4db0d1d036604f849701ea051c3cc80d90d0903d634388490e7e04bc34240e185aa1a3206dc68f114e19f2041c4bb0709019e02b8673051e1bac06d80670e52070c15c8305050203ec390406780ae1bac44380e080af1cdc339808301b6019c375828f038603d415e80850eda015c1bb85f30e51015e33986eb057a0214086872903660af40a7849d00ad043614781c30be6036a07ac1d101ea0afc03d82ee81eb1a343538655089618da078c5bf00b9031e15c808480cf1bac06d867304a21a3403381f10f72031a033c67301b6019c128868d01ea0384063c0c70d4d038614d87b8818f09ac3ba859f0a6a031c21440db85ae19ca063c39b0d4d030618880ab0fc1020e33980470dd50206453865680fb20bc02386df114e1caa032c25f0181017612f844c808f01f402380f30f9605840ba8115021e))) (q (q (ReplayFast.packedGroup 6 0x401e80c100221bbc04880fa8183004441d82d50cda0dac187837307f214dc1e984290182055c07ac12906a9039e2e3819d112101f60738428807b004401680010047229c07e807d002a004c04782b908c612cc011803c80fb107c453807d0baa175c3df877501ea0dcc457850e81eb0dfc0d2883b005e1b7a03ec8a706fe069423988d900fa20ec302407d88e612bc1fe806d11b2229c1bf81a501ea116c23084630852097c16c807d03461abc2ca859908ca16d418a845c80fb01f441d80830cd903d62b585990b6a05b2074c1310aae0c3c1b5832f007e0ca42c480e908ea11c407a82cb00520bd43cd40f58296050c07f40e9826217542d981a310861174036845b08c20b8418a40c388e603da060c25f034e0a9c060810f008502d629585330ba2163c06b4001818600b445386dd0cca20ec38d8101016a03f424b816503460fe401788a70dda1804000844300860c3407a8428816b00b445380c30cca1b74335883b05aa1c6c25d8183067e046c2d187bf016a04dc04882f881871f441f040b582021dd413440a181422382046c0c30085020608c804280ff0ab41598001008500460e782b6801f004400740718a6a0142031c11f008500b6016873680a3041c214404b805e02ea021c0430ca900be048802f029a05d2021c6570086018c326804b0c76229c3228051002a004c454823f03421bbc04e82b70c9e18640cd80410f861902028c8a70c8a010c031864d061e125c025863b07fe186441d81650c9e0dac1b983f9088614dc1e9805080c7010c025863b021a1d9430c8657114e006c322828b00a1010e259804280a3055c094880e8097010c03f8642808702043224023832e069c3dc801480270144038804f00c6024c009804b016a023408a819500460c8c062859107b620ec2d58373071615b42c5879b0085012e01180ba807b01dc3784023811a012c0288071009e0c3c07480630126004c0cb8111109605042b785890ea610d421b8303084210a40af84f905b61184011803d01c9044607e805100e2023403183d3035a044a074c07102e10236009808d011e014419b86990f42191206fc513110101c603884b3011a023a038c0df00e204840b040df80a2037c071c33705ca199206fc19900c602e4009836b01ba12cc322407181fa018c02880d5022e06541c684b300e1023602880e280c7044414040558fde236c41a405180a2044406f808d01a2048413e40518966014424b839102b5014608884b302ae05840a882f08097045413f402d809605c2009c1cf092e073c097816500c6014402a849502b605dc01686310cda0a8c0094063839e125c02881cf00aa04bc0b280630d6a00b43c2406380a204540e78055050206040744051839e06c40d7402d839e00b40d88063039e01440d98177822a05da0d9c1cf0532044c0ce8354822704540b4815701aa04a40054051828e077c074811504fe065c0e7804f0126014420f811280a3073c08a827f03be0cb40d982f900a208b412141b3839e04540c2814d82a60bc2089c30f098d03a608a8195039e044a016c1cf036200b43738675021a125c02a81150e46059439581950c720a0404980e902270bcc0a68113051d03a602083730d7a03a428341b1821a038a0d7c6e700c7044403185c680df083c0374001841e000200fc219003d06b61a1801e8357083400f415b82b6007a0cdc20f03d106563e4801e8327083c3ad4191841e06aa0c5c191003d0626180801e83031d1400f416f855e007a0b5c20f116d05a61b7801e82cf0d9400f41618f46007a0abc82d003d054e126801e82a3085c00f414f841e11aa09ec2c7003d04de128801e826b083c0dd412d8ece007a02dc05b003d04a6234801e824706bc00f4121836e007a08ec255003d046615d801e822f0b0400f4115856a007a089c1d9030904262cf85730156215a03ec6ad00fa1982083c1a306bd0406027869e817701e4310863905b2188a03cc0e10c6e042430d852f00f21f3c083867f0c4602ec317875f0dde007c15e82f1049a095407c40bb867218e429782e501c2177c313837f0f32040405d86310c320fe407a8575003d03d61b584630556040c3c685bd0b7611c423a85270b1e0b7411e80f482230b0c00f41098c7218dc07088a70c4a12cc3e782d508e60dac25d8631076a18bc07b84630105041e0cb84010f72187a081c4630bd503d61b5825b01ca0b9c28680ff09e205ba070c63701c201e603c862481cf09cc3aa839a81c30384073801f0db620b2073c0e101ce04bc31781470c62073c33f80f50c3e0ae43c2827f0126065c1d440f5834e0ea404980ab0c321e3c08f82bf1041039e0e7849681c3067433f40df8fba007a02fc2a900be0b9c29083d7023a04d428185050a7a132c2f682790312082206dc27f00ea0a0206cc48904421202066c84700d5004e25982b90f0a125c049804104fe004c0cb80cd0a2a146c3a687bf09f615740b48857025e1c6a066c07703dd006e0d0823f06d6006a057c41f03c611fa050c69d07f5023e1f08624811b1e2c0474049833a062c4074035884e071421f4015802a0122017c223003d005635488a70d2a005430f836b0f3e20ec35087d907f20b543b2865b0d3e0c3c3778373003e14dc15e83d310b9005635488a70d2a00d431f802f0cb61e7c00a402f8d52229c3cf86a9006a) (ReplayFast.packedGroup 6 0xba004c009002e1c8407182d4802f002400780b7018a04ac1878009001e02dc062802d0df60dac00b83db10c215bc2b6855b0b4e162c19481c70f3613c4209840d01da05140144017802200140078016801300b400d872101c6002200dc01b004600b200dc30f083e0044002800f026e02dc0628061002e02ac1ed886102be15bc01987530981005e048813702160bba007c017003600b4453800502ba00dc0ef8027018a000424b812f001e0ae400e4027803600dc00b800f012e009a00dc037002e000400d80ba806f00dc03d802d114e0014063803700f6005c01688a7000a021401688a7000a00dc00b807b00821f4c25d82b908161e2c05e8778808300dc00b804f005a00dc03d8017114e00141b5808508c6030c0164037808200dc01688a7000a005c0ae810c806f00b44538005002e01041bf80c5034e118c259807f0f320dac3cb82d50cc6179433683f9006e162c2eb80ff01ae05640244041818a010401688a7000a005c0ae800f013a0004070853f00860b54335806f05fd01060628017005a229c00284b300820dac3cb82d50cd609cc3e68860808701942144041802e00b4453800509660314231810906d61e5c16a866b04e616642da80770911009e00080e0801f005c01688a7000a05740318109004e003c0a7401780d200b445380050082021c09c8017057212ac0a7842901660b6435d883f0f71005e01688a7000a01a4020807d0272021c04481df0c221bec23180c500ea03840c1817f017e06f4214804300a61aec00b8045080a170c0eb88148083022411f8069005a229c002846306d612242de84cd00ae031404786bb0f721e143c380c1085a18dc0c7804102c61eb2047c88b005901f6043810900c6009c14e800f8692003a034c721011201f4062823f005a1bbc0d088a7000a118c03486070c6d01f603e8720811300b44458094809f038c027400f86a6003a042c4b305a901760e182948087069c0f0804300ba167a021c0990152097c01682b3034e07842ca859f0a7a06342938043097e08f410082dd045101ee04286728093042417940438426049c14f40298052154407580d8801f0124068800f008501d63398097018901c600980b70c6d01be0d380c8800b0014372403d810200f2013c049004d0156083805b01a100f6179811102ce0bc201cc2f105e6054c0c2403789961664136401d84fe1e140c9801d01a900c608481010955009e08484aa800b00140168027007a1a5401880370cc1009e0538039066d001601e8695004e0012015c0410346027c0b182250b36015427a831707ba1efc2c5889b0f7603fa013c03d0d2a029c19b82690cc20004312802b08ce009a015c097003602e4145812f039e01ba013c0a7066e0004312803d0d2a09a433081a3005a009c0978139039e01ec073802b072a14ac2988309068e174442a875303520e8422b83f308fa12ba013c2690cc2029c19b8071000218940208287007a1a540d1802d06d601d435f825f01121b7c19080270126027c08983330731009e12f8041034609d429585330a6213ec2ae885509ba0b6c082808b0c5207ac1d180270846153a044c3b507ea0e54049830910f501d61e9828b01a617e2038c6ad03fe00b201ec02d014e0cdc01e81cf00e212ec36f83b5006e045a038c02d00e2198416b85c480e300f40e7808f0036004a01ec02d014e0cdc01e87990dbe12ec086403d814e0cdc23b82d50cc2023c009802d014e0cdc01c836b07f2040c2dd858f01b603fc0b1803c8073073c0864037814e0cdc25d86df014200dc1d84031806201c43a380508063107c06581e10b3e14d40538337051600c403a8467083e032c01c81e0806300c408940758346077c20f80a7066e12ac448802d01620e641ca84d9069e022403a40cb814e0cdc14581a303be1164231811309562244058839900b6136403ac075035501c628a81a3000218941d0807108c2116c2ea802d083e1b542fa86bf00a2097c295877308fe0b741e7831480e30784038859e8173067c07d85190055029e04780a70cc202e41ff8694814f023c05c8695014e032c36f88dd0255032e05c869506fe00b40d282d5092e11cc08d814706d603dc06e84590226150425540b98232023c009846301720b5433084d3019502e605c811f115102e613f8197011e0464009846301720b5433080cb82d6181a05cc28104fe065c06587bd0172047e0e787a1011d032e0478661002605ac23186068173032c05c85b8823300b400981190237118c2b585950b321d842da811b02da1f6a08cc4730026125c23180f706d6073a08bc2a30931035609280d4808704ec0214113827a010a088c1730085032e0658042821f05f4021410b82f2010a084c2bf008502e605c804280b7016c021410787d6010a080c3ef008500ae008843a8007000c01540fb80220642077c613066d034e00880d2816f004c0b740b381660d42015c0b70055034609f8042808b011416740cf83b2081a05ec0bd01a216aa062c0150d4d03060678042810b10a401688a70cc2004c0cd82d90cb900ae077802a807b0b140214011914e00b2000c187005a00f400888a701fa000400a82d50026023c24b842901820b6404240c185720a043dc80c50216202409a4001805a000401e821b0182068c21480fb008602ac084805d8a6a017207dc21b005a)) (q (ReplayFast.packedGroup 5 0x6c00e8023018a00940d181df002200a430880310c6e10a4154825f00061ca41fc803304ee00dc2ed858f0e121e6a01bc729005a00a446c846d009900ce0148011016a00b2018c611003a00940168029001e006c01180c50022027c0b181a300a210a42998531055209bc2c7875300760b6c16e87391136017a012c067004a009e016801b005212cc00f8799097613f2012c067004a007c1aa401d800a007404786b2803b023c016801b001e107400e401f805a006c007812907d2055a00cc02d076e03cc1d781328007011c1db80f300060e5c00c4011805a006c002800f00221bb437d8081051612cc0ab818b02d204a400bc00b05f50046007802d002e00c4008828b004610a4062825f0066184403387fd003e009c40588030b2a167c11b82470ec214d401a82dd014614440aa4027883e097c016803705ba009a01bc5dd0baa14d43df81fb04e9009e22d8461005a11cc01482db08fe01b43dd80e50aa6121c01d86ab0b79007e0078033031200c4007803300ce077c013800f006200cc040829d00b6019c0ef8453003e04740a980f8803f007c067812c8063003c018808f117900c6016800f002210a41458157014900960ea82690199005e05d8011001e0204085808d0002015414e4011800a003c39080e3002e03ba002c02906fe00240078031002600540d1802d006e0f6c055800502c60d9c06f84f50b12022c222814908520aa416d82d9059a0092002c0310022001400784b3009500de007803100220014019c4b3007900c601980310f4200a2019c03100520dfc004800f005a0044002803701fa031402c87fd0852097c13a853309f6022c29582dd0ed21154019831307020f4c1ea82670222043c039821f0b960b8a01bc7b90f0a048c125403380520dfc004803101fa00b40d1805908aa0d9c18984f5011610a412f82dd05b609d429985310ed21d4c44b889b05c500c60078071018a00c4055802907b60dfc00487fd01e210a2018c63706fe0044002810b0052002400780710ffa0314048861100621aec214825f006600dc3a387bf015a09d404d830a806f1454177800f046a059c02e88b2806700a41bf8009005a0044007842900e2031430886fb061e0dac09885570b120cbc207841305b600fc17e403180520dfc00486fb0c22003c03880c5005200b409880e90b4605ea013c453009a0c840134029802200140078091010e00e2013c23300d5008e08a801302b60654216401d8d7622f40ab401b914e0012004c00900220014007801b0ce619ac30d84b30f4203d40188354803702240088005001e12cc041401782021722004c00f0022001400486730966) (q (ReplayFast.packedGroup 2 0x18ba000c001004e000400e8003006218da001c02d001e006c23980290c22009401180c50346004421482a904be006439483f911b202bc2ee85d50bb214d43df858104ee078444d8035015211841744001803a0094007802d0036008c06280110052000c000801f00f20034003800b004200aa001c00f005a) (ReplayFast.packedGroup 1 0x1400086ed0df6007c0068007002d000600280010e4200b400d800f0026005401480090c020044071802f0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h31 h36 h44 h50 h52 h56 h58 h59 h60 h64 h92 h100 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1025,Z2401,Z3921⟩,⟨(R u71 Z368 71),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4006⟩,⟨(R Z568 u44 44),(R u37 (R u1 Z1677 1) 37),Z3446,(R Z4102 u127 127)⟩,⟨Z801,Z2122,Z3733,Z801⟩⟩,⟨⟨Z88,(R u7 Z1139 7),(R u57 (R u50 Z2493 50) 57),Z3943⟩,⟨Z453,Z1500,(R u126 (R u125 Z3188 125) 126),Z4026⟩,⟨(R Z625 u5 5),(R Z1813 u100 100),Z3524,(R Z4137 u60 60)⟩,⟨(R u50 Z877 50),Z2183,Z3784,(R u50 Z877 50)⟩⟩,⟨⟨(R u36 Z161 36),(R u56 Z1197 56),(R (R Z2618 u52 52) u59 59),Z3963⟩,⟨Z478,Z1543,Z3322,(R Z4051 u93 93)⟩,⟨(R u7 Z710 7),(R u37 Z1912 37),Z3610,(R u7 Z710 7)⟩,⟨(R Z916 u114 114),Z2265,Z3835,(R Z916 u114 114)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1244 57),(R u56 (R u50 Z2765 50) 56),Z3984⟩,⟨Z496,(R u31 Z1572 31),Z3388,Z4072⟩,⟨Z770,(R u101 (R u71 Z1997 71) 101),Z3663,Z770⟩,⟨Z973,(R u126 Z2367 126),Z3896,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1046 u5 5),Z2437,Z3925⟩,⟨(R u1 Z401 1),(R u31 Z1358 31),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4010⟩,⟨(R (R Z572 u28 28) u44 44),Z1712,Z3458,Z4117⟩,⟨(R u1 Z817 1),(R (R Z2138 u44 44) u58 58),Z3759,(R u1 Z817 1)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1158 71),(R u50 Z2547 50),Z3947⟩,⟨Z457,Z1506,(R u126 Z3204 126),(R Z4033 u127 127)⟩,⟨Z664,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3545,(R Z4144 u60 60)⟩,⟨(R u50 Z884 50),(R (R Z2193 u44 44) u59 59),Z3801,(R u50 Z884 50)⟩⟩,⟨⟨(R Z189 u100 100),(R u56 Z1202 56),(R (R Z2644 u113 113) u123 123),Z3969⟩,⟨Z482,(R u31 Z1554 31),Z3331,(R Z4056 u93 93)⟩,⟨(R u7 Z723 7),(R u101 Z1933 101),Z3617,(R u7 Z723 7)⟩,⟨Z938,(R Z2274 u100 100),Z3861,Z938⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1254 57),(R u126 Z2799 126),Z3989⟩,⟨Z503,(R u31 Z1614 31),Z3413,Z4083⟩,⟨Z776,(R u56 Z2025 56),Z3707,Z776⟩,⟨(R Z993 u52 52),(R u126 Z2372 126),Z3901,(R Z993 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1098,(R (R Z2460 u44 44) u64 64),(R Z3933 u60 60)⟩,⟨(R u65 Z424 65),(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4017⟩,⟨(R Z595 u92 92),(R u50 (R u36 Z1728 36) 50),Z3501,Z4123⟩,⟨(R u65 Z843 65),Z2156,Z3763,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1171 71),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3952⟩,⟨Z465,Z1514,(R u126 Z3302 126),Z4040⟩,⟨Z670,(R u37 (R Z1888 u5 5) 37),Z3568,(R Z4152 u127 127)⟩,⟨Z901,(R (R Z2220 u105 105) u123 123),Z3826,Z901⟩⟩,⟨⟨Z264,Z1219,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3973⟩,⟨Z486,(R u31 Z1562 31),Z3339,(R (R Z4062 u60 60) u93 93)⟩,⟨(R u71 Z740 71),(R u101 Z1939 101),Z3645,(R u71 Z740 71)⟩,⟨Z948,(R Z2299 u61 61),Z3880,Z948⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1310 u28 28) u58 58),(R u56 Z2808 56),Z3994⟩,⟨Z525,(R (R Z1654 u92 92) u95 95),Z3430,Z4088⟩,⟨Z785,(R (R Z2058 u100 100) u120 120),Z3713,Z785⟩,⟨Z997,(R Z2377 u109 109),(R Z3907 u93 93),Z997⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1126,Z2485,Z3939⟩,⟨Z446,(R u31 Z1449 31),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4021⟩,⟨Z599,(R (R Z1761 u100 100) u114 114),Z3512,(R Z4131 u127 127)⟩,⟨Z865,(R (R Z2166 u105 105) u122 122),Z3778,Z865⟩⟩,⟨⟨(R u36 Z157 36),(R u56 Z1191 56),Z2594,(R Z3959 u127 127)⟩,⟨Z472,(R u126 Z1539 126),(R (R Z3315 u120 120) u127 127),Z4045⟩,⟨Z701,Z1905,Z3577,Z701⟩,⟨(R Z912 u114 114),Z2255,Z3830,(R Z912 u114 114)⟩⟩,⟨⟨Z288,(R Z1231 u120 120),Z2753,Z3980⟩,⟨Z490,(R u31 Z1566 31),Z3382,Z4068⟩,⟨Z758,(R u37 (R u7 Z1971 7) 37),Z3654,Z758⟩,⟨Z961,Z2340,Z3884,Z961⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1314 u28 28) u58 58),(R (R (R Z2856 u117 117) u120 120) u127 127),Z4000⟩,⟨Z538,(R Z1658 u92 92),Z3436,Z4094⟩,⟨Z796,(R u57 Z2076 57),Z3719,Z796⟩,⟨(R Z1017 u92 92),Z2388,Z3912,(R Z1017 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1028,(R (R Z2432 u109 109) u127 127),Z3922⟩,⟨Z386,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4007⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 (R u1 Z1678 1) 37),Z3451,Z4114⟩,⟨Z803,Z2124,Z3746,Z803⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u31 (R u7 Z1146 7) 31),(R u57 (R u50 Z2497 50) 57),(R Z3944 u93 93)⟩,⟨Z454,Z1501,(R u126 (R u125 Z3192 125) 126),Z4027⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z1814 u100 100),Z3528,(R Z4139 u127 127)⟩,⟨(R u50 Z879 50),Z2185,Z3786,(R u50 Z879 50)⟩⟩,⟨⟨Z162,(R u56 Z1198 56),Z2630,(R Z3964 u93 93)⟩,⟨Z479,(R u126 Z1544 126),Z3324,(R Z4052 u93 93)⟩,⟨(R u31 (R u7 Z713 7) 31),(R u37 Z1913 37),Z3613,(R u31 (R u7 Z713 7) 31)⟩,⟨Z917,Z2268,Z3837,Z917⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1245 57),(R u56 (R u50 Z2766 50) 56),Z3985⟩,⟨Z497,(R u31 Z1579 31),Z3390,Z4074⟩,⟨Z771,(R u101 (R u71 Z1999 71) 101),Z3665,Z771⟩,⟨Z976,Z2368,Z3898,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1073 u69 69) u93 93) u117 117),Z2439,Z3926⟩,⟨Z410,(R (R Z1365 u28 28) u59 59),(R u57 Z2926 57),Z4012⟩,⟨Z576,(R u36 Z1723 36),Z3469,Z4118⟩,⟨(R u1 Z825 1),(R (R Z2140 u44 44) u58 58),Z3760,(R u1 Z825 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1161 71),(R u50 Z2548 50),Z3949⟩,⟨Z459,Z1508,(R u126 (R Z3210 u122 122) 126),(R Z4034 u93 93)⟩,⟨Z665,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3563,(R Z4146 u127 127)⟩,⟨Z891,(R (R Z2194 u44 44) u59 59),Z3803,Z891⟩⟩,⟨⟨(R Z190 u100 100),Z1203,(R (R Z2646 u113 113) u123 123),Z3970⟩,⟨Z483,(R u31 Z1557 31),Z3333,(R Z4057 u93 93)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u101 Z1934 101),Z3618,(R u31 (R u7 Z725 7) 31)⟩,⟨Z943,(R u37 Z2278 37),Z3866,Z943⟩⟩,⟨⟨(R u71 Z328 71),Z1288,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3990⟩,⟨Z514,(R (R Z1632 u28 28) u64 64),Z3424,Z4084⟩,⟨Z777,(R u56 (R u36 Z2028 36) 56),Z3708,Z777⟩,⟨(R (R Z994 u28 28) u52 52),Z2373,Z3902,(R (R Z994 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1101,(R (R Z2461 u44 44) u64 64),(R Z3934 u60 60)⟩,⟨Z440,(R (R (R Z1391 u89 89) u92 92) u123 123),Z3095,(R Z4018 u93 93)⟩,⟨(R Z596 u92 92),(R u50 Z1729 50),Z3508,(R Z4126 u60 60)⟩,⟨(R u65 Z849 65),Z2158,Z3764,(R u65 Z849 65)⟩⟩,⟨⟨Z141,(R u71 Z1174 71),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3953⟩,⟨Z467,Z1517,(R u126 Z3303 126),Z4041⟩,⟨Z671,(R u101 Z1889 101),Z3569,(R Z4159 u60 60)⟩,⟨Z902,(R (R Z2222 u105 105) u123 123),Z3827,Z902⟩⟩,⟨⟨Z267,Z1220,(R (R (R Z2699 u100 100) u114 114) u120 120),Z3975⟩,⟨Z487,(R u31 Z1563 31),Z3341,(R (R Z4064 u93 93) u127 127)⟩,⟨(R u71 Z742 71),(R u101 Z1941 101),Z3651,(R u71 Z742 71)⟩,⟨Z950,Z2329,Z3881,Z950⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1311 u28 28) u58 58),(R u56 Z2811 56),(R Z3996 u60 60)⟩,⟨Z529,(R (R Z1655 u92 92) u95 95),Z3432,Z4089⟩,⟨Z787,(R u57 Z2067 57),Z3715,Z787⟩,⟨Z999,Z2382,(R Z3908 u93 93),Z999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1127,Z2486,Z3940⟩,⟨Z450,(R u31 Z1450 31),(R (R Z3103 u92 92) u123 123),Z4023⟩,⟨Z602,Z1765,Z3514,Z4132⟩,⟨(R u50 Z868 50),(R (R Z2167 u105 105) u122 122),Z3780,(R u50 Z868 50)⟩⟩,⟨⟨Z158,Z1193,Z2613,Z3960⟩,⟨Z473,Z1540,Z3317,(R Z4047 u60 60)⟩,⟨Z702,(R u37 Z1907 37),Z3579,Z702⟩,⟨(R Z913 u114 114),Z2259,Z3831,(R Z913 u114 114)⟩⟩,⟨⟨Z293,(R Z1233 u120 120),(R u56 (R u50 Z2754 50) 56),Z3981⟩,⟨Z491,(R u31 Z1568 31),Z3384,Z4069⟩,⟨Z762,(R u37 (R u7 Z1973 7) 37),Z3656,Z762⟩,⟨Z964,Z2342,Z3885,Z964⟩⟩,⟨⟨(R u7 Z341 7),Z1331,(R u56 Z2862 56),(R Z4001 u93 93)⟩,⟨Z541,Z1659,Z3437,(R Z4097 u60 60)⟩,⟨Z797,(R u57 Z2080 57),Z3721,Z797⟩,⟨(R Z1021 u92 92),Z2389,Z3913,(R Z1021 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1032,(R (R Z2434 u109 109) u127 127),Z3923⟩,⟨(R u1 Z389 1),(R (R Z1339 u89 89) u122 122),(R u56 (R Z2882 u52 52) 56),Z4008⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),Z3454,Z4115⟩,⟨Z804,Z2126,Z3756,Z804⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1148 7),(R u57 Z2499 57),Z3945⟩,⟨Z455,Z1502,(R u126 (R u125 Z3193 125) 126),Z4029⟩,⟨Z652,(R u36 Z1822 36),Z3531,Z4140⟩,⟨(R u50 Z880 50),Z2188,Z3787,(R u50 Z880 50)⟩⟩,⟨⟨Z178,(R u56 Z1200 56),(R (R Z2641 u113 113) u123 123),Z3965⟩,⟨Z480,(R u126 Z1545 126),Z3327,(R Z4054 u93 93)⟩,⟨(R u7 Z714 7),(R u37 Z1915 37),Z3615,(R u7 Z714 7)⟩,⟨Z921,(R Z2270 u100 100),Z3839,Z921⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1248 57),(R u56 Z2769 56),Z3986⟩,⟨Z499,Z1606,Z3401,(R Z4076 u60 60)⟩,⟨Z773,(R u101 (R u71 Z2000 71) 101),Z3666,Z773⟩,⟨(R Z991 u28 28),(R u126 Z2369 126),Z3899,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2456 u44 44) u64 64),Z3929⟩,⟨(R u65 Z415 65),(R (R (R Z1388 u89 89) u92 92) u95 95),(R u57 Z2927 57),(R Z4014 u60 60)⟩,⟨Z581,(R u50 (R u36 Z1724 36) 50),Z3472,Z4119⟩,⟨Z833,(R (R Z2141 u44 44) u58 58),Z3761,Z833⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1165 71),(R u50 Z2551 50),Z3950⟩,⟨Z460,Z1511,(R u31 Z3231 31),Z4035⟩,⟨Z667,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3564,Z4148⟩,⟨Z892,(R (R Z2217 u105 105) u123 123),Z3806,Z892⟩⟩,⟨⟨Z247,Z1210,Z2682,Z3971⟩,⟨Z484,(R u31 Z1559 31),Z3335,(R Z4058 u93 93)⟩,⟨(R u71 Z733 71),(R u101 Z1937 101),Z3619,(R u71 Z733 71)⟩,⟨Z945,(R u37 Z2281 37),Z3868,Z945⟩⟩,⟨⟨(R u71 Z330 71),Z1305,Z2806,Z3991⟩,⟨Z519,Z1652,Z3425,Z4085⟩,⟨Z778,(R u36 Z2029 36),Z3710,Z778⟩,⟨(R (R Z995 u28 28) u52 52),(R u126 Z2374 126),Z3904,(R (R Z995 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1102,Z2482,(R Z3937 u127 127)⟩,⟨Z443,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4019⟩,⟨(R Z597 u92 92),(R u50 Z1732 50),Z3509,(R Z4127 u60 60)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2164 u105 105) u122 122),Z3775,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z155,Z1182,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3955⟩,⟨Z469,Z1537,(R u126 Z3306 126),Z4042⟩,⟨Z675,(R u101 Z1890 101),Z3570,(R Z4161 u127 127)⟩,⟨Z904,Z2252,Z3828,Z904⟩⟩,⟨⟨(R Z269 u5 5),Z1222,(R u37 Z2703 37),(R Z3977 u60 60)⟩,⟨Z488,(R u31 Z1564 31),Z3353,Z4065⟩,⟨(R u71 Z746 71),Z1957,Z3652,(R u71 Z746 71)⟩,⟨Z952,Z2330,Z3882,Z952⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1312 u28 28) u58 58),(R u56 Z2815 56),(R Z3998 u127 127)⟩,⟨Z531,(R Z1656 u95 95),Z3433,Z4090⟩,⟨Z790,(R u57 Z2070 57),Z3716,Z790⟩,⟨Z1000,Z2383,Z3909,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1128,Z2487,Z3941⟩,⟨Z451,(R u31 Z1461 31),(R u126 (R u125 Z3186 125) 126),Z4024⟩,⟨Z609,(R u36 Z1773 36),Z3515,Z4133⟩,⟨(R u50 Z873 50),(R (R Z2168 u105 105) u122 122),Z3782,(R u50 Z873 50)⟩⟩,⟨⟨(R u36 Z159 36),Z1194,(R (R Z2615 u52 52) u59 59),Z3961⟩,⟨Z476,(R u126 Z1541 126),Z3319,(R Z4049 u127 127)⟩,⟨Z703,(R u37 Z1909 37),Z3589,Z703⟩,⟨(R Z914 u114 114),Z2261,Z3832,(R Z914 u114 114)⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1239 57),(R u56 Z2757 56),Z3982⟩,⟨Z492,(R u31 Z1569 31),Z3385,Z4070⟩,⟨Z765,(R u37 (R u7 Z1974 7) 37),Z3658,Z765⟩,⟨Z966,Z2344,Z3886,Z966⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1335 u89 89) u92 92),(R u56 Z2863 56),Z4002⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),Z3439,(R Z4098 u60 60)⟩,⟨Z798,(R u57 Z2083 57),Z3722,Z798⟩,⟨(R Z1022 u92 92),Z2392,Z3919,(R Z1022 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1044 u5 5),Z2435,Z3924⟩,⟨(R u1 Z398 1),Z1341,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4009⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z3456,Z4116⟩,⟨Z809,Z2135,Z3758,Z809⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u31 (R u7 Z1149 7) 31),(R u57 Z2503 57),Z3946⟩,⟨Z456,Z1505,(R u126 Z3200 126),(R Z4031 u60 60)⟩,⟨Z657,(R u36 Z1831 36),Z3534,Z4142⟩,⟨(R u50 Z882 50),(R (R Z2191 u44 44) u59 59),Z3789,(R u50 Z882 50)⟩⟩,⟨⟨Z184,(R u56 Z1201 56),(R (R Z2642 u113 113) u123 123),Z3967⟩,⟨Z481,(R u126 Z1546 126),Z3328,(R Z4055 u93 93)⟩,⟨(R u31 (R u7 Z722 7) 31),(R u101 Z1932 101),Z3616,(R u31 (R u7 Z722 7) 31)⟩,⟨Z926,(R Z2271 u100 100),Z3854,Z926⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1253 57),(R u50 Z2772 50),Z3988⟩,⟨Z500,(R u31 Z1609 31),Z3412,(R Z4078 u127 127)⟩,⟨Z774,Z2011,Z3670,Z774⟩,⟨(R (R Z992 u28 28) u52 52),(R u126 Z2371 126),Z3900,(R (R Z992 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,(R (R Z2458 u44 44) u64 64),Z3930⟩,⟨(R u65 Z418 65),(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),(R u57 Z2928 57),(R Z4016 u127 127)⟩,⟨(R Z593 u92 92),(R u50 (R u36 Z1726 36) 50),Z3477,Z4122⟩,⟨(R u65 Z840 65),(R (R Z2143 u44 44) u58 58),Z3762,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1167 71),(R u50 Z2560 50),Z3951⟩,⟨Z462,Z1512,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4037⟩,⟨Z668,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3566,(R Z4150 u60 60)⟩,⟨Z895,(R (R Z2219 u105 105) u123 123),Z3823,Z895⟩⟩,⟨⟨Z261,Z1213,(R (R (R Z2694 u100 100) u114 114) u120 120),Z3972⟩,⟨Z485,(R u31 Z1560 31),Z3337,(R Z4060 u93 93)⟩,⟨(R u71 Z736 71),(R u101 Z1938 101),Z3620,(R u71 Z736 71)⟩,⟨Z947,(R u37 Z2287 37),Z3875,Z947⟩⟩,⟨⟨(R u71 Z331 71),(R Z1309 u28 28),(R u56 Z2807 56),Z3992⟩,⟨Z522,(R (R Z1653 u92 92) u95 95),Z3427,Z4086⟩,⟨Z779,(R u56 Z2031 56),Z3712,Z779⟩,⟨(R (R Z996 u28 28) u52 52),(R u126 Z2375 126),Z3906,(R (R Z996 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1115,Z2484,(R Z3938 u127 127)⟩,⟨Z444,(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4020⟩,⟨(R Z598 u92 92),Z1756,Z3510,(R Z4130 u127 127)⟩,⟨Z864,(R Z2165 u105 105),Z3776,Z864⟩⟩,⟨⟨(R u36 Z156 36),(R u56 Z1189 56),(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z3957 u60 60)⟩,⟨Z470,Z1538,Z3309,Z4043⟩,⟨Z678,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3572,(R (R Z4166 u60 60) u127 127)⟩,⟨Z907,Z2253,Z3829,Z907⟩⟩,⟨⟨Z285,Z1225,(R Z2722 u61 61),(R Z3979 u127 127)⟩,⟨Z489,(R u31 Z1565 31),Z3372,Z4066⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1962 7) 37),Z3653,(R u71 Z749 71)⟩,⟨Z958,Z2333,Z3883,Z958⟩⟩,⟨⟨(R u7 Z338 7),(R Z1313 u58 58),Z2824,Z3999⟩,⟨Z535,(R (R Z1657 u92 92) u95 95),Z3434,Z4093⟩,⟨Z794,(R u57 Z2074 57),Z3718,Z794⟩,⟨Z1009,Z2385,Z3910,Z1009⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1129,(R u57 (R u50 Z2490 50) 57),Z3942⟩,⟨Z452,(R Z1472 u61 61),(R u126 (R u125 Z3187 125) 126),Z4025⟩,⟨(R Z620 u5 5),Z1791,Z3519,Z4135⟩,⟨Z875,Z2170,Z3783,Z875⟩⟩,⟨⟨(R u36 Z160 36),(R u56 Z1195 56),(R (R Z2616 u52 52) u59 59),Z3962⟩,⟨Z477,(R u126 Z1542 126),Z3321,(R Z4050 u93 93)⟩,⟨Z704,(R u37 Z1910 37),Z3591,Z704⟩,⟨(R Z915 u114 114),Z2262,Z3833,(R Z915 u114 114)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),(R u50 Z2760 50),(R Z3983 u93 93)⟩,⟨Z493,(R u31 Z1571 31),Z3386,Z4071⟩,⟨Z768,(R u101 (R u71 Z1988 71) 101),Z3660,Z768⟩,⟨Z970,(R Z2354 u62 62),Z3895,Z970⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u56 Z2875 56),Z4004⟩,⟨Z548,(R u37 (R u1 Z1672 1) 37),Z3443,(R Z4101 u127 127)⟩,⟨Z800,Z2117,Z3724,Z800⟩,⟨Z1023,Z2394,Z3920,Z1023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
