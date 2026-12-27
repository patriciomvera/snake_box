import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2259824 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (lf 26941055131685) (lf 990910679573102740) (lf 139104060407996)) (node (node (lf 5436219409) (lf 17046683715) (lf 5436219409) (lf 5436219409)) (lf 12684927125) (lf 139103322218715) (lf 3440927)) (node (lf 119859250970779) (lf 175926222913568) (lf 195720318058532) (lf 3424597)) (node (lf 106113677861009) (lf 6241787981) (lf 69826438324327) (lf 3359103))) (node (node (node (lf 319495) (lf 15435874344) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 118761685827734) (lf 3195139)) (node (node (lf 46731190509587) (lf 15435874383) (lf 46731190509587) (lf 46731190509587)) (lf 1531963) (lf 9298167940976811278492) (lf 3457321)) (node (lf 8117414157133615939724) (lf 5704884293) (lf 132506789404873) (lf 3318163)) (node (lf 1400995) (lf 1695823) (lf 62129856946257) (lf 12483354682))) (node (node (node (lf 110511187435657) (lf 139649520484396) (lf 110511187435657) (lf 110511187435657)) (lf 26941189365801) (lf 15101272217) (lf 3211529)) (node (node (lf 5838725143) (lf 131955757547606) (lf 5838725143) (lf 5838725143)) (lf 12685107357) (lf 140202833862875) (lf 3359035)) (node (lf 12819095707) (lf 1646665) (lf 68727060930667) (lf 3408231)) (node (lf 56628003282983) (lf 53331750363153) (lf 1085498367650955440) (lf 15436144742))) (node (node (node (lf 1187975) (lf 13893107776) (lf 1187975) (lf 1187975)) (lf 132503030849709) (lf 68725718605909) (lf 3522835)) (node (lf 119307817394325) (lf 106115691405487) (lf 1585320401323032608) (lf 3408201)) (node (lf 53330676293661) (lf 7969930299079227113608) (lf 139104396091597) (lf 3359091)) (node (lf 1333091880732491784) (lf 8855446076609906966672) (lf 8389615675) (lf 116558433779736)))) (node (node (node (node (lf 1327238) (lf 138548935098396) (lf 1327238) (lf 1327238)) (lf 11068532859376786292748) (lf 1761367) (lf 1720444884832075870)) (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (lf 12349374612) (lf 139103053766813) (lf 3244321)) (node (lf 10478164982626875818004) (lf 869299194305052832) (lf 1892455) (lf 3359063)) (node (lf 8264866511433774596240) (lf 7315497029) (lf 110620845065368920025317422) (lf 3473791))) (node (node (node (lf 1368199) (lf 102266124582956) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 14564384981) (lf 3293443)) (node (node (lf 46731190509573) (lf 16912449615) (lf 46731190509573) (lf 46731190509573)) (lf 11585104749883086422042) (lf 69825498701915) (lf 3195179)) (node (lf 2214846491) (lf 117111747322053) (lf 1925227) (lf 3440993)) (node (lf 3020202019) (lf 909391) (lf 13577312605488510795824) (lf 13422362631))) (node (node (node (lf 24740957921293) (lf 12482895930) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446959) (lf 6376104027) (lf 3326221)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 139100906021021) (lf 140202699612375) (lf 3408193)) (node (lf 14966841503) (lf 1477224663142154308) (lf 8389533805) (lf 3539303)) (node (lf 6912598055) (lf 101553901283135817486237712) (lf 679987) (lf 16912539772))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 132503030833297) (lf 68725987057749) (lf 3375385)) (node (lf 7969822186296669536392) (lf 140200686117023) (lf 1013431976714764496) (lf 3539273)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 1135039063399416012) (lf 3539315)) (node (lf 32438613270563) (lf 6107619411) (lf 8255266875) (lf 131951596797976)))) (node (node (node (node (lf 2483134469) (lf 12885426216) (lf 2483134469) (lf 2483134469)) (lf 130303739125925) (lf 1540278906820018198) (lf 1720444884832075870)) (node (node (lf 14027202705) (lf 138551887888456) (lf 14027202705) (lf 14027202705)) (lf 20804157478) (lf 139103322218701) (lf 3424547)) (node (lf 121506572230805) (lf 581699) (lf 1612349146650951718) (lf 3490135)) (node (lf 8265006124671490523280) (lf 14832771277) (lf 140203907735787) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 11543371820) (lf 40133852209157) (lf 40133852209157)) (lf 11879702699) (lf 14564384969) (lf 3416479)) (node (node (lf 14295441557) (lf 117661971955796) (lf 14295441557) (lf 14295441557)) (lf 104466222637210) (lf 69825498701855) (lf 3522861)) (node (lf 6375596059) (lf 56630687899719) (lf 16040960235) (lf 3539297)) (node (lf 3020201989) (lf 1958095) (lf 132507192107217) (lf 1695879))) (node (node (node (lf 9887797121270329483268) (lf 123157785346106) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605713) (lf 14967087323) (lf 3260687)) (node (node (lf 18143619751945) (lf 138553901154406) (lf 18143619751945) (lf 18143619751945)) (lf 106115557073053) (lf 9371954918371161129118) (lf 3522881)) (node (lf 53328528793629) (lf 119310502125765) (lf 68727060930605) (lf 3342703)) (node (lf 22542605918217) (lf 132506252353741) (lf 1900728) (lf 10200875032))) (node (node (node (lf 1695919) (lf 13422362691) (lf 1695919) (lf 1695919)) (lf 1080969475564880016) (lf 68725987057693) (lf 3490073)) (node (lf 32437539397651) (lf 1144019871287591070) (lf 1013430876934635680) (lf 3260747)) (node (lf 123705863954589) (lf 1794253) (lf 1135039063399170220) (lf 3219847)) (node (lf 96218878664867) (lf 46734814781461) (lf 208915598884972) (lf 94568469331996)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1695784) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6936768500368374268044) (lf 122609976533143) (lf 17114579134)) (node (node (lf 82814444134824463330082835) (lf 14362001487) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953526425) (lf 121510330736797) (lf 3309863)) (node (lf 121506572181645) (lf 5167980613) (lf 16040911047) (lf 3211615)) (node (lf 2886000675) (lf 13758931085) (lf 8855513644349823500462) (lf 1105960))) (node (node (node (lf 40134926016521) (lf 123156845821996) (lf 40134926016521) (lf 40134926016521)) (lf 16040452267) (lf 14564368585) (lf 3522821)) (node (node (lf 1677910035) (lf 138552693194836) (lf 1677910035) (lf 1677910035)) (lf 106115557187757) (lf 69825364418591) (lf 3424567)) (node (lf 10805829783) (lf 127008023060679) (lf 16040943787) (lf 3457381)) (node (lf 1368103) (lf 62128917192781) (lf 132507057856689) (lf 14362402902))) (node (node (node (lf 139271) (lf 139650460008506) (lf 139271) (lf 139271)) (lf 62125695639569) (lf 1810525) (lf 3490065)) (node (node (lf 1261021641035644936) (lf 139654889193596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16980091053) (lf 1585320401457348688) (lf 3211591)) (node (lf 35736342732825) (lf 128107668906183) (lf 68726792233005) (lf 3457393)) (node (lf 1333091880732508196) (lf 132505178546321) (lf 15571026104) (lf 10201096216))) (node (node (node (lf 2214731785) (lf 15033172035) (lf 2214731785) (lf 2214731785)) (lf 3959840803) (lf 68725718491165) (lf 3277083)) (node (lf 102815008792731) (lf 21475369008) (lf 15705358498) (lf 3244369)) (node (lf 123705863938201) (lf 1925339) (lf 62129856929839) (lf 3441021)) (node (lf 102816082649251) (lf 1531270608053633044) (lf 139104127525053) (lf 109961632350236))))) (node (node (node (node (node (lf 548899) (lf 123155772080156) (lf 548899) (lf 548899)) (lf 59926403964965) (lf 120960776315028) (lf 139104060407996)) (node (node (lf 82209907429036952849055752) (lf 13422420040) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366442385556) (lf 123709890977949) (lf 3490079)) (node (lf 1286173) (lf 106115691389105) (lf 23891312676) (lf 3473749)) (node (lf 123708011454617) (lf 7315529805) (lf 61030076833839) (lf 3383707))) (node (node (node (lf 581639) (lf 16107044904) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 999917878962077846) (lf 3227907)) (node (node (lf 15944596496389) (lf 15436734566) (lf 15944596496389) (lf 15944596496389)) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3506473)) (node (lf 8117414155484147122316) (lf 46734412128261) (lf 15638257865) (lf 3342687)) (node (lf 1351717) (lf 663631) (lf 1657386792662171728) (lf 12885426183))) (node (node (node (lf 83572548509830) (lf 105565599039546) (lf 83572548509830) (lf 83572548509830)) (lf 35737416622125) (lf 14564270233) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 138552827412566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16980091067) (lf 140202833862871) (lf 3391803)) (node (lf 14966579355) (lf 44535120453701) (lf 8389501035) (lf 3424615)) (node (lf 6912548903) (lf 62127843385361) (lf 1085497268139327664) (lf 16107044871))) (node (node (node (lf 1302673) (lf 116561118134336) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 51133398294557) (lf 3195157)) (node (lf 101715631349897) (lf 106115691405471) (lf 123710025212121) (lf 3424585)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 139104396091565) (lf 3391859)) (node (lf 1400875) (lf 5839167571) (lf 8523833451) (lf 117657945423896)))) (node (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 11068532859376786243596) (lf 52232641372183) (lf 210015244730478)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (lf 12617810068) (lf 123709890928845) (lf 3326241)) (node (lf 10478164982626875768844) (lf 869299194036617376) (lf 196819964190790) (lf 3408215)) (node (lf 8265006124671624773784) (lf 5167947789) (lf 110621361578709332567638062) (lf 3506559))) (node (node (node (lf 1630343) (lf 105564659515436) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 119311441764505) (lf 3326211)) (node (node (lf 10182728842672787832836) (lf 16913129596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 105016045559963) (lf 53332690034719) (lf 3309867)) (node (lf 2214846487) (lf 13691846853) (lf 7449976939) (lf 3473761)) (node (lf 24741763391493) (lf 1712335) (lf 1657386792661942320) (lf 13422878792))) (node (node (node (lf 24740957888517) (lf 13893058618) (lf 24740957888517) (lf 24740957888517)) (lf 35737416605737) (lf 6376087579) (lf 3162383)) (node (node (lf 18143619768341) (lf 138553498501216) (lf 18143619768341) (lf 18143619768341)) (lf 12953559213) (lf 140202699612319) (lf 3440961)) (node (lf 1318945) (lf 1477220814650114056) (lf 7584194637) (lf 3211631)) (node (lf 88859811084653856798556166) (lf 101553901350691461298487312) (lf 203417839091762) (lf 17046683655))) (node (node (node (lf 1433735) (lf 131954281152576) (lf 1433735) (lf 1433735)) (lf 132504104607889) (lf 53332555767837) (lf 3408153)) (node (lf 7969822190145161576584) (lf 140200551866543) (lf 1013431976714764448) (lf 3162443)) (node (lf 87046200935750735069642768) (lf 876611) (lf 1135039063399415980) (lf 3252619)) (node (lf 58827831877675) (lf 5839151123) (lf 8255135803) (lf 138548666662936)))) (node (node (node (node (lf 2483200005) (lf 548904) (lf 2483200005) (lf 2483200005)) (lf 97318390243469) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 20804157462) (lf 123709890863261) (lf 3326245)) (node (lf 88521223348365) (lf 680003) (lf 16040927463) (lf 3539287)) (node (lf 1335331) (lf 15906513101) (lf 140203907735783) (lf 10469212167))) (node (node (node (lf 40134925950981) (lf 13892943916) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 14564384921) (lf 3449251)) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (lf 855787295844155546) (lf 69825364451415) (lf 3211569)) (node (lf 6375596055) (lf 98530627489893313900199942) (lf 1941739) (lf 3375461)) (node (lf 10773096719422698307588) (lf 1712209) (lf 132507192074449) (lf 14227767303))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 14832853147) (lf 3293455)) (node (node (lf 10330320810210796666888) (lf 139653412798566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472877) (lf 9371950412022486253726) (lf 3547567)) (node (lf 35736342749209) (lf 128106595147973) (lf 8389501005) (lf 3375473)) (node (lf 26940786663433) (lf 132505178579089) (lf 1769656) (lf 94568200896536))) (node (node (node (lf 927837191354318982) (lf 1695811) (lf 927837191354318982) (lf 927837191354318982)) (lf 483379) (lf 68725718556749) (lf 3522841)) (node (lf 50031738724379) (lf 1144019321196232862) (lf 1925351) (lf 3342667)) (node (lf 106113677910169) (lf 1925325) (lf 1957999) (lf 3375485)) (node (lf 102816082665643) (lf 51132995510293) (lf 208915598884956) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 14227767336) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 122060287959238) (lf 140203706269886)) (node (node (lf 1220629) (lf 14362992726) (lf 1220629) (lf 1220629)) (lf 1581241) (lf 139103053717661) (lf 3375401)) (node (lf 121508719730837) (lf 5704851525) (lf 16040911015) (lf 3244383)) (node (lf 10699336765825203077155) (lf 15906611405) (lf 9372026984762365821102) (lf 11543085063))) (node (node (node (lf 40134926082057) (lf 126455380754476) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 119311307448473) (lf 3547567)) (node (node (lf 2080579607) (lf 139652204838996) (lf 2080579607) (lf 2080579607)) (lf 106115557187741) (lf 105784551419033653416149022) (lf 3473719)) (node (lf 12819112095) (lf 963883583378350214) (lf 1925291) (lf 3506533)) (node (lf 2751782947) (lf 53331750395921) (lf 1085498367919587536) (lf 15033171975))) (node (node (node (lf 253969) (lf 12885450816) (lf 253969) (lf 253969)) (lf 62126769446929) (lf 53332555817045) (lf 3358995)) (node (lf 1261025489527685128) (lf 16980091037) (lf 12986944728738600452128) (lf 3227975)) (node (lf 53328528777241) (lf 128107668906181) (lf 139104396091627) (lf 3482023)) (node (lf 10920688686960707141640) (lf 132506252353681) (lf 8523849851) (lf 109961363914776))) (node (node (node (lf 3288473609) (lf 15435874371) (lf 3288473609) (lf 3288473609)) (lf 3959840787) (lf 105180088500219139439820828) (lf 3326235)) (node (lf 120409073885339) (lf 21475368992) (lf 7315431461) (lf 3342673)) (node (lf 106113677893777) (lf 128657491869900) (lf 69826572574823) (lf 3473789)) (node (lf 1053937981860438178) (lf 1531274456545656852) (lf 16980476124) (lf 10469629980))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454307012636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926672416805) (lf 118761551593620) (lf 139104060407996)) (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 12617973924) (lf 139103053766869) (lf 3522847)) (node (lf 51129237069845) (lf 869299194305118384) (lf 195720318058532) (lf 3490133)) (node (lf 123708011454609) (lf 5436448781) (lf 69826438324271) (lf 3408255))) (node (node (node (lf 1122439) (lf 16912449576) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 122060220711062) (lf 3252619)) (node (node (lf 46731190542357) (lf 16107044943) (lf 46731190542357) (lf 46731190542357)) (lf 1414197357163462698) (lf 1826911) (lf 3522857)) (node (lf 8117414157133615890572) (lf 5704818693) (lf 16175145161) (lf 3375457)) (node (lf 24741763391523) (lf 647239) (lf 1657386792662171696) (lf 12886007872))) (node (node (node (lf 109960827576454) (lf 12482797626) (lf 109960827576454) (lf 109960827576454)) (lf 35737416622121) (lf 8265118743802991411352) (lf 3178765)) (node (node (lf 86871620378758) (lf 139652339056726) (lf 86871620378758) (lf 86871620378758)) (lf 103916399599773) (lf 123710025162911) (lf 3350935)) (node (lf 12819095703) (lf 44535120453641) (lf 7315742765) (lf 3457383)) (node (lf 3154436131) (lf 62128917192721) (lf 1007699) (lf 16107233392))) (node (node (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (lf 106114751766673) (lf 68725718605853) (lf 3211543)) (node (lf 6789122479188201341064) (lf 140200686117051) (lf 123710025212113) (lf 3457353)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 132507057627309) (lf 3424627)) (node (lf 32438747504683) (lf 6107603027) (lf 8523833435) (lf 123155503644696)))) (node (node (node (node (lf 4630585349) (lf 11543085096) (lf 4630585349) (lf 4630585349)) (lf 97318390292645) (lf 1540282755446358086) (lf 210015244730462)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 3422871575) (lf 139103322218709) (lf 3359011)) (node (lf 88521223397525) (lf 869298094524989600) (lf 196819964190758) (lf 3424599)) (node (lf 8265006124671624773776) (lf 7315628109) (lf 110621361574202983892762670) (lf 3539327))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 123709622509769) (lf 3350935)) (node (node (lf 10537345173) (lf 17046683727) (lf 10537345173) (lf 10537345173)) (lf 855787295844155546) (lf 69825498701911) (lf 3326251)) (node (lf 6375612447) (lf 14228750533) (lf 7315742763) (lf 3490145)) (node (lf 3020234789) (lf 1695943) (lf 1657386792527724592) (lf 1695751))) (node (node (node (lf 42334217805837) (lf 116560715481146) (lf 42334217805837) (lf 42334217805837)) (lf 26941055115281) (lf 8255135771) (lf 3211535)) (node (node (lf 13745439023113) (lf 139653010145376) (lf 13745439023113) (lf 13745439023113)) (lf 12953559197) (lf 140202699579551) (lf 3473729)) (node (lf 18144022470681) (lf 1477224663142154248) (lf 7584194605) (lf 3285391)) (node (lf 95668720124038) (lf 123709085556937) (lf 15638143161) (lf 17046757502))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 864788446912544912) (lf 68725987057741) (lf 3424537)) (node (lf 1269787) (lf 140200551866527) (lf 1013431976714698912) (lf 3195211)) (node (lf 87046201075363972919820304) (lf 12175328519692063703106) (lf 1080994218401956012) (lf 3449251)) (node (lf 10994736874783114616866) (lf 1744981) (lf 2072701) (lf 139648178307096)))) (node (node (node (node (lf 4630683653) (lf 13422362664) (lf 4630683653) (lf 4630683653)) (lf 130304007577765) (lf 122610110881991) (lf 17114710238)) (node (node (lf 1812111379) (lf 14227767375) (lf 1812111379) (lf 1812111379)) (lf 170427658059798) (lf 139103322218653) (lf 3227943)) (node (lf 103914654638229) (lf 1613893) (lf 15638257863) (lf 3359067)) (node (lf 2617548835) (lf 14832738501) (lf 140203907735727) (lf 10470088732))) (node (node (node (lf 22541666230281) (lf 116559775957036) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 123709622493385) (lf 3482023)) (node (node (lf 116558702772373) (lf 126458065109076) (lf 116558702772373) (lf 116558702772373)) (lf 103366643761306) (lf 52232909938719) (lf 3359031)) (node (lf 10551960966121102983190) (lf 98531217785703672605851654) (lf 15906726059) (lf 3391845)) (node (lf 11611185315) (lf 53331750395977) (lf 132507192074417) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 131953878499386) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 14967070875) (lf 3326223)) (node (node (lf 10330320810210796666888) (lf 138554572243056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472861) (lf 1843297) (lf 3178821)) (node (lf 53330676293663) (lf 119311039013063) (lf 8389500973) (lf 3408241)) (node (lf 26940786647049) (lf 132506252353737) (lf 15571026104) (lf 102264782405656))) (node (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (lf 417827) (lf 51132995575837) (lf 3195163)) (node (lf 10404368998033204142098) (lf 1581121) (lf 1892515) (lf 3178833)) (node (lf 123708011454623) (lf 1794255) (lf 62129856929895) (lf 3391869)) (node (lf 102815948431523) (lf 1531274456545771588) (lf 1711436586065690716) (lf 105563585773596)))) (node (node (node (node (lf 73735) (lf 14362001448) (lf 73735) (lf 73735)) (lf 8707655931444491223180) (lf 999917878962077846) (lf 3162371)) (node (node (lf 15944596496403) (lf 15033172047) (lf 15944596496403) (lf 15944596496403)) (lf 1515673) (lf 139103053652125) (lf 3408169)) (node (lf 6936696433977169445004) (lf 46734143692805) (lf 1071984270166769830) (lf 3277151)) (node (lf 11476967587) (lf 14832738445) (lf 9372022478413690945710) (lf 11543830572))) (node (node (node (lf 79791760533807327459983364) (lf 131952938975276) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 14564368537) (lf 3383707)) (node (node (lf 5838675991) (lf 123159664394326) (lf 5838675991) (lf 5838675991)) (lf 139101174472891) (lf 105785658223678075989245982) (lf 3506487)) (node (lf 14966595743) (lf 1035941177416278150) (lf 1941613) (lf 3539301)) (node (lf 56627600613411) (lf 62127843418129) (lf 1085498367919587504) (lf 15033491552))) (node (node (node (lf 385041) (lf 109964048269376) (lf 385041) (lf 385041)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3424531)) (node (lf 1261025489527668744) (lf 139100905906333) (lf 1585320401457348640) (lf 3342663)) (node (lf 35736342732817) (lf 128107668971721) (lf 132507057873069) (lf 3506545)) (node (lf 1333088032240467976) (lf 8265082710607389065360) (lf 8389615723) (lf 10201194520))) (node (node (node (lf 5435957257) (lf 16107044931) (lf 5435957257) (lf 5435957257)) (lf 12685090965) (lf 105181121531399715726917660) (lf 3391773)) (node (lf 102265185861787) (lf 175926222913568) (lf 23891640388) (lf 3375445)) (node (lf 123705863938193) (lf 1679437) (lf 62129856897071) (lf 3506557)) (node (lf 1053944579064422562) (lf 121510599237781) (lf 16980476092) (lf 13892812828))))) (node (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 11068532859376786292772) (lf 120960574849172) (lf 2089087)) (node (node (lf 11879456909) (lf 116561655005256) (lf 11879456909) (lf 11879456909)) (lf 12617973908) (lf 121510733455517) (lf 3178785)) (node (lf 51129237020685) (lf 869299194305118368) (lf 195720318058532) (lf 3539285)) (node (lf 7084274890716363292816) (lf 6241755205) (lf 69826438291503) (lf 3441023))) (node (node (node (lf 1237127) (lf 17046683688) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 123709622509781) (lf 3285391)) (node (node (lf 46730922074117) (lf 16107823216) (lf 46730922074117) (lf 46730922074117)) (lf 1414197357163462682) (lf 53332690034775) (lf 3162411)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 131957033582792) (lf 3408225)) (node (lf 2751766563) (lf 778319) (lf 13577312605488510795824) (lf 1105987))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (lf 62125695688745) (lf 1794139) (lf 3244301)) (node (node (lf 963857191877664902) (lf 126458870415456) (lf 963857191877664902) (lf 963857191877664902)) (lf 139100906021037) (lf 140202833862815) (lf 3375425)) (node (lf 14966579351) (lf 44535120437257) (lf 68726792478765) (lf 3506535)) (node (lf 6912532515) (lf 101553310987325458780586000) (lf 1007667) (lf 16912449543))) (node (node (node (lf 1695889) (lf 123158187999296) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 53332555767885) (lf 3277079)) (node (lf 7969714099905612644488) (lf 140200686117039) (lf 123709890961617) (lf 3490121)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 139104127393965) (lf 3506547)) (node (lf 58827026571307) (lf 5704933395) (lf 8523833403) (lf 126454038577176)))) (node (node (node (node (lf 1409392645) (lf 12482723880) (lf 1409392645) (lf 1409392645)) (lf 95119232770189) (lf 1540282755446358038) (lf 210015244632158)) (node (node (lf 14027071633) (lf 131954818023496) (lf 14027071633) (lf 14027071633)) (lf 170427658059798) (lf 123709890928797) (lf 3391779)) (node (lf 86322065875085) (lf 565315) (lf 196819494158374) (lf 3473751)) (node (lf 8265006124671624741008) (lf 14027432133) (lf 132507192090855) (lf 10200743943))) (node (node (node (lf 22541666164741) (lf 109962706092076) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 15101272279) (lf 3391749)) (node (node (lf 117108525703317) (lf 17047347326) (lf 117108525703317) (lf 117108525703317)) (lf 104466222637226) (lf 53332690001951) (lf 3391789)) (node (lf 2080595991) (lf 1630279) (lf 7449960491) (lf 3514795)) (node (lf 2751766533) (lf 1827023) (lf 132507192107241) (lf 1105999))) (node (node (node (lf 9887797112474236461060) (lf 117660227125306) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695672361) (lf 104576584825608357357961242) (lf 3244303)) (node (node (lf 18143619768329) (lf 131956831289446) (lf 18143619768329) (lf 18143619768329)) (lf 16980123837) (lf 8265145767599913156766) (lf 3506497)) (node (lf 35736342749213) (lf 1477224663142137864) (lf 68727060930637) (lf 3309935)) (node (lf 26940786663461) (lf 132505178579145) (lf 1900760) (lf 85772107743256))) (node (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 1080961229026328720) (lf 53332555702301) (lf 3473689)) (node (lf 32437673631771) (lf 864796144299262110) (lf 1013431976446263456) (lf 3244363)) (node (lf 106113677910173) (lf 1695949) (lf 1135037413930401964) (lf 3187075)) (node (lf 10994736881380318601250) (lf 51132995625029) (lf 1711436586065690716) (lf 10469310492)))) (node (node (node (node (lf 4630814725) (lf 647208) (lf 4630814725) (lf 4630814725)) (lf 130304812916909) (lf 122610110881943) (lf 17114710206)) (node (node (lf 1812127763) (lf 14228774996) (lf 1812127763) (lf 1812127763)) (lf 20804059158) (lf 139103053717709) (lf 3260711)) (node (lf 121506840682645) (lf 46734412161093) (lf 131407277777095) (lf 3277149)) (node (lf 2885984291) (lf 15906480325) (lf 140203773452463) (lf 327687))) (node (node (node (lf 40133852274697) (lf 117659287601196) (lf 40133852274697) (lf 40133852274697)) (lf 12819226795) (lf 15101272277) (lf 3514795)) (node (node (lf 1237015) (lf 131955623329876) (lf 1237015) (lf 1237015)) (lf 12953559227) (lf 69825364451359) (lf 3408183)) (node (lf 10805829787) (lf 98531217821735768159698950) (lf 1958123) (lf 3424613)) (node (lf 11544076450) (lf 62127843418185) (lf 132507057856721) (lf 14362001415))) (node (node (node (lf 112161729937549) (lf 138550948364346) (lf 112161729937549) (lf 112161729937549)) (lf 62126769446953) (lf 122060556427418) (lf 3457297)) (node (node (lf 1261025489527685140) (lf 139654083887216) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12684992669) (lf 53332690051153) (lf 3227973)) (node (lf 18143888220177) (lf 128107132035271) (lf 7315497005) (lf 3441009)) (node (lf 10920688686960707141640) (lf 123709085524113) (lf 15571026104) (lf 105563317338136))) (node (node (node (lf 5435957261) (lf 14362001475) (lf 5435957261) (lf 5435957261)) (lf 417811) (lf 68725718556701) (lf 3244315)) (node (lf 10404369013426501148690) (lf 175926222913568) (lf 1925283) (lf 3211601)) (node (lf 106113677893785) (lf 1925327) (lf 69826572574827) (lf 3416479)) (node (lf 129204227498147) (lf 1531274456545771540) (lf 208915598770268) (lf 10469531676)))) (node (node (node (node (lf 188423) (lf 15033172008) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 122060287959190) (lf 3187075)) (node (node (lf 46730922074131) (lf 15034081376) (lf 46730922074131) (lf 46730922074131)) (lf 12953526425) (lf 8265136760400524181660) (lf 3424553)) (node (lf 8117414157133615939732) (lf 4899512325) (lf 16175145191) (lf 3293535)) (node (lf 1351843) (lf 15906480269) (lf 1974385) (lf 12482723847))) (node (node (node (lf 79791760605864921497911300) (lf 138550008840236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 15101272265) (lf 3178761)) (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 12685107373) (lf 123710025195735) (lf 3522871)) (node (lf 10671579287) (lf 1035945575865442438) (lf 7584194667) (lf 3359079)) (node (lf 3154452519) (lf 62128917192777) (lf 1085498367919390896) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 12885549120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783085) (lf 53332555816989) (lf 3490067)) (node (lf 88520954929301) (lf 9298023808194401632412) (lf 1585320401457250336) (lf 3375433)) (node (lf 53328528777233) (lf 8560262142083443769540) (lf 139104127639725) (lf 3539313)) (node (lf 1333091880732508168) (lf 8855378520966094717072) (lf 8389615707) (lf 13892780056))) (node (node (node (lf 3288604689) (lf 16912449603) (lf 3288604689) (lf 3288604689)) (lf 12416491669) (lf 123709890978005) (lf 3522845)) (node (lf 119857371906203) (lf 175926222913568) (lf 23891640356) (lf 3391829)) (node (lf 123708011454621) (lf 5436448837) (lf 69826572574767) (lf 3539325)) (node (lf 1417261) (lf 120960776315076) (lf 16980345020) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p2259824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc1b64aa582b20bea4d8c9b115252a8e12b803b03c203744a5c6a10eb619ba37fc94b0dfd2a864e4869c953f0c6c2834a9d82ce035a54dc46b15252a662a684fe952f095c1804a95863626e2549c31b07f52a4614f8a8f8866174a546c15b151700ec06e4a898882174a543c2d30c012a1602a8124950706ac0f046f18e2e189e1b686270de12a0605b89ea94ff01541114a7d8386143a53dc72f0ce129e606b8a7785ee29d6488866c94e70efc1a64a7183860a42537c0bd118929b62f08a6b8be229a649782f88e6b1cd427f4a6783860762532c5c71299298e0e181dc94c3059c4b685f08e131e0c3844a5f88a603fa52ec2b70509296e4cd87f494af164452b4a598b1e16ea52bc55b0b752956260861494a724543b94a5189ea0022527c5930c292936135826300e5292e173861694930f640394a478ac20dea375c08d046a01ca30fc61f0dd60db2522c25b078a16b2521c2b108aa186a520c5db0be106462bd88e68317062c031819080f301ec03c82fe947f0f8c2074a3d869601f41a44a3b8bce0a9251cc5c70c1928de3bc87018eda1c02492c925051528d60fa82ae9467171c2f94a318af6168a006c00d0016140a517c52d0a0928b629e860294571bb41b64a038166280a514c2eb05da01ca513c4c30c3128960fa82b48c5b18b437949d585c22752511c4ad0c1928860568286943f126c50ec2c90bfd286e2aa85f681cf02bc0734a198a4a173a50bc4950bfd285624a8a1385b617fa508c9f30659283e16a85fe941b25743b94a0b85ce0ba40394a0988d213824c0c9810e7d281e21e80af01d128160fa821a9407126c2014a0189ee0dea4ffc44313fb0a7c2e949fb85a617fa4fcc2d913ef06d414549ab836a26aa4d4c9a9021519f63bb867c93eb110c2e7460585b2158c30249f3872e0e542fd49f1887e173a2ecc4410bb127be2c9861693db24cc28149eb867210824f4c5db0aaa17c24f3c9330a0d2796490850e93c711dc4f0c5e10be5277e2e285f293b327644dd49dd8eb61dea4edc4390ba927661b3836506520f824ebc183088203aa4eac2e300e5274e39c875b0e052746397877c939f08cc09d8072939b0eac1d683668cff18ec33f49cb8eaa27263bb8734938f141c4e2c7350c621d542d649c385ca0ac24e0c273052126fe318872709c126f6172861893770d9c1b2838f065918ce319872893730f8c1fc49b78ac617f24dac2d30bf919d63b886748d5f1ddc35749b38f8a00224d8c4e112c7258c37f493392661cd24d7c6350e72140a4d6c79d00111aa63b886a8933320444cc82cb050926ae16c8284935324cc33e49a7888617624d2c7b5112e01ca4d1c7a500111cde3b6873693431e84004499f8fd626763eb899b859e17fa21dc0b1087603a24ccc2991021265e31987370a09265626186148d2f1d3434b494d929a0be24c9c29d0ba526464ae8724931f245434d498d828603fa4c5c3950655262621485d2930f0ff42ff4985833e0a124c1c24b105d26063c187528d6b1ad43c1866892ff15f42ba897d80be0db4326897b8ee21bb24bcc379094125de18a840492eb123c2014973886e25ba4b8c49b0bfd25be246840292db24bc180496b89ba25a6367872d8e5e1cb24b3c4dd12cb1dd44b1c7770e4d25564ae8752929b182c3c0c94d0f011b4636889550c191d0e3b6874292c30b3c14346bf8c761afa4afc46b02c213724aec7830f01256e39f850c827f04fc0624959895a13724abc1590601255631d878c92a71e1c35cc76d0d7125463c3894f8eda1c324a6c7830d8d252e3bb866a929311dc2f947618ec2172a4a3c273052500fe02f803f0c961dbc31f494581660a2a4a1c2c1051525061398294925711642f749058dba195602f862d0ca9240623884dc91df240444886150b2622343d58885067a16542b9861911de1f6c40a81c31256241249fc31507f124164828296927b0a742e8492b8d7618d43a2850c91df1eac44288150386143439f87450c7a18d437e87730d760a442e385c904e6211c14e82ed125201cc443892b07ee23bc49dc09b050d24e60b382fa8c6f18dc382421f8446087c0ce81fc926f11fc245837a926b24bc17d49338eee1b22498c16705f617cc497c6c9125b1ddc3ba492b88b21eac442846908ee222c3fc88f3124d24a621e85d2924f0f6c2764925836a0022480c615110a16442ca8619120217ec2ff8561059e0b0c1bd82ef0282115a480c9010a7a158c4178593111a15cc40a8923835a070c27f850d12431ccc48fc7830e7d240644285911202222c47187f90b2622342fe82d9059e0b0c417885d108e05841398815123b092c48dc1c305ee246614889178d8e24563c186b49227067c27c49118eda1b2a487c10b0212012c07880ef121b001402f86210ee21932312c0050c471894311490b8eb61ce2482c0b7017a2412484c63b0da1241e242849706f52416212888892071ddc37f4901890212441bd48ff80c6019417748fd81360a2a47dc00506da188c3b586ee91f312342fd48f7859e17f2251c379094518ae002862d0c5523d635a829291e705f40b8807291e3165430b48ef8be217cc2aa8477105e0b5c3fc48ed908e2134475c31b07e923a60ce800891cf070c28648e5817a1042471c489093a0dea470c1c90afa143246fc0c1095e237620785c90525236e1dc846f09c1) (ReplayFast.packedGroup 6 0x17142f483f708ea1bca5bdcb7b170b02940ac8b8385f61b1c36486cb122a19b406b80dd005e00ec01a8871110620bc42387b504e62b845c0c1bb034a2dfe0f4865c96f71f4c3ea87db049609cc17c86c70d9a1b3c48a868f0e5a29c43f38b7b0fca11ac5be816109c20efc3f44b7d8a3e173a5bdc4f10b9e0ecc28f87e916f315342d64a2b909a28ac45c4b7780c609ba5bac1ad03c128ae41a8a2b10352ade0dd81a503ad28ae3ff87e104e602d43b187b110c6056448e84f511691ed613981bf05211ec6167829b050d1e5640b881312190ab6124854112f9097e15c825f04ca0ab23c1c54910450ab64ea82ad00e51dde2fb85f108ca11e42ee86ee8ee3114c15a476f83ea1d8a3b6c1ad156d1dae139891c8ed31ef400447678f9200223b2c79100111d8e3da80088eb71ee400447598f2a00223a2c7cd00111cbe3cc80088e431eac004471f8f620dea38ac02b00111c463d38008867f0eb419f433b875a0cea19ec3ad06791b163d88008866f0e9419b4335874a0cd2199c3a506650cde1888336866b0c4419a433386220cca356c6c50d591a4e36286928d171b14345467b8d8a19ea324c6c50c91017e390805e800b1c8400246e78e421c7a34ac76b0d291b6e3b586da8da71dc451546218ee21882331c7710cc518e63b786388d4f1dbc35341358da604d204cc6d30131006636980188d4b1b4c35246b18da61ac2340c76d0d01197e3b6865e8ca71db432946e38eda1b8a330c7770cc119763bb865c8c531ddc31446c38eee1b0a32cc72f0cb1193e397864e8c971cbc32546e58e5e1c42348c72f0dcd020e3ad80828d1f1d6c3ac468d8eb61d12342c75b0dc9113e3c1844e83371e0c0cd46578f06195a2e5c7670b951a0e3b485ca8d031d942e546618ec6172a227c715089d066e346819a8cbf1a440cd465d8d1e066a09ac6850269196e34081348cb31a0c09a40998cc2026232bc65b0131194e32e80988c9f197c04c40838cae020a325c6590105017e329805e8c73192c02f462f8c9e017a00cc639003118a63178018800b18a40024b3593a22cd2570c01f15c11bb61d486ec807f007401f49eb886227aa4ebc29f13ad072e01081ca8b170ea42c543c987460f222c4c3a90b1116361d4858c897b0e9c25e44bb874e12ea193c30f064d00f600e803c866f008c19b433580460cd2199c02306650f1e1d183c687970e8c1e540c3803e030a375c3b10dd5011601280448087009402143df87560f7a1eec3ab07b90f861d583e0818b009c06240c7804e031a2ccc3b10b31073601481cc89a30ebc268459b8762166a269c3af09a5133e1d784ce8b3b0ec42ce4b1b84722c6a088c11114bd04fe013813e96e72b8c2f94b71898613aa4bdc3e3017a103a328c65100bd0db625d836d12f61c62310c62100092dbe18d834a96db02dc2104b6b83ee086a360c7830d81273e04689ce84c309a413080728ec31e0c3b04b698f4a2d9e0cf80088c4703d400286230ced1bb61b685890dda1dc43a5462d83da0db431686ac96cb129420d4b6388a2186256bcad70be51cfe3c1873f0a152c7e4258b1e96c3164430b4b5f8a7a068c27f4b5d85ca0aba5adc4b9096625f25acc53d15bd2d5e59e83f48d0f1a1c02f4b5589b20d0c20646878c961dbc34348eb8b8a23aa5a9c06500c60bca47ac78311e92d462b985aa969f0ebc1d584ee969b15ec286474d8bb617ca211c339084519463a686509697182c5a4c1b90ae614725a3c85110b212b44274b458aca16fa5a1c5210b2617024adc78312b52d062c8855d0b7d2cfe11f85be967b0fc42814b3b87c60fda59cc3b1075a147259bc7c100112cd62e085c3073614c41bd4b338ae6182a598c45108352cbe1ca839106bd0c2617282bb05620c2407c8a4c965b130c20d4b2b88a20dea251c373094527461d883ab0b811c1638289d10bed2ca62f98b278b8a0fd2592c3e308212c8e1df85ac9643009c0158424963f1e840394b1d816e129420f4b1b8a7207ea58cc3e9094e103258bc5db0c1918763b7861d00091b5e3b586d6962b02f406c46438ed6190a589c349081a1c2436f49bf817a056c207870d89ba18ce319870c8eeb26fc3ba4b118d6a036a587c91f0d352c3648482fa96171784584c4710be51bce379836c960f2b44582c91705f52c0e15f828a960314944f84aff94ee036a57eca6715f72a8427f4af987820d3257bcaeb146e17ca57ac72909c12bce166828295e30f8c18d83f915df274c27e4aed8aea23ea575c46907ed2ba613982f715cf245c5684ae58a4a10fc2eb4ae38b8a0fda570c0bb0172243256fc31b09f92b762e483f695b712942124ad98bea2b5e51b83f695ab10bc2e94ad38e6e13f2568c0bd05250ab607c82ac959f0cc42874acd84ca097c0394acb8e7213f2564c15b09c127762f7873993ba1ce2338c9d10ce119ce2a485f08cdb1db4336463b8c7619ca326c64d00bd2b1e14f8928958b02c41434ac381660a1a560c143020118f631e80bd11e92afe36586b914e12af629185ce957701541104ab9887e174a55bc54d0c6318c436446a18886174a31ac6350d411cd602f86f50ede192a318c6310e692ad614d85d08d3f1db434f4ab3814a2a32558c96909c12abe13981c314e2263c0ef4aad83c22aae17f891192221a7a554c3bf02ce0d3c17f89110dc52a9e1df84e08ddf)) (q (ReplayFast.packedGroup 6 0x13aa5dec1b505092ebe01d80bb0bce2eba5ddc6b90f0e179c306860b122a1b1c35e8a7b0d6e1b0c08182730fd622a43e38167096212a417f8255048a017c32886ab0cf22ecc154852f03da2eae0c9876694572eac51582dd0bfd2ee64d589b2976f26ac3b44bb593561d8a5d9c0f5012a02e406b4bb18cde1a141a54baf82c6032c5c586510cbe0c7438e834b0dbe1b844ae89030c1a0fec22484ba975b0ee44be4b8380762dba002c0050d5607b2515ca2b1755079e0f38b829757284c0064ba98a3e17421f9c16707e52e9e0d1828487e700ec1df8a8b069e0fcc2704715867a13d438a48fd834623f25cdc24b05f12e364ae860a971709cc5c5894694572e345158b9a974b26ac3b24a2b945618a44048857014a056413982fb0d8e1b2c48a866d15a22a2c5d1c8c3086222425cfc9ab13412e365158b8d173718a43f54b8d971a18a442b4b9586720d825c6cb8d0c5220225c6c273014a056455286c70d9624543368a7115162e125c5caf505212e2658e84dc970b173c3148a7391a2148c4484a2b917218a616c85fe835700ec539400d945600340d5880f0fde2094314899b102118a63e880a504e6056455286c70d921b2c3678915120619b43968ad101ba2074218842f102a207c23584e1068e0fea0d5c00d145606ac41f87d3172a1fc40528b85154a10fc21886cb107220dc33680bd153906ae0068a2b17121fac3ea87cf133a09cc12582f90d8e245453887e70f6a1b3c39686c90cfa1c243ee878f0fb206ac21f84310fca1f8c235816111be138426e82930522129425680bf03761fb430a85930fd20f14317890f015218920d5c27304960be4363891514e21b043da86cf0e5a1b24357895d0fba1e3c3ec87db17161f9421787e305260a4406080bf037617ec0d58625171a18ba0d5c0a900960c7401981ab0c512e3629e8049035a082a5c5c7e70fb211ac0b084e109ba0ed41df84a50fd22e2c52787ec971709cc2f38a3b0c1612a40f586ec971328ac5c08a5a95eb06fc5cd4a5b94b62e3440487c710fe22a40528af5087e10c446588c308d6056c05e8b8894b72e341398a5b15ea10fc2188b8b017a02945d1815b174e035a5c4cb9f01ad2bd613980a515ea22443e3887f115200ec5c488cb085e230c05e8ba8971300ec052846b02b62e2257ac0a515ea2e925d4c0d9174f18f43344ba5971610bc5d1899b02b611ac05287a310b6217c42e803b17132a34334866b0cde245433e8635021601245c487b5121d2e8e4cd88669717266c4324b8184962e8c21f843117021fcc401880102ce2ba25c0c24b014a056418086c70d921b2c36786c1120619b439680dd01ae00bc01a80bd109e22f41398b8117152e8e1258b850fe61e4c3fd87f70ff209cc01d82f90d8e1b2c36789150d822574336869f0e5a2b443da8801085e200c0b38b8301b6027c05380bb17422ade55b871b81762b8431283c10e36138426f845b09792e8613985e714760a9c30681e90c47112c311499f8cee03d2006ca2b001a267c5d082a31022266c4124ba1907e2e564cd882a85472e541514b9f84e619a433589150cfa0a443da810b037601244874b9d83ca24325cdc1bb15c12e662bd854d12452e5e0d684fe972b174c2e785230a4a2e3c127854d053621a45c9c1ad15f90a8e5c682a30fea266c4044b8d9086266c42b42a385462e1e4368b7b8536174a151c0a505462bd605e8a990cd2036401d899b10b92a66139863c8b6f19b457a42a3814a173c2e98a9900762dec0ad814d02ae2e1c27883b305460364337868f0bf614f42db8b8f049e16b2151c3b305462e325c8c5ad0d3e1d5a5c7c29b10d52e3601d869b0dbe2e241a6834f06220e9418e8ae1037e09040ef42a3803e00ec13980a5122a1b043da8a710cbe0d3437486e10d4a240c5c482a300960c740d5801885470a6c00f885b10be0a8a5bdc5d3153200ec05280dd0cd6240c5bd8a9b170d2e2e052846b07f60c3c27083a3003e0a8a5c4c1bb034a07725bdc0a5007603743378669122a19b427884eb076612945c48685069a008c5bd80ef0cb52e2601d801f01762dee13987b514e22dea5c3c29b10cd2dee342834d0cbe0934024808295330a6c42e465f874a241419b400d801a28aa226c1ad1531071612985ac807f179c306400d889a00343f887f30fde092c13982f90d8e24545388abd100900361a0865f101a203c40b879710261f441398aa5014a056436386c90d961b3448a86c10cfa240c4e4866d0d1e035c06e80bb16f60034151803f038a0a425bdc251009201f4085846b103e13c41ea8b791045197e32f87d30faa092c13982f90d8e24545388abd0fcd197e052815903ce20a41398aa50d8e1b2c48a866d15a229c406b8837150220ea0f3c0a502b2092c18086cb0cda035c06e8035005e007436489030d5e1b1c48a865f03ce09d40dd829083cf212442280b9049602945708625037e0a442e483f708ea118c37781ad03ce1514103465f82b2029412583010d9619b406e8035005e035c363891504e61dac3da8b7b037606940f4865e96f7173c29188a110f62b82226c44d0fe21f3c3f787f9049600ec17c86cb0d3e2dd2226cb7b101a203c40b8797102620543e88aa5014a056436386c90d961b04481866d01ae037401880370546064c39742a381720294139862b15c2079415182a5089a) (ReplayFast.packedGroup 6 0x92c6374c9f939232761928c9b835e140a64cc5e10ce531a663482a4992f09cc5384c958a8617c2649c3e507e932462c2860a991f1eec43c897c991b201c16b883c9917200c16b88388de324b4339447b8de211ea644c2cd05961fc2097c12f054d321e01d834c990b11cc2a785ee99070e8c1d384d899030c4c18783f498ff10b42754c7d84a6203263dc1a1043131e62ba850a834b06943128a83805e2a0a0d2c1a50376076263bc29115ea0a4a63ac1630c5d31ce36d83330a1d2f961d983d5112200ec5f24c71805e06bc0f0419583c206540ef4c6f82ce0c02636c0bb128d16363a5858c98d7152c29f84fb0de618ac1f3809f07f131a613d862498cf16942d6822f0e6a0f1a632c8ab06f5318e12b82f898c3225c1bd4c5f87a213b20abc03502ae037262ec5630ace316e453837a98b3137462bc4a50c29315612782571055314e0d384fe98a300d40b180dc989f040c05a4a2d945a2f1a626c1a303b12f1e2d68bc7078a1932625c16105f5312613d83e70cc130ae48482f888fb30ac1fb838708f9002e0ec800b03bd15e631086250c9a15e4377445b88b61372623c01f003a036a622c2cf05b61fd2621c3a3075216aa1c0c38106fe0fea620c2d9187f0b6c3f84c3d94f61b3c17d4c3b848e16ac2d6822f09f6076261cc3a3074e137a38bc3b908ce13621c3c3f7070e0fe223ec6270e2e11f261bcc2b097530d6189830f07f130ce0a982fa9863091417c4c2f8c421c6425d4c2d84aa058c17f4c2b87ca11241fb4c2782ca309a227c3e508b612a42274c298bce04cc306416d8d0e05b2613c03504b20f143254c258bce308e258860c8ec3069c59e8760978f16b42d283b9178d30862f3857f0c15014e603850306421b4a006c053104a17fc16c82db0019307e40c837a983b27e43974c1b8f121a342854c198d021e1a34bc5e704e60bec36389150d8225744a3829114760a9c5e9860d0c1602e405d822f0332112c07a81cb0d2e19e260bc3f907f60f8c40e842f08d6207a60ac54b0ddd304e5ea878105f530461df89b0978b10fc5e24c0f907e06d43b34c0d93922eca605c57b0c1130261d984de980f14fc27f4c05816e035a601c5770a7e1692600c9c9172d2ffe0d6863097fb01b4031827097f725542d24bf5918e2fd445f46478dae191a5fcc86106f52fde217886497eb0f8c5ec4bf388b625f25f8ca7b0e5a10c45c4cb8901ad2f5e5eb869c97df272437049af935e1c0a5f6c73d0a052fae55980a508d619ac4818a9297d3274c27f4be78a6216625f2c31b069d2f8e284852697c3059c0ac880287e7095c0b383f305fd2f7e384866897bb240c1fd4bdb939616923aec72d0eb92f66052846b07ed2f5e4e4850297ab179c5114bd38bce296a1f9c6cf0e5a1b2c371866d07e50d960168365062a140a4e3c24f0a9a0efc4e34bd188b6119c3794bcf8bce0be43c08a5a979b1f3c083820a97970f041da8bae979306b43e94ab195620bf25e3c5770da52f1629185d494b715ec30542a3836a1d92029c053054622e452d87ea978718bc36d8334978314943684bbf8dc61d5a5ddc22915c12ece18d850294b721b414d85d317660b2c1668a5b107d2ece436829b130a1d9a355c05f0ca21aac33c81ed01ea0aa25d7c4a9096225f25d5c03502ca03725d0c03b03c1267606e80d7006a2b82151c053054626720cdc1e903352e0601781dc8caf0f9c05c865696e30934024820a948f10bc5b846299066291c41e42a3933618a4431882b0bfe0b6c52d82a2956f284c3fa4a2b837e15fc14889530c15079e21785ce80b710bc5be4053945622e43f5885700a620fc02d88091702056405281e680b71fac1398b9b0d8e245456888c30d821ed4367872d0d961a7c336895d049622a443f87c71172040c5d08431085e2244465803b02ce036c06e80b9014e016c55b4ba184e62e6c363891514e2234436489c91172173c28f8523035a23544488b858a9a2a7a02dcba100b62e2a029c2730fd622e4029880902b2029455286c70d9624543368ad114e22a2c4618aa991a22244527c5230da310c42e74053917209cc368805314e2234438dc4f50ecd162601d82571551014e16b82730fd622a43e388b90d6e1af435c86c314f61b943c3871b119610bc21f88c311220f8c05e897b0076104406c84a501b60cc404d84ed02a6058c468811f024a03b4029805507be167c2c48a4f11b116262f3860b055208b4297805f0e9e162238dc9150d8e1af43728a7b02061fac454887f0f8e22e40b382ff04aa091412b8b850e3602f44bd8a9d095e027c053862f1756189238dc72d14f622a443f87c7118610c4448803b1516036c04f80a717561c6a5c2c6b90f0e1af453d86bb0c6a1adc3618273115221fc3e385e70c1a182c25684b10952230c02f865108621d3c33c8891176600ec54582a901b6029c2978ae10b12065c53146d183fe09cc3f588a910fe1f1c5dd8ad114e2230c5c288d10076173c28f88d50636095c55488cb09d6129436884c311b11b461398a7115a2179c4a38291037e2ebc36882fe97771fac35d86bd122a18d43468a7b0dca1cb43638bbb11b2173c5df88cb09d61294261897b11852efe454887f0f8e059c17f824504ae235428f852511a222440e1803b1516143c06d81dd013e029c19881a70e352eee35c87870bce2eec30688cb094a))) (q (q (ReplayFast.packedGroup 6 0x358c56a884f1ada21346ab8d6110a635541f18d6f063611646b9c4fd1ae3274c1fa4d618a46174c22087d51ac217fa6abcd631ada21346b888530a46174c423880f08820c6c3ea82db05b21fcc41481ad1aad35c66a985f91ada21346b18ad5109e14f455c88471adf0cc41f1831b15e213f4399873b0e121a44208840d06920d2c25283b3019a13a422087d49adb353c6b1cd6d05b235b44b9884d1aa614f4421882905b634fc40787f30faa06b412580a502b22bf46b188529adb17fc4b9884d1aa614f4421884b0922125424087f306f6156c2af8855105235bc423831b1ada1cf427e4d6d901e18ec66a8d6c9adf148c4078d0110a535b614e87d49ad70c541ff4d698abe0dea4b9c48d0bfe09f44b94d678a6615b26b2c73d0d4a2e826a9cd5311f221326a9c5fd1086354c16c82db1a7e203c41487f30faa06b412580a502b2358c4298d0114ce215434e852513922ecc4234d638a46147c4238aa310a9345668a8b3a9ac3211c56a884f08b212546ac87f30e0e18ec66a880e9aa717f46a989f1108d357e0ac83f71abb1bfc06b4d5383ce213c6ad8d530fa9356e18d82db0fe602940ac89b917cb1c1c31d8be49aaf2b5442783e31aae02941fc4d5987c60fb44764d578e06242c281831b1aab2ae44234d538882173a6a8c257157e0be26a7c4370ba53536210884e9a9734a42d2475d88d60efc0b0875c9a9317f42ff855f120d351e2fe855b120e17fa5efc40f17be035a6a2c8e115c1241e42589069a87056c06b4b4586622d126a0c6e50e8d34fe14e8a889a7b12342ff4d3b807634e60f0894b01b51d76270875d0b5934de342872a9a6b095c5d0498b9316100a4f9c9f3065533ae67586149a67247c2874d31921224e2697c15505f534b617e8d2b8b5a34a634786cc9233059c65c82fb0b8e2462693c91505213496214841a9a470f8c1f3850f0c42348636c83329a3f0c6c5498d1d93a6141a68dca350ecd31ae5688bdb99a225ea5d1c5cf0a3e149419e405380a6209258ac42f08352bb62178b2c920b15ec59688d888eb2f6c27e446384ae15ec0e182ff0a1a1a3436641c199aa19b43658cc480a7070446a8053014a22a443f87c708ea2344291889106362bb439d84630e0e18ec66a886d120a230c01d8b1488c70c6c05283fb1766118c0d78ba2970f31ac27e4aed814a29ec31b8cd513722bb223ac1c111aa014c2848527087e2e1c21f834108ea0c8419284d5014a22a443f87c702b2095c68d81a709f6347412b81c30cd219bc48a891f0c6a23840ef803515c20a5a68ec99d02ae035c470857d0172247c31587530df60f1c2d34d1b84ae34665558a6697cb02f406b4475915221fc3e38b7b10da056412b80a5038634541fd89b908ea118c5f2850d0a1e15d468bc3330db61bba5f2c7490e821a944e48c9f03b22e8e27e81a718d5070602980a50a3e14944688825112200ec18d81c30382036466a80bd15db21b4461890585362b520e0c6690cd619bc48f89c90c6a1a1428684fd03be2f942b9853d167d06f6286850b03822412029c82511962e8c5f588910a4a235429188d102b611ac052805317b21c0439484dd094a1c1c31d80d7016e138406e870312161bf448f87c9076600b40de831506c2107c19f41bd8a0613f40e885a10a19014e454887f0f8e0f941f383e311862e243a3873b00a6140c27e81af034e152c29f88fa80a70c9419081bd06661b6431081a700a506f6287850b037a2bb25c4ca7b0e5a2e2268ac1c30dfa1c1c48f863b11c2143c06b8157017a02ec482c90506652e8e465846b014a2e8c383863b02b6035c05e88c30862224454688249a2704e40624ba396762a4c5d14d11838629c42888d0f8d1a1aea686c32b07fd342e24583d109e1342623f84c109d5341e01780a301b934162e3860a9a07104420983eb0c4a12d637784b50c5d34060d6824f0a9a2bf267fc27504ee18825a2c1c30a1e1d243a386bf0dca29c42e4840c87a709a41e98b4499fb02c45814cfb8bde17742ef86f28e1b1c344bd496d92da17da67cc2cd0fe533de1df803b0a920c6c27e8bef069d33d6485877b0bed32ae14d8caa99e717cc51b8b3a99e3070c0ef4cef877e16dc5454ced8cda1ca2675c5730a1533a60da876299c70a6c6714ce799c21554672c90b0ef617c2304c4ad0c1132d62a48cb48ec311a42f987790e6e1c043b9831b15262b7c66983f50aa6150c2e483e7167a1bcc3b081af0c55338e13382cb061933862aa8b9699bf0fe437f80d899bb06d43b44cdb87aa336621f84f099af0a9c04b852d854a0a9c29680f50cf61bca66ac0a502b22a2a669c3e508c232cc2f94cab859632aa668c6e50d79333e4aa85aa999b231c56a88be999720dc56a883899930e8c1d28c43177e0d32663c6850e05331612b89569983278c4b28cc099870f140b28a08829b03bc0a6810899830efc0ad8a0892ff16b42d283c5077225fa65fc27317aa254c5684cbd836a268a65dc1b5136532e62348930996f09cc538895317a50d76276835d09d532d62f0825714c1113e079844e99671de438083f4991f22746474cb191160ce445e4caf849629821bfc16708d213841fa837f079132b619b834c99570c1c1868265141532a6095813309b904a609482fa994f08bc11481d8825304a41534ca584521bb2651c5910c2931fe2618c7e9943) (ReplayFast.packedGroup 6 0x1f5414e8aef0d42211a6fec92d0d3937ee22e85f69bf324b42f84aef95de203a5f7c4fd17de0d226fbc5491beb0c6c2348df3959617da6f8c9d315bd37be2ef85f29bdb153c2fb438d8be617c41c6845d0ddd2bbe3ea829d15dd35663a0890307e92bbe3ea8aef151e213a577cd5910a6174c0ab8857088210f4428884d07c62bbc5d4885496270c6c5894deb9aa215ec12b8a649ab3174c2208851087a21340ab88570682070c19884691ab137a6346850e9bcf12bc253897c9ab335642878de58d1a1c0a675c4a519d5378e21c8a189bc30c04366868f0a9216b22dbc5b701b9377e2a885f695df0c6c1a0854907da11a457788ec9bbb055c42b89b907f6213c234842f10a1376e2a08dda855b0924156897d1bb717742f84dd98a9216926ebc57f0aee25f257bc3e308d22bda4b3c9670be5375617d8a7501b5374e1df8a30998f331c1a74b2b96561c9a39cc73915bd3746198834c96ab1cb45aa83f4952f059c54b4dcf87c6152423481c31a0202f44148dcf17b22bac3f9809b05ae0a1a6e7c6fd0e0224543bc82951b9b171c2f74b1980760cc43cf88451092059c06d86690cd619bc384891f125a1a1458c841108260d342e284af09ae0ed41e0850b12fa055c29585ef10ad372e49a8a409b9302c41444dc7865e00b41d98345108e10fc1b08dc5862a13f26e1c4f51341370618a831b109a10dc059848f080136fe6a08412970f0f945c34dbd877e137a0a3c421028e106a600c5670c052cce4ae8b3292ab183c4aa8c00828f051c0624bc78af6142a5d6c6cb0e521d5c3c382ff0c1e288c0aa81690afe15dc2f2897d178e2eb41c684d8920f1af435c86e50f0e241a6ddc96909bd36e619f8431067936de36382fe9b6b096c18045a985fe34a42d44ccf8afe0924667860e8e2f119c18b871712c7258c1fa4da98bc636a26d9c3e3081936c61a4850b1b5f247c36f4dad84920bfa60acd37069114fe29f8c149b5715ec52d860f0bc62eba6d4c5e512f9369e05b841c9b4b12142014bad878a2eb26d1c0bd1b432b442e4840e9aa7354c2e84d9f8ac6365e16c85fc9aa7203c2928beb108d167622c8a92846b170c2dd82350b3926d649c86c70e122574483c40f0b8a288a0abc157101d118e3c08c6e82af26d44218d531b2e1f54231885502ae14f42b1882910a22ffc49c41579b2e1f544da88430bf617f416c82db10521fcc12581ad136a210c6a9885102ce211442482f70d8e1b243658915120619b434f8d0714ce214c2798907109a02945ec81571b3b172463b4d9788c621546cb88471b3714944fa4d9788c621546cb88530a3e24f26cbcd97109a366614e89289b2f0a7418d8d530682118c42a85d10ba610cc407884f06620f8c6c4840d094a2d1c30a85730b5e142c2fd891f08b21bf46ac446388c6203a6abc5311aad364e30a84a509be35864b482fe98030efc2d544639802213423189b51086095c6a9885105b20b6c41487f30a9a34043ae8853108e148c6cc4d498a9a1692600c463136a210c6a9885105b220a42a68c0088c726d44218d5310a2118c4268d490bfa14f4600c82904ae34044298d5b108e0efc2d68c010ea9356e21c8abc88c726d44218d5310a2167c42585fd1b26211c6ad87f302c2365c2ff855f0ace0dec2288d990a46214c2318d6110b13666368884f07c627d43ea80bd014a2f6437f8a9c9ab717f42998d97109617fc2b38d5a9b2f17f4299859f0ada36561cd85fe9b2717f429e89b51086095c6a98851077e363e2d687551a8f272456f4b2b92060fda4dacab5136a1f541678d4710aa2cac6a485fd105214f46c788530a46203c423824f035a364601d8afb95f607826c7c2cf165635244148d4710aa34044074d8d9302142a595cb2b101d361e59d8d7d88b217fa595cab51aa635f44da8d471af6211c2918853109e213442a82cf0536070c680882913f61164595850d0e82240c49d8b3a965727ec42585730af621642fe86150abe159c5954d7b868211145bd4d47859e35f442789b50faa2ad4292851f101e211c429803b0662351c42683e306360d2c36f870911c92e7e1738598936b203c14f8ab51b0e214c28f88551af61c0c4858b9f09fe14f42a689b510512e7e0d68b9f105135ee4fe843d109a110c6be884f1aa621446ac845908d635ea6c3c9fd087a213422188470636203c6be884f07c60cc46c38d8b881a3626385870f13921a143468503069607442874d8793fa110c55a85090a4e35f44278847066210f442683e31aa612945a386150ae616bc28585fb0e82116448188ec9b0b15cc30a4d838a161d1c3a186e50f0e10346c0c5c50c1126c6052815b08d626c26bec29b0ba62624218884d108e35f414d82cf050a266c0d184591aff17f429e8d1e9afb0a6c167893a9af7283c3f94d798872173a6bac4290b9d35be14a86b501b135b6481870a9ab712241bd4d539aa635bc4148d6d15aa213c6ad884d1aea10fc6bc880f035a13fc39d899b0c6e11646ac4d799aa635de29e88f69aeb35b42e94d6f909627ec1698491090235a42fe4d6d8536354a6adcd53091a266a6a9cd531ab621346b1c4370b9d356e6a985cf087e211c22087d503ce213c42180bd1ab60c6c0f385cf087e211c22087d5109e0f8c407803b19be029450b87f29ac3186430a8d57847a16626aac24b1725354e6a9853d1086)) (q (ReplayFast.packedGroup 6 0xebc30a4b6b8aba2daa705cae30bdd382616b8944992b177464a4def877e1362232c4651bdd381e29e84590c01292e30e86d5064d165e2cb8a4a8d6718843594e05893a158430149958b262652701c223043215740fe416f82f605bc0394a49968637a45244e018ab617f25cfc45116c62e7c30a4de98b2618540a486169b9f171c5684dc3939233823bac7750bed2836506860a82af055c4074dc1819e0a5a6d0c6c705f535e621484028a8f17742a385f09aa705fc18649df925a240c23489df15d533c60ac8dd499872c5c3c0893895df15246e548ed8c7a1a6a3d0c68f0cdd0dfe0df81bb1219055e6e1837f1086055c42b8aef11da1e8421f885108722134218884f053617442928dcf10a923b61bf8b7b1085211e33087408f430dfc4218b7b0f42215457781c3108e2cd44278429085e2144426837f10862bbc01d829b1aa623b43f9869d059a2e9c0ee47a195de070c4238b35109e055c42b87a1085210bc4268cf710a11e86577884703862cd442785090f420cf45c4c0c9028d2d1e18e83f8966b02f4198870f0822172458cc2951a1e143a387cde90e1d211628f823a899b15244b644759ada2cea1bfc475108e1334577815710ae2cd4426837f10b2176c4f88cb910a10dfe4228855166a21343d0837f065e11d442384cd15de27c442885cf086236e41aa884f168602f411f8b191649211659a884d06fe0cbc23a8847099a2bbc12b89f110a231bc42286c708621c24427884987c62392422c257166a21341bf832f08ea211c2668aef02ae215c422884902ce11a463786c70d921b2c36789150e12240c34f872d198628241d98b47014e367447283f5109e0c5419c836910a600b46784b47966a2134577815710ae059c2348c6f0d921b3c4818b891676213a59ac475108e13346bc4b1998de2424389491996ca2c5a3cfc54909f91cd60b3873486ff0dfc42784cd08ea1b44423473588d213721bfc475108e1334577815710ae1e7c42489190d6e1af448a89030dca1cb43638c2d13e221446378257048a21546f1884d07c625ec1bf84af0e69246648c885915de02f4266815710ae1e7c422884915a20a5c0dc81c3037e214c28e85730b2621542a482570b4a1d7c48486a5185a0bfc6388153137333fc326491995de03240ab88570bb6133423a88471232022442a80bd1b86070c4dc8a5a811310fc1ea8367008602240458cdb09de114459a491982ae215c2ed860715de02f42048851168e288c3c6878b0d7e1b946d0451b82ce288c06d863b0f1911d657784cd068211d412b88551232091442787a10676173c58c885302ae215c70088590bb602f401d851b0a3a15cc305878d0f0a1e2c31d86bf13921b9406d829711ba05640e78b470fe63704281451b847e06e428d82970b7a1adc29e892d148138062e78b1910a608ee2c989ef0a3a13d411d81cc96332bbc05e81c316320a5c42886bd086e1b944a6884c9aeb17242084919899a35d448c4bb19762036a6eec60d1322137259ec429028d246623a8255048a1334577815710ae213459e88530386079c48c8850967b2bbc426840900761e7c284831b03ce21440b388ed0cd61b8406d834b0176197a476c15710ae21342348aef06821e7c42288491206272454988ed15be029c04f83e5167a154c6ecc543034e23ea615c60b1373254c14b494d817a0cc4592447588ea2154577803b068213340ab88570f4226e4427833b017a35340dc81c310a614742b9859310b2176c4a649b995de00ec266815710ae21144248c2b109a079c428816708d231bc36486cb0d9e240c336869f0dc61cb44dc80db03be13841e08af4985713346ba447588ea21342668d7515de133401d834102ae215c3d0884f067602f46a68c2b0372070c3af88530a3a15cc6ec4dc39b86214a23acaef099a0fcc4288aef00760d040ab88570f42173c217884f067602f46a681b90386214c28e85730636152423a4d4d83be263c14b49b995de029c18e80d9069637744dc80b7065e35326e3c09f014e188259fc46112f9298621b8974899b1334429851f10aa095c0ab88570a922bbc291884700761e7c422884914c2077c0ca8c71167e1b2436586cd139224b4336868f0b5a0efc1e1885115ea371c426843712ea1fcc0ac877701a602743124dc782ae215c42a8c098a922b7a59fc4cd10a6147c631885492eb02cc4ba4a61899a214c28f885504ae371a266caef0f3e211442481c314c2215429288470076133448486bf0d4a30b4148829703ba077c13a8277017606bc122890c899b298442a8525108e2bbc01d85090f420cf40e1815710ae211442486e90e621cf43a4878d19c2143428788290ae60cc442784cd10b22c5c2c384a51a4a213418d8adf0a060d3c29e81af034e0ecc6048b3f03bd302634d869f122a1b2c14b8c2d15c11336577861510961324266855d0aca0dea266c4a510961e8426184cd10a209840b38c090b7d371e34f86cb05f12fee2e385f094c3055c42b854904ae070c5778a610b8e29c448d86b70d76059c4e486350d1a1a3c42881df0a1e371c2d64a6182ae215c2a4825703862bbc5fd885914c21b3435d877b05fe31bc14b85ef0296214405e8459148e213a530c15710ae152412b81c315de18d4485868d0d1e077c28785ad1b8e29844284bfb94b615ec5fd4dff94b615ec2a48bfa95df) (ReplayFast.packedGroup 6 0x1a1c0b548ed8d3e34d444846dd912223b446588d504ae00ec45487c710fe107446c890502a6058c0ac8957195a06fc32a864d0dba3a6418e81c3112200ec0d78ba10d4a1a8c3748a7b0696036405e83369d332bd467f80d91c6f1ad41494cad83be1a6c34e891512ba240c14885c70b9228e4305857708f9255e04f80a701963a92482c25700760bfc55586cb038606fc0dd866d0dc6037406d80a71b8e02f457086d9078632b2476c3f311a9107620e886d05362dec71b8ad50ba210fc0d188c300a62244404817f059a0c34183823f05ca209442b803b04e623b40f0441d920a22444ab81e7098610bc748882511aa00ec12b841d1a73393c596441d91a20cf40e1841d016e3532482c43f120a173a4abc9571d4620fa4abc3ed12ae055c46180bd11220f8c30388a910fe209474c803b11aa095c18d8cdf0136027c0538b03034634e40a981631d4b0dfc6a64ea39122181c4128e990076092c46a81ad16ea1534750caa1153d38de14d85d100a638dc4044e9f80a620224abc2731a7e1fac41288c3017a22e44488607115221fc01d8e9911aa2b4412b86bb122a353431a81bb18e20c6c01d86690d361b7c0ef834f037e0f0c57080d901b6027c0a9837e920b0d0421f85250a462354468882504ae070c7508e9f0d361b1c37e8e8318e2068c0d681a7107e255c482885692af10fc3e488ab16060afc4ab876703ea0ad41578141022228a407f83d7098213a24abc2bf16061f2445587671a3607d417682eb14520ad447983d7022213c2482c1c304ae13543e3827314e21aec35e868d0dca14342878575065e24144618957101225d445c897b062611f2750c52511aa148c46881c3087e3a7c34d825703be1b1c06882f69d3f245448f850d0a1e0cbc48288c31d3b02f414b4e9b85ae0a2a74cc8d91602230c41288910676383c42288d09d2f070c28787490e861afc3c38e95947229c2749c0db0d6a0a5a555caab03bd3a462e785250a3e0cf42e9829d028d3a3e0e1803b0d7e1a94538829714c6077c13a81af04aa09145704e8d8e0e1cf41fc88fd0a05348e5be833c98cb15942ae8c6498cf0084633441980ca106223ecc3508f90c4e1898d229abf02946af49c7835a271a68bc3111a2d195e04f86568ae311a42ed85f30ee62574511456b8ad60dcc2b84bad895a2eb2156c25b0559319e6218c66883300ac20c497f988625fa23ec3a708f915e61d48578936b12b44da49b9803a26e272fc30f1cbd2f2e1d38bca973f0de45cf4dd78752375a6f3c3a71bcd0dfe010837e9b3b0c4c6ce44b5874e12d25adc3a716b52ebe1d38bae93b327344ec4d17874e345a525c30f1495346e1628d1a8f2b1e5c3ca40898a4a02225d1c02b1745334e2ef8cd2889f17ac2274e8b84f2066a32bc2770cad197e011865e8c5331743144e8981661d8a743c0ad0ec931762af8c5c9d0b20cc1bd4db9805636e219fc02b067d0cf6015833c98f30f941f3862b0dba1bcc1998c789d07095c0ec49b9806a26e2740c0d918a226e601789b89cff2b4473ec6bf0d05357e23b8d5e930326042884de587c60cc418d850f1bca0fe273dc33107c60c6c28187330e761c24348863708220d2c1fc80b7005a026c0744e798692135c1fa4e778d4a076273ac55f0bf9350e05e8d4294a717845294e73836a1d12738c2c30bfd2436019890c9cdf0b2c0db44a3915e0dea20cc599067a0f5c27784e902fa128a20bc419082e0d82170c2e1056a06740fd4e6d895a31aa1acc42506b2107a68bc4ad0952345a735c0270056108219dc02b0675331e66383f49cd312743004d838af6360a733c0a5153539964e98a9e9c4338843c243c1878205a42704e638782137a319c633082539862e28ddc9cbf0c6418f88fa9cbb12b451185c50819396e18d8e509cb30c6c23b8e508cbb09cc0e381e90352143c32e87408b97104437285ca9caf0c3418282e702dd2b661f18477014a2b6272ac6190c2a08f42cc837306f214c42fd85fd05b6127a71ac3731c69394e372873a9a5b059c1df8d2c98af15cc62b4dbf866202f46df850a8eeb0efc3ba4e51959617d2727c5170c29393620a86149b1b36342d14e4b8c2e1854724c149099d2ca6481892d165137ce2028403062a11646f9498b931610123bac15b08e21dd2723c31b0e021cdc5498503013639160d1828899cb15246728e249c8726042d24e418aa2290271fc5870c152cae0b0846b165538f60b087ce9bff176c6ff4e3b88d212b42ed87790e521e1c2f784d90b42182271cc5e102ad38de1668284937f0f8c4df4e3586f2127a719cc450bfd272e4e584fe9c630b041434705814a11dc38283f69833179c5ea8273183138be4cb87789c5b0d8c1cb832c9c5721a4129883a9c53150c2a986f29c4f0b9c4784e258a9213fa611cc230c992cae59584dc92b715242ed895b0bdd388e16b82829c4324b44f449bf88d626fa4adc57b12b61dca6c0c4ad0af614343a387430dca1e1c6c0840e9c3f0dbc1d583ad065a0d7a70ec2530fa517a6328867912fa03d42f482a692df109c4b74a5384e629c452985f2808b01140754e1b8e6e13fa70cc4771675385e1bc853901fe0ad24b3c47112cd2c262ed8b088ffb1ff41bd496392c613626c1c331095a360a686c427091a343270ac06f00e20bca709ca7115a21f9a708c8371c1f070c59a4e0d8762)))) (q (q (q (ReplayFast.packedGroup 6 0xa1a59cc42708352bc60d18e9a9403068c6e449e58166250a1adc40708060d6c195420f841e04724e6c1c3052d271604d8b028df70eb403783af018a1092362c1ad03b1085e15e85fc83f706d4362418383062d3a021c81903f614f4453837706de010c2b782170b72147c45189c510661bec1258861059e0a6c18249c59c1a01c403782f11c2a0b3c2ff82b502221ec237dcb931065085e41981ad0a7a0eac1d885c1047e073457e88a2839b01c459c84f50399010e40c88a706ea317463282170df614f4021470d8662279456f4043878e27144308a01110a14944fa8b010fbe227c0b38043112e387c2348431113612b4386404380ce10e402189cc94030f1c4e285db075a0ebc50088971a4a226c1988af1113e12b474b4af180de019c1d583af1a7e10dc2748b4f091e061a500c3ab075e2b7c18d89d10e761cdc44f86910ef234fc2f787df08b200ec274834b085e0cc444d49c5878e0dd41bb83ab06de0ec4133829b0b82174c2928885138a227c6a98d3f15aa10dc3fe87df1136225c0528af0938b176c4e88897158e27143ef49d188d2396a4e2c3ad075e34943aace0f1135085e1ba8c650a7a085c1e388730f5a0eb41d583af0762176c3aa889f0b82147c29288a3110a0b2c4308a410ee61dfc3bc895d12121cdc71f8b170c162b7c27e8581112e0c64692843711362d3c5ad814b04aa0bf23aaca410ee61de44ae873713a20eb41d78525110a2b7c44b82bf1a4a212c5ea889a8df7228c27a86c48df309444be46dd8da6090c128864c83fb056457441fb80e20ddc0fe81a103f51a8e17c868b925e29020fec68b03f91a4e14d82848d1707d436241fd80e20ddc0d081fc8d131164274447588ea25ea30ec3bf13890f1e1d883af0c2a22ba162c43f085e0cea12fc46912d906ce17c892f13d105ae27a80ed858a001c0fa8eb901da097c75d40fb971a1cca076c0071d6a0b1475c81f5042a03ec076816b139e382440d81b30aca3b020d9c82110221e5c40b82c502d608cc11f837d03ea07fc0c988230f063b1c13880750122067c110839b024a026c05687d103661b243a0875505fe23842d6816702a6195440f86fb148e0f1c578881c8367204c40b89c9125a13fc27e8adf002e20540d98cd90d26207c2348cfa82d707d475d40ed858a3af451a80fb058a001c0fa8eb9139e03b40da8221073602b409240ed800e03b407d82151c120b140fa8eb91d82273c11f82c50a7a0e6c2b28393024a22dc43588cf17fa1fa404d8eb70c3a23245238cd91182383c44740ed81f60df41b982151c120b1400381f51d72064c081859f036a0864110823f17fa14f41cd839316060abc15a809b021a02b41198eb7145203b42cc807502d61f5c431885f10b621a40e18afd035e1a2443384691c161adc3a08d45052d1a265238cd910ca383c42e416b82d613fc39e873712121a943ab82ff03b21a2c63786888d172bf43f346899a6a054c633461d88d218720b5c16b0fce22d434489c909fa0c6c4468cd9118e11a470546898d921c2c63788c7148e185445f84a512f505ae0d781c305f21b1c36486cb0d9a24544e4892d0d3e1a3c538829709fa077c62185ad04ee007c1a3830f149618ac0b58cfa81f703ec5004657931e299a329c46912b5193e0b3803b155518766378e0b0d910a3e31b86a282d711a4239854904ae05ac399873d0e6e2454352875703be002c2d6828f078d05ae234846108e6152412b86430c3a2aac0ef869b0d3e24543ab82970b5a169400f812b078e15e437d86570d1605aa321c1af064a3aca30ec01d0c3a1d7c2d683c70df21bdc14786430c4a33fc35e803d07ce02e4327461d803a242435f82ff09fa0fbc14783c70b5a1d4c3ab86530c3a18fc6e0803c8ca709dc32b8653007a04ac321868902d50a3e00e86f90dee190c3128cff007a02e41474369887e148c1b4441d845e08a40ed42159d7207d407d82c5042a3b4c7604215858a07d475c8ebb000e03ec0fa8e091da235a429e825f042a209445c82c51606026c05687eb09ea23440e1886d0dba348446a823f03be00d476681af10fe22a40c98b950d761af43468a7b09ea23442868d450af62a7446c841d11952e5601a802d11aa21b411f887f1152367414b8ae1017a033c11288c304e2024417b86c71212247c7468d45062a2e544684d21847e3b340d7834110fe1f1c34d8915123e13d446881c314e2143c14b8cff017a3482766cafd1d993b5658e860c972b10c45ca4ed39ad23192768c1f51d720b147604ecf8dee0f1a766c4f511a13b2e05e84ba9d9324246314ec79046209c6ff88209d8b0da41b08523067d3b0e40f825711913b060cf82209d7f176c5114ebd9d7207d41628ebb833e086275cc0fb1d7135a62b38d689d7301545004e09836a382275bc23304be0bc275ac2c514693ace2a485069b2b10cc221833a95f336542fe474f8752193402f86210e9e002c12b858a944b00e457c497986e625e207dc2c501f628924e3c31b138d0e3e1c784009d6303ec0904eaf88d20fea756c55b0c0105960b2803501b53aae02f874e9d530c34183826b14153a9e2aa8e5a9a4710a459e8de31a45382e481892d1c153a9607d82b09d4712242ff4e99943222da22ec5db192a29042f9855308ba25f2679c47102c212b46ee4cad88ee33ca4edc0ad1c61255e29289da8d0f) (ReplayFast.packedGroup 6 0x24c2084adb8b8a2b6a768c60b1c7e16045d74ecd83463b1e18d8d710a053b064648ec3179d3af616e89b69d77156c4f94eb98636362275bc43d0ffd2b6e56d860c9d6b0be417d82550d0d3aa619e8424823b12742514041804a0102080c101028204724b3c16112cd398e305860f0bb612b4461415f82be398a734c14f02ba18ba72dc83902d61da272bc4ad1b652f0e1d28bc29c8b257438483111cba21da71dc46b12062a6c5ab80a10152387e0d386249c2b05ac3b14e0d89a210925abc31b1392240c5ab8a9282ab055426e4dc1917233ce2ed8cf29b77176c23b8a209b1713d40db4cad8ae22242653c5db19592d563768c311222329a425c84b10711e2e1f187850f16240c3728b549ad3206441f4d3982d61d6a3c0cc4b0f022f5266bc5db12cd04be0978cd69a4b271c3e94215842a1da2690c49709e60dea68ac18102e601ca67dc4c90c29333e16385fc94171fbc505880c99572e5441c4bf395422eca048c5bb012216f25cac55f06f52cb62178ba316592d3e21784c31a72079a020c04100e52ce643484f513452c562b38e688c8f191c1934acd877a231a55cc4c906f50d462018351080d2a8e24b837a94d71214251438f871e13c2216c42d09dd29362618b388a43164c29085ba8f5b11a43d64419883201ca524c8b3092a1ffa51bc5ff0abe12246304a29936e20ba505c4890abe307a4f9c48906f527561298c6e939f08ac4be49bf892e2fe24aac48d0fbd24de0b38dbb05f5238e0b5872e8087010c471416b808605aa076c04301d9241e0218d68920b010c72b48f380863aa2457c043126d085602182149157010c524416f808605ba453c0431955228e0218acc86f7010c1bd489f8086273a44dc0431451225e0218a0a8613010c184426180860982442c043149921ce02189d480e7010c0394861808623ca425c04302d60022419c24905f12066021816b0ecd040608e812508a6040223dc55308f51f7e4f983fe8f5b22bc57547178672051a37dc52310291a86218840d8a4a175a1e3c4f513650ef627a87688763232c21788c2875f3a4446a43ad9186234445c8891067234921d5c1d301b50e86256890686ef0ec417f43758a9229aa1b7c10f0441010e021881885c30cc4206428f877a16b20fdc54f08f217da0bcc2e10561046e16d8970822b095c6b08dbc80e30f8c2568b2a80df067c0db406784220a2a021c07110c20f1c021825700ce227c08d889b095a060c3ef829d02f2174a033c07110c2010c1b7837506ee04543fe88730f5a0e8403780671a7e1f7c0c38159169e10fc21b8885120a225a0e6c3bf156104560e68115113e046c44d804300e2218412b83c7095a060c4c987de839b045444f811b1136010c038886104ae0f1c25681790fbe060e63786c7122a1c246d1417980e2218408d889b095a010c12b88730f5a0e84221843d110a225c1df895507c6333c5d685770d721b8c4a788df06360d3c4b1871700722fca08dc04300e221841d683af1a4a225c5ca8431086622141f987de822b0eb41d78115162a226a08ac115053a1f7c03883c710c2046c21f85cd110a073470788a2823702f4021825710e60e841d583af09de13a40a5848f05fe225c36386cb122a1c24336829715a225ec06d81bf097226e208ac07110c2046c0bc87df022a2ae44424115808600ec0a58257030604547228aac83070a1414381a301362a8a08dcad5113601c443083ab075e2d3c276843f086e110424a8885112e1f7c455804308b2060c16b811b058220cc144884b0aa2068c2f085ef1bfa34d20c1c285050e068c04d8d35051e2cea038c0430b3e0dd4038806706ee0dbc14d86a103061ff41668d5304de07ec349418383061f7c14d86a115aa226c37d8897017a0294453803b01b219ac4818a94914f060c3ef86fb112e029414d86a115aa226c02187ad07420eac1d78885087e2f1427784e91146052c22c8d148df70a6c6a786a183061f7c14d80430b3e01c40378067113e0f1c37d889b0d4232fc44b8157056e297456181fb031209bc18646fb83061bea350c0430b3e0dd4038806706ee0dbc2568cbf137e25ec0ab87fd129e0adc52e8e3b050e07ec455826f1336045c18641838536060c44f88a70d422212453c8a7158e225a453ca911136229c1e34a21863615241fa88af946e17ba453c3e300860efc1ba837706de12b44e3831b1066258c23587fd03f602b4579475585b62882327c14b00190ec669485aa8087193c021829d0fbd010e02188a707560ec42dd851f0a4a206445188850eaa193c2e68b948c9f193c43088af113e33ec3ef81838882060a67dc8a707620eac02185bb0a4a221428f88a3115e227c56a889b1c1e2062457c8a707620eac021864f10c216ec40c85bf04ce20cc0d6851f11461494442823f075a0ebc45787df007633ec44d8d25112e0c6c281873d0d4a070c0ed4cfb915e229c1d883ab008616ec2928819110a147c4518e0f0fbd22be45383b10756010c2dd851f114638344578525110a206449485d30866225c44d831b07c612b41988d8a8c9f229c1d883ab008616ec28f88a30a4a221440c864f113e2b5444d8e0f15121f7a327c819114e0ec41d580430b76147c45181c30a4a22142df823f1c1a22bc66c889b0ba610cc32787de99b312b41988e9698cb02b41454b95875a0ebc20d4b8d8586)) (q (ReplayFast.packedGroup 6 0x2c9c420820110b22d9440581610602265e12588268403155469784690bc209cc536829301560a9415382430c5e07a410080970c4a0c944cb4b278dba312c40546dd9ce602b47114667853a11a42f985e110b22d94405816108d217cc2f088590b8a17dc33386c912062bac04d8287057e1554420466788d217cc2f088590bee14f42ef88ad11021f2c36e8301108208fc15f86668dbb34bc23485f70a8e156436e82f893e7028443788cd053a27cc49488ba93e7209c14e89f305b60b64161880b108221640b0846b04961dac17b88d30d9e2ea439688d7154e27d44494a05835a3b1a4f9c29d1952202c0b08ca701361d144d582851082068c12583010d921b2c481869f1536299c44989f511a5199e50287448ccb070c74146578cae29c219ac6d90669198e2aa8dca8cbf158478c42c99dfa1b22049c2c90bfe024c57c89f28127380446440159daa15c4234874d0efa1cb406187790e0232042ed877312ba182c78e877f1212245478082f9015608a4049864d0b9233fc575801507e9071604d828282ab15341df81c481270a440498292818712c40aa40ab82d20bfc04084e081273c7404983f70b8a197c3058667045e1942049cf1d0126030c33286670cc61944055822f002a2c9a78ec3a9074e183a30ec54d04a618745c24f1b84ae15243514f198ab60dea78bcc310dd9337666e82849e2b14f454f4f138d4a04ca788c7891e1f1a345674f0d946629c26f7c4ad1bdd3c2e27a88689e131dcc2f94dc18162370272ec2af1cba0ad277cc9151d2a2c744e64eef833e1cba76dc91512ba0a4c58e8b169dab058476d4eb784ee0dfa626c24b0ed63134734c2c302ad39864d589a2868711ac0b08ddd0b8a0d0a6d4cdd71b52182a586c60f0c1a17946eb4ad3961a1cc232fc3e307ce030a20ec16105fe1074122862f0c9a197c56944d982ae13646254c9b8636326c73083f497732ee441e4e5d828203fa722c1b50eb1028605089929c63179c4e089530c19001604b80049c0f20f46b0c16b136527d629189f4995302b4653c29d050d2d96056829d1c612a8e6828290950312b45408aa31ac128160da8a0495a738ec18d86b70dc23bbc1a54aa384ae0914235816112be377439287270b8a178c2f2895d1d2a240c30783f506421bb2540c4ad12bd288e2f388dd9daa251a211c95d122a0ce421180b70ea91e2e19c8a810eab0a4c5b28a3888df01f427040a1887a028218bc4851545057e0e18ace818312b40af895d0e12245446e8a231472183c56980c1052208bc2378da881431d5418b8867100610cc45e881f11661eec43c889d0f16232c23b8f070e9a329c0ae814f0ee61dfc05480a1122a24247788e6904ea18923c5c44311660a74445881f0f7a1e2c4638ba91192245c41c89339356002248bc1ad170a24cc5cd478b853a110c4458433117a070c3c5893b1bc91e2e16182d910a220e45cd84d9922e270220ec25502ba0bfa18bc755062e204443187f50866110c432885d053a12b423587a310b6217c77c878b1c0e21b45ea8a230c1e1bf4383870110861c2435287290586395c51f84d902be0a1465483b5068a068c20e8da89c0f3be443683e3095a11ac3c58bd510860fdc04d8dc1853a2e3264dc6fd0e021ca4569c95d122a183474a8a390c1e13646f785e30bca0a441da8eea862f1d5418b881b0fde11ac0b084330886207440a84ad07c63be414e8ddd104a0d0e2f38b2b02ae026c5c643178eaa10cc221834315a60c5c6e088b0862f05842358f0710fe230c44884ad07c6257c5a28ddd0e4a1cc439385e30bca257448489030c1e0bfc18b83f495a73adc40488011df21fe21a1c44308662b4c0b08e0710ea22544588887095a312c36386c90d9e2454384895d13921cb446f8e5d1472057c26f8ef10686326a703c161019211ac62586c70d961b3c48a8e450d3e1cb4780895f095a0a744448c39154e23045d48133117d0c5e12b831719492b4e22184331d6e1e4c3fd87f710021fe425683e3168a201418d829d1752201c12b83bf138e2eb44b18c411c0e2b4a783c9350e992c9e593860a9e03007c01082968eab10f43aa445d85f2095422e49ed85b62b0a3aac103053a27b440f88670eaa232c056828719163bde12581b293db110c219829d13da206c40e88151df21d5441249ed888610cc14e89ed10c6219442e84ad195a3bdc4364cad853a1d524f6c44308661d540568f0713da22e475f8f010f1927b67838cad1e0e3be414382d713d93c1e45888c30bb611a414382d70be620dc781cf030efd3c16471880c9e0724245cd4f0192122e6c41a82d719d20a0a77fc13b05e13bf613985e70cc13ba622c8a128267247c48a81c314e23a544e688e704ea09dc0998587018619943338ee90c413bee2ff8af90bfa12242ad8c1e9df312b477bc4690f163afa4f6c9ed107d3bd6301886c9de720ac65eccbd05153bc61488293017e0dfa4f6c31b049606b44f682f89ddf00cc0e98cff05213bb618d882e9dd706fc3764e95922a257474a4ee98ca209540054c4d83860bfc365869f189a0a2a773c18d01d503a601280e8976f2edc41c4ee59186176c461881d19ce20da771c257179d26fe24289be9dc30afc41f4edf90763b760768b369cd330c473482fa9db724d45844ed985860a1222dc4a908b53b5e2bd873e9b5f36bc1a54ed387d6) (ReplayFast.packedGroup 6 0x182c30785c70bf2080225bc093103e1eec43c889d0c5e19342a6846f174231c40ec81a515020f9c35b86bb12061a3c1c38c6688df1a6c34e8915193e2a021e0c879113a0bfc36386cb122a257434f81e1006a00bc63b8b8b0782171c0ab860b0afe024a1e0c6cb0d3e1b1c4ae89150f7621e444e8c77150228e413a864d15c212e44e688bd1742231c4458cb108621d521b5c81f100620e475e88c91d8621e444e822502c6054c17c86c70d921b2c48a869f193e07640f08c77037e26e2124c0a7013e0344065837f052e263c0eb42258f7621e444e82ff0d8e1b24365891512ba2724336869f193e07640f08c07037e06ec01a899d1b8e31dc04f864d1472189425b84ff0a060e2437740038092000c02e81eb85b61e4c3fb87fb18820b0c0ab85e702ce0bec36386cf122a1b044ae872d184a182c22d8273128e270405c8a3b054e08bc0cc81eb01ea19dc33c867b0c4a19445e880a700f9017623580a502ce0892001c0490006059c02e80a508d60896625807d00f1083e40e881513d6208203cc6cf0e5a059c2f183f080bb059c03c805d0316092c05582ff0d961b3c336872d01ae02ec6be83f080bb059c00f825305fe1b1c36586cd0d9e2574336868f0e5a3c7406b845b0176030c02e8081015611644098a2c8187059c365866d01ae02ec367872d13e6116c363895d1e3a1b24481801f07e21164301853d186a092203cc0c3031635f403c41419e3a31dc54085c7184501e60b3824b05fe1b3c396845b0d961a7c33686c913921b1c4ae8909003e050401a816503ae13841e080b7017a070c1dd80790519062e4118efb0fdd05061c08167003e029c12582ff0d8e1b24365891512ba240c34f8f1d019a19346408a808187094c6be807b82ce0bfc367872d13e6116c365866d188e1b1c4ae8f1d0d3e245404080c309ba2a9c25284ad00f6204c40e88150cce36a421885c708460a440e4882080f7257478e8915019a37ac6d4887710e201ec43d40ab82ce2eac12a8a7680f710c4211407990f621dc4f58870800701246be800280b33c143f7400382ce01ec0ab85e71bba12a4001805900fa01e460e80aa80fb1b2c367866d0e5a11bc06e405982ce020402c820f006a095417f86c70d921b2c367890912ba2724336869f0e5a036c27083bb00fa0a32040c25b078a2ac2001c16700f6055c001893880fb20b44db887c8007179c6ee84b109520e9c36386c90d961b3c48a86c112ba240c336872d0c16311c1f880a5014e027c03e85e704e62704117864d044a000c1b586aa80fb179c6ee84a913e63204333407b82ce01f40a085e30316020403d85b6983b33b406e45e38962030c6ee8727089f240c571418b80fa062c0a0816712720fc6270845b0d8e1b24365895d120619b4178414182ce0e0400f814104aa096c107401f803e00740108e928703059c25880c30176377439285c711e905060c5809b02ce30e40a08c1d10190506053824504ae193417d86c70d9224544818c81044901f60b382ff0d8e1b2436586cf121224544ae8903139219b434f872d188e116c06184e102820f141dd807d01ba036c640820f051b027c0538f1d03ae06ec14686250dde178c30586830a560fc4282414189c2116c6238f1d05e2026c053814105163204157819d0e5e2a04066864c85e3311c78e80dd07f62b8c1c0830f089d050622d8f1d01360294053828b19020504326822513e636a2112ca81041f20344db88228283026c11282f11dfe050415a80cd101a083c3f740cd837e075c0668296950333fc63b444f868e199c22745f99a4e1bf226cc30f0a09113e1e486f70dea1b4c31c85e319210d0e1258b74831734c4398404d80762dd2024c0a1089e1fa43e887e5083a1f3c23581610f1e1f640c5809b09b20b64161827d1e021f4c0ab8ba906861b1c36485e70fce257433e860b1c7e042c2c0804d00922eba26cc46b00e21f8c5e08d7f0fb5107616d847c83171f943c787d90bda107416d82c31e02062c3e78157001a1b1c36781610bce1e042fc895d0e5a37743f1860b09c22f042b983b30fb616ec1e083b50a3e3b443f3441d8fca1f6423e87cf02c213643f38b7d0a3e10743688a810fc510763f281610f1e1f643ee87db088a2d5c64d84090d9212c420e44d988fa1f3c0b081c3189a1f4c2b18ccf09b13c0616c82f904961f4a774ce871c3b37ac6c5c4f50fcd113e05087e5089e11ac77487ce975b1f446f587170fcd236e6f587e6889f02843e8844f01421f9478c87db0fba1f643c7809b04ae236c3f184311bd61f9c780814685470a8c3e948db87c62eb438083f6889f02843f287d10f1e1f646c582db05b20b0c70e87cf0fa6055c36386c90d9e0584227854d0bce2574357872d11b62dc43334d8b9b160a2a78cc25716ae3c1e36482f89b17362c4fc87649b1737ac6c587e69e031e3c3ec87dd065e0ce43f18e57129e2eb270ec2d91c3a0be275dc56717f13a0e05c862a9ce70c6c42e46f9893a12245fc46678c16199c30645478a8e1be2711c80317c2381623b8f068b0b16143774ca7805e0372593c6d7064d2c361f283e701e927ce23383b909c109266eb8da9161a092426b85a88ccf12c46eb447d9c0a17fc75d85fc840317142f1847c8143366405088cd10de27cc46c88bb0cce1df439687790efe24243b986c1122a0a7445688810f96))) (q (q (ReplayFast.packedGroup 6 0x312436385db148204a429640ed81da26ca205c1c3114a1f0c2ed800309aa1fa420581571c622704529891508ee1b1c22d440b96ca102c403883d1e06252222dcc3105f604b475a440b857e0fc665d828482671b1c3658915123e3a5434f89cd14fa102c09943ef96ca20121e2c67101ad0f060b1803715fd0eee0ac8e04876b33141d5c92f12910e0665d883c86d7012c0d8803100322fb2101c31b0d86272410182a485e312442fd42e18a923962101cadf0406140a107c3e3041d0aa64f485550e7108a61298d48844f11cc5ad42258df6176210ac9e90aaa06b4717420f88ee32cc4a442018aa62d6a0e2c3e305c106960d181c4825f11842f940f59a821442067c80f05821fba061c0ad051102ae1618ee0803f03d440640158486151a001c015103e005417a860701421f94001801f1072092c05588cb05860b6c0ab880317c20bdc36386cb122a19b466a888b128e07f43b580b7019e22f2055c60705ea005405087e50006007c77b883880f7058c326401f85b20b5c71188ca8007000c0d6801e80bb3a0c379401f8006068c1458015003e232c41c860705ea000c05087e510f2227404d807b042a01744db8be1044a116446482ff0c061b2c366853d0cda1a3c0d781a700fb16942bf899c80f7026c00a801f119620e430382f507da000c0d180a10fca055c139807d1d7a1da44648ec31bd6231c0fb800d02960bfc36386cb122a19b44a38ad1151602dc03d88bc80fb09cc4018be1044a2a940fe891b0d8e1b2c45e88c7122a19b44a38cd5016e01ee4f5888a80bb005400f88cb107226dc4648ec31bd6231c10a809b002a181c17a80a10fca200c5f082ff0d921b2c481866d1676335445e888b196210c40a3401f802a1da417a8607014200543f28e230206176c41c8003034621e43dd889d02d6055c139804900b9000e30382f507da005400188cb1dee007a038c27300e1007e00a801f0ed101263b98049122a06ec4e0401f802a20e430382f507da000c465801f02ae02843f28e230206176c43c87bb113a064c0da8273009201763a685f108e6118402e80798d8e24543608071825e251a02ec53d05f208fc0d0821a809309cc2ed87730efe2454360895d1212251c3da8c6d14760a9c58b860b185a025c297844b0d55007e17a8607002a0fb400188cb1dee181c17a83ed002a02843f280031196396c71140178d6e19ac1d58296802b00540388017104a007c16d805d0fdd007e00b8071003e055c02e8015104a059c34b818a803f01c400b836b002a20940b3804903460a2c04d805d031601641298a7905fe02dc36580c30cda01f41e280dd08b200dc301820f0a7a15ec2d4401780e2059c00a801712721b2c367866d0e5a311c146845b003e055c02e81a4803f0b0c113401780f201c402481a30516026c6be8167003e01ec00b80dd061e2f743354079802a01c40b3887f0f8e0aa422d88a90092068c145809b0156005c2338200802f02ac0b3807b00f2037463786690cd624544ae890305e2005c1fd4071802a012417a860701421fac3e8822905ea181c05087d1002a01240d180710f9e0a2c3f5847d1dd21fa20fbc1190912010c48381f7044101c617a860701421f4400a87eb0092068c14583810fd2026c235816105ea181c0508c1100e21f6c3f1843117590e064db8bc883d726446de41a583d624e4363895d184a1b2c34f86c1122a179c43f880905e20b5c1398947107e0a9c05c81a5133d08a616c8bc8844f0b04113407b8156075403c8c6e802b176c65c80148093181c17a83ed009201ea113c05d101103d60da872e812710c42e940498c0e0bd41f68049012503361138229185501ee0018093104a0dac461807b019a23541f98deb15510336235880906d6230c0b3887f0f8e2094154845b178203341258255107e206407a8156819b2094448803b02ce2ab203dc87f0f8e209415481670702033446a825700f602041f882fe819b059c43f87c7055213841b588c308b622a45e080cd112209541da8201840224e21b5c4ad1cda25ec191c95114710aa60b387250e6224544ae89090c7631bc14682f081eb0aa402e846704e6179c45487c710fe059c191820118de091407a42a998da254c61240f593921b0c328897d0cf2312433080f507de28bc15442018d8e1b2c100866d05190c8e35b866b051a2e2a178c255048a0502146c0a7194d08064ae891518ee05042e3827704ea182c3128584819b0e040b384e108b60bfc36386c90d96242448a895d139219b434f8201014e03340a0803502ca0eec14642018d9619b436489030d8e25740b380ab05e1024e00180a1002a1faa024c5db1971000e02480030402024a124c0f3039612ec37386988403207c0ac82011072092c17b8159014a1b2c33686c912061b1c4ae89150f7621e444e8c511a0e29e45408c77017602f438c8c371471080640f80a502b20b641008225936e3b0a100c2ff0d9619b4545888b14f2089405e88c9178222f2049c00300920284049836a819f27ac4634093903e092c40187bb10f222742f683c10296058c0a982490126214400685e7173609cc22c8489093a1b1c364837b122a1b044ae89030a521ed45c582a70c1a0fec32a844b06461bca049c89d10f2207c12588030782058c0a982490bda024c25b81bf0afe08043c686bf0d4a0a5c06781d68403) (ReplayFast.packedGroup 6 0x195c29e82731cd217f2095c003009204ac15487d5083a1f3c6cf87d304961f6c3ee87d9063606b411387e716fa147c21787e307c609cc16482f702ba053c1af853d0a0e1ccc39e89150d623bc4025820a86bf17ec248848109ce29641bd42a9858617f42ff8af90ab612041bd4227849606b45eb8a66839f157c24087fc8397236c3f4412b8006012469f812a8367125450e412b80061fa43c787d90fba1f6c09583b70fa904ae16185fd0bfe2be4240837b122e157c3e940719c1e2342024c003009201c407683e3078e1fac454887f0f8e20940448891007602f418d8cdf014a027c053880900fa036c335863b1dfa3a34160815680fb054c0b1837f1a9a09140958e1f00f904ae1bf864d08de0772076c4d507623a4446140e3847e16f2066cba307aa10fc2928ae506be0d9c071832d165e336a038c049000601c469f80890006176c69f87d1102e204c3cb8815077603b40f3881d06760f8c05e81cf10420f2c4bd84b9025602f42ed81b313d2033412887730c5e245434a8ad1052e09d40e541cf8bb62534389870b129e2424496878705f20bec520874d162e182c71f807f0a56089a076c0030bb634fc3e8881507761fbc28f833d055203b42e681cf103a01640ab841b0842129405b8b1712a6251a0e7c3e3025739fc139846680e30124038812b0a3e000c2cf8b0103ce073a1e5c713129e1afc3c38b4b052d0ed62a985431949083e3158e28839f14241e58ef70676083c44188710f52222441783e3017a073c1da85430aa60f8c2ed832509f6116c363870912ba25ec30584b316a9116e05e8c2d05f630c40a98bc30c9a33fc2e5420f8a120c6c107845b07c602f40e7c2d70bb63a3448486bf05f20a5c0e781b90a061474599873288b70c6c669803b0bb622643db8877076a154c2a186ef0db60cdc1a586df0dd225744848f170c15083e18d8cd30076176c41b88310f3620b41da83e3017a083a1e5c3bb0bb620043fc87930ff61fdc1f180bd076a00ec18d85530a86334c66f86f3013e029c31581bb04ea0f1673e8296825701c40648003009204ac044c43f17460222095c0710256000c217833d17110db635f80b71399096e6d78a7c842b3b7c402412b8256223444188710f520db2095c12b07c6176c01d831b19a6383c3df88a110f602f41da820f99be154c2a1809f014e1bbc31281bb04ea069c0ee86a50d0504ae45f88990f6e21dc1b640fb82b202941e2894880e30124095851f0bb6000c2cf8d3f1602079c3ed87e30636083c18d82150fa61f3c3ee87d90f1e14242ed800309aa334c12d8a41192a154c30f86f501f61f5403886c70dbe0be422d82551c620f2c0e9834e81f70b5c284816b1d0e0a2c0d1850316aa03ea095c04900062c042ed800309aa14a414e87e70f1e1f643ee847d081204cc17c82fb18620954282894908b61a1c58b812b0f1a1afc4e6452980062b5469f847c8a0b1dcc789877e88fb176c00184d50fce1e3c3ec87dd0fb61f8c099831b06620be417d8c31041e3a5c12a812d0d0d01f60a98c7480bf0c6c5eb8d348093017c024882508fa235412b82f90d961a7c363895d0d82245443f87c718e201f428281570bce09cc63689c1128e0a9c30681bb0172188a282c07d0a09144612b82f90d961a7c63886e30d8e245401d831b069e16841e18a6518ed1416404876d1ad112de6a386c880fb1b34347825718061b2c34f8c710cda1b1c48a88a910fe1f1c0018159014a3354448843f00fa152c25b85c70bca0a4c14886ef017206ec31244b78d9619b4363895d122a22a443f87c70c1618342bf84a50846230c05e8ad109723a0203ec6cb0d3e31c4366868f0cda1b244e488a910fe314c03e447d80be1fac1e3cd3f00050ede13985e704ae0be436386c90d9a2454360895d13921a3c60189c10f6a251c15282a70c1618340dd8c290896025c1db854b0a9a18b21dbca9f0b5a06bc1e183b70af1017e024805f078d0ed62ed85f11b961a8c3b9877902a6058c12289150e6e19345408325035e1412170c159187a335212dc7730efe2574484845b162d01c613985db122a1b044ae87b5054e182c58b844b0dd9017e02480711e3614241dd88170f2e176c3c185f10ee61dfc48a86c112ba242430582f905f615fc129825b02a6017c34c805902ae270413982a50332072a112cea11a6901c60248f1b0fa2000c2ed829d044a1e0c351825301da0b843f740498816012403888211046205c40987970bb60a743e88a5b0f1a1e14484892d0769119e02c8156876b176c64282f910660bec2f98ddb04b6054c59f4071809201c4467887d114a1f0c14e87e906db176c00184d506da30c417d8c2d02a6195439183b508ce1dcc52085f308e625f4295860b0f121a344734467922a3a5476589cc876b11841f285f30ee624544e680cb15ad0db62ed86c70d9224544ae8e95125a273430585f3017a02ec2c0847308c20db2038c071009107ce111822103e609c2038c5db053a37ac3f383b510f6228412b85db05f21a8c36386c90a9e154448a86c1125a20ec2f9846108ce01c40ab44679dba2012024c0490817209446a8deb11a101262ed80491046208452d8785125a39044a487ef01db203416b801f0509012678d88cf08160eec40381c310fa22943e185db19ce20f407681571382294c13980490d6e245423984610d86)) (q (ReplayFast.packedGroup 6 0x2004704875a84b700ec188830f04b5188e1d483a71b7e2262307ce0f0c1e069c0d781590f6e3a3c0e18dcb05f61dfc2a985430d8e119448a86ef052209dc312460f82b200ec531891105f517e62568cc28b5303042fc85a90b3e000c3d9889510ea221c45c881b116600ec3078623035e069c107c1671baa330c6e580b90952083a311c8b3007622e443a88950f660ed60b385db08ba330c6e58aad0c1612a41da451b817a146a307c1670006221c2ed803b10ea22543d985091d1e383c0e1833d0dd21d243c688b11d26239c58b8e3f016e02e42c084a915b62f2c2d0834f04ea397a301c555195d17e630181a3018216a4001889510ea221c45c881b058a06b441a85f916fa22d47478e0f0f1a246445845f98bf2206a301c0c10b52000c44388b910360b1477b88350c0633a42fc460380762df445a8a631c1e1a6c45889151d2a27342528da68bf300ec162842f116202f470788b50a3e179433480d901b6026c0ac8e9b0ffd179605e89150a222d2414b45a9800622e42d4881a8bc705ac74445858a92161469a45d987320cac1cb821c84570664115862c8b6f38543ff45859bfa2902060c003018216122d0ce7d14e1072e2fb85ad08b20ecc2744133835a15344f38b9a81830a743f0829d0b6e1f942d087eb0fa21f743ec878f03961fa420e87cf0bb203045be81330fcd176620e8c4b0f9d072e14e85a10fd617642db87e50bc636943e8859f0396348420145e3853a1f4421484390fc61f6c256811502c2046c3e745d9853a16843f587d10eca09f470e87e90b9717fc24b84851c020dea060c6cf0e5a1b1c3ee87d90f1e10a421c87e301821f6a2dbc29d0b4225cc3f545a1853a1f442d087e51dee3b543e987cf1c121d922d0c437053a1f442d08f1b0fd202244c545a1853a1f4477b87d3086e1f743ec878f0eca09fc13e8f1b0fd202242d081331b15168617d82f9029608fc6858b6b065622bc1ff43478a9a06b436486cb0d9a272434f868f0a0207841a385ac8b0b16842c245a99e3622da2d0c60705ea2a24050458580061f843e885d30b421fac2c287e717521fa421b842908721f943f187db095a04540b089ed0f9d16162e984370b0a1f922d0c7dd0fb21e3c6a787e50ba610a43f18ebf08bb1e343c28909125a30c4697845c8b0b10a421c87e319b21f6a2bfc5db19cd15e601180210a1d081656f82050a05151e1398abf173514ee2a984fc8a5b05646628c7d060114ae29d81a109f114a671b84168a2324544ae8d0515a1141e6e3807a844b06b4112405f814a0c6c66a805f0cd6069c0d7890313922e1c1fc450588d605840e6401f803e0a0a273c5c7052512de4ae89150afe06fc551436b87c631e20b4c0a306d502060b4808088fb152470d436b863e0daa0fbc2dd03ed11be1cd8a0a871f122c1c7446785ba2c5222dc42f1d210b161628ba287330e64195441782b2029406b43c782c636d21dbc25314d239021d8c4730aa617ba1afc2851c8a1fc2163cad119a22532128c563199d09260ac80a51aba2a52121c159014a29e2101cd3f0fcd04ae29984f8819b10fc55e407b82a601ea033c57b0a92176c5068a4080b709cc024c3e31cfd000e06680c900b6000c024806701120aa440a8157142a1fbc0958b7d1042367c4068273014a05642f3831b06d6080c36486b705ee31b44e0894704a2090c0e380b90f2904ae02d80030092019c50a87ef019a03240448815085e207418d8159014a2f9460b40678006012402d806702ae179c41180cd09aa0fb4139812b154a1b1c48a86c112ba31b44e08ad114760a9c5e98c210c1a0664124412b819217b43f78697092a193a033c1b300ce0b0c2fe85ff15f212040ae40cd80b60f1c3e84067858e333c164855f0bfe120460f405b8092000c02d80cd019202241f6806702ae179c001843f157a0d04095835f05b20ec43e188cf04e6070c53886b70d76272433086350d1a32741f1831314fa23040d38c53065e108428181dd0a7a106c18a802d0c02139420b43b18bce095c77182f90f7e21ec36386cb0d9a09cc48a86c10d3e1a3c5158a3b054e27044a38c7118060664002412b80060b84467834b142a04aa1a5c1590ed50b862a68bff1735019e0d982c30bfe17f457c848102ba397405a8066819b000c02d843f07da0b84066808885c30124001805b05c2055c21f8abd07623b8c1a543b193261f9a1afc83d1dc620ea1a5c9930fd10b860d982c30bfe17f457c8481172a05762b685351cb904ae4038ee31009016e09580030092057417082a902ae0d2c1af8a290552016c0ab434b85b60b643fc882f00b7056412582f70d8e245413981fd14e2222402d888c85c3000c02482a902ae09cc18d82e10762285c1a589b70fe10d2e01d834a876300ec16d8c410697092c1138b75100a1a6c5be8915085e2b44400415d82ba0d2a1afca170ff10d2e44782570f5221c409580030092135417c86c70d921b2c36689150d82257433e869f0d1e31c41a581570bce09cc63689c1128e183456882a7037602e42258c2e8697095c3d488711106135416181b30bfe17f43fc84590a7a056405285ad021601dc1c28a811d9d0576095815d0091073e2ff81cf0bf90b262488c0082bb000c0ae82e1142a201a0aec31b0076095c17c8cc90d961b8c1a583110a2212da095c3c70255053e12581ad1726) (q (ReplayFast.packedGroup 6 0x1421f82f503fe25d416f4229818203240028089058208a42c48809076e201a114c2bf01820324002808902b208a40558aef107908a606080c9000a0224114866311a908a6002825306021b3434786c9125a272472088250a9a06b42c285ad0452140401683b30af60c541b488d08777001421f80c101920eec0ab80890c0a0b640018835157a22dc1298bcf116918161dd8157000a030406480890c0a000c45c87ff116e0b5c1db88348c0b179c0018aa5117222dc29ac6f10d910eee16185350776162616082bf0fe10eee29a80c101560afc1dd88348a6b030400188b90582198c0ac87fe86470e8456883231b45083e1618987171906ce29a82b4802722d46f588b6800b0014060820f002616240648003103610a40d9842914061fbc40a881f02ce208c1df8aa5126e1b2c36784a50dc61cb420d8aa7065e11646b583488c03094c6964589885e000c4aa881a822b000c40d4005800a004c06080c9022a118e21481b396fa1a2a08ac115000a083c06086a30076000c4598167036616141e0c9b7106906ce16c8585106904561078013000a10bc5be8ad50182118c0018d9f110e0aa445a88350076055c1258aae800b03040098005019204542148e6b0781045635186970076000c12b87b310ea22cc6378167077e16243668aad022a0ddc18c84fb0d1e12c42548a451bad0016009820f018206cc0ab842f15aa0014231c96f1a1a12341ff827d072e1802002c0030d4622dc3d9887504e6179c515825700760be436386cb0d9a0d1c48a86c10d3e1a3c4a38a3b054e31c40ca8c03000906ce0d982c31a7a17fc57c85fd00061204630855f02b907ae45e88031072092c0fe4013841e030434a81570ca2004c40a888908c6223c0f58cbf111507ae24681eb0c0a260a231c25703d6222c2318bd483d728540fe87f88027194433c801303d6207440f83cb82ce304a0f5c11b00762f843338d9f0e35004e33c8013103a208c40f84ad17aa059c0f540138cf2194401d80130796068c3258aad03c2059c34d8a991179192e12b8ec3197e23021e5c0b305b60a2a009c03b0bce2f843918aad05fe2bfc36386cb0d9e2574336869f0e5a3c7406e81df00260f2c38a8af5017a0f0c32588bd1002041c270472384ae3b0c4608781100d1c6e2c288368e2b208c4608807007602f40ac8b11128d19e633c86508deb200470788048ddb20743f786ab954a02f43638915128d194635186510d551b9e00188b28d57000c4588cbf11651a8e00188868d2f000c45b46518006206c458803b142a19443ff46958d2a0b0c2e586968d3312b40c1469785861a5450f8af90bfa17fc242815d0abe0c5a34ac0c90006206c45888871c1e02f401d88b50d2a11144598b7d02ce12b408a88b68d2b206c50a82a90ffe22dc0ac825715fd1a2e19e8b3c8d0f19e440f46838076161233cc43712a919de09f845688f72a2c146809f0c55112e2ed86b7122a1ae4361892d0d8e1e1c1538c9514821d345528b17089611ea03cc2730bb6372c17d855300f116160d6858487330e642034671911622f470788c68cab10dc0a344df817a245438484de8c5b3be42d4c1591b410f0638a8b3c84b70e8c1d2825a841f030406485a90782083c59e871b0679188e4ae891514450f061078825041e224406088c30b5200ec05e83c11196146c1d08dce878322444618e0f11a202f43e3887f115218b446a8257007635340df82f91baa0f0436386cb00f6245434f8c71150116161258aac89bf35d456843b58a360e840c181d3052d096e26f8d370699083e2d480c1041e0ed4214825b103e3b542c287ee84b7032459e8429058a096a1dac20f0b5203041da85e50bf3207c2fc881c8bcb10dc410862d04b71e0c6e5815904b50ed606085e5102a0ed4060460f817a26d21dac81f02ce0ed22f2c815076a05641f4c43704b50ed631187971026207405e83311b962cd46ea82fb0aa6150c0e381c9006200dc36387091a05096e4ba87ee841f16a412d820f111a220c43887a91e36223c316888b08ba3b5475f87f9111202cc214898a841f096c06085a9019200ec1078429167a0fa41da85e502ce330c58e8dd48bcb200c2c2c0b313150ed678d85db02b2372c76a82fb0aa6150c3dd8879113a0ed21f4c429058a0fa478d864e87d3176c0ac860f10fa22943e18dcb05f6154c2a183b58d8e1b24365895d1db624b434f860b04ea09dc2328ca50de631c4315420f8076176c19d86550ce20f2c1da81a3035a06bc0d3820f0a36200c6458944879721dc28d8878876b00ec2c28679076a147c2ed8677017a146c2f28dd507961eec363877302a6058c61885f1192a154c6478b5b07d2103a1dac8c910fa22943e183b48cf31efc450887b076a231a338c655007610dc33c862d1e3600ec40386710166123c0a58ef7080232341cc81248cf322fc40280b3091e02f42008ef71baa0e6441d814b05ae049232ac03b02b2183c33886550c5a1a0c33c81af034e1944107c8990f6e083c45e468390ee33cc43c46798c1e194433bc8990f6e0ed445e46719182199e05e8dd48cab22fc328c0bd19e1193e4ba88068c5b10dc5be460f8a921a2c662425b8182176c2d480c90a120cf459e825b10e21ea444480bd139a1adc48a86b9125a1b1c3c385f1192a08066168c3104022c5a12dc0c10c46096c3078e0f1dca) (ReplayFast.packedGroup 6 0x3e615782b11d4a346c07c84cf03d90d462b0849d0bf50c8e30b85ff16c60bc657c85fd0a620dea11cc5390472166216fc56105e10426235810884630e9c118428f952a35b40e24279822a23ea138c6ff1675097e67081ad1cee1cf2118c3a51b662262114c6f50ff108261588619040311544c641ed83da186a0f4c47303d107ce30b82af03db068458d40118412081c008804e81f702f407d41eb8aaa097a0f4c5590bed03ee07d85c51abd050608a8c9512fa11cc2a985f6826724b408a89030be617dc5948c810bba0e24313412f88e637b208ac5df025d037613c81e91475019e03385031bb213f2060c14b151501e627b837a80cf11846494013909e0b04400400f817a12b41914005800a030406480dd002604cc5e08b3d065e0ce4007881f02ce208c41088130f2e205c5e38ed70e861b1c3a98787078e36b46d583b90a9628c2007c0c101ba003c0098005087204cc5018be11782032459e8339022a0cbc03c806704ae050463781570c461b1a033c067119d050617a825718de1b1c36586cd0d9e24544ae8ed70d3e1a3c43d87bf18e212dc0a08075006a309c5228585155a011c29e883b034607ca08ac1151191074e0cf8b3682670014009843901ba01e406081eb02662df40f681d3040223020e9c4ad017a074a100c2570d32095c63786cd0d1e1b2c34f86c7096e257448a86cf0f6e21dc12b816705ea31c40a08075006a309c5228585155a011c29e883703460884111823104e107b606080dd03d60ef409941eb86a2207a0c1c14f107104ce00980051bc600140098439001e280c06080dd17c204cc0c188c1119e02f41d089cc8307095c6f58c6f114222fc43d87bf051d04ce45e87bb10f222744648ec3051e0bfa08acdeb118d004e06e800502662f0421880c1022a000c00988b31d32095c63786c7122a25743c541338182003c08a80dd00f21b9c00188b1095a060c12b824b07821a5a06ec00f00f2001406080c9087e022455e8d3d00260452007c0c1001e209400281eb0862032406e88cb000624e445c86c7167a3be419c88d081bb003c00281eb08b6293c205408386f613dc00440679d2e29f4252874906da107a007c00503d60304064843100ce003c59e833901ba020c40f8ed50fdd037600281eb0862019c06080c9001e2cf419c80b305be35e2041c0c117c2020c0f68804810703045f082fb1daa1b1c77c88c6801f030400281eb0862019c2ed8003103622543d988751166059c17d8cc30d8e1b2436586cd094a12c448a895d125a19b4211860b116a161c2c089cd14e202e413a8a3313720e3423684d701ba18945d7800f04aa020a033c00503d60304064813300ce0ce432a406781820324002808903d604cc21880671e36233c316864e83db3be46d041eb800a07ac6ad81ec83a70e8414b829303a6171c28d41ed83da08020e9c1d30305080606082010452232a100c0c10bf203041da80bd0c1e1eec43c88c7139a1adc48a86b9125a1b1c3c38c95040229021dac0050682030444c88770f6e22f445f845d02ce330c49c8e631b961b1c2c08553123e345c53e41ed83da142406081eb076a179441243b5818203240028089076a22a443f87c71186235412b82f9051f1b1c36586cd122a257428884b70d3e1a3c568857718e209d451c82770c4a12cc25c862f0dde152c14743b58a1203040648005011210e478d88c110fa193c05e815905f6372c36386c90aa6150c48a8511125a0a5c2328eea83db03040648005011207ac1f6840b03da019e4108067104507b626a80c103da3c6c0ab88c110fa2294139844b15a107b62ed8f1b1182233c67381c3017a20f414b8d61122a16a440341eb818207b42ed80031162206c05e81330dce12b41da41338182001406480890d2e000c78d881a80f300140f5843100f2030416181570bce04cc49c86c7122a257446e40138006004a099c13300f20b0c0ab800503d61b4429285231d82231a1a8c60f103907ae002835100f204cc06082c305b20b6c0ab81eb07961bb441b85471ab622fa0f5c1eb103d0eb6129882286a304cc37380c100f20b0c0ab83cb000622c2114c60f118501e60608005026608a421c80791196209449c86c7122a257430788c31df21e2c4684079826608a41f68079018200140998229087203240498b3d04fa0ce41a882df88b20b7c2ed893085bf176c40f88c71df23c2203cc0c10bf20b7c0b383ad02ae0f2c6618ed5113221dc2548078875b0b0415f85db0c063b543f842df818222f443c889d017a3bdc41c82bf02ae09cc22589468453030409981ed0bb6000c459881b0c0620d476a82d70ffd07b600188b882670eec00281ed1ab6123421f80c10192285416182d90112055c09988cf1046201c1a5883c826708a441d88211ad604ca114cee318fa2f3a0f6c3bb01820324002808907da08a40ab85e705be0eb446a887d114a323455286c9125a32542f8874d08ca154c22c86f30c3e1bbc35686d503da10fc5e283b784fa100a0f6c82301822a94365866d0d922724363895d0d8205643e1887d0bce00141a088cf1c7e341c1938503034e07b463443ad85be08a40ab85e7018200141f68341076e20fc16b8809154a1b1c4ae8bd3104a095c30681fd094a0eb21dbc5e7076e18141bac25706e918163f782d710190ede2f380c106d314d455242df8452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202443f88a90f8e0344465816701da005c46a825707e60bec44886c70d921b2c48a8709123e2724336869f051a03e446885230252230c2188339084202dc14b8aff03a20d92094c0bd15a2237c14b81651d6d03e612b8005038629c44e688e7155609dc13a80bb0aea15f401a874e802f03b4008880901a2232c0b3887f11521f1c07c885704e604a45e088c3017a2ba46358ad104aa091400b84a7095e1af436189c914f6036c54e81d5013e17a419085028253215c465816707da03240eb8891007609cc43f88a90f8e23440e18a711d262abc35d86bd017602e412a82450c6a29ec3268a63051a069c31040f981da004440480d11196059c3e482c102522f0446180f905d607a442288ab065e08fc0f6c4df1b6d07a646180bd02ce234458289cc82530044076880901a2232c0b383ed0192224409481d796fa078c22241298076202446881c31556092c6b440ed80222092068c87f11521f1c412807111aa095c076885704e604a446180bd15d231ac568814b094a1adc35d86bd120618d453d81d7112227c421f8abd06ba234422c8aaf01a22cea0ebc257007635340ca80d9037e141a094c82503ce130c576832f0846393c46840ed80e2235441283ed05820f0446180ed13e2148c4688d011ad103b605e83e3104a095c43f88a90f8e224401d831b19be026c04f80a7051601f40d18d3a80e3209406480ed058a022442280711121016639e8500805b370c364401180b20044204802d0fee1e4c3fd80bd071a200c065880718c61b1c36486cb122a24b43368ad1052e376c097811504ee09d40df86ef0da6189403d828c819703241628089108a08a2016c01100b2032c016838d058e1ef44648157077a212a016c40907da03241c682c70f7a055c160802d16fa147c2c988451bd211141aa86150c2e1704267889b113e021c2288eb0805b0b043de80bd081219c419f88c70a4a070c4e686b70d761af448a89030c6a29ec37286c712f6129430c889b07b2396c12582f7005a036447e81d6805b0f8c01680d1127e0d8a065c01100b204a4163815703d2033428482c702ae07b4447887111061ea463180cb0d8e00bc01a891509be2a0419a41ed8076032e05e84091baa054c0b181ed0d8e1b2c48a870909be19b4568829704620c4406c8277019507b66318b9b1c0d07a605e81e9139a1adc48a89c90d8e318c6708e0683d308541de88ce825303241628089108a04a2099c4a51d7236ca094c389017a04a43d5888d139a1af437283a082530b0405e8e0f007608543e0887b114207fc12581f305d6226c430807503da1294635897b04ee1c4c484863b0d7e0bdc06c829702a6032e053837e802301641f680110ff620040f48aed058a201c1e0825702ae004e2a48a6c8023016400880cb00260f1c43c889d11923b0c09482f90a121b24365892d0dc6376c09781150dde1b6c19b8b83149e222a094c879113a1eec4648ec3118e0be40e186c70d921b2c48a892d0d3e29c46ed812f022a002c13b827511f5032e44c81331179004e5e0801302ae178465c888b03c6178465c82730f76227443c88c714a6032c538846108e6095412286b7122a1b0c3638129189217a2065c1c30076077c6a6869b0d3a1a7c05c8915123e240c3658a7111ce0bdc2e4827502c6032c1fb83f9070e118418e8ae10b0623ea009c1e305822f0400941e396fa147c2c98e4d0475004e1e38879113a1eec44588c706363a3c74687070e7a1dfc2e283e7193a0ec4033401180b2078c20c88c104ae0be436386c9122a1abc496812f022a326443b88991bb6187c32287b90f6e055c0098d3903e620dc44d855100ea17c400885c705220ab4149441980b20fb41e0841902ad108e5388d0f14f910662f0837515da079c261842f1c9e149c46783570d12294a0f1c0c9058a02245768845111222fc01d81c3083217841398aaf14e208fc12586b70d7620dc36189c90c6a0b5c1528a6303c6068c5ac821a8833055c69c88370817092c12f43cb95a62a9a02cc0590fdd07a6099880280b301640f4438982ae0b1e2f0805a80b30b1c02c81570f2e204c40b882304e618f41c44059858e208c02c83bd84a6154417c86c70d9224544968bfb15a10b1e064838d103e0b1404483bd108a2054067882104e60b1a1dec0bd01920b140448845102a20844a687130e16242431d86bf12062724568829704ee09cc13a81c902ae0ef40f981ff00b10ef60648089102a1e6440b879710260f8c175889b10c201d41ed81ed0c260ef40a9807b0f2a371c5a343bd85ee035c11f809b0b7e2d7c14543bb877620720f4c3bd103a07a440f83c782ce0bec367872d187204ca0f4c3ed10260f040f38aed02ae178441185350bc209cc40b879707121b04153832f098610bc17d82f9186620cc0a581e900f6291c27787790cea11641d983570dc62c3456b881501a20d321e0ca2703ce10bc2618aed05da0bac30a802b0a2e10621dec81d102e04cc1ddcb2d103d0ee63bc873719c10ed649a85f08203021c08043a192f6129430c82eb113621840f6c927090607b21c6c16719720bec2e38ae687131b1c3b9836d85f230cc0f44133800a04ca156c0bb139d07b630a859106f6124c62f413382ce11a465c82fb0b8e177c36386c90d9e2454099872d05261c7439a80bb097907a60978115055900560f481150029) (ReplayFast.packedGroup 6 0xd141e441238022048c509849b1035048e091880d104a00440b382fb0d8e1b2448a892d103602cc2aa85f70be211642e38d7915a22072091c0111036298440f411f8246021408f41cf8b6613a20e0c5130a4d06561558b4f039d04be62e86290ab620f2094c4cf03d103ee0d1861c81f3343c47340ed8992107a066cd8511cd01f618d8cde80f72d5c393404d814a11ac0a74011800a004403d88cd009a235c41383f31126059c17d86cb0cda0a3434f86c7123e1c2448a8881115a1f2c06480f90252234c46284310e2d01ee0088005104e0014008804d11ae01ec44980cd11a63404420807d11b20b642fe85ff0592157c24084a280fb004400288d7110222b43e58c630a9203ec364808118a613f464e892d01720c846ed827880f7004400288d704ae220445687cb007607044058a1511b2318c36486cb125a19b434f812f1bb604540ef81950da61bcc0df807b08f501360028011110222b403e88cd02ce03b446c8d9f104e210412582f70d8e1b2c48a87090cda1a7c1468129118a2f04026889280fb00140088881115a1f2c5808893104e00ec12188c507c602f418d824919be202c04f80a700fa161406d88410c760b5c7464243800a2c04449803b058a22043e688ad085e2df4469831b1d1e070c11386e90e7a1d24420834f15be239c1d9853d0ae616fc11f82611a9a13146d3420580e6226c4784183925e17da07dc73d0e6e24243bc836c81031b1c3648915125a0a4c2e3867280bf17f40d18f148023017c0c18011014a056407d831d048609c42358159066a22644608081103903ee02f818301f60044052815907da0bd40648b7d0b261114422832f06aa2d0c11f82f70d8e1b2410289df055227bc6f486150466133c17784511ce10aa626f88c2840b137c45e418381f600441028183149e11ac0ac82a9111e2054441808181020bec36386c90d962454481866d17b20a346ce42a988d605641e58beb1045081607d805f0022060c52783368307078c07dc01102b2029402f80fb03060c741f6824308d60814138c159118630f46a14243917a0cd4465418381f6017c008815907da060c46382a908d6081672a84a50409060e07d805f002205641f682431caa12942648271103e0ab40c1424382b2029418e8365115221fc46588d504ae070c235808118de090c555891b0d8e00bc13a891f1a890cde445881f03822322138c46b040b25ac17d418390720b642fe8af91955053e1388d4281f7017c0c1801101f6053c19a88be829f00446cf8335103a053c41b40fb8552029407d80ed1186209405e8d430d6a273207dc8cb01f622f20c1cbc100be004419b8d9f0306223440a814f105d060e0c1882117d6231a0c1c183014a05645f58a9b0636203438387031212242c10282f68307060c40f433780be2f0400880a502b20aa419b8387063a2fac4124387814a21e444e88cb103e11dc18d8e8f0e0e0fea19bc88b01da2242154c8c701da23420eac66b120601c60528e1880bf07540388011055203345a7805f066b029405e8417070e19ac19b815680bf1edc44c88771182222402f881c85530754038801102b20bd40e782a90f6e21dc46088bf103a095c17b86c70d96245448f869f01f10aa61f180a502b202f41c38bdf02ae129416186150c32355c2fe41cf898610bc57681e7144e185419e823d17ce0d5c2fe84ef0586073a0eac07100220bd40e881d5160213541548157066a0e1e13980bd0a510cd61c383ba80e30044052815900e20d941c4805311aa27c412b833511210e260088159014a0c721b2c31d104901c626a81d1058a2c04576807108ee0d9407d80a5117e222466a86690cd624544818add14e10e1e45f888904e6335435a8a7086cb03ec1dd431d88ee0bec18e844f0d910d763648c4a86b328441b1433f884a0d6419e433792060b0c6c34017802e17ea0eaca270986185411e89950556073c17781d5028a3aa2155c2df0986328c513837b0902115c15585fe866b0bdc53a8cd4863b0eac17d42f1844a17f213bc02b15d9032e2c88ca31c92185a00bca270986005c09d8615047a0bba00bca27098631fc47f861509da16c41c983de8023032c00b880317c21e4c3fb801104ee0bec36386cb0d9e2454384891f0cda1a7c39682f1058631043f9825315d220043f783f301f21fe4527880485e3167c4018be10ff61fdc1f685ff15f2116424f8aa708a21fe472a8a4f0fde2004146812884ef201c5f0801107da1fbc13b82c318821fcc125876b15d220140f1880084ef201c3f785ff15f226dc24f87f108a2053c30a8593100908a61bd855b11910896299837a802f032c00b41cf82760bba00bc011083a0b6c50985fd15f21164244853d002e08940e78257045232ac0b38c6f0d9a1b3c347872d0b4a15cc62c422984ae07fc2b685310c2e18540a484a5099e09dc5278229055b053c4634277911608a60b3896b18dd073e22c881f183e11bc0b38531039e2752112cc5d1acd005e112822907e6005c65542298a7a207c300846e844b23244118c5d02ce00ec2c2883c83e70bec0e7c6cf0e5a3162065c011142a073c06588070fde005c68087f9019a20120e7cc410fe22be40e740cb942a1fbc1628aed019507a6178861483af132c30c41d587aa130c21641d1858a2112076c38d078d034629285d0802f153411240118022)) (q (ReplayFast.packedGroup 6 0xe1437e89150e1225ec47284ad10de20444e6832f108a21a21c2c3e317b22bac59d886d08b238ca1a2c9af152907a631b859d0bfd022604488651022268c03b87d71c1e3c2a044c0770fae02244338341013621ac408846310c62fac1a287f504fa0b5c16d85d103d221b21a2c81100ee1f5c04488670136268c1a28a9308b211a42ff886c868b064c01d885f10b63c2c0e186fd0e0e1c0c48f863b0d4a242c4738bab01b2077c64e8bba811301dc43582c501122194217814681130224431809b067d02264358437058a2cf40448864867f01dc3eb831b07c602f466f803b102107a641584690a4a0a4c42e85551a3d075603b87d710d620445f5885d03aa2f0443241d583aa0cda000c0010fe9050616087f48263056c66b408990221f5c0448b7d10ba383c4344115908604260d18b03052503de2a48e5080ef01dc6cc886280ef01dc06ac443132501de42e80d51a7e217418d829d10ce03dc4368469021221a44c9843310ca0f8c1fa87010ef201dc2a4810b975221aa084c29d02122a3c432410988d20c6c3d1885f10b60f8c19883f50dfa1c0c3808709123e1a143bc81c5159e28f425781c9028103de42e886706360a745c688430ba610cc43283e304e6398407b83f5068a0cfc37e40f788b211ac55b40d5853a026c05687f5134634fc4338a9b08d61bf43818701123e1a14485877901aa21b44d5882b06361e8c42d85d3086621941f1834510d2379456f8331051e15142ab850b147a08bc6f340d5853a01dc2a4855510d620ac2e88993036a266428f843310d2057c43240978e9a1524565407780ee34fc43340778be217dc2f0847110862d943fa40518bba150c2f7400182b611dc052885f10b60eb4385866b0e4e138448083b10e0e1c0433f87790212042c4f18b09022a17dc2f9813100ee0e142e285dd0de61b4c324867b0dee1c6407b84bd0002025c02880d5082215440f443b1814a11dc1fd83ad00e2056c3938901094a19ac0528c0510ca107c2188e72875b240c4968b7287570a741428ca91cba0de448943a1855e08e430b41cb82ce072a05cc6c70d96245448f869f139a0a4447088e7017602e413a85750e9d0e361ec85c08713383c458438793ca1f3a1b6c2cf0d250d960b08300868b20ac5d4886b05260c6c6b88b84867f24544348a7110210cde0528d42866b001445d80110fd90c8e21e84290fae0c767078864863310a419d42dd86e20de42b642c98e6e1132120c42907fd07960ad84710aaa17842fa877f0cfe1ac45b8890f03ca090410342ad86e20de42b742ab93a62a52154c24f0d8901ee0b0846b00f62a9a074c02701d10a4e41581ad102109e612582718aaa29b2115c24b0759071e1d48eab0b1505a621384c3083e39ac5268169144e185447f8145047a01ca0b4c4c3144e185417585370a321662082c011020a00dc40d82d915f217f42ff855f01db121460f40d785ba119c51b85fc806f03b440e803702ae035c1398ad1122a1b1c49c881f07d200dc0ab80ed0d562072076c0d70852209401b81570bc2032469188230ce61dfc4848aa505f61fbc0b38975103d031607984710bee0a442a78541045500de41280d7020a031440e80bd11c61fbc0ac80ed103e00dc21c8a1902d100de40e8825102a0cec138881502b202f43cb8813020a07fc2cf8845006d03b641280c9020a238c3f78159017a03b4044816881db209408288e30fde056405e881501da05a63c1824281db035c21b8159017a1e5c409810503fe167c5be803790420cc459a81690392071c01b40c58f32032421488e3057e00240fa8a351cba0bb406280ec84e3208c3c1877484bb34cc36f42498d961b8c1a6420f899219dc07641959a8619b43658c4a81af004440d403782b202f426f86690d8e035c06d82f7013a00dc359825c82d30c7c0188bb0826b09c4585412388e2060a082c1230022206c3f7880d02b205a44128195103a041412982ad02530b0c69e85ff064612141768128820b207405e81590022206c4118de3102a0cec42288210662137c33486c70e4a035c06d809b0146027401b8249086e207c1078b350392071c17b8795047e12bc6df84130ae61c4c2e081350766041426d420f8022206c21b881f02b2378c40a80bd0662137c33480d701b600dc04e80a30b9a2cd410781c9038e055c3ca8c6d01de12bc32c86bc8493208c6f18815103a36943438b3509aa07240e38795024e12bc2678d851b7d06560ac801110361e5c40982f5019210a469185cf1046094c0ca881f13aa1b2436686cf13921a3c39681cb0df620842a6829305560aa20e5c3bf16a2364a0cac48d032a005a0b4c1230fde20340ac8011103605a412985510a5a1b24366892d0d1e17dc238881f086e072c2618279103905a60ac86070022206c06488231bc62054691881d067602f442288210662137c33486c70e661dcc06b80db006e05a421b8c4b103d05a604e809b0022206c4118de3102a02f40ac879710262cd42aa81c9038e05a427e8315063218ac312879508021d4422c82490bea177425a42ad95d2055a155c09b1b8a1012154c9d50d9619b40ac80d6852702dc05d833f12fe129422f84dc851b15243ba41838aa2060c4ea4279817a090a138c77f1212312a124c331082636fc389858b026a177408285f484870bec36386c9122a24b427385f083d3) (ReplayFast.packedGroup 6 0xb3440288c708e22dec2218ac7082a22320b2c7e703a60b3c46882b710a617840b288cf059620ec2a88203059a201421681e5118d10b610181d3059620ec16788d102ca233c2a882b710a6178416688050eea223456c88b5083310e45bd420382ca233c0e982cf11a20b3440282b710a622fc66683371312024c3f388b5198222320b2c419118e0594101442588ee3a9a20cc1650fce074c15b8853059e23442f082cb10760b344028471064622342e9843d082b3a9c45a4337951e22fa0b2c1d3056e214c16788d10bc20b2c41d82cd100a05944638ccd0aaa079656c841882cb2084450887b0f7e0cdc45a8989117e02f4238815b0bc209cc2aa81ad0bea1dcc3bf8915033618ec14a8c6d03ca05946838414866f208419b8beb17822232155c2ab170910666a788b4836710e42e941799cca399a088cb8d1db20b8c08881b302f1105e4c985d10886149a19bc4d5117e2fd437f833684c7098c1824415813a0dfa208c0ef054d066e0dd819a87f711ac56441e5835a07920e9c1d305090fe61dc81da863b0b5c18e43f3816602b445a80110fcd0fa646882db07d231943f343e991a20b6c4348011128a22d21eecbbd166d0f1e245847f01050f165808821087e2dec46787e710d2004445a810b11a20ec66e186c918c50e2e08287e6863b1f0449242c58bc2272448184fb1892019a0f3c4551581076e2388dde83730c34182818110e505162f382a7147603bc0788b9c824f0b14022cac7053e0c8c443881b071622ec5d488b5008a264c69f8433116622c409381dd1171049e14f8323110e2ea445a843311620b3c182830d0bfe05cc0c080e1063a2694141823d034616fc0e1853d03a10116133883510360e2c45d8045059e15fc45c404584d6098c4d28173024e01a41338835047e206c1c588bb053e0c8c443830710e6051442680450bce070c0d687b310ea22542208433116622c40f384ad0662057c4a081b90cba1d243a380bf0b0e1a9434881db144a24321c5c29f0646221c5bd85d10866147c45888b502be1d044e483b1071609ac13185b5134a0ba430b43b182e6060471389a487170c3467182cf106a338445c433f8662108a191c525134d0c761c883dc85bf388475f42c5958e22da149cce10aaa27720f3cf0f0d75077675f81c31e210746567892109fd06e660d861081bf037c689410b8216123447c843507fe0ca4112411587fe0ca403c410b891a0de41b8810b11f217fc16c856c821710d447c82df0ab60dec6d28435091a0f5427484c111f2158c42084bf118a17fc278814b01620b3c16187ed10de21644cb8ae88213155c105838b0a01032e12c81de8113179c305407f83860f1202dc86b102201dc3eb811510ba016c431846310ca20447078b3880b701dc3eb8811022a217401d886b00b6219c19181b90526147c1c2886880b7042c40880770fae045442e803b011221ac162805b10d2032c0e18e0f0b9a21941c281a302120a4c74d88430fea09cc0528b6d1add016e435881100ee1f5c08a885d063600ec044885f10b6147c0e884f303ce21bc43283e3017a0cfc05280a7013e1fd41d8886d00b6210c08482c10a063a34399863b0d4a1c2406d81dd03c228fc096807f06fd016e2ed805a82170f1c2e9885d021621a440880770fae0c744c4842f10c6219c1de832305250c7642e80770fae042c434831d10210f2e25780ef0826253c32d43c9959e2c3c0ee43c7821621a4408886b0a4a032a1e0c55f1d7508d620a833a822b21ac29285cf019610c421c843f10d221944318867046a0454389892d0c761afc19b83c110da11a42b8886f108a0d54290853d1b9a2b421e0c4f307610c8e19181b906460224435851f10d22fac3fa8af1077b00ec1c2cbf314c50c8e435885d0a4a045448185cf086221941f18bd90fea022416b8cbc837301dc3eb811501122fac3fa8c0d03463a6c1494115819621a42e7886b0d6e1c2c335869d0dc21e14191886f046a2194218885d00762acc06588690b9e022443581150ae6163c1d8886d0bb6182a08ac43110ba0e1428e81b9138204540ee4385865e2dba191c0cb10d21c2c2e7886b0b26211419788491c9a219211ac0bd164a25ec19784ad047621ba065c5cf011201dc3eb81c3019608d442e803b0646383c4318865085e219c1c285c904e6210c1de866b0d3a2acc0ee87f50346250a1dec90317b21fd41d882c110da0a2c2348ecc870b0e1435b8a70870b173c03b87d7046a21747078865085e219c191886301960e145f583b18fea311437c85fe870b24b4481886710c621b423485f308d223aa11ac0cb038601dc3eb85cf10d610e421f843110c6219c43280bd009a1fd411a886d0ae221bc14b86bd0d7e1b944bd84a50c2a1d241c242358df2284a0eac3cf0469032e03b87d70b9e21ac065855b0bfa17ec16d81d510ba0c8c7078bf71c69075621c843f1c69032e03b87d70b9e21b41d880cb0b9e21ac2178bc10852219c42e886308d207543fa82d7058220ac42183bb8bc23a9a1d8c0770fae0224435828b0346032c2178bc10852219c42e886308d200ec5318b570d39032e1bc886b10ca383c42e8439087e218c4338571019621ba1c2c5730b26239c43442059136081430c814305610226435808910ba14942e7808910ba10c443284430fae21ac05e843910c60f8c21f88670136))) (q (q (ReplayFast.packedGroup 6 0x1f3400287a5158e1e641e38014850302543e6800505021e9207fc0950f9a00143d280ff05f90a0614d8ba881ff02543e680050a1207543d580ff0f4a0a6c3cc81c306e201a401580271bca1ee456a8e0c83ab0dcc29281d481ff026c3e680050f4a0a6c3cc800701fe1d94052875915e6068c1de40ff8f9a00143d287990386001c012802713ae03a43b484330f720cc43878e56812b0df41b8806900561e9c3d7801b000e0c743b48799108a00540e183c5012a1eac1ee8ac70ec608945bd88f70eb203fc21987c908ee0a043dc89a107c637940af870d1d8e02a4162874087bb001c18e8769078a02543d587990056211400a87651c1e1ee46918763000e2fac1de8759034606b416689ad04ce29fa04ac7990056211400a81c3000e149404a8de3079e0d9c3b287630b8610c411f82670f721e74026825f0eb20d443e443c5800e268c1e287ab1bc60f3c1b38763088600443b243c5878a00ac42280150f32001c4d183dd0ec6004414e879087bb0a741e3c02b000e1d9459e8e0f0f710f1600389a30056211400a8799063a01ac03480610ba214943d583c50eca383c00887b91a4626921e2c007038601ac0348061004a009c4948763132610cc3dc8de501360cfc0728273031a276c58f431d84ee1ee418e8b7d002a0f441b387ab07561e621b3c02b004a14941b343ab9c1e0e2e69f8790863b09dc3dc8007088210fc3b287ab063a005419bce0f0f310c76015884485fb0a6c5d487c085030adc4e1427f8902124438f42638b5e18520dfc485037d08960bb8025004e02b414c80e4842b121c24c871e83cb00441fb8aeb0f4a11640f242038076298a0f2c99b0f91073e7448758839715242d141bf892e1c7a0ddc257033f072c6948c6e832b1cec27f418385a639d20bdc46913c105a66fd8ddb148217dc23686d30b19059612b836482c70c34183826510e5054e5858965154d04a615e85fe82470aec062817b02de21cc13140c5860e0c341358872812b0a7c191408385aa17f200bc42b0805005600b816510d21f0404188b500221f9c14e8d3f16ca231c402846b02c2048c4688015050e0afc41d80c5104100560b28869010622d400887e71a7e231c3e080170246234414e8b65100a228443d87bf0136025414282bf107600540b28869010622d400887e7053a0cda00ac16108d60f8c5758b2b075a1c0425786c90ef2005417e409585020252091c29d05863b6404ac8e90755020e0b28869000a234c00b808302522344091801702ca21a400288d30f8214ac04a8153100a11c44638d4f086e358c201800904fa13dc72e82af14aa130417581cf0b31054e00b87c116ce279204ac01702ca21a4002852b02a602544638d3f1a9e10dc4ba840307fe0f1413e832b06e2397204ac1530aaa17dc3bf8909002e05944348c4b127202520a9c83b002e0afc1ee829d0fce0594434816302a6056410a4163802e0afc1ee829d1042020c45f86c70d9224544968a331c25054e00b82bf07ba0a743f3816510d214ac410893918c60bdc46388cf047e10dc6f1840307fe09fc2ec41238f82048c1e388c68247234422c801702ca21a404188bf0f8200240cf89e5100a0584091809b016206543f3412382ca21a400288d3002e0a24581829d10760e2c062c555049625b204ac3ef0fcd020e04a808311a1025600b82c30bfe2be42fe84850449020e0b28869002e001446980830fce025446381670716348c46782570a9203141f9880508e225b2062c0170106348c4678549085237ca041c29d016234fc5b28dc1051235e44bc8912802f080c6cc885302ca21a4101800511a609cc3e087e70716005c4638437012a22fc56880bd0d7a245453d86c718c6233c6f1888d0076036c06c814b013634241c78082812b348c0b44017812a20ec0b288690fce0014469838b10a6005c46885e1040609cc450887b12721b1c36489150d8224b470982a5054e22fc69188cf02460314402412383ca080a04ac16510d21f9c00288d30716214c00b88d10406092c04a88c702ce2ba445f8d23119e048c0c1880508b20fcc6bc409582ca21a400288d30716092c3f38853002e23442f0820304e6228443d87bf078a0cf44468a4d007622fc56880bd15d21adc35d86bd1a9a054c0b186c30c6a29ec0dd81bf0c9a0a9c54180d9012a188200bc20302ca21a400288d310a60fa441d8d990fce0e2c125831d118e123450a8017100a07f445f431d87d220ec0b28869000a234c1018d990716092c3f3885302ce2ba445f8d230852233c501831d10090fa610182d90bfe17f457c848517290c760b28869000a234c0b08203107638ac17e86c90d9a27243478155111a10e44c9844d0715080e45a8203063a059443480110fce34fc46388d1082a0a742e98443111a0cdc1f1831b07ea1c0c380890b0e5214040d183e9100a058455388cf1b3e20840d6883a882b11642358a1310090c7645a820302ca21a442985e10be20c743bf88cf1212318c410420390a614f410188d10bc20c742a488ce863b059443480110fce34fc463829d114221ec3df8323111a1d84410420382ca21a400887e71a7e231c14e85d30bf617f4221845905b20b6c446883b100a0584410824b035a0bdc5ab86c882cb0a6c0b241e581660c720e9c24703bd05960b28d3f02ca074c15b8853059e23442f082cb1076) (ReplayFast.packedGroup 6 0x1c030806b00d2269400889a30536001c12f872100c201ac03489a50e5e1744003810b0ed20f8c05e80111346149414089b3038634040268c89050e026c0f286fd122a0a5a13bc10b0052018401580250bae0d8429283e084bf1024003806100d601a44d28011134603246bd810b80d601a40308007021610bc21b843f08821d6c4d287210eca02f400883e301d2268c397803b06360a22085cb7b000e1cbc015802504fe1c8412f89b302160a041b989ba84bf0f541b3410b800e268c002872f04fe1c84035806900c2097c3b3810b134a00444c9876484bf095c0e18007000a1d1413b875b0a92097c57e8a6d135a068c0ab8d3f0eca2c0c00880bd1d121d64121c159048509fe00389a3085626cc12b8341005201841ef80050e8a09dc3ad83ab01421c7c26084e909de116413f814b099a1d9a215c007134600143a282770eb60eac19c44178a12105a20ac5090a5508e62848238802b27d400a43a18a120e820f1c1e300290fce284867087df142437a43e9957a0052095c50902550f765288014878b2ea400a43918a4200521c7c59700290e2e2848b9e86fb14246dc423b847600521b9cd5b00290d8e6f48014867b211400a433996fa005219bcb4300290ca619c8014863b13d400a42fd8a2e0052140c5230029085628485988427164c00a41e18a2a00520c6c5091225059628484f8814313cc00a40958a120cf203dc51f002900a604a8799000e01ec2208765086e1d8c00887a5085e1ee41f180bd01421eac014839f073600ec18d8cdf013602943ac817f059a0492074c0070ec6004414d87a4812b001c5bd89a301d202543b140e9805202be1cb839b07fd025604a807a814301ec0148393072e00ac012843f06c101ee0148393072e0dcc1b8806b00d200ac01280070ed201ec05087ab06c20d8c21885250a461ee426787990f8a00542cc80bd0386360417e40a180f6001c3b48029072e0e6c035806900c202844d282410f7202bc3e2816501d2159c09489a104e607843cc4165800e268c0c6825700760a02074c0070ed202bc3e287c9077e01ec030806b00d202844d2802907360e5c12087b9017a14f43d387af0ad60cdc3cc803b042a19ac337892d0c6a1a14347834f187605a42d140af80c201ac03480a1134a00a41cd839704821ee403d80c9000e1da40158799078e1f04422800f0f99028603d80070ed200a429e80110f4a02843e285610aca1e640db87c90f3a06b42348beb1a3e1d6414d809b15e50286003876900f602843e480110f4a0efc4d8875905aa2be2050ccf70f3101ee00387690f221e64050876300f610cc3dc80af0f560f8c07487c5005214f40b287c90ace271c3ce4165863611a46b940e9805214f42b085650f921e74234831b035a34741fa407b8f22001c3b4879901421d8c05787ab13fa01ea057c02907260e5c015802508860d8203dc007134600143a28791005214f41a083c50f8a01ec12b875d0eb20a7474380e881431e64003876900520e4c1cb839b0a7a009421e824108023b1405787ab0eb22b1c4d180a1078a1f141df82571a560592014c0290f31073e0348061004a009c21e8a071dcd06360038005020a1d1204ac011071500a604a80070052268c0c681cf0f2234fc00389a3039e1e44221837300d601840158025004e2764291859908420dc410942fd8c2a1d120e7c06b00d20184015802500222694194843906c20e441ff418d800e00a44d180950f8a095c3d5818d0076073c030806b00d200444d28007086e10a43b482810f71073e030806b00d2001c01489a3031a00444d287ab007602543e282570056009c21087b9017a0a043de8aff029605640e7838e850302f40b38afe831b001c014809500d2018401280270f2201ec69f829d01d603a4743818c80f71f1403d87aa8427001c4d180051c961d1203dc00708821da41b880690866133c21e8763138e26b414e80071346084c15f8b65050a1d640d1807a8427001c4d180050e8a01ac03482ef0c3100a601482130f2227f422184330f56009c01289d706e201a426787b9000e1da45638763012a1f1430c82e513420a04162c3e308d21784510421384261eac162843f16f50b161b980950052084c3d582c506e201ac14d85d10a46166472542c58056009c21884208427032401480950f8a00ac003821315da2cf43b4876319ee0a0647b87c884272dec01d83410192001c3dc80bd05021d8c222831b07c6337c04d80a505361d64249817f059a2bcc6a98125042606da140c7b916f600a404a837100d601a40308007086e1da4267828104e626f458f4281817a00ec0f08e37042b0dcc00380db01b2052c0ad809b0eb208541688a8483c302f401d87c50f3a06b412781e111ea1a6a0eac2e50c2d00a604a87c506e200a45bd81d50f82148c3d5800705021d9401d85cd058a2b546a787b90ec602f418d83e30513337c04d82891cde0a1a162c00705021d943e680690ed21344590800f0f710a063e68069004a001c01389d70ed213441df8b210f7212b44fe843d0ec60c6c4e383e312c626b422c8469150e1f220eac1d50f9900a6035809506e6166c01580290a3a00543e687c503ab070c5a6874113921d2435286bf00d601a40308007055227044d68b1f042e0ae43e48e2501ff068c349409580d601a4030809501fe269414081d50f56)) (q (ReplayFast.packedGroup 6 0x20e215ec81f020e15fc130426384c6041a130c81f00ba22cc0088867020e2334114826104c70b341658803107211dc1494261820e0174459801110ce2334114881f159a0a6c3dd8879113a07ec0ab82730b4229c41f183e70d6e22f448189c9193e024c445831b15be154c03341fb853607ea114c29b0bc2055c15b81fb8d260b945ae83050c2e06741068b1a80bb207c02e8acd087210a41f9405d959a032440f805d04c2025459e83f280bb2b345bd805d103d020612b8549198a25b436486cb08f22724496869f09fa1ddc6388b2680bb340441c88670ed2095c08387bb10f222740c98e0910062f8417d86c90d9624b434f8465192a07ec0408c7100b9057614181a315f5041e15e8867000a232c46681071b3e207c41c81ad02ba1f9414e8a8f12520c8c2e883c5117a22cc445833107c63b1c75c8db308b2129413185fa82bb0af443388cb020e367c41c859f002222cc1968228820f232c1628839020e0574196c2c302ae0af44338d990fca232c08d8be1065a207a0aec2bd10ce041c6cc87e51196046c5f0881f058a20e42ff8af90bfa12140ae8157065b1a0c44583098ed60dca083c8b3103e0af443380110fca264c221888b0636232c14e8a8f117a0f8c46482c51072094c2a681ad06560aac39e873b0d6218dc1fa84591426082c0838802858b0af443388cb03fe0b642ff8af90bfa32ac24288b300221f9414e825e857b232c14d82bd08b20c24547881f117a0b141e28015158e232444588b306360f8c1fa870312162edc195c1ad17090b16465829b06122a3c45e881f057a11642e98ac7082e110c45982c511160f8c502883886130a6c2e9832b065a0c2405a432d8f62232a195c2bd11960ff43d8430991960c2450943299aca2a7a184c8cb093a12241bd82cf0a6617f2168c17300d50b1616789b6857b266c46542898426185213fc415055d08a646585ff0bfa2be4242822883af03840eb805e84ef0ca40a340dd81ba0512048c6170c2a16f4048814901ca08cc17742619bc62322120caa71a6e06aa0b1c42916f502be1988b251ca62b7a026c007037205cc07540298052215402680ae826307d40b58e5c815f14cc2b488d51366235c1cd8397015e090421e843711821fa446484ad0262201c0b5856a809b14cc2ff8497090a316a014c86b10aa00a40268b5c800f001c0b14123800e048a062c0070189097e0038932840b001c10241b9800e06e2112c00707b907960038d14839f001c48241bf800e23ca0b7c00702dd042e00388a681d7001c45140e7800e227a072c00711350386003889681b3001c18440b9800e0982039c0070dd501ae003888480d3001c439405f800e01ca026c1a1136500ae1cd848918b500a64358855057a0ae42b54027907a0b4414d8381050900962a488b6803710e420240098012001e003804d00521c841b980070e5e070c00d8005134601340148721087201a43ad810b0ed20094013829b0876175c3b28525017a36044d9401b809a001c0148721003610644d1401b800e00a4390804d1bc626cc08587690e5e095c02f8373038601a43ad802b0eca02f43d3801b18de2bfc01a80b880c309cc48d402b82160134563829d039d00a6003804d0e5e00ac01489b300c21d1419e8d99078d0186003804d000a268c0308ac70ec901860038005134600a44d9804d00d21d6c3978e0f05360f12014c04d000e1cbc1a080690eb6042c3b48029077e01ac3b38061134603843a28ac70eca00ec70780bd065602842a4871f01ca0b940ab82730bc22b4435b86bd125a29ec14d85ef01b2174422c809b06b503965b18617080e15cc04d85a30f420362070c00702161da4035876700c2268c02680690eb62b1c007876480d7001c03589a3009a01a43ad872f158e1d9470780a1037e266a035c00702161da41df804d0e5e001412b805f0e8a03846c940698056009c214842080c3001c0858769077e1cbc02682571bc2017e003810b0ed20094013814b02c2059c3ac8765087a039a026c007009a1d9414e8007009a1d94030806b00d22694075872100be0394547875a81cb001c08587690e5e0f8c07283310636057c75c80e98e821d1c0e289030d2239e2072c007134600143a2872f02161da4014802b0f4e1ebc00d80a1067a1c7c4d98447077e095c072875902c21d74235853f154e38ec39340e5800e268c002874500d601a40128027015a276c07282ef0296185c070c57306ed017e003804d0eca03ac390872f01d2001c030806b00d22694075872116f6001c219875b07c60c6c0858769005208943ac846b07ea1bf43818701123e242c347872902be0f144d983bf1bde1d14050871f00be0c34183823f05ca055c16287670bfa17fc29e84511b0a169a02fc00702161da41df814b01c22824141805f0ecd03ae0148443065a09da074c007009a1d94030806b00d22694003810b0ed203a40bb875908d6001c15b82cf0596055c3b383bb135903a6003810b0ed201840358069134a009401380e501d6026c219875b056e0b3c0ab87670bc22bda026c0070e5e01343ad80e9000e01840358069134a00444d1810b0ed200a419681e50e422fac3ac82cd04be26cc1e283bd034606b452e8283135a338c13381131c05097e003810b0ed22fac3ac801113460b3418d803b077e0d3c3708ba7181907962188276809b) (q (ReplayFast.packedGroup 6 0x1d8209ec01702d9048600b8626822f005c3694113802e1932087c0170c71043600b8af481eb005c37740e7802e18ba046c01715c101b6139865680ab01b45bb400d815a02c402a80171022268c0b58843036a064c42d80ad0fae1e8c04d83ed021e0234073800d10da178407a886b021a11a40fb410d85ae268c0da80e7011a04340c3816b09ee0dec1cf83930242079c22e410d885613dc5fc40f5835615942ae8bf881cf023408789a3036a02b43eb82d701ce07e40a5816b1086026c43580f5078221b42f084690f5a37dc2f783e310ba1df45f8886481cf044c40889a302d6210c0da82d702e205f402f81f1043202e40738073063a185c4358cb710dd02364d181b505ae02b40b188650396045c086808d089a115a046c10d0226045c22b813d031e023463d41cb802e058c0878811134605ac42181b50326216c05687d70f46026c1f681cb001a21b42f0846900b607de3d683e70bde382c3bc86b70cd61cdc63687b5175619343218620801b05ac0fb800c8397268c0b580ad089600340e581f98b3e016a0e5c865089a112c1bc8371134606d416b831d082a115c2b4836e801b17b40064163934605ac421816310da17841f18811015a1f5c13980bd00fe0c7207ac113044603d4110410f934606d416b853d021e3bd42a4805a8357268c0da82d7030f0c7420a84f715760dea07acbfd011a03d20b1c2d7134606d40fb85fe80ab02b405882d700221d940da80550fd607dc2ff87ea80ab015405680110eca05ac3ea87d10bc214f40b18df90d6d058e139811994e20c72087c1190342088207ac1f100bd015605680110eca06d416b80550fd607dc5094055802200143f681a1044204640b587d50bc209cc3e8810f00aa0c7427b85a106f60f8c22b84c90fc502c63e980111055005e0c388830162005c44a80f511520e941d1881702c611a464187250e521c243718231069a2a3c01d87dc82c7061c44180b10ba60f740b18898830f061c29281f90501061e05885d082c7005c1c088948163005c44a829b053a11e200bc017113202c43ee83ab0ba202c43ee81ab110603d445483a9074a0e8c40b803b06ce0d3403d86e3114a1d5c0e540b1835602c421e898a802f10a40d58883030e0e941d181630162005c2028459062a305464141638fba205c0d58883007606ac4418187074e096c0b3816310bd06ae0d587dd053a09dc00a41ab835622641bb83ab830e0e9c1d2829b10be059c05e863318710dde21c816f04ef255c0fcc377114906ae06481ab06ee348c45241ab887209da0c3c0f511520ea41d183d50b9e061c45285490b461d4c3ab891f0dc6264c3ee881711ce0dcc441803b0755061e19c88170a4a366444187dd08c6383c44c40fd887e116c00484030356115c05880b304fa04dc07e818700be07e45ae437781ea22a41d483a507460dda0d5c45b011e115207ac22501ea06ac241885f000a22b421786190c2a0eec11e8537042911be2178ca2884310842374483835603d4240c29b08ff0f742e944138b5e33ea1adc969189506ae40b80f5044a0e941dd88a508260d6c42f8a9101261f7444181ab0dc61d5c1d483a31aee168a1adc2250776229420983a90746095c2d58bbf06b5104e1d483a507460a6c42f8257038626042d543bb81ea0eec14d829d10be1f740088d2311290eee07a8bc111060e941d18a8f13121f7444a831b00222fbc6bb885e86b703d41d283a301262a3c4418c870fb903d6112835b123e1d4c07a8413114a205c5f1847f0776217a23fc899044a0d6c3a386e508fe106444a40f5844a226449e80f50fb9104e44c822506b61d1c372847f112a0e9c1d28413017a1f7414e843d016210344c5447f874e0e946d9447b87be174a07ac817038603d21c0c3a7074a0e8c1c0447990be00443ee41e383c601ec19d823a88df11041bd43cb885e18520d4c3e10bfd05460a883ca832b15240ca419b8352066a06cc2e501b111b61f08a48831313540c4418f89aa063a233c4d50941119626a849e888b1354222446189aa133a02ec4ef00b91176276805c88b713ac02e445589d20172227c4f100b906160c2805c82e305c402e417582ea0172226c4bf00b9112e241805c8883120402e443f88fe0172213c42700b90f6e1ed805c87af0f5c02e443b89ca017221bc4c700b910d6260805c885f130c02e43d187a20172216c48b00b910ae249805c8843124402e43cd879a017220bc48f00b905f60be805c880f125402e43f389c601721f0c48d00b90f7e220805c87bb10bc02e43d5886e01720bfc17f00b90f1e21a805c8777095c62143ab874a0e8c1a64397887e01721c0c3e3162503d61d383a9074a02f407a841286ef15246c64367874a0e8c01d834d0dbe247c1ad4361907a20d46f1882e86b70e941d4850a86330dcc18c85ce865b2be42ff855f14d5013615c804c8413274c3cf40d99c4e036410442fb859a2b0a0c0c1bf060a060407042c5856e06e215ece2703c905be14085d481b305bc06c4261853a2b1202ec769063a017440f410799ea2b7a02ec26100ba1f946cc88b300ba1f9414e8a8f117a2324191888b020e1eec43c889d03860cc40af8eb90e1a379418d87410aa63b4c48189c9193a019a131c3e3108e057a130c59f00ba1f9414e841680bb0174459801110ce0a6c40f810704c2176c13182bd19ba) (ReplayFast.packedGroup 6 0x20d41ef84691b2a20f4406835b06cf0f8c4178eed1ab2057a1adc7d3067a2104002882b053e0f121a6c9930fa509666cc87d282d7176c339877b0d1e1dcc4ae891f0a9215ec6ff8dd30c12309412c816a86870e5c1f440e9951e0c8c41b882f0662174c49483df106a0c6c53e8d8907c603a219dc27301b90cb6213841a85f3310440442e3996605ea170c61311dd0b162288460857311dc1d642b383fe0b7210fc427043d0a461b883d108ba052426940bf87d602fc2074141870e1f82090c121056e0502090ccf9108503b62ad80ec811309cc636803f01122b4425d857702421c72133c38f03c9080e46c834107aa0832073c1ad19c22a8410140bb817a02ec63980e684b70abc15a82e314bd059646c82cf11b2209c2fe853d02ca210414d85d10a4a0a0446b8249835a2e5c127873d0d4a299a0b2c8d903060a6c2e889ab02ca0a0211bc32d0bf908d60d78b80846308d43f6833502b208c440542358326059c0b087ed10160a7436e42319c120022065c0350195088e1ea8334823b284c16d8e010912047210dc273160d08661ea84028423109c201418996a60622083c4770aaa041a106c3e10fbd07c61f085fa83db10bc1ee841a83cf16446518437052105b62bd8c0b0b4612941d98454826f1224509400b82ce070c072891b18de01d413a86c70d96245448f869f052e002c0b640d985120d8c230406f856e0362003c06f000e20d40478863103606b41258137053a2a3c1e280d11162221c0e1819583b22c3c567413780de023c4318007106a206c3f08137032a221c01d83430d3a272467088b904962abc42682c3046e17f20cac06f011e218c40d87e1026e001c41a824b035a2f044588a67017a1a6c48a89cc826f01bc0478863000a22ec40d8007106a01ec19c823b065e072c09b8bc11162059c12581ec826f01bc19c808f10c6001445d807b047608d4144406f832a22e409b8863059e001c0378692832b001c41a8195117615fc40d4195826e218c11488b7000e20d440d81ad19c905ce16681ce826f206c00388b705c220d2079c0f101e6063a080c47d0ef1035e2b983ca809b0a640bb80ad039e0c1c08080e0804b15b41bc8464800f013429e8007109a00940478863000a22ec40d827301ae0f1403d833904260cf414e85bb065e072c1aa87e10766221c49c803b0491035e40d8a710d761a3406b87e1053a2a3c4c984431162057c44340d7811e218c53889150d8e001445d893902e6174c06b85ce804b013429e8d97004a22e2075c2731aa1038e0ba818501d6038418240d78b9a149403d8887012a383c10f88b0809b013445d8005032901360ca804d1b2e22e406b88b71036001c426825714d9035e003884d04e601346cb88b90bc2206c2f887730efe24544848a7105f201ec10980e2810b088c10d808502760862026c04d1172159c2af8c6101ae1ffc16c85ff088207c43f0815b03ce158c45b8007109a2ed414d88631036095c0308d2d026d07c60f888b883cf013445c85670abe318406b87ff05b217fc22084590ac622dc003884d03ce1f840f8c29d1769079e0f388b115321b1c2e8829b1896218a0f3c15b0da21744443829b154e0d6c431404d809a065643182cb05362ef43b141378502221a026c007109a178402688b70be21dfc4848c63103503e610a8614809b08c4003884d103609cc0478863000a22ec026843505121854538857301f1013604788630bc20ed42f881670ee61f8448a829d192e0f12003c26710c6023c2db88b704ce218c02680070fc1013614c804c800f099c431800705c603ac10881f11176099c43182bf05361a4c143881b03ce068c04d800f032a22c453d8093151a221a003c26710c60afc14d8693000e0c1410680eb026e0aca108c26710c60afc45c825b199e27ec22982b504221a4a133c1f1000a22ea0f8c2bf19d20a2c2f187ff050a0a743f081fb10c6206c13386150ae621d40f888b70512239c3a4890902fa312c4438173143107c615f81fb10c6206c13386150ae60ae440d82bf03f6218c12b8ce9050a0a743f082670c2a15cc45c825b03e217fc29e84411a9631ba15cc25718c615246a5426784ce0afc3b782b4852302e42df427782ea061402f425b857e096a133ce150401096e45c85fd15f2157c63042378a7a158c5cb8834843f10bc20d4173872e0f7411b40c587ba173a047c08f1176206c062884d0bce05cc16582cf106a339c45c4173818a213455a8525110e206c14d83c50b3e049c3f08ba7038609cc101898f0521031655a8525110e206c14d83c5056e1a4c09180c5050e068c04d821f00d605cc05a421f82960b143f08a8b1296080a047cab50536167c09387e100f6206c2928887011e20d401d81ad0386298c34d8915123e1434538857304e60754426408f8a4a221c40d807b0596099c0c0830d060a1f8417280e105ce383c047808511622d0410f8413046108de1c48886846315942ae8c60843308dc02f41f98b6218520fbc42f0c3107c666788b883cf0ae40038305030a01a20e5c39707ba0cea0dec24f077e2e8434f875716f106ae670882681eb0c9c36b80f483270f7c4c94081886a0dea00bc0170101037600b80dc82d3005c0b44145802e0512033c01700cd063e00b88fa830f005c1b5417d802e3a3a0b8c01706fd05b600b8d4482d7005c0de4163802e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f643c782430fd2378c0308d230fb6070c3f183c903a2065401c85530a8609146f38b448487095c2a48afd06e61f6c4e582428443178452985f300c21dfc76487e883eb0afc00481f50ee2119c1cd839d0441041608287d086c30a746e4435b857e00240fa877102610d3603b87d68437059c10d8801026a230a191c2cb05362ef4004425d84ba2dba04bc31b012d0bce18d89031392327c179407f80760c6c663834f0dc2240c4e48c9f00fd0bce03f83f485a70cc4384891f19d60712133c9c9181109661d9845c84871524591421787c60c6c198836a84130f8c18d820907e907ee18d822683cf15740f341f398961b1c3648915125a3c32016c02d194107a623881ba839b354463185c70a6906ee0b0896c8367390c473419f8b2a17041198616830f02f44e641778bc224ac1ff40bb83861adc3a0869d11c2032c05d89cc82df070c329816c82d314f42a685fd05a6002a0a7c31b0642061a0a4c3d50ba5050e16181a8827f15142ab8116825315e4287850b045e2ebc2c581c70e9612ac08b40ab8b2202ac651409186c6084c2de806b0121047e08d800681ff2e445d040e98c2a185c1748460811311c4564403f807e112404440b182861182055c6170292118203fc3e70a76019a02ac17f06190136183830502ea01aa012c43902dd002e01280c9009a02c4005883d0536203402a883701d2174202ac80d001620f401280c9009a02c414d83c5178220bc012803b019202c414d8055070a2fac0d18c89050901364068835004a013441b800b107a01fc415800510820d84707806080ff002c41e829b00fe255c417407f809a002c41e829b078a3844012404d801620f401280c91a45002e005882b053602ac417811f106e01fc07f8025009a20fc2a483e30e09047e0558093105d01fe055882f00fe03fe0d9883480ff20dc40680ab105e002c4158c890ba20a041f1804d107e015401280bd001e210411481fb00fe09cc41440ab901a03fc1a08eed001620ac14d8025007601541df804d107e20b441a80ab13121c9c394872b106e24b4371868f1ba2152459185a3048e05a207fc00b10560a6c012803b00aa0efc026883f069e1b8437189030e5202ac1fd8eaf191224ea055c00b10560a6c026883f00aa20d407f8471015503fe005882b053620d402a8025154e056c055c7f119122b0a005c055004a0014420880d037600944068257002220d4002884100aa059c026883f0b3e20b44178373196a005c0ab858900160e82030c07b063208ea026c04d10560094406800510820154030882f0156078c41e8c55033d02ae012804d10562034030882f007617b407f80ab1052032405888351c1e2abc41b82571a4620f2030c5ed01fe02ac4148025009a20ac40680c9016220d402a816706820dcc1b08c5500c103fe026882b000a009406480b1106a210402a81670bfe2be42fe8459090a3a1429881f2815f0b3c7338703121603fc5d9404d815e10641678025009a02bc2ff84590536024c41b87f100aa20d4052814e815f0134167829b00aa20bc057859f16f617f42ff8af90ada0de423283fd050d02be02687f1059e015401285fd0bfe14f40978485106a37c4733404d859e0a6c406804d105e1ec404d80b3106a0a140d18bb303d21cea026c0250536024c41b80bd00aa0b3c2e88525050220f40e18d81009a210202ac12907aa20d41ee8837023e14f402a80af101a00941a1882f00763bb414d813e823f047c41f88f700a902be08f883f00aa23dc29e812907aa20d41cb882f07ba20dc01280bd015d047e08f81298252174a08fc80d023e15241cb882f07aa20d477683dd106e04a402a8025007604fe1f180bd19be026c05287f1191205fc186823f02b904a614d8054823f047c02a829b1995047e406883d00aa0a6c1e280e9004a175c7078397105d03a6012807b0a4a383c4174055804a032441580b1000a20d4420880d07aa173c02a883d06c201ec292809503da384202ac055107e20ac0028841004a0324058883507aa203462a854901d220dc536842f02ae107c05b813f048607dc3f8858901ca105c059811e81d3015441f8549105600944068c55019202c441a83d514da02f40ab82430fe2279420b80b30346100457e831506e63acc6b2882e80ab009406480b1106a0f542e983e1076e06a2012c7d3053a0092026c5ff15f217f42448e850a62185c30a814905890096012882b069a096441a835b0fa620342e98443105e013441e83bf18aa01542fe853d1b1d015602a81cd02c230fa02ac46b187d01363e98a8f106e174c2218259106a20341e2836f06cd00963e9880d053e009407483c4804b09643e9834d053e015442085d113fe0d6c5f18267009a0b3c2ff8af9004a17f2026c2d5060e0b94026405586b60d3412c87d3000a20ac41a8377152220dc14f880d00aa04a41e2832306cd04a641a8a91106e0f8c0948c19105104a609482170736009202ac29f0c0e0b540bb8307061a08cc2ff85fd091204bc2cf805502220bca1bbc45908d6283c3f8437182c22a9a1b7c34d04b220d41ad845908d630fc2ff436b9d72071425286150ae636c428584d71ab10d6e0c987d2869b1f4c1a6819282db070c2a485db0322256c48f874308b21d4c3c3816c869b1f4c1a6883f04b220d46fb80d5105d0d363e9834d088610cc41b883f04b2) (ReplayFast.packedGroup 6 0x34c101410d8fda01ec6918e0f1189034e01d80051102095c2a48cc514da2ab436586cd02ae068c0d7866d0d3e1a3c16581df0b5a034c1e1810c802f025c002829d066a00ac40583ed0fda209c440823105360d046f180cb002e07ac46c4097853604cc4368811069a016c09488630432025c1ee839710ca217405e803b04ce0c6c385866b0dc225ec06d834f094a052c12c4097853604cc4368129012e218c14d84770fea04bc11fc00d1de5025e14d88631022025c4374219853604a4431886f026621b44088459012e05be02d83dd072e2194104885c812f016c0b783e9012e2172094c29b025221b40f5c303035104a614d886f00b604a440841cf885a2fe2094c3d502da0892041c1b5001100ae20b80b30431000e1f688d51046000c46b82d90fd200444358b8f059e17f44cd853d010607940e7802b047e06b457e80a08107208c1f68011171e21ac2e88083100e04a45f581ea85b3235414e82dd05b22ee216eccad11a90b66411829d151e23041f189930886223c403846b140907962ff8af90bfa0acc232400391aa26cc0018b8f0c0e032c16789848017079400541f583ea002a16bc3230015038e071800a85a7365c00542318462002a0f3c1e700150b2e4e2800a846f08dc005425184a2002a042c085001504c6098800a855b2ef400541838306002a12fc25f001507fe0ff82ac857f27dc00542bd9c12002a085c10b00150ac667e800a85332c0c005427193f2002a134c269001509be2af800a84db07fc2b641b783fe06da02bc1ff00ad09960ff826c843b08740054233857e002a0dac1b500150576132800a825f0b5c00540278596002a007c8b711aa01540ae88d7019608cc14d88230016009c09788070fd2003c4608beb0126223a119c5db08d208ca0aec8b711aa0154234815d045209bc119800a84df0a6c16583f084670a4c41141eb8502223a0aec8d510d622dc00887e9053a01540f583f102ba002c403822b03d315540f441eb916e0154119880702c204d40ab82bf001608ac0f54233916e00443f4829d0206276c6468157045609c20aec29d07e2002c11589db04e2055a02ac8b700aa0574435801103261fa20aec82316f60a6c24083df072e23043f4888f07c602f401d831b19be026c052880702fe0b340e7810b047e002c2aa815c80ab032c14d88b703261fa41198157056e0a1c05a829b14ba068c15b882300aa009c2aa823f15fa0d0c6c8888e8467120446080bd05360a844a386b7120601c4403817f059a0154183823316a60fc4137412f85960a641f8412993360b3c1c5823881070b54751812f0105014619883e308d20c6c1fa86fd0e061c04384891f0d0a242c3bc81c5147a0d2456f8051070604a2078c3f505a61bf204cc27b01e202741f580990e262392088c1110fd50abe4318865084e10bc20f41e585b2365c2ff84410781064614c82cf057a06fa0c4c1e5061504ee7138276822304444cd8485008504461678af905e1010e0c487db0536174c2e881110fd2266c06287e10276010c0c18d250fa104ee14d85d30ba2044416780c5027608e20c4c29b0ba6174408887e903220a0209dc2cf0bfa0abc16e411185360b3c2fe899b018a26dc20e85b90a4a16bc11c8305061a111409d811119f606220c8c7d10b3e0a6c2e882cf0bfa14f44cd80c517c6024c1b681a309fe1ccc48f819111ce1fb42b9838b01d10abe14d8ba48473266c57c846481630ac41578239148602c430d435b8ebe24241b2430385b2002a177c24f1a91094e6cf800a82d32e6411240c5818a04ce0058d9705b217fc2af8420818b03143f083d507c204cc1a187de826705a43eb80c50fc207c429e81330fd2094c5c987d0818b04cc3f480c50fb60d0c68087d083f307b43f141c186622d1462b8d10818b0d0409987e902d21f5c129831b0a9a03143f183e30fa206b419582ab0e7a1cec358863707ea11645098bcc818b05a43eb80050fda04cc21780c5038218520b4c99b16f60f543f083970fb60c6c1ee87e307c604cc3f4845907ea05a46f8413382661fb400287d7133610842ad81330fda001447b87d6826704cc0fc842114ae10ec65141f98bf615842ad837b086a0a2429e813303f211541cb80c507aa1f6c3f187e104ff2b7c169873283f315842ad837b086a07e2099c1330bf615842ad85af06f610d430a413387c210843f0846f0fc614943ed807b19461f44198813284eb0f4c00542479356002a03cc42d00f107ce23881f2824304841434243811e22da065c8d7000a016a05cc33d042602440688bc114320d0c30b861506aa0d8c06c82c50b820c0c05c8233055a39c4177408d838608d4065854918a60234123857d0b490886008800683b3070c48f8b4d122a07640c388c483b324544e685490386247c287831111c2245405e81d914e209cc13a815705ca0394432807504ae02340d78afc83b33404005891514e209cc0ab82bf04fd06ce41281d911aa093c0de854d11220dcc2bd81b283b32094002886d04420324002886d0682118c461829b03b108864488439104a0dcc5cc88d5053610320dec1ad037907660d68e0f078a06f446a41d1910e11a4448419580162ef439040398fa200143f687eb08b200e411081ad02ae0d6c0054141849600143f683ed00c2348c0e187e3066234cc34d86c703b20d940d181408073)) (q (ReplayFast.packedGroup 6 0x5ac1b94037804e1a4a015c02b000a209c005803711b2002415e880b03e60c7201bc02b000a0c0c11b402b844a00dc01582d304e204aa015c225001600dc023812f00ce08cc0ab8d990056378c0828079189601fa03cc6c7122a325a015c1571b3200ac10d87d080cf36646bc8429080a173c691839517c6119c1a98b30808f00dc01cc2bf001100de6cc82250016002401b827d020a005c0238067167a00e41978167038634cc6d04047801200dc13e80171b3204140d084f70166089400580471bc601fc0f98080808f00ac05882b505d6080407c401785a6005c2ff40378012068427b81b50166026c6cc822500160ab42e985d11312091c119843902ae011c25280790bc2021401b896700fd02164b387ce80f31fac4618891168a00da023c00b0c32185411e82150b6a16bc10e8047020a01fc03c8081813e1faa03fc7f907de1f3a03cc16108e226a4625406788522cf404a803f841e0452015c157043603ac3f4401b84ae133200bc26f062d002e005802b02920f5413e801706e6262a009c12f05f2004c6464017802e00ac0a48193007e002c181812f0466055c13e806707aa01e400d82f880f3005c0158149032600fc00583030466055c13e8067020a0f5403c87eb02b2029a03cc017005605240c9803f00160c0c097823302ae09f403383d50037020400d406787aa0fb402d834d10da2044139806700f2070c14a86b700fb24b44e485491b8a05da03cc14907aa017405081cf0805019e05b80bd055d00ae005823302ae04bc181803f002e001c015805b069a21b43fa85e108ee2044033834310ba0c6c07b406780b615242fa807f0ee500ae00b8193001608cc0ab812f0606001c008802b0f9d00ee1f1831b01e100ae00380110fd61784082827300560f741cb81cb0fc61f6c0e0833d06ea003a015c007002209cc08287eb08ee17843ec878f0056325c6a886b7001e1b0c4e4892d054e17d42a9854301ae32740d380f28057041400380110fd60ce4007801384ae004a005c03f00fa0a7401581a9018a0884005402b80f201f414e803b0fd6005c0338007005620240ac810507aa173c0428157014e0ce446a825703fa230c0f682fd0795029e64b89150d8e0bdc12b88d5075e378c04fc8c31c1e2242042c07d002e019c00383d500ba021201dc01700fa019c00383d500ba00ec0ab80858262002202ec43501f900ee02e801700fa0a7403c810500ce001c01583d50bc202141b9833904e60dd444787e9100e00ec05e8ad102b22c42042c07900ba005c03e829d00ce001c1ea802b01031784082827301d6325c35b86bb0d861a3415282a70102181c04f8a190f860214403409f9c1e1ea43fc808581de07f44738255048a14bc0e340818fd2378c19f87da80bb01e400b8067000e00ac03e82250102055c00dc5e10c0e0f542e7829d003602545f1821f0b3e20743f188770f6e200444481c304e6325c01d817d0d6e2abc3a4850d0d86095412282a5054e14bc07781c680370f542e78a19010a07b4217835706a6017420f80df003502061128079002e019c00383d50b9e00ac03e829d010228641d082ed05d6027c1e58e170429027e40e81cd1181020604a8be3043e207410287e310ee22240e183db02fa079c3a4850d0ae6185413a8080810b17843f1880106d2230203cc067000e00fc4368225007e20441a6805b002e01e4399807f923e01fc042886480f300fc02d854907aa13f418a89a307fe10fc03c407f88120762033c03f00ce004402d886d102201fc04f8865014e01c43fa800d0516068c71281d90e65029e0ec86fc813f00fc008881100fe216c02d809f002d02360468294813f070c04287490e82247c35f86a50ea627240468296810b10bc066407f807e004402d88110f46216c00b834310ba0214432842f07ba027c3fa8477014a01fc17983b30cd6030402e409f807e08fa042c31b007600441f180bd04ce337c385866b0d3a1b84052809f014e25ec06d834f025a0f0c09e817103a5019e1f6807d053a00fc00b87d70f1e1f643e887eb01c602141ee839703961f8c3ed8033067a003c2a48257041229b423b81570f9e003414c40338636070c0af83310e1a37943a0825d1d72154c7698903139200cc0334085802e173c071807d053a1fac3e883ed0216003c50c8339012a1f6c0e1808502ae09cc2f0826303f1021614c820501360f6c1348de50fc610bc1e581f700ba16bc042410b80fa0a743e8803f0fae152412b8a6d02ae0a6400687cf08ee17dc764877e81c701f414e82a281af286419c87db17661ccc48f815f11ce035c3f1407d807e05242e982ad000e0f7c3b28011134500fe00b829b004e038c0854017802e00fc2e940498fb60124444403f87aa0e5c00b803f004e0ab424080d3024201f43ad4121802e00fc1cb80270329034e013828681970e5c206403f802e025c437813310da032c42e805b10b60d340a485d3000e0f740b7886508ee11cc03e826702421adc3c2803e8197016c1cb834302da204203ec00700fa005c04b83e30196016c099800d10da36ec3fa40cb8136009c34981a3000e0c6c1a2407d802e025c4378827112605242e98481004e22ec1ef88c50fda0a1c04d803b07c602f403e40978292174c1ef8334802f0a7414d8097000a08c419a88270fda0f5401585cf1016005c449810d0196) (ReplayFast.packedGroup 6 0xcdc2e1853d0b3e002c02d80131aaa0002009c06300ca0104082400d801a004a00cc7db0022221a009c59f0016016c00081930026006400d83c50ba605241ee80070aaa004413f87e28037064c000859f0016016c082801b000e00443ec878f004e17340e583dd047600cc3f140278b3e002c02d80070022064c0828001035a035a00dc59f0016016c082824b00c206b42aa8afc803300640c9859f0016016c41287eb0022001c03083d5012a051c04040198326167c005805b018a0044003814907aa07c402e865e8027064c000859f0016016c40a87db049600440038061038606b457e840b0a7a07c4448400d872e2862005c29b003200fc009800b001a2052005c00b001b0a6c068400b8032084c2b98013001a22240e188e70e92002c35f8e9d0fb5002e00c801305c2002a00cce2703aa185c30a815705d20384035801b003210bc14d801304ee09cc0a481bf011e0b3c0c980490452224200dc5250719006630b82e900d61854009859f053605cc1e280d1102a0034162899b1122011c01b81268027004c71381d704d6006c30a8cfb086a00640c8805080370a6c2e885af004d006600c829b0026389c0eb826b02e60f145bd8341088a011c242899a80330a6c1e280131c4e075c135817300ea111c000806f02ae204c40e87970fa21fbc198801b0cba09cc05e809902a22c640e487950226028c18f81b10062012c09f801900b1006e14d80131c4e075c13581730682052413b808f003606fa033c1ad0055004e000829b0ba20f145bd83411c4e019c2d785b90c2a05cc03c80e907be052413b83f3011e06fc4cd801280f30a6c2e880670b720032033c0270c2e0ba4070806b0b7e0f6c00680e8804f23dc14d85d10ae616d4028800d053605cc47b80010ba20f141a08067029204ec04781bf0027009c00d8e9f00260fba033c00105360f141a08047103a20943f7833104521554238873f0ee617d2028c29b02e60f141a08ac703262a440c0808f006e006c10b88c2808f0004040807f0452010e2388292807f16d42e8402b97661cec34887330e120c6c1988e7b07c607141ef834909ae3b1a006ca910536348c0478bc109020f142e8803702e600340158e9f004d00de000822908d20a4c7538814805723dc2098238804f00043e787db0086009a006c001059e006c00687cf0fb6009e00987ea80370b3c0008825102a1fbc009c229084900361678001035a0ef444881d104520a4a005ce27053e0622004c3790155000616b8009000e002c000800d00ee02d2005c009000e000400680110026006c3f482530012001c0088001001a004c00d800b0f9e026c3f582b906b9006e0028009000e000404d800b053a2a3c4c98443007e1744007807b003600dc15c872712be129401388ef1125009e00480070016009c38880510eb5009e0048007001611a40da802b02ae278c72387788037001400480070016202446c88c3112211ac01d40138012001c00d8027053a004c01fc29d04bd009e00d800b0012001c0088001001a0cd43e787eb05a605841818af90bfe14f4137837b08a218542b987d104ae009a00dc009000e0004006801b006f0024003800b08d20044000809b0f9e0a745478759100206d41f1802b1c722b5a00dc00b0012001c000800d0136058423480110a92006c2fb87790e021f44234829d151e264c2218ae308d20eb457b872711120dc440040138ece0ab40098824805708cc142400180020a6c069400180020024003401f8c622a5a000c001002200ac00f82330606209400080110056007c09780090016055c139817b0bc21dcc3bc86c1123e0a9401b803f026a1f3a01fc7370bda0a7400a80d110261e5c00787830d0213fc27e8197064a053a01bc001005600443e8800102ae002c015829d08d2205418d82e3151e0f8c40e401f8fa20a7400f402b802600e2013cd4b05fd004e004800b04660c0c097815700260be401380791895009e00887eb053a00541e28891001e095c28240138466055c0978011001611a409a8a530f9e004c14e83c480030024005834d10c63bcc181812f000221b2004c00b005600241198303004e04bc0ab886d00b60d343fa815b08e200dc0a9885c806f00ac0048027060621b402d823302ae1784339877b0d1e1de439b877f0d4a1dcc48a881110b60d34139837303860232004c02b0016002422c803f013602cc1fe8b7b00b60d343d18b69006e1fd40fa886d02b6055c4088cef10ba0dcc03e80ba807f0b5c15f8066806f00ac169826f137d002601c80470bfe0984015800b013602cc01b8b7b0012016c1a6886d0fea056c238881119de21742a480831a8600fc432408388e219a43358915125a17bc2e38118806f02cc04d802b001610e401b805b069a21b43fa885d077e056c044881119da2a2a01bc439085202cc130800b053600dc156835f0e5e303c3b2875b0e42383c14683c51365011e02383030bfe020c023802b137e13dc0338083808e060c18b899b008f020c02340678056268a023c02b0016011c4f282b1053207d401b88110fea026c4d1886f00b60d34436815b08e2021404f88650b9e0ffc0a3832f06a6019a04fc15b12b233b46a1408580b621bc214843910ca21746c1831c808f055c023800880cf090442e40478056002c15e803710da1fd4408805b0f460d34437828d10ba))) (q (q (ReplayFast.packedGroup 6 0x6b405e8d3a8033000400580090b3e0064006805b000a0cd41018de31125003614d800c80330064006800b0012167c14d83390446016a00cc00d0012167c14d805b000a209c0e1840a80270a6c02d400d804611fc00d800b0b3e003402d80231312090c3ec878f002600842ed801902c61f42011c3c50042002c00d87e30026008c00c81dd0fa1008e00d800b004605243f040238036002c3e887e3002600641e287d90f1e00ca00dc59f001a016c011808f05f6004c00d802b08e2167c006805b0046023c4c483c500320d04005807f0fdd00ae00980010aaa167c006805b0046023c4c480210036176c2f787790e6e338416f881c8047004c010801b0bb600642348ea70001006e2cf800d00b6006c2e8801900f6004c2cf800d00b60004240855515be1ccc38480e7129a2072010c5d10026002400587ed003201ec41380e70001006606880188037052404740198026002444988150afe0002009c59f001a016c004801301960064448847f00361fe42e980190026032c005810311220f1400488930b3e003402d83d504861ea440a8001006e008c0ab401b82fe0b542038ea3009a3ab4148837a8033174c009859f001a016c00583d507ba090c00c801b104a03141e280a5103a2a546b6894c8037167c006805b00260f54121800b0036004c1ee80cb001600aa00cc59f001a016c00983d504860f74065800b00320084015c08107890086009800b003703141e28001035a0ef200cc59f001a016c00988250fde101c4cd40138032004c00d859f001a016c0478021092e266a010c2cf133603b42fe401b80322092009c019104a167c006805b0032006c1678013133611640c580af014a2054350881d095a11d200dc01900161f4200cc59f001a016c00581110026006c00c89890d422244010859f001a016c3fc812302ae0f143d482430002008e0d685e70386325c13986b70d76168464f868d16fe0c4a010c3c50b3e003402d824310e21ea40058103000200dc0d68157192e01b435b824d0d86327c19d40198036004c2cf800d00b6002c00083c50042040c2e885250f5221c4444801902ae06b40e1818700da09cc35b86bb049a1b0c31a823501b900862cf800d00b60f14000801b0026008404780230246055c2f38c9704e61adc2118e6d0cc22724188833307ca2e5c09f86d8804720040c384ad17b50086000801307da06cc08f89570ff1006e2cf800d00b6002c1a083c50036008c04082cf004225c403f4021800206b42cf800d00b600841e24023800206b42cf800d00b60f144c48021877a023a00dc59f001a016c081801b1312174404780af1d3d006e2cf800d00b60f141a0800b01020b3c05785cb011d006615b8a5d010239c40db819d04b5004e2cf800d00b6002446c85d102ca0024449811d1016209c00587ed015e0434047400d801200144138009000a002c19a8957112604342e8400b9b36002c0ab8013001a0a7c0c9859f00022a441e28019112200c44128067024d00662cf85e10aaa006416f81271bea222200cc00911262744022400b801a0a7c15b800b037209ac0344013801a2b1c0068193053e0f142cf8243152200241678013103a209c40a84ad051e06940154013859e00042cf8243053e0f1454880090042070c0d68013112621c444484ad07c6266c2fe8af908b214f42ad837b09fe248c6b984470e661cec2c0832506421c2431b80bf07ee063c04d8e8b171a055a009c00115220a7c1e2800900ce23140d68bb30e7618dc39e86b10e661b0443b82cf133617f457c84590a7a156c7638a9306f6172404d8137171a20040ab80a903362dc40a2400d8012167c02d80051126209c6cc88bb0636000414e82270789002e18382d10371002600c829d001a264c21983c50002006c1f680130b3e002c02d8023007600240e8889119c2155467a4009801200fc0b087f906a204dc1bd403f831a3b643b58156807707ec000402380320a741e289930866006c009800d103a205401d827f08b211a429e85fb10490086011801d004209743d44031918610cc1d7401b8032366400340198036001c005859f00b6003400c801b004e11a40008a1b0016167c02d80190036009c00887d10772000200dc01b02ae167c005805b000201842a381048037006c6918019002600342cf800b00b601840828081005a000200dc013001a167c005805b0fb600040a087d0803300c40ab82c30b96006c005859f00b6004c00c803102ae094400381fb020900de05a8b8c806300c46918013001a167c005805b0002078c08d810500fe05843b54031801a167c005805b04e6006c00080070022041420e80368037004c006807b0672024414484450ab6158455c40138062378c6cd800b0026167c02d83cf003609cc0068bc100120dec29285cf06aa00040038137020a0cf400880379c7a2472018c013079e0f640ab80e50061006e2cf800b00b6378c6cd802700360002018cb610c2e18641bd85950996017a00dc2790209004e00080130a4a067c02f85cf0886002c00d82650b85006e1b1859f0016016c29e8d550209004e50c801b0a4a378c00980b906fa38b200dc5250036004c50c8de307220df41ac401b80360002013c7eb002222e200dcde31432110c0058431001a167c02d800700221fac3e88555049606b457e839103fe0362009c5250116) (ReplayFast.packedGroup 6 0x360648033004600340424025803201e40128001049607a2012c01500f200640168011000e008c0068038802b007c04687eb004e01e400c80010012235414e8261035a092c00a804706ca00fc36588910d3e19940124015801223540ab85471736005402e8890804f006403c80070012007c000800f138e010401980d5112100660138019059e009c00c8009007600ac02f8185061a057401888f6805700ac033403b8536009a015c307060a05d4039401b95a2230200cc01900c2009a00cc019004e002400080070536007c0c98481001e06b42e985d10a9a0e5c00d80530101006e08387db11122fa40384019804e0064000802b003601a4011803b07320f1c22783d7079a015a030c29b029100ae0008027000e01a400c80090536007c0c98481001e018c0308307035a174c2a6824f02ae017c1cb80870056020419488908057093c2a681ad00560ca4163888880571f8c3ed82ab00ea026c0454027803e01e40418193004e02340408001049600241ea85cf011e23540a1802b02ae07f4460408f80f2009c0418193011a020400081590122055c040815906120f542e7824b010205640fe8683011e00ac44440918286023e2a6824b035a355417b834311da1b2a041c079004e001c0088193009a0044040800108ee286c164877880eb0f8c2aa8082804f007c00081ad032601e41258075011a009c040801b00120f542e788d50a9a008c20083150a021cf43528ba10cca29ca046c07900820002040c0c50fd501d603a806d80d617fa030c01900c201b4183407f80ea266a03bc2b300ed01961df80fe808b0b3c0d4829b08f60202018caf9006100ae03f8065008a0f84106802b06ae1172045c459007502260118286810b303c1454083863635ca032c0450659018e00c80690619017e032806300bd0206627896080ff109c022841e80fb01bc2ff407980f22ce203dcaf9006217f203cc00100b63404408400b8ae6002a03bc10308c90036097800c80eb101c006406f89360032036c2bb001901ae16d800c80d30b34006400b8c2a002a033c61700150196174800a80c70b9c005406185ca002a02ec24f068d0166004888e80a300243e1404d80121fa2024c00910f9011e160800c808b10bc00540418496370c783403f84960d1c1b2403b824a003201bc489001900ce013886c805704e406f8211018d008e059800c803f007c14e8032803f00dc40d801f0002008c004882300762044015803f104a11a42fb87790e6e2e9c712403f806e206c01d881100221f4401580091046000400f81e50ba602b4221828301f6205201dc01f130a00ec0db80008077007c3494037803e09840198eef050900ce14d8032806314cc13640238012208c29e85510bfa209200fc01f103600240008823004620441158031006e209416d85d3001a052421c881506b6055201bc0310012208c00f881b006e00ec0ab85e11402339201dc01f103600dc018847b0002002441182a1019e0d840ed81a3020100de011803390220014082800a8063008c408800500160a740824023803e206c01184191029008e000800910460b3c4128551059a003414d801f103600244118ac702921dd43e8401f80120004411801f104a1544011802b10220a6c16682b7090200340ab881d08ee17842fa87790e0201c423d87d0805700440c987d0804700040048823003e20942a884690bee1de439b8023102200443e8829d1c4a068c01580c3001900ae4088009000208ac41288230aa206ea011c023102a002400f88250002208c2a884690bee1de4380829b059a00344ff87d100e2024c40e40238012007c4128df71045007e004882300020fb416782db003e20440068815002208ac3e885050325007e40d82cf1022004406a87d08037105c006401982fe0032005c8270012000446b800b0fda006c03b854d0032355400a4019904e00040d6800b0fda006c03b829d0012235c44980971b32187445d400b80320004413800911ae093c0d6800b10de0a6c2e98149072e22ec4498d650655002e00488d7104e000400c80c9066a002c1d888d880170f540648001104e17b410181490286046c2e788930016055c1a582808033032400488d70002209c00f886f066a008c006801902362362011c01f10de209c00488d7000222043e58021849e0d94366868f0d961a7c36489c90d5e19f400881ad0a9a055463881090a020aa4177820716e20c9c11781990a5e1b5452580f50d4e043c04e845f029a07ba00fc001104e002446b824f0536007c0ad81ad0a9a174c0108165112605e40038d3b085229ba010c00907f2235a00fc29b001a0b344c287448037064c00d800d059a32a200dc1030002002400d88d9059e09842fe82b30471006e000800911ae076c3bc873703560002006c00d0036007c3ff85d105021fe43f78009100e000412781ad0a9a271c0c98d910f9d007e6cc87cf0002006c0a480250ff21fbc00481bd100d006e14e800a803315240d6801e80171fbc0048807001a1f3c00587ff06e61fe4000829b049e15340d687f517421a7434f89c90eae14040aa831507aa00646e18808803306a4236827d0801002e3e780110015003600087ef00123404403400b85361fd2004c0090b3e003402d8005104e00242cf800d00b6001400c800b0fda059c19a80010496378c6918893118a)) (q (ReplayFast.packedGroup 4 0x1f4003400d8016001402d8009158e003c00385ed0005002e00082250016002400f8d010026003a005c00d059e23dc29e8019003e0044005802b0492004e00682f5002617442e9843917c5002e006801f11ee14f44cd865f08a2002c4914011859e266c2f6806f002217f42ff80370cbd00460038d010005003600f8015001a01e40088007003a005c0d6824b0032059c68c800901920dcc02c8d3b017a230459e81e10631005e1818016803b005403c801902ce095c00081ad0a9a00941b285850d9200744e484d90041009603c854d04ae06b403281670022009a00ac015009a36640068015003217b400380090005005603c8001002a009400c402b95f217f403b85fe804b15340b081ad04960c0401f8aad0d8e1b2436586cd003a1b0435789c90d3e1a3c5b882070416140408482a90b4a08b4297804b061e066401e86410c7e1aa43108117021e07bc13d85eb082100560068019002a01ac2f6806d0bfa00dc037865f0006001a00ac00d0002167c035807a801b007c00a8019004a21b43e3887f001a0004010802380122352006c025002a21b400c80c90066008c0064027952e2ab43648035005e1abc4e4820b0a020424323804e804700240d688d50a9a092c01180270a021cf448489d4804f06b400488d50a9a0194448843912ed) (q (ReplayFast.packedGroup 2 0xc005800500b6008c022807f0007002c0048823001e000c2ed804280070034026800f02b6002441181ad0016001402d829b00a201240118003059e23dc00389890a7a00a4411827300361adc35e86af0d8629ec5b88d070675003e004800b000a016c14d8069002217b4044800e8023016c03480230006) (ReplayFast.packedGroup 0 0x2002c00f81690012001c0018055001600140308078800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2259824 : (runProg 6 (evenMask 217) (s2259824,get4 s2259824 0) p2259824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h84 h90 h113 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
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
  have good : Claims4 f s2259824 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3972,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1077,(R Z2165 u105 105),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4101,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u90 Z1331 90),Z2358,Z3463⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3710⟩,⟨Z801,(R u37 Z1907 37),Z2817,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3994 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨⟨Z447,Z4122,Z447,Z447⟩,Z1447,Z2379,Z3512⟩,⟨Z702,(R u50 Z1729 50),Z2679,Z3756⟩,⟨(R u113 (R u65 Z856 65) 113),Z1958,Z2862,Z3908⟩⟩,⟨⟨⟨Z185,Z4016,Z185,Z185⟩,Z1183,(R u124 Z2268 124),Z3352⟩,⟨⟨(R u27 Z512 27),Z4143,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u90 Z1532 90),Z2411,Z3589⟩,⟨(R u71 Z745 71),Z1818,Z2755,Z3786⟩,⟨Z924,Z2029,(R Z2910 u128 128),Z3930⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4069,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1212,Z2335,Z3410⟩,⟨Z585,Z1581,(R (R Z2461 u44 44) u64 64),Z3653⟩,⟨Z774,Z1866,Z2793,Z3833⟩,⟨(R (R Z996 u28 28) u52 52),Z2061,(R u57 Z3112 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3978,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1100 u30 30),Z2170,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4106,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2365,Z3471⟩,⟨(R Z675 u30 30),(R Z1656 u128 128),Z2594,Z3716⟩,⟨Z806,(R u37 Z1911 37),Z2829,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4001,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),(R u124 Z2252 124),Z3325⟩,⟨⟨Z458,Z4128,Z458,Z458⟩,(R Z1473 u31 31),Z2385,Z3519⟩,⟨(R u7 Z707 7),Z1749,Z2700,Z3760⟩,⟨(R u50 Z871 50),(R u37 (R u7 Z1974 7) 37),(R Z2883 u64 64),Z3915⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,Z1191,(R u37 Z2278 37),Z3380⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,Z1536,Z2420,Z3615⟩,⟨(R u71 Z751 71),(R (R Z1839 u44 44) u52 52),(R u50 Z2764 50),Z3792⟩,⟨(R u27 Z935 27),Z2034,(R u57 Z2928 57),Z3936⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1224,Z2341,Z3432⟩,⟨Z596,Z1589,(R Z2482 u128 128),Z3660⟩,⟨Z778,Z1870,(R Z2800 u114 114),Z3841⟩,⟨Z1028,(R u57 Z2076 57),(R u57 Z3123 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z3984 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1109,(R (R Z2194 u44 44) u59 59),(R (R Z3237 u31 31) u59 59)⟩,⟨⟨(R u71 Z370 71),Z4112,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2369,Z3481⟩,⟨Z685,(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u59 59),Z3722⟩,⟨Z810,(R u101 Z1933 101),Z2834,Z3896⟩⟩,⟨⟨⟨Z156,Z4006,Z156,Z156⟩,(R u71 Z1158 71),(R u124 Z2257 124),Z3331⟩,⟨⟨(R u90 Z482 90),Z4132,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R Z1496 u89 89) u125 125),Z2392,Z3534⟩,⟨(R u7 Z720 7),Z1773,(R u101 Z2729 101),Z3764⟩,⟨(R u50 Z883 50),(R u101 (R u71 Z2000 71) 101),Z2888,Z3920⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1196,(R u101 Z2304 101),Z3386⟩,⟨⟨Z557,Z4160,Z557,Z557⟩,Z1540,Z2432,Z3619⟩,⟨Z762,Z1846,Z2768,Z3825⟩,⟨Z973,Z2051,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4079,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1233 u84 84),Z2345,Z3437⟩,⟨Z605,(R Z1604 u91 91),(R Z2487 u128 128),Z3666⟩,⟨Z788,(R u101 Z1891 101),(R Z2805 u114 114),Z3868⟩,⟨Z1050,Z2126,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3989 u84 84),Z61,Z61⟩,Z1123,Z2214,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z410,Z4116,Z410,Z410⟩,(R u90 Z1432 90),Z2373,Z3505⟩,⟨Z696,(R u50 Z1724 50),(R u113 Z2632 113),Z3752⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),Z2855,(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,(R u71 Z1171 71),(R u124 Z2263 124),Z3338⟩,⟨⟨(R u27 Z496 27),Z4138,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1528,Z2401,Z3575⟩,⟨(R u71 Z736 71),Z1799,(R u101 Z2742 101),Z3780⟩,⟨Z917,Z2025,Z2898,Z3924⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4064,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1201,Z2329,Z3397⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4167,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u90 Z1544 90),(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨Z770,Z1852,Z2773,Z3829⟩,⟨(R (R Z992 u28 28) u52 52),Z2056,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z3946⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4089,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1253 57),Z2349,Z3446⟩,⟨Z628,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3691⟩,⟨Z797,(R u101 Z1901 101),Z2810,Z3876⟩,⟨Z1060,(R (R Z2141 u44 44) u58 58),Z3204,Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3973,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1083,(R (R Z2166 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z360,Z4103,Z360,Z360⟩,(R u90 (R Z1335 u89 89) 90),Z2359,Z3465⟩,⟨Z652,Z1637,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨Z803,(R u37 Z1908 37),Z2819,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3995 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,(R Z2221 u123 123),Z3321⟩,⟨⟨Z451,Z4123,Z451,Z451⟩,(R (R Z1468 u30 30) u31 31),Z2380,Z3514⟩,⟨Z703,Z1730,(R u124 Z2681 124),Z3757⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4050,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1184,(R u124 Z2269 124),Z3353⟩,⟨⟨Z515,Z4145,Z515,Z515⟩,(R u90 Z1533 90),Z2414,Z3591⟩,⟨(R u71 Z746 71),Z1819,(R u50 Z2758 50),Z3787⟩,⟨(R u27 Z926 27),Z2030,(R Z2911 u128 128),Z3931⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4070,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1217,Z2336,Z3413⟩,⟨Z589,Z1582,Z2462,Z3654⟩,⟨Z775,Z1867,Z2794,Z3835⟩,⟨Z1023,(R u57 Z2067 57),(R u57 Z3116 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3979,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1102 u30 30),Z2188,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2366,Z3475⟩,⟨(R Z678 u30 30),(R Z1657 u128 128),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3718⟩,⟨Z807,(R u37 Z1912 37),Z2830,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1141 7),Z2253,Z3327⟩,⟨⟨(R Z461 u26 26),Z4129,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1476,Z2386,Z3524⟩,⟨(R u7 Z710 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u37 Z2703 37),Z3761⟩,⟨Z876,(R u101 (R u71 Z1988 71) 101),(R (R Z2884 u52 52) u64 64),Z3916⟩⟩,⟨⟨⟨Z264,Z4055,Z264,Z264⟩,Z1193,(R u37 Z2291 37),Z3382⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,(R u90 Z1537 90),Z2424,Z3616⟩,⟨Z758,(R (R Z1842 u44 44) u52 52),(R u50 Z2765 50),Z3820⟩,⟨Z940,Z2035,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3937⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4075,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1228,Z2342,Z3433⟩,⟨Z597,Z1594,(R Z2484 u128 128),Z3661⟩,⟨Z780,(R u37 Z1883 37),(R Z2801 u114 114),Z3854⟩,⟨Z1032,(R u57 Z2080 57),(R u57 Z3124 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3985 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1114,(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨⟨(R u1 Z389 1),Z4113,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2370,Z3496⟩,⟨Z689,(R u37 (R u1 Z1677 1) 37),(R u113 Z2621 113),Z3724⟩,⟨Z811,(R u101 Z1934 101),Z2837,Z3897⟩⟩,⟨⟨⟨Z157,Z4007,Z157,Z157⟩,(R u71 Z1163 71),(R u124 Z2259 124),Z3333⟩,⟨⟨(R u90 Z485 90),Z4133,(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z1497 u125 125),Z2394,Z3546⟩,⟨(R u7 Z723 7),Z1787,(R u113 (R u101 Z2732 101) 113),Z3775⟩,⟨(R Z885 u26 26),Z2011,Z2891,Z3921⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,Z1197,(R u101 Z2311 101),Z3388⟩,⟨⟨(R Z567 u28 28),Z4161,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1541,Z2434,Z3620⟩,⟨Z764,Z1847,(R u50 Z2770 50),Z3826⟩,⟨Z976,Z2053,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z3941⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4082,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2346,Z3439⟩,⟨Z609,(R Z1605 u91 91),(R u121 (R u113 Z2525 113) 121),Z3670⟩,⟨Z790,(R u101 Z1892 101),Z2806,Z3873⟩,⟨Z1051,Z2135,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3964⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3990 u84 84),Z88,Z88⟩,Z1124,(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,(R u124 (R u90 Z1433 90) 124),Z2374,Z3508⟩,⟨Z697,(R u50 Z1726 50),(R u113 Z2633 113),Z3753⟩,⟨(R Z833 u49 49),(R u101 Z1939 101),Z2856,Z3901⟩⟩,⟨⟨⟨Z161,Z4012,Z161,Z161⟩,(R u71 Z1172 71),Z2264,Z3339⟩,⟨⟨(R u27 Z499 27),Z4139,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1529,Z2404,Z3577⟩,⟨(R u71 Z739 71),(R Z1813 u97 97),(R u113 (R u101 Z2745 101) 113),Z3782⟩,⟨(R u27 Z919 27),Z2026,(R Z2906 u128 128),Z3925⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4065,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1202,Z2330,Z3401⟩,⟨(R (R Z571 u28 28) u44 44),(R u90 Z1545 90),(R Z2457 u44 44),Z3645⟩,⟨Z771,Z1858,Z2781,Z3830⟩,⟨(R Z993 u52 52),Z2057,(R u57 Z3106 57),Z3948⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4093,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1254 57),Z2351,Z3449⟩,⟨Z635,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u50 Z2560 50),Z3696⟩,⟨Z798,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2811,Z3877⟩,⟨(R Z1072 u69 69),(R (R Z2143 u44 44) u58 58),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3975,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1089,(R (R Z2167 u105 105) u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2361,Z3467⟩,⟨Z659,(R Z1654 u128 128),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3713⟩,⟨Z804,(R u37 Z1909 37),Z2821,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3997 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1129,(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨⟨Z453,Z4124,Z453,Z453⟩,(R (R Z1469 u30 30) u31 31),Z2382,Z3515⟩,⟨Z704,(R u50 Z1732 50),(R u124 Z2690 124),Z3758⟩,⟨Z865,(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4051,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1187,Z2271,Z3372⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z4146,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1534,Z2415,Z3613⟩,⟨(R u71 Z748 71),Z1825,(R u50 Z2760 50),Z3789⟩,⟨(R u27 Z928 27),Z2031,(R u57 Z2924 57),Z3932⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1222,Z2339,Z3424⟩,⟨Z593,Z1583,Z2463,Z3656⟩,⟨Z776,Z1868,Z2795,Z3837⟩,⟨Z1025,(R u57 Z2070 57),(R u57 Z3117 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3980 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1103,(R (R Z2191 u44 44) u59 59),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u27 Z1355 27),Z2367,Z3477⟩,⟨Z679,(R Z1658 u128 128),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3719⟩,⟨Z808,(R u37 Z1913 37),Z2832,Z3886⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,(R u7 Z1145 7),Z2254,Z3328⟩,⟨⟨(R u90 Z478 90),Z4130,(R u90 Z478 90),(R u90 Z478 90)⟩,(R Z1494 u89 89),Z2388,Z3525⟩,⟨(R u7 Z714 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2710 37),Z3762⟩,⟨(R u50 Z877 50),(R u101 (R u71 Z1997 71) 101),(R (R Z2885 u52 52) u64 64),Z3918⟩⟩,⟨⟨⟨Z267,Z4056,Z267,Z267⟩,Z1194,(R u37 Z2296 37),Z3384⟩,⟨⟨Z548,Z4152,Z548,Z548⟩,(R u90 Z1538 90),Z2427,Z3617⟩,⟨Z759,(R (R Z1843 u44 44) u52 52),(R u50 Z2766 50),Z3823⟩,⟨(R (R Z964 u84 84) u91 91),Z2048,(R u124 Z3098 124),Z3938⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1229 u84 84),Z2343,Z3434⟩,⟨Z599,Z1595,(R Z2485 u128 128),Z3663⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),(R Z2802 u114 114),Z3861⟩,⟨(R Z1046 u5 5),Z2117,Z3158,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3987 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1115,Z2201,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4114,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2371,Z3501⟩,⟨Z690,Z1712,(R u113 Z2623 113),Z3733⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z2841,Z3898⟩⟩,⟨⟨⟨Z158,Z4008,Z158,Z158⟩,(R u71 Z1165 71),Z2260,Z3335⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4135,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1498 u89 89) u125 125),Z2395,Z3572⟩,⟨(R Z728 u31 31),Z1788,(R u101 Z2736 101),Z3776⟩,⟨(R u90 Z895 90),Z2022,Z2892,Z3922⟩⟩,⟨⟨⟨Z293,Z4061,Z293,Z293⟩,Z1199,(R u101 Z2317 101),Z3390⟩,⟨⟨(R Z568 u44 44),Z4163,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1542,Z2435,Z3632⟩,⟨Z768,Z1849,(R u50 Z2771 50),Z3827⟩,⟨Z982,Z2054,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z3944⟩⟩,⟨⟨⟨Z334,Z4085,Z334,Z334⟩,(R u57 (R u27 Z1250 27) 57),Z2347,Z3443⟩,⟨(R Z621 u5 5),Z1606,(R u121 (R u113 Z2529 113) 121),Z3689⟩,⟨Z794,(R u101 Z1895 101),Z2807,Z3874⟩,⟨Z1054,(R (R Z2138 u44 44) u58 58),(R (R Z3183 u30 30) u58 58),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3991 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1125,(R Z2218 u105 105),Z3317⟩,⟨⟨Z441,Z4118,Z441,Z441⟩,(R u124 (R u90 Z1436 90) 124),Z2375,Z3509⟩,⟨Z699,Z1727,(R Z2645 u123 123),Z3754⟩,⟨(R u65 Z843 65),(R u101 Z1940 101),Z2858,Z3902⟩⟩,⟨⟨⟨Z163,Z4013,Z163,Z163⟩,(R u71 Z1175 71),(R u124 Z2265 124),Z3341⟩,⟨⟨(R u27 Z503 27),Z4140,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1530,Z2408,Z3578⟩,⟨(R u71 Z740 71),(R Z1814 u97 97),Z2753,Z3783⟩,⟨Z921,Z2027,(R Z2907 u128 128),Z3926⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4067,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1205,Z2332,Z3405⟩,⟨(R (R Z572 u28 28) u44 44),Z1546,(R (R Z2458 u44 44) u64 64),Z3651⟩,⟨Z772,Z1861,Z2783,Z3831⟩,⟨(R (R Z994 u28 28) u52 52),Z2059,(R u57 Z3110 57),Z3949⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u90 Z1326 90),Z2353,Z3452⟩,⟨(R (R Z646 u69 69) u73 73),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3707⟩,⟨Z799,Z1905,Z2813,Z3878⟩,⟨(R Z1075 u69 69),Z2156,(R (R (R Z3206 u122 122) u125 125) u128 128),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1098 u30 30),(R (R Z2168 u105 105) u122 122),Z3211⟩,⟨⟨(R u71 Z363 71),Z4105,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2362,Z3469⟩,⟨Z670,(R Z1655 u128 128),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩,⟨Z805,(R u37 Z1910 37),Z2824,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3998 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1135 7),Z2250,Z3324⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R (R Z1470 u30 30) u31 31),Z2383,Z3517⟩,⟨Z705,Z1734,(R (R Z2696 u84 84) u114 114),Z3759⟩,⟨(R u50 Z868 50),(R u37 (R u7 Z1973 7) 37),(R Z2882 u52 52),Z3913⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,Z1189,Z2276,Z3375⟩,⟨⟨(R Z544 u91 91),Z4148,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1535,Z2418,Z3614⟩,⟨(R u71 Z749 71),Z1831,Z2762,Z3791⟩,⟨(R u27 Z932 27),Z2033,(R u57 Z2925 57),Z3935⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4072,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1223,Z2340,Z3427⟩,⟨Z594,Z1588,Z2472,Z3658⟩,⟨Z777,Z1869,Z2799,Z3840⟩,⟨Z1027,(R u57 Z2074 57),(R u57 Z3118 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3983 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1108,(R (R Z2193 u44 44) u59 59),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4110,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u27 Z1362 27) u28 28) u31 31),Z2368,Z3479⟩,⟨Z683,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3721⟩,⟨Z809,(R u101 Z1932 101),Z2833,Z3895⟩⟩,⟨⟨⟨Z155,Z4005,Z155,Z155⟩,(R u7 Z1148 7),(R u124 Z2255 124),Z3330⟩,⟨⟨Z479,Z4131,Z479,Z479⟩,(R (R Z1495 u89 89) u125 125),Z2389,Z3528⟩,⟨(R u7 Z716 7),Z1765,(R u37 Z2716 37),Z3763⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z1999 71) 101),Z2886,Z3919⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4057,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1195,Z2299,Z3385⟩,⟨⟨Z551,Z4158,Z551,Z551⟩,(R u90 Z1539 90),Z2430,Z3618⟩,⟨Z761,(R (R Z1844 u44 44) u52 52),Z2767,Z3824⟩,⟨Z971,Z2049,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z3939⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4078,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1231 u84 84),Z2344,Z3436⟩,⟨Z602,(R Z1600 u91 91),(R Z2486 u128 128),Z3665⟩,⟨Z787,(R u101 Z1889 101),(R Z2804 u114 114),Z3866⟩,⟨(R Z1049 u5 5),Z2122,(R (R Z3179 u58 58) u64 64),(R Z3960 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3988 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1117,Z2203,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2372,Z3503⟩,⟨Z691,Z1723,Z2626,Z3746⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),Z2850,(R Z3899 u84 84)⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,(R u71 Z1169 71),(R u124 Z2261 124),Z3337⟩,⟨⟨Z493,Z4136,Z493,Z493⟩,(R u90 Z1527 90),Z2398,Z3574⟩,⟨(R u71 Z733 71),Z1791,(R u113 (R u101 Z2738 101) 113),Z3778⟩,⟨(R (R (R Z913 u66 66) u84 84) u114 114),Z2023,Z2897,Z3923⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4063,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1200,(R (R Z2325 u105 105) u125 125),Z3395⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4164,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u90 Z1543 90),Z2437,Z3635⟩,⟨Z769,Z1850,(R u50 Z2772 50),Z3828⟩,⟨(R Z991 u28 28),Z2055,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z3945⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4087,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 (R u27 Z1251 27) 57),Z2348,Z3445⟩,⟨(R Z625 u5 5),(R (R (R Z1627 u28 28) u30 30) u31 31),(R u121 (R u113 Z2532 113) 121),Z3690⟩,⟨Z796,(R u101 Z1896 101),Z2808,Z3875⟩,⟨Z1056,(R (R Z2140 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3992 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨⟨Z444,Z4119,Z444,Z444⟩,(R u124 Z1439 124),Z2377,Z3510⟩,⟨Z701,(R u50 Z1728 50),(R u124 Z2678 124),Z3755⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1941 101),Z2859,Z3907⟩⟩,⟨⟨⟨Z164,Z4015,Z164,Z164⟩,Z1182,(R u124 Z2266 124),Z3351⟩,⟨⟨(R u27 Z509 27),Z4142,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u90 Z1531 90),Z2409,Z3579⟩,⟨(R u71 Z742 71),(R Z1817 u97 97),(R u50 Z2754 50),Z3784⟩,⟨(R u27 Z922 27),Z2028,(R Z2909 u128 128),Z3929⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4068,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1210,Z2333,Z3408⟩,⟨Z573,Z1550,(R (R Z2460 u44 44) u64 64),Z3652⟩,⟨Z773,Z1865,Z2788,Z3832⟩,⟨(R (R Z995 u28 28) u52 52),Z2060,(R u57 Z3111 57),Z3950⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u90 Z1328 90),Z2356,Z3458⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3708⟩,⟨Z800,(R u37 Z1906 37),Z2815,Z3879⟩,⟨Z1076,(R (R Z2164 u105 105) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128),Z3971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2259824 ok2259824)
