import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 10872832132) (lf 128107668906181) (lf 100067101294636) (lf 10872832132)) (node (lf 10671579283) (lf 15772459235) (lf 10671579283) (lf 10671579283)) (node (lf 468400752277372936) (lf 139104396091627) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 132503030833297) (lf 17114783959) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 11342585993) (lf 1513271053890756624) (lf 131953610063926) (lf 11342585993)) (node (lf 53330676293663) (lf 64878568865895) (lf 53330676293663) (lf 53330676293663)) (node (lf 11745452195) (lf 9298240007367613317292) (lf 11745452195) (lf 11745452195)) (node (lf 1499191) (lf 17114718431) (lf 1499191) (lf 1499191))) (node (node (lf 5435957257) (lf 122610110881943) (lf 1884262) (lf 5435957257)) (node (lf 12013838499) (lf 7584161893) (lf 12013838499) (lf 12013838499)) (node (lf 3288719399) (lf 1974385) (lf 3288719399) (lf 3288719399)) (node (lf 105565532897448) (lf 3350935) (lf 105565532897448) (lf 105565532897448))) (node (node (lf 118209782145171) (lf 1024097) (lf 125359358771296) (lf 118209782145171)) (node (lf 56628540203047) (lf 132506789388489) (lf 56628540203047) (lf 56628540203047)) (node (lf 35737416605713) (lf 1859795) (lf 35737416605713) (lf 35737416605713)) (node (lf 12953526449) (lf 3252619) (lf 12953526449) (lf 12953526449)))) (node (node (node (lf 11074117765) (lf 8560262142083443769480) (lf 125355869110316) (lf 11074117765)) (node (lf 10738679948) (lf 7248609381) (lf 10738679948) (lf 10738679948)) (node (lf 101716168335497) (lf 139104127639725) (lf 101716168335497) (lf 101716168335497)) (node (lf 132504104607889) (lf 16577650871) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 9731940485) (lf 132505178546321) (lf 109964048269376) (lf 9731940485)) (node (lf 12953329823) (lf 64878568857638) (lf 12953329823) (lf 12953329823)) (node (lf 1417261) (lf 69826438291503) (lf 1417261) (lf 1417261)) (node (lf 100617327796375) (lf 17114833089) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 14161240211) (lf 9076798002144061571222) (lf 117661166649416) (lf 14161240211)) (node (lf 55528357437477) (lf 7047258153) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449600047) (lf 16175194349) (lf 7449600047) (lf 7449600047)) (node (lf 1392794) (lf 3326223) (lf 1392794) (lf 1392794))) (node (node (lf 14563942551) (lf 123710025195735) (lf 126459138850916) (lf 14563942551)) (node (lf 127004935774371) (lf 16040960235) (lf 127004935774371) (lf 127004935774371)) (node (lf 62125695639569) (lf 16980549861) (lf 62125695639569) (lf 62125695639569)) (node (lf 125907571875973) (lf 94569274638376) (lf 125907571875973) (lf 125907571875973)))) (node (node (node (lf 1122313) (lf 15705260236) (lf 139649520484396) (lf 1122313)) (node (lf 4228128799) (lf 9003074085041039229124) (lf 4228128799) (lf 4228128799)) (node (lf 8560081976655523119240) (lf 139104396091597) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 450611) (lf 8389607532) (lf 450611) (lf 450611))) (node (node (lf 13758734477) (lf 14698569875) (lf 126456722931776) (lf 13758734477)) (node (lf 1581217) (lf 9076843046387410583718) (lf 1581217) (lf 1581217)) (node (lf 97318390292621) (lf 140203907735783) (lf 97318390292621) (lf 97318390292621)) (node (lf 1107986675685277846) (lf 16980517089) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 152837887868951) (lf 123709622509769) (lf 138551887888456) (lf 152837887868951)) (node (lf 125905424130211) (lf 62129453998121) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040452263) (lf 1007667) (lf 16040452263) (lf 16040452263)) (node (lf 69823350956079) (lf 3211559) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 118757994446984) (lf 140202699579551) (lf 131956831289446) (lf 118757994446984)) (node (lf 127005875298467) (lf 1071986469458690218) (lf 127005875298467) (lf 127005875298467)) (node (lf 132503030849709) (lf 974935) (lf 132503030849709) (lf 132503030849709)) (node (lf 14362935495) (lf 109962437656616) (lf 14362935495) (lf 14362935495)))) (node (node (node (lf 110510650499205) (lf 13758931085) (lf 117659958689846) (lf 110510650499205)) (node (lf 14966579355) (lf 9003074083391570215076) (lf 14966579355) (lf 14966579355)) (node (lf 1400875) (lf 139104127590573) (lf 1400875) (lf 1400875)) (node (lf 1466531) (lf 69826438225983) (lf 1466531) (lf 1466531))) (node (node (lf 1433745) (lf 64877494984726) (lf 1638472) (lf 1433745)) (node (lf 15101075617) (lf 7047274597) (lf 15101075617) (lf 15101075617)) (node (lf 792728653582860428) (lf 140203773485231) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 106115288719529) (lf 139654890127584) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 12282224791) (lf 123159866687688) (lf 126458199326806) (lf 12282224791)) (node (lf 125905424130181) (lf 128108608659625) (lf 125905424130181) (lf 125905424130181)) (node (lf 35737416622121) (lf 2007251) (lf 35737416622121) (lf 35737416622121)) (node (lf 1581121) (lf 3277119) (lf 1581121) (lf 1581121))) (node (node (lf 118759605141640) (lf 6510338081) (lf 139654083887216) (lf 118759605141640)) (node (lf 1384489) (lf 68727060930605) (lf 1384489) (lf 1384489)) (node (lf 106114751766697) (lf 8523800631) (lf 106114751766697) (lf 106114751766697)) (node (lf 6979977289) (lf 126455112319016) (lf 6979977289) (lf 6979977289))))) (node (node (node (node (lf 9463472261) (lf 8560262142083443769540) (lf 105564659515436) (lf 9463472261)) (node (lf 14698143899) (lf 15772475619) (lf 14698143899) (lf 14698143899)) (node (lf 468400752277356552) (lf 132507057873069) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 106114751733905) (lf 17114783927) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 13490069641) (lf 114912724066449) (lf 138550679928886) (lf 13490069641)) (node (lf 53330676293649) (lf 531485236149411878) (lf 53330676293649) (lf 53330676293649)) (node (lf 15772016811) (lf 1957999) (lf 15772016811) (lf 15772016811)) (node (lf 531458844581576742) (lf 140204243271902) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 3288604689) (lf 122609976533143) (lf 1966192) (lf 3288604689)) (node (lf 11476983971) (lf 62129454227529) (lf 11476983971) (lf 11476983971)) (node (lf 7449485359) (lf 508967238281003056) (lf 7449485359) (lf 7449485359)) (node (lf 12013887643) (lf 3162383) (lf 12013887643) (lf 12013887643))) (node (node (lf 118209782210711) (lf 1826911) (lf 126458870415456) (lf 118209782210711)) (node (lf 1324087980348211239) (lf 132506789388457) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 62126769446957) (lf 1859763) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115221553312) (lf 3187075) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 13221601413) (lf 8560262142083443753096) (lf 126455380754476) (lf 13221601413)) (node (lf 1261708) (lf 59380608049188) (lf 1261708) (lf 1261708)) (node (lf 128105521225897) (lf 139104396091621) (lf 128105521225897) (lf 128105521225897)) (node (lf 8855301943827497320616) (lf 8523849851) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 11611021453) (lf 1080987069898653840) (lf 117660629778496) (lf 11611021453)) (node (lf 12953329823) (lf 131407143297191) (lf 12953329823) (lf 12953329823)) (node (lf 216197523944275980) (lf 132507192090855) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 135801968320663) (lf 17114734817) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 945853788618670227) (lf 9076770979996205891734) (lf 123158724870216) (lf 945853788618670227)) (node (lf 6778331173) (lf 57731139051561) (lf 6778331173) (lf 6778331173)) (node (lf 16040468655) (lf 16175194345) (lf 16040468655) (lf 16040468655)) (node (lf 35738356211759) (lf 3277079) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 14564139169) (lf 140202833862871) (lf 131956697071716) (lf 14564139169)) (node (lf 100617059377319) (lf 15906726115) (lf 100617059377319) (lf 100617059377319)) (node (lf 91882494582086001678942224) (lf 2023543) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 125907840311429) (lf 100066832859176) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 40134926016521) (lf 14027432133) (lf 105565330604086) (lf 40134926016521)) (node (lf 6375612447) (lf 9003074085041039229092) (lf 6375612447) (lf 6375612447)) (node (lf 8560118005452542083208) (lf 139104396091565) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1499315) (lf 16980541676) (lf 1499315) (lf 1499315))) (node (node (lf 918828891648401540) (lf 119861130453138) (lf 131954281152576) (lf 918828891648401540)) (node (lf 1843361) (lf 9076870067985174806694) (lf 1843361) (lf 1843361)) (node (lf 95119232770189) (lf 132507192058031) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076626847213796245654) (lf 16980517057) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10671546515) (lf 15101272279) (lf 139651399532616) (lf 10671546515)) (node (lf 125905692565667) (lf 7047028777) (lf 125905692565667) (lf 125905692565667)) (node (lf 1071953480082866342) (lf 8188248114) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 69823350956063) (lf 3227943) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 118759605141654) (lf 1144037465621479582) (lf 138553901154406) (lf 118759605141654)) (node (lf 127005875364007) (lf 1941613) (lf 127005875364007) (lf 127005875364007)) (node (lf 106114751783081) (lf 974903) (lf 106114751783081) (lf 106114751783081)) (node (lf 15436677319) (lf 117659019165736) (lf 15436677319) (lf 15436677319)))) (node (node (node (lf 11342520453) (lf 1062963875027648652) (lf 123157516910646) (lf 11342520453)) (node (lf 14966579351) (lf 9003074085041038983332) (lf 14966579351) (lf 14966579351)) (node (lf 11745468587) (lf 139104127393965) (lf 11745468587) (lf 11745468587)) (node (lf 1466515) (lf 572024230805094494) (lf 1466515) (lf 1466515))) (node (node (lf 11678236816) (lf 7919558678) (lf 1753174) (lf 11678236816)) (node (lf 12953329809) (lf 57731273498697) (lf 12953329809) (lf 12953329809)) (node (lf 1062946280693907620) (lf 140203773452463) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12953526455) (lf 139654890127552) (lf 12953526455) (lf 12953526455))) (node (node (lf 14429708439) (lf 14967070875) (lf 131955757547606) (lf 14429708439)) (node (lf 1368103) (lf 132506789404873) (lf 1368103) (lf 1368103)) (node (lf 62126769446959) (lf 2007219) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362584112) (lf 3178833) (lf 4362584112) (lf 4362584112))) (node (node (lf 1302683) (lf 53332622835744) (lf 139654889193596) (lf 1302683)) (node (lf 26940786663461) (lf 68726792429613) (lf 26940786663461) (lf 26940786663461)) (node (lf 97318390276241) (lf 7986798679) (lf 97318390276241) (lf 97318390276241)) (node (lf 57179973951496) (lf 131952670539816) (lf 57179973951496) (lf 57179973951496))))) (node (node (node (node (lf 11074084997) (lf 8560226109437932765320) (lf 1409068) (lf 11074084997)) (node (lf 10738679948) (lf 15504007331) (lf 10738679948) (lf 10738679948)) (node (lf 92919941079177) (lf 139104127639781) (lf 92919941079177) (lf 92919941079177)) (node (lf 132504104607913) (lf 16577781975) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 13490266249) (lf 132506252353741) (lf 139650191573046) (lf 13490266249)) (node (lf 1297089471455674384) (lf 64878166204454) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15771984035) (lf 69826572574823) (lf 15771984035) (lf 15771984035)) (node (lf 531458844581576726) (lf 17114833137) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 5436088337) (lf 9076798002144061571270) (lf 2064508) (lf 5436088337)) (node (lf 1351717) (lf 62129454227497) (lf 1351717) (lf 1351717)) (node (lf 4228243499) (lf 508967238012370992) (lf 4228243499) (lf 4228243499)) (node (lf 1458346) (lf 3244303) (lf 1458346) (lf 1458346))) (node (node (lf 963870386419851410) (lf 69825498701911) (lf 131956428636256) (lf 963870386419851410)) (node (lf 1324114369164197927) (lf 128108474212521) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 35737416572945) (lf 1728691) (lf 35737416572945) (lf 35737416572945)) (node (lf 125907840344261) (lf 3219847) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 13221798021) (lf 1925325) (lf 131952938975276) (lf 13221798021)) (node (lf 1310860) (lf 6980149284) (lf 1310860) (lf 1310860)) (node (lf 6789194545579406164104) (lf 132507057823949) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8855301943827363070096) (lf 207816154382459) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 11610988677) (lf 14698602707) (lf 123158187999296) (lf 11610988677)) (node (lf 15100813471) (lf 9076870068535266394310) (lf 15100813471) (lf 15100813471)) (node (lf 3984712917445207425036) (lf 140203907735787) (lf 3984712917445207425036) (lf 3984712917445207425036)) (node (lf 828762948696850582) (lf 17114734785) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1237015) (lf 9076798002144061472918) (lf 126457259802696) (lf 1237015)) (node (lf 6778363941) (lf 7584161865) (lf 6778363941) (lf 6778363941)) (node (lf 11745452199) (lf 1007735) (lf 11745452199) (lf 11745452199)) (node (lf 35738356211743) (lf 3178785) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 14564139145) (lf 140202699612375) (lf 138553766936676) (lf 14564139145)) (node (lf 127005338443943) (lf 15906726059) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524526761) (lf 1040503) (lf 97318524526761) (lf 97318524526761)) (node (lf 112163609419908) (lf 105564391079976) (lf 112163609419908) (lf 112163609419908)))) (node (node (node (lf 9731907717) (lf 15906513101) (lf 1490998) (lf 9731907717)) (node (lf 4228112407) (lf 8707908163813707907236) (lf 4228112407) (lf 4228112407)) (node (lf 8560118009301034123400) (lf 132507057627309) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12282388643) (lf 2089087) (lf 12282388643) (lf 12282388643))) (node (node (lf 148437157003280) (lf 1761367) (lf 138551351017536) (lf 148437157003280)) (node (lf 12953329809) (lf 1908841) (lf 12953329809) (lf 12953329809)) (node (lf 130303739125901) (lf 140203773485287) (lf 130303739125901) (lf 130303739125901)) (node (lf 1107986675685179542) (lf 16980385985) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 12282159251) (lf 14564384969) (lf 123159664394326) (lf 12282159251)) (node (lf 95119098552453) (lf 132506789404901) (lf 95119098552453) (lf 95119098552453)) (node (lf 1450033) (lf 2023669) (lf 1450033) (lf 1450033)) (node (lf 11732696719620923834398) (lf 3260711) (lf 11732696719620923834398) (lf 11732696719620923834398))) (node (node (lf 118759605059720) (lf 1144036915530088606) (lf 139653412798566) (lf 118759605059720)) (node (lf 1035923583082487970) (lf 68727060930661) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 132503030849705) (lf 8523800679) (lf 132503030849705) (lf 132503030849705)) (node (lf 15436792007) (lf 123156577386536) (lf 15436792007) (lf 15436792007)))) (node (node (node (lf 13490004101) (lf 1712209) (lf 125356540198966) (lf 13490004101)) (node (lf 999887088878043286) (lf 1892455) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11611234467) (lf 9298240007368016167084) (lf 11611234467) (lf 11611234467)) (node (lf 417829) (lf 572024230805094462) (lf 417829) (lf 417829))) (node (node (lf 1187857) (lf 119311441748167) (lf 1835104) (lf 1187857)) (node (lf 15100813457) (lf 7584161895) (lf 15100813457) (lf 15100813457)) (node (lf 1062946280693907596) (lf 1080995317913796782) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12416639145) (lf 139654084690112) (lf 12416639145) (lf 12416639145))) (node (node (lf 14429905047) (lf 14698569883) (lf 138552827412566) (lf 14429905047)) (node (lf 56628003282983) (lf 132506789404841) (lf 56628003282983) (lf 56628003282983)) (node (lf 35737416605737) (lf 2023635) (lf 35737416605737) (lf 35737416605737)) (node (lf 4362584096) (lf 3195245) (lf 4362584096) (lf 4362584096))) (node (node (lf 1269907) (lf 1013431976446263456) (lf 1269907) (lf 1269907)) (node (lf 216195324652584968) (lf 1639378441399468076) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 132503030833321) (lf 7986798647) (lf 132503030833321) (lf 132503030833321)) (node (lf 6979919880) (lf 138549740404776) (lf 6979919880) (lf 6979919880))))) (node (node (node (node (lf 13221568645) (lf 8560262138234951729288) (lf 117659287601196) (lf 13221568645)) (node (lf 1310874) (lf 1876069) (lf 1310874) (lf 1310874)) (node (lf 97318121824393) (lf 130307900350637) (lf 97318121824393) (lf 97318121824393)) (node (lf 132503030800529) (lf 16577781943) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 1155085) (lf 132506252353737) (lf 1572928) (lf 1155085)) (node (lf 1319071) (lf 531485236149411878) (lf 1319071) (lf 1319071)) (node (lf 1053937981860438178) (lf 62129856897071) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 531454995955236886) (lf 17114833121) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 10403111059) (lf 8191327264458147414166) (lf 2080894) (lf 10403111059)) (node (lf 3020234789) (lf 7047258185) (lf 3020234789) (lf 3020234789)) (node (lf 4228243495) (lf 508966138500743216) (lf 4228243495) (lf 4228243495)) (node (lf 1458330) (lf 3260687) (lf 1458330) (lf 1458330))) (node (node (lf 10805764233) (lf 69825364418591) (lf 139653010145376) (lf 10805764233)) (node (lf 100616656707747) (lf 132506789159081) (lf 100616656707747) (lf 100616656707747)) (node (lf 62126769446953) (lf 1108019663920054450) (lf 62126769446953) (lf 62126769446953)) (node (lf 112713432342661) (lf 3342715) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 882795696314450053) (lf 1925339) (lf 138550008840236) (lf 882795696314450053)) (node (lf 2214846487) (lf 59380608049188) (lf 2214846487) (lf 2214846487)) (node (lf 8560118009301034123428) (lf 132507057823917) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1466419) (lf 2072701) (lf 1466419) (lf 1466419))) (node (node (lf 13758472325) (lf 14430134419) (lf 125357211287616) (lf 13758472325)) (node (lf 1319057) (lf 9076870068535266394278) (lf 1319057) (lf 1319057)) (node (lf 486415151055323148) (lf 132507192090799) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 1107986675685277862) (lf 17114603713) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 152835740385303) (lf 9076798001593970114710) (lf 131954818023496) (lf 152835740385303)) (node (lf 95119098552483) (lf 7584161833) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040452267) (lf 974899) (lf 16040452267) (lf 16040452267)) (node (lf 69823350956087) (lf 3277089) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 101165808402568) (lf 122610245099679) (lf 139653278580836) (lf 101165808402568)) (node (lf 127005875314855) (lf 16040943787) (lf 127005875314855) (lf 127005875314855)) (node (lf 106114751783085) (lf 974951) (lf 106114751783085) (lf 106114751783085)) (node (lf 127008023060679) (lf 1376296) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 92918464454789) (lf 15906480325) (lf 109963377180726) (lf 92918464454789)) (node (lf 10671579287) (lf 9003056068993060733092) (lf 10671579287) (lf 10671579287)) (node (lf 8560118009301034107016) (lf 139104127590605) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12282388627) (lf 69827243663455) (lf 12282388627) (lf 12282388627))) (node (node (lf 1302673) (lf 7919616087) (lf 139650862661696) (lf 1302673)) (node (lf 15100813457) (lf 62129454243941) (lf 15100813457) (lf 15100813457)) (node (lf 130304007577741) (lf 131407411994799) (lf 130304007577741) (lf 130304007577741)) (node (lf 1107986125593821334) (lf 16175079617) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 14429642899) (lf 15101272265) (lf 125358687682646) (lf 14429642899)) (node (lf 125905692598437) (lf 128108608659657) (lf 125905692598437) (lf 125905692598437)) (node (lf 35737416622125) (lf 2007267) (lf 35737416622125) (lf 35737416622125)) (node (lf 11732696719070564040734) (lf 3260721) (lf 11732696719070564040734) (lf 11732696719070564040734))) (node (node (lf 972878685320429704) (lf 1843297) (lf 138554572243056) (lf 972878685320429704)) (node (lf 1035927981531652258) (lf 62129722662957) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 132504104607919) (lf 8523800663) (lf 132504104607919) (lf 132504104607919)) (node (lf 1646665) (lf 125355600674856) (lf 1646665) (lf 1646665)))) (node (node (node (lf 110512261111941) (lf 62128917192777) (lf 126456051843126) (lf 110512261111941)) (node (lf 1318945) (lf 61029942616103) (lf 1318945) (lf 1318945)) (node (lf 15772000427) (lf 8855504637150434525356) (lf 15772000427) (lf 15772000427)) (node (lf 409636) (lf 572024230804963390) (lf 409636) (lf 409636))) (node (node (lf 2214731785) (lf 122610110881991) (lf 1867876) (lf 2214731785)) (node (lf 11208532131) (lf 7047274537) (lf 11208532131) (lf 11208532131)) (node (lf 1062946280693858444) (lf 1144046262788374702) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12953526441) (lf 138554573062336) (lf 12953526441) (lf 12953526441))) (node (node (lf 100615985488019) (lf 122060489244826) (lf 139652339056726) (lf 100615985488019)) (node (lf 56628540153895) (lf 128108608430249) (lf 56628540153895) (lf 56628540153895)) (node (lf 62125695672361) (lf 2023603) (lf 62125695672361) (lf 62125695672361)) (node (lf 4362469408) (lf 3285391) (lf 4362469408) (lf 4362469408))) (node (node (lf 1794203) (lf 15504023779) (lf 1794203) (lf 1794203)) (node (lf 468400752277372964) (lf 132507057873125) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 106114751766673) (lf 17114783975) (lf 106114751766673) (lf 106114751766673)) (node (lf 128106595147973) (lf 139649252048936) (lf 128106595147973) (lf 128106595147973))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xada277c27f09dd12b61b484ac89470b6c251429186160a421f3c36907cd14be184852e8a4f0c1429645198a32149a0d6c283035914de0468087005a01f400042bb84ae14da14dc0c301e9085615d828c803f0b940f4801f042a0a6a2aac193035d060606a818089af0b9426b455385be0aba2a8c2f908d9093e1b281a9049d018e031803a8a9f064c28b454d85760a922a5c265046d1526026823a85170bdc066828a802f05ec00b80d5022d13860ca84e0803f007c0f482048a8f0be4266432986ea0744194839c856f007c115c0d9022d085610a822a85170adc145405f832e00ec02f81b08a8b0654000454381b2034400044d38802031c1f54391833e0d441c844ab870e134a1e9c1bd09550f161e983c48a0f03bc1c381bd035d06ce0d9836507010a4616a827f06d20a42188c311072502a605a80a889470cac14184b080a7014c03740a9815200ea0f6c00b043207b21d0c2d50a0d0de60f783a08347073c1bc84a281f706440ed81a301f6067a04dc1650146077a032c09b00c90aa606d82a8851f032c14742a781b60a9a2a0c195070e03c40db427b843e09ea281c24b0a060d94031453f843e0b441a2453d85ee0d0a256c2e3095904ce0cc8132827f066c09f418786f214f20bac18702e914f60c881cf034914ee0c981b08a73032c1464537844e082a269c1bb035e06c407984d2895306540cb8000855b018411784a883cb0dac1b6837109d6114c22f827f044e09440f782ad04d2080c19581e5042105660ac81d103b514d6016808c8a6709fc16b82928a6300b4007421b8062086a295c52d0a5514be18d82108a5b0c5c108452b88d60c44108451986261462294c3710471149e206830b081114960af81670805148e0b381de8a3b059c0ed4519863211aa288c15501fd13ee27d8437074a10ca27dc3a9076611e226fc31906d20e4a260c09101260e7a1f3c305072504be08c812e87cb031c28e43e3804e02321d0c24704960e841b082ac86bb05740ed41ad86fe0cd41564047812e011c032410981b6069c0268071021201ca08ec1bb02f2078c0b784f700b204720bcc17906b904760c981ad03620e1c0e2811d01e90f8601d807b03910f7609e830304210f4e1f083d287870f941ee403587c600d21c6c3e7071900d61e18034878b0f1401a449585ae1252259c1bd096512fe1bf851081af0b6406b44bb85720a2a177c193097d053e0a782ee89630e140f782ac894b07bc27d43c787960f1c01a43df87060e8a118c0ed02a5060600b810c82e312940db413f80fa071a09dc18102e200ea09ac0db034d04ce08e81c480571434099802b027600b409a85188277022425d8138805704fc015813a82670234099802d0a3104ee09f813b09be00b408d811d023e12c401d8001042201ec029823100950f5e12b822704f90f3e1eb83df079d018e1c4806303610a560c98294879b064c260435d837e078a126c03507860f8c1e64247848e0d741264521870a07bc126451f809a01ca1ecc01100e107560ea83d900690f1e1ef83c6884b0db4212451d81961022246c191091910661b883730831146e0c8848a8a3312c40e24295823e071206bc0d704fe0a52259c1b1035e0164259451781d606ba226c2bd059a1132275c36d09d512561c281ef04fe0ab412683230929145606384f8893f060c24f435780ba01da14dc29b06ae0a52289c21f068d1446076833b055d135e00f84d68a0f09fc28342ef85de049a287c38b073d1436015850c898b0d6c26084c50a1b02bc046450b8282068a284c0250229141e1bf8331055914160dc84a08a07092c126822d04e5140606582c5020513fe06d81b689fb06440d344fb804a081a27cc191033d13de0bf816f007513d60b181de89e705740ef449b819a126a278c0ef035d13be16a8292884b0dcc21242c385860a3a276c05d036113ae1b7847489d301740de81b089cf05540f144e582c6027c0ef44e380ce0432270c0e7035d137e018813e825b0bdc096421783d20a5a003c0d902260a4c14b8217000e07b205ec0ad0179137613f838503de0b5c158448d86fa123226dc2d9021d075e01a81d707b30f1c1ef83d889b30bd41c844d781b2044a134c26909ab08b412244d380b200ea268c191034906260c8848e82eb05d401d4177831205dc01d44cf80ba07bc12541f183ea0b7c0f844cd87160e42265c09904b609ca020c1fd008207e2099c13302360234264c0af098f029c01d44c586b600ac26044c382da043225cc2570971130625e84bf8236071225dc11b097505ce0b981e2897b071c25dc07b007512e60598070896f064c24944b5822a02fc08b44b381d600ea258c19b03320002257c0d1022512b61858292895703bc08944a983de0e1412544a787160bec1c844a585560e8a251c1910345128607581b5835a0d7c0da449f82e600ea1c0c38104910616160828c82fb06140bc817d08650616201818508191276113820889370ae414643d587be0f5224cc1cf03b5125e13f82d9055d1256131839a817b02f401d449380f6071a1e4c02b027d0f0601a83c107911246063819e891f03340cf448d81be068a245c0cb033d12261188366822305540884487819a0a2a242c2dd01de0452151c0df0545120e20f82bd084112062408469057a11aa240c2c1057211c223fc41d0582108223ec16303b5) (ReplayFast.packedGroup 6 0x102c09983cd007203d2003c37301a6006400383ab08420dcc00380d300320d0400883a70aed00461b9800706d6034c20c801107d6060420b82cd0032094c135827f05b212fc05e819504f9001e00c80d306d60524077800704d601740de82530365052600c801101a60dc41b583f300ba09ac1298170828f01f4025401986e6052400c8146829305240fe80068293006400883fd04c20fd2003c37100220fcc0de80d306d6001c2ba845b00b212e40108484803300641b9841b06e60dac069841900220fac0c08417074a0524210847f043d060612a81ef004a0b7c25281ad0412084c108826d09a905261d2842106f2060420b40198292017400880d30aea0e941fd83f500320fdc16081b1043e0fc20d8c05d0a82034c1b58255041a0ab42908365000209c40db801d01e609ec01d40198022034c1d2805d0aea0fec00c83f103030b3410f401984aa00620a4c38f01a60dc42b6845b000f0dc400883f301de06f4069836b0aea06bc270805500b20d8c1ad80010972001c0c08457080e03c616082f7090d004607880d3075e05241b9814701e2034c1b581bb051a01740d881b503ca0d9406d83ad041a113c037801109ce0402146c3710292117413084548293034c1d480f181e20b54129842705aa03c407c830f02920a3412a8261059505261878373028e10f4078830f05aa0954069814904c211dc19883a1047e0f7a0a4c37306da148c05080a30a3a0984228853f0292075a187c2d501e20dcc1c0834f04aa0c3a146c46104aa0a34225434f87020d3c0cf857307c90e061b4828701a60e3c16a80f1069e0954212819f09220314215843d063310e410fc21f03f10c3e20e828d082d03c61b980f1082a0dac06982d504d601740b8c381048e0d940b842d586e210ea0a3c559083503c60a380f106e60d3c187805d069e067c24880cb081204cc09f82d500010c3e245841c828f0f14078c0f1085a051c10ec2610869051e10e80f1085a034c1b98413003210a41b684fb06d20b4c10f839305e60c64292834681e30dcc078841b0ab203e41b9834f033e137c26940f1843a10f4069843700ba0a1c1b9836f069e0dac0a380f106b20924138819f09220984062830f081e11dc09d83c9079903c6143834f033e124413080c5061e13bc23b401980ba07bc10682ad05ae137429081ad045a03cc0788271000200ec00c8210886f10f41b4838f00ba0a1c1b9836f069e051c0cf8491018a10ae18784ef081b137c2064425874a113a0a3c167059e148c04f80a1014601c400881470a390b561e68291802a09ee0578070843b0dc42158455043a08f6130845c843b034c1b8821d074a116a10ec36906e20a1c1b9836d069e148c05080a30a3a067c24881d7018a15ac0a485330a7e11220cac21d03f1034e1b8836d084a117c02e84d9084a0db41b8845f00ba065406981e5837602a407981b481a70654059827b06da119c0ca809f01a611e41b68523086d06561b6837108be109402e836b032a06ec29d419586da0dc422f842506d615f423c81fd07fe079412a825308a6119c23d858104fe0b541b48291032a03c41b3823d056107f602e857483cb0db40f281fc84f70db41b8845f084a017413d84d98aea0ffa13dc36d03fb09ec23741e586da15f423c837108be109402e82d50aea0ffc069846703ca0b4c1b6837108be109402e8071002207f2069c36d06e2117c212834f06d611ec1858369052213bc069857e852309fc185829106d213bc0068001095213622bec36d06820dc422f842500ba15d41ff857d04a60ef22c0c28d08dd11ee1b6826108f515fe24884108afb0db421b81670afa11bc1b6837108be109402e8071002214022bec36d06820d3c1dd849109be1042018c03101190de616c825503de009426e8379040e03a402b822682b7072c0ad81da890b05d424244b981de12cc01d8363067607c20ffc29903fe0a4a011c023097112be07882b081cf039c257402981b200a4007457b804600ea2bcc0af00f10b2e16583fc8a7f059c29f4577883a108c1a684208aeb06f407781b4800f0b6400344ff89fe03f2165c46d08a20a3606582cb051915ce28683cc821f03140aa810e83e30acc0f882ae8ae30c1414c456f86de0dc422c456d86e20e9422e44db832606da26cc22f06cd0f161b8834f09b1051e08081470789113e16982cf089d1366245845684f70d3c245422384c609ea105c4cb0491006600c81e70446082a141c54309b5047e141811e85b7013429d422783d20002101c2db044e080a187c519081e0c3c23b434d869a13622b5c4570632101a274c389032613a22b4c04d0369159e05881788acb041c0f14563805a022a2b0c0b103c508e61328238878b0f1407244ed871213b21e0c0a30781157e06380fe8abb06ec2adc38900ba14ea25dc0cd09750f7603d8086827b04f418a83dc8a5b0f9c29683928ab30984211455780fe0222267c3b308460edc130841a8273046c09c437d80fe071a176c2ed038902d605a832b80520232190c35b038d0c7623781cf083906c60dd81b0849b093405241a783220df406f81a6823f047c181832b05e1097e03f825e841b0e24267418d863a0834190418b831600e40c6437786ee152a26bc37b0475007e06c801e86f30dfc1bc400789ae001a267c255099d06060bd8180849f0d7c12742b785ca)) (q (ReplayFast.packedGroup 6 0x9fc00b803d0a5a07a401940fb82c6077c011834705e60bdc1c983690639039e09f80b304ee0b3c07381990002049c29a840081cf09dc09380fb0801034e069813901ba064c0ac82bd058206f427480e103ea113412b8025027e039a0acc1d303a203740ac857302c610120acc19304ee077c1268023007a0d1c25982f306aa0e4a072c369015d034e06e81390326034c0e981d1039e0392069c2cf05820fdc0e38369015e0f9c06940e583260e3c13b80e5038e01fc0ac816307d20a5410884c500d905660ef824d004600f41a382f307260da41fb82f7079a0fa2072c16703be049c011803f068a0d1c2808101064a03941e883c305f9051e283844082830e1c0d7411184ee044209cc39503b20eea088c111073d024e049824c824301f4043411182b207740498164821f007403c40f383ea03ca071c1630a79013e0d0804f0a9a0ca41e583d501c503d607a8236809f068411b823b04ce013a07ac397054103ce173849c81c30e1c27840dd872a076400640d380fe0842019c0330aad02be18b839280db0c6c1c9400d801a111a00cc4c1049900360068019083610b40e784d100da068a051c2810ae101b60ed81dd0282010c047824c802f0b6400b4019803202fa00ac01502660002028c07f0ac5006621380f301ba061c026805100da0d6c1aa835900320922036c0d301ba03d4036840480a3109c06e8051015e061c0d1804d01b604cc09f80010036035429a806b098606ca028c0dd015e101421380f300a201b627c80cd087d014611a806d021e073c02880e10145043e03682e30147073c0d181db09f2036c087406d80da028c09081cf0222038616c847d08e1028e11a8051839e077405080a3030e068c02880e1078d04861718111839e13e406281a303b6036c088411782da04e2086c19b091103ee0e281c7023601ec0d640af884e02bc1f740dd801a1052067c0a1078100560cd8014815f02bc00681cf0829005602b8014815f109c00680fb0829011603f8086804701141264015845e051a006c447087a008c00a800d03fa08f42ba804d047100360a48015001a0372033c2d90a860f4a011c015032a0434090801500460994294804d00ce02ba011c389002a06f40068067019e008c08b40e788d20b9410380e7044d0486086801502e2019e010835f037a124c01d84a100aa019c0904171871205c41328529009a02be00a81bd001a01dc057835f092607aa0b8c0f508ad049613282db0a51043600a800d0219045e22c849b080d04360de81930a9e124c01d80210af103760de80dc819f015403a4015887a0054213404b84ba08ca00ac3ef0a96005200cc4cb038d005600680150031008e1e680cf0af1006611e8193001a0e2402e80190186012c13081930046103c0998001005a0a4401d808580f60212061c05d0185005621d819309260e2402e8019024a008c01d80af00e200542a0800081bb0e2402e850309da01d40f9801d0951033e1e68133002a0002025c15d018e13cc27f809f07b1005e1b48296801b05c402580dd09d207d423a8259004a06f4104805500b200340d580170002033c2088117096a039c0ba810c822f0b9c172810d88f20a2c23740cf819e043400fc16d02f600ea00bc01f08de07fc08a811302ea035423c828b08210036012820900aa06f400684e10001003602c8025037a007c23781ff001a11e41458411002e035401d80eb0225003602c8025037a05d408a81170352003411484b283ff0b9c10084790516104406a853082e305c421e402983ba076c02181570499007e0f48029003e05d415b41b3898e0084102417182e207fa090c1c7038a01fc0908123036508260de84b703d60816057806e83ff064c06e81bd09da09620f5c4a1007505360c981c5035e053414d41ad8a1a00ea06ec0dd087905960ed81dd02ca093206ec0bf01ba109a042c0a7010903d61b4839306160ef206ec43d01ea01a402581a1035a0ffc23a80dd082207960998536835b03d402e80f2824f05741ae80c709e605640e98103007f00fc126412583260e2409281ac81bb0afc0ae835d018e13cc07f80a1014603740eb40c383260e2406181ac81eb064c07a8125838e030c0e2807f06aa04941088311077903d6025812703ca03d40da41e5836a05340e241278096049c0f281c700fe14bc1c941278096049c0f2c3550359049e03581c5038e01fc09f81b30246049a0d9c001036301841084127838a049c1768392818706dc06181c4835b06dc0e2814d01e9065e1328528832b03bc1c381bd0aa906060de80ef070e009416f83d3018a067c0c781ae809710f4025844702e309540a4c54b087503ce1bb843a81a70e4c18983bc817f098422240bd81b61442030c02f0119012e12c805d027e15040c9800100c2012a007c1eb001d0186057832a809712f4011c38701e606da00cc197045e0184105804a80230a14257400d800a00341024007800e0dbc008846309d60dac2b7825306e6107c02e826b048e07cc1d383ab08e211cc124835906ca0d8401184b3074606dc0a8834d067a03d423482e9017e07fa008c36f000e004427583a901790046003856f06de0dcc20f805d06d600440de853a8023001c1b78431002211c400c80bd84c211ca00cc007074a13aa008c00706de0fe416781670ade0dcc20f805d06d6136c06d80ff018e) (q (ReplayFast.packedGroup 6 0x6e40348063009a017402c80050182034406284d70042085422b400580b201a40318055000a0002034c069037a02c403c406380b206f408281b480b3041c0758059020e03ac05481bd00d2159403b4021837a009401080630891016605481bd00b2127c0f14107837a072c0f581e280d301a40de81e300d206f424f81cb00b2041a0acc1ab08b902b605b80ad007503a60ac80e901f9065607e819501b601340514221837e02c40f183dd093d087e074800083cf03640f3421b86160e4a10cc23506e605220dcc1b9038f03bc02740818336071c040803a83cb02c40f241a5801a082a031c3890a2e018a033c1a500aa019a103c25b040d085e16683f083570dd40d541eb837e07aa009c2d10025015e12a8056801b0ecc006421384ee0ee2106c27704b1082e13b83bc841309dc1df420784ee09ca056c0ad08790816129843c8407094421e420184ae10f20ffc26b087902ce059843c816f02dc21e41fd876e10f20fcc3b1087907d61d3843c83e70ebc21e40b9817210f2006c3a5076200320b6c3b5087903f60a3816d01f907c61d5843c801b001c00641ef85ea0b1414741eb815203ac271850483cf0b9410b40bb817606020eec2fb0975074e0df850880e70164039405782da015a0e8c15f0abd073e0df8560839706fc24f81b780b206d20d5c325057a0a9c0d541b3809a01ba083c10700dd01261b38049038d0636094818c835f10cc1d4847704c20ebc23241ad8826133c21041ab8ad2135a027c04f0881010602084408127024c220414d853a0532033c067088106a624b8440815f02bc22041a58aea11020d1c1f1088106562908440830f0a0c220411f823e11020c2c4b108810606255844082f708c422040d781ae1102076c0ed088105c6155844081d303a4220416d83de11020b5c333088105a619d844082cb0cd42204161866e11020acc285088103be077844082af0dfc2204147870a11020a1c2dd0881050616c844082430b7c2204113870e1102088c2d7088103de14e80f682070acc2204101855e110207ec2b1088103ee14e848081eb09fc22040f3853a07ca071c11d05de02a2070c0b1037e009412a807880d302a40348504812f021c0f18097093d037612a835681a7006c11540c982be03fa061c2ff061a0842052c0c705f20e42049c02505be044a047c007045a0914134826d0019015e11780570495004e00981690201013e0c98140807f024401f404386860d1c193802280830dfc2a94035885e100c06483ec805305740b2401d8396055c0ed401982c6038c2a88342802b0dc411b4011802a00c40088369002e0a1c06e80190a320e4a00cc15d06d2076c0e7816d03260e4c1be8526802b00540088017006203741d8840c802b004400b803101ba09dc00a81db03ba03cc0ab804f07f610840498029037a023c294855b08b500560e7816d06d20a1c0c983e706fa14ac1c94011888a005400e8015002210e40e881d3002e037413b82d303f2010401a4015802a029409c80dd04ee0fa40598043039e0fac0c9829506fa08440ac82190119005606e827700320374052801107de09dc06381d103a605740ef803f02060b4c21c401181ba04e40088014803b0e2c1b6811101b900561b6850f03ba098c04f83d68023073c06180dd006204e400e80a501a600440e782570716038407a8015080103d61b6819300ba0e2424a81b701b6110415f82a481c3101c059813302420002008c01107d5034e1b6813901ba08dc059826307ad030e06e827701a60062008c2e104ae0fcc00880c281a70e2c052813906da07440e9803101ba09dc1a983ef016606740ae84f307ae00fc13180fd020608dc1cd80db053e10ec26e8440814b111406980a501f2037413b80438716005c02140d3888a029406e827700330e2c1b681db03ba05840ab8018814b073c1b68415032606f4274814701ea10ea027c3b101b9010e1b6816a806300c406e8017008611ac07083b108d9010e027803102e2037413b80fb06da005c0ed81dd0086029406983510a16093207dc04f0062037413b80f386da0774069802881c309dc07040a580860e742608143014903861c5836d0a1e0e7407081da809f105402780fb01b9013e027843e8023128c10682ad03de08b410180110002079c10840e18286024a027c03101ba09dc0b8817b07fa013c15c82c708e60604228404f87fa06f40c9813909d203cc070845d009e11420bdc36d002e0e2c253816b873a076c0ee814300861304052c16b079e02920b8c2c90a7105b61d884208063037401880fb8762005c2214031806203761b680dc806310fc0e780310846129c07d403182da064c2028295016600c20b6c4a7088900c61be8031042103ee07d8400809f013c239416789d210ea0b2c16307f500d601a83db044105661128315043503ce12b81bd004a13a407080f2803b0b8400e81e9057503d611d803d009a0e6415481b4809f001c07a804e824f017422e404b830a10fa024c0490095005e1b6834101ba005c23e840501f704fc0998001016614d2073c023068d034e04784c106a20692049c1dd03b6010c04940af85be095425240a3800e13f201ec37b046d00ce1b480a280230e1c00840178272037413b8395039e07440e980d3016604fc07383eb03ca10040b180fb03be0b3423f8483049a105c1b48543015e) (ReplayFast.packedGroup 6 0x6ec0db402783ea111a00ac261000e02fc01a8395002a009c0018415033a0d4c1d2844309ea056c067838c804f005427c8414802b02fc013817f006a005405084f5074a110a00ac03503420e5400a816707de0d74279815d018e026c0eb809f028a0f8c095402784c2111400684430052000e00180198032009a014c27909e9009e00181650979006e0c880070211006607481c4801f08ec21d400b83fe111a004c0110239000e0cd81990002064c1ad8363001e00a4004801900060ea422383b3007606fc00d8443001600cc0f1806f03ce055424f804d008e021408c8027032e115c066812c80770fbc0c7849080670384005400380320024007804500c20844001835f06b60e4c0d282e90745006600c800902da109a017c1bf02e5002e0df801b03c601bc03c849f00b60832004c00f000600241b2825f0361002600482f30052000c00c802f088e133422240098012003c1b182f10386021a004c193001e00a400c8427001206b421180a507d606fc00d809700dd00260c780290032109c24782e9033200a40a78323001e0d6c1b180b5011a0f84004800b02c2052c14c806303c606fc1fb402f83320d7c1d1814f0672109c05a83e08033064c014803306b60d94001800f06be0d8c12f808d005e0024005821100320a6417f82e9074600ec223401986ca097c046802f04220d7c018844701320e8c191832d01f6006422140338066003c022806103ea08441f380c2806700cc0ec81a5001e00cc02280610422000c1af835b07460ba41c9403383b2000c014835f0022111c1d1820906960d241ad818f06c6123c0cf80c5052610fa001c03300061114131826103fe005421d4003806a000a01dc44302c6076424c81aa806b00442234033801e02340078029008a0184108818f0012002c019848f087d000e014800f0336064c1af818f06c6109c01e8035008202d4043808d00f601fc017800304ea00ec108820500e2013412181fd02da111c2218547000e108c1fe81a702c204d40814041806a07cc21340358326066c0078427007a00a41ad83630082021c03d807f038601a41d680b5011a00ec01780030012002c1088035067207841788153031a06bc06d8297056a07441f74041801e109c1d48069010d00f60df801b006b01e4037824100c900a6016808d001f132401480d5008200a4264800f006a110c01e843f032603340ee84f9084500f60b58074806b003c058819309ca104c0c4842e801f02c404f84270192029c059804106c60d6c05880350052006c06c800f0422079c264836506be062c0ba82e301e6034c035808f04be098c130803d08b9003e017800e808300a401a84c9016602c404f836506b60d8c028839305e601b400684330416010407281e7042210a4111825e808310bc08380cd058605a40768041085101b61ad803500a2027c0368311019101b61ad803507260bcc028802906c6084403f808b004e002403684ad0886058c09781c880db0d6c01a839300a2030c1d2811a805300d406080510216027c07380c3074a00a2028c35b00a201b410840e78216030404f835b01ce086c014410b8162109a060c0b10182109a080c49107dd030605880b30412027c06081010229030626480a7006a027c108802f020203a406040c38062111a01ac4c90162027c0da80c3006a01d4213811f0203077c0ae83ee80eb0d7c1b180ed0286040201ac035018613240918363036a0bc41af807501da06a40c680d5805a035203ac0b1006a13240918363036a0bc404f8075024200a42134075832601d4085842f08d6148c1fb410b8a36110c05b83fc80eb1084211841d03de0faa01ac4c902460d8c0da82f10162027c182813b060201d40bc815301b600d2014c02903bd00d601a80c989ea110a01ac433085e0fb401a82c1019101d6264812306c606d4178830102760c1406180b106be006c22180ed0346040c0808075088e00c4078842e80eb0e8c0bd823f0486042c03a40c38992048c1b181b505e202c404f8139088e030c1d283050276110c27a8107851610ba061c4c9024602cc0da836305e202c406140d581aa045a061c2f3041e082408380c304c212ec23641398992048c1b181b505e2083c05980b1037204e40618031043904e60dc8139043906e6182813b060200c4217828b086506d626480b301620cbc19c820a8357104c00b8420823b07c42234047808e0722057c1e9015d015e0a3805680b30034221405780b2015c000405580aa00ea05dc11d032602ea0c5c16b01da06a209fc1d9032206b208ac07f027e04cc0c5800081bb037408a40c181821012094c1e50809007e00f840481af035c20240e381c6101208fc11f080900d60948034822f045c202406d80da1012028c0510809062e2b1840482ff15cc2024133826610120bcc129031505be27b8404823b0474202402b805610120a7c129029d05962868404826f04dc20241318262101209ec16f080904ee184840482430c1c202411b82520c7a016c02d0809041e181840481ab0354202410582fe101207bc567080903ae0bc840481d3046c20240e789be101206ec4b501ed034628980e6818304ec09e40b785ea0b04144409982ca0e8a034c099040d018e1b982bf054501762bd80dc80ab080401c805480b304840744055807615ec05b854900ed00860de81c6800b)))) (q (q (ReplayFast.packedGroup 5 0x3e015801f00f602240f6813701250036016801b006a0804012800d000e02b4038804d001d000604780008037006c020c011084d006e01681f7008203e40fe84430a8e006a020c0b901d500b6027802d007602fa01ac0350082021a016c02d009f0054213402d817e020c1b683b3010a00b4221804f00fe01840a4404f8766015c18c402d80b2013c1b68149028e06fc0258211005a016c24f80748107020c05f408b8766110a041c04b0725016e055805b04de020c04e40758116023410f8074810f03b404340998a2a0ff204bc4cd05f2110a02bc443089e085a016c0850219003602b800c803700b400d409381ae0032047c1e700190236069800c81170504006408783520032042c0f5001901fe088800c80eb061c0064059860a0032027c3170019012e1b4800c80630b94006402d850e003601680750062003421a804b00b10036006804f01c500360258075006206b421f802d0096146c006404b80ea00c4213804b009e03dc1f7404b887e032c025402d84c2013c016406d83fa110a006c44300ea00c400683fd07660fb2006c04f00ea00c40be8443039e0032027c43f01e2013a030c18500da03f40a8806080f301340cb8126809f01d402784a7087d013e03c807f00ea10fc1648031019a02140588515035a06ec02780bd03c5021603a8031084d01fe24d843e80fb06ec05881e302aa05dc07f80db005101e6221843f00f201f400283b307f901e603a8031001901d603c826100e901e6222803b00f101f609f848e80f3109c00a8075804e01d203bc1cd01a101d621f811d088602dc222406f81b6013a034c0b9005601a40b7402d816604cc043808d00fa00b2036c2eb05d20612005c20300160652016c02d00010036006843480d7064c0c04053800a0ff40dd806702be031c07f80db0aaa013c2ae81590065006e1fe845108da0b9407a801b01fa11741b8802500de0b94029401b87fa114403580ef084603b406d80250146013403680ad003501b600a8435016206fc03b406b81de108c07680db004a01b41004067859a1144160846d059e0ff415e805708ba0094033842306e601ac037c201016615240384057815e015a035c2cd08a20b3c1fe82c108da0af415a806f00a700940338423002a01ac21a81bf0152074c049849f00a6150a037c2cd08a20b3c1fe82bd01b603b40778423004a01b600a8435037e02a40d980a280d703d407680fd08ba086401a80410351018e1fe8063084501a603d808902620722032c395042501861ca833e80a30e8c223404783e6111a022c271088d01060b48446807b0eb4223403b8752111a01ac157088d00ce1c184468053) (ReplayFast.packedGroup 4 0x11140008069001e011a000c00702520984000800503760ff415f80c700fa0194008c0330299000609482610846026400380b1006206fc012802f01ba127c0c1807b010212f4190836303320002005c09503a9001e003800b084e003600a8011004d001e003800b0096044c04281930aba0122005c00d000e002c027811d0886111401083ef0326029400c400d8082002e0068047000e002c006803d002e09840298476802f001c05881bb0226078c082816f030200a4039820d008a01440b8824e801b001c006801703fa11dc02980ba802f02ec007c1fd012d003600381bb0226098403c853a8017001c0dd8005001600f400683fd08ee02ec033815f018e01bc07f400d84c2011a005c0b1000e06ec1b6800b00d600e401b805d08ba01540898124801702c400381bb04c2080408781fd0886151c0dd8113005604f4082818100be1512003c02d000e009c016800703f205b42218017084d001e016800d0036003c0e08007023a110c02b83ef082a109c28e852302b6073421c803f004607ea003c007082a01fc042800b0166080421d851f0475006e020800f801a003c20a81910201003e0168068801b00b4006801b003e003c222811d0886109c20a816305f210e416684f5003a01dc23e400f806a02b4007401f805a011c00dc2210081)) (q (ReplayFast.packedGroup 2 0x400b806c8003000400c80050376003a002c0050003006401d801100320764110800104c2001c211806307fa0c9c00580068003000421c400b81be069c246801300150066003837500220c9415e82a08023022c05f4001800200ec0038011002f0c9415e836f0541004622183b30001003e00880068003) (q (ReplayFast.packedGroup 1 0x340004003800e000400a8003000a1112003c4430002005400440018002109a002c007057a058c17c84f503b602440214001800a00040234005800e) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 5 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h42 h44 h58 h60 h64 h90 h93 h94 h95 h106 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u46 := (R (R (R (R u42 (R (R Z2138 u34 34) u41 41) 42) u44 44) u58 58) u170 170)
  have u10 := (R (R (R (R u42 (R (R Z2141 u34 34) u41 41) 42) u44 44) u58 58) u170 170)
  have u110 := (R u46 Z2329 46)
  have u74 := (R u10 Z440 10)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u76 := (R u33 (R Z3946 u12 12) 33)
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1858,Z4000,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u93 Z637 93),(R u121 Z2519 121),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z995 u28 28) u148 148),Z2781,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨Z1224,(R u121 Z3037 121),Z1224,Z1224⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z2035 u38 38) u39 39),Z4046,(R u76 Z184 76)⟩,⟨Z768,(R (R (R Z2615 u35 35) u49 49) u179 179),Z768,Z768⟩,⟨(R u93 Z1060 93),Z2805,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1341,(R u128 Z3245 128),Z1341,Z1341⟩⟩,⟨⟨(R u7 Z341 7),Z2203,(R u33 Z4093 33),(R u7 Z341 7)⟩,⟨(R u65 Z845 65),(R u60 Z2658 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1135 7),Z2859,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1442 u90 90) u124 124),Z3328,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩⟩,⟨⟨Z535,(R u46 (R u42 Z2341 42) 46),Z4147,Z535⟩,⟨Z935,Z2685,Z935,Z935⟩,⟨Z1196,(R u121 Z2942 121),Z1196,Z1196⟩,⟨(R u128 Z1650 128),Z3854,(R u128 Z1650 128),(R u128 Z1650 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1869,Z4011,(R u65 Z67 65)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1004,Z2788,Z1004,Z1004⟩,⟨Z1228,(R u121 Z3041 121),Z1228,Z1228⟩⟩,⟨⟨(R u78 Z284 78),Z2056,Z4067,(R u78 Z284 78)⟩,⟨(R u78 Z787 78),(R (R (R Z2620 u35 35) u49 49) u179 179),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1076,Z2824,Z1076,Z1076⟩,⟨Z1381,(R u128 Z3294 128),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z431 65),Z2219,Z4106,(R u65 Z431 65)⟩,⟨Z877,(R u60 Z2662 60),Z877,Z877⟩,⟨(R u7 Z1149 7),(R u128 Z2887 128),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z3390,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z579 76),Z2409,Z4153,(R u76 Z579 76)⟩,⟨Z947,(R u101 Z2729 101),Z947,Z947⟩,⟨Z1201,(R u121 Z2977 121),Z1201,Z1201⟩,⟨Z1754,Z3980,Z1754,Z1754⟩⟩⟩,⟨⟨⟨Z141,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4016,Z141⟩,⟨(R u7 Z713 7),Z2588,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1019,Z2793,Z1019,Z1019⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u78 Z293 78),(R u121 Z2109 121),Z4074,(R u78 Z293 78)⟩,⟨(R u78 (R u76 Z796 76) 78),Z2644,(R u78 (R u76 Z796 76) 78),(R u78 (R u76 Z796 76) 78)⟩,⟨Z1105,Z2837,Z1105,Z1105⟩,⟨(R Z1390 u95 95),(R u128 Z3304 128),(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z2254,Z4112,(R (R (R Z515 u3 3) u9 9) u12 12)⟩,⟨Z894,Z2666,Z894,Z894⟩,⟨(R u71 Z1174 71),(R u57 Z2925 57),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1562,Z3500,Z1562,Z1562⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z2427,Z4158,(R u76 (R Z594 u74 74) 76)⟩,⟨Z958,(R Z2748 u125 125),Z958,Z958⟩,⟨Z1212,(R u60 (R u57 Z3002 57) 60),Z1212,Z1212⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3987,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨Z180,(R u101 Z1938 101),Z4042,Z180⟩,⟨(R u71 Z746 71),Z2592,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1023,Z2797,Z1023,Z1023⟩,⟨(R u121 (R u93 Z1279 93) 121),Z3231,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z2193 u41 41) u44 44) u171 171),(R u33 Z4079 33),(R u71 Z321 71)⟩,⟨(R u78 Z800 78),(R u60 Z2649 60),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1123 u94 94),Z2847,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1425,(R u128 (R Z3311 u124 124) 128),Z1425,Z1425⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z2270 u106 106) u124 124),Z4142,(R u76 Z525 76)⟩,⟨Z906,Z2677,Z906,Z906⟩,⟨Z1187,(R u121 Z2933 121),Z1187,Z1187⟩,⟨Z1606,Z3610,Z1606,Z1606⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R u46 Z2439 46),Z4164,(R u76 (R Z598 u74 74) 76)⟩,⟨Z970,Z2768,Z970,Z970⟩,⟨Z1219,(R u57 Z3012 57),Z1219,Z1219⟩,⟨(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z3994,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z1865,Z4002,(R u65 Z62 65)⟩,⟨(R u93 Z641 93),(R u121 Z2525 121),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z996 u28 28) u148 148),Z2783,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1225,(R u121 Z3038 121),Z1225,Z1225⟩⟩,⟨⟨(R u76 Z185 76),Z2050,Z4048,(R u76 Z185 76)⟩,⟨Z778,(R (R Z2616 u49 49) u179 179),Z778,Z778⟩,⟨(R u93 Z1064 93),Z2806,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z3263 u95 95) u125 125),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u7 Z342 7),Z2214,(R u33 Z4095 33),(R u7 Z342 7)⟩,⟨(R u65 Z849 65),Z2659,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1139 7),(R (R Z2881 u64 64) u184 184),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u93 Z1490 93),Z3382,(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨Z538,Z2382,Z4148,Z538⟩,⟨(R (R Z938 u3 3) u17 17),Z2686,(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨Z1197,(R u121 Z2943 121),Z1197,Z1197⟩,⟨(R (R Z1653 u94 94) u95 95),Z3866,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1870,Z4012,(R u65 Z68 65)⟩,⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R (R Z2563 u49 49) u58 58) u178 178),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨Z1014,Z2790,Z1014,Z1014⟩,⟨Z1230,(R u57 Z3106 57),Z1230,Z1230⟩⟩,⟨⟨(R u78 Z287 78),(R Z2061 u103 103),Z4071,(R u78 Z287 78)⟩,⟨(R u76 Z790 76),Z2639,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1097 u30 30) u150 150),Z2833,(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨Z1387,(R u128 Z3298 128),Z1387,Z1387⟩⟩,⟨⟨(R Z436 u74 74),Z2220,Z4107,(R Z436 u74 74)⟩,⟨(R u26 Z879 26),Z2663,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z1165 71),(R u128 Z2890 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1558,Z3427,Z1558,Z1558⟩⟩,⟨⟨(R u76 Z591 76),Z2414,Z4154,(R u76 Z591 76)⟩,⟨Z948,(R u101 Z2732 101),Z948,Z948⟩,⟨Z1205,Z2999,Z1205,Z1205⟩,⟨Z1757,Z3982,Z1757,Z1757⟩⟩⟩,⟨⟨⟨Z160,(R u101 Z1932 101),Z4035,Z160⟩,⟨(R u7 Z714 7),Z2589,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1020,Z2794,Z1020,Z1020⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z3209 u94 94) u110 110) u125 125),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z2112 u97 97) u106 106),Z4075,(R Z296 u69 69)⟩,⟨(R u78 (R u76 Z797 76) 78),Z2646,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,⟨Z1108,Z2839,Z1108,Z1108⟩,⟨Z1391,(R u128 Z3305 128),Z1391,Z1391⟩⟩,⟨⟨(R u76 Z520 76),(R u76 Z2256 76),Z4113,(R u76 Z520 76)⟩,⟨Z897,(R u60 Z2667 60),Z897,Z897⟩,⟨(R Z1177 u95 95),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1563,Z3501,Z1563,Z1563⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R Z2432 u103 103),Z4160,(R u76 (R Z595 u74 74) 76)⟩,⟨Z961,Z2753,Z961,Z961⟩,⟨Z1213,(R u60 (R u57 Z3003 57) 60),Z1213,Z1213⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3991,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z1957 u110 110),Z4043,(R u76 Z181 76)⟩,⟨(R u71 Z749 71),Z2593,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1051 93),Z2799,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z3232 u64 64) u191 191),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),(R u33 Z4087 33),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u76 Z801 76),Z2650,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1124 u94 94),Z2850,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u76 Z1426 76),(R u128 (R Z3312 u124 124) 128),(R u76 Z1426 76),(R u76 Z1426 76)⟩⟩,⟨⟨(R u76 Z526 76),(R u101 Z2317 101),Z4143,(R u76 Z526 76)⟩,⟨Z917,Z2679,Z917,Z917⟩,⟨Z1191,(R u121 Z2934 121),Z1191,Z1191⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3689,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4167,(R u93 (R u78 Z628 78) 93)⟩,⟨Z971,Z2771,Z971,Z971⟩,⟨Z1220,(R u57 Z3013 57),Z1220,Z1220⟩,⟨(R (R (R Z1841 u34 34) u35 35) u164 164),Z3995,(R (R (R Z1841 u34 34) u35 35) u164 164),(R (R (R Z1841 u34 34) u35 35) u164 164)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z1867,(R u33 Z4003 33),(R u65 Z64 65)⟩,⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R u121 Z2529 121),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z999,Z2784,Z999,Z999⟩,⟨Z1226,(R u121 Z3039 121),Z1226,Z1226⟩⟩,⟨⟨(R u76 Z187 76),Z2051,Z4049,(R u76 Z187 76)⟩,⟨(R (R Z780 u12 12) u14 14),(R (R (R Z2618 u35 35) u49 49) u179 179),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u93 Z1067 93),Z2811,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u128 Z3292 128),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u7 Z343 7),Z2217,(R u33 Z4099 33),(R u7 Z343 7)⟩,⟨Z864,Z2660,Z864,Z864⟩,⟨(R u7 Z1143 7),(R (R Z2884 u64 64) u184 184),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z3385,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R Z545 u67 67),Z2388,Z4149,(R Z545 u67 67)⟩,⟨(R (R Z943 u3 3) u17 17),Z2689,(R (R Z943 u3 3) u17 17),(R (R Z943 u3 3) u17 17)⟩,⟨Z1199,(R u121 Z2944 121),Z1199,Z1199⟩,⟨Z1750,Z3868,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1892 101),Z4013,(R u65 Z71 65)⟩,⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨Z1017,Z2791,Z1017,Z1017⟩,⟨Z1234,(R (R (R Z3129 u29 29) u45 45) u53 53),Z1234,Z1234⟩⟩,⟨⟨(R u78 Z290 78),(R u121 Z2102 121),Z4072,(R u78 Z290 78)⟩,⟨(R u76 Z791 76),Z2641,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1099 u150 150),Z2834,(R Z1099 u150 150),(R Z1099 u150 150)⟩,⟨(R Z1388 u95 95),(R u128 Z3299 128),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z493,Z2221,Z4109,Z493⟩,⟨(R u26 Z882 26),(R u60 Z2664 60),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z1167 71),(R u57 Z2919 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1559,Z3469,Z1559,Z1559⟩⟩,⟨⟨(R u76 Z592 76),Z2420,Z4156,(R u76 Z592 76)⟩,⟨Z950,(R u101 Z2736 101),Z950,Z950⟩,⟨Z1209,(R u60 (R u57 Z3000 57) 60),Z1209,Z1209⟩,⟨(R (R Z1760 u97 97) u106 106),Z3984,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R u101 Z1934 101),(R u33 Z4036 33),(R u76 Z178 76)⟩,⟨(R u7 Z722 7),Z2590,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1021,Z2795,Z1021,Z1021⟩,⟨(R u121 Z1276 121),Z3211,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2170,Z4077,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 Z798 78),Z2647,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1112,Z2843,Z1112,Z1112⟩,⟨(R Z1392 u95 95),(R u128 Z3306 128),(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨(R u76 Z522 76),(R u76 Z2258 76),Z4140,(R u76 Z522 76)⟩,⟨Z902,Z2674,Z902,Z902⟩,⟨Z1182,(R u121 Z2930 121),Z1182,Z1182⟩,⟨(R Z1577 u29 29),Z3503,(R Z1577 u29 29),(R Z1577 u29 29)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R Z2434 u103 103),Z4161,(R u76 (R Z596 u74 74) 76)⟩,⟨(R Z966 u67 67),Z2764,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1215,(R u57 Z3010 57),Z1215,Z1215⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3992,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z2011,Z4044,(R u76 Z182 76)⟩,⟨(R Z754 u95 95),Z2594,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u93 Z1054 93),Z2801,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u26 (R u10 Z1296 10) 26),(R (R Z3233 u64 64) u191 191),(R u26 (R u10 Z1296 10) 26),(R u26 (R u10 Z1296 10) 26)⟩⟩,⟨⟨Z334,Z2198,(R u33 Z4089 33),Z334⟩,⟨(R u76 Z802 76),(R u60 Z2652 60),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1126 u94 94),(R Z2855 u103 103),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z1428 76),(R u128 (R Z3315 u124 124) 128),(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨(R u76 Z529 76),(R u101 Z2320 101),Z4145,(R u76 Z529 76)⟩,⟨Z924,Z2680,Z924,Z924⟩,⟨Z1193,(R u121 Z2937 121),Z1193,Z1193⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3811,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z2483 u110 110),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R Z991 u28 28) u148 148),(R (R Z2778 u38 38) u53 53),(R (R Z991 u28 28) u148 148),(R (R Z991 u28 28) u148 148)⟩,⟨Z1221,(R u57 Z3014 57),Z1221,Z1221⟩,⟨(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3997,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z1868,Z4009,(R u65 Z65 65)⟩,⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),Z2541,(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨Z1002,Z2786,Z1002,Z1002⟩,⟨Z1227,(R u121 Z3040 121),Z1227,Z1227⟩⟩,⟨⟨Z247,Z2054,(R u33 Z4065 33),Z247⟩,⟨(R u78 (R u76 Z785 76) 78),(R (R Z2619 u35 35) u179 179),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,⟨(R Z1072 u69 69),Z2813,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1365 u28 28) u155 155),(R u128 Z3293 128),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨(R u65 Z424 65),Z2218,(R u33 Z4101 33),(R u65 Z424 65)⟩,⟨(R u26 Z875 26),(R u60 Z2661 60),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u7 Z1146 7),(R (R Z2885 u64 64) u184 184),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z3386,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u76 Z577 76),Z2401,Z4152,(R u76 Z577 76)⟩,⟨Z945,Z2692,Z945,Z945⟩,⟨Z1200,(R (R u121 Z2945 121) u125 125),Z1200,Z1200⟩,⟨Z1751,Z3872,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u101 Z1901 101),Z4015,(R Z87 u74 74)⟩,⟨(R u7 Z710 7),(R (R (R Z2567 u34 34) u58 58) u178 178),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1018,Z2792,Z1018,Z1018⟩,⟨Z1235,Z3158,Z1235,Z1235⟩⟩,⟨⟨(R u78 Z291 78),(R u121 Z2106 121),Z4073,(R u78 Z291 78)⟩,⟨(R u78 (R u76 Z795 76) 78),Z2642,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,⟨(R (R Z1100 u30 30) u150 150),Z2836,(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨(R Z1389 u95 95),(R u128 Z3300 128),(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z2222,Z4110,(R (R (R Z514 u3 3) u9 9) u12 12)⟩,⟨Z891,(R u60 Z2665 60),Z891,Z891⟩,⟨(R u71 Z1171 71),(R u57 Z2922 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1560,Z3472,Z1560,Z1560⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z2421,Z4157,(R u76 (R Z593 u74 74) 76)⟩,⟨Z952,(R u101 Z2742 101),Z952,Z952⟩,⟨Z1210,(R u60 (R u57 Z3001 57) 60),Z1210,Z1210⟩,⟨Z1799,(R u33 Z3985 33),Z1799,Z1799⟩⟩⟩,⟨⟨⟨Z179,(R u101 Z1937 101),Z4038,Z179⟩,⟨(R u71 Z742 71),Z2591,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1022,Z2796,Z1022,Z1022⟩,⟨(R u121 Z1277 121),Z3225,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),Z4078,(R u71 Z320 71)⟩,⟨(R u78 Z799 78),Z2648,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1118,Z2845,Z1118,Z1118⟩,⟨(R Z1393 u95 95),(R u128 Z3310 128),(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R u76 Z523 76),(R u76 Z2267 76),Z4141,(R u76 Z523 76)⟩,⟨Z903,Z2676,Z903,Z903⟩,⟨Z1184,(R u121 Z2932 121),Z1184,Z1184⟩,⟨(R Z1579 u29 29),Z3548,(R Z1579 u29 29),(R Z1579 u29 29)⟩⟩,⟨⟨(R u76 Z597 76),Z2435,Z4163,(R u76 Z597 76)⟩,⟨(R Z969 u67 67),Z2766,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1217,(R u57 Z3011 57),Z1217,Z1217⟩,⟨Z1818,Z3993,Z1818,Z1818⟩⟩⟩,⟨⟨⟨Z183,Z2028,Z4045,Z183⟩,⟨Z758,Z2601,Z758,Z758⟩,⟨(R u93 Z1058 93),Z2802,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z3234 u64 64) u191 191),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z339 7),Z2201,(R u33 Z4091 33),(R u7 Z339 7)⟩,⟨(R u65 Z840 65),(R u60 Z2656 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1128 u94 94),(R Z2856 u103 103),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z1437 76),(R u128 (R Z3316 u124 124) 128),(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨Z531,(R (R Z2325 u110 110) u125 125),Z4146,Z531⟩,⟨Z926,Z2683,Z926,Z926⟩,⟨Z1195,(R u121 Z2938 121),Z1195,Z1195⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3823,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R u121 Z2516 121),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R Z992 u28 28) u148 148),Z2780,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨Z1222,(R u121 Z3036 121),Z1222,Z1222⟩,⟨Z1847,Z3998,Z1847,Z1847⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2479316 ok2479316)
