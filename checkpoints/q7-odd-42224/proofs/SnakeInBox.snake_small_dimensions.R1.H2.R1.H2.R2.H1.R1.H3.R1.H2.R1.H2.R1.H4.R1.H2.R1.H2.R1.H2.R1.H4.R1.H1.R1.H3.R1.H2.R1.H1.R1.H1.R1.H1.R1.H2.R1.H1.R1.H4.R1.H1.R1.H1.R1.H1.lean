import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2296096 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123159530176596) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 1540282755446358086) (lf 3522881)) (node (lf 1543675923) (lf 106114751733905) (lf 69825498701911) (lf 3211631)) (node (lf 972865490711117960) (lf 106115691372719) (lf 130307833036972) (lf 92369446043676)) (node (lf 123705863954585) (lf 745551) (lf 3244303) (lf 1491023))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 123709622509721) (lf 3260747)) (node (lf 46731190542357) (lf 12617949348) (lf 1585320401457348640) (lf 3416479)) (node (lf 88521223397525) (lf 1441187619047604256) (lf 16712016089) (lf 139648446742556)) (node (lf 11208532131) (lf 5167947789) (lf 3522841) (lf 126456320278586))) (node (node (lf 1155085) (lf 3288719403) (lf 1794139) (lf 3408215)) (node (lf 116560313417877) (lf 11584834533905444192282) (lf 195720318058532) (lf 12080701492)) (node (lf 4228112407) (lf 117111747322053) (lf 17114800321) (lf 139649252048936)) (node (lf 2751766533) (lf 53331750395977) (lf 3424553) (lf 1695811))) (node (node (lf 1140957193) (lf 35737416622121) (lf 53332555767837) (lf 3473761)) (node (lf 10330320810210796666888) (lf 103915996946589) (lf 132506789159081) (lf 94568200896536)) (node (lf 53330676293663) (lf 1477224663142154308) (lf 3293443) (lf 105565196386356)) (node (lf 100616656707747) (lf 46734814781461) (lf 3424565) (lf 139651399532616)))) (node (node (node (node (lf 1327238) (lf 139652204838996) (lf 1327238) (lf 1327238)) (lf 1044928033423917192) (lf 12617996332616565440534) (lf 3211591)) (node (lf 3422740499) (lf 3557187619) (lf 52232909938719) (lf 3482023)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 69826438291503) (lf 102265050841116)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 3457297) (lf 15033876576))) (node (node (lf 22541666230281) (lf 11068262641749675245580) (lf 123709622493385) (lf 3211601)) (node (lf 29139004465157) (lf 105015642742935) (lf 15101321437) (lf 3539325)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 3113052) (lf 102265856147496)) (node (lf 1368227) (lf 15906480325) (lf 3326235) (lf 12885450816))) (node (node (lf 9887797121271134789636) (lf 4228243499) (lf 6376087579) (lf 3539287)) (node (lf 47830836387863) (lf 855787295844155546) (lf 196819494158374) (lf 1105987)) (node (lf 10805829783) (lf 56630687899719) (lf 16712081601) (lf 11543273516)) (node (lf 95119098552483) (lf 123709085556881) (lf 3244331) (lf 15435874371))) (node (node (lf 2214731785) (lf 35737416572945) (lf 6241820701) (lf 3375461)) (node (lf 1261025489527668744) (lf 35738356244527) (lf 1925227) (lf 105563317338136)) (node (lf 53328528777233) (lf 1477224663142137864) (lf 3449251) (lf 13893009460)) (node (lf 127005875298467) (lf 12544200348022960848916) (lf 3359035) (lf 14362992726)))) (node (node (node (node (lf 2483134469) (lf 16644751446) (lf 2483134469) (lf 2483134469)) (lf 58826892337187) (lf 122060287959190) (lf 3408201)) (node (lf 15944596496403) (lf 11289668610479358230546) (lf 140202833862871) (lf 3506547)) (node (lf 119857371906203) (lf 140200551833775) (lf 9372026984762365821102) (lf 10469629980)) (node (lf 7084274890716363292816) (lf 1794255) (lf 3211543) (lf 105565599039546))) (node (node (lf 9740205152083120300036) (lf 97318390292621) (lf 119311307448473) (lf 3277139)) (node (lf 83418980732527781374738436) (lf 12282282134) (lf 1892515) (lf 3441023)) (node (lf 8117414157133615890572) (lf 1613893) (lf 69826438225983) (lf 11274936360)) (node (lf 2751766563) (lf 647239) (lf 3522845) (lf 116561118134336))) (node (node (lf 253969) (lf 11879702695) (lf 14967070875) (lf 3211615)) (node (lf 118208171548823) (lf 106115557187757) (lf 1071984270166769830) (lf 14362402902)) (node (lf 14966579355) (lf 127008023060679) (lf 139654621561024) (lf 116559775957036)) (node (lf 94569275629730) (lf 5839167571) (lf 3522861) (lf 13422420040))) (node (node (lf 5436088337) (lf 132503030849709) (lf 121510733455517) (lf 3506533)) (node (lf 88520954929289) (lf 69823350956063) (lf 1941613) (lf 13892780056)) (node (lf 53330676293657) (lf 128106595147913) (lf 3178761) (lf 126455917625396)) (node (lf 22542605918217) (lf 120960776315028) (lf 3277119) (lf 15436734566)))) (node (node (node (node (lf 1122439) (lf 16644833376) (lf 1122439) (lf 1122439)) (lf 10994736881380318601250) (lf 119311441764553) (lf 3539273)) (node (lf 46731190509587) (lf 1387137825643986964) (lf 9371950412022486253726) (lf 3187075)) (node (lf 10477894764999764770828) (lf 35738356162593) (lf 16175145137) (lf 123155772080156)) (node (lf 2885984291) (lf 6241787981) (lf 3408153) (lf 13893058618))) (node (node (lf 110512261243017) (lf 8707709976289488486540) (lf 136904298930329) (lf 3473749)) (node (lf 117110136348821) (lf 1414164371814629418) (lf 23891640388) (lf 10201653272)) (node (lf 6375612447) (lf 4899512325) (lf 17114718399) (lf 123156577386536)) (node (lf 29140078370853) (lf 1695943) (lf 3260711) (lf 16107700288))) (node (node (lf 1433745) (lf 16040452263) (lf 6510321755) (lf 3342687)) (node (lf 963857191877664902) (lf 103916399599773) (lf 136904835915977) (lf 2031751)) (node (lf 1318945) (lf 1646665) (lf 3195139) (lf 16107536428)) (node (lf 56627600613411) (lf 5839151123) (lf 3326257) (lf 123158724870216))) (node (node (lf 10805715081) (lf 132503030833321) (lf 1826911) (lf 3424615)) (node (lf 720660063086346376) (lf 11732696719070832476190) (lf 892973) (lf 126454038577176)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 3244301) (lf 12483739706)) (node (lf 1333091880732508196) (lf 52232641470535) (lf 3408193) (lf 2031823))))) (node (node (node (node (node (lf 286739) (lf 126458065109076) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 1540282755446358038) (lf 3547567)) (node (lf 1812111379) (lf 132504104607913) (lf 53332690001951) (lf 3285391)) (node (lf 32437539397651) (lf 106115691372703) (lf 1957999) (lf 94568469331996)) (node (lf 88521223381137) (lf 876623) (lf 3260687) (lf 1695926))) (node (node (node (lf 22541666164741) (lf 2031856) (lf 22541666164741) (lf 22541666164741)) (lf 129205167022243) (lf 136903762043081) (lf 3293515)) (node (lf 29138736029701) (lf 12617949332) (lf 12986944728738600452128) (lf 3441021)) (node (lf 88521223397517) (lf 175926222913568) (lf 16712007896) (lf 94569274638376)) (node (lf 11476967587) (lf 7315628109) (lf 3195163) (lf 16107651130))) (node (node (lf 24740957921293) (lf 3288719399) (lf 6376104027) (lf 3424599)) (node (lf 1237015) (lf 855787295844155546) (lf 1892455) (lf 1491079)) (node (lf 6375596055) (lf 13691846853) (lf 17114734817) (lf 98967589650476)) (node (lf 29140078338053) (lf 53331750363153) (lf 3457321) (lf 14227767363))) (node (node (lf 2214731789) (lf 35737416605737) (lf 6510321741) (lf 3490145)) (node (lf 10330320810210796666888) (lf 864795044787683500) (lf 136904835670185) (lf 98966247473176)) (node (lf 35736342732825) (lf 12101424440460528091144) (lf 3326211) (lf 12080144436)) (node (lf 100617059377319) (lf 1531274456545771588) (lf 3473717) (lf 14227767375)))) (node (node (node (node (lf 872488965) (lf 123159664394326) (lf 872488965) (lf 872488965)) (lf 1044931881915957384) (lf 119311441649815) (lf 3227975)) (node (lf 5570256915) (lf 3557187603) (lf 69825364418591) (lf 3359091)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 13503516619794991923246) (lf 105563585773596)) (node (lf 123705863938193) (lf 1695949) (lf 3490067) (lf 1966262))) (node (node (lf 40133852274697) (lf 11068532859376786292772) (lf 136904298930389) (lf 3244369)) (node (lf 46731190509573) (lf 104465886920854) (lf 15101206689) (lf 3359103)) (node (lf 8117414157133615939732) (lf 565315) (lf 25502253148) (lf 105564391079976)) (node (lf 1400995) (lf 13758931085) (lf 3391773) (lf 109964048269376))) (node (node (lf 95118293082253) (lf 7449468971) (lf 12765570287955625000986) (lf 3359067)) (node (lf 1252017190694215698) (lf 103366643761306) (lf 1612349146650951718) (lf 13422878792)) (node (lf 12819112095) (lf 12027664488512367419458) (lf 16711950529) (lf 109962706092076)) (node (lf 99517145063587) (lf 132506252353737) (lf 3309867) (lf 1966147))) (node (node (lf 3288473609) (lf 11215841098488869093392) (lf 6241755165) (lf 3391845)) (node (lf 88520954929301) (lf 35738356244511) (lf 7449976939) (lf 10201096216)) (node (lf 53330676293661) (lf 114912455614661) (lf 3482023) (lf 116560312827956)) (node (lf 8486285992611741450374) (lf 1531274456545656852) (lf 3391803) (lf 15033172047)))) (node (node (node (node (lf 4630618117) (lf 139652339056726) (lf 4630618117) (lf 4630618117)) (lf 58827831877675) (lf 118761685827734) (lf 3424585)) (node (lf 29138736029715) (lf 1482805) (lf 123710025162911) (lf 3539315)) (node (lf 119859250970779) (lf 140200551833759) (lf 9372022478413690945710) (lf 13892812828)) (node (lf 8265006124671624773776) (lf 1925327) (lf 3227927) (lf 12482797626))) (node (node (lf 92919001391241) (lf 6936768500368374268044) (lf 136903762026649) (lf 3375445)) (node (lf 99516339658901) (lf 104465886920854) (lf 1925283) (lf 3473791)) (node (lf 1302559) (lf 46734412161093) (lf 210015244632158) (lf 13892911144)) (node (lf 29140078338083) (lf 778319) (lf 3178785) (lf 117660629778496))) (node (node (lf 647199) (lf 16040468655) (lf 122060556427418) (lf 3244383)) (node (lf 118209782161559) (lf 106115557187741) (lf 136905372803303) (lf 15033491552)) (node (lf 12819095703) (lf 963883583378350214) (lf 139654084690112) (lf 117659287601196)) (node (lf 98967322140834) (lf 6107603027) (lf 3178801) (lf 13893173320))) (node (node (lf 5436219409) (lf 106114751783081) (lf 123709890928845) (lf 3539301)) (node (lf 119307817394327) (lf 69823216705583) (lf 893035) (lf 116558433779736)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 3227913) (lf 16107601972)) (node (lf 26940786663433) (lf 118761551593620) (lf 3326271) (lf 1966159)))) (node (node (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 136903762043093) (lf 3162443)) (node (lf 46732801122323) (lf 1387137825643986964) (lf 1843297) (lf 3219847)) (node (lf 10478164982626875818004) (lf 175926223028272) (lf 8892402629997261095088) (lf 126454307012636)) (node (lf 3422855203) (lf 7315529805) (lf 3424537) (lf 116560715481146))) (node (node (lf 756688309946753158) (lf 8707709974640019669132) (lf 136903761928345) (lf 3490133)) (node (lf 98966516727957) (lf 1414164371814629402) (lf 23891640356) (lf 10470088732)) (node (lf 2080595991) (lf 5704884293) (lf 17114587327) (lf 126455112319016)) (node (lf 3020234789) (lf 1827023) (lf 3309863) (lf 16644571200))) (node (node (lf 1433759) (lf 16040583343) (lf 6241869909) (lf 3375457)) (node (lf 1253401) (lf 106115557138605) (lf 136904835915945) (lf 17046757502)) (node (lf 35736342749213) (lf 44535120453701) (lf 3227907) (lf 16644407340)) (node (lf 56628003282983) (lf 6107586579) (lf 3195187) (lf 126457259802696))) (node (node (lf 11879456905) (lf 106114751766673) (lf 53332690034775) (lf 3457383)) (node (lf 972865490711134356) (lf 106115691405495) (lf 7315497005) (lf 16107372568)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 3326221) (lf 12886392896)) (node (lf 1333088032240467976) (lf 52232641470487) (lf 3440961) (lf 17046683727))))) (node (node (node (node (node (lf 1161964990027153412) (lf 16107864148) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 792726454291169416) (lf 1540278906820018198) (lf 3178821)) (node (lf 3422724115) (lf 132503030800529) (lf 69825498701855) (lf 3309935)) (node (lf 50031738724379) (lf 140200686117047) (lf 69826438324327) (lf 98966515908636)) (node (lf 106113677893785) (lf 876611) (lf 3293455) (lf 14228570196))) (node (node (node (lf 40133852209157) (lf 17047617662) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 119311441666201) (lf 3342667)) (node (lf 46730922074117) (lf 12148048020) (lf 1585320401457250336) (lf 3473789)) (node (lf 86322065875085) (lf 12953575613) (lf 25502253148) (lf 98967321215016)) (node (lf 1351843) (lf 14027432133) (lf 3244315) (lf 16644522042))) (node (node (lf 9887797112474236461060) (lf 4228259887) (lf 6241869907) (lf 3473751)) (node (lf 17044108140563) (lf 104466222637226) (lf 196819964190790) (lf 12483354682)) (node (lf 6375858207) (lf 14228750533) (lf 17114734785) (lf 12215222316)) (node (lf 3557138469) (lf 12396576851988690042896) (lf 3522857) (lf 14362001475))) (node (node (lf 3288473613) (lf 26941055115281) (lf 6510321693) (lf 3514795)) (node (lf 1261025489527685140) (lf 864795044787617948) (lf 1117024664621465800) (lf 12215058456)) (node (lf 53328528777241) (lf 1477220814650114056) (lf 3350935) (lf 109963242962996)) (node (lf 127005875314855) (lf 1531274456545771540) (lf 3506485) (lf 14228774996)))) (node (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 122060287959238) (lf 3342663)) (node (lf 82814444134824463330082835) (lf 3959840803) (lf 105784551419033653416149022) (lf 3391859)) (node (lf 102815008792731) (lf 140200551866543) (lf 13503584176538449985582) (lf 10469531676)) (node (lf 106113677861009) (lf 1794253) (lf 3178773) (lf 2031798))) (node (node (lf 40134926016521) (lf 11068532857727317475340) (lf 123709622493337) (lf 3342673)) (node (lf 46732801187861) (lf 12752183462) (lf 8302034753247350751392) (lf 3383707)) (node (lf 8117414157133615939724) (lf 581699) (lf 25502253148) (lf 11274838056)) (node (lf 1351717) (lf 1695823) (lf 3440925) (lf 12885549120))) (node (node (lf 112711552966797) (lf 7449468967) (lf 14967087323) (lf 3244381)) (node (lf 1252047977422446610) (lf 104466155389082) (lf 1612349146650951718) (lf 1695879)) (node (lf 10671579287) (lf 12027736546106405347394) (lf 16175079617) (lf 11543371820)) (node (lf 99517413499043) (lf 123709085524113) (lf 3326251) (lf 2031683))) (node (node (lf 5435957257) (lf 97318524526761) (lf 105180088500219139439820828) (lf 3424613)) (node (lf 84122774184073) (lf 69823350956091) (lf 7315742763) (lf 109961363914776)) (node (lf 35736342700049) (lf 128106595147973) (lf 3514795) (lf 117659824472116)) (node (lf 1384489) (lf 120960776315076) (lf 3440955) (lf 15034081376)))) (node (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 58827831861283) (lf 122060220711062) (lf 3457353)) (node (lf 46730922074131) (lf 169328347856932) (lf 140202699612375) (lf 3252619)) (node (lf 1286173) (lf 9371810785588751483038) (lf 16175194289) (lf 116558702215196)) (node (lf 8265006124671624741008) (lf 128657491869900) (lf 3277079) (lf 109963645616186))) (node (node (lf 110511187435657) (lf 8707709976289488486564) (lf 136904298930377) (lf 3391829)) (node (lf 117108525703317) (lf 104465886920854) (lf 15705358498) (lf 3506559)) (node (lf 2214846491) (lf 5167980613) (lf 210015244632126) (lf 116559507521576)) (node (lf 3020202019) (lf 909391) (lf 3211559) (lf 123158187999296))) (node (node (lf 1216014783430770704) (lf 11745452199) (lf 1810525) (lf 3277151)) (node (lf 118209782210711) (lf 103916399665325) (lf 132506789404873) (lf 15436144742)) (node (lf 14966579351) (lf 1035941177416278150) (lf 3162371) (lf 123156845821996)) (node (lf 98967590576290) (lf 5704933395) (lf 3211569) (lf 116561655005256))) (node (node (lf 82209907429036952849055752) (lf 132503030849705) (lf 123709890928797) (lf 3359079)) (node (lf 119307280507017) (lf 69823216705567) (lf 7315742765) (lf 117657945423896)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 3178765) (lf 16644472884)) (node (lf 26940786647049) (lf 120960574849172) (lf 3350935) (lf 1966287)))) (node (node (node (node (lf 1368199) (lf 16108011622) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 119311441764505) (lf 3195211)) (node (lf 15944596496389) (lf 169328347742228) (lf 53332690051153) (lf 3375485)) (node (lf 10478164982626875817996) (lf 175926223028256) (lf 679987) (lf 16107405340)) (node (lf 2886000675) (lf 6241755205) (lf 3473689) (lf 117660227125306))) (node (node (lf 900803498022609030) (lf 8707709976289488437388) (lf 8265118743802991411352) (lf 3539285)) (node (lf 116558702772373) (lf 1414164371814563866) (lf 23891312676) (lf 11275395112)) (node (lf 4228112411) (lf 5704818693) (lf 17114800369) (lf 16107503656)) (node (lf 29139809902597) (lf 1958095) (lf 3375401) (lf 139650862661696))) (node (node (lf 927837191354318982) (lf 1450033) (lf 6241869853) (lf 3408225)) (node (lf 18143619768341) (lf 106115557138589) (lf 136905372803273) (lf 85772107743256)) (node (lf 53328528793629) (lf 40136939708425) (lf 3252619) (lf 139649520484396)) (node (lf 1324083581899038754) (lf 102157552558725185994768402) (lf 3375413) (lf 16107765832))) (node (node (lf 14027071633) (lf 132504104607917) (lf 69825498701915) (lf 3506535)) (node (lf 972861642219094152) (lf 106115691405487) (lf 132507057873069) (lf 16644243480)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 3162383) (lf 1491011)) (node (lf 1333091880732508168) (lf 47834326425623) (lf 3473729) (lf 17047347326))))) (node (node (node (node (node (lf 1335431) (lf 16644735060) (lf 1335431) (lf 1335431)) (lf 1044931881915957412) (lf 1540282755446259734) (lf 3227973)) (node (lf 1812127763) (lf 3959857203) (lf 69825364451415) (lf 3342703)) (node (lf 50029859659795) (lf 105015911309487) (lf 69826438324271) (lf 12215091228)) (node (lf 123705863938201) (lf 876635) (lf 3326223) (lf 14362787926))) (node (node (node (lf 40134925950981) (lf 17047683198) (lf 40134925950981) (lf 40134925950981)) (lf 26941055082509) (lf 136903762043033) (lf 3178833)) (node (lf 46732801155093) (lf 103366241058964) (lf 1585320401323032608) (lf 3506557)) (node (lf 6936696433977169445004) (lf 12953575585) (lf 3113068) (lf 12215189544)) (node (lf 11476983971) (lf 14832738501) (lf 3277083) (lf 139650460008506))) (node (node (lf 9887797121270329483268) (lf 7449485359) (lf 6241869851) (lf 3490135)) (node (lf 47830433718291) (lf 104466222637210) (lf 196819964190758) (lf 12886007872)) (node (lf 10805829787) (lf 1630279) (lf 16712081633) (lf 105564659515436)) (node (lf 3557072901) (lf 12396644407632502292496) (lf 3195179) (lf 15033172035))) (node (node (lf 5435957261) (lf 35737416605713) (lf 6241820749) (lf 3539297)) (node (lf 1261025489527685128) (lf 1564735) (lf 1080992019110232232) (lf 102264782405656)) (node (lf 35736342732817) (lf 1477224663142154248) (lf 3416479) (lf 12080242740)) (node (lf 100617059360931) (lf 1531270608053633044) (lf 3522869) (lf 14362001487)))) (node (node (node (node (lf 1409392645) (lf 16107880534) (lf 1409392645) (lf 1409392645)) (lf 32438613270563) (lf 999917878962077846) (lf 3375433)) (node (lf 1220629) (lf 3959840787) (lf 105785658223678075989245982) (lf 3424627)) (node (lf 120409073885339) (lf 140200551866527) (lf 132507192058031) (lf 109961632350236)) (node (lf 123705863905425) (lf 1925325) (lf 3227925) (lf 17047142526))) (node (node (lf 40134926082057) (lf 11068532859376786243596) (lf 136903762026697) (lf 3227987)) (node (lf 46732801122309) (lf 12752183446) (lf 1925351) (lf 3408255)) (node (lf 8117414155484147122316) (lf 680003) (lf 2089087) (lf 109962437656616)) (node (lf 29139809902627) (lf 663631) (lf 3490077) (lf 13893107776))) (node (node (lf 112160656195725) (lf 7449600047) (lf 14832853147) (lf 3277149)) (node (lf 100615985504407) (lf 106115557187765) (lf 128108608413863) (lf 14228185172)) (node (lf 12819095707) (lf 12027736550504854511682) (lf 139654621692128) (lf 13892943916)) (node (lf 99517413531813) (lf 132505178546321) (lf 3457325) (lf 17046683715))) (node (node (lf 3288604689) (lf 106114751783085) (lf 123709890978005) (lf 3457381)) (node (lf 119307280507029) (lf 69823350956079) (lf 7449960491) (lf 10201194520)) (node (lf 53328528744465) (lf 119310502125705) (lf 3547567) (lf 123157382692916)) (node (lf 26940786663461) (lf 990910679573102740) (lf 3522875) (lf 15435874383)))) (node (node (node (node (lf 4630814725) (lf 16107962464) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 123709622509781) (lf 3490121)) (node (lf 29139004465171) (lf 169328347856916) (lf 9371954918371161129118) (lf 3449251)) (node (lf 18143888236565) (lf 1581121) (lf 16175177961) (lf 117658213859356)) (node (lf 1335331) (lf 5436448837) (lf 3375385) (lf 12482895930))) (node (node (lf 110512261177481) (lf 8707655931444491223180) (lf 123709622395033) (lf 3424597)) (node (lf 117110136316053) (lf 1531963) (lf 7315431461) (lf 3539327)) (node (lf 4228128799) (lf 5704851525) (lf 210015244501054) (lf 117659019165736)) (node (lf 3557072931) (lf 1712335) (lf 3227943) (lf 126456722931776))) (node (node (lf 1302673) (lf 12819226791) (lf 53332555817045) (lf 3318163)) (node (lf 819742003801809030) (lf 103916399665309) (lf 132506789404841) (lf 1966215)) (node (lf 14966841503) (lf 1035945575865442438) (lf 3187075) (lf 126455380754476)) (node (lf 1368103) (lf 6107619411) (lf 3244337) (lf 117661166649416))) (node (node (lf 10805715085) (lf 97318390276241) (lf 121510330736797) (lf 3408231)) (node (lf 119307280490633) (lf 11732417495893935505438) (lf 893005) (lf 123155503644696)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 3195149) (lf 139650057355316)) (node (lf 10920688686960707141640) (lf 1761367) (lf 3375425) (lf 2031695)))) (node (node (node (node (lf 1630343) (lf 16644882534) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 136904298930391) (lf 3244363)) (node (lf 29139004497941) (lf 103366241058964) (lf 1585320401457348688) (lf 3391869)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 24830951474) (lf 16644276252)) (node (lf 3422871587) (lf 7315497029) (lf 3490073) (lf 123157785346106))) (node (node (lf 900812294115631238) (lf 1433647) (lf 9150562459341049888920) (lf 3359063)) (node (lf 116560313385109) (lf 1414162721943142426) (lf 195720318058532) (lf 11543830572)) (node (lf 6375596059) (lf 97926090784102505085681668) (lf 17114800353) (lf 16644374568)) (node (lf 3557105701) (lf 1712209) (lf 3408169) (lf 13422362691))) (node (node (lf 1187857) (lf 35737416622125) (lf 6510321749) (lf 3440993)) (node (lf 13745439023113) (lf 106115557073053) (lf 136905372803241) (lf 92369177608216)) (node (lf 35736342749209) (lf 44535120453641) (lf 3285391) (lf 12215287860)) (node (lf 1324114368627269666) (lf 1744981) (lf 3391797) (lf 16644636744))) (node (node (lf 7674638256168252833928) (lf 132503030833297) (lf 53332690034719) (lf 3539303)) (node (lf 972865490711134344) (lf 106115691405471) (lf 132507057627309) (lf 139648178307096)) (node (lf 106113677910169) (lf 647245) (lf 3211535) (lf 13423263816)) (node (lf 1333091880732491784) (lf 52232641372183) (lf 3506497) (lf 117661971955796))))))
set_option maxRecDepth 524288 in
private def p2296096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ca4d4c0ad1351274e351892d88aa14a2341c92d00a9160e341858293a31e7c3d384810f39273e16c89cd843e0b121f0c3e10979272e10982b893930f441f249c7877a0ee426849c58daa00224e1c0c305650c06181830100b9270600e801f09a1236614088d88627239c156431186220c4c02e49bf81a603fa4dec313135d26ee0e284ba93730f4420249b7855e26d600d8008936715a414a49b1855a078c02e89af819e0aba4d6c1e5056526ae0f282b0935315a414b49a7818611e420849a58552082a4d1c3d708f610024d0c6a30a49155634c85550009181e34a8606933f00e4105499d818610122b9c6950ae5266e14b887d07c9266626f8522932f119429446258c4a0e22440c88101c1265616a82a69327148c43fc4dd0aa5177e053845f01d221fc2ef499181ce24fc191498d829605244c6498f8b3e03a24c6c2af0f1d262e071859f8b3e19942f2829691c30f0c1b3441585620abc12b88e086df10441b78414931325fc4c3c6370a51261617382b4930714ac4c0c66f097525fe22f83e492fb0cdc25c463585c20a822efc5df0c6a25ee14c89798a3a0f924bbc63f0b7925d631b83e492e70764264497183c2228a161c10d058525be1a484c892db09ec137805c92d7149c475c66f0971238e292866f91d619ba2d0c8e30b3d166e34b859a8adf15bc2d0457f8afe01524b4c88101d1259e05b82a28b8702e4151456b8ad6170a4b2c3c500aa189c34c857c92c707941564961909207fa2e0c6970b81212642485c092bf2124309461f8c3e0e224aec1630639256e1e883e292b3034c209495782e203924aac46112a1254e19b88cc92a30cdc1f5494f85ce0ab24a6c165129700bc074494981a60aba4a3c0a707cd193e0f082ac8c43193c2afc3890abe18824a2c1d7099108f6026823c9287053408949418cca167a49fc8490b3521e6143886c8303060443c493d81a60ac249dc9090a4d24e62938853063524de0b889359136149a499c0a7053918fe356863e92630bec163492f80aa0be4496c5830d0617c22c6c0050162155434c858c8d571aac35685dc84eb09d402e461b896200222abc5570c360e22495c69b0ab124a6143829b124f2184293445189d612e20a8c15108a2125a492c3d10805248e1b2806d06c1248605382970a3a0f9a48ec1bf0ee9096622f891c84a70964129820a923f214c18f491d8ad20a6c28e852907d218de35185e18d2e18da2b4c5e10ad21a8c29444ab829212aa48dc21d058916be2d7805d021a0c2416345af843616ba48cc61d071116be18382c48adb15b42d74917850e0a6a48ac1c90409244e10e82ca85ff0bf417f4911890214da439c873058916b62d6829c861b0c34162490f83c60c1c155466d8ad219b425e45ad906616b2114c4f90a590866114822f09da0862486c4e3086a148a485c2e7055d242629b890791221a72482c20b03420832481c45f094d240617d82ae846b087411a48ff86160aba47ec4b3072923ee25e866f0ad6178c14e45ab8d4216aa47cc8bb053923de0e788f584f20832479c1e50411225614e85678bbe159c44a48f189f2149a255c4ab032523be18282ae91db197425245cf845e173c29348eb8d121a92474c42f0a45013e1d5804e91cf078400442ff85fe0172472c66f0d1218e246dc1e311b5238e33286a691c3052c02e48df801223760f082b091b70c0415545b18ade16c22e7c6a50d12173a46cc27300b919ae350866a83ab083410581a103a9235e0e582a091ab10ec469c4e30a45234621d8522874b0dec1bc83a50689233e232811e919b0f441f348cb8b22168e34d85a291931b5c00448c78d8e20ba462c6d90011230e22a83f0918322f414c48bf8d82002245ec5e30ad619bc25e48bb906217e235fc6bf0011171e34d85c691730f2c1bd48b7887610c440348b58d8e0022459c6970cd922c63628008915f0f441f448ad8ad218dc1f544bf8ad219b425f48ab8876109440845b98d0616e2454c8910cb5229e1d38342914b01541c4857f0d361872451c2ad0562054c06c48a186620fca44fc42b113b11d41f8489b90a60c8a331c6650cc522662198522912f128434fc69f0d42197244ac5f90645221644286aa8cf31a5c33c489388c205ac25048918d5a1aaa447c6790d2e1ac2446c1ab0011222e0a680d69113120425048878d62190e34b8642910b1ab42fb48838ade179a440c5df10ff1a842cc468b8a3e14a434586ad0d3921f631d85e490f711a42944879831e017243bc68b0a3d15c602a80310afa1a642b8487581720a9a439c21d001121c6025823c8b0f18342b2c0550aca161a437c465094121b60dc829490d70a14019820a90d30a1c433c1bf0529219621387d690c705c418e486190661a8a31dc56d0c75217e143829690bb11bc239839490b7214c18e485982e2215e18e88558a52214e2fc88518d421a7a427c1cd00112136334884b8d5a19d225ac1a50969212634b85fa908f001402a85590d3615fa422c11f0236011c08185790abb00142adc55d0ab5210e14a8841897620fe2f1883d8d1219ba41dc287052918062b7860090731a8431a4837811e0a9a41ac0050712156c34a861e906715a42f04563800a15942b148318d42177a0c5c05504d615f434c85d282fb062c0be805c905f072c004482d89ae0794105482b866e0f8a414c1a30011) (ReplayFast.packedGroup 6 0x20d2244c405080e0f642ae861f09121582565c0c9018e211a44dc89b0a5918de294863713912b2617082a1158f073433d4ac58d5a13e4352c83d0d4a149a561c4810a6528de0df88428ac70fac515833311490f8622f85290d4622cc2f0869d066e25444be8abd07c613dc279851d07aa0f843128a370382158a456c0a108d222b443d4ac18ad227ba356c4f90d5916a615c82bb09da04242d48624957f02840b1894a957b0f4c22d8abb955214a255cc45f115a149255ac2e11569240e0b28902956f184c3514ab585422ace0e688b495630a84557c1cd119125ae19b896a90b3117c42c4aad913614a2456c8ad0d452aae428852895531a8c2f083e295071fac5414aa784c624da552c3d507cd2a5e5408a96954711e429b4aa190a223c209ac2eb026a0c7254fc24d048e07e254ec28d0b0904d609a82ba83bf077c0fd4a9b837e0a7254cc26314d52a5e54a88a502be0bc418e4a9584c20bbc18d4a938b8e15fa438c87106512a463358a8f867a070425e4a8d84d22292545c4eb114929a653482b8951313cc2934a878f9e2292542c7cb11492a0e3e388a4950309a40b6832294ff1c74170875894fb1c64170875494f70ca44f0896c8c4318842364a79805e0d9a53bc3af0766127a53ac32f06560f8a524ca49114929ce31f840490e321c41804a7182da15824e1c9c301cd0e761ce862494df057c18e4a6d89de085a535c1710645270e4e181fc94d30a3c2ae4a678fca0e52532c1bf1265298e06182ae94c309ec30f4a5f836212ea52ec289051606f42ae8a1894b700a40b680e894b306841564a5782d60c7252ac28f07aa1612529c2470a69115e22b84a08bff25042ff831c94a318942b1828d10ed293e1d783b3094929361478876873b0f941ce83e694970e5c2534a49865e0cac1f34a4782be0bac18e4a4584c20ba418d4a4382be050c0724a4187a6110c1f24a3f826e04e429b4a3d876a0ecc2994a3b865e21da51cc28d146d28a62428a28946f06c41f08876946b029c50e4a33838e12f2518ca13110a0c72517c43513f128b606180e494570f4c22b83e494530bd429b4a27896223124aec2ed12b90a6625e86730ce2220c31d82990a3a251a512c1d701860ac2205c40b0561288e418829c943b217c1768a1c944306fc25d4a1f818e15722b3c56710bd287645d831c9407280c20949c383ae270a35cc6b901c9286e0dc889494330bbc178856083df07bc1914a17878a155c3134a158cd61842509c2ed122128463b48394941f0ab4158815301b1283626184e6941705c40b1871894131e0c1ca4a07834207aa502c1e91161280e06a84970819280633584bc93ff0cc425e49fd8a66221c20049fb87860f044d749f989b2148a1a6c5610c160d324fbc1bf13eb0cdc25e49af88fa12144524265804607ea021c265008608ba48cc3d507c920de05382968da30154342850a8d9f073415046cd8df212c434646cb86aa12c431746c9835a20da35dc26306351ae64d384a08d5b06ec25d46a1837607fa34dc46502d6046a34cc2d910e11a5e0e481e105620ab4067830700ba00cc13b8204879f0bec1688329135e25b2161c035079e01fa13dc28905161572137c2d104de09ec17f82c300b9113e22782ca8d2b087433d46938aba13dc30f4691847213f41ca468f8da60022346c6b900111a2636180088cf71b3c00446658da2002232bc6bb0011192e36d80088c8f1af400446318d960022317c01f0011188e364800886af0ee41ab435387720d4a1aac3b906a917d63668008869f0ec41a7434d87620d321a5c3b106950d3e196834e869b0cb41a6434b865a0d2a2f9c5f50be517662fa85d88b9b17d42e645a98bea16a22bdc5f50af50e2632b838880ab195c02a40058cae00121eec69507b916de34a85b68b271a542c9458f8d2a163a305c6950c150a4634d82908c071a6c48c45598d3615622bbc69b0aed15f634c857c8b8b180c2e245d18c0617422c4c6970b11184e34b86128b0b1a842c2408d8cca023230ec6650c8d185e332861680eb1a2403a46158d1219ea2edc6890c29112e356844a8a3f1a4428f458b8d26147a2c4c68f0a3d1616346851e8897192c22543dd8c5e0f722c0c63107b90e2631183888523176c148408d8b16023203ac58900e901562c280548afb15f402a45618b020152002c561000912ae1da861c80fb01f425543dd865e0f72286c3b50a190f161d783c48a170ed4285448f8766123a246c3b309190cfe195833e878f0ebc1e3403f803200fa01dc019007500f600c803c81b3006c06c40d78036035a0f5c01d03d5125e1dd84968a230ef4288449987761262289c3bd0a2505461dd81509117006c44545838b060152495c005125616424d4c469135127ce35189f188be14a2341c28b051206f42ae42f78d060bda4f7c0a710bd15662ac80048bd717ac35086ae93db0aec2f7c6030bdd17a635685e884e309fc138805c93d7042415f49e990be279e2ee88778d5a21da4f2c6c7034a00222adc109000a156c2d2461d8712142c30e869b0d01278e21b83cb0959278606a82ae92f325e414b49df90c20a724eec9750a5119d635686750989103e069840e93b701744ecc01b003a0aaa2f3c6030bce219a4ebc1bf0dbd16be16c85ae93ab122c24388a48b6716cc02a435b893e0d6c200417580aa05d42d9c57d0d32)) (q (ReplayFast.packedGroup 6 0x27c37948a389b6148c451825b84b614460f284db0a222db428a820a9147079426d879d13820d4c21d88a28a73119444b425389b6148c20581e516da082c129851503ca144625782ad0a721442205c1e508161e725b6c0190c351c4e389839496d719e4358853295e30d245784af98e8a06e4393487585c221d2159caf907d909ce14082730602017406782b296d3034c20e841296cf26044784b6588ba14a2266c29d052a025c05482890a521574293845d08d613325b1c47b06b515562aa8605067d2d8606780fe96bf04040a480fc96bb0794105810101fa052413a48fb87e20fb4047833111f524b649683ee96b7091c12184c696b307941034b57836e071c13d855916ab025c14b4b53836e15725a8c18916a108f613c823c96a305ec02e4419883210323d2c1fd0f4901a6036806909492d3e33586ac920f241c29a4b4d8836148a5a5c25d04152d2620d83f0968f13d42934ab986762ae25a2c85113e12d0e02c803c968314dc4428862967f122c29b47a1852e1e84294436b86d6146a59ec1711677117c25048a98a6e22a425040d78836035a59cc095014a156259bc45b1149227605c889c83fb07f43bc4b35816a0fba599c8510b7d285625c8a1506c12c964d18b250a5123ae19b845f11d614b231ac1cf0c692cc626d8522965f061405a80fa965b11642944b2b8a52149c1d184590c3d2bee1348afa964b21443204b23890611ec4524b1d8c2a18e258dc08f162b06b4152488191020a7254bc09f02c625a64b4829c93a320c43ca85608f43023c461479790621e5614e82950f27028c13d47098afe15842ac827b01260a5a362c45f0aeb029c29486a90d46220c2f08978899b13cc30f44c184f621da1b1c84b128a0ac21afc1bf0d4a13020fec1fd163a1e7a0fecb1516461b140eb849b06be0fdc38486e70f261e5c0b88b1b08aa116422f85750f36023c3d1853d0f4e27440fe872903ca2c9c3d0879506920d8c266850516122b0a266c603099a17ec18e8a0585de0bc445244cd8c8619e420380c9099a14242bf4363878600ac252865f0c260d8c19883f483fb0d7c3d1853d0f4e126c1fb89d116462c6c22c87090dce05c436281d70f261e5c59284a5140a2a5c2fb85fb1122170429b82ef05e22294134806d03f9281627985270d3a2244561850514092c9632d86670cba22443008851164a2b0a591c46316372c8c3d14575963615d43944b2789c623a22bac5750d892c6e5938b1b0f4d2c9e5938b15962a1e42341c29d0d060a5a4c4c3d108be2622593c35f090214bc24d87090dce1e4c3cb831702e2154c5938b2301d2117c017879b0f2a2ca626e88e8964f165c2cc859b112221442fd8533164b149c2758a969647126c1af83f70e121b9c2a4853d0f2227440b88897912e14a2590c88305292c4618e893f01cd2c1e34f8528940b28143d046c58e120d7c1fb86c511451e7626d84d08997023c152435f96221e543d1853d0f4e15243c887090dce151c3cf81710f3a1e5c583852108361e6c22f88590a520bc434e86a90d4e212c300856f0cc60c8c25384a104ba01cc2988a190b262c8c3948b2100420d7c416820b0f42075c2654b21964203a2591c02f12962c86073809501992c1e58887950f4614f43d385490f221c2437385470f3e05c43ce86c50f261e5c2918b0709be1e841aa8729082600bc06180e7081a165c2cd8a0308f222442fd865f088214cc29b84a5152a2a0428282f107822292588c7a30f3a108c58846b98d721a9a57bcaf70cb92c7e21188d28cdf19bc4be47098e122c762a387a29613223c26547098e1210cc3cd842708761e545848b1b8a7a1e8a58cc08101952c5e1a4836696131e741e8879f08be2744294869d0d461a9c31f85e10cc60d6c1f147098d8a148c38480d3160e1e8c26e8b08962b15243d147098a461c243d08b0789a61e8a384c7a30f3a148c3cf80db0f261e5c29e84dd09be1e9c4e887950e520d241f0879b162a132438483490a521a7431f8b07080d1c2622a846507e202d43844b158cee19f433c88510c3a1ac429389a3080e100448884f309ee187c0a083d90b26032a589c4110562095c0ab8314959f0e342268ace962313742914b0f90a224b41f84b0d8a4e14a42b28459074613cc3124b0b854a06b44c14b0986aa104a583c0c30ef2075c1584b058902120c4974b03910e101a580c0b705492be619884b895d30b6c15048b195d2101a06bc41301ae10320aacaf910c5035e0aa80d68aeb078445840458afa15d40224aff87a2100257ec0c301fd2bee0b983228b3f167c0724af991760a5a57bc83907c92bd604f829c95e710040f8c6410c8a19ac2ed8615097a0d940f884c895e3131433c86b115852bbe1e883e508022bb641c864085330cdc14c48e591ca0f8a575c33107d90a66053829895d3187433e46618bb61982453c8a707e12b9e42481fc92c32584191443188620fca572c00f008d2b8e0b0831c90fb21f414b4ae1814225d6234897510f52b7e55a874695bb106c206460987a20f5426485590c120d2a13ac28504e92b6e0e782d505412b66418883912412b5e198837495ab18542fe45878236047c09e80470aee15fa14cc1bf0531076e26384c503b6161a35cc9410cc61ae22c3c58706952b4e1e5837c95a302d41f84acf86860fb204ec023013a03a2566c3d707b2) (q (ReplayFast.packedGroup 6 0x225c17782f104d211642318a19162e21043ca47998ff21ccc28087f50f820eb41db83bd183e1f4c3cc84d3138e146c0eb825d0a8e1fb41f087e511321bc40178ae714d5307e3fc87f509ba151c474837311a214f43f687e508461bc43fe845f0fd205c424088968f331ccc3fc87f50a7a2b143fe874f0ff21ccc3fa87c107720eb41c8839307760e2c2a387ed07c21f9456e8c1f0fd20b5417087990e2622a617688a8985b1b144b286f1084e1fa2615c5310989306e0f28c1a984f06e414e41a383460a9a611c1730ac92fe61a4848e8beb298c07245018ff20e4c1c585010bea1fd45fc8c2309e2309a614c1bf03f5309e35287690986307e1c984b505412fe62788bf90a7a1ff25fccbf90a8e1fb25fcc7c1075a0e441c9838b0a4e1aa430088830a921ebc60f8769037e20ec3d282d90e2605ac5fc4c1f87220e4c1c582e105aa307a60ec2ed063917d63fa87330bea3072612c9650fca2c9c4b787d2983f1e6438982ed14ad17d63fc8c1f04f2137c10381c90be9308e3f884b10be9308613388a4983f1e0c0f085f4983b0e4c1c585009837135c4e3483f837e288441f883a98332ee45e5805c982f117c44d4c158636304e42988f0982305040724c0f900a1dcc37d86c5102d1a963528a20981b02cc14f4c0b8d5e14d24bdc0a708be149435486a3110617844bd493994ea026c2ac492b92562c62489c91d0e7d23f639e81bf0ee51a461be837509b2007a119c21d05b20b14165814f11fa001c48982710d21069616c891b05b223f410e8233034a08ea119c233000e302c0a78271043a09bc12e82e709e224e43dc4c0b843a0b64165423391fa087416c81a5046523f6489804d11f91a4611c84ff0d2130260e68874980f0a7444a883302c205cc0b885fb0d461bac37786ff0dbe301654a8b0c9807027c0b188949803109c21d835297ff209c40c8bfd8a86208a5fdc02d11c12fe6191831d053a0a541348a1917ef02a413d491385b2043c4894bf5812a246217ec2fd05912b0622f8ac097e7070c13d492789f20714493829c8b9f13e40dd85ce97e30f843bf424f8a6e093c2994bef80aa1a125f6c83912f514ae27c81c50a55282623b8471141114ae48b88610a552fae2a4878c97d3043c1634b17890213cc452802b0786129432d865f1122184c5618b1709552f9e04080cc911b160c2ca80cc82a3104c56e801b02a2223416649c189ee118c2964695837e0b9c3e187e30f2617e45358a8104c2098c3a889c110661a8c54485270a5213dc23284590e2a229417586950f3527060df82e701b60a7441d89c10f361c5434ac2d90d2a0b125f2c5270a5213dc22c88a48f2720c4428829d052a1e4c5e04be3863a17dc4488534915311940b58481115118de234863697c32ec430d4ba381662e8a2d9c1bd035e15720bbc5b302ed1b2631e867307ce1b2425e4b7788c202b41e8899a8c130cbc3044697800e1a5a205c4db0815259622f85290d3a2244561863f07a2120435185e107c61a9c331835b1222093c4928141076a128424f8071072e2592528c32b14a1158e5bb856288130f5c2044b6387ae2d8a5aec4d716b92eee1958bba93f70ecc4fd4b0587662c12591c3b3164527561d989d4935f0ecc4d7455586561552566c32f15992a1e3fd8a86950b1fcc542441597621052107c28d041d263603c898c92e3001c4b8423d89fe08f25efc2e115612e162a58b8497bb02e433d435781661a321aac7f90729007e00f83568583007c1aa420f841e0b020d3c1a703d52c761e88349066e132458e83e68ce3030c0ac80fa8c770d241e88337097a19a4338863f0c2e18ec202836507ce030c010808f01f9228604788a0931b26340c94a33867228ca438c2df10e12f6e32788c497b3289c40f4bd7858a08744624bd583c223125e9c207039223125e8c01b003e104a5e7c1e5141d0d4e00f83528dab1b544b889c4979b0bec1564bcb83c60c1c1564bc995ba2b3c5014bc795421aba28ac1e509a21454103438f871e0d0a5e2c63f080100f603d803c8817102c2914bc3878605cc2534bc195122caa5dfc64f0d192ef617085c297770cd419c8834807b00f41044bb98562054c156451f880a187428f4bb785a60ac25dac61d0ce12ece23c8add0de9229e45383f29763006c00e82b09733193c45f4b7990962512498cb790561239e15682d3803a239a140c14901b1053617d82d3055e0ab40f18b99050201740a68930975f06740ee4bad85de142429a4af782d6118457b4bab83961a32463c8c705412ea646b868e96ff2dfc1564ba7839619925d2c1cb0d7d2e8e16b82a29743072c3254b9f897e1a8a5cec1cb11912e6e0e5868e970f2e1c1524b9985a62d441944b9797121ef429e87b88a97151c2a587b8972b20742a487b697271ecc2a4880e972313dc3124b8f916a15244644b8d9106245a5c5c4850a6d2bde57b84a0971315042a48824970f023c4c44b858f6a152440b4b838f622e062a4880496ff07843324b7d83c21a3a5bdc2e1053d2de60f088be81c71684071437387160edc1dc834506e52dde197832b07d100de01b820c908f05cc18c82b9033209044234b7582e2252a5b9c14d01b12dc60f482b096df00fc07f4409912218fc243844b081214dc09e80ca96db22cc25d48a388d2272203dc20700f60822129c1e504a6228c15649c1815a) (ReplayFast.packedGroup 6 0x2084213843b0866204c3f0880907a20d2422f85ef0e4224e43d282870d1524e63a080cb0f372d443ae45ef815a2622065c2630372289435d82e7055e0ab406181d712ee26e2013c939116e036c0658427086632a439a88030fc61f0c3ea8481069231e457887150a0a009c3a88c870f4a284c35b8601110617bc3cd4c99890214a444b8b250d4e05840b98663114a0f0424f40cb916e1fdc3e6881f0e7e201c3ef841d10222bc424083490a0a31e438f8cad0f4a284c35b86af0d6a220c428861d1076217c5958c99080d009e2408263037231ac17880270802101c28e83d901960a542c988330d462caa013c1b90c92190444185c510a221b40ff8027165532b640f841d10220d24240873f0fd21d6c13181b918d60b9c15782ad0186075c203897792ee07e249cc3df1272109c6368939084e10ec0d7c9650fce1f143eb880d08be06bc29449398fee1f3440f873f12ca117c45585290fbe06be34e86a90d461a9c44886010bc2198c5d68ae3178602142bf8561035e06f42d9893907aa25fa512c5f70bf618fc2e089b9144a07e2655c71f08661c524bcc831107225e2654c81108661ffa635c26318d5095616282ad034f09540d34ca786922bfc4fb8640947f093c250849f147e01c40ba417786360c741348176994b0cb419787c509021002651c28710ed32861438c1d148a04d40bb82ed00de0c6a61fc71b06921c3a00cc019187d327e131832298c702cc1578c6301f12a4e5498216993b07944a78910993722441274c99810216ca64bc269143132560ad81670ac1324e2d983ac953702b454d4c918eaa06943474ae385e22b8a57fc48115fd0d361d8834c991f224448887c4991b0a2c06543ad875a0a52645c561143209841904c8989d631c2643c1a50cf5211e4488a128f371f8c3e1879b050e0bb460e883b10be0aec18d81bd108d32160b084a09907317c15247d381a61f4c158414b80ae052c01f80f8978f2f1c5094c639746318c18a482b88d214a435185e11055320638a8c7f890231e263ec3e10fad07460f481d098eb24943e787fb18e92496600848114261abc35a88510c3a2494478875098c7015c01f4c018fce1f14631873684b7079460084db04b531ee38a8c7982d614e257bc48115ed31de3e787fb103631d63a087e107c22022639c4ab152a212454f4c71849e12ac2994a0194021aba637c8bb107531b639b89650e69179e48885e70d6d03ce0798c6098d70c6c634c5f718cf224429b4c65834a1992631c7d707c21ffa57bc3d115ed009e013827a9437098c50d49a9815a26a428e89dc810b117c29486a911061a744488295053a021414480af0ab215742bf8a19171531860c1841498bf072c4624c5d8a46134c2a94c5b91ae231257bc0ad15ed211e041884693ef19ac4fb4c5998a21d6a62bc9810a4d3156182894898a723140f482ac98a31fa438f417f831a05fc02e4327855e0c9c180803501fd24060698900989f14f439e4c4d816a229a625cbd50561312613a882c922b09dc48a88c488e711cc1aa4c4797620c444d84c4580720e92621c42712b1310622a8ad0908f05844234c3f806a01723f2c43901a6104c29184d189b6138c160425b89a2096c15644cf88aa11941f880b50e3d05360a68b4c832b151c37d414d96d2133c49e412f828a24ba095c13b0fc900760a6801d179901de095812f029201dc0ca4c3d878a127a61dc197001130e60f48a0e986f2d4c5e04c358962191a619c4b117a20022618cbe906a930be29e878a985b05040734c258a7a14fc40b498583ae261260fc7fd0f49306e40d8547104930660e281bf0e452fde0d2868896bb06943234b51834a192a1b9c373183123661b988d884670dcc119485d86e62172438c37310e106961b981a484e70dcc139414d86e605325a5c37316b92bce1b98b5084eb0dcc13a4a7b86e629ea4b6c37312d91a5e1b9869684df0dcc137439586e60e521e7c373079d0c061b9830086230dcc18849b186e626c24edc37313b509c61b98270882b0dcc20a418186e606022d7c3730b5d0bfe1b982fe80bb0dcc02e417d86e605f24e9c373034a00224e3c373034a22d2465c8210962192a3fec3730e42069432547f9951206dc34947f58a8e1e2a3f8c71f0fdb1fa43d24327864e0aba3f4c373034a23123f2c0870212232c06647d383d223123e0c29511f620cc4e947af8a8e20123ccc54710391e0e25888c88ed312c434741518c5e05423a7c4a107321292399c56f0c020ac415680c305ce039c190802116951c4e40f84df10391bc626d88988a030ccc1f143bd869210021ddc2e107250ee61fd8876876f0e6445243ad97ee0a721c9c0b305450e462d9827b01360a5a1b9c7f90fea0dcc2a487ae86e71fe428087f5076e0ef41b984df0a36097413c85470a7a1d3c3f687fd09f2305447882e70d3a24dc3c1884b0de2306c3f882ad055e075c0698c250fd10e2e19b83d109020d2457943738e661e643b487f90fea151c29e87ed0ffa0e2c3e984dd11d20dcc61687e487171fe43fa853d0ffa151c3f681bf0f820ee41d683bb07c21f9456e87e90902271c37884330a46134c3f8834915e214241c58ae7112d0e2e24087c1075a0e441c9838b02b205cc0b581610e262c3405a869d01f618fc58bc0c3080d2b9e22a88fa938f12040df87c1075a00bc0b88b4112c2)))) (q (q (ReplayFast.packedGroup 6 0x1e7c1438cad107620fc2948a890bba13dc31083d710ed02c62a880270162148c62e855309ba0b044ac81af019508ce15782ad0186075c45841af816e229a0aec737158a1d4a065c0cb0f621edc3d587b3170e06b431d40cb82ba30042408c790e021c5438d870f187e24e4065415d81660e4c5d182e103fa24940618c6481971c5461f8afe8163154401380cb0f5a1ea43958761035e22642a984d316521edc16087ab037e2da43d98481069208cc0ae879101621c2c4cb869d02d318fc58b898481630a1c1ef80db022a02d40b486b70d5e220c33588510b0a245c5198bc107b2163c05841698902230c294869f147d057644c84d30f6e2ca43d582c116d21ecc578850909021b1c3d682b703f21c2c4cb85390d3a05a40ae889105ee14da119cac50e8d07e61198008835f032c3958551004e1ec40d781f913f21eaa0fcc7a90f5a0f820d7c0cb0f6215440138c6f12ca1eca065c551004e06bc44c855309a62ca41608b6901961cc439687370e761cbc2408af1069231e428285091932310438040cb85822da406587710ec61d9c3b6876509022bc41a485050a1231e438280b511863262065c2c116d2032c0fe82ed050e179c14382ed101a1f1451b81bf09ee20ec15485dd02e622441c585368197032c24081f90ce205ac5d3897705ce0ab415781d7018622c43e887bf0b8d19c60df871b0e221c343878c3f15e214142848ae7193107e65d880b513a606fc240867105ce0ab415781d701862c0c13181f9154216fa581c7570e9622c64b78349116119c62408c6b12ee19c424087570e9624441a48b0281970b045b487e70f8a171c56280ca92ef31a418e487f84f62f020d7c0270aa231742a8802718de31b401385510a46154443f80270aa231bc4bb81fd035e1d8c3b3876b07c21d920d7c2ed035e1ffc24081bf18ce177441d497798c625dc3b84c63835e2b143a88c8718c61c52637c52312b221fc1604c6598c203ea5bfc88307e6023c14e45c7932e06e6354800f8c02220c5bf40018372098c64f81730afe171c00086a911e1000600088830ba2003c14e4ba7974e3192631cc6318cb1aa44cb4c63910618043f187c316fd2e9e44186010f921fbc5bfcb7916ab324c1458b5496f32a5464a831d192e0c8a589c0d316260aba4ffc9ff07dd2d460cb821695ef216c4cb49c58fd21d6a03cc0d301fa03ec03c841484331abc42884cf0a51003e00782188aab0e7c2aa490f90a2265a46fc073094917b63a7861e88af11f422b45898b1217b2154cc6f1839009e5f08027055220844878813138a10ec3f083490866202446f80c301ea26e432086450cd61854577833712de12f40eb8b5095df137c41249c58552209a13bc6030d021432136c1c9040a09b413b805c921f034c46fc8dd0c950aa62a882a9004e319436980cf01ea237c4878275102d243e482868e91bf137c40b42a98aa2009c154890f138a2ec407788de938b10cc152896518c5243e213890f01de2374332490f884e2e9a154c551004e2f8415480ef11ba2714219843b121e1204047867b0c620d2422f8aee921f109c33242a9921e03d4067801b0aa210cc01382a912ca201426f8b78855303d406784270a422dfc00d82a9041609d4407490f804e237445a80270aa223742198427121e22fc332867b15ee195a487c02711ba2f844e28551004e243c0fe88dd086610ec21386650cf618c450983490d6a187457f490f81f2243c1578309176201722dac5590b6a07724c2c8911309319646e868e98c7072c33d4ba7974e0a924c2c84b0a6e26142644bb780be26c25bcc275120a19ea07cc033030603e25a8c1ad04110e2e29a8bad0a0a26ba079c0d3176d009e5f0802701e6206c410838b084e10ec21988130fc220241e8834908be31f404780ef12fe0ac45bc86328717209c079cbe101e61cac3da87b70f76109c21d84330f661eac1c587b081e7009c5a88551084e10cc405880101e60a9404780b30c6e1c62079cb51004e15446328be1102a109c405843b0fb20d24219880118f611a438c8a7d01e6318c06189b919572a843204c7b835a0f4463d4ca783ae2c7263ec2a5035a31ee19b88e591ca12f2632c2a1054603bc653868e96a32d4439f8427086631b25a8c02717c22d44213843b0866319465487d51006120457883490a0a142463d87c30fc62e8c56487a5195e1d42632c9650876109c3f387c518f9318e15782b104ae318a5a8c02717c22d446328481103e22dc40387df016e2bc41a482a30a0a14246588c79195532c63e687f705ae0b843d2875b195f0bb450982630d6e1abc35a860110a2185c30e831f17f6268c0b089c1114931965a88c64994f06841584c65902210744034b5192ca009c5f087f7103e2044455845f01a61f7c15882af04ae0b9c29481eb0d3a1a8c35381a1112217843318bad0a6e14d45e182a5090a1414047856281971c5c6328752804f2f8401387610f761ef439587b50f6e109c21d84330f661eac65387b0804f2f84013876f1032205439c8427087610cc40587d910020f441a480cb16a21e92605c5050b0a302a656c69d0d5217a43008ca081971ce44d48719019632424d4c46913512d4614381bf144b279c41d402797c2009c3ba87770ee21c94213843b086625de3b687650ed612041e8834908021dac49cc33703e1009e5f08027104e) (q (ReplayFast.packedGroup 6 0x13a41c84a6190622aac14b845b14c1167630a859c872302140de8390954320dc5f9893289b7136c5ac4a1390622fb2443c807004e206443ec6c50df903f6275861e804f009c07e878e8b4b1694085463781662dea2f5c09b10fa0fca1bcc5eb057103f61bc863701fa221c0004a099586322429349198afe15845ab83ac91cb070c0d985588c6f18dc01387848c6f03f4000802712ca1e1c21386368ef31c7c3ba81cf181913f62428c8489d305cc1908073094d0fce04d8aa486f720ec3558a1281ef03dc15242cb84f606cc14a4001804e1e24013877b004e1c9c48c802700020b2c3af8707016e05ac51f807d05460b543a2826318260c8a165c91901fa1de44c98c4c8003009c000877d0f02171c383400192320f7c01380db022a0b2c17682f105de01f45fb874518261e043be87450002327c419817306d71a8c58642cb8596246405a8779004e1e1c4888b0f0d5d0b2e48c80b5022a03f41ef8779004e036c5a48bd108aa0b2c17682f105de01f429486a90c02220c4e980018f021df43a28af910da00041bd829c8597246405a80fd16921de41f9802708aa1e04504852909d21a7435488910c0214dc29a86bb152a0c6c18e84790a061e2c3a288e504ba2b7427e86870a16130c16084dd06d504461628111059529ce60488c4947f05ac57b499b8d46265a48cc02713361c9a0a7c09b123104460a78110944b1d644d1c1a51191266e07e80270f0a1de401387810efa264c5f8439188be14a43548601152a220c2b08391010908d60e68234931b27143d2406d80da129a49cc26902ce0c82472c16118451de63bc802708661e323bcc0270ef21e2246fc26318291de607e80270ef11e9e2aa86a88ef3109c3c289650f0d1a465ae87228aab180435d4379804e1e2213bc06f11bd08663a38ab3054d07e60e688c481fb009c3c6407d85da1de2013c07d004e221c10c402780fa02c401380fd016e209c4c988a681fb009c10c8c5d01621ddc10c807d0e8207e407e81939652209207ec0b10f7a1c8440d816b1042009c3fd87cf0fc20b044ac8813069206fc2328193011e03f4010898d12c203ec1348261018609dc2ee88410c7e13dc2798b23080d064e0df889514360a74555826904c217942f188410bf215b441e84f7063a28cc2c340fd837e03f40808b5f0186064c02f82770bba178c420863f0cea15ac27b84f3080e2a7c5914277899a0a5434e851d14e507e610c8027132602c43a0877704322084013807d016a01e440983790042206c3de87fb0f9e1f841a4855303f217742f18833037e18fc425856b0d4607fc42089a3098a2a2413084f704ed0de601380b106f201f401380b110360d242a98777037e02d408081830db62d7c02e823f01fa030c3e781f90bba1794420863f0c2e13dc279840717f62c8a0fcc777037e1b6c41d87a703f20f96562875c87770a7414a84bd09760a2414580150aa90dee144828b0b190dc60a0840680fb009c10c8637004e08641bd80270432264c0588809004e086403e83bb0a460dc44ac881307ca26343a088210fc224e406180fb0562023c653437186e20b021f2c82101660a9403c8993035a204c31d87e0877701f40588027101208643bb83bb102602c4013821900420f9451b852287cb20843e783e70fc10eee4ac82c106e2148a03ec027043201f41bdc9f9016231da03ec0b1004e086403e837993261f8203ec0b110121d04013821906f20dec03e808f18de204c41089390186329c158407d8162206c39084610432009c41082a501fa040403c81ad018601f440983d112721f84348833111c90dee0588219004e206c3de8379016628945d183bb01fa264c3d380c318e90de605888090eee1d043de821910361fec01383790e421184056816b12f217e432e8323063a224c1348261028a15944978659050e2ddc4cd83d3091d0de63a088211036289400f845f10260f441bc808f07ca192c31e888310be1e9c0d28c270eb90de640980fd018624e43f0881307a20dec32e883907c60cc451b837886f704040ac84a7077e0dec51bc4dd104924e61a48939137128960698c6101fd086641380b1804e02c410c86378c6e148a417c82f007206ba4c2c08f12a520be05b80fd054a006c417492b84ea0a14067841516c10f9e1a480db07a20cdc31d8365036e071c30786110c7e20e44dc840107ce050c040892a91eb137c47a49259132137c3b948c391ba2322443c8990c6f137c2a9462f89be18da267c4df101d086640c87bb0162009c267862f1022259464e8219100d133e40f862f102212042678c790e3d133e46180c312ca201c05a84810db2133c080803300721f7c4d8834905ce101c4438910899f2594403848102b2133c44b48c392ca03e4403469f98f21c1207cc0b501f603e420a463784ea082a317c0d312b2032e46e862e8163009c2a880b10e72032c62e8993102a1f64160895910162b143aa83bb0e3218dc0d788008c6f18ec58d8636819715440138c5d019519c641d85dd106617a42fd8ca08197154401389930195179e234800f0b1f1aa429444c1850e2892065c0b1102a009c3ec82c112b2202c05887390ede1ed43e387eb004e154c0df8ac50c761d540658719001e19cc33f86a9097628cc4b78b65099a2a2427b81d90c3e177456684c081971dbc0df86d30f8e1fac06d811503f2) (ReplayFast.packedGroup 6 0x137c5cd8b7d040d102e17382ed0f3e1e2416b8719141611a405085290d5215bc2fa435785aa0d5c176879e87ab282c18e4333806208b439c852f062e0f7c0348ba90edd08b6297831707be01a4018876f004e1bdc116833306ae237c3aa438b82da15fa1abc2e10ba50cce11688df00621a3c01887550a5e0c5c1ef80690d9e1dba116c52f062e0f7c03480310ede0bb43cf878905ce009c37b821105aa0b5c3aa87191416098c113c4691559084615082ad03421a3a085c663149d00c6018852f062e0f7c0348456806300c40d6821102160c5c29780270df9042e01881ad0216084642c817108be0bbc17884e9054a293c59e84a7011e12045a289dd0bf216641ea8a6b12ae01cc446410b88be00c40d6852f062e009c37589650a521bd434e86a30d4e158c44885e10cc61bb45e182a5011e28ac08581fd05da14dc22f85290d3a2244176853508fa1a9c3318bc30d4617842f4897f07d6147419982b90716092c27784aa8217117c29486a70cc613f435185e10d5216c430086ef035a0adc15282a1011e0b5416b897f0dc21b741ea816b0d36042c08f85a7044e160c177831e83670b8442782a0806314bc18b83df004e102c173803106ae2efc37240318a5e0c5c1ef85510816117c034845702e213a4253803100e6132a018cb3d0902117c0b884a7149e0bc417781b30a521aa435186010ade17442f08a6b14ea2fd41318a190afe15cc2c980cd12ae039c05080a5167200c41e089fb001613d4108822c83670bb43d282e70366188c39187450c9e1afa311c2d515b60a842fec1cd0c8d06ce59e848102e20b9c22f852f062e06cc3a98745055e030c2b1874b005e298c07345638846264a0d9c2ed0f4a0b5415081cd0c4605c452782f105de06ca274cb450cb9132e294885314d5102e22f852f062e0f7c2a8806908ae009c42c83570dde259429486f50d3a1aa435186a7163e224430085e10cc61bb429a84e906362b8c3728503048e102c37c85051756132c2b145df944a1c72011c0a500450d5e2a8806908ae009c36f845f0bbe0b9c17686e503fa0ab429486a90c020d5c36e816b0646098c370857585aa15d21abc2d705460a840d083568bbf01a422b802708be28fc36e85fd147e177c36e45fd85c214a43d386e08bbf0a841518357039a237c37045ab834a1a3222bc4570ebe0b9c01386e31732117c583872508be14a435486a30ade17845fa85ab0c022a022d5cb3d09020bbc17887670ec61b0450c857f0b2603344ab8c3b1671115e01388590dc506ce2b2862d08be115c25381b3114a0f142798579866e2e7c29241b389ee06cc4d04575817a0a8a2b8cbb904ea081226dc2a1176220a225fc6910e01011646b8adb0d7d002e00580448743065c462439798b61cfa11eca53031506ce1cb839b097d038e13186a0801b00342b84013814216642cd85ab107217ec08f83eb06460c7454a8a8100260e84131858680d301a43d880270f6a1b14374406d814e117c509865d02de01b42ef40bf8aca26bc3168c3c810b129424087b280eb0cdc3d54069804e221c04286f3100205c40d982e705da1e140fe880500d206b434a873500ea07143a84075855e030c47a802100ea1c5404f80e3132d01d64e782d9047a2fa453340698de6200414981b30f0a0bb40fe82ef05e20b9c3f187c30d2a1cd45e582af018601a441985fb0d4629ac4cb85290e2a1154231845900ee02fc03a4077968e308203ac7e30ea2062c16c805f00ee04344ed40698f0a0b9c379880102e21f8c3e18795052a286428e805f13b627843ff84810806192431f856f0cb601a4073404982e21e5414e85791432028c5408269005217dc2fc85fd126e224442885291656118c5a384eb009214cc24e807486d720cc1b541b38fc61f0c4318155968217dc2fc847d112220c442885350a4e14a427583a30c3e1e5430f81b7038e053e349827b01260552042c887010a029c0a787eb0f8e205c26d82e705da0bc4177878903fa23940d681bf0e720abc0618aa50eaa06cc0e1857508ce29842cc80e502da1a643844a6190a22d1c5304aa5855e030c05388f5004227bc38c8a0b08d229960708a63955616624f7c2d9139e08f45f4839491cb1e2417380a7126617944a0869902da22540358a6301c11a6641986a30a5211a438c845b0a4e0e8c17681fd05de0bc45418b471921136e40b86d30f8e1fac05385d30d321ce447289ef126607f40d6878914ca1d5413c84db102a2a8418e831b02da057c0c58bad0d5e214429384f109092a862fb85f911222aac29a84670a0a071c5304a65814e239441b828912661f1c3f58aa1038615d422d84670c3e2d1c34e86a9112218042b785370a6a0c7418d8a43048e05b438448e58bba20cc44885fb0d4614d418e831b0a4e14a4123816d02be0e8c275845b15051a663e387eb072229922e9c719141616be2348856890b16bc13f86988723177441988910bf61a8c29a831d152a2a04293852902be15fc1d184eb08b6180a0a7c6c50109008e01180e8810b009c37b808505ce0bc417786e5177e117c29486a90c021bac37786df15f60e42042c45f0a521a9c33186a30bc21aa4300869d11221bac37785370a6a121455281ed0636053c2748247010a15fc2be85d311ca09aa552c45f0a521a744488537090a1a9c33186a90c021bac37786df152a))) (q (ReplayFast.packedGroup 6 0xe9c0bb86230cde17f20bbc1e3074e1bf4018873f02ee14dc35b86010d7617d20bbc73f0dfa1fdc24d81770bf22d3c2fa43a783c6207c3e685af10f6059c34e86a3112222cc29a8537175a14144ea833b071b13dc25c434583c61bf43ba86d9104600c4055852f07be155418483070302100c26186ed0fbe135421b80190fa62b4c1a2838d074e12644f1440383c61bf405587750806078c37e8555060e1b64184805d006206042d08811103e017c3fb87cd093616bc234887b1056056c34e86a90d461cfc44886010bc214d429b8bad0a0a140445787df011e1ca22d0c1e30062034c21080ff00f200d405982c10e3e174c43d8479121115560f1803112922044490840310f620ac35485550e7d02ae17687a503c61dd437e80ab08072e8c38f40ab83c616840f1878d0dfa21ec35486010d3a18fc173894910221fdc01882f1103e20ac39f8b790156164c201482b87a220ac31140ab90f61aa430081e30fee02ac5bc49218eb60b5445cc22d0541100e1e889751632100a055c1e30a6221ec34e884b07a21f344ba8099015615740ec84c6827704ec043888c84b7096c59848af9482159432c88a5091a0cec45745fd8bfa1d6a05fca77017d054620d81508ae311645924153976215c2030c9d914f5002e030800a8297054c0a5437397620dca28ac4d70a2917ae14585ea84db001c136423585aa08d21d5c3ab0685026e04d80d585160a5a00dc01b01aa01723fcc16706451a665218a41149118de4298c588bfb1c7c2fe87748c6b27644d845a185ce314c3c6451f95022cdc29443f388ce13dc29243e78ea618d438b41e39172078a1b1c3490c7e26741b141e38c6e1dcc1f387cb0fe6078c018890d0fba0cdc55e863d12420fcc2f18833107a1a8c4be8a330ff212f21f3c7cb03c600c437d8439166220743c587e5121a168440787dd03fa0f441a483e7050e1a6428f8021030e2bf22d0c1e300621bec21c8b31103a1f2c0f68bb117961f944868181101e1f741f38595004218cc2d0438b82be0e2a0eec5b703b918de0f18637130a07f4176885312fe29fc46bc8d7119126160f18adb0eb225fe0f180310cde24343ee463783c607b4018897f03fa0bb43f986fb0872234c59887dd103a19bc3ac81cf0c6e1c7443d84690d3a1aa442b88910c02059c0ad8bad03160c6a4bfc90d15b61f7433787588c5318a41e34933957e20de49f895c8c7b18f42f088830d4620dc499852715120a2414581c70d25255e18e831b02be05b40c545a1930a04021c8c1bf126620cc1c885fb0d460bbc17885a115022a242338b368cdb1a7435488910c0214dc5408a95091615822e4c5290cda1a8a2adc3b1076a0ecc4fe42918aba156c2e482bd049629b20cfc6190d6e0d941ff8536833718042e28a81152a15fc148819b033e07ea495c1c10ab90ede01785f70c1e1a745408a47152a0da42948a89076d23960b180a10aea21ea0f1c1e31173151c018488782be29c20f1c78303c5213e4d1871c8027058c2348013157d05f60be812c8b4314a455586a90bf2220c540883714ba24ca199c72305c20ccc15041e383c61e2a0bbca95063a04e40bb41e383c61cf22bac5a101c9078e0f185750ee6029c3e587f311fa0a744198841072217ec35184f309ee0bbc1788a810a52116c54245758aea07f417688530e3a2f7c427485382c616ba2bac0db07be15d4427cac50eb115d65ef857483c71cf40f1803109361bec3f987cb0ee623f421c85e7158a1c743ac8187109e03ec42980d3101d214e1e884c1134607f2427c71d0fe6023c14e88c90bba20cc0d285e90bf632840fe41e38e7a078c414c2a5158a1c4e557875883c71cf40f1808f0df602cc414893d055a0b9c389871d101e11a443d83d110ae1a74351815b02ce22442f08537175a14d41f484870a0a0cec5424829903a075c41482a103422322414c7f30f961c74464887b032e2b1434e86a90d461d64425860111660b545bc8a8f03fa15743048a4c83c700c41ac877908721bea01bc4e104ea00dc0f18206806f138413a803700b91f8e62f87c3918a078410347b592e223123d3c2e717b51e7e428887a84a3079436c82b1177203b4624420d803e1a42104c4e1007210dc104820d04a209d40c080d101fd1a561e886948cdf23c427c866e8b731b6415880ff03c606022cac34907a2212c44888770f3e13245d682890b2a16e40ee479f87a218fc0b488771372122c64647798a46151c2734631945e18c2394c437030203ec08080cf00311c4e0188799103d1bb601886ed17b210e42918b310e251bb6376881f0e7e0cdc37c87290fa62042394c3d10d2a17d237cc8f109f206ec5cf46ed80620d6421c85230a8e2f84273469990561c7234ac469155221ea065c0d3019610844ac469189c222e2311c6d90fbe208c21b803909c2317c495820c8bfb0b843bc450188d224e428045f58e3e1d6c0fc86368ba7108420743bd87a20ef220fc1e51662107c507457388b614a2280c3d10a0227522a8cc5f0e7d13f639482d70e01132e4ec89b10066063c080445786660a92205c6e705aa1b82199c33306af073c5d243338bfa1c8a116c1f90eb500c60188789045a206203bc25f00ed08b6018852f062e0f7c034876f004e1bdc19983570eaa304c297831707be01a4018876f0666009c37b822d0e72102c18d825d102e) (q (ReplayFast.packedGroup 6 0x1fdc3e6828101fa2f6440881730e3d060623784728273018c00086fd0eea14bc18b802703ba00b40d6806f038a1d6c4118279027208740b38181096621720c0c0630dfa14bc18b802703ba10b41f6416787560d0c1d482368273018c462406f80c60004489802d80c61e34016813900c61bf401c852f062e009c0ee842d0db20604348806f1626007c1288b4a80df138403186fd0a5e0c5c01381dd085a1b6403781668303018c411416780c61bf42978317004e07e441141398002018c3ba852f062e1bf4013849b0fee1cfc0dc800100c61cfc3ba87f70f9a003c35486b70a4e14a45b283a31512133441985fb152a059c50288a50a6e04e418e416784d21fe2016c06303ba14bc18b86fd005a1c7c07ec02708ea10b4568406f86120c1c13a818100ba00cc4d280fe805b018c3c68063041a00b43ef80010eea1bf40ee87f70f9a0a044088bd90692059c22e846b01fa2a2426685dd106622442fd8537175a0c6c18e806f13a90a065b480d313560b02106c02d00c61bf42978317004e077421682e70f1a083438f80b50995083603187df05ce00b437e878d129220444b1881f069200043ba86d90fee1f340b3845d08d603f45448bb7140903f634e86a90d46212c44188b3098a0eb407e84ba82cf14a42e489b30d3a0cd419c82890516260c13d855909e6187c2c88408805b00b400080630e7e1dd429783170dfa009c24d87f7158a1d6c0b3871f0ce21fb20b3c06303ba1fdc37e80010eea1f341bd84c305020b043c68b69102100b617687a500c6000439f87df0eea07741ef87f70f9a2b143ad816718a20bbc178800f08ba11ac3548a89151a00b20b3c5290b9226cc354833905120a2c441800f0b1a0a72016cb65114a00b40b38960841310dc01c869111e6082400f41f9886e00e44a48963041907760318bd900c61e3403181dd0986201c411852f062e1bf401381f906de00e4348801f01a616e21b7c0630dfa00043ba84c30fee1f343ef82c1066e25ac4ac84f3102218ec0e381b70bd62af434941f980c61bf40ee80010eea07b4403852f062e009c24d87f70f9a10dc21087df10220cdc4b5859506922af427b84f30c1e0d8449186030c510776031873f0002018c3ba81bf100e14bc18b86fd004e126c3fb87cd0bce06e6562871f0ce226320cac7cb0fe606e20c3cb090a6904a61318269152503e60ee861e80c70004031819503f20dbc07c819500c61bc429783170f32009a07cc52f062e009c2a380cb0f1614bc18b80270a8e07b43e587f309360f7c48687e50fba203c20183730f4a06742938529151213dc22a81730e3a18840c380b501f211041f78943075604a20b9c19d0a52115429384f715120a1c5b2861f0b6e0e343348a3302e606dc3498acd020627b42c541738cd217740b98916871b17a44258891057225bc5d68bae833b0a1c34e86a30bd2212c448887711660ae44b78bad07b228cc0ce85b486e7100c1b988f10eb21a5c464437386921a74351884b112222cc4b784c5175a14dc0eb85050916121c1b9805f150a0cd41c6440385ce0e9e32788c886f706fc00786a90d6e149c5b2853509ee2a24639436f8002018c0ca852f062e009c2a381f90a5e0c5c01380cb068b1fcc3e5873d11fa23ec0dcc45508ea14a40dc871c8503003c33986a90d6e288454484cd0a6e2eb427b883313aa17ec49c41f98a5e0c5c01381d18a8e1dca0cac06303c60d12065c439004d018e0008063019607e436f40cb83c61bcc20d80630dbe032c3724173811e27fa031c6e50dc6018c0f681e30de614bc18b819518ba264c160817313ae1bd42068a03089a23ea058c2ef06922bc4058850508c632620b9c6f70dd61bbc2e386dd03da275c562837b0dc216ac37340b186922bc42b88505140a2fec4af8afa80c71b8c0f689d703c61bcc20d86f508561bdc1bd86e709021bbc37585c70dba1b9456286e100c60b9c29b89770d6e1abc0b981610c022144602406385b22fa415789cf16e60e5423b804d050204b201fca730e3d0006031878d016200fc000852f062e009c2198547105e1cf2000c1ed016214bc18b80010a8e018c3c5403f852600fc031878481631b94031c293007e14bc18b806303a20dbc403873f105e10b4058436f852600fc0e88063062e0d14219882f074e1cf21a2c52f062e1ebc01341d180c60a4c01f86f30dfa1b7c0e881f98a46137c37d41d18836032e4b8868c80c707b4149803f062e032c1b78345074e201c05b82a5103e07e43e988110eb6098c0d6881f0fee07b40e884f911e2173c156869d0d520b9c44886010ba214d429b831f0456092c277848b00c61b421d3c52f0a8e00021a2c52f062e154c1b780cb052600fc1a283a7087202dc40e8a2f114d0e9e5f0880286df032c3664177874616a2065c293007e14bc18b80cb004e05dc2a38345900e07e4562875a83f302dc0fc82a482ef0a4c01f80cb105202dc40240cb852600fc37986fd01961b742e182e1158a1b82065c4c30df62ca416085470dee11943468ac50a52032c34e82ed112214dc4888bb281971b8420586ce807f078c01f878c815714d429b850b070e13bc24682b907a2162201fc03f03c6289a01fc34503c61bf43ba86d9006202ac297831702ee204406989490842032c158825703020c542d080ff09260dbc01f417783c61bf43ba80310156) (ReplayFast.packedGroup 6 0x1f6a0d5c7d70002036c26183430fb2120463c8b410e1e0bb42e182d70f49059e297831702ce07a406d8799083e30d20b3c41b0a5e130c16083ef03a2059c2a3816303e1059e1608add08f2106c29783ef0a8e1de42548b9d07da232432782e70a6e1adc357860110a20c7c478825d0eb206ac0b3406380a600b4000806304660dec1bf83330eda1dbc392848103ca253c5a0433384a61ce439b87010666170c47884fd108e1a721bfc771101a1c6c40a85c305ae0b843d28bc70ead0dee1bd82530e7231fc39b437b901a31fc40a423381b608cc20f8c390c8d08ce06d86d50e75018e00080db09860d0c1b9806304661d8c3b6876f0692120457881710ae2225c0b48b410a0a118c2fb865b140a09dc535423386f60dfc240823305ce2d021bfc73707ce0d7438b437b87521c641aec13901722c52031c0630eda31fc3b7406380020d740b1806318fe265c63c87370d3a1aa426f884b0e6628fc0eb836f8a62131a031c1150002202c39c834909be0dbc3aa81cf11ee0084031436f91e21a74354884b02d21804262853107a90d7640b8c7f101d0d0e21587790a8e25c4464405380a61d943bf802d0a5e0c5c1a181ef03d10d0e3eb81ef0fb231fc1ae870e83df151c3ee4053800200b406d852f062e014c0f7841b01ae0b043fa8c5c846f05c45a089a7162107c611b877283df07bc1a1877d03e206b40dd87870ebe1e243838745090202e44ca807d168107c601787870f0207c43c4434383de10ac3af889d0e0d07be3c5854701631e1c63f878880a700b4058805282a306940a840b18a5e0c5c0f4841b03da02c20f4c41b07de317416040b18a8e1e0c3bc4053816200b402981e906561d8c38686f9177a1d220f4c00103de07a436087050ee20d0c0d681bb0e861dcc25785470ede12045a082e705da1e9416c8be914220d8e27f848486871d9c01787730a8e1dbc0f8c171090225845a0889704c209a4178846308b22c3450286a309e62db20f4c00101b607c40d682a50172283c32b81e90e3507c6000834306ba1c440f8435d8002170c16b87a505da237c1c68a7c83e300bc505871912c207c4240826104d2030c5a080e705e216644288b0c868710ac2a38237913a1c720f7c76d0e2e170c16b82e10f4a1d4c17688de80a7014c3e587c50a8e31fc3e340538002058c08a802f03de08dc1ae89610686098413483b300a60dfc1c083830fe631e42a38a8286bb000406d81ad0376018c3ab8c390d7d0d0e0b1802f03e2030c0ae42378ee6151c3b784810d3d07c615782b105ce075c18e884903f507be40785470fce00bc405836f02b902c6000802d01b6130c16080b101ae1dfc00081ed0f021df40f7837b0ebe1c1c1cc80b9113e1e220f7c1ef03e21e1a0f7c7810efa08dc3c340b189860b045628001005a14bc1ae81ad01621f743b2874b054221d42a382d50e1e0fbc3ec87a511521f5a058c02d09860b040f6852f0162106c3bc83ee82bb058c588899101ce09a42cc88510686149a058c001005a0d7456281ed06c60dcc0ae837b07520d242408b4107ae02c20aec373000200bc0d6816302ba07bc4cb87c703e105760f6876d00c605720f8c349036207040b181ef0a4e2a245b284b709ee187c56681f10aba031c20241ef8d3a1aa4425860103de25ba1aec4c305822b14297836307de0d743b2874b0fb21f5c2408c79177a1c3a1f7c41b17910d760178ac503da0dcc1ae837b06920ea40b8848115e215c44b08b41112e14142318269140a0f5e19583ad83e232921d4c76f0e3229f42e1439981620e362408b4086f71db40ae8bbd0e2d0d761b9835d06561f1c23285c886e70ed43f38af10fd50d7611b835d10160dbe061890b147d0d8e26181ed08561de21aec02f02c625840738b1104d21664335885109760d0e5448b6509ee2812184c63f10960a0426285050c410c1e19a84f707322852140c44307ae100211bc349005e058c4b0826104d208dc22e846b0502165c2de809d01ce07ec0ec8aca8503212c44884c50a0a27545028536846f058c01785c90a520ce434e86a9109618042b7896f16f2039c0ec8a1e805b08dc016425189ee07e2105c9b30a5214741b1869c81bf0d2401080250056082c0eb896f0cfe19dc33e8679110619ac428861d0d620a7414a84bb15122eb406f828909ee122211bc52f062e03f403441df88da08343264005837e26cc2e4852905120a2c19c86a9000a18042e285bb152a077a106c79504f6279a104c1bf03ba00bc54b81f90d4a13cc1a482090c42110c20086490c86180444186b115021e5450c8536841306fc2e489b30a520a24145869d177618fc243840083f3147442189b309e6111431041dd866a13dc1af402d805a06e60f1876a80df143c288402d80de03f400081e3005a1f5440081710f0a137c00081e303721d440e788f51592008403187148373078c27c88f10d3a1aa4351884b0c0215bc39988b3063a075c0f282e710060abc26480c309720d74073417389f22a9a09cc4f916cd03f62a3802c80df078c3b587d50002078c39a802f158a1d445648715158e018e000816305420a9416a808f0f4a20dc074402d83c62012000c06f00c60004411802d035a14bc18b86fd004e1b6448e873f09c208243c6406f80c61e3409c87a505da018c03781ed0fbe1bf400087750a5e0c5c01381dd085a))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc3d241518092000420d852f05ce0bb417882ef0f4a06ac1f782c109862cc4201817103a61c040f88151183107c620d817103a61c0439687310a5e1e4c2fc8a6b03de054439141ef91e2099c354856111061e520e9c09f08ca1ae44cb41ab83de0b9c20d83ad03560ec451e87310d662cc430a82ad128a1fba0d5c41b00de07141b98385013e058c20d806f038a0bbc17884c30582104c061819d81be17e42cc832301c200ac0c540df836e071c1eb406f91f611542e4852906622dfc3544049800206fc024806f01be1f443df84090fb1037e297804900de0fbc1608001083600bc11b876880df00040df837f08360d0c00081bf06fe106c0378a3d0e22280423a8aea80df00040df814f03ba126c1bf83df00de07e41964049837e106c5e880010a5e0bb417882ef0f4a037c1f78347033a1f443df87d90f26171c2fc804915020daa0cec10b037e00bc17782f105ce2a5c20d81bf029e00bc0e981710666258435182691619037e17687a500020e040df8ac5029e037c51e874d0d6e274c4418af50e21053e1958ae70b91037e0ee81bf00de027c14e884109e6003a037cac506e500360298001001a1fd43bf810b00de06ac3e2814f081501be08582f105de1df43c3878902e2120444b846308b201bc0e381b7041501be1d7837b0705018e1a483b300560f52006c06306a6014c000802d033a01bc3e887bf0fae1f640b88481071a225c17382f105de118c15780c3001a21443c98bc11512071c0db827b159a1612006c1710bf2166432e8a6b01ce039413b800c80df000403781ad038a071c0db810b01be053c1c68739102e1d5426f82790a2a081c40a81d7069225bc0c3867f0a1218044ab414f836e071c3e2880b10c62d042fc847d10a2149c5e08a89029d037e000810b05ce0bb43d280df080a07c2085ca3d0fd61ad40b8810a83e30bbc17882e703e2100c0b88481112e118c22c820b84162a2427986a90d4e24dc441866304ee1c220f8c34903e205c4240857115e2225c28284630417187c502827b0aba00ac049898e83e30b9c39c88170eaa23d44f7802114161c6404f83d481bf0bbc17882e70e6e1f9c405875312c605c415682af101a075c061880f11ea008407389910b2e166c0c5884b0cbe0dbc13b406f800207c403787c5071a1f1a037c3a907be102c1c68739102e137c06f881503ca01bc3ce40df871a205c1bf8349041604e41838755061209e42ee85f70c1e037c3ca831d06ce18ac0b683c68817202c204c7930bf2218a0f8c00107520b9c0f887c5080b1cb43e38ca50c8a0ab44b1861503ae25bc3e443a9947a1f9c2ad86b70a3a2c820f8c2ef05e20b9c0f883a908060ebc1c144038e72258c40a43af82da1e4c24083c311d90ea617382f105de07c41bd87390c9e1a3a1bdc34902e21e4c2408af10ae219743a784a50a0a0f0c50241f1901605c43c982af0bf216640618a6b01ce00ac09c818a833b018c029802d03de07c41bd83af070a0d241d48001038e06dc1c28349075a071424d83df07ce0dcc3d28287033a149c2948a8909ee2b3431085850c820a021f3c1b7038e058c04f831d0bf20f5e4188851052e149c5448b6505161a4a1d7c1c500020b9c17687a50a8e0eba1eac0e9131e165c28e863f109630ac20043b385de2b2c50c827b0b3d0ebe1c285df02c6027c15682af03ae030c4b7859d01c90dee215800102720dec1bf83730f4a0a1c3e0437b80020eb4176837b0f490eb62a387ca86f707c41c2834906f60ea61da83b316d613121c2c42b0a8e1cf4598881c87070bbc1788a1900aa1e5434285dd106622443518527151213dc28589d50a650dee24d83df027208341bd43738a8e177a128c72313a61c02106c13905de0bc4012802b031628646018795041a094442041f18a8e203a031c053005a000403183df0efe1fd40f8802f037e2a5c3be81dd0f020dcc3c387890986012400284590902177441988910d462822197c31d12ee2f8c4b085f90916142413489d08413166c13d85fb16f106564b081ff110e1e5c2df406380a6000401681bf032a018c3e887bf0fae1f643c984810b8e17e45a08a81152a2b8c1c14063837e0004031820910c62d042fb85f90766323c3c9420980020f7c3b48208865b13043d24063800200bc0df8a9703ba0f7c17382ed05e20bbc3d283730986074c0b8896104d20e64240889708b2018c1b18055065a0cbc1c286850a1627f2031c3af0762018a1b1c1bf075228120e9cac503da0a4c36987550e32205c4e782d9034a2fa41ca81d306c50dce01781bf152e08240b8896104d20e64240889708b20eb41ea83730fdd0eb6196832b075a1f221eac1bf005e05c44b0826905de0bc40ee88a507530124279884087330bbc17881bf0fce1f141c1c36b009108263e387eb1016082440a43818d4a13cc27b87bf0fa206fc000800f06870d0c387400f9806003c13486a916ca28120cac02d0856014c0df8547032a23ea1bfc163013e23e418e437b8a8e1d6454b884e868711d447d4333805e166c3098b7511420d92119c971001102c60e6821d047501f6567849680c71294330836680a700b4000805300c601f406d80d70582106c598872680fb018c01687f50ebe0004058807d03e31e1c0d5c38d0f1101f603e870702cf0b5c2e1406380a600b4000816700c61cbc3b281ab04a6) (q (ReplayFast.packedGroup 6 0x223c5ad40f98fee1f3400085f70bf217ec44888510b3614dc47883f315121d6c2af81cf05c2195414f848d011e290a058c00d0fbe000419b88ad157a07b417687f70f9a036c40880a5148e0c7418d816d01f219bc1a4818b0a12090c0c340a587a217dc2fc85e9112220e44288a9d0a6e14d446688f1091602540528290804b00143d2849b001a1f7c39f802500021fdc3e68775123a0a640ee815103f21302012c00d000a1e94176800111be1d6c3ef802f0db20094403820b063a17e42fd88510b3614a422a8089082e0fc4004808f01c2030c20984b1058102263fb8001102200bc176831d162217dc2fc889110a214dc544852908860fec54e8236804b003400287a505da00043ef802f09361fdc3e68933066e2af41db85e91122009405883f70112057c0b685370a6a123432986550c16160c1a785070412157a044c31d162217e4095885115220aec1f98a8901120a3441a40b1800200343ef87f7066e1f3455e83b711220f7c01782ed01b6204421f83d10a6e14d455d84790916115423380b102b212b41df83690c321844300866b10a22a54228851e81630bb418e8b110c02067a012c337157a00bc4b58bad0a6e13dc27986030ca20e2c18e8b110c02067c0a1848c800b00343c68005001a02c43ba802502b905f647881c5182a1aa412f81ef0c0229ba0aec0010f9a1fdc0ae4025801a2f6400680010f9a1fdc00280b10eea05dc3ad802503da126c3ef84c3058205f440384170826030c628817705de0bc40b1809f033a027c0b1820d110105f600087cd0fee05dc3ad89a918a10096000800d01621dd43ef87f70f9a204401280e50e3e271447881c5182a1a7412f81ef11222cfa0aec0e50e3e018c4e2413985b2273c61840e587ce0dfa031c1c50271009600087cd0fee20440ae88070db2036c17381770eb6009440f89ad01862dcc031871f05b211d44e78be905920d5410d804d02f9018e0b1809f01ca166441880df0539009600087cd0fee05dc3ad81ed093631441a4815d02c6027c1ea8025041a06dc031417785de0bc447881c50d5207bc300888306461e54443415d866e0f444a38abd0c7902c600687df002602c403d8807082e2b6c3ad88c509f223c425986a3030222cc159407b800219bc31b401b83da26ac0f284d70036154403d40b183da00343ef87f70f9a000406d881115b61d6c27c88f10d3a1a8c4258891116614dc29a8487016203e65e7881e81632eb44b784bb0a0a12e40da833501f100b616b8396802700343d34005801a1e34000800d0e7e1b6401688df0eb600143ba891d06fe274c38f4005801a1cfc000802d11be1d6c00287df0db2004c403841704660b5418e85f910a2149c29484f108aa0fb400483ab016100b600687df00021cfc01787f70f9a0b9c177802d0eea2474156819503ae09a40fd8a190b7e20c4024402d85ce0034016873e80271fdc00083370026074a016c00d0db22b143ad82d510e50016006873f0f1a003440887df000200bc24d87f70f9a07c4403817702ba066c3ba891d000a00b435b860111060c7454a81aa805b00bc01681dd03f214dc29a848718e6077c279833906bd066e00088df04660c7444288110a6e121c29a8001005e1f3418e8b110bf218041ff8851033e08245448527096e31ca0aec811000200bc3fb87cd05de05743ba891d070609a40ca415d8fee1f34000815d0bee1a7454088f11512149c27b819b140905761408001102200bc31f815d040d0a06000802f063208cc4788b330d41057644880010f9a05742fc85fb10a2166c4788a890a4e039c27b83ff18e2066e5b28c5882bb0a4c00082b70fee1f34540832304c631640ae82ef05e201543428891018e0ffc1fe853310ee142c0cd86a91511081e0008811005e126c3fb87cd050208240b6820685030bbc17882e7005e082414085fb0b36170430989c3056a0d9a140c02f04122a041034209866a13dc1b28ab70a4d081e17782f104120d9c3088851151214a41408a0482ef00343ef8001102200bc24d87f70692081c0bb85970bee183c1b28367066a0c1c0af816d152a0822183c0e70642032413082b584d208220bbc00d0fbe126c103881106921f34000802f0fee22445d682b50eea24740bb832e856b003440887df0936081c4488537090e0d2442584c50a0a25bc0ec8ac503e2201c3fb8001046608de017831d162218040638bbb033d08ce3ad820b82c600fa103c81100021fdc17782f105ce0d2401782070b2e16f4307836506ce0cd4104826902da270a104c57d0c4e0f1a103c2e7069218fc425896f098a075c2988b17056907c640883370d2a074e37c8c58837b2ec4119406f82a20a1c2fb8a3b00dd06ae024888682ef05b40af802f110e15f431380490bca20cc30b86a306ca0d9c293839f078d05460b1809f143901be14382ed0bee17e42f488911062214415d853710be149c294813f0892024c0bb40538c02220c5408a1900931e542d980930d0500b60b1809f152e263c07481bd04110036016800d08362f4400080db00921b2c06b4049805a003420d8053000214bc024815100de0fbc1608b310e621cb4397873910c608dc2fc80251062214443f87a080df00b4029800d083601bc0168053001a054420d81ab0a6e11e456e8c33058106ae0e280010d6e1abc300888310a20c743d08163050e) (ReplayFast.packedGroup 6 0x1fdc3e6800111e2305412f86a90c020c74009838b08b60f4c0a740ab8002214c24d80810fee1f34002835911be31643d280ab0bee17e4425866b10a2295454783f30a522a2422d861f0c1615741a58972815700045408a950636291c055869d1512042a055c00506b202043fb85650c1a0d2c32c85e9109622440ed84c90a6e14140ec848d0252112415e40a587ee020440382e705da0bbc3d2878d144e207c0528bdb0e7d029604087f7000a0d640008ac518b2058c43d80a108d21a74354884b0c0215bc2d88a8106462de408d860b02760d2c07081f309910256040881107a2000424d87f70f9a0294570871f072e0b5c17087a50eb60bb44788c1504be1a7435486a304ce17a444886010ade178429b831d148e121c1c585650b46196434380d902120a3c5fa80950156302c233869881b30f4415e820f04262ce41ce40a581b2020424d800110a6237c62c87a50102000442988110f9a050c06e85f70bf217ec44888510b8214dc29a83f30a4e2a2424380a5095612dc54f40dd810220443fb87cd000a0d640008a81152a0c7452385650ac20d3432c868701ba0fcc544851e81bb1a74351863f112217844dc80ab018e0374146855d067a23320a1c0810002214c38f88df0eb60b8440883d10fee1f340a18a81152a291c2b2857f029e116c233862515121414483414f93ba1a2c1468b3882870f442fb85f90c0222444288a9114aa1b2429b83f31512121c528410b81021fdc3e6800107e6147a06cc08110220f4400082ed0f4a2b845628c5881630bbc17881710339020606c8081163e0012040c0d9000a2c9c04081e3000a0364593800101b625c40a1890d016205740c082a281fb019408f40d98a5e001406c842301fa0c5c4c940fd800a03f42a380d90216108c0cf410b800a036421189f90a8e1e2c2a381430542042c39e88df0e25042e0a182e705da0ab43d280f9834e0b1206cc0d90356000408587310e5a1af439c87370e4a05c407c8481071a1e9429c817704a1042e06c80050356057421781b1000206fc085814f071a1f9c3e2840a829f06fc0aa8000821706fc00080db0a5e061c0da81710902066c085889708aa118c22c83f1011e301c134814f06c506d60df815582aa2b9c2944187837e1f9c3e2880b0b8e1e4c0c38398836300043b686c10ede05cc07c84810e861e944e9869e8357001407e8547086a03640cfc34503a1036618b852f000a067c21789930002036c00281430fea0a845178a0f01b2281a0cfc0810286000406d82a1141e06840f1867a83031ffc5ee8c8081b3283c02d825701b20aba0aec52f062e01a40dc41438302050c5938004828700140c084e30286108c29141558d3a224451e86a911061ce440587c700a605720a1c15500020c5c0f187ff1002050c07c87a505ae32020cec997013e066c35481c7036e180444185b10e1229ac03288ce8337265c04f89de832b22ec64f41878bf22bea0c0c0050a5e055418b855309ba23a40aa852f062e01a40aa80050a5e0c5c2a984dd0a46001421181e30ed6055400081e310021cd43ff817301f231fc0a887a482ab0014486815482bb012433641558002151c0aa82930f961fcc39e88fd02ba1e94176828700de21a44d98a81152a291c2ee88330aca17a435182bb0a4e2a242238b9082bb1f2c3f9815d06fe05f42ef415d8f961fcc02981770d52177c007c527151213dc007415581fa074400080050a8e0f7c0aa87a502ba1f2c3f98a7f12ba17e44288a890a4e2d9427b86250aae187c2e68605145e243439e800112ba17ec2cd85f90cd617dc44885e902c61f2c176800506b2207404ecbad013a0cfc25e81b1042e29a20aec155000a10d418b8225113a0b920aac2d50a8e1d640028547121a2b1439e415185ae0b5438140f985da03e20a1c52f00d21daa07cc171146102c60f188008113027c4b4408183c61e12012c88b08a5004e42c831d0636057c0b6825f0b06159432a8013091a24ea00dcbad0315004e27d84f50c49003616a8bd6800b00343c6801b03da003400288190fee1f3400080130f4a0bb40128807028628fc3ba871f00f702e4641402590b20002009c001001a001440c81710fbe1fdc3e68013147e1c7c03d880702ce1dd40aa831c8027004c00dc00d0f1a00343ef80010e7e00bc002881902e21fdc3e6801b0f4a0bb4044886316220fdc2fb85f90bf62244428859b17822dd42c980811716033200dc00d000a206439f87df003600940008a3f0e3e05cc3ad87f70f9a0f8443188070bf220c44288bc1009229cc3ba402587ee000439f87f70f9a0bbc17882e7005e05c401285f90bf621442cd85c1161a09a44e1402585de0bc4017817115f6322c58685930d5215bc5ba8be701cd006e0068001000a20640b9875b102231fc6284005801a1e3400680010f9a1fdc00287a5004a07b40a187750936006c40380db0a5e0c5c05880f882870bb4037828702fa04ae60e8a47063605b40c5824704820de429a40f9801a009400080db0f6902c662d8417113a0b945ed88c503c22ee418a8b4304d9006e006878d001a1f7c19b81ed05da1fdc3e6800100361dd4037817d146a2b64523831b02da1abc11e401b81620fdc00687df00020cdc456871f157a208c0f682ed0fee036c07c8a47063a0c6c0b6825d0256207c00d8b43105904ae337818b175a))) (q (ReplayFast.packedGroup 6 0x27c55588570bf20c8c133825f015624bc09e869b0ada1a9c29440ab8a52218442f40a598b60b9447f830b0c9e26d203dc07b014a14f43ac40a580f6313c27c8023014a05c447382e700dd0296612807b8e7e1d6c03d809d80c61dd2002c27b000901ee003807b100d001614b80930009025627c89ba8103071c5a94045892a1042003c007000220940008007104e151c022881a80ff13e447540778142228a01fc30b0559001e01f800710b23092037c85b0a4d01160038858807f00fc00388591031008e3c5853d0f19001e0008023000e1ddc362804480b708544f5404f8a7a1dca011c04f00b61b140038c250045016e003804f07be036c02d853d181d016e003877480a704dc608404f8a8614fc411404192a62bb41de40238eea1b1440c4007800e0b9c3d282e905d6008c000878f104e0ab436d83df01b6010440d817108be14a444b86a90d461a9c30085e10cc6129c1df804f10260f444c48ae107c6023c3908331054a06cc3ae8a990e82258c1018201003e148c1bb843c809f206c22f87fb062e0fdc2b187e11786159432c848f066e2af2020c0010081008e00387a505d60ba417380230a7e30bc02782af018614f40298bdf11ca1c72029c8170eb2117c42a8a98809f008c29e83a70e79008e3c687f70f9a00fc40c817108be14a435486a30c0215bc2f08bf517b61cfc57d80230ac20e842ae403f893600ee0008bfe800f001c01d87eb02e213a4527403b80021fec2a187f2805b246c4db86888037119c0294007800e05c40b182e70002006a003c007044e001c15b8001048a23940a0802c806313e460b4007800e0c8c2fc82e700022d1400dc04f058a006c6128bfe8037136c3c7400780360914133825d056e00040378007007e00c40a2803a807f1a9c331812f1675001e02782b705ce0f7c06d804500ee0b1c162892f00b604cc0a0808f007e001c1108223017a0174087812502420e541e4807f00422992037c245056e0b9c22f892f028201bc478407784221e22037c04500b6023c2ba405b809e0b140d1803e806315cc018805389f614b2027c2d70e421c7429e871e808b206c020c8250a8e209a01fc68f0a7e2312018c267168e2a1c54280770a7a1f3200dc01b056e00c41228226806323940a0846900022ab4016c46901420be42f88aab0b3203a4035858280370544173801b047e091419185f90bf6166c01f84bf005a023c62c8b45129600c415082ad0422068431881ea80631d143838789034a151c464401b8062051401d8c590002054400d884f054207342a3868e80772d1432e8b3a8063000401f84bf00620adc01d403f82a2011201dc92f14b624fc5404031811e00b60a882a280371d743aa85430eb1004e14389e8801f12cc1ca400d800a02bc0e1829c800b0b2c2ae400180020204007881902e21fdc3e680050eea00b43ad800d063a28fc03787f0801b020400087cd0fee00143ba802d0eb6003c40c82ed01621fc2002c0810f1a0204002875b001e2064009800d147e00fa006c081000a00343ad400581020004007881902e2001447881730d521cfc300801b063e208c12e84e10aa21f0a00dc0810002003c40c81730f4e1cfa007c0810f1a020400087cd0fee006c3ba802d0eb6003c01880e50e3e1fa43d2806f050e04aa018c00f010200043e687f700361dd4016875b000a004c214891d06fe208c38f83cb08ea1fa43d28869055217740ac8891154612b2007c08100021f343fb801b0eea00b43ad8005002610a417382ed05e20bbc3d287e90e3e058c04f800f00620c8c60180df0bf100c6040873f00021f343fb802d0eb61c7c4118279000a13841e5809f02c61e9406d852f062e062c02f806500621aa435b85290a4e1154278851b0a0614cc23c84ad032205240a3805b135a144c10f82cc8063220c2d8829d052e047c08c81c70516117413d85a4801f02043ba87f70f9a000448e80530d52003a016c17702f9006e040878d0102006c3ad800500621cfc0e7802c806302040098005085200c4040801300361d6c020803b0f4a00141ef87f70f9a0d64000816312ba17dc2fc85fb0bd2224433588510b3614a45b28a8908d6187c1c486070b9602745ec403b8026020400d875b00820014214800101b60b5462c823318b6045418e85f910a2208c29383cb09e2231411a81cd043a09fc11d803b009e14641be40418102003617382ed001a1e9200dc0810f1a020447886a90c02001400984290002006c18e81630063227438f401b810223c4354860100260014214800105da1e94018873f113a1c7c0b1801b064500c613185cf064601040ac81630e3e02e423a82d7026100b641184e101b1006e411825d09c21f8a009c081100e00c4040880700261dd404087cd0fee00041c880a7124e208c00283cb144e207c01688530e3e029418e831b012a057c0b687a500361aac42f40a58002029c04087f70f9a17e45508a22812b02044e2402d81021f343fb800107221cfc41180a7124e1d6c13c800509c214bc17382ed05e20bbc3d280950e3e00b416c89cf009a13fc11c851b0436144a04ac0a702c621ec23486a90c02220c2d8832301fa2462016c08105ce0bb409c87a48027020440380950f1a029400283f70102201c4118001144e207c429871f01561cfc270802d0f4a004c3ad81cf01b309e43e140138102) (q (ReplayFast.packedGroup 6 0x6d60aa826e836705541e741b182aa0c020d5c1550621069e0aa82708347055417f405d82aa01720cfc43301f506765f5878a8013055400440f9898603e2096c25b0259066626182548323186c096418796e204b20c0c963025905360a6812c82fb0d440964177896204b20b7c1e5025905b626b812c82d313640964167898612d200fc4c3003d058e26184e482bf130c160415d89a604b20aacbb10d8505462348978829f00e4069814711b605fa07ccbcd05f60b4407c414985d60ba45f24147884a26fa073c287057d029600280a4811300bc044405b850e05c44c78093014617742f288330bd225042fd86a301ce2bec09a8a450a5215fc4468acb08c611642d1805b0c05050e0c580490ac104b6096881e827f06a4156412d825a0c5c5ca413b88ca04ba096c7b70002208429e881c819b0b64066812c82730f0c24f412b8a52326c34e412581021e5206ac09301a9046600987ba80372d1c00d85730c3d01f603e8549100a046421986d7024a04ac3c5412f8d5a13e4471412b81a60c9a092c1210a8220944078125016a1c74094c911121e1aba092c125101e15044128121090210cc29b88fd0d5e19ac42884bd066224b2092c80f0e7a02dc09281210a8220944888b4f0d5d04963ac82db0e260a7a090c3171709046608c8121029a1e2a090c317170a15044128433172624443578851132e313438e4119862e2e143ee8541104a10cc40e8121172624441a486af0d6a214430e81188243139c5a6407d862e2e0421985410de22e542a4854b170a04845c98b4d163e1344209840d01a201f2090c31708662e5c48886af0d6a214430e812502421f72092c43311a504861a4811981be030c59789970e39042e4b7884d097503660e288c105360cd419c85dd159a2f12007c3ed0682003a042c0d311fd01d6015816f01cd01ce3208611080212741b3406980ea1c2a009c77b0a961ee429e80270dd22e145cb80130e1601d43d8816508ca2ca444b84810231004e3dc854b170a2e5c039853d004e2ad43b0806901b21ee42a58b85172e01cc55a87610a7a01a44e38791004e26643b0872b037e1ba4363808500260022042c2870f5a1ea44d9829508aa118c22c85dd0bca20cc5a483f10bd2224433186a30f66148404240d9883610bc3d987ab09020362042ca2901622b0c0428a8b0a4d03663d986e9116a30e44b88a0f0f6e1cac0eb8349005e05a42de8c2880e71dec085854b0f7214f401386e900e61d1c5cb8b8501b2059c594870b08ca059447886a70cc6222408cc1e90f650366085854b0f7214f401386e900e61d1c5c287b101b201d416b870a82171d84031874680e71dec08587b90f221d1c5cb854b02321cac090876110f220cc3518072810b05bc59487ab169a0f0c04240d9972e1ee429e8b850a961ec4034845f02121d843d982a10ac606b406c87aa823314f408c8069118e1d8208cc0db023104864f282a08233137c5a689711169042e17282e30e8e042c1ae87b082171ee417187470a7a2e142a5845f021201cc3d986a30ac617843d5895116360362084cb8512ca2e5a07ec54b004e14bc5cb40e98bc2266a072c4f30a4901d62348987014211a41f58aab00ee1eec0b2865d10de11e42cc80a1145a1ecc208842300e9037e240840681bb0bd415d813f0a6d036627c8578819b0b64579821b05f902ee0b58322810f000440480070dfd004e3b080bb032e0894395808f0f5a1ea408a80b5034a1ba43c889170bba20cc2f488910d46004c2948a8912520e8c0434013822a245c41986a307be1eb43d48529151224a41d18621088a004a043c287016228a422c855f071218942d385cb042e159415f802902de0424043898a81630bcc15c824b0a6902be20d83ec814b2d1c595407b83c209b2039c8f10e8d01ae131873c80cb063c0bf8026808b04dc6164025876a2fbc2864005800a070c3ca40118042313c0084023892a009402240218022008406d80b1185e0042010c0a500231cfc3e687f700461e34010877500222ff440c817101061e943f48af70e3d0046297801102e22ffa008c0230e7e1e3401087750f9a1fdc5fe881900d6119455585f90646163c122809f110616c414e8297119e1a6c144801100ca04f4384406b97fa2064011873f0f1a00843ba87f7044a1c7c3f487a5050e0ba41758073102202bc051809300f6033414a85e51066250433185fb0646062c13b806b01ce0fec26040cd90321f343fb8c3680f7008c3fb82250d3a1aa435386010ade198c191818b00d609dc1dc80e680e7008c39f878d17fa1c7c3f487a505d60ba440c80210eea001c3e687f70a5e0fdc03d80a3012601cc2948459178215741ee81b7098101ce04987f7044a1aa435386010ade198c191818b00d6039c03980cd04ee129c2c984430ca6123a03dc0230e7e1e3401087750fee089403d4083850e0c742fb85f90bd220c442882b90576217c41d85290a4e06642768083088e028c349407b85d60ba4143807a815f0bac17482870fee008c112807b8ace062c035898e8043316c0e782e1054a1c7c0478163118a078446e864f1772030c173826d004217fc070402380f614f439e807b0046036c05780b1837a094c59382c108362b745e8853b062502be03d80a5800e14f4402407b80f61cfc011871f02c61d6c3fb852f062e2ffc23280a50eea) (ReplayFast.packedGroup 6 0x33c41180c10eb61e9462382b1055a017c01980c305ce054c0d6855100fa13e41438349021626ec33485e90c7e19d4203824d0906272c01240cf804e00ee01d87ba818b009c3dd8001104e21ac62340c1804e1eec000882717aa00fa04cc73f118a009c3dd8001104e07bc0f08915188d020e3a080991012020c3f087cf0426306a04cc0b7054a192c0e683e48113015c06789bd0002209c20a8089101202dc0cf4089937a00044138bb903ae015c0678415055e020c3f081f10296109c047864b10262c740c34083946e234203ec775124a24c445f81e1019e1dd43b581e30eee311c01981d30ee5005623083d102d627c403e898918f21a9c00a809908f6198c525823480fb2aa44f8406f81e601bc267881080df19940378c4700662414142880e80df009c3d980011025010609280c4804f009c020806f0a921f72037c1910072053c2718b270876007c1d24041918a071401387df034201bc4114027804e034c46d820111ba05fc10280fe804f0d640e281ad032208fc06180cf03a2009c07a804110220d2403e8807011223140e489050eb6058c2a288271956037a020c23f004e15240c88433018607140d68041100a01f61a489b9176a27d2020c027010607140d68ca9066e12f445989f2804f0704013818d02e9009e11f80cf03a20d640c88243004e01044628163120901061218027038a040404781ad0322150403e80b50082204c31d880880830104240880e80fb071407b80c107be002432782e700f9009e08085450a9206440e2808f047e030c0d681ed0f9a20442a888c5104e0d243ba81970392120406f875b0c821914458866b0c2a12ec51984c509d61424013828b0b69010640780411009090e05282418242208a11fc23f189508060e28201006606c4155423f8a92230a102c4271189072e45588650fbd071616981c5040a07060198175836218d200dc0a510450036428800d0035033638e8759019a1e8a038c07102ea1282038c071094103de0e5800880e301c424f407f8382099201ecba10f1e03dc03f86ff000e202400481e1104e2c9c577803c81ef1ef45c4882681ab035456b409b88c214b2032c14701a6019420a407f904e2e8403f875d104a23d426f80f70a4501fe46a807e802f005c00a829c801b026c006423d8206041411a423b951208420f8c05703e1050e01a81b1129102460818091023501fe3f0882509f2149c35188b300fe202444c84df0d5a1d0203fc82500fe0232039c073028505260398148803701cc00d423780e6285a11ac0731069002e039800a846701cc17b417580e605d2118c0731781089e0398bba844701cc595422180e62b3210fc0730b0d084e03983e0842301cc452420f80e60e22106c0730abd082e0398602841301cc312420780e61592101c0730afd0156039805483f701cc30f41e580e615820e3c92f00e701cc3fb41b7816e05f621988a681b305f420c40c5818a103a013c02701b106d601383e080df1384037406580b201920c9c49b0aa5063e24d854e8317063c0da4125884206d2083c437036903561e681b4818b12440da40a58a9a06d2046c5470369022621681b4810710e40da40738fe614f43fd80010a921eb2013c7f30fee151c2a4853d004d01be141899e80a7035409240278232009c00088ca804f0464000882700a61f840138193010d016e3fe875c80a7046400080270dfe06d4103820900de081c08c8001004e021c37f88270aa602943ae835902be06d40b887cf0ff6014c017808900b6307a029c0270232000437f8c57036a0d640b888270f9e1fec04380530e4207ec3d284c101060bac3c9878f0316184432e83ef04ee07941fc881280df01bc10381190002009c04386ff104e154c05281b5037e06dc0e3820900e6199c32e888310a2080a039c1710f9e1fec064807304d6062c2eb85d504f6157430180d5018a024c08383db011a1792104c24516b62b54431407382e203241ac815f0f9e1fec0158277178611e422c8add106a204c06a83d9069220c4039405382e2119404f8aab10ae166432e824500a62f0c0c5406f840e04640008027010e1bfc4138553014a06d43e78209070e05c454481bf09e61aa435186a700de220c3098663048a035409285d70ca609ac028827717f20792104c4f318ad081e08c8001004e1bfc0da8a6b0bf220c44288a890407009c08c80010dfe03543e787fb036a049459540c98782118c25340a58dfe06d43e787fb019229ac2fc883110a20292064c7cf0dfe1fec0da82630e82137c0648b4d10250326133825f02e20d242b88203000a15840648483080e190431f88510cb62d1c2f6420384ce097c2ee88330c7e17ec3518863168e05245828371125d07ee27c879a80b72a5c02d883a83f3014c5c541f385b60a8a0e7c517039d07be0198c46836b07bc40c416982d2148a066c1b5037208c408680cc83e3033c5b741ef984a206c0f5c001170907a60f6801082b70bac0ad831c80432d3426881ed0f162da437d81e90a5e00845cb41e9969a134441283ef0002152a0f2c02b11c1077e23c848115ba203a088c21d034a04420aac82300fa1bea0a7c155029d03360aa80cc80cb0554032403782aa00da0edc15513a5074e0aa862e832305540c8417f82aa05fa0e8c15511b1073e0aa8870838b055413941c382aa09d20dcc15512d9)))) (q (q (ReplayFast.packedGroup 6 0x20cc5358863150213cc4a086a304c20114596821080b714f40008017010e2ca43f086ff0f9e17e42fd88310b82014c3a0802f01c60024024804e80a714f400080170dfe1f3c01e8053009d005e046853d002e05742a480cb0a4500864f8886110d1005e00b853d0a92004c00087cf0f1e1d0426f806f019622641fb8809003e008462287e0802f005c00080258a92004a00bc1ed0a7a005c041804e802f14f43c7807703fa06fc29e8063002e1724232805a802f14f42a480cb066201fc00b845508be11944048b350e41005e14582890a3a14f42a48b970d4a13dc27980cb037e1f3c294869d0d521a9c31f884b0c02220c3318afb053a005c012808f04f608d440480790c560cdc40983c508f6127a03fc53d0a92032c0df807e80ab087c52b40258a7a1f3c59480550fc2204c1a4802506b501fe14a88330d4614a422a845f11f6202203bc1ed0a7a1524009800100fe1f3c0278077050e06fc434883f073e13042ee883309e617a42fd86a3026a2bec5228529088a084203bc1bf117a21a2034c55d0445008e1a4896f098a07642758220801f007439e4009801e002401180af010e01a456f80bc8047002406d807706ae009c06e8001004600f203bc0db001201a403b80dc80ff000404140698012152400a400f8242003c22b807f00d102be004802280ff00240f680778002008c04140698012021c011c53d0029003e004807701ba1ec410c804300d1002601c8009004e004a004c0770002003c01e802300861c8404186ff0012026c2328317019e03da011c00f0002046c325400f832201dc03f8125016e0024096841b015e003c09f85230a762b741b6815e801f106c06b815f0046003a096c19100ee01fc0928009035202dc29e8a0f0f1504961f883f5085e0a941c7816680ef309404680768073026c004402d805a00e2090c1f30071046e367803881f303e401c4115834a00e2030c061007104460dc8038821706cc01c4103834e00e2080c9cd0071012e025803881d308e401c404d809a00e204dc1cd007101ee16f803880d70b6401c404385c200e201fc2db00710056411880500f6005407b803f08be010a00ac8230a820052021c01d025e1cf200ac07b100a007439e87b90f1603a400a8115158a29fa00ac80500f61e2c3dc871d02d6208c07480070df6007439e87cb008600e416a87a5132e084c35486a30fba16c4459843b151e01ac27984f7002a01e4047869b1192065c11e4015803a1cf44cb86a311661a743e5880f131228e400a406b88be265c35188b3003a1cf43e58a8f0d5216c45858a5f0972023c19d8989108a203c02f81ab1291010e3dc871d02d6001c37d801d0e7a089403584f903760b9404d82b7010a1aa4353880f0c0217443318893063e010c1158249160903a600386fb003a0a841c98ab10e3a00e446484f902d601ac52c809b05ce247a072c4f9018101ee4118c25104601de09080f6807f00e416d8ab0804f2ba401c401d904600743dc80f703d21bec46a8027100a30940db877300ee232405a871d08ca1e2c04781e111ba2ee401f80ed0f4a01ec295803880ef00743dc80f703d21bec46a802702fa2012013c01d01ee1ee40f486fb004e04b43c54027803a03dc3dc81e90df623540af802718861e2a013c7cb003a03dc612880f0fba00861a483d108be0cdc1f186330c72178431f884b0bb620f435183bd12460d844be80e50736009200ec101003a1dcc01080db01d201dc38e401d81b6008403b871d024200743d28ac10041007600e878a80432e04010878b004e06f2010cb1f0041040637d80270f1503a616e88d680ef208c37d80070f72048407486fb0142001c3dc812100ee203c58f89550fb900de3c587b9004e1cf412080ad104606fc5c4899712ca1aa44078883120200da07fc21b007100b616a802c81fb076c01c40f7904a000400940f58ad220ea03fc07f007103ce13186010646058457d831b110621e40e340df94760522067c001007a1d0429486a90ade0a94594808f129a1f8203fc0cf01be115429e80f303fa03dc5de80f502e21f2c38e85290d521e2c30085b10b8a0a9457d8a4710c6291404788c905ce080c08d8197055a040c0eb807f0ab103d606f853d01e903de06f80cf01ee004458086de81ef037c067853d03d203d658086fa81e70b54004821d089e0442067c0cf0025037e0e6800881bb03f437440cf85b61b3c00440c584fa00e204ec2d10071013e04e87610002013c3bb40c188ca0302061c1ab055903060b5889a813b15243b940258992131412689af0a1a0094340847f0415026600d878c803300640a3407d885e05a201cc75900721d6a02ac0d3083a2da40af8411129224f4032825702ae006201cc53d0a921d740008746806f245c3d2401b8e7e2f5403e87750e7e00dc01c809d055a0b9c0d8830505f6006c3ad805508ca1c7c0c4818f118a2f4c0e481ce80ab017c3d28287104e14a434e85e91122037415c80b10a6a13bc02a85cb16a2002203ec551006e0ab419282a080731cfc01b81d117aa2ee201bc7bb00661bf40008011104d00ce39f8823006605bc0b680c48067026439f80270f76208c000882700661f7c01c803700fa015c623407d89c2070c0ea40378e7e208c01987df004e1eec0008827137a154401b40338e7e2f5439f80270f760004413806f0132) (q (ReplayFast.packedGroup 6 0x1a74354860111062bec52b80bb10ce2d54130851d03ca07ec09e8145089500760298065008201fc03d82c7009a01e41aa400d837e0f7c00b801d101e018c62b84f30bbe11944cb869d0d521a8c353863f110622cc3318867097a0eec144828b16c6089a005c07101460464006806f006a002c0ac803108be01f404a81bf00421e9402a807e8063098c018400d8146003400dc045003500360518119006a01bc006807d0017027c0dd826308be13e4114801500be030460b86a90d46005c0b086010ba217142f0831b045e08ac173824912920ab440881d712b607dc19d800a801b028c08c803500de06fc22f8059007a098c27c8229001a1aa42fc85d101e60c6c124822a807b01640da8011037e117c07a87a500ca02240528823007a05ac02ac0ad1536020412c88950bca17e419d833d04c209a42b68054807b01cc01e810300960b0a052c017003a203c2f785de81471e3400b878a806f00dc02f409f8012006437e409783da026201ec041007900b6032802c812b01f4044c00500bd00fe08c800700bd00f601f803d00b901fe044809700ba010401f407b80ca0402015c095005601fc089404d80f6013404a403d807a01ce0208073058d026e03b82a28057049c0154043808600aa04bc1790055024e0bd802a8097012c015408d831200aa044c183005502160c2802a81070b74015404d809a00aa03dc477005501e6087802a80e70434015406b824600aa034c52f031d00f6187803c80cb0c2c01e405788c2015a019c0c501990076042801c8033002400c40258a820072008c0790fbd0016000803d002201cc03480330056027c4878465004a17e40558a6b15021e9402c8261000a01ac032882280d301cc0b88001007a00441318a99143601ec49a85f90146024c14484f510a2016403440338066020a03cc0170fb900ce0398171000200f4019801080e70004037c03d184a00ec411406b800200f40b880111436005c41985fb0d4629ac5408b2d04c22a244e080fd150a00ac012c90f0bf2218c535859902e2000401e802500210196000803d00220a4c48e819b0075017e37e80170df501663e680170f95015e0508165023d00fe01f803c808301ac015403f81fe0c3201ac807002e2012002c00500e500ce43488330d4617ec2ee828715122bec06f831c80331e34462809b004e00fc04680b3118a00ac05b880708d200cc0f680790f7600f4044817710f600cc4628057031601640cb80b7100e023c34e86a3109617844598a8f00be075c0208359020e00d400c8609003e03541f4404182be2724020881080bf02dc403808f127a0ac4408801f01da03bc1e8895307d203543ef403f811a231405b8807011e00fc0c380d31312204201fc08d00de02dc403805f007e00f44b28065102100fe01f89bd11de0c1408880eb0651017e019808d01662314037835912421e9401580b7100e11a40cb808f03da1f3403c87bb007a02240b589f100ae262434e86a90d46017c408884b0b621784459893d151e075c422860906760fa2037c08d016e201c3ef806f0bc21a8c059899700550256098802a811b08b415240878056020e07e87a4810302b40a8407f88e200aa01dc017014a00ea006c831001901f6027877480f70654436407980021eea03bc0b9005501d62a2803c80cb31540324071808a1cfa037c08f01662554015405780ba079c061401d807a005c000806f001e007403b804f11fa2e1422f8057025e000400b87b9006e00ac0c2807b00e2044403c832880e3005c0008037170a117c00780db026601d421d84270fba203c4fb84810cba1abc0384075802e000401b802b170a117c03e80d100e901f600080170f72061407d808f171e14a408a86a9171a1e9202bc03d00de01dc027805700b200045c280170f7200dc01581850f96003c084821317261f7400c878a80f306c43c54077802e01bc1ef801480e3093c03840658286019203ac965101d01be00b806f08662012037c03d03d600f40378001170501be00b819301b6016c037800f02aa01d403b87a5025e14a400486a9009e23f444189171142172203bc07d002e016c03b804f00c603e43c54075802e01d43c54077859e259a03ac0170fba1f2c02d806f007a22645068075029a013c47e8353101e077c583800101b604e425081370a5204ac34e86a9046601c410381e50bd2224444189170d0e2b0c0548097022e142c2ae821501cd01d603e81ae80df11542328ad10055016e00b801c80a702d4015405180f600aa022c017001d00f64138017104900be10b80e6805700ac38f4005800a0792015c0170e3900960a0813d01c21a6c0fa85ac802f009400b853d0002021c37f8b290fc20234028802b005e00043e782310d5218042b78a6b10c62a04022826103c900ae028808d0a7a000400b808716521f8437f87cf0e82137c01e8b4d009e204c01585f910a208c2015c7410bae29ac431824500c609ac01583c305ce1f3c3c78181069208c455b836680a314f40008017010e2ca43f086ff011a05c43e7805b00de1d0426f803d00a62d3402785e50bc620cc40989410cc620f43518a6b10c603245968a89048a08242ec85f300a202541354051848a014403a8277018e0fec17c8081098101be02d853d0002005c0438b290fc21bfc04687cf005e2a64004804f037e01240ee8c570bca) (ReplayFast.packedGroup 5 0xe002800f00b2067400380210012009c001807d037e03d43d281ed000e0bec028819880070084003802700fa06fc62b8007033a009c03e801508c6116422a80210016014427884f300061e9401982fb00260ca2001c1fb0092178c2b585e50cc6177444885e9041e172c10681bf00020054003800514520a1c0588ca30422000c2c08029090209dc0ff4009801a0084003802700fa06fc07a8008801b0084003802700fa06fc0058c57002a118c22c800509e6005c0fd804909021274006860b0bca00441a7861714f1005e00a846308b2001427981fb18e21aac024400d800200d400a800508f2120406c800c80270144049808d0222068c02e80ff003a03a2005c00b00bd000e001808b005d002e0ce800700a2005400280850216004c01280530015004e0008034801701a4062832903620c0c025802a8013001c0434001800a000400a800708be008400c80170026002402781bf005a2b04053829900da25ec3d28a1300b200c4279809d0cba1abc005824f090211f44078237094e056405182fb00c100b600380190012013c00b8005000200dc02f80050002006400980850042001c004804f037e005422f80f50f4a042c0ce4019803200fc00c8021002a117c00387cd0dfa00b40508031042614a43cf86a90d4619742d885e11206015c1f58067078a18b42bd833d008d00b6016807d000e014445c4031802a13dc55c402d802a21f400cc021000a00043dd8007003201f448e87cd002a117c0028965042614a440881cb0d52220c3c6890101a61e9448b808f015a021407d4015800a090c007c0010231002e22f806d1426166432e86af03f202fa003c007158a003a003c03b0016003c09d80070016001400081190106026c00a400b805a04ec005402d800a005c0008119000e020c016809b100d00b60168007000a000408c801701060e5a016c45f025d009e01c8026803b01ac1644005800a00745c488228043011404c401d80ea0012005c0170131001e031807c800b001402d8096800b01c4005806f0232001c002826301c90016002806f00fa05c402c801d005a1e944cb86a90c022a040ad8a450042080c2bb89970d5216c423284f309ee0844082811d15ca1a6a010c17108ca265c35485b1012218045228a8102b6079435188b300b2297c4958981132d0076004878c800f002c08c806f02e6001c01a800500fa01dc0218039054d002e0058070801b204400b880e8017002c562809e8017046400580a3012a01bc03e81bf00b200343d2828710d203d42ee883308c611642f485fb0d4604d457d8a450475003602c806f001a018c00e8465037e315c27984f7132e))) (q (ReplayFast.packedGroup 2 0x2044240802306b5002e0518191000e0014007802700fa006c00486fd002a000c4cb86a70cc61aa444181bf08ca1724198800d1022007c240812905ce0044085800a8023000445b801502b2128c1df837501e20aba006c007000a003c013807d003606fc480800b88621e940478916801306fc001819b0029) (q (ReplayFast.packedGroup 1 0x1f2001c191000e001400780a3004e01f400d81bf0006005423289970b921a7435186a70c7e212c4598663144213dc00486fd00161f7c0af833916d2) (ReplayFast.packedGroup 0 0x1006a00140078003004a017c0518005001e006c00380270012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296096 : (runProg 6 (evenMask 217) (s2296096,get4 s2296096 0) p2296096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h27 h28 h30 h44 h50 h52 h56 h58 h59 h60 h61 h62 h64 h66 h73 h92 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296096 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4133,(R u1 Z6 1),(R u1 Z6 1)⟩,Z999,(R (R Z2191 u44 44) u59 59),Z3619⟩,⟨(R u1 Z389 1),Z1225,Z2388,Z3820⟩,⟨(R Z598 u92 92),Z1584,(R (R Z2804 u114 114) u126 126),Z3960⟩,⟨Z791,(R u37 Z1879 37),Z3385,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,Z1060,Z2256,Z3666⟩,⟨Z453,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3875⟩,⟨Z679,(R (R Z1631 u28 28) u64 64),(R u128 Z3095 128),Z3979⟩,⟨(R u65 Z840 65),(R u37 Z1912 37),Z3439,Z4060⟩⟩,⟨⟨Z247,(R u7 Z1132 7),Z2276,Z3718⟩,⟨(R (R Z491 u66 66) u73 73),(R Z1473 u61 61),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3904⟩,⟨(R u7 Z722 7),Z1749,(R u128 Z3297 128),Z3998⟩,⟨(R u50 Z880 50),Z2022,Z3510,Z4082⟩⟩,⟨⟨(R u7 Z335 7),Z1187,Z2342,Z3761⟩,⟨(R Z567 u28 28),Z1543,Z2692,Z3941⟩,⟨Z768,(R (R Z1839 u44 44) u52 52),Z3325,Z4019⟩,⟨Z945,Z2126,Z3566,Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4139,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1020 u92 92),(R Z2196 u59 59),Z3644⟩,⟨(R u1 Z401 1),(R u57 Z1244 57),Z2395,Z3830⟩,⟨(R Z621 u5 5),Z1591,Z2824,Z3964⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),Z3395,(R Z4043 u27 27)⟩⟩,⟨⟨Z158,(R Z1097 u30 30),Z2260,Z3690⟩,⟨Z457,Z1384,(R u128 Z2464 128),Z3879⟩,⟨Z700,(R Z1653 u92 92),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z3983⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1937 101),Z3449,Z4065⟩⟩,⟨⟨(R Z272 u5 5),(R u7 Z1143 7),(R u37 Z2291 37),Z3724⟩,⟨Z500,(R Z1497 u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3913⟩,⟨(R u71 Z736 71),Z1773,(R u128 Z3308 128),Z4003⟩,⟨Z891,Z2052,Z3521,Z4093⟩⟩,⟨⟨(R u7 Z339 7),Z1199,(R u62 Z2348 62),Z3775⟩,⟨(R (R Z572 u28 28) u44 44),Z1555,Z2700,Z3945⟩,⟨Z773,(R (R Z1844 u44 44) u52 52),Z3333,Z4024⟩,⟨Z958,(R Z2142 u58 58),Z3589,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4144 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1030,(R (R Z2219 u105 105) u123 123),Z3653⟩,⟨Z441,(R Z1256 u27 27),Z2414,Z3840⟩,⟨(R (R Z647 u69 69) u73 73),Z1597,Z2856,Z3969⟩,⟨Z805,(R u101 Z1895 101),Z3424,Z4050⟩⟩,⟨⟨(R Z164 u3 3),Z1105,Z2264,Z3703⟩,⟨Z462,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u121 (R u113 Z2529 113) 121),Z3883⟩,⟨Z704,Z1712,Z3231,Z3988⟩,⟨(R u50 Z868 50),(R u37 (R u7 Z1971 7) 37),Z3458,Z4070⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1161 71),(R u101 Z2317 101),Z3752⟩,⟨Z526,Z1528,(R Z2645 u123 123),Z3924⟩,⟨(R u71 Z746 71),Z1799,(R u128 (R Z3313 u126 126) 128),Z4008⟩,⟨(R (R Z913 u66 66) u114 114),(R u57 Z2067 57),Z3534,Z4103⟩⟩,⟨⟨(R u7 Z343 7),Z1212,Z2362,Z3782⟩,⟨Z577,Z1563,Z2753,Z3950⟩,⟨Z777,Z1854,Z3351,Z4029⟩,⟨Z973,(R (R Z2166 u105 105) u122 122),Z3610,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4150 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1049 u5 5),Z2251,Z3660⟩,⟨Z447,(R (R Z1312 u28 28) u58 58),Z2434,Z3866⟩,⟨(R Z673 u30 30),Z1614,(R u128 Z2903 128),Z3973⟩,⟨(R u1 Z817 1),(R u37 Z1907 37),Z3433,Z4055⟩⟩,⟨⟨Z187,Z1126,Z2268,Z3712⟩,⟨Z485,(R (R Z1469 u30 30) u61 61),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3896⟩,⟨(R u7 Z714 7),(R u50 Z1728 50),(R u128 Z3246 128),Z3992⟩,⟨Z875,(R u101 (R u71 Z1997 71) 101),Z3503,(R Z4075 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),(R u62 Z2332 62),Z3757⟩,⟨(R Z541 u73 73),Z1534,Z2681,(R Z3934 u60 60)⟩,⟨Z758,Z1818,Z3319,(R Z4013 u56 56)⟩,⟨Z921,(R u57 Z2080 57),Z3551,Z4107⟩⟩,⟨⟨(R u71 Z365 71),Z1221,Z2382,Z3787⟩,⟨(R Z593 u92 92),(R Z1579 u27 27),(R u62 (R u50 Z2771 50) 62),Z3955⟩,⟨Z785,Z1868,Z3375,(R Z4034 u27 27)⟩,⟨(R (R Z992 u28 28) u52 52),Z2181,Z3615,(R Z4127 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4135,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1000,(R (R Z2193 u44 44) u59 59),Z3620⟩,⟨(R u1 Z392 1),Z1226,Z2389,Z3823⟩,⟨Z605,Z1585,Z2806,Z3961⟩,⟨Z795,(R u37 Z1880 37),Z3386,(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z155,(R (R Z4162 u56 56) u60 60),Z155,Z155⟩,Z1067,Z2257,Z3668⟩,⟨Z454,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2459 u64 64),Z3876⟩,⟨Z680,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3980⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z3443,(R Z4061 u56 56)⟩⟩,⟨⟨Z261,(R u7 Z1135 7),(R u37 Z2278 37),Z3719⟩,⟨Z493,(R Z1494 u89 89),Z2594,(R Z3906 u27 27)⟩,⟨(R u7 Z723 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u128 Z3298 128),Z3999⟩,⟨Z881,Z2029,Z3512,Z4085⟩⟩,⟨⟨(R u7 Z336 7),Z1193,(R u62 Z2343 62),Z3762⟩,⟨(R Z568 u44 44),(R Z1548 u126 126),Z2693,Z3942⟩,⟨Z770,(R Z1840 u44 44),Z3327,Z4020⟩,⟨Z948,(R (R Z2138 u44 44) u58 58),Z3568,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4140,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1021 u92 92),Z2205,Z3645⟩,⟨(R u1 Z405 1),(R u57 Z1245 57),Z2401,Z3833⟩,⟨(R Z625 u5 5),Z1592,(R Z2829 u56 56),Z3965⟩,⟨Z799,(R u101 Z1889 101),Z3408,(R (R Z4046 u27 27) u56 56)⟩⟩,⟨⟨Z159,(R Z1098 u30 30),Z2261,Z3691⟩,⟨Z458,(R (R Z1388 u89 89) u92 92),(R u128 Z2481 128),Z3880⟩,⟨Z701,(R u37 (R u1 Z1666 1) 37),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z3984⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1938 101),Z3452,Z4067⟩⟩,⟨⟨Z287,(R u7 Z1145 7),(R Z2299 u61 61),Z3733⟩,⟨(R (R Z514 u3 3) u27 27),(R (R Z1498 u89 89) u125 125),(R (R Z2619 u52 52) u59 59),Z3916⟩,⟨(R u71 Z739 71),(R Z1787 u3 3),(R u128 Z3309 128),Z4005⟩,⟨Z892,Z2054,Z3524,(R Z4095 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1205 u56 56),(R u62 Z2349 62),Z3776⟩,⟨Z573,Z1556,(R u37 Z2703 37),Z3946⟩,⟨Z774,Z1845,Z3335,Z4025⟩,⟨Z966,(R (R Z2143 u44 44) u58 58),Z3591,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1032,(R (R Z2220 u105 105) u123 123),Z3654⟩,⟨Z443,Z1288,Z2415,Z3841⟩,⟨(R (R Z651 u69 69) u73 73),Z1598,Z2858,Z3970⟩,⟨Z808,(R u101 Z1896 101),Z3425,Z4051⟩⟩,⟨⟨Z184,Z1123,Z2265,Z3707⟩,⟨Z478,(R (R Z1392 u92 92) u123 123),(R u121 (R u113 Z2532 113) 121),Z3884⟩,⟨Z705,Z1723,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3989⟩,⟨Z869,(R u37 (R u7 Z1973 7) 37),Z3469,Z4071⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1165 71),(R (R Z2325 u105 105) u125 125),Z3753⟩,⟨Z529,Z1529,Z2678,Z3926⟩,⟨(R u71 Z748 71),(R Z1813 u97 97),(R u128 (R Z3314 u126 126) 128),Z4009⟩,⟨(R (R Z914 u66 66) u114 114),(R u57 Z2070 57),Z3545,Z4104⟩⟩,⟨⟨(R u7 Z344 7),Z1213,Z2366,Z3783⟩,⟨Z579,Z1568,(R u62 (R u50 Z2758 50) 62),Z3951⟩,⟨Z778,Z1865,Z3353,(R Z4030 u56 56)⟩,⟨Z976,(R (R Z2167 u105 105) u122 122),Z3612,(R Z4124 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4152,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,Z2252,Z3661⟩,⟨Z450,(R (R Z1313 u30 30) u58 58),Z2435,Z3868⟩,⟨(R Z675 u30 30),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2908,Z3975⟩,⟨(R u1 Z819 1),(R u37 Z1908 37),Z3434,Z4056⟩⟩,⟨⟨(R Z188 u66 66),Z1127,Z2269,Z3713⟩,⟨(R (R Z487 u66 66) u73 73),(R (R Z1470 u30 30) u61 61),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3898⟩,⟨(R u7 Z716 7),(R u50 Z1729 50),(R u128 Z3247 128),Z3994⟩,⟨(R u50 Z877 50),(R u101 (R u71 Z1999 71) 101),Z3505,(R Z4076 u60 60)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1175 71),(R u62 Z2335 62),Z3758⟩,⟨Z546,Z1537,Z2682,Z3938⟩,⟨Z761,Z1819,Z3321,(R Z4014 u60 60)⟩,⟨Z924,(R u57 Z2083 57),Z3555,Z4109⟩⟩,⟨⟨(R u71 Z366 71),Z1222,Z2383,Z3789⟩,⟨(R Z595 u92 92),Z1580,(R u62 Z2773 62),(R Z3956 u56 56)⟩,⟨Z787,Z1869,Z3380,(R Z4035 u27 27)⟩,⟨(R (R Z994 u28 28) u52 52),Z2183,Z3616,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4136 u56 56),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1017 u92 92),(R (R Z2194 u44 44) u59 59),Z3632⟩,⟨(R u1 Z395 1),Z1227,Z2392,Z3824⟩,⟨Z609,Z1586,Z2817,Z3962⟩,⟨Z796,(R u37 Z1883 37),Z3388,(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z156,(R Z4164 u56 56),Z156,Z156⟩,Z1076,Z2258,Z3670⟩,⟨Z455,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3877⟩,⟨Z683,(R u128 Z1636 128),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z3981⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1932 101),Z3445,(R Z4062 u60 60)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1137 7),(R u37 Z2281 37),Z3721⟩,⟨Z494,(R (R Z1495 u89 89) u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3908⟩,⟨(R u7 Z725 7),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u128 Z3299 128),(R Z4000 u27 27)⟩,⟨(R u50 Z882 50),(R Z2034 u56 56),Z3515,Z4087⟩⟩,⟨⟨(R u7 Z337 7),Z1194,(R u62 Z2345 62),Z3763⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1550 u126 126),(R Z2694 u114 114),(R Z3943 u27 27)⟩,⟨Z771,(R (R Z1842 u44 44) u52 52),Z3328,Z4022⟩,⟨Z952,(R (R Z2140 u44 44) u58 58),Z3569,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1022 u92 92),(R (R Z2217 u105 105) u123 123),Z3651⟩,⟨Z410,(R u57 Z1253 57),Z2404,Z3835⟩,⟨Z628,Z1594,(R Z2830 u56 56),Z3966⟩,⟨Z801,(R u101 Z1891 101),Z3412,(R (R Z4047 u27 27) u60 60)⟩⟩,⟨⟨Z160,(R Z1101 u30 30),Z2262,Z3696⟩,⟨Z459,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2483,Z3881⟩,⟨Z702,(R u37 (R u1 Z1672 1) 37),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z3985⟩,⟨Z864,Z1958,Z3454,Z4068⟩⟩,⟨⟨Z293,(R u7 Z1148 7),(R u101 Z2304 101),Z3745⟩,⟨(R (R Z519 u3 3) u27 27),(R (R Z1499 u89 89) u125 125),(R (R Z2620 u49 49) u59 59),Z3920⟩,⟨(R u71 Z742 71),(R Z1788 u3 3),(R u128 Z3310 128),Z4006⟩,⟨Z895,Z2055,Z3525,(R Z4097 u60 60)⟩⟩,⟨⟨(R u7 Z341 7),Z1209,Z2351,Z3778⟩,⟨Z574,Z1557,(R u37 Z2710 37),Z3948⟩,⟨Z775,Z1847,Z3337,Z4026⟩,⟨Z970,(R (R Z2164 u105 105) u122 122),Z3593,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R (R Z2222 u105 105) u123 123),Z3656⟩,⟨Z444,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2420,Z3854⟩,⟨Z652,Z1603,(R u128 Z2894 128),Z3971⟩,⟨Z809,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3427,Z4053⟩⟩,⟨⟨Z185,Z1124,Z2266,Z3708⟩,⟨Z479,(R (R Z1393 u89 89) u123 123),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3885⟩,⟨(R u7 Z707 7),(R u50 Z1724 50),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3990⟩,⟨(R u50 Z871 50),(R u37 (R u7 Z1974 7) 37),Z3500,Z4072⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1167 71),Z2329,Z3754⟩,⟨Z538,Z1531,Z2679,Z3930⟩,⟨(R u71 Z749 71),(R Z1814 u97 97),Z3317,Z4010⟩,⟨(R (R Z915 u66 66) u114 114),(R u57 Z2074 57),Z3546,Z4105⟩⟩,⟨⟨Z360,Z1215,Z2368,Z3784⟩,⟨Z581,Z1569,(R u62 Z2762 62),Z3952⟩,⟨Z779,Z1866,Z3372,(R Z4031 u60 60)⟩,⟨Z982,(R (R Z2168 u105 105) u122 122),Z3613,(R Z4125 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4158 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,Z2253,Z3663⟩,⟨Z451,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2437,Z3873⟩,⟨(R Z676 u30 30),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2928 57),(R Z3976 u56 56)⟩,⟨(R u1 Z823 1),(R u37 Z1910 37),Z3436,Z4057⟩⟩,⟨⟨(R Z189 u66 66),Z1128,Z2271,Z3715⟩,⟨(R (R Z488 u66 66) u73 73),(R (R Z1471 u30 30) u61 61),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3900⟩,⟨(R u7 Z719 7),(R u50 Z1732 50),(R u128 Z3295 128),(R Z3995 u56 56)⟩,⟨Z878,(R u101 (R u71 Z2000 71) 101),Z3508,Z4078⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1182,(R u62 Z2339 62),Z3759⟩,⟨Z547,Z1538,Z2690,Z3939⟩,⟨Z762,Z1822,Z3322,Z4016⟩,⟨(R (R Z938 u3 3) u27 27),Z2086,Z3563,(R Z4110 u56 56)⟩⟩,⟨⟨(R u71 Z369 71),Z1223,Z2385,Z3791⟩,⟨(R Z596 u92 92),Z1581,Z2783,(R Z3957 u60 60)⟩,⟨Z788,Z1870,Z3382,(R Z4036 u27 27)⟩,⟨(R (R Z995 u28 28) u52 52),Z2185,Z3617,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4137 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1018 u92 92),(R (R Z2195 u44 44) u59 59),Z3635⟩,⟨(R u1 Z398 1),(R u57 Z1242 57),Z2394,Z3825⟩,⟨Z612,Z1590,Z2821,(R Z3963 u27 27)⟩,⟨Z797,(R u37 Z1885 37),Z3390,(R Z4042 u27 27)⟩⟩,⟨⟨⟨Z157,(R Z4166 u60 60),Z157,Z157⟩,Z1088,Z2259,Z3689⟩,⟨Z456,(R (R Z1339 u89 89) u122 122),(R (R Z2461 u44 44) u64 64),Z3878⟩,⟨Z699,(R u128 Z1642 128),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R Z3982 u27 27)⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),Z3446,Z4064⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1139 7),(R u37 Z2285 37),Z3722⟩,⟨Z497,(R (R Z1496 u89 89) u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3910⟩,⟨(R u71 Z733 71),Z1765,(R u128 Z3307 128),Z4002⟩,⟨(R u50 Z884 50),(R Z2035 u56 56),Z3519,Z4089⟩⟩,⟨⟨(R u7 Z338 7),Z1196,(R u62 Z2346 62),Z3764⟩,⟨(R (R Z571 u28 28) u44 44),Z1553,(R Z2696 u114 114),Z3944⟩,⟨Z772,(R (R Z1843 u44 44) u52 52),Z3331,Z4023⟩,⟨Z954,(R (R Z2141 u44 44) u58 58),Z3570,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4143 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1028,(R Z2218 u105 105),Z3652⟩,⟨Z440,(R u57 Z1254 57),Z2408,Z3837⟩,⟨Z635,Z1595,Z2839,Z3968⟩,⟨Z802,(R u101 Z1892 101),Z3415,(R Z4049 u27 27)⟩⟩,⟨⟨Z161,(R Z1102 u30 30),Z2263,Z3701⟩,⟨Z460,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u121 (R u113 Z2525 113) 121),Z3882⟩,⟨Z703,(R u37 (R u1 Z1677 1) 37),Z3211,Z3987⟩,⟨Z866,(R u37 (R u7 Z1962 7) 37),Z3456,Z4069⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u7 Z1149 7),(R u101 Z2311 101),Z3746⟩,⟨Z525,Z1527,Z2630,Z3922⟩,⟨(R u71 Z745 71),(R Z1791 u3 3),(R u128 (R Z3311 u126 126) 128),Z4007⟩,⟨Z901,Z2056,Z3531,Z4101⟩⟩,⟨⟨(R u7 Z342 7),Z1210,Z2356,Z3780⟩,⟨Z576,Z1562,(R u37 Z2716 37),Z3949⟩,⟨Z776,Z1853,Z3339,Z4027⟩,⟨Z971,(R Z2165 u105 105),Z3596,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4149 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),Z2250,Z3658⟩,⟨Z446,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2432,Z3861⟩,⟨Z653,Z1606,(R u128 Z2896 128),Z3972⟩,⟨Z811,(R u37 Z1906 37),Z3432,Z4054⟩⟩,⟨⟨Z186,Z1125,Z2267,Z3710⟩,⟨Z482,Z1447,(R u50 Z2560 50),Z3886⟩,⟨(R u7 Z713 7),(R u50 Z1726 50),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3991⟩,⟨(R u50 Z873 50),(R u101 (R u71 Z1988 71) 101),Z3501,Z4074⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1172 71),Z2330,Z3756⟩,⟨(R Z540 u73 73),Z1532,Z2680,(R Z3932 u56 56)⟩,⟨(R u71 Z751 71),(R Z1817 u97 97),Z3318,Z4012⟩,⟨Z917,(R u57 Z2076 57),Z3547,Z4106⟩⟩,⟨⟨(R u71 Z362 71),Z1220,Z2373,Z3786⟩,⟨Z587,(R Z1574 u27 27),(R u62 (R u50 Z2770 50) 62),Z3953⟩,⟨Z780,Z1867,Z3373,Z4033⟩,⟨(R Z991 u28 28),Z2170,Z3614,(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4159 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1058,Z2255,Z3665⟩,⟨Z452,(R (R Z1335 u89 89) u92 92),(R (R Z2456 u44 44) u64 64),Z3874⟩,⟨(R Z678 u30 30),(R (R Z1630 u30 30) u64 64),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R Z3977 u60 60)⟩,⟨(R u1 Z825 1),(R u37 Z1911 37),Z3437,Z4058⟩⟩,⟨⟨(R Z190 u66 66),Z1129,Z2273,Z3716⟩,⟨(R (R Z490 u66 66) u73 73),(R (R Z1472 u30 30) u61 61),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3902⟩,⟨(R u7 Z720 7),Z1734,(R u128 Z3296 128),(R Z3996 u60 60)⟩,⟨(R u50 Z879 50),Z2011,Z3509,Z4079⟩⟩,⟨⟨Z334,Z1184,(R u62 Z2341 62),Z3760⟩,⟨Z548,Z1540,Z2691,Z3940⟩,⟨Z764,Z1825,Z3324,(R Z4017 u27 27)⟩,⟨(R (R Z943 u3 3) u27 27),Z2117,Z3564,(R Z4111 u60 60)⟩⟩,⟨⟨Z386,Z1224,Z2386,Z3792⟩,⟨(R Z597 u92 92),Z1582,Z2795,Z3959⟩,⟨Z790,(R u37 Z1873 37),Z3384,(R Z4038 u27 27)⟩,⟨(R (R Z996 u28 28) u52 52),Z2188,Z3618,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296096 ok2296096)
