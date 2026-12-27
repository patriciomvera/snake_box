import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1723948 : Store4 := (node (node (node (node (node (lf 141841429217284) (lf 106115691405495) (lf 139104127393965) (lf 1523779)) (node (lf 237593) (lf 1794253) (lf 140204511707326) (lf 237593)) (node (lf 53330676293661) (lf 6510288921) (lf 3490135) (lf 53330676293661)) (node (lf 8707709974640019669132) (lf 1144037465621381278) (lf 1695879) (lf 8707709974640019669132))) (node (node (lf 1105927) (lf 9371810785588483047582) (lf 16040927409) (lf 123158187999296)) (node (lf 1253401) (lf 14832738501) (lf 3244303) (lf 1253401)) (node (lf 106113677861009) (lf 14832853147) (lf 3506533) (lf 106113677861009)) (node (lf 3288702993) (lf 1013431976446263456) (lf 13087473688) (lf 3288702993))) (node (node (lf 900803498022609030) (lf 869298094524989600) (lf 15571026104) (lf 17047249022)) (node (lf 2214830093) (lf 1712209) (lf 3506473) (lf 2214830093)) (node (lf 1368103) (lf 123709890978005) (lf 3375485) (lf 1368103)) (node (lf 104465886920854) (lf 1071984270166999238) (lf 10469629980) (lf 104465886920854))) (node (node (lf 1695919) (lf 927851487757353094) (lf 208915598770268) (lf 17047347326)) (node (lf 14966595743) (lf 1744981) (lf 3457353) (lf 14966595743)) (node (lf 129205167038635) (lf 9298154428528259072156) (lf 10470088732) (lf 129205167038635)) (node (lf 106115557187757) (lf 16040960235) (lf 126455380754476) (lf 106115557187757)))) (node (node (node (lf 1597573) (lf 106115691372719) (lf 69826438291503) (lf 1695930)) (node (lf 237573) (lf 1925315) (lf 3187075) (lf 237573)) (node (lf 87046200935750735069642768) (lf 15101272277) (lf 3318163) (lf 87046200935750735069642768)) (node (lf 7449600047) (lf 53332690018337) (lf 15033491552) (lf 7449600047))) (node (node (lf 581639) (lf 175926223028272) (lf 130857723298000) (lf 13422362691)) (node (lf 828750302635278472) (lf 14832738445) (lf 3457297) (lf 828750302635278472)) (node (lf 8264866511433774596240) (lf 9224371956933029675162) (lf 3457383) (lf 8264866511433774596240)) (node (lf 12953460911) (lf 15772442787) (lf 116558433779736) (lf 12953460911))) (node (node (lf 112710479126669) (lf 1614019) (lf 16980599019) (lf 123158724870216)) (node (lf 846764701413228684) (lf 14027432137) (lf 3391789) (lf 846764701413228684)) (node (lf 127005875298467) (lf 123709890928845) (lf 3473789) (lf 127005875298467)) (node (lf 12953526425) (lf 1908841) (lf 126454307012636) (lf 12953526425))) (node (node (lf 5436088337) (lf 44535120453701) (lf 139104999932092) (lf 139652204838996)) (node (lf 12819095703) (lf 120960776315090) (lf 3244363) (lf 12819095703)) (node (lf 1053944579064430763) (lf 69825498701915) (lf 1491079) (lf 1053944579064430763)) (node (lf 139100906021037) (lf 15772442795) (lf 12886392896) (lf 139100906021037)))) (node (node (node (lf 1597587) (lf 140200686117023) (lf 17114718443) (lf 16912957564)) (node (lf 1237015) (lf 6241787981) (lf 3285391) (lf 1237015)) (node (lf 123705863954585) (lf 15101272217) (lf 3473761) (lf 123705863954585)) (node (lf 12819226795) (lf 12986944727638820388896) (lf 17046683655) (lf 12819226795))) (node (node (lf 1630343) (lf 106115691421857) (lf 129757943038128) (lf 14227767363)) (node (lf 972878685320454280) (lf 663631) (lf 3408153) (lf 972878685320454280)) (node (lf 11208532131) (lf 68725718605909) (lf 3285391) (lf 11208532131)) (node (lf 12953460881) (lf 23891607620) (lf 139648178307096) (lf 12953460881))) (node (node (lf 1187975) (lf 1613893) (lf 17114816731) (lf 14227767375)) (node (lf 990895282651873420) (lf 123709085524113) (lf 3408193) (lf 990895282651873420)) (node (lf 162730942447624) (lf 123709890863261) (lf 3383707) (lf 162730942447624)) (node (lf 105015911211163) (lf 860233) (lf 12483657772) (lf 105015911211163))) (node (node (lf 10805715081) (lf 99135754527527676485877768) (lf 210015244632158) (lf 138553901154406)) (node (lf 35736342749213) (lf 188022797303878) (lf 3375445) (lf 35736342749213)) (node (lf 1351139265060642828) (lf 69825498701855) (lf 12886007872) (lf 1351139265060642828)) (node (lf 139101174472861) (lf 68726792478765) (lf 1491023) (lf 139101174472861)))) (node (node (node (lf 13221568645) (lf 140200551866543) (lf 140203773452463) (lf 109964048269376)) (node (lf 100615985504407) (lf 14027432133) (lf 3547567) (lf 100615985504407)) (node (lf 123705863938201) (lf 6376104027) (lf 3375461) (lf 123705863938201)) (node (lf 16040583343) (lf 123709890961569) (lf 12215058456) (lf 16040583343))) (node (node (lf 4899086345) (lf 869299194305118384) (lf 15638143161) (lf 15435874371)) (node (lf 120409073885339) (lf 1712335) (lf 3309863) (lf 120409073885339)) (node (lf 1017906985415508131) (lf 68725987057693) (lf 3252619) (lf 1017906985415508131)) (node (lf 104465954168998) (lf 1612345848116068390) (lf 105563585773596) (lf 104465954168998))) (node (node (lf 1302663) (lf 117111747289221) (lf 2072701) (lf 15435874383)) (node (lf 4228112407) (lf 14698586323) (lf 3522881) (lf 4228112407)) (node (lf 1400875) (lf 139103053717661) (lf 3539327) (lf 1400875)) (node (lf 1126004373065261226) (lf 1908937) (lf 109962706092076) (lf 1126004373065261226))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 140204578824415) (lf 7674638256168252833928)) (node (lf 35736342732825) (lf 1777753) (lf 3359063) (lf 35736342732825)) (node (lf 130303739076749) (lf 140202833862875) (lf 13422362631) (lf 130303739076749)) (node (lf 1564735) (lf 15906726061) (lf 15436529766) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 106115691405487) (lf 1135037413930401964) (lf 1597626)) (node (lf 5704491033) (lf 1925325) (lf 140204511576254) (lf 5704491033)) (node (lf 35736342700049) (lf 5973286937) (lf 3539287) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 1144036915530023070) (lf 14227767303) (lf 8707709976289488437388))) (node (node (lf 73735) (lf 9371806279240076607646) (lf 15906709713) (lf 126456722931776)) (node (lf 10330573015638421454856) (lf 15906480325) (lf 3260687) (lf 10330573015638421454856)) (node (lf 123705863905425) (lf 14967070931) (lf 3539301) (lf 123705863905425)) (node (lf 4362477585) (lf 1013430876934635680) (lf 109961363914776) (lf 4362477585))) (node (node (lf 24740957921293) (lf 1597507) (lf 15571026104) (lf 13422420040)) (node (lf 88521223397517) (lf 53331750395977) (lf 3522857) (lf 88521223397517)) (node (lf 6912598055) (lf 139103053766869) (lf 3391869) (lf 6912598055)) (node (lf 106115288719513) (lf 1071984270166999206) (lf 13892812828) (lf 106115288719513))) (node (node (lf 927837191354318982) (lf 8486430125394151096454) (lf 139104127525053) (lf 123159530176596)) (node (lf 10671579287) (lf 1531274456747122756) (lf 3490121) (lf 10671579287)) (node (lf 102816082649251) (lf 9298167940976408625308) (lf 11543085063) (lf 102816082649251)) (node (lf 106115557187741) (lf 15906726115) (lf 138550008840236) (lf 106115557187741)))) (node (node (node (lf 1204359) (lf 106115691372703) (lf 13503516619794991923246) (lf 14228602964)) (node (lf 696349) (lf 1925339) (lf 3195139) (lf 696349)) (node (lf 106113677910173) (lf 14564368585) (lf 3375457) (lf 106113677910173)) (node (lf 12819243183) (lf 12986944728738600517712) (lf 15435874311) (lf 12819243183))) (node (node (lf 1122439) (lf 175926223028256) (lf 130857723297968) (lf 13423370312)) (node (lf 972865490711134344) (lf 15906480269) (lf 3178773) (lf 972865490711134344)) (node (lf 8265006124671624773784) (lf 1810525) (lf 3506535) (lf 8265006124671624773784)) (node (lf 106114751766673) (lf 1053968771877191842) (lf 123155503644696) (lf 106114751766673))) (node (node (lf 95118293049477) (lf 1630403) (lf 16980599003) (lf 126457259802696)) (node (lf 990879889489084556) (lf 15101206733) (lf 3522861) (lf 990879889489084556)) (node (lf 819750800901554310) (lf 139103322218709) (lf 3506557) (lf 819750800901554310)) (node (lf 105565532897432) (lf 7047274569) (lf 138548935098396) (lf 105565532897432))) (node (node (lf 5436219409) (lf 48933166948361) (lf 1139548160517701820) (lf 126458870415456)) (node (lf 14966579351) (lf 118761551708356) (lf 3260747) (lf 14966579351)) (node (lf 1417261) (lf 53332690034719) (lf 1523719) (lf 1417261)) (node (lf 139100906021021) (lf 9224444023324234498218) (lf 1491011) (lf 139100906021021)))) (node (node (node (lf 1597603) (lf 105015911309487) (lf 17114718439) (lf 17047175294)) (node (lf 2080579607) (lf 7315529805) (lf 3293443) (lf 2080579607)) (node (lf 123708011454623) (lf 14564270233) (lf 3490145) (lf 123708011454623)) (node (lf 16040452267) (lf 123710025212121) (lf 17046757502) (lf 16040452267))) (node (node (lf 1122313) (lf 106115691389105) (lf 2056419) (lf 14228676692)) (node (lf 87421711769747) (lf 647239) (lf 3424537) (lf 87421711769747)) (node (lf 11476983971) (lf 68725718605853) (lf 3309935) (lf 11476983971)) (node (lf 864788446912544912) (lf 195720318353476) (lf 94568469331996) (lf 864788446912544912))) (node (node (lf 1302673) (lf 5167980613) (lf 17114816699) (lf 14228774996)) (node (lf 990895282853224588) (lf 14027399313) (lf 3440961) (lf 990895282853224588)) (node (lf 162734700625958) (lf 139103322218653) (lf 3408255) (lf 162734700625958)) (node (lf 138001528610971) (lf 1908967) (lf 105564659515436) (lf 138001528610971))) (node (node (lf 11879456905) (lf 119311039013063) (lf 210015244632126) (lf 139653412798566)) (node (lf 35736342749209) (lf 188022797303830) (lf 3391829) (lf 35736342749209)) (node (lf 103915728511147) (lf 8523604059) (lf 1597447) (lf 103915728511147)) (node (lf 139100905906333) (lf 8389501005) (lf 1695926) (lf 139100905906333)))) (node (node (node (lf 13221601413) (lf 140200551866527) (lf 9372022478413690945710) (lf 12885549120)) (node (lf 100615985488019) (lf 14832771277) (lf 3244301) (lf 100615985488019)) (node (lf 106113677893777) (lf 14967087323) (lf 3391845) (lf 106113677893777)) (node (lf 1450033) (lf 1013431976714764496) (lf 12483493912) (lf 1450033))) (node (node (lf 4899151881) (lf 869299194305118368) (lf 1900760) (lf 15436636262)) (node (lf 102815008776339) (lf 1695943) (lf 3375401) (lf 102815008776339)) (node (lf 11544076450) (lf 68725718556701) (lf 3449251) (lf 11544076450)) (node (lf 104465954168982) (lf 131407277777063) (lf 10469531676) (lf 104465954168982))) (node (node (lf 1433735) (lf 918844288368394372) (lf 208915598770268) (lf 15436734566)) (node (lf 6375596055) (lf 14295916691) (lf 3547567) (lf 6375596055)) (node (lf 163834346455083) (lf 139103053652125) (lf 10200743943) (lf 163834346455083)) (node (lf 1126004373065261210) (lf 1925227) (lf 13892943916) (lf 1126004373065261210))) (node (node (lf 10403111059) (lf 876611) (lf 140204578693311) (lf 10403111059)) (node (lf 53328528777241) (lf 6510288981) (lf 3408215) (lf 53328528777241)) (node (lf 6936768500368374268044) (lf 140202833862815) (lf 13422878792) (lf 6936768500368374268044)) (node (lf 69823350956079) (lf 16980484301) (lf 16912924796) (lf 69823350956079))))) (node (node (node (node (lf 1204357) (lf 106115691405471) (lf 1957999) (lf 13423296584)) (node (lf 204805) (lf 1794255) (lf 140203706269886) (lf 204805)) (node (lf 53330676293657) (lf 53332287332425) (lf 3244381) (lf 53330676293657)) (node (lf 7449485359) (lf 1843297) (lf 14228185172) (lf 7449485359))) (node (node (lf 188423) (lf 1581121) (lf 15906709681) (lf 138551351017536)) (node (lf 119307817394327) (lf 13758931085) (lf 3293455) (lf 119307817394327)) (node (lf 123708011454617) (lf 14967070875) (lf 3359079) (lf 123708011454617)) (node (lf 106114751783085) (lf 15772475619) (lf 10201194520) (lf 106114751783085))) (node (node (lf 9887797121271134789636) (lf 565315) (lf 15571026104) (lf 13893173320)) (node (lf 121506840682651) (lf 53331750363153) (lf 3195179) (lf 121506840682651)) (node (lf 1324114368627269638) (lf 121510733455517) (lf 3416479) (lf 1324114368627269638)) (node (lf 12953526455) (lf 1044962122311188646) (lf 116558702215196) (lf 12953526455))) (node (node (lf 1187857) (lf 1035941177349128326) (lf 139105000063196) (lf 126458065109076)) (node (lf 12819095707) (lf 121510599237843) (lf 3162443) (lf 12819095707)) (node (lf 129205167055019) (lf 1826911) (lf 11543830572) (lf 129205167055019)) (node (lf 139101174472891) (lf 15906726059) (lf 139649520484396) (lf 139101174472891)))) (node (node (node (lf 1335431) (lf 140200686117047) (lf 13503584176538449985582) (lf 15033909344)) (node (lf 696325) (lf 1053962173398220994) (lf 3227907) (lf 696325)) (node (lf 123705863954589) (lf 14564368537) (lf 3408225) (lf 123705863954589)) (node (lf 16040468655) (lf 12986944728738600517664) (lf 15436144742) (lf 16040468655))) (node (node (lf 1237127) (lf 1441187619047604256) (lf 130857723101360) (lf 1695811)) (node (lf 972878685320454294) (lf 8707854109071898083468) (lf 3211543) (lf 972878685320454294)) (node (lf 8265006124671624741008) (lf 68725987057755) (lf 3211631) (lf 8265006124671624741008)) (node (lf 12953460909) (lf 195720318353476) (lf 126454038577176) (lf 12953460909))) (node (node (lf 112711552966797) (lf 1728707) (lf 16980598971) (lf 138551887888456)) (node (lf 990895282853224602) (lf 14027432081) (lf 3277119) (lf 990895282853224602)) (node (lf 1035923583015338118) (lf 123709890928797) (lf 3539325) (lf 1035923583015338118)) (node (lf 138001528627387) (lf 860263) (lf 139648446742556) (lf 138001528627387))) (node (node (lf 82209907429036952849055752) (lf 99135754527527676485877828) (lf 139104060407996) (lf 138553498501216)) (node (lf 14966841503) (lf 120960574963908) (lf 3178833) (lf 14966841503)) (node (lf 1351106279510458380) (lf 8523620447) (lf 1523847) (lf 1351106279510458380)) (node (lf 106115557073053) (lf 1941613) (lf 1597622) (lf 106115557073053)))) (node (node (node (lf 873787397950718084) (lf 105015911309471) (lf 16040911023) (lf 12885450816)) (node (lf 1252017190694215686) (lf 7315497029) (lf 3350935) (lf 1252017190694215686)) (node (lf 88521223381137) (lf 1008925627771322520) (lf 3514795) (lf 88521223381137)) (node (lf 12819226791) (lf 123710025212065) (lf 85772107743256) (lf 12819226791))) (node (node (lf 4899020805) (lf 106115557171377) (lf 2056403) (lf 15033172035)) (node (lf 102815008792731) (lf 778319) (lf 3522841) (lf 102815008792731)) (node (lf 15235080355) (lf 68725987057749) (lf 3342703) (lf 15235080355)) (node (lf 105015777091751) (lf 1892455) (lf 12215091228) (lf 105015777091751))) (node (node (lf 1433745) (lf 5704851525) (lf 16846250171) (lf 15033172047)) (node (lf 4228128799) (lf 15101206673) (lf 3473729) (lf 4228128799)) (node (lf 162734700544008) (lf 139103053717709) (lf 3441023) (lf 162734700544008)) (node (lf 138001260044443) (lf 15638257865) (lf 11543273516) (lf 138001260044443))) (node (node (lf 11879587985) (lf 8560262142083443769540) (lf 210015244501054) (lf 139654889193596)) (node (lf 53328528793625) (lf 188022394503190) (lf 3424597) (lf 53328528793625)) (node (lf 130304007577771) (lf 6376087583) (lf 1105987) (lf 130304007577771)) (node (lf 864795044787617948) (lf 8389500973) (lf 14228570196) (lf 864795044787617948)))) (node (node (node (lf 13221798021) (lf 140200551833775) (lf 16040960233) (lf 13893107776)) (node (lf 711652314142883974) (lf 15906513101) (lf 3162383) (lf 711652314142883974)) (node (lf 123705863938193) (lf 14832853203) (lf 3424613) (lf 123705863938193)) (node (lf 4362477615) (lf 1013431976714764448) (lf 105563317338136) (lf 4362477615))) (node (node (lf 684626317392527492) (lf 869299194305052832) (lf 1900728) (lf 16913031292)) (node (lf 981871590655615122) (lf 1827023) (lf 3408169) (lf 981871590655615122)) (node (lf 11074289796) (lf 68725718491165) (lf 3187075) (lf 11074289796)) (node (lf 101167352037526) (lf 131407143526567) (lf 13087506460) (lf 101167352037526))) (node (node (lf 1433759) (lf 954875284410613892) (lf 25502392428) (lf 16913129596)) (node (lf 10805829783) (lf 14698569875) (lf 3375433) (lf 10805829783)) (node (lf 102816082665643) (lf 9298167940976811344076) (lf 10201653272) (lf 102816082665643)) (node (lf 1126003273486385306) (lf 7449976939) (lf 116559775957036) (lf 1126003273486385306))) (node (node (lf 14161240211) (lf 12175328519692063703106) (lf 140203773386943) (lf 14161240211)) (node (lf 35736342732817) (lf 5973385289) (lf 3424599) (lf 35736342732817)) (node (lf 8707709976289488486564) (lf 140202699612319) (lf 1695751) (lf 8707709976289488486564)) (node (lf 69823350956063) (lf 16980484269) (lf 17047142526) (lf 69823350956063))))) (node (node (node (node (lf 1335429) (lf 140200686117051) (lf 69826438324327) (lf 1523791)) (node (lf 696345) (lf 1925327) (lf 3162371) (lf 696345)) (node (lf 53330676293649) (lf 53332287234073) (lf 3277149) (lf 53330676293649)) (node (lf 7449468967) (lf 53332690051153) (lf 15033171975) (lf 7449468967))) (node (node (lf 319495) (lf 1441187619047604256) (lf 15638077617) (lf 139650862661696)) (node (lf 119309428072601) (lf 15906611405) (lf 3326223) (lf 119309428072601)) (node (lf 123708011454609) (lf 14698569883) (lf 3408231) (lf 123708011454609)) (node (lf 11879702701) (lf 15504007331) (lf 13892780056) (lf 11879702701))) (node (node (lf 95118293082253) (lf 581699) (lf 17114833147) (lf 116561655005256)) (node (lf 121508719730843) (lf 12396576851988690042896) (lf 3244331) (lf 121508719730843)) (node (lf 127005338427555) (lf 139103053766813) (lf 3441021) (lf 127005338427555)) (node (lf 12416639129) (lf 1071984270166769830) (lf 123155772080156) (lf 12416639129))) (node (node (lf 5435957257) (lf 1646665) (lf 139105000063164) (lf 138552693194836)) (node (lf 14966579355) (lf 990910679573217476) (lf 3195211) (lf 14966579355)) (node (lf 1053937981860438178) (lf 6510338139) (lf 1490951) (lf 1053937981860438178)) (node (lf 103916399599773) (lf 16040943787) (lf 1523894) (lf 103916399599773)))) (node (node (node (lf 1335443) (lf 140200686117039) (lf 16040943847) (lf 15436562534)) (node (lf 1243039678521868292) (lf 5436448837) (lf 3252619) (lf 1243039678521868292)) (node (lf 106113677910169) (lf 15101272265) (lf 3440993) (lf 106113677910169)) (node (lf 11745452199) (lf 12986944728738332016672) (lf 16912539772) (lf 11745452199))) (node (node (lf 1368199) (lf 175926222913568) (lf 130857454665904) (lf 1597519)) (node (lf 972878684850667656) (lf 1695823) (lf 3375385) (lf 972878684850667656)) (node (lf 8265006124671490523280) (lf 53332555816989) (lf 3244399) (lf 8265006124671490523280)) (node (lf 11879686289) (lf 23891640424) (lf 138548666662936) (lf 11879686289))) (node (node (lf 9961593105864873607174) (lf 1859779) (lf 17114816747) (lf 139651399532616)) (node (lf 8117414157133615939724) (lf 15101206729) (lf 3375425) (lf 8117414157133615939724)) (node (lf 7046832137) (lf 139103322218701) (lf 3359103) (lf 7046832137)) (node (lf 138001394393243) (lf 7047274569) (lf 12215222316) (lf 138001394393243))) (node (node (lf 10805715085) (lf 99135754527523827993837576) (lf 2089087) (lf 139653010145376)) (node (lf 1318945) (lf 120960776315076) (lf 3342673) (lf 1318945)) (node (lf 1351139265060642858) (lf 6510338079) (lf 12885426183) (lf 1351139265060642858)) (node (lf 139101174472877) (lf 8389501035) (lf 13423263816) (lf 139101174472877)))) (node (node (node (lf 106501) (lf 140200551866551) (lf 17114718383) (lf 13087801408)) (node (lf 100615582834835) (lf 7315628109) (lf 3449251) (lf 100615582834835)) (node (lf 106113677893785) (lf 1794139) (lf 3539297) (lf 106113677893785)) (node (lf 16040452263) (lf 123710025179297) (lf 94568200896536) (lf 16040452263))) (node (node (lf 1677860873) (lf 106115557171361) (lf 16779067602) (lf 15033983072)) (node (lf 102814874558611) (lf 909391) (lf 3178785) (lf 102814874558611)) (node (lf 15235113123) (lf 68725987057741) (lf 3482023) (lf 15235113123)) (node (lf 105015777091735) (lf 1612349146718330950) (lf 12483526684) (lf 105015777091735))) (node (node (lf 1695889) (lf 4899512325) (lf 16846119099) (lf 15034081376)) (node (lf 6375612447) (lf 8265082710607389065360) (lf 3506497) (lf 6375612447)) (node (lf 162734700625928) (lf 121510330736797) (lf 3473791) (lf 162734700625928)) (node (lf 855787295844155546) (lf 15638257865) (lf 13087637548) (lf 855787295844155546))) (node (node (lf 14027071633) (lf 8560226109437932765320) (lf 1720444884026638398) (lf 14027071633)) (node (lf 53330676293663) (lf 1540282755513368598) (lf 3473749) (lf 53330676293663)) (node (lf 130304812916909) (lf 8523603999) (lf 1597575) (lf 130304812916909)) (node (lf 1135012671898615964) (lf 16980484331) (lf 15033876576) (lf 1135012671898615964)))) (node (node (node (lf 882795696314450053) (lf 140200551833759) (lf 16040960177) (lf 116561118134336)) (node (lf 819742003734659206) (lf 14027432077) (lf 3211535) (lf 819742003734659206)) (node (lf 123708011454621) (lf 16846135515) (lf 3457381) (lf 123708011454621)) (node (lf 4362477613) (lf 1013431976714698912) (lf 10201096216) (lf 4362477613))) (node (node (lf 900803497552822404) (lf 869299194036617376) (lf 1769656) (lf 17046683715)) (node (lf 1286173) (lf 1958095) (lf 3424553) (lf 1286173)) (node (lf 11544076420) (lf 105180088500219139439820828) (lf 3219847) (lf 11544076420)) (node (lf 855785096552431766) (lf 127008828350631) (lf 109961632350236) (lf 855785096552431766))) (node (node (lf 1695903) (lf 6912811079) (lf 25502392412) (lf 17046683727)) (node (lf 12819112095) (lf 981901281160872082) (lf 3408201) (lf 12819112095)) (node (lf 102815948431523) (lf 9298167940976811344028) (lf 10469212167) (lf 102815948431523)) (node (lf 1126004372998013082) (lf 7315742763) (lf 123156845821996) (lf 1126004372998013082))) (node (node (lf 115459056910483) (lf 1695949) (lf 140204511707358) (lf 115459056910483)) (node (lf 53328528777233) (lf 6510288969) (lf 3473751) (lf 53328528777233)) (node (lf 8707709976289488486540) (lf 1008928926708908190) (lf 1105999) (lf 8707709976289488486540)) (node (lf 1432213954964602910) (lf 15906480301) (lf 12886425664) (lf 1432213954964602910))))))
set_option maxRecDepth 524288 in
private def p1723948 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xec428d84de81f3041407c85c68e4317cc0098009002214da38fc2f30e3b121c257471b832a053238cc25107611c5e23886998d320bc238ac2550761180e00486028dab0da41b886a48343068402181708d9f176c1fd84e18012138235cc0130022002429446418b5a18f61e9843c89c3004400984e08c77067c11446378026004429f4603802600443014501802600442804633839610fa2bbc0130aed18be1e9843a813f038c03d809e8c5710d4174461785aa0e8a253c1e7094d17b60af84e70025175e387801086430c841ab80b7002211540ed432988ae0ca22dec2170d71168615282ec8b0b0a9c15182ec8b0302d410a81d68aff10d41754577802214522bac24905d915ce0bf817b07f2004c004813c8acb18740b080090c3a057c0b080110a5115860f386d4802b162400a455d8b1e15ca29fc55d0a7d14de2b485368a5315c429445158b0a18ca284c58d0a2914062b0850889c7164c28044e18aca138a26dc57b09c10a362c0828c899715fc26d40218042132a121c5750485092e15d824a84c30aec13042638576098a146c5770519004e009828c80130024146401180220a3200ac637002915ce31e80148a7f168400a45378bda0052294c6170029145631d80148a1316f400a45018c820052271c5d700291386315801489b718bc00a44cb8ae60052121c2430029093612680148493092400a424f849e0052027c509009d00062848000898714fc367448b8a7e122a254c4db0985129626d84ca8943145428044938a2a138a036c53700d9106e29b8528881b14dc270406d895201b2027c4a5009d102e250804e8003124c000426985fe09a210fc363043d09f615b827c85330d2414c4145804e051204ac02501290eae15b840c858f0ac4163403d856e102a015c02b00790106015804085af0ae416b409d805a027204fc02d013d0536017814c829700bc0a542df849a0b7a12dc24904b50e0e12783aa87030af41c1437f857a0dfa132c2bd0701092e125826484c3092c13043e7857e106a131c24b04c500fe015803e8327064c1f34713841a08fa245c48b00011ab603a86ac834f06bc0d3806289cf11540ec427d84fa102c273853f0a590c7e18f831b090502a6016802b01511bee30486fa8e23079c387c45502c20762384c411090112de0f184b70e1114f61bb83730d4912de229820703c6122405a81da893b12740274269871609a4178449d893a14f425b422380aa014c111470d857a0ae41d0436184fe0a141b044e5882613943784321863e0c840ed470b8c1a0db43094703808e032210fc21f0e050976124825c8e13081c11e470787aa104c2174705857e0aec1e34703885e10c415383e105191c0608b812506bd1bfe105820900c51bf60f185b4843f09241258274843b087410f806286c70afc15c842e86bb0a2c1ae435f86c60a041af46fb8ada018a37cc21709050f9e1f381668def0d9c17846f5808e045406946f381220bd2378c413078113f624384dc892f0e3424b84fc8ddf0334064831d05520d72376c5250a811bae29284ba8dd30ce422f46e7858a09c22a2c1bd037606542a246e588c2147c1d746e3828206f2370c25507591ad624384ba8a77097c1dc41a583560694031451f8d6a147a25ac309087d12ce29d84b28933126425a449f893e013a36fc1c90d110a6621a83a305320b9a1ebc3d70875060602681808dbb0c4c21f46db858e013c276853d09391a3e3418156897f14ec25f46838d0612fa274c4e904f91546223844d0c2514c616583a28a0f071c275c311087d1246283827d092213aa27cc04d0305133634184b289570414347845c89470d2c18482ee890f154427c413f8402076a09dc13b000e04fa0ffc04f03fe128c29884cc811f000404784870a7a12aa36cc40f074a0f0236bc125074513962198480891306c40d48062825f1224272827c825704ac029812e80cf09bc033826c89eb14ec27a46d58d9a018c369c0b5042a076a366c15d0d991b460e4843e8d9f139c13e46cd8426076210dc2190436018a358c15f03b9080e10186b08d830db423a40df83b6077406f86c087bf07ac234416d842e06ea0adc16d02e20f7c0ad46cb87b210ea364c44708d11b1e1ac81f108d11b16107821100c51b0e10081ba8d83064403146bf843e06ea35ec30f0875111618884448d77111c23246b988a6077a35bc3f508b9110618584408d6b14dc2a446b3841a1202358c20500c51abe28f853709ed1ab60c5854581be018a28dc5450a35143e1fe8466892f125c28744c98a8a1322262c53f098918ce31980148d57161432980628a3b14ec28e46038c0615b400a46a98d36142a353c0e701791a96027827d093e14fc27346a389b208ba350c34d05d11a7e1ac84688d1f1a3c117469d871a135c289c5150a251a4e1c685438a861514286454f8d26153a34dc5510a9d1a662aa86978a7613f234ac2d9086d1a4e2a884ce894f011c0c14495809e12542534691820a08aa347c4d10d1b15142a1468b838e1a26186843e8d0f0b541cf46858a3214962a885248d0714ec269448f8002013c245853f093d1236000848f09191a0629b851e8cff120c2f782170c09136624c84d889e715142794539800209f4246853909d119f61a5846483a3079c0e8817e8cf7047408680628cf31814305867784aa0b8a144c2890029) (q (ReplayFast.packedGroup 6 0x11441bf412981de19e4305876f061218340e286df0e5a063430887a5046207b42db83390f1a1e8c09480550f4e1acc241837f03760a2c04e800f03721a541dd83828f4f11440dd81b906fe0274242800f077605323d2c0ef0cf2182c3b783090c1a07140c686110c1215b43b885b706721e341068239034a1e8e06e81ba8f1b0c242a147718236042c37f87708cf31e3417c82e1031a1844043859b038e0c4c18886050c1a0cd433c84f70d021e8431e860e8f4309541e583b08f1b10fc0e3878c876715241d945178a2e134c115877b83f607f435245178d2e0bc2259c1050ad6180430383dd0ebe156426c822b020602143a040f38a16145c286869b09b21a34079875e895f12bc25884b30d361a34269847101e711741ee80f28d271a4c22f44cd820a08ac26680a28a870634308877b0a86117a376c6ed08b91e76032821c8f370f741d547998076097c17f8105014612bc24382f48f13050c162856b0c02181c3c48797810a1daa3c4c0910bce05042cd81c703791e0e1848155097a146c1d8808104a20bbc1a685b68d7b0f6435e477f829207023bec77f05ed1dc60d282388d530be4306830d0b361c2c082838e853309b41db852509b908de12b848c83e70e9421b418d8f12166c3ce8783031a10fc1858605053217fc3c4859b031a08dc3068105087a0f2401d868f033e07cc2e8418d8f12166c0c6860507b21dc421d418d831a154430987970f12166c2b682670d52183c3cd80870c161e6420e84110efa11923cdc43b079e099c3c48237062a097c3cc840508221df43cd879f8a3214941db4799853217fc11b860d0f12166c082848108fe07e4076837f068611943cd83fd0a46174426c819f044d1aa61e98413090206d413083c6831b0634307862f0f12166c35486050ee30c2c3ce46a98c5e0be41e982990bfe08dc306846f0f12166c082803b07a21a3c0cd819f0ba21c2c1fe843108560b04202838f0d521d7a0c6c7890b3618243cc844b0892180c3cf83cd031a10e4043862b0c1506361fd83b5053217fc11b860d08de1e242cd810508760be40c682c10592181401d868f033610ac2028770831b10c4214818d07cd1e7e22487890b361df43cec0870c151e6614c85ff046e183423787890b36041438583010f3208bc26884d70a36144c1c6832b0f3711941f684ec8f330a642ff87890b36067c2e883fd03e6119a3cbc29903961e263c486050da30f6436847898f12183c1e9879708791e263c4860b0f2e1a223c4c79704aa0f2c11b860d060a099c21e825f0f260bc41b2870b088e11fc202841d076e1194292832b09e21e223c9c3cb0f311e2e12f83b68f0b0c2c1eb46d1862610ea14cc78b046e1b4414c83d90f060c543b785e68f0718243c183f707f61df43c286028f171b442cd81f10f3d1b4614c87930da20c3430583130c0a095417c82990792097c3c582f10f3313ec3c7c51b07611e2e36883130532181412f830d05f20f2411b83650e16111c23f8405083a0edc2328527065613cc33c44a3876e14ac25082f0869f112423342998e5a179a11bc2370c161e3c21f84a3038a179a11bc4a30c120c241a584b50f16112c22487a10c060d3c11b82988f170c2421d84a3069612d42328469046e1a8a251c4a30f16182c184843a8f17128c3c5479186560eb4357c6af05c5128e25187990f22182a3ccc4b50947128c3cd860a89471e641a5879d08721e8425184688f43182421a844b08920b9c15186028947128c0f9c1f30f3f02042db44a3869610e41e4879d0bfe17440cf84a30d47108c1d144a38f3a0fb42ff80ef094609441d986a30a451e763ce860b06120d2c31584648f3b1e443cdc0870f33166c3cbc1c70bcd1e5607083808f270f4c3074791887e1e3e188878d810e166a3c5c0870f0e166a3c4c2e10c0a0bf433c434f8c12119c236844b08920d3c3014787862210ea3c2c44b08d11e0e233846d08921df630483430ef91e0622384368eff12842954511881a14423b2c76508fd1a3e347822e8ef7183417c877a8efb0d54301477b8e160e323bcc0f704551dde0ca819709011dce0c787728eeb02dc0ed47738266059a131c43b07a60f64131477184be0db41db838f0a2614aa3b7c1c5087d1db62bf82a10c550dd6274837508151dae049848e8ed307b41204767873a0e8c1b282c105e213f41384765880a0eda3b1c1ad03da08f23b0c75b07ea1526340854908b91d7e1b684708ebb0c1419a845f0a8e13d433b475b87ea0eba3acc2cf061e0e8a198c3310ea6117a3abc5df03da171a3aac40508511d4e2a384f505c51d460cf84aa81e7040c0794185830e06140a94145828a05523a7c411089e11fa079c74d0d4a03cc0fe822a8e9b06740fd82288e97068c35241038346040c117449189220cfa3a4c20d03751d1e15882b507151d1602682ac8abb19740098009002215722bbc6530aed18de22584490b4e002431b474387f61ae23a0c48d0e5518de2d38449089618da39fc0250046028a39ec24d049e10da39dc2b7056a11c22abc55708360eda39cc38506291cde326873587b21cb22bbc0090aed1cce0e282410476082c0d247318ba61cb42e7472f8c3217bc396c1c508791ae630e86b88a030024280472b83f607f4205472987621484249825f04dd13b61e683ae825f0b1c09784ec8e4f0954392c26f0e47) (ReplayFast.packedGroup 6 0x34c02480cd036211bc3e885fb075a08f439080b904451f46237844502a2033402987d10d0e0c941c047d188de11140a880d3009203340d885f10ace17ac2fb823d048207e411181c90172166439083db0d82154c3468085091a0d9a222c5690be61114244823d0f9f080c2f3444582a2033405a85e6875b0fdc236434f809e14ca108c03b0bdd05460a887d1069e0cac2fa83ad0f9e15a42f981c9088a090411d85f70912084403485fc875b0f241ec85ef04aa021c2cc81c9048206b42e783f507591f4e2cc80870be911160e484448a870fd412a83ac82a30d3c19587cb08be1f4c2a6819b09521e9436f85ef0b3200ec0a8815702820f241e785430bf11c2622787088fa71f4411e81f9069e0d342fb832b0ad217cc22f85410d36179c25b86c10bf91f063e085e68fa315a42f98535018a046c3e885e702cb080c0b281d68fa31f2c2fa81170f9f021c2cc434f869e17ea3e6c45503b91f0625b85fc869f0d1c1ad87c1069e1c823e5c357068a1c823e0c2a70f811f2622b84e78172076a1f2c3e509cd1f1e22684670f8b11341fd83f70e421f0e1a384688f830d1c3dfc3f70e411ef61fb84668f77173c3dcc3cd0ec11ede2b6845d08be0fcc19686a48f6b0f64220449d86121dba20cc3c7078210cc1d386b30832052a0e1c1c30375042624e81088f1b0f440ab46db83ce076a207c3ff07f21572194c0b901a10a3e0b083f9081e0faa134c0b9065106262a8834308c901a619a845f0a821a6c3af82fb090e0db42a384f505c6152c28982690d82062417980d9056e00941c6838b00d20a3c36d4771848a1e323b5c1ed0ee1063615a818c8dab00943b54375856a0dd229ec2b50a79151615a86d484c71d942a2407187b201c2018c03104c51b861e586e08d9f0ff436744e18bb613820cac4550329092e018824a89c7198400484e2863704cc0a6426f874202be18d838080670bf412f83cb04aa0ec428c8521090e124c17a826f012200cc057451f82c20772230c51f08c11ece12b83b089c71984009801109c51ec61e583ae8f5f08040dc47ad80ee0ab209fc201089a04fa130c03104c104fe0f2813f01c606ea3d5c3cb07711e76162838e8f33079c05b80d08a770f2c29d47978ada0d9a3c6c25304ae14e214ec42b085e0a7403b82d687cf10c41f3842e8f13114c10b84808f070b7c21b41bf805a00bc0df43ad88c2151c28e83ac8ecf03b41bf4765805a00bc0de47598b7a038e03d80e28e3f07ec20484728e170a8c21846f185460972376c20104711aa61078679882e1202319c2bf057a11fa1f3c3e107cd184634686b681c7038c04e460780320972302c08b010216a2301c1010c030ce434945c38d1a1182280c5c30a0116de12f82ff06da128a0cac44d08ae15720c8c191032a04e22bfc01300220024146873c8adb0fbc22e432f865e0da41c6456b8666117a20cc419041e12022a7c35b07f611aa29ac11b0a69150e20783a5078514d6085806287e30fc422e4517820a08ba1b7c4750a9e1a4207ac0f506de1c7c05144cd87a612ba038c30f059e09d413c8019005601c4039875907420c6c10f44c1820a1b0405184990ab112ce0e5843c895f104c27286f1078e0e9c0ca814a87770c2431942c18dee0b0422f436788be117414b832d09d10c7629384f305c503ce07985e685831a3427d418d86de0d9c352412986ca1d92079c18d0c2204a42ff831d0c2619e4305868b0b3615ac300860707760f4c21d83090c1a04142a1832d066e03cc35482c1095e0fb4218842903361014117854f0ebd12be255845d03361504217869b080a1d7a1ddc6790c161a2c2cd87a50c0a00ec0c68611025217fc18e86130ad61804303860f079e13043068105060e0eec2a1870b065a0cdc12f80f3095e1aa40518789058a145c25986ed07710eee33c860b0f4a1814345859b0982183409485ff020a183c01d856b0c02181c21d83bb033a068c3d544c18c1e19e430587a50c0a0f3c345859b007604a42ff830908761e0c0a1830304be02042db834d098203bc3b344c180760c0c04085b7069a097c184856b0c02181c1dd81a3010a1dac17782510f260bd218ec31d0cf2182c345859b0c1215b421f83090c1a1e643ce8534863b133421c84cd07a6183c1e486790c161a2c2cd87a50c0a00ec18180810b6e097c237856b0c020214246852f063a14ac2608521076e0ebc1ee818507550c763048493094209bc178825106ca0bbc175857f063a0d5c23f84110c0514d626683d30c1e0f2433c860b0d16166c3d28605007611bc09485ff0f1a067429a44cd8cf2182c345859b0f4a181401d81290bfe15ac300860708760be4184860d0f321e340fc819d03461e5c26647998cf2182c3d28605025217fc237803b0f1a06740d187ad07920f4c3078535820a15ac303879904be024c0ff8495045614d426784d10a4a146c1db879b075d1eb609485ff0cf2182c3d2860500761e340d1819d0ada15ac300860704c2139430787ab8f2e1e623d4c40b0f4f021424647a586161b2a3c6c1290bfe041433c860b077610ec185860507a21a3a1ddc3c90d1d04a633c860b031a1844304856d038a1dbc36f83090b36183409483bb0ba21ccc0f685b7067203ec3c6820d035a08fa3d1c20d0912108435fc48501d61afa094c1290ba20eee39683c9031a1d843084231890a))) (q (q (ReplayFast.packedGroup 6 0x93e012802905e907ce1a1835505ca07cc21b828d0012004c008824e814f015c05380d30096145232dc2550f1d195e07b838c8ca7022c2df427d86da02220c2c27d0e9a1a0c0c246458f1e154a08ac0a5022918ce0e3863c8c5b08a430ec4cf09af1a6c23a40a7812e02dc03f80a70ddd0226080819f045e133c26b80890d36144c1c78475091a0b143954609833e133c114808d0e8117ce1e88760891700d42464263866a117c2a0869b011a122c246849f0e560dc423a40a7814e045608a826283e711240f94149874e05222f6c3550b4f002400985a685230a3414845db8242043c03145d7839213aa2a4c549075d169e008853e8aff07a423343c5888e12020a4c149078915f6064843c8ae7071c21f456185f60bfc3234537838e10f229ac2170381140617081770461139606680d101ba01bc09644bb83d6076a25bc0110012004c00a42c7858e0e2a214c01100260024284429d86ae0a721eac41307aa10a2244c09101451166229843688af004c26d444587ee1d0a215c41700c50e96043866686bb0e941ae44038aa21a7a06cc0d901450f0e20983c287d70d2c17443c78c4207142fb43ad86560bba0dac3d1079a192a064c4e5082606d41e3405780ae032206fc05701bd02c602b80b08323015c0c843a980ae15fa1d2c0570ed50d8e02b87a286c3015c29a435d80ae1cca004c0570011004602b80108643015c19041a580ae0692009c05700250afe02b86fe843b015c10e421b80ae086a15ec0570d890aee02b84b6834f015c0d3426380ae098a15cc05709110abe02b85608407015c101406380ae018a153c0570cf50a7612c82ee8523015c38785d700121cf2147c25105dd03960f580e4803f17a400f85b4850f0e9422a828e850b0f64221427f871a0a441c742318cce172c1ab83450ab9088e28785dc82ef0d641a183550a0105a60f2846682b3097c178407b8656117a02fc13f01e5015e02f80570b4e071c2f9405780ae18b42be82af05720afc214842d07920f4c1ec819b0cb6191401d825f0606055c25d84bd090e149428d83b9076e13b41d887b3028612341ee87710a5e0bc41b983aa80bf01ec30e81590cae05a42d3831100bd05a615f82b900ae01ec30e842907b219141e9865b02b2195c12f83c900760c0c2f9849d0e4e194a0acc07b0c3a0ae402b82bf085a06b42ed842907921d8432e815900f618742f9813f0c11056615f82b900ae10a41e9865b02b219740b4866107b21914344843f0ca605d617c816e82b30afc15c805700f61874214842d035a176c0a5c3c90ec101ee02b82b9057e01ec32e8169085219841e983d90cb619142f9843f05f2056432b814b0b4e1a2c329816f84aa0db412f879305e1052e15f82b900ae10a41ec8645085a066c1e4814a82b312d41888653010e169a03dc5f308b2015c15c82bf085210b41e483d90336191403d86570eba194c34585a7029700ec082868e80f70ae415e84b50ca6021c2d3831107420e6c08c8360805700640154061833e145a02fc1250e19015e0ac83ed050e09fc0a585db0806015c1e985f30cb613b429184d901e6017c0fc82010c76187202fc44d050a018402f81d903be07ac05e807b001e05340e0405780c2015c15c82bf085e06cc39685f28297056415d828500c20afc1fe840f02de074c32d83d307821c1421983a7029610f40da81d90c1105be142840f07da05dc22e85470a3a0d8c1e984ed0cb505a6223863282b30a14030828702b205d41fe86cf02d21dcc0b78231044505be1f683d30cb613b4291816f0c3a08c60db85f282df12940cf816e8447018402b81b306c505d632e817503a70fb40af41758cb60a1c13f840302ea0f4c1b1419986a611a20bcc30f04c1057e2a484ec81bf069c0cc40c982be079c00680df0192075c05a81a681bf037c0f3815f02f206661ff817e8193003435681e702f206640e980c881bf079c00680df02be05e400987cd016a088c06f83f9002508860e48240836f07143d7417981be079c02681790bd90396226869e81630394356818b00c601cc05580b1036e027a0ccc15f03ce07640ee80e502f2003406f81988323057c00680df03ce06442f681d7009a02d40ccc1a704610646006817903221ab40cc80e5034d06660af80df03ce033c3e68357002506460bc815f01be079c118417982be003406f81e7009a011c009820304360ea43e6845501ca15841108191033205e41f5423d86da0dba118c17f07fe15ca111c1a702fd05963a687b682c70c4c130415188ce0a9c234414780721b9a09dc28306b904e61a183550e41042e044848c81bf079c05c84570d61007e2f98223023615a43e7801e8187105c11886a8803f179c11185690be614d400f811b02ca030c390845701bd030e111811f0be615a408584890a6a0eb408d801f02ca075c3b981630326030c2fc8151027210b43e287bb0bf504e614f80d081870f4c1e3842f053a09cc21d401f844615a42f98535021612241d68151003e11b42fd80c308560f4c11e40c3882a08f2020c4530d51007e11180c3016e02e42b485f30a6a042c24483ad022e046c0a883e50e420fec15185fb0276010400f853702c607642198139028e08f2020c5990082021c2fa830b05dd0eb60ae81d70172030c0bf83ff07f21c82111c5690be6088c3e0423d8f7617e2111c44502a2) (ReplayFast.packedGroup 6 0xecc198808d07e60fbc29c4031861e00c4038409b8a82153434d84d9013611d206bc19509ce1572059c2e508aa004204dc74d0456035c084407f813602cc03f42c78a4a1b8c3d5409586ee0dcc26184ad01290a7617e8158852f11bc1708291844a011205bc0b709ca1e6403f804d086a0b74172426384aa08b63a9845a8453067c3c641dd892a151427782c683af01b42dc4045808a06f603d816f8b3a02fe043861e80db11341ef404580f602fc0de85a90cc6199c0eb86670ca218c42c1816f006f04143d3849b0e56021408181a3006e133c26884d509561a6c346845f06ce0cdc1f883dd008a11c41c3806c83af194431885830d220dbc26784d106d21a6c346847308ba117c1ee82970f4e13a20e8c2af035e129a0dec0bf010e01ec2d580690b5d02fe03d80bf0b5203cc2648191810217120bdc0870b5502fe04380be8163113405884bb0172153c3de84e08163113405880570e2212ec05c8290822b0d6c1a385a6817f01ec3028595017e07ac2cd40bf80f6166c03d80bf018b022c2ca40bf889a153c2348467068e0fdc2d340b186b6100423540ab8d8a034c025853e80f701ec00b85fc813f15042a6869b09b2045423a408f86e2195a021c107045a01ac1c84017802e01ec2fb401780f6005c2f440198322079c21a82d905b60404126829d009600240b081dd016207440bd83ed003a0eb422d4017808601ec00b85670bd617c42fd81750b69005e021826305c20e2403d80a1017e023c0fc81fd03f6179c2fd80190b9e005c30884d0803315a40f3819102020ba417587cb0642058412481d70032027c06280aa820306440f3843505b20b6c12681d9053a0584004408f808601ec2b385eb0be217ec36085590aa6136434682290cc21d340d187b6802f17c42f585670b9e005c047404380f6179c19785b506da179c08084f309a211342f885eb0ace042c02181bc89e7113434181bd837a173a131c26300f617a2222c1eb089a11a423383470889127e27882e284c7098c03d849e89af11340de44c983d61134234815108ce0d1c1fb857685cb02dc28f801084c701ec2fa85b506da0bec03d82e504c60cbc2f342638bf60cd40fd85f10bd6159c349810704c50b9617285fb066a11d42a984c78d1a117a1c4c30d071201ec262c5b5093f022c2fa4389861a0e22245c0b50199096e00d825a871301ec1c485f6871718f4335438980f617d41c480690bf50e262fa83130bde0be42f381eb089a09541e8838885cb0b9407985cf064e1134287438988ce11a41f68790865f07ac3e3432783d603ca179c2550bb109fe1c3826c84fb14ec17f825f0ef908be30e822a80f7071c03d843e84470c9c16f41758dd2056e2a680f189b203c2021c4c70992067c17281fb0e56010c0ad4017833e1a0c083849f098a005c2a686b6802f129400b416f8cce05bc2a686e882df136432885830c6203c6085874d01e208ac33d822e82af0f343ad4017802e056a07fc2ff01fd04561c4822a81ff0db412f869906da097c178810106da140c24384d90a1608ac330832f01fe09fc0fd86a5080e1d7a053c24d0ae9025e12a86af076101ee31982f900f6189c310862306260c3430c816f0c3d01ee31980a70cd6071c189830d0c92198c12f83cf044619b407982f90116171c0ab85df05f2015c0f3811502ea024404b82f5002a13ec025868d00f6034a111c0f30cd60c4c32483cf04be071c17c844d02ae177c0dec1e90a1d06ee12a8792814f18cc11180a70cea0c4c186864f0eba19a20bac1bd0e3606ea0abc19f05e618ec0fc81bb037202440a0827d05e9029e0ba831305f2071c18686650cce19442c186310c8e0db412f83cf0c0616dc2e284070812055c2ee838b065603cc08a80a687170db422f86930582152c07b81070a261a94161838a82af0db40cf82f10a0613ec254868d02ae122c1b3427d8d6a054a0bac31304fa05d4034864c84fb01a433842238c66088c0e38313061a193c33480f304fa022c2e6427d8aa219cc1e7825f05f207ac18d81f904fa17940cf863b05e7133c2698487097e0bd40a980910dc509f62a881eb0636084c33983cf04be0be402b814d037a024437382f4844718cc17c822305e60c4c26b830d0ca2160c318864704fa17741fe80f3089a15fa26bc30d0b890bce17c83130ca60b8404585c9079e097c32e86ad09f5093e28785b2844718cc12780f306da11340f581c704460c6c0fc82e4849f18cc189824e85cb067c316424f81e6071c17c844d03d60c6c0fc82e50dfe093a172c1c70eca07ac22686d30636084c031806503f20b9431c865905e60db426b860885cb071c0f5844d063607e4279819f04520b94267431b83b206e40c7c18f063513ce0f586ee84470c34226822285e7113436982f90bc2071c18980570d9a0db43b2864b029a018c0de809105e61bd427d832b09e619da377c44d05f2071c38185d9079e1bba381c36d05f2015c366814d037206f40fc809105e61bfe34b85550d811bbe2ec825f0cba1b9e32d84fa821308a411581a302111ac6123865c814f079c05344e386b6138a34fc6b10d3d0bde012802905ed1b1600580b70e06018a358c1c102660762356c5c50cb616fa34fc1c103b2063c0a64683833e08ba07fc0ff0f3919ee0d1872a81e303c407e840a8cc307f43bc465d86da0bc2172c69b0d81)) (q (ReplayFast.packedGroup 6 0x1c64177403787fe10c2012c031003200942f7803d006e08f42fb4037810217ac2f88567006e17da01ec5eb06060e142f882e10ace030407885f880730404350402584c2006401880f7004a190c31485790c920db40ba803706dd009600c8025047a009400c803b0606020417080a10b0e18d432a810701820f4c0a480f30b8e161c31a8095065617cc2ef858907a2027c112803903ce02dc10a8213002a018c025806501a603bc115868f045e13440ce853d0d1a15b2012c01900760c0c04083d105c207e40fe81fb01e600941da8039020a1a3c0d1836d011e024c01b804f048e09ec299803d0e2d024e39f871d05ed023e15882b301f900e61e885f30b0e18d42c485df0b8e025438881e700ae0cac3e484b7009a0ffc00ec08f027a007401c82ad086a0b34157408f87fe01340f381d1030606040ea819b019e03bc3474039827a00741764025860602041e88107011e009401c8658811f09140478638804b00942c58036804b0db40128092820f0c0c2c386350caa030433540f7803200c42378309020e15ec07881b50ec2176404085bf069a0ba4079843505b2079c07b4107806203c400c808106120e141708107087603cc1a682e1070a0c0c23786a1086a0b640ca810b03ce015c36986cd07020e741cd82a70846109c001813d02b9042e18185f30baa158c06085e0820f0c0c2af85bb0b8203042e440ff833e1a3a049c03b06020db408283cd04be16dc203840901fa0b0c16280ff0ef61a94049833081ff1bdc196849681fb0e3c288827081ef1b4c36682af07020a9c34340f1861218ba047c7930d610096012802704f900e615b85b70ca900c60468667011a191c1e88019007618c4328858301e219941e98095006200e404740318be6177400c8031050e03ca018c46f044a01141c286510c620f4404f85f30bba03dc1d9864507da0fbc2488317063215dc018847081ef171419586310b060e1412880f701fa0c5c2bb40fd867e1e9c28240f785960ffc3a2409587a2025422f82570a9a000426c84a909721d340a240f1811a191c181808d0b061944318864708de089402283850183027c040815f07de097c060849106320bc4281869709b2155408187a70e5611d2060c3d1012a117c2a08771090e0dcc178409f87a2094c1f983b281130fd43a8403987a207ec0fe80f106660cf42a6856d0e9615ac352803901fa1a3a018c2cb0ea9006600c803101121a2c112846f00f6010c04f80f281570fec3df409f8bf611341a5867d05d20fec1fb82d90e410066018808908de089402180190c5e026e34585f8811f03c42a6855908ba15ac23983f30ada061200cc7b900620224237822500f61a2c02185cf01360ba407980190f4a17ba00cc5690ace17ac2f8846f044a01ec1c2808f075e00642da409b8ace17ac2f8832b069a117c0ad85b4811f179c0fc85690ace17ac2f88101075e16d200cc09b00310226018808d0bea11bc112850700f5010e188807a8063022401885af0c5e023c2d5808d0b5216942cf855b0b5a010c1ac85950f4a03fc2d14043811a010c2d4408f811a16a41a580430c5e16b2021c2a30b4a167c2ad82e9086a11941f684ed0a46166c26c84a501ca07a42ca85970216067c0d081710e5603041134031811208940f981cb008600c41eb85a2806300c404680f70b51010e018808d0b5216b42ad859f0b4a16ac0ba8595079a1ee42cb80f70156041c1958357068a117c2d386e50a8215342a5809f07b60fcc34d84d90a26010c047871f03b9041e360828f0c8902ae11281f90b36041c0b24031811a16a41d685a50b3e156c01885a30be6165c174843505b6166c1d7859503ce015c366853f00060a9c05543af87a203c4291854d075e1ecc2b5856d07e614e21d6c5a50b3e156c195834d08be056c2ca41f3887e022604685a906120c2c2d585a3075a16bc1b682f90b4a167c2ad859b089a03942ca80ff0b5a07cc23481e90112165a1d6c08d0b520c2418585a301ef16ac2ad859f0b4a05d42ca836d044a17cc2cb859b020e03dc0b2c1e70e221f242d3410780ae079c1ff8357009a02dc06880d30a7e02d412c87ad025903de0fc8475045e15642a9810701ee13643468164854711a423684350c6e0a8c1734389816e0d5c1a280b2805300a401383b884470fa409b838280fb01f4111437783d607a42d940ab80ae02aa04bc3cb012d03d618080f486e30bec32e41dd8e8e07721b4c3d10cb50cc618084c08157079c05542c1865a0b020aec1e702b903d604980f4816307ac058432f81ca1322059c1e70165096e22684ba82d311340b4417d87fa103a0b0c2a504b505760be84f902ba058414682a68157122c055432187c60e0a163c25f090e1bcc16342e5814200c216ec46d0892112c367408d810e023214bc0110012115a046c297011a0b74283808b01e604242da42dd852e0234170860501e61654084c35300d9023604681090b5e0b841d24109852e04241ec878682130a5c046864d0bf60c4408481c707a600cc338408d811a1af414b408d810e0232084c311038e110a04ac45f0a8e14741d8408d852e02342d185070bdd023614b810905fa02541e9843b062202320cac2b3056e0ad438b4095836a09541d9864507e60fbc39d82fd0bf217ac12f81bb05ea02541784109852e141c17e808d8b4a167c2ad83d104aa) (ReplayFast.packedGroup 6 0x199402580870b5a0064339845303be17e43b981c7016d013600c86730cca021c2d6804d0bf102fe1c2837e809b114c10b81c70635012e10b85f8808f07ac1a3835b017e119a00ec5e103ce16340258047009a007410d87c8817f0fdc21440b9835208e200dc01b054a097205ac0b902ad02a612082390242080a01ec6df039200f433485f5041a06fc2eb872d06c61c4c08780c30bb501d61e98413083100f60e486dd0bea072432383d1015218f427586650cc6097c1b68075016a02fc01e8468816b101405a81210362090405fc1e50c1502d605a80bf035208242168463047102fe35580990416070a05ac29b05ad02a61e8866701521d842ee40a98cce11bc0e481ad017e02a408b8768815307242e280b50cc60c4409286d7047e02a416a82be817f06b40e48701048208fc0f6820904160d7c355831105aa09ba05cc3f508c102d636085530d1a1ba203fc53b0d0a1ec203ac55708ed005e0f7850e800317fc0b780010b7217a40e380810b39000600084450c4900060b785e9038e167400b8001087203dc311806500ea098436c86b90172021c30f830905b20d14176826902c2099407080ca800305bc2f481c70b3a10ec1e483d307b2188c30c80870c3e00ec2b7861b0c2a0c0c12f815502861c94128825705de0cac1a6862101ea123c00081470a66060200bc16f0bd2071c2ce801708760f241e983d90c461864043803b0c3e0d5c177825106061ca200bc5e902de10e407b862300ca005c03ac6bd061606f200bc5e9002e05bc21c857100ea18642f985d280eb00dc157406588261e2200bc16f08a6189c0b880650396005c02181190a6101960b781c70b3a01943b680be80cb05bc0e3857108a605c40688435050210e407b8623016a07340e7807f00ea019406f80ca80ff05c402e8053036601fc06582ab053e10c203fc07f02e2043406e81bd0efe0bb412c8528816b05bc0e3857108a605c40688283025a085405a8581019a1dcc06e81c0825b05c421a828100ea019406980df8b4206f203ac16f087203dc31184350ae2037c03a82cd023a10c42c281bc81bf10cc031812d082a05e41e040d183ce013406881d5016a037a0b8c35106ae06f20b7c16f087e186417c863d0c4615bc30d861502e21674043861f0bd212d4310803b02aa050c12f83cf01ea05fc1db8183030b0b1c28c418384be0f3c27687b307620f74246877108161bdc27e814682ff149c295851b092612843d981470daa0bd20aac3cf0a761bac0aa417184be0be41e7830d0622187c310825503760da404b82f109be09fa0b7c63d0c460f6407bc43b01ee0c44184816e81ef03dc29b85e881ef18840bf843b0ade186c30a859d01ee02143128171066e0cb429c83ef02bd03de04080f703ae17fa0b8c59d0c320f3c37280810bfe0fd42dc85d303ce05c20c0c4dd09be121c29285c305e20ee41db836d02861e6a0b8c057062a04d42f485290096042c0b88357006e034c06880b5025905fe21d830b062605ba0b9c1db02e6077a0bec21b01f2120c07381da82ef0f343cf84ec82eb01cc02a82d307cd05c62b886b90aca11541fc817f035e0aba07dc0fb0c0105961f7845a82bb0d0c2f6413787ea098a018c5bd042e11640ed813703ce00c20adc5bd031e14d2022c551088e01120a8c0190cd2052604385b081ef021c040861f06b216e206dc3f106cd028e08280d50146036c07b40d981ba027206ac0d501b1051615b834f075504f60078137009e077a018c453006216f209ac1e70711042e1a2832882130c8c1c041078c2e023a080c70b0c0d03e6031821b0cf103de34e822a811f087404740078de2001c19040c181e607ac10b80c080fb085c03e40f188221d3c3b3848081af0f4c2be40cf87b210f205bc217037101f624183c500fa030407180eb03d216f404e800f032501f624183c50a6a030405981e9016e064c1de807c816f120c05b81c081831204234831f02a2119c1f083a8816f1ddc0a680b3801e04d421b832305bd02c609a800f0f050256073832506fd00de16681af006d01f62de807d08b1024e07180ca811f120c240837b085501961658381073d013e19286a68073114c3e487750902076416f8193026e10da018c193090100762f080570166142200cc01d00320c2c21d83d90039006600c846f0521006600c82e5003b00e400e8019006203ca01ec449089611b41fd8576806300c4170832f009e00c401e82e1065e03e4226806508ce11a41fb808102ed019601d822b09a6020425f822906ed00f62268309069619f41f582db05b20fec1fb828d0012004c05340398032007407981f9007202c4226808106ee093a01cc44d007217bc1e8803b01fe020408285b50bee07ac0cc403982d602340fc80a10072191c01e804f810216fa01cc0a103f205ac018803d00720f4401d80f901fd00f6226835903d6096c23581d901c60f943b981c0807300c42268309069619f421d83c9007603fc07786a28063023423782250102011408485c4804b0c0c1808648803b00943268019006200e407985fb0cda0db4082822f0076020408283d103f2172c2c782e10d1e067c2f1805703ce1c443e4823101ae05f4026801c80730c2400c803b0142089404085cb069a00f407983bb069a163c01c81e7042a084c1538063008e034a01ec3d10bc6067c3c684bd0a36)))) (q (q (ReplayFast.packedGroup 6 0x5fc10f41cf81ae1192093c4110e9e05e40934119823200820a9c1530dd614ea0e1c18d02b1049e08b842c8227044c093802080cb073c0e1402b82fe09d413c80650055070e2fa81d1007a07e40ea80a70132070a0eac1d1007a07e411f876f014a070a03bc1ed00ed074630285c500ae182a0e7c1c50be907360ad8712837f114405f406384be05da001c1e1000608e40938062837b03841304193829a064c390412f819210ea038c071025d06e60388538836f01c43cb41b580e21dc20d8c07106cd06be03884c2835701c420541a980e207fa098c13100b5069e0438596834b06040938024807300e405c413b840e04ea095c385025500961d0802483430e7c012419b873a00920ccc39b004906561d180248247048c0124127824e0092086c10d0049044608880248227044c0124193868200920c7c399004904960928024830b0e5c012418385aa00920c0c2d1004905fe167802482f70e54012417986f600920bac379004905c61658024829b0d24012411f86a2009208ec34d0049046608e802481fb0d4c01240fb8726009206bc34b00490346188802481930c2401240c1823e0092020c11900820532038c071001a01c406885a501ae186c04386510032197c06081cb012a032206bc0d701810386187802481a30384060c0dd00e301c407080d10c860f3c03880c10a4e1a2428d87150ca1034607d80718b4a01c401280d10c36021c082865101fa1e9432140fd856a0acc1588307079e00ec07e40d180e200942d282b3056205c4321830701a105c62d283d902e2021c32841718882035e0e285f080e3169401680710c860c0c06b40c1879e030207dc313087e03860e385f081af0acc15880d180760f3c13884dd0a4a0302066c5dd0f4a1762060c2b3056e0eda04ac0cd04c101ae1c8838d00d6063203dc0c901a1011e0f080fa804b011c01280cd04c2003421e85f7078e035c06040258bee011c04a868b0b5601ec306802502e101ee324803b0cde0064310815500f6183204ac7a5008d01ee0a081b70bed009610b8453004a1b6c04a8482808f05e40ba85c7004a011c03d860d03ce114c2fb801d038e085c07040478b8e00940b581ad0eae011a0bcc17b0cc505d604586628277010409d80b8808b016c0dc4025804a17dc02285df038e1a2c36e86630c920fd417e80dd030a1ec2012c5df0bee16ac012817502f205fc3d280870cc505fe2d58649008a00ec39682610c4200640cf866f0f1a035c0bec4bd02af146c0ab4179808a00341ec843902ae061432441758bee011421d800d07b2055c3248523007612a43c6819f0ede1882012c2f908760f64012413b829a046208dc0590901039619d854281830064337408d8236120a022c0e50cc604ec3368225008a023433780c10bed03c618980f08183022c06085c682770394331866d0c4204ec07286210bee0f1c3b780cf062904ee025832b0392013432482fd012e0e2a025c04b01e5039633680f3027616ac07281718102171a09dc68b0bed03ee00180a9021e04ea04dc36d01f5000e001809a80ef000c03b40578006015a054c003015103e600180f882df000c0e841618006176a0adc00306c5053600183608277000c0d2413580060afa096c00304390486001821a8237000c15e411980060aea08bc003034d029e00182b88147000c15740638006080a010c00300c500560438515022e000c0438515002a0cac0534015810e145408d8309002a0c2c26d81190996008412184c70076134425881030a2e028c0ce87a88237000c0438515049a092417541198006021c28a824d04920be4175411780060a240408501014d042e20b820f0909041e1da822280cb0ed40ba401d80ca007207bc3b502b501d603a801c81eb0f0c00e4007876a001a06bc0d7003903c61eb801c81c30ed418d40df876a1a7a06ec63d0039036e1da81b481a70f5400e40c981920072068c4af003903363c2801c8197133400e40c78c5e0072061c7070039023e1d3801c80b70ed40a6405988260072028c3bf003900be1da8382805b0ed4125400d87a60072005c207011d000e2b4805b00b20144017800d000600b400586fb0a6a164c0e08201003214a2047c453090100762fc808f003a141c33540b988a6120424180b90326076205cc00f009e076a047c5ad010e199400e866b010217241a68309096a18ac2c680b90c46072c00c8673011e047408340b98b5a021c332801d0cd612742fc409b848208ec0d5820280ef07141ae404b889a0794234401d803a183a023c117044100762c6801d0c46011c025805783c6015c08d8361040602e202bc23b048206c4101404d83921b72023c01d0c46172402381e503c219c42f083f5067201340da86e4809b013404086dd0b59013600e8623009707142fc40478b920134023801d0c46163415c8205035208ec2ed804a809b172400e8623008e1bb42fc4047808e012e04085ac808f00740e48622803b011c332801d0b92020404d85ac808f007404585c8803b183c023809b070a0064339804701ca19c411286590c72162c2d6801d0bc20184268868d0f4e036a00ec4530b1a05ac02b81e7026a0074284810b009603c4214404b83ce114c1ab83ff04b2034c156807702f9011e33280870b5a1b44325804700da1d743384047809a079c0638385003219cc22980470276) (q (ReplayFast.packedGroup 6 0xf3403a819500de04340b283fb007d01d6384804b0906047c0178436807f019c05c402f827a00ba002c17502f2017420b802103061014022804b079a0ea421d8421083a01bc0bd814d055201e416f8005007d01be0ca806f055a09441d885190a4a1e2a02ec4170042060c007800b008a072c2d18297010e191c064814d032a0ba408682db017a027407b80f28097114c0794045801e071c06880450096114c2f3404b8e121204241841702ea05e408880210306012a022c0d1001e071c02e844f08a211ec02280750331017606880c7001e071c02e85e70242048c0c18195065602d42fd80d701fa131202ec0d1011a017403f80cc811b05d423f84170222009403fc183024203ca02ec00f038e017403ac1710e410176068800f038e012c088821901e5012e0ca80458e42064c08f84c4801f003c21f404184be14ec0a9807f02aa149c29581a3033a0fcc1f780350a3612841d8848d04d60dd4178400f828a034406e87d301ea03ca005c00b088e0104112846f008a004c39b800e808b002c228844f0082089400b82970bde1cbc0b881c5041a1dbc0ad818f00b9005e07086ca801f11bc00985fa8017003c0d2800b046a04ec079400b8016012c007c00f0d5201d439a822508de004c2fd8017008a04ec2f3407587b203840c0808d02fd01160f280f2801f010403a85ef041a0114007407580821aa408982070bdd002e00580f280bb042c23d8185047d012e210843c8083099c13083d100ea010402586df00ca00ce3d0852109261464243825504be00cc17e829d01a209b41c380968097012c0208599001e081c0a280c1018a0192025c041044a11bc050808700ca051400780130bf6012c02bc0810b6901060e481c50b3202042da80410bcd01160e4804503b2017420b81ac808b072408a401585160052009c0010286071402b8013001e105c39681610399003e39a820d038a09840098075082e003c3a480d90405003e007804480af071402b86dd0f6a16c40a3c08700c9015e0e280dd0c9e071402b85b10d1201942b08335012d015e0e280810b9a015c30941438bfa00040a380650dbe1e942cc85ef060e050a0a3c335010e166402681c901ba17bc18280968287159c2f580010dbe1e9404a85990bde036c108825f02aa1c940a18253028e101400585e6828f097c1db81770a560fbc24984a1028e070a00ac44f0231004e10686bf03dd00460098011001200520f0c4510d29005600a853e82530954094849e82d703841424127828a10fc0688150819b049c06640038006033203bc0770199011e02380cc827705ac09d417382e6033205cc16b0171005e00b80cc83af135c066403982d600e20b7c16f019906fe3b180cc822f045c06640a3814603320d9c16b0365059e0b58166832f0fe4066416587fe03320aec3fd019904fe0f380cc80cf05ac0fb402984be0bec19a825507960b8c27884f709ea121c292840d0d02151c14e806704da1b840b28293005104ce22587c2822b058411f40638b32018c08a81c50c810456031859d003216c400e859a80c7018c2ce81c5027e166a031c0190aa216c42cd8789080a104408a87a502ba168c23283ed00c5045600c855100fa16c207ac0b70f1207cc0cb813300b503c636487bd0229032e1aa86ba811b11440ba808c80b303d40658059019e1b2c21980f1090209cc2178233039506be00c8625035e02042e541af835e06ee02b80f2835f07142fd40ef81de08fc0fc86c08253097c243852502520a720d6c485037e12020d2c1ad019905f60be8228834309541e8825f0375062e0f080cc821f043c07580ac81531094054412787f2049a01bc0370199061e20b842f03161202046c1a5011904de1828335026d0516064843e805300a43d583b7030e15141d581450a5a0dac0d74119882206843a7410d821a04620d3c1a7009700041ac804a834f019430f41818226066c0ca81790301068624080ed017d05661b281588217042c08981a081bf085c06f40cd83fa021c2ee87a50bb2033404a800d0bca006439840cd819a07f4180803b07a2069c2f1825f0e4a094c12b85d50ac6075a0d3c1fd03e2174c00c80a1034e177404085b303ea100a04ac0dd001a025403d41f1841207c40fe80870bba1b1c1ac82dc841307f404085b2840f0714101c71302b610f2066c1fd0142069c2ee80c908760f24066800d0076097c18180810e4a16cc0ffc251023a0bba0fec5cf03fe080c0fe85dd0b2e071c21e800d038e15cc18985d9087a0f2417c825f040e17942a882f3037706ec14e836508fe101414c83b7070e0c72103c5d904be06ec1b841ff8b2e03440ff420383fa17742f1859704060be40688313066a17642e78537012e0032102c1c901b9080e2cb81ff8ae6173a0fec5970d16173a0fdc34305b20ba20fac1f506ee17420fac5cf01161774040868b0b2d07ce3ac816c83df083435981bf090907b61e58760831f063c11f409b8602026a098c777026107a60c383aa83c70a54149826c8223048c088802083bb05ac0fa4181830200820ecc125047d074606486750aa2035c0e8843b084611920d8c54907de146c34683b1046e06c20ebc3d10a920fbc12f81d5858206e20e8c0c901ae0ba40ca819905b21e52036c06d0aa21194233835903e2189c0a880430ae617f2036c3f70c2601b41a384e282ff) (ReplayFast.packedGroup 6 0xc0a285a88007003c004800107a2000c007800d000e0044004800101ca06ec2ca4011801a003c06e8009000200440f6818b01e50046008800900020374007800d002600540f681a5079608e40fc80810abe16ec36081b10aa500560048001010e0052009c0090002004c0a28065000a001c0a440138012004c006400f801a0024007816b0026003c0048001050a0c2c032816b00d20032007c0050c9e003400780070b460024000809b037616fa00ac14500c9003e00885bf000e168c0048001001e032404180648007069400180f2801f0024000876f0bdd0036003800d00c616ba006c00d00120004003800e802300240dd8000801f021c0d781a70102017c2da400d800e00142d8867500da02042e64009800e001400c81510b621ed4327800f060e002401d800d003218fc2c881b70a9a136424c85170d22040c06a819d0355003e0028126801b001400c8675000a0064036800b8b9a001c04085b08013001400c80070b6218fc2c887a6800f001c06886d10012072422183c9001a002c0ec81f9007a004400380d10012072409284430016076400780050306009405781948023072409a80330bdd003e07480ac801704940538427021e0092004c6d1000a000400c85fd0c9e002c0e3800f079200cc0064007800a001c0068009000200642fe800f838e010c2214009840a001e0798007003200040e4800902d20794054843c8013001c00c8001001203cc0e48047009a003c10081c90d860264053823f014a1dba007c5ef026e17ea003c0050da2002c003864e801700140048001003217f4345866880131b7c0324007879e17f40e38032800b005c22380110016001400781a1002e001c00484470cfe004400582e101e617bc0e38789016e105c059805a802300240088014802f001c13080150016001417d80f308a6002406d8017066a04a40af85ef0ec2022c1f681c7016e16fc098816e802f0bec0d0864c802b0374006807a801f002c17080070ac20012005c009001e1a2c00385ef001e002418680c7002a14ec293851b08760f24345800b0002054c0aa83b1033e008c079824503ae01042fd4015800a005417f8009061a031c345801700360fb41f785fb02721aea00dc25f0f6205dc28c85e7080a121c229815908fd005e004868b061a031c2f5825f000a0bfc21d83c908de0074013825f091a005c29787b10a32149400d401d84ae00d43924017804e097c17f848d002e14bc37b84ff0836006e0f483b6802f06e40da872303c5003e079800f0be900460b180c6801f114c0038647001200140e3801d042e05b405b8483012205041b2827c8013001c002800b0002003c00880490072002400b85a90b0618c4082830700760f3c07f80810b8a03cc229813f0bea06c406f84b10911005e04380110b52167c0048005001e00e40038029009100260028011000e0022008c0f3001e001c002800b0002114c00882170f1200743848483080a0d9400b801b004200bc22c81e105b602fc02780eb01ed008610b8453027e00fa00dc01b0c9a0c1c01b401b80c2055c2684017802200740078007000a168c2d78789080a0f3c2cf855b0362149c02e40118b3202540058005001e001c2fd81cb087e0be42f7809f02be0fbc042825f0bd6159c0ea400f80c603cc00d8017001e0b641458447012a015c10b8459005e120a007c00b000203cc00d80170042003c1fd80108043111c08c80048037111c0f5832f010e03c200bc017032216a200bc08700c5003e237818901960042004c739018d001e00580010da2001400382c905a60f6400a801108a2002409684b280131c2424084830022105c1be8020800f03cc00387a508a6048407c811b090603ac073800901ee1f4a004c453000e048408d802d07b2061c00487a500160c4c0d98279020209d2004c00707b21e940058001001e065c0b280f308a6048407c811b09060df40088009005a0c4c3788274801f033c1ec8431022e001c00586d1039604b4079845302e6028c24180bb009d001e1ec87a5000a002c00086cb062600540078031002e0fec0088007018600b413b801b00f204ac1938132800f002c00080050d9600541898031002e0fec00883d900a6011421e84470f4a003c02a841f08fe0c94191800700f61e04047805102ce01642de80f2800f00b413b80070f01005e1ec80530062011421e800f000a1b2c00a83130f4a002c00080d30d7600b413b82a1002d011608b815d086100c63d286cb0626014c1ec80390062045c06181d3086100c600287a50d960c4c01c800f05f20f641fa80450062094413b80f30fa600b400e404580160004044800480730e942d740178022114400581cb002e119c03e86bb068e0772018c5af0b520cd4116400f8d960f6403980c3001e10ba00bc0f308a2085c01c848300ce0c941918030801f0c4c0298005001e11e405f847d064a0c8c0798459020e077a007c3d9001610f40e580f308a61be2002c0170016003c02281cb0096001410b80f280bb0f3c3c5404b801e003406381bd00f501262d180870c8d00de1e7825f09450016079800b00020114384800f0096120c0ba80110902105c0bc8021039600fc00284390192061407d803700fa019c0248093038202c402d403f83b6038c06f40058e12002c0258481090600140ba817900ba105c0108183080a))) (q (q (ReplayFast.packedGroup 3 0xc0c12f80810e4a07fc2e64009800e00140078009000200640e881508013004c00a83d9005a002200ac003038a004c00785fb0bde000c0e2800d079e00ec181825f010e1c9403282510192035c0fd82e7015610d40e7401380220194043800c801f003c0068011000a001c0a881470001004606480c6801f00340018007000a003c0e28001003205443d2864f007605f2007c14b000e000c0e5800d010e04bc0324009800e0014004400d800a001c2d880190002000c0e28598801303840154003801e001c008800305fe004c1b6800d0012000406e83cf0b321d840d280770b2a1ba430085410d3603ba001c011000e) (ReplayFast.packedGroup 2 0xcb40c68071071d003e28b84d1001b1a343d381b6800700340038003038a02042cc400d8006071411285e70dfa007a004c00d001e051c001800f038a0034004811d00ad0026004800d0192000c00781c5000a0ba402b80c1033606fc0768108801f00340038005000200640a880c900221e941e6864f0076)) (q (ReplayFast.packedGroup 1 0x4002801900da001c00080190cea16c4082863f0b220c04007819d001a1344258850d03461a4400880d503510046180803b029e15241f983ef00d6) (ReplayFast.packedGroup 0 0x280030002006400580090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723948 : (runProg 5 (evenMask 217) (s1723948,get4 s1723948 0) p1723948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h28 h30 h43 h50 h56 h58 h64 h84 h90 h107 h120 h122 h123 h124 h128 h154
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u50 (R u26 (R u20 Z879 20) 26) 50)
  have u25 := (R (R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58) u154 154)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u9 := (R u25 (R u10 (R u1 Z395 1) 10) 25)
  have u74 := (R u10 Z440 10)
  have u89 := (R u25 Z1235 25)
  have u27 := (R u57 (R u26 (R u25 Z1239 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1242 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1244 25) 26) 57)
  have good : Claims4 f s1723948 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),Z1580,Z2799,(R Z4051 u29 29)⟩,⟨(R u26 (R u10 Z452 10) 26),(R u101 Z1891 101),(R (R Z3259 u123 123) u128 128),(R u26 (R u10 Z452 10) 26)⟩,⟨Z774,(R u43 Z2230 43),Z3722,Z774⟩,⟨Z1127,(R Z2433 u107 107),Z3920,Z1127⟩⟩,⟨⟨Z88,Z1604,(R u120 Z2892 120),Z4072⟩,⟨Z546,(R u101 Z1936 101),Z3385,Z546⟩,⟨Z801,(R u101 Z2311 101),Z3782,Z801⟩,⟨(R u20 Z1194 20),(R Z2486 u128 128),Z3947,(R u20 Z1194 20)⟩⟩,⟨⟨(R Z192 u84 84),(R Z1658 u128 128),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4102⟩,⟨(R u10 Z663 10),Z2011,Z3514,(R u10 Z663 10)⟩,⟨Z917,Z2356,Z3873,Z917⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z2641 u123 123),Z3969,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1813 u107 107),(R (R (R Z3183 u30 30) u58 58) u61 61),Z4131⟩,⟨(R u71 Z740 71),Z2117,Z3656,(R u71 Z740 71)⟩,⟨Z1058,Z2380,Z3898,Z1058⟩,⟨Z1528,(R u101 Z2729 101),Z4012,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1584,Z2824,(R Z4055 u29 29)⟩,⟨(R u26 (R u10 Z457 10) 26),(R u101 Z1899 101),Z3318,(R u26 (R u10 Z457 10) 26)⟩,⟨Z780,(R u124 Z2261 124),Z3756,Z780⟩,⟨(R u7 Z1149 7),Z2442,Z3926,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u120 Z2906 120) u128 128),Z4079⟩,⟨(R Z593 u74 74),(R u101 Z1940 101),Z3395,(R Z593 u74 74)⟩,⟨Z806,Z2325,Z3789,Z806⟩,⟨(R u120 Z1217 120),(R u121 Z2532 121),Z3951,(R u120 Z1217 120)⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1692 65) 101),(R u121 Z3136 121),Z4107⟩,⟨(R Z699 u74 74),(R u120 Z2049 120),Z3528,(R Z699 u74 74)⟩,⟨Z958,Z2366,Z3877,Z958⟩,⟨(R u124 Z1439 124),Z2647,Z3975,(R u124 Z1439 124)⟩⟩,⟨⟨(R u7 Z343 7),Z1819,(R (R Z3207 u122 122) u128 128),Z4139⟩,⟨(R u71 Z748 71),(R (R Z2166 u74 74) u122 122),Z3665,(R u71 Z748 71)⟩,⟨(R Z1073 u69 69),Z2385,(R Z3906 u27 27),(R Z1073 u69 69)⟩,⟨Z1535,(R u101 Z2745 101),(R Z4035 u27 27),Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1589,(R u120 Z2834 120),(R Z4063 u29 29)⟩,⟨Z493,(R u37 Z1907 37),Z3324,Z493⟩,⟨Z791,(R u124 Z2268 124),Z3761,Z791⟩,⟨(R u71 Z1169 71),(R Z2461 u64 64),Z3937,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1635,(R (R u120 Z2911 120) u128 128),Z4085⟩,⟨(R Z598 u74 74),(R u37 (R u7 Z1962 7) 37),Z3433,(R Z598 u74 74)⟩,⟨(R u65 Z840 65),Z2335,Z3823,(R u65 Z840 65)⟩,⟨(R u120 Z1228 120),(R (R u50 (R (R Z2565 u18 18) u49 49) 50) u58 58),Z3959,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z319 71),Z1712,(R u121 Z3143 121),Z4114⟩,⟨(R Z703 u74 74),Z2055,Z3615,(R Z703 u74 74)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),Z2370,Z3881,(R (R u20 (R Z991 u18 18) 20) u28 28)⟩,⟨Z1487,(R u50 (R u20 Z2663 20) 50),(R Z4001 u29 29),Z1487⟩⟩,⟨⟨(R u71 Z365 71),Z1843,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4160⟩,⟨Z761,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3707,Z761⟩,⟨(R (R Z1102 u18 18) u30 30),Z2392,Z3910,(R (R Z1102 u18 18) u30 30)⟩,⟨Z1542,Z2762,(R Z4039 u27 27),Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1594,Z2850,Z4067⟩,⟨Z525,(R u101 Z1932 101),Z3339,Z525⟩,⟨Z797,(R u37 Z2278 37),Z3775,Z797⟩,⟨(R u71 Z1175 71),Z2474,(R Z3943 u27 27),(R u71 Z1175 71)⟩⟩,⟨⟨(R u20 Z160 20),(R Z1654 u128 128),(R u124 Z3098 124),Z4093⟩,⟨Z635,(R u101 (R u71 Z1988 71) 101),Z3505,Z635⟩,⟨(R Z859 u89 89),Z2345,Z3854,(R Z859 u89 89)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R Z2618 u49 49) u59 59),Z3965,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z1756,Z3158,Z4122⟩,⟨(R u7 Z722 7),(R u121 Z2096 121),Z3619,(R u7 Z722 7)⟩,⟨Z1023,Z2374,Z3886,Z1023⟩,⟨(R Z1495 u89 89),(R u124 (R u120 Z2690 120) 124),Z4005,(R Z1495 u89 89)⟩⟩,⟨⟨Z386,Z1869,Z3251,Z386⟩,⟨Z770,Z2223,Z3716,Z770⟩,⟨Z1121,Z2411,Z3915,Z1121⟩,⟨Z1553,(R u120 Z2783 120),(R Z4045 u27 27),Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1581,(R Z2804 u114 114),(R Z4052 u29 29)⟩,⟨(R u10 Z453 10),(R u101 Z1892 101),(R (R Z3260 u123 123) u128 128),(R u10 Z453 10)⟩,⟨Z775,(R u43 Z2232 43),Z3724,Z775⟩,⟨Z1128,(R Z2434 u107 107),Z3921,Z1128⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1605,(R u120 Z2897 120),Z4074⟩,⟨(R Z571 u28 28),(R u101 Z1937 101),Z3386,(R Z571 u28 28)⟩,⟨Z802,(R u101 Z2313 101),Z3783,Z802⟩,⟨(R u20 Z1199 20),(R Z2487 u128 128),Z3948,(R u20 Z1199 20)⟩⟩,⟨⟨Z261,Z1659,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4103⟩,⟨Z680,Z2022,Z3515,Z680⟩,⟨(R u20 Z924 20),Z2361,Z3874,(R u20 Z924 20)⟩,⟨Z1426,(R Z2642 u123 123),Z3970,Z1426⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1814,Z3204,Z4133⟩,⟨(R u71 Z742 71),(R (R Z2138 u41 41) u58 58),Z3658,(R u71 Z742 71)⟩,⟨Z1060,Z2381,Z3901,Z1060⟩,⟨Z1529,(R u101 Z2732 101),Z4015,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1585,(R Z2829 u56 56),(R Z4056 u29 29)⟩,⟨(R u26 (R u10 Z459 10) 26),(R u101 Z1901 101),Z3319,(R u26 (R u10 Z459 10) 26)⟩,⟨Z787,(R u124 Z2263 124),Z3758,Z787⟩,⟨(R u71 Z1163 71),(R Z2456 u64 64),Z3929,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u120 Z2907 120) u128 128),Z4080⟩,⟨(R Z594 u74 74),(R u101 Z1941 101),Z3412,(R Z594 u74 74)⟩,⟨Z807,Z2329,Z3791,Z807⟩,⟨Z1222,(R Z2537 u114 114),Z3953,Z1222⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1698 65) 101),(R u121 Z3137 121),Z4109⟩,⟨(R Z700 u74 74),(R u120 Z2051 120),Z3534,(R Z700 u74 74)⟩,⟨(R Z964 u84 84),Z2367,Z3878,(R Z964 u84 84)⟩,⟨(R (R Z1441 u84 84) u90 90),(R u50 Z2650 50),Z3978,(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R u7 Z344 7),Z1833,(R Z3209 u122 122),Z4148⟩,⟨(R u71 Z749 71),(R (R Z2167 u74 74) u122 122),Z3666,(R u71 Z749 71)⟩,⟨Z1076,Z2386,(R Z3907 u29 29),Z1076⟩,⟨Z1536,Z2748,(R Z4036 u27 27),Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1590,(R u120 Z2837 120),(R Z4064 u29 29)⟩,⟨(R u43 Z500 43),(R u37 Z1908 37),Z3325,(R u43 Z500 43)⟩,⟨Z794,(R u124 Z2269 124),Z3762,Z794⟩,⟨(R u71 Z1171 71),Z2462,Z3938,(R u71 Z1171 71)⟩⟩,⟨⟨Z141,Z1637,(R u121 Z2939 121),Z4086⟩,⟨Z626,(R u37 (R u7 Z1971 7) 37),Z3434,Z626⟩,⟨(R u65 Z849 65),Z2339,Z3824,(R u65 Z849 65)⟩,⟨(R Z1229 u84 84),(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3961,(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),(R u50 Z1724 50),(R u121 Z3144 121),Z4115⟩,⟨(R Z704 u74 74),(R u120 Z2056 120),Z3616,(R Z704 u74 74)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z2371,Z3882,(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1489,(R u124 (R u120 Z2678 120) 124),Z4002,Z1489⟩⟩,⟨⟨(R u71 Z366 71),Z1849,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4161⟩,⟨Z764,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3708,Z764⟩,⟨Z1104,(R u43 Z2394 43),Z3912,Z1104⟩,⟨Z1546,(R u50 Z2770 50),(R Z4040 u27 27),Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1595,Z2858,Z4068⟩,⟨Z531,(R u101 Z1933 101),Z3375,Z531⟩,⟨Z798,(R u101 Z2304 101),Z3776,Z798⟩,⟨Z1182,(R Z2482 u128 128),(R Z3944 u29 29),Z1182⟩⟩,⟨⟨(R u20 Z161 20),(R Z1655 u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4094⟩,⟨Z637,(R u101 (R u71 Z1997 71) 101),Z3508,Z637⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z2348,Z3861,(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2627,Z3966,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1761 u114 114),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4123⟩,⟨(R u7 Z723 7),(R u121 Z2100 121),Z3620,(R u7 Z723 7)⟩,⟨(R (R (R Z1049 u5 5) u17 17) u29 29),Z2375,Z3895,(R (R (R Z1049 u5 5) u17 17) u29 29)⟩,⟨(R Z1496 u89 89),Z2700,Z4007,(R Z1496 u89 89)⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z1883 37),Z3253,(R u65 Z424 65)⟩,⟨Z771,(R u43 Z2224 43),Z3718,Z771⟩,⟨Z1123,Z2418,Z3916,Z1123⟩,⟨Z1562,(R u120 Z2793 120),(R Z4048 u27 27),Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1582,Z2806,(R Z4053 u29 29)⟩,⟨(R u26 (R u10 Z454 10) 26),(R u101 Z1895 101),(R (R Z3262 u123 123) u128 128),(R u26 (R u10 Z454 10) 26)⟩,⟨Z777,Z2234,Z3745,Z777⟩,⟨(R u7 Z1139 7),Z2435,Z3922,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1606,(R u120 Z2898 120),Z4077⟩,⟨Z579,(R u101 Z1938 101),Z3388,Z579⟩,⟨Z803,(R u101 Z2317 101),Z3784,Z803⟩,⟨Z1210,(R u121 Z2525 121),Z3949,Z1210⟩⟩,⟨⟨(R Z272 u5 5),(R u37 (R u1 Z1666 1) 37),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4104⟩,⟨Z682,Z2029,Z3519,Z682⟩,⟨(R (R Z943 u17 17) u27 27),Z2362,Z3875,(R (R Z943 u17 17) u27 27)⟩,⟨(R u124 Z1427 124),(R Z2644 u123 123),Z3971,(R u124 Z1427 124)⟩⟩,⟨⟨Z334,(R Z1817 u107 107),(R (R Z3205 u122 122) u128 128),Z4135⟩,⟨(R u71 Z745 71),Z2144,Z3661,(R u71 Z745 71)⟩,⟨Z1064,Z2382,Z3902,Z1064⟩,⟨Z1530,(R u101 Z2736 101),Z4016,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1586,(R Z2830 u56 56),(R Z4058 u29 29)⟩,⟨(R u26 (R u10 Z460 10) 26),(R u101 (R Z1904 u69 69) 101),Z3321,(R u26 (R u10 Z460 10) 26)⟩,⟨Z788,(R u124 Z2265 124),Z3759,Z788⟩,⟨(R u71 Z1165 71),(R Z2458 u64 64),Z3930,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1631 u28 28) u64 64),(R (R u120 Z2909 120) u128 128),Z4082⟩,⟨(R Z595 u74 74),Z1957,Z3424,(R Z595 u74 74)⟩,⟨Z809,Z2332,Z3820,Z809⟩,⟨(R u120 Z1223 120),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3955,(R u120 Z1223 120)⟩⟩,⟨⟨Z293,(R u101 (R u65 Z1703 65) 101),(R u121 Z3138 121),Z4112⟩,⟨(R Z701 u74 74),(R u120 Z2053 120),Z3610,(R Z701 u74 74)⟩,⟨(R Z966 u84 84),Z2368,Z3879,(R Z966 u84 84)⟩,⟨Z1477,(R u50 (R u20 Z2651 20) 50),Z3979,Z1477⟩⟩,⟨⟨Z360,Z1839,(R (R Z3210 u122 122) u128 128),Z4151⟩,⟨(R u71 Z751 71),(R (R Z2168 u74 74) u122 122),Z3689,(R u71 Z751 71)⟩,⟨(R (R Z1097 u18 18) u30 30),(R u43 Z2388 43),(R Z3908 u29 29),(R (R Z1097 u18 18) u30 30)⟩,⟨Z1540,Z2753,(R Z4037 u27 27),Z1540⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1591,(R u120 Z2839 120),Z4065⟩,⟨(R (R Z514 u9 9) u27 27),(R u37 Z1911 37),Z3328,(R (R Z514 u9 9) u27 27)⟩,⟨Z795,(R Z2271 u107 107),Z3763,Z795⟩,⟨(R u71 Z1172 71),Z2465,Z3939,(R u71 Z1172 71)⟩⟩,⟨⟨(R u20 Z157 20),Z1643,(R u121 Z2940 121),Z4089⟩,⟨Z628,(R u37 (R u7 Z1973 7) 37),Z3439,Z628⟩,⟨(R u65 Z853 65),Z2341,Z3825,(R u65 Z853 65)⟩,⟨Z1372,Z2594,(R Z3963 u27 27),Z1372⟩⟩,⟨⟨(R u71 Z321 71),(R u50 Z1726 50),(R u121 Z3149 121),Z4118⟩,⟨(R u7 Z713 7),(R u120 Z2057 120),Z3617,(R u7 Z713 7)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z2372,Z3883,(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z1493,(R u120 Z2679 120),Z4003,Z1493⟩⟩,⟨⟨(R u71 Z368 71),Z1865,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4167⟩,⟨Z765,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3710,Z765⟩,⟨Z1106,(R u43 Z2395 43),Z3913,Z1106⟩,⟨(R Z1547 u90 90),(R u50 Z2771 50),(R Z4041 u27 27),(R Z1547 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1597,(R u120 Z2886 120),Z4069⟩,⟨(R Z541 u107 107),(R u101 Z1934 101),Z3382,(R Z541 u107 107)⟩,⟨Z799,(R u101 Z2307 101),Z3778,Z799⟩,⟨(R u20 Z1187 20),(R Z2484 u128 128),Z3945,(R u20 Z1187 20)⟩⟩,⟨⟨(R Z188 u84 84),(R Z1656 u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4100⟩,⟨(R Z647 u69 69),(R u101 (R u71 Z1999 71) 101),Z3509,(R Z647 u69 69)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2349,Z3866,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2633,Z3967,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1763 u114 114),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z4129⟩,⟨(R u71 Z736 71),(R u121 Z2109 121),Z3652,(R u71 Z736 71)⟩,⟨Z1051,Z2376,Z3896,Z1051⟩,⟨(R Z1498 u89 89),(R u37 Z2703 37),Z4008,(R Z1498 u89 89)⟩⟩,⟨⟨(R u65 Z431 65),(R u37 (R Z1888 u5 5) 37),Z3257,(R u65 Z431 65)⟩,⟨Z772,(R u43 Z2225 43),Z3719,Z772⟩,⟨Z1124,Z2424,Z3918,Z1124⟩,⟨Z1563,(R u120 Z2794 120),(R Z4049 u27 27),Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1583,Z2817,(R Z4054 u29 29)⟩,⟨(R u26 (R u10 Z456 10) 26),(R u101 Z1896 101),Z3317,(R u26 (R u10 Z456 10) 26)⟩,⟨Z778,Z2241,Z3746,Z778⟩,⟨(R u7 Z1148 7),Z2437,Z3925,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1627 u28 28) u30 30),(R u120 Z2904 120),Z4078⟩,⟨Z591,(R u101 Z1939 101),Z3390,Z591⟩,⟨Z804,(R u101 Z2320 101),Z3786,Z804⟩,⟨(R u120 Z1212 120),(R u121 Z2529 121),Z3950,(R u120 Z1212 120)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),Z4105⟩,⟨Z688,(R Z2034 u56 56),Z3521,Z688⟩,⟨Z956,Z2365,Z3876,Z956⟩,⟨(R u124 Z1430 124),(R Z2645 u123 123),Z3973,(R u124 Z1430 124)⟩⟩,⟨⟨(R u7 Z341 7),Z1818,(R (R Z3206 u122 122) u128 128),Z4138⟩,⟨(R u71 Z746 71),(R Z2164 u122 122),Z3663,(R u71 Z746 71)⟩,⟨(R Z1072 u69 69),(R u43 Z2383 43),(R Z3905 u27 27),(R Z1072 u69 69)⟩,⟨Z1534,(R u101 Z2742 101),(R (R Z4034 u27 27) u29 29),Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1588,(R u120 Z2833 120),(R Z4060 u29 29)⟩,⟨(R u10 (R Z462 u9 9) 10),(R u37 Z1906 37),Z3322,(R u10 (R Z462 u9 9) 10)⟩,⟨Z790,(R u124 Z2266 124),Z3760,Z790⟩,⟨(R u71 Z1167 71),(R Z2460 u64 64),Z3936,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u120 Z2910 120) u128 128),Z4083⟩,⟨(R Z596 u74 74),Z1958,Z3432,(R Z596 u74 74)⟩,⟨Z810,Z2333,Z3821,Z810⟩,⟨(R u120 Z1224 120),(R (R u50 (R (R Z2563 u18 18) u49 49) 50) u58 58),Z3958,(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1704 65) 101),(R u121 Z3142 121),Z4113⟩,⟨Z702,(R u120 Z2054 120),Z3614,Z702⟩,⟨(R u20 Z989 20),Z2369,Z3880,(R u20 Z989 20)⟩,⟨Z1483,(R u20 Z2657 20),(R Z4000 u27 27),Z1483⟩⟩,⟨⟨(R u71 Z362 71),Z1842,Z3211,Z4152⟩,⟨Z758,(R (R Z2169 u74 74) u122 122),Z3696,Z758⟩,⟨(R (R Z1098 u18 18) u30 30),(R u43 Z2389 43),Z3909,(R (R Z1098 u18 18) u30 30)⟩,⟨Z1541,(R u50 Z2758 50),(R Z4038 u27 27),Z1541⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z1592,(R u120 Z2841 120),Z4066⟩,⟨Z522,(R u37 Z1913 37),Z3333,Z522⟩,⟨Z796,Z2276,Z3764,Z796⟩,⟨(R u71 Z1174 71),Z2468,Z3941,(R u71 Z1174 71)⟩⟩,⟨⟨(R u20 Z158 20),Z1644,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4090⟩,⟨Z631,(R u37 (R u7 Z1974 7) 37),Z3469,Z631⟩,⟨(R u65 Z856 65),Z2343,Z3830,(R u65 Z856 65)⟩,⟨Z1373,(R (R Z2615 u49 49) u59 59),(R Z3964 u29 29),Z1373⟩⟩,⟨⟨(R u71 Z322 71),(R u50 Z1728 50),(R u121 Z3150 121),Z4119⟩,⟨(R u7 Z714 7),Z2059,Z3618,(R u7 Z714 7)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z2373,Z3884,(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R Z1494 u89 89),(R u124 Z2681 124),Z4004,(R Z1494 u89 89)⟩⟩,⟨⟨(R u71 Z369 71),Z1867,(R (R Z3237 u59 59) u61 61),(R u71 Z369 71)⟩,⟨Z768,(R (R u43 Z2195 43) u59 59),Z3712,Z768⟩,⟨Z1117,(R u43 Z2401 43),Z3914,Z1117⟩,⟨(R Z1552 u90 90),(R u120 Z2781 120),(R Z4043 u27 27),(R Z1552 u90 90)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1598,(R u120 Z2889 120),Z4070⟩,⟨(R Z545 u107 107),(R u101 Z1935 101),Z3384,(R Z545 u107 107)⟩,⟨Z800,(R u101 Z2310 101),Z3780,Z800⟩,⟨(R u20 Z1193 20),(R Z2485 u128 128),Z3946,(R u20 Z1193 20)⟩⟩,⟨⟨(R Z191 u84 84),(R Z1657 u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4101⟩,⟨Z652,(R u101 (R u71 Z2000 71) 101),Z3510,Z652⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z2351,Z3868,(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1392 u123 123),Z2636,Z3968,(R Z1392 u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R u43 Z1773 43),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z4130⟩,⟨(R u71 Z739 71),(R Z2112 u107 107),Z3653,(R u71 Z739 71)⟩,⟨Z1054,Z2378,Z3897,Z1054⟩,⟨(R Z1499 u89 89),(R u37 Z2710 37),Z4010,(R Z1499 u89 89)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R u101 Z1889 101),(R (R Z3258 u123 123) u128 128),(R (R Z436 u74 74) u89 89)⟩,⟨Z773,(R u43 Z2228 43),Z3721,Z773⟩,⟨Z1126,(R Z2430 u107 107),Z3919,Z1126⟩,⟨(R (R Z1579 u27 27) u29 29),(R u120 Z2795 120),(R Z4050 u29 29),(R (R Z1579 u27 27) u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1723948 ok1723948)
