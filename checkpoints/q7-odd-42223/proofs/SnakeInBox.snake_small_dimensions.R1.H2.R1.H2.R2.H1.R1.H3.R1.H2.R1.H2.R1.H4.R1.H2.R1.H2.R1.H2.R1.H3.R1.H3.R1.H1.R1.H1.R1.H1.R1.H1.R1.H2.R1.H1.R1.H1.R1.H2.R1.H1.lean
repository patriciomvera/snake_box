import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2461125 : Store4 := (node (node (node (node (node (lf 286739) (lf 103366241058964) (lf 1941613) (lf 138551887888456)) (node (lf 99516339658901) (lf 96114251522628260181950494) (lf 141304224522429) (lf 99516339658901)) (node (lf 12819095703) (lf 14832738501) (lf 3178785) (lf 12819095703)) (node (lf 127005875364007) (lf 1826911) (lf 3539301) (lf 127005875364007))) (node (node (lf 40133852209157) (lf 1531963) (lf 139104127590573) (lf 40133852209157)) (node (lf 10604445847) (lf 140200551833759) (lf 140203706269886) (lf 10604445847)) (node (lf 53330676293649) (lf 123159329734800) (lf 3522869) (lf 53330676293649)) (node (lf 130303739076749) (lf 12986944728738600517664) (lf 3252619) (lf 130303739076749))) (node (node (lf 148437157003280) (lf 139100906021045) (lf 7449747505) (lf 148437157003280)) (node (lf 50031738724379) (lf 1153027620231053472) (lf 3326211) (lf 50031738724379)) (node (lf 6644080675) (lf 5973286937) (lf 3506497) (lf 6644080675)) (node (lf 12819243183) (lf 13134568224772871192612) (lf 3539327) (lf 12819243183))) (node (node (lf 11879587985) (lf 9298023808194401697948) (lf 8523849851) (lf 11879587985)) (node (lf 8117414157133615939732) (lf 12101460473106039095364) (lf 3457297) (lf 8117414157133615939732)) (node (lf 125905692565667) (lf 68725987057741) (lf 3473751) (lf 125905692565667)) (node (lf 106114751766673) (lf 130857454854310) (lf 1835104) (lf 106114751766673)))) (node (node (node (lf 872488965) (lf 103366241058964) (lf 68726792478821) (lf 138553498501216)) (node (lf 99516339626117) (lf 140200686117051) (lf 1153060608667254972) (lf 99516339626117)) (node (lf 53328528793629) (lf 8707854109071898083468) (lf 3227943) (lf 53328528793629)) (node (lf 58827831877675) (lf 6510338079) (lf 3506535) (lf 58827831877675))) (node (node (lf 84122371432581) (lf 11585104749883086422042) (lf 1957999) (lf 84122371432581)) (node (lf 18143619751945) (lf 35738356162593) (lf 17249067201) (lf 18143619751945)) (node (lf 123705863954585) (lf 1810629) (lf 3506487) (lf 123705863954585)) (node (lf 8707709974640019669132) (lf 141302345474257) (lf 3375485) (lf 8707709974640019669132))) (node (node (lf 11678236816) (lf 106115557138605) (lf 1657385143260282928) (lf 11678236816)) (node (lf 10604478619) (lf 55530236715013) (lf 3514795) (lf 10604478619)) (node (lf 11476967587) (lf 14564270233) (lf 3342661) (lf 11476967587)) (node (lf 12819226791) (lf 129757943210148) (lf 1277980) (lf 12819226791))) (node (node (lf 1812111379) (lf 35738356244511) (lf 8523833451) (lf 1812111379)) (node (lf 4228128799) (lf 128107132035271) (lf 3375385) (lf 4228128799)) (node (lf 125905692565637) (lf 12839366271999406604316) (lf 3277149) (lf 125905692565637)) (node (lf 3959857203) (lf 128108608659657) (lf 2080894) (lf 3959857203)))) (node (node (node (lf 2483200005) (lf 1396146124410372118) (lf 8389501005) (lf 2483200005)) (node (lf 1237015) (lf 140200686117039) (lf 1720444884832075870) (lf 1237015)) (node (lf 35736342732825) (lf 6510223437) (lf 3457325) (lf 35736342732825)) (node (lf 129204227498147) (lf 140202833862815) (lf 3375473) (lf 129204227498147))) (node (node (lf 109961364447364) (lf 103366643761306) (lf 7449927727) (lf 109961364447364)) (node (lf 10330573015638421438472) (lf 1441187619047604256) (lf 17248821441) (lf 10330573015638421438472)) (node (lf 106113677893777) (lf 6376071239) (lf 3440955) (lf 106113677893777)) (node (lf 4228259887) (lf 9445746396616225063072) (lf 3473789) (lf 4228259887))) (node (node (lf 3288604689) (lf 139101174472877) (lf 1007667) (lf 3288604689)) (node (lf 10477894764999764770828) (lf 13758931077) (lf 3227913) (lf 10477894764999764770828)) (node (lf 29140078338083) (lf 14564270233) (lf 3539273) (lf 29140078338083)) (node (lf 3288719405) (lf 1892455) (lf 126454307012636) (lf 3288719405))) (node (node (lf 15944596496403) (lf 69823350956087) (lf 2072701) (lf 15944596496403)) (node (lf 6375596059) (lf 8560262138234951729288) (lf 3490073) (lf 6375596059)) (node (lf 1026919682631049348) (lf 15101304989) (lf 3440993) (lf 1026919682631049348)) (node (lf 3691405347) (lf 7449976939) (lf 105565196386356) (lf 3691405347)))) (node (node (node (lf 11074183301) (lf 12752183462) (lf 139104127639781) (lf 11074183301)) (node (lf 2080563219) (lf 140200551866551) (lf 141304358887615) (lf 2080563219)) (node (lf 53330676293661) (lf 5436416017) (lf 3391797) (lf 53330676293661)) (node (lf 59926672416805) (lf 53332690051153) (lf 3482023) (lf 59926672416805))) (node (node (lf 95118293082253) (lf 106115557187741) (lf 131407344877742) (lf 95118293082253)) (node (lf 972865490711117960) (lf 869299194305052832) (lf 3227907) (lf 972865490711117960)) (node (lf 8265006124671624773776) (lf 1540282755513368598) (lf 3375425) (lf 8265006124671624773776)) (node (lf 7449468971) (lf 7181492323) (lf 3383707) (lf 7449468971))) (node (node (lf 11879456909) (lf 139100905971869) (lf 17181769944) (lf 11879456909)) (node (lf 88521223397517) (lf 1638599) (lf 3211535) (lf 88521223397517)) (node (lf 55528894341157) (lf 1810525) (lf 3342667) (lf 55528894341157)) (node (lf 3288702993) (lf 1612345298024710182) (lf 1490998) (lf 3288702993))) (node (node (lf 29139004497941) (lf 69823216705583) (lf 1711436586065690716) (lf 29139004497941)) (node (lf 12819112095) (lf 1679437) (lf 3326235) (lf 12819112095)) (node (lf 1324087980348203042) (lf 14832738461) (lf 3375461) (lf 1324087980348203042)) (node (lf 169328347856932) (lf 16040960235) (lf 138550679928886) (lf 169328347856932))))) (node (node (node (node (lf 141839281831940) (lf 12617949348) (lf 7315742821) (lf 139651399532616)) (node (lf 10537345173) (lf 106115691405495) (lf 140754468831452) (lf 10537345173)) (node (lf 14966841503) (lf 15906480325) (lf 3178789) (lf 14966841503)) (node (lf 100067236438178) (lf 6510338139) (lf 3359079) (lf 100067236438178))) (node (node (lf 40133852274697) (lf 34638576050203) (lf 130307497500845) (lf 40133852274697)) (node (lf 12215107735) (lf 9371810785588751483038) (lf 17249067261) (lf 12215107735)) (node (lf 87046200935750735069642768) (lf 1810649) (lf 3359031) (lf 87046200935750735069642768)) (node (lf 6936768500368374268044) (lf 12986944728738600452128) (lf 3449251) (lf 6936768500368374268044))) (node (node (lf 1302673) (lf 103916399599773) (lf 7315529777) (lf 1302673)) (node (lf 10404368998033204142098) (lf 1153027620096835744) (lf 3350935) (lf 10404368998033204142098)) (node (lf 2886000675) (lf 53332287234073) (lf 3522881) (lf 2886000675)) (node (lf 11745452199) (lf 1603340847750348836) (lf 1245208) (lf 11745452199))) (node (node (lf 14027202705) (lf 1564735) (lf 8389615723) (lf 14027202705)) (node (lf 8117414157133615939724) (lf 12101424440460528091144) (lf 3522835) (lf 8117414157133615939724)) (node (lf 125906229436579) (lf 53332555702301) (lf 3490135) (lf 125906229436579)) (node (lf 97318457409680) (lf 127558852591782) (lf 1867876) (lf 97318457409680)))) (node (node (node (lf 2483101701) (lf 1499191) (lf 59930565189677) (lf 139653010145376)) (node (lf 10537312389) (lf 106115691372719) (lf 139104060407996) (lf 10537312389)) (node (lf 35736342749209) (lf 1712209) (lf 3195179) (lf 35736342749209)) (node (lf 10994736874783114616866) (lf 69825498701855) (lf 3441003) (lf 10994736874783114616866))) (node (node (lf 110511187435657) (lf 104466222637226) (lf 7449960551) (lf 110511187435657)) (node (lf 10330320810210796666888) (lf 1441187619047604256) (lf 17249050849) (lf 10330320810210796666888)) (node (lf 88521223381137) (lf 1613973) (lf 3522871) (lf 88521223381137)) (node (lf 8707709976289488437388) (lf 9445746397716005191888) (lf 3391869) (lf 8707709976289488437388))) (node (node (lf 1187857) (lf 106115557138589) (lf 202317522141232) (lf 1187857)) (node (lf 12483543195) (lf 1459221259950268420) (lf 3547567) (lf 12483543195)) (node (lf 11476983971) (lf 1777817) (lf 3375433) (lf 11476983971)) (node (lf 16040452263) (lf 127558718357668) (lf 94568469331996) (lf 16040452263))) (node (node (lf 1812127763) (lf 69823350956091) (lf 8523833435) (lf 1812127763)) (node (lf 6375612447) (lf 128106595131529) (lf 3408153) (lf 6375612447)) (node (lf 125906229436549) (lf 12839492372788972978204) (lf 3318163) (lf 125906229436549)) (node (lf 3557187619) (lf 15638257865) (lf 100067101294636) (lf 3557187619)))) (node (node (node (lf 10000343173) (lf 1396149973036613654) (lf 8389500973) (lf 10000343173)) (node (lf 1677910035) (lf 140200686117023) (lf 1720444884832075838) (lf 1677910035)) (node (lf 53328528777241) (lf 53331750395921) (lf 3522861) (lf 53328528777241)) (node (lf 129205167038635) (lf 15034212510) (lf 3408241) (lf 129205167038635))) (node (node (lf 24740957888517) (lf 104466155389082) (lf 8523735087) (lf 24740957888517)) (node (lf 7969714099905612644488) (lf 1441187619047604256) (lf 1157564759124213952) (lf 7969714099905612644488)) (node (lf 123705863938193) (lf 188022797303878) (lf 3522875) (lf 123705863938193)) (node (lf 7449485359) (lf 6913040483) (lf 3506557) (lf 7449485359))) (node (node (lf 5436219409) (lf 139101174472861) (lf 811059) (lf 5436219409)) (node (lf 10478164982626875818004) (lf 125907840311429) (lf 3178765) (lf 10478164982626875818004)) (node (lf 55528357404707) (lf 6376104027) (lf 3195211) (lf 55528357404707)) (node (lf 4362477615) (lf 61029808365607) (lf 138548935098396) (lf 4362477615))) (node (node (lf 29138736029715) (lf 69823350956079) (lf 1711436586065690716) (lf 29138736029715)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 3522841) (lf 4228112407)) (node (lf 1368103) (lf 139103322218701) (lf 3490145) (lf 1368103)) (node (lf 3691405331) (lf 7315742763) (lf 102266795671606) (lf 3691405331)))) (node (node (node (lf 13221798021) (lf 12752183446) (lf 130307900350637) (lf 13221798021)) (node (lf 3691175955) (lf 140200551866543) (lf 140754603065566) (lf 3691175955)) (node (lf 35736342700049) (lf 6510223377) (lf 3424565) (lf 35736342700049)) (node (lf 11068532859376786292772) (lf 53332690018385) (lf 3539313) (lf 11068532859376786292772))) (node (node (lf 95118293049477) (lf 139101174472891) (lf 139654017663150) (lf 95118293049477)) (node (lf 1269787) (lf 1153027620231151792) (lf 3252619) (lf 1269787)) (node (lf 1335331) (lf 1777753) (lf 3408193) (lf 1335331)) (node (lf 4228243495) (lf 1876069) (lf 3408255) (lf 4228243495))) (node (node (lf 10805715081) (lf 139100905906333) (lf 2097384) (lf 10805715081)) (node (lf 121506840682651) (lf 1884359) (lf 3244303) (lf 121506840682651)) (node (lf 55528894275589) (lf 68725987057755) (lf 3359063) (lf 55528894275589)) (node (lf 4362477585) (lf 1612349146650951718) (lf 1523770) (lf 4362477585))) (node (node (lf 29138736029701) (lf 69823216705567) (lf 1711436586065690716) (lf 29138736029701)) (node (lf 10671579287) (lf 6241787981) (lf 3391773) (lf 10671579287)) (node (lf 1324114368627269666) (lf 16980353181) (lf 3391845) (lf 1324114368627269666)) (node (lf 169328347856916) (lf 15906726059) (lf 123158187999296) (lf 169328347856916))))) (node (node (node (node (lf 1335429) (lf 12617949332) (lf 8389501035) (lf 125359358771296)) (node (lf 10268876933) (lf 106115691405487) (lf 140754468831420) (lf 10268876933)) (node (lf 1318945) (lf 13758931085) (lf 3227941) (lf 1318945)) (node (lf 126455515504802) (lf 69825498701915) (lf 3424615) (lf 126455515504802))) (node (node (lf 1188963496839159812) (lf 11585104751532957909034) (lf 139104127393965) (lf 1188963496839159812)) (node (lf 1253401) (lf 9371810785588483047582) (lf 141304359002305) (lf 1253401)) (node (lf 88521357631641) (lf 1777861) (lf 3408183) (lf 88521357631641)) (node (lf 8707709976289488486564) (lf 12986944728738332016672) (lf 3187075) (lf 8707709976289488486564))) (node (node (lf 1433745) (lf 139100906021037) (lf 202317522370640) (lf 1433745)) (node (lf 10404369013426501148690) (lf 1613893) (lf 3416479) (lf 10404369013426501148690)) (node (lf 6644129827) (lf 1843417) (lf 3547567) (lf 6644129827)) (node (lf 12819226795) (lf 130307766132901) (lf 105563317338136) (lf 12819226795))) (node (node (lf 7674638256168252833928) (lf 35738356244535) (lf 8389615707) (lf 7674638256168252833928)) (node (lf 8117414157133615890572) (lf 12101460473106039095304) (lf 3178773) (lf 8117414157133615890572)) (node (lf 99517413499013) (lf 68725987057693) (lf 3539287) (lf 99517413499013)) (node (lf 105564995960976) (lf 130857387475110) (lf 1884262) (lf 105564995960976)))) (node (node (node (lf 4630585349) (lf 1396149973036711974) (lf 8389501029) (lf 126459138850916)) (node (lf 12147990677) (lf 106115691372703) (lf 2089087) (lf 12147990677)) (node (lf 53328528793625) (lf 53331750395977) (lf 3309867) (lf 53328528793625)) (node (lf 102816082665643) (lf 8523604059) (lf 3211631) (lf 102816082665643))) (node (node (lf 83572548509828) (lf 104466222637210) (lf 8523735147) (lf 83572548509828)) (node (lf 10330573015638421454868) (lf 175926223028272) (lf 17249050817) (lf 10330573015638421454868)) (node (lf 106113677893785) (lf 14832836757) (lf 3359035) (lf 106113677893785)) (node (lf 3288719403) (lf 8302034753247350751392) (lf 3416479) (lf 3288719403))) (node (node (lf 3288473609) (lf 139101174472885) (lf 202317387923504) (lf 3288473609)) (node (lf 1286173) (lf 15369576645) (lf 3383707) (lf 1286173)) (node (lf 93469629776035) (lf 15101272265) (lf 3424585) (lf 93469629776035)) (node (lf 16040583343) (lf 129757741613220) (lf 123155772080156) (lf 16040583343))) (node (node (lf 10109040946669330530323) (lf 35738356211759) (lf 8523833403) (lf 10109040946669330530323)) (node (lf 2080595991) (lf 8560262142083443769540) (lf 3424537) (lf 2080595991)) (node (lf 1026919682631049378) (lf 15101305037) (lf 3375457) (lf 1026919682631049378)) (node (lf 3557187603) (lf 15638241481) (lf 126455380754476) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 105015642742935) (lf 68726792429645) (lf 11074084997)) (node (lf 2080579607) (lf 105015911309487) (lf 1720444884831944766) (lf 2080579607)) (node (lf 35736342732817) (lf 6510223433) (lf 3178801) (lf 35736342732817)) (node (lf 1053937981860438178) (lf 17047478430) (lf 3441009) (lf 1053937981860438178))) (node (node (lf 9887797121270329483268) (lf 106115557187765) (lf 13503584176538450182190) (lf 9887797121270329483268)) (node (lf 972865490711134356) (lf 175926222913568) (lf 3162371) (lf 972865490711134356)) (node (lf 123708011454621) (lf 188022797303830) (lf 3277119) (lf 123708011454621)) (node (lf 3154468903) (lf 7181475939) (lf 3539325) (lf 3154468903))) (node (node (lf 82209907429036952849055752) (lf 103915996946589) (lf 203417839222834) (lf 82209907429036952849055752)) (node (lf 10478164982626875768844) (lf 15369543813) (lf 3326221) (lf 10478164982626875768844)) (node (lf 55528894275619) (lf 6241869851) (lf 3244363) (lf 55528894275619)) (node (lf 35737416605713) (lf 1612349146651181126) (lf 1409068) (lf 35737416605713))) (node (node (lf 29139004465171) (lf 69823350956063) (lf 208915598884972) (lf 29139004465171)) (node (lf 6375858207) (lf 181426532859980) (lf 3195163) (lf 6375858207)) (node (lf 56628540137507) (lf 139103322218653) (lf 3514795) (lf 56628540137507)) (node (lf 3959840787) (lf 7449960491) (lf 105565330604086) (lf 3959840787)))) (node (node (node (lf 7231862348606289805445) (lf 12282282134) (lf 139104127639725) (lf 7231862348606289805445)) (node (lf 3691241495) (lf 140200551866527) (lf 140754603065534) (lf 3691241495)) (node (lf 53328528744465) (lf 123709085524113) (lf 3473717) (lf 53328528744465)) (node (lf 97318390292621) (lf 12986944728738600517712) (lf 3359091) (lf 97318390292621))) (node (node (lf 112711552966797) (lf 103916399665325) (lf 139654017630382) (lf 112711552966797)) (node (lf 32437673631771) (lf 1153027620231151776) (lf 3285391) (lf 32437673631771)) (node (lf 2617548835) (lf 6510288969) (lf 3440961) (lf 2617548835)) (node (lf 7449468967) (lf 1603340847750594628) (lf 3441023) (lf 7449468967))) (node (node (lf 11879456905) (lf 7084401006900703232156) (lf 2097368) (lf 11879456905)) (node (lf 121508719730843) (lf 40136939708425) (lf 3260687) (lf 121508719730843)) (node (lf 10773348923200854310916) (lf 53332555816989) (lf 3408215) (lf 10773348923200854310916)) (node (lf 11215908654132681342992) (lf 131407277777063) (lf 1572928) (lf 11215908654132681342992))) (node (node (lf 29139004465157) (lf 69823216672799) (lf 208915598770268) (lf 29139004465157)) (node (lf 12819095707) (lf 7315628109) (lf 3490077) (lf 12819095707)) (node (lf 100617059360931) (lf 139103053652125) (lf 3424613) (lf 100617059360931)) (node (lf 1387137825643986964) (lf 16040943787) (lf 123158724870216) (lf 1387137825643986964))))) (node (node (node (node (lf 1327236) (lf 12148048020) (lf 7315742765) (lf 126458870415456)) (node (lf 12147957909) (lf 106115691405471) (lf 140754468700348) (lf 12147957909)) (node (lf 35736342749213) (lf 15906611405) (lf 3309861) (lf 35736342749213)) (node (lf 1400875) (lf 8523620447) (lf 3457383) (lf 1400875))) (node (node (lf 1188989885118226436) (lf 11585104751532957909018) (lf 1067481769849749676) (lf 1188989885118226436)) (node (lf 18143619768341) (lf 1581121) (lf 17249067233) (lf 18143619768341)) (node (lf 106113677910173) (lf 1777813) (lf 3424567) (lf 106113677910173)) (node (lf 8707709976289488486540) (lf 12986944727638820388896) (lf 3219847) (lf 8707709976289488486540))) (node (node (lf 1433759) (lf 139100906021021) (lf 202317522370608) (lf 1433759)) (node (lf 102815008792731) (lf 55530505183301) (lf 3449251) (lf 102815008792731)) (node (lf 11208532131) (lf 1777865) (lf 3195205) (lf 11208532131)) (node (lf 16040452267) (lf 129757943210180) (lf 109961363914776) (lf 16040452267))) (node (node (lf 1543675923) (lf 35738356244527) (lf 8389615675) (lf 1543675923)) (node (lf 2214846491) (lf 12101460473106039078920) (lf 3227925) (lf 2214846491)) (node (lf 125906229502117) (lf 68725718491165) (lf 3195229) (lf 125906229502117)) (node (lf 3691421747) (lf 15638257893) (lf 2064508) (lf 3691421747)))) (node (node (node (lf 2483134469) (lf 1396149973036711958) (lf 7315693613) (lf 2483134469)) (node (lf 12147925125) (lf 140200686117047) (lf 69826438225983) (lf 12147925125)) (node (lf 53330676293663) (lf 5436448841) (lf 3326251) (lf 53330676293663)) (node (lf 102815948431523) (lf 8523603999) (lf 3285391) (lf 102815948431523))) (node (node (lf 109960827576452) (lf 855787295844155546) (lf 8523735143) (lf 109960827576452)) (node (lf 10330573015638421454856) (lf 175926223028256) (lf 141304224555201) (lf 10330573015638421454856)) (node (lf 123705863938201) (lf 120960776175764) (lf 3391803) (lf 123705863938201)) (node (lf 3288719399) (lf 9445746397716005191840) (lf 3441021) (lf 3288719399))) (node (node (lf 5435957257) (lf 106115557073053) (lf 1007715) (lf 5435957257)) (node (lf 51129505521685) (lf 15369609413) (lf 3178761) (lf 51129505521685)) (node (lf 1351717) (lf 15101272217) (lf 3457353) (lf 1351717)) (node (lf 1450033) (lf 1062977070777794724) (lf 125354795368476) (lf 1450033))) (node (node (lf 1220629) (lf 35738356211743) (lf 8255266875) (lf 1220629)) (node (lf 4228112411) (lf 7969930299079227113608) (lf 3473689) (lf 4228112411)) (node (lf 1026915284114751620) (lf 16980386013) (lf 3408225) (lf 1026915284114751620)) (node (lf 3959873587) (lf 128108541542600) (lf 100067638165556) (lf 3959873587)))) (node (node (node (lf 13221568645) (lf 104465886920854) (lf 68726792429613) (lf 13221568645)) (node (lf 3691192343) (lf 105015911309471) (lf 1720444884026638398) (lf 3691192343)) (node (lf 53328528777233) (lf 53331750363153) (lf 3375413) (lf 53328528777233)) (node (lf 1417261) (lf 1843297) (lf 3457393) (lf 1417261))) (node (node (lf 9887797121271134789636) (lf 106115557187757) (lf 139654017663206) (lf 9887797121271134789636)) (node (lf 972861642219094152) (lf 141300197744801) (lf 3195139) (lf 972861642219094152)) (node (lf 123705863905425) (lf 188022394503190) (lf 3350935) (lf 123705863905425)) (node (lf 4228243499) (lf 6778806307) (lf 3359103) (lf 4228243499))) (node (node (lf 9731940489) (lf 139100905971885) (lf 17248887001) (lf 9731940489)) (node (lf 88521223397525) (lf 6912811079) (lf 3162383) (lf 88521223397525)) (node (lf 29140078338053) (lf 6376087579) (lf 3260747) (lf 29140078338053)) (node (lf 4362477613) (lf 1612349146651181094) (lf 1474612) (lf 4362477613))) (node (node (lf 15944596496389) (lf 69823216705591) (lf 208915598884956) (lf 15944596496389)) (node (lf 10805829783) (lf 1917132) (lf 3277083) (lf 10805829783)) (node (lf 56628540203047) (lf 16980353229) (lf 3539297) (lf 56628540203047)) (node (lf 1482805) (lf 109412288176133265261609002) (lf 125356540198966) (lf 1482805)))) (node (node (node (lf 1122313) (lf 104465886920854) (lf 139104127590605) (lf 1122313)) (node (lf 100615985504407) (lf 140200551833775) (lf 140754602934462) (lf 100615985504407)) (node (lf 53330676293657) (lf 123159329734856) (lf 3506485) (lf 53330676293657)) (node (lf 130304812884133) (lf 106389051217826615441096736) (lf 3424627) (lf 130304812884133))) (node (node (lf 918828891648401540) (lf 103916399665309) (lf 7449976881) (lf 918828891648401540)) (node (lf 32437539397651) (lf 9445602264933595480224) (lf 3293443) (lf 32437539397651)) (node (lf 2885984291) (lf 6510288921) (lf 3473729) (lf 2885984291)) (node (lf 7449600047) (lf 1603340847750594596) (lf 3506559) (lf 7449600047))) (node (node (lf 14026940553) (lf 9298023808194401697964) (lf 1900760) (lf 14026940553)) (node (lf 8117288054694580748428) (lf 44535120437257) (lf 3293455) (lf 8117288054694580748428)) (node (lf 99517413499043) (lf 68725718605853) (lf 3424599) (lf 99517413499043)) (node (lf 106114751783085) (lf 130857454854342) (lf 1638472) (lf 106114751783085))) (node (node (lf 10182728842672787832836) (lf 96111964126363120197550110) (lf 141304224653501) (lf 10182728842672787832836)) (node (lf 14966579355) (lf 15906513101) (lf 3522845) (lf 14966579355)) (node (lf 127005875298467) (lf 1135030266232406172) (lf 3457381) (lf 127005875298467)) (node (lf 169328347742228) (lf 130857723322538) (lf 125357748158536) (lf 169328347742228))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe82307c1d70559 0xe9a308c35d0706 0xcd2188c31106c6 0xf5a309c09d0712) (w 0x1a30ac1770862 0x169428a46178292 0x16b428c451589ae 0x186e291820e8c33)) (q (w 0x130600184c30981 0x146a30ec46708e9 0xdbc241451b898e 0x12e42d085548c3f) (w 0x972310c00305ea 0xbda311c28f0532 0x132c2a1462586ee 0x189e0f381fa8a87))) (q (q (w 0x15fa314c1e903f1 0x18b628e862b8b32 0x12e600184bb0971 0x10425b85a709b1) (w 0x2fc05e84bb8006 0xce06a80d30066 0x148a05ec5a30a79 0x18c629c862f8b72)) (q (w 0x1a319c5b90b05 0x81c0b2c16502be 0x18de1a5845c8c6b 0x14ec31cc5ad0b55) (w 0x7ea31ec2af0c77 0x146c2d7463f83d2 0x7a423d81fb0c83 0x191608f82ae8c87)))) (q (q (q (w 0x9c26b85a5099d 0x167422a40278082 0x4dc02444cf899a 0x16760438206826f) (w 0x13aa323c5b90b51 0x1482324c5190b5a 0x192e0fd85218996 0x5ae0b1816b000d)) (q (w 0x157a326c5b90a71 0x149a327c5bd0b46 0x19462de85278b46 0x194e266855b0669) (w 0x1a32ac3290799 0x168c2de465785aa 0x16e42db46598b0a 0x81a32ec5790cb7))) (q (q (w 0x132c295465f82d6 0x198612682048a57 0x16da2c2c5a30b09 0x59c10145b78c9a) (w 0x198e32d85908c9b 0xf32332c6390b25 0x14ec15a46678656 0x16ac2d6856e8cd3)) (q (w 0x117a335c3a10b57 0x15d42b9466d8696 0xad2337c5410ae7 0xdec24346718c76) (w 0x19d619283ca8ce7 0x154a33bc5430569 0x10417a84d90b4e 0x148c2dc84e88cf3))))) (q (q (q (q (w 0xc9c22e4523815a 0x19f62dc85908cf7 0x32233fc32d090d 0x196c2b6468181fe) (w 0x1a161f384588d07 0x121a1e9c3d30925 0x168c2be4687849a 0x1a2616683c68afb)) (q (w 0x142a1e5c2cd0795 0x186429d450b8b4e 0x1a361f6845e8d17 0x1a3227ac5a709e9) (w 0x131c2b8468f86a2 0x15ee2d6857a898f 0x166428846918b26 0x13fe26584fe8a23))) (q (q (w 0x1a4e0e080f90091 0x1172143c2870091 0xd1c22f4695895a 0x1a662cc85b08d2f) (w 0x11d234dc46708ed 0x19a234ec461082e 0x7fc262c519098a 0xc0c18084828a33)) (q (w 0x13ee2d684fa8603 0x160a334c2470459 0x196c2d445838cfa 0x121a34fc4950cfb) (w 0xcba350c37b04a6 0x20c05946a3859a 0xa6410d46a58692 0x1aa612384868d4f)))) (q (q (q (w 0xe1c24a46ab86f6 0xa1614282868d5b 0x122143c4c30ab1 0x121a261c29b053a) (w 0x109417b46af8946 0x1ace24586b1883a 0x132427e46b586f6 0x13f614a822a8993)) (q (w 0x1ade0f78265044d 0x12122a9c55305e9 0x10bc22246b9894a 0x13f60c684fc8d77) (w 0x1af606382970459 0x11da35fc4fd0092 0x9dc10746c188a2 0x1b1631681f88d87))) (q (q (w 0x892363c4510929 0xecc1eb46c988da 0x7340e3822a8d97 0x11d2366c3f90876) (w 0xc6c22646cf88c2 0xecc1df46d183b6 0x10bc1c384968da7 0x191e323852c8dab)) (q (w 0xf2a36bc2710559 0x93435c43e987d2 0x12d42d284e48d73 0x14d2272c00300fe) (w 0x10414084dd0b1e 0x5b400281708503 0x5c62dc855a82db 0x13761b78345065d)))))) (q (q (q (q (q (w 0x156e08f867108e9 0x163e11980fb0191 0x1b661df844f08e9 0x11d436dc63b0559) (w 0x175236ec46704ca 0x11d236fc3c302b2 0x1a7e23382770d3e 0x13b2094c129026d)) (q (w 0x15d427840bd817a 0x13c607d80ca826f 0x155a0d5c03d0355 0x15a425ec2f5097a) (w 0x15a616783cc8aaf 0x1b8612884ad0911 0x862371c3ed08b1 0x44415746e584c6))) (q (q (w 0x15562aa82f48dcf 0x6a2374c315074d 0xfac22c46eb807a 0x133404b861a8ddb) (w 0x186e0468204899b 0x812377c62d03f9 0xecc1ea46f1810e 0x192405846f385ae)) (q (w 0x136626c80408deb 0x13b2265c4cb09e5 0x103423a44ed8b46 0x15fe34c857e89e7) (w 0x7760ee85150081 0x14560f081df0091 0x113234cc097041d 0x1be623a86f78cca)))) (q (q (q (w 0x7e237dc2550405 0x18c434c46fd83ce 0x1bfe13281ef0556 0x11ec380c57f077d) (w 0x7ea23dc45108a6 0x1172381c0b10c92 0x8f410447058966 0x1c1e31882ae8413)) (q (w 0x11da2acc55905e9 0x1c2e233870986ca 0x16a2386c543055d 0x131c2af470f8c66) (w 0xccc0b8854a898f 0x13422afc2d705c2 0x12d400144d18b42 0x4ac07244b58b4a))) (q (q (w 0x118424a47118072 0x1c561c183328e27 0x6520fec1e903f9 0xc54226471787fa) (w 0xa7c15080488e33 0xa860ac85e2853f 0xa2e146828b0091 0x140238dc46108ed)) (q (w 0xf9226bc4d70b4a 0x135c02045018852 0xe3c1c6867889af 0x1c760c9822a8b4b) (w 0xa1c287471f8486 0x8aa143c18b05ea 0x114c1df42f5831e 0x18603086928a1f))))) (q (q (q (q (w 0x14ca296c5b90a59 0x16b42dd45338a8a 0x12dc001452f8a5e 0x16b621484a0896f) (w 0x1b2a2dcc0970669 0x71c38b4693885e 0x1c5e14c84a0838f 0x10ea361c1ef0d85)) (q (w 0xa390c49907f2 0x136c0204003897e 0x10626f8040897f 0x1b202ac4e100a9) (w 0x162c1fb406d89c6 0x11562cf845487ef 0x161a26dc5990a9d 0x16642cb44df8b32))) (q (q (w 0x1562cc805489c3 0x1532271c5750ac5 0x168c22a454d8b46 0x144e2a2851288ab) (w 0x151a036c54500d9 0x169c2b345458b4e 0x12de2d384b68a8f 0x139a2a7c5a70aa5)) (q (w 0x168428244e78b42 0x14262d085088a0b 0x102001c56b0005 0x14dc26a40418ad6) (w 0x13e629b84f889ab 0x1afa29bc1cd0e41 0x10540ae45538486 0x12d425c85030aaa)))) (q (q (q (w 0x140e0f3820c882b 0x8ba2b1c1e7041d 0x159e1428049018e 0x159a2b5c40d0bc5) (w 0x77e11b81df03c2 0x8ba0f0c2990455 0x12e22b3c0c7052e 0x8ca2bac1eb03da)) (q (w 0x186429245878532 0x162e0f3856303f6 0x19e218ec31d00c9 0x68a2cbc1d3080a) (w 0x28a2ccc2430072 0x10c0f1459f81f6 0x2f605e80b083c7 0xfd4001850d0315))) (q (q (w 0x13be26d84ee8007 0x124a2d0c15f0405 0xfac22f45a3885e 0xab42db85a28b4f) (w 0xcca35fc46d04d6 0x10ea390c4910c9e 0x10ee1ef83e30396 0xf22391c46d0b45)) (q (w 0x11b435643c987ce 0x1a4634884468e4b 0x13a2393c1470309 0x4442e6472982e2) (w 0x40405045cd823e 0x10e2395c219043a 0x9ac356472d87f2 0x9d425f472f88da))))))) (q (q (q (q (q (q (w 0x1a2c157473184e6 0x1316262863e8e67 0x1cce31f826b0e65 0xb0c15e828d0a29) (w 0x1b9e13586e6851b 0x111a39ac4190915 0x110424b47378cc6 0x10bc2484739874a)) (q (w 0x1cf61a686e28e77 0x1c8a39fc34d0b4d 0x11542de474184d6 0x3a407584948e87) (w 0x42c13482ae8e8b 0x1d2608c82ae8e8f 0x86a3a5c2630939 0x1d3e19a874d8122))) (q (q (w 0x12fa1fac3f50315 0x5c419b47518236 0x1d5613b85d88ea7 0x89a3abc1d70ba9) (w 0x155c1b440ed81da 0x155e0a084ce86d3 0x12e23acc50b09b1 0x89a1dbc555076e)) (q (w 0x39e13482af01ce 0x112a3adc4a70e79 0xe04199475d8cc6 0x30c27c85588ebf) (w 0x30e112822707e6 0x60a035c22700d6 0x190434d41838396 0x59e0b386fa89f3)))) (q (q (q (w 0x1d8623a86650889 0x11d23b1c3870921 0x15c23b2c62b0b62 0x1994223476789da) (w 0x11123b4c6cf0ccb 0x10bc331c4910cc6 0x19c423e476b88c2 0x162427183328ce3)) (q (w 0x14a427183348edb 0x7c40f984b68a53 0x25404984ba83e7 0x1b960b986e48edf) (w 0x1dc60f38271041d 0x6560e1814b0329 0x146415a800b0179 0x72c24e40bd80f6))) (q (q (w 0x18ec23a47738392 0x1dd60eb84130562 0xac422684e10a7d 0x1de608782ae8eef) (w 0x119c2fc477b84de 0x5a4003477d8be6 0x128c22e477f82c2 0x814240845c8f03)) (q (w 0x1e0e39b87628903 0x1e161b784ab090d 0x2b23c3c4a30939 0x1ca419b47898226) (w 0x1e2e1a384588e53 0x145a3c6c34508b9 0xb5c3a9478f899e 0x1e46255878c8ea7))))) (q (q (q (q (w 0xf523c9c34508b1 0x160c1ea476d8eda 0x1e5608f82b48b07 0x1b8a3cbc3470dd9) (w 0x18c42b146e386a2 0x112a3ccc2b30c63 0x5c419945838b06 0x14e23cec56d0f37)) (q (w 0x1e7e19f86450ca6 0xcd23d0c325078d 0x8123d1c097067e 0x11ac33c47a58102) (w 0x19de33b85768f4f 0xaca3d4c25b0915 0x1e9a3d5c27303a6 0x1d7424b47a788d2))) (q (q (w 0x1d76139843303a6 0xf52337c66f0749 0x158a3d6c5a3089e 0xc541d245238a46) (w 0x1ec625486368f5f 0x18f23d9c42f0ed1 0xce23dac6cf04e2 0x13ca3dbc7130c9e)) (q (w 0x10bc37947b988c2 0x11cc2d5839c8de7 0x1ef616b82e48f77 0x1034379870f0d9d) (w 0x168c32c83da8de7 0x103433e86ce87b7 0x1c3e30c81f88cb3 0xa8a3dfc40d0df1)))) (q (q (q (w 0x11da24cc499039a 0x10b433c466b8cd6 0x118439d47c18866 0x74c04a82808f87) (w 0x118c23a47c583b6 0x74c2cb86790f8f 0x101620287c68f93 0xe3421782d70e41)) (q (w 0x1bde37b847c8f8f 0x7e23e5c4db0f79 0x1cc0fd450f8a1e 0x136425f84b70aea) (w 0x7e403d85748f9b 0x1bd40ff47cf83fe 0x1f4603c81110deb 0x19e23e9c2d7066d))) (q (q (w 0xe721c1c3890706 0x18e42ae479d8f3a 0x1f56254845c8abb 0x117a1edc42f07b5) (w 0x48433c47d787ce 0xab415a877b04da 0x1f6620683c28ef7 0xd8423185430ef5)) (q (w 0x1bdc37c859b06b6 0x104423e477b889a 0x119423b47db86c2 0x4b404180b48fbb) (w 0x1c542ae84768fbf 0x20c197455d88ca 0x1f8622884748e2b 0x124a3f1c4a708b1)))))) (q (q (q (q (q (w 0x194410947378e6e 0x1a0c1d046518926 0x114c1ec4683892a 0x158429584df0422) (w 0xd0416b83370aca 0x12c43c64211812e 0x137e19d845c87b3 0x76c2cbc4110b2d)) (q (w 0x1f9e0ed87cc8fcb 0xd4c17e83f106d1 0x1b3c23b87130926 0x149c03c86390b7a) (w 0x25c34c858b0a4a 0x1b3a1f8c1e708c2 0x129c3c645278afe 0x11f423285968aff))) (q (q (w 0xd843e4458b88ee 0x162e137858b06b6 0x18bc31c8539055e 0x3416545258a4a) (w 0x134027844c801b 0x4c40938048809b 0xb2e0aa84b8809f 0x15d425b807503f5)) (q (w 0x31203ac15502b6 0x2da06ac0d506aa 0xad207bc0b901ee 0x1fa608a84b783b6) (w 0x1fae1ae83850739 0x56420b87e103f1 0x1f761af87dc8fdb 0xe721dbc3b5076d)))) (q (q (q (w 0xe141d047ef862a 0x102423a435d86ba 0x58c101438588c6 0x7140e4814c82c7) (w 0x1db42278720838b 0x102616b833d070e 0xc6432d85a50929 0x11d43df85a9061e)) (q (w 0x103439b842d0866 0x6c003430f88c2 0xfe41e483c70b4b 0xf8c21d83df02fe) (w 0x1184384472187ce 0x1cde1b2866a8e13 0x10bc35d839b0921 0x16c427085a90cb6))) (q (q (w 0x1ec01080b08737 0x20c1a4832e8163 0x3ee07d80a08693 0x34c23c80c10b2d) (w 0x18cc36540c183b6 0xe7223cc42f0b52 0x18e42b984730886 0x1eea1cec5bb0b7e)) (q (w 0xe743b18441087e 0x1b4a1cec461070e 0x10342938597881a 0x1db611f82048a4f) (w 0xc823f8c40d0ed1 0x10bc3c1432185fe 0x1fce20986ce8f07 0x1d9620687650b2d))))) (q (q (q (q (w 0xd941d385ab08f9 0x16ae18a83430226 0x1b4a3fac08f000d 0x1bbe20781590dde) (w 0x1dde08f83150eed 0xfda3fbc2570909 0x8620c4c42b0312 0x1882080c21d0202)) (q (w 0xce2164c2c70592 0xc5c1d247f9898e 0x1ff631c847c8ff7 0x102233ec67d0e45) (w 0x1b9436a4409885e 0x1b96319865b0d96 0x1c8e0ac840f0da5 0x198a3ffc5730f5d))) (q (q (w 0x10341b0835b0f82 0xe1c3dd480188c2 0xc541a18461081a 0xd0439480ac8f77) (w 0x104c3fe472985ae 0x140e38385028ffb 0x1e22383c31505c1 0x1212401c097067e)) (q (w 0x16c0174805883a 0xb9427780ae900f 0x61218bc317023a 0xe418e44ef8296) (w 0x99c09084be863b 0x1a404c2ad056a 0x11ac3e3480b8076 0xc5e1a183168f8f)))) (q (q (q (w 0x1f223cfc3870f3d 0x8c18b47c983b6 0x30623380c0862f 0x127a406c3fb0465) (w 0x135c091480f84c6 0xfee1fd822a8247 0x6fe24a81bf0921 0x15d226bc64903fd)) (q (w 0x1b040fd481180fa 0x832360c6190c72 0x10242f4481384ee 0x12141838486902b) (w 0x146240cc4a3102f 0x170a40dc0790222 0x14662eb8519023e 0x17842ef88150bc9))) (q (q (w 0x207621182f6902b 0x1eda0afc15f0df5 0x170c1c382d7012e 0x177c2f385d90bca) (w 0xbfc18f46fb8bc2 0xa1401c8065034e 0x1e6218fc243056e 0x79c04b86990a4a)) (q (w 0x179c2ec85c30bba 0x39408285e10bae 0x12c01c8323064e 0x90c18f84b30986) (w 0xc4131815f031e 0xc7e22d845f000a 0xa540a385990091 0x63c12185670e56)))))))) (q (q (q (q (q (q (q (w 0x1e6612186b48647 0xf8c40a431f863e 0x1242cc814705b2 0xc7c0f08567052a) (w 0xffa18fc18f0486 0xa940e281cd0342 0x130c11880fd0aa6 0xf401c82f7050a)) (q (w 0xf920d0c18f0486 0x159e1fc82a585b2 0x130c152c6cd0549 0x1a6429287768b33) (w 0x17642e185dd03ce 0x17842eb85df0bce 0xa9414c81050096 0xbfc0228065009e))) (q (q (w 0xfbc2b382f70b32 0x68c20083c5028e 0x90c18f8031034e 0x1e640af818f000a) (w 0x1a62018c1a104c6 0x17c42fa804f83ce 0x18bc2a182ad0b8a 0xc5422685910b36)) (q (w 0x106c40e40658bbe 0x159e38c85de863f 0xab429f859989c2 0x19603285fa8b37) (w 0x57c032859b0bc1 0x63c0ef81cf04c6 0x1812032c4010062 0x17f43058609061e)))) (q (q (q (w 0x171623086ac8b37 0x116a2f8c17f0549 0x78425985f107de 0x1e64121831f00ca) (w 0x196018818f03be 0xc5430085c50c05 0xbdc1ff84290896 0x196c27080e506f2)) (q (w 0x146429c853f00de 0x1466131859b055a 0x18640fc81e70bb1 0xa6415685d70a76) (w 0x98c3cc815f0a32 0x53c0188061039e 0x63c03281a902c2 0x77c2ee82430342))) (q (q (w 0x15a2018c18f0062 0xbd2032c1610846 0x2e2018c2430062 0x1840e0804900ba) (w 0xa0c25941df81fa 0x117a28cc63703c2 0x15a61a582a507de 0x7e40f3847b0bed)) (q (w 0x179c23e85b50a42 0x130c38883590bae 0x53c0a385190ad2 0x69c0d18401063e) (w 0x8ac11881a103be 0x90c01880830696 0xc63cc815f031e 0x179c2f486f30bc9))))) (q (q (q (q (w 0xfbc3f185df0bc6 0x51c15241df868a 0xfbe0c781a70346 0x7041d680630091) (w 0x3f41ca83ef00c2 0xfbe0c7822b0462 0x11ee0b0831f0351 0x1e642bf83ef03bd)) (q (w 0x8ac0d0847b06e2 0x90c0c78031068a 0xcac19480e48063 0xfac16d82ef03bf) (w 0x12402e80630d2e 0x68c0e2806100c7 0x8ac0d0823101fa 0x90c0188347031e))) (q (q (w 0xbbc1f582da838b 0x70403142ef85e6 0xb6a030c34700c2 0x170a031c2e907c2) (w 0x179c2f485d907e2 0xe5c1b883490bae 0x98c26183210aa6 0x17941c3876a8383)) (q (w 0xba62f085e70bd2 0x1dec08f85250d31 0x17742ec85c303ce 0xa242f085d70bce) (w 0x98c2cf86a505d2 0xbcc0f082e885e7 0xf940e0804b063a 0xbfc17b83f900c6)))) (q (q (q (w 0x57c3cc82ef0616 0x69c20081c5028e 0x77c11880fd00c2 0xd1c0c7822b0342) (w 0x702031c2430062 0xdc41d641c180be 0x171432e859683c3 0x178c2f385e90bca)) (q (w 0x98c1ca81e10bc2 0x69c0ef80630382 0x11ec0e2814f00c2 0x8ac11880fd0342) (w 0xc41a3818f0486 0x15e20e0c15f0f32 0x170c2cb81e7099a 0x178c2f385e50bb2))) (q (q (w 0xa6401581df8bae 0x57c3cc81c10986 0x7140a7847b04c6 0x90c018822b0342) (w 0xf82031c063031e 0x7061f587970a6e 0x12cc097832303bd 0xadc23d814f04c6)) (q (w 0x1840d381c100c6 0x7140a3823101fa 0x63c121822b0342 0x4be018815f0f32) (w 0x130c14c812b03bd 0x53c1318799025e 0x704031815f08f6 0x68407e8061034e)))))) (q (q (q (q (q (w 0x8c411581c5028e 0x1174121818f0062 0xc22018c031068e 0x10bc3f8406186f2) (w 0x114c2be83be80c7 0x1924056412f8b5e 0x18ac2d786d882bf 0x2b20d0c51d0a36)) (q (w 0x18ec34e40f381e6 0x1a5c16c41a7855a 0x103c34887228383 0x77e2538392838b) (w 0x10f20e2c1d70389 0x18b431441cd839a 0x4641b2867083c3 0xba636283be856f))) (q (q (w 0x8360f382710419 0x1672179c1ef1025 0x90410242ff829e 0xc76050821a8613) (w 0x1caa190c2590f49 0xfac3934323828e 0xcae20987688653 0xcd21a4c0870cbd)) (q (w 0x9643394395867a 0xeb640881fe84b3 0x11d21f0c12d0571 0xd9c23e43e58826) (w 0x5fc0a643ef8822 0x10f623383e487e3 0x1f92261c70d0b81 0x403f44cd86aa)))) (q (q (q (w 0x75c195400182ba 0xcae11d822c80ff 0x1f3228cc121096d 0xb5c383452582aa) (w 0x15a628487308a6f 0xd3c2cdc4ab08b9 0x14a61c385288b3f 0xe922f8c26b055d)) (q (w 0x1a8a2fac3a105f6 0x12cc34245f7868e 0x180e1f585de8bf7 0xcba302c3e70bc5) (w 0xb1419740138026 0x5a416983ce8c13 0xf3e168832e85a7 0x108c169462d8116))) (q (q (w 0x107620e82f685a7 0xe8a167c2cf05ed 0xa842ea463b86b2 0x197612d86728c93) (w 0x19be08f866f055d 0x1e52177c2c505dd 0x3ec116467383ae 0x12c4254860a8d23)) (q (w 0x1a963b981848c17 0x7e2362c17f0e55 0xde431646cd8342 0xddc20f84828c5b) (w 0x187c20c82f68db3 0x107c17b46f38db2 0xdf4245441f8832 0xdf638e82f7084a))))) (q (q (q (q (w 0x2e2332c66508e9 0xac02447078256 0xae01587068e23 0x86c0c0809f0091) (w 0x2e2383c29f0432 0x11409c47278052 0x16b62d684488273 0x175238ac37b0e29)) (q (w 0x9142424769883a 0x9b40e982ac8ed7 0xb540b483cc8ee7 0x1c0638084748eef) (w 0x1aa3cbc37b0f51 0x16dc397406b81da 0x1a2c31440ed8e92 0x1e6632d872e8b6f))) (q (q (w 0x1fea1d6c3ad03f1 0x1d640c54117822e 0x89c11483b504ce 0x1cda3acc52d099e) (w 0x1cde23083870232 0x87c11581c30309 0x87c0a5822a8f4b 0x85c0e1822a8f53)) (q (w 0x1ea43d24217852a 0x1ea60c983fe8f4b 0x8640e1c1c309dd 0x4427244ef8456) (w 0x3e409c82a28f6f 0x4e62db85f081f3 0x1223e1c3870f85 0x2dc05a821700b6)))) (q (q (q (w 0x85e209847c80b7 0x1f8e2fa86110cf1 0x1b023f8c2630e9d 0x10a424b47fb86ca) (w 0x1a2e34581fe9023 0x1223fec7fd0a75 0x1af401584ef052a 0x1b92015c083048e)) (q (w 0xfec17b4295885e 0x16c18182a5042a 0xdec38a86bd0916 0x91c33683eb0106) (w 0x110c31d848a80b7 0xc2c17742a58802 0x1c4415286bb077a 0x13bc13182970562))) (q (q (w 0x1c8c2ea824509fa 0x15b42bc85910232 0xac14a85c90a72 0xfb42f183b3070e) (w 0x1794336834b102a 0x7a43a187248057 0xac2ed846d04d6 0x17941f685e30766)) (q (w 0xae2eb866d102a 0x55433c80990591 0xcd41de83bf058e 0x113c235843f03b6) (w 0x125c24a82b1085a 0x196c2a1857b0fe2 0x15b42bb856f02e2 0x16c2e481190f5e))))))) (q (q (q (q (q (q (w 0xc543ae833d0c0a 0xd2c1c3866d0c06 0x5c02b803e80b7 0x2e406f825b05f2) (w 0x20c38a80e106d6 0xd6426c85c90a8e 0x41408781210232 0x1ebc3f780bb06aa)) (q (w 0x16fc2998573044e 0x9ac0f487250b82 0x1d7402d85db08da 0xac301833d062a) (w 0xd2c23885d7070e 0x177431b84b30cda 0x2e4175802e8057 0x86415180f9008a))) (q (q (w 0x6c00381470202 0x12041848207065e 0x6e190845f010e 0x1174259834b0056) (w 0x113c174402b8696 0xac2f0405b88a2 0x26621781c48057 0x60a015c02b0bd1)) (q (w 0x3e61f183df028e 0x2d20c1c0810ed9 0x3f406440818102 0x3f639c82b28193) (w 0x7163e087a70925 0x1e5a14ac3ed0d11 0x32411842978d62 0x21c18440c98456)))) (q (q (q (w 0x14ec324870e8463 0xc0c17b860f0e6a 0x91c14b848b0baa 0xdec38a85d903ce) (w 0x96c182803e852f 0x38406f801700ae 0x41404880bb0166 0x14cc2f88771044e)) (q (w 0x1cbc2e085430a56 0xdec14b85db08da 0x79c13880830e2a 0xc4c1d1403f8bb2) (w 0x12e425d855506c6 0x1bf4313813d0022 0x274234846b037a 0x1dc435684970136))) (q (q (w 0x18bc32d86190ae6 0x140c29c853b0a82 0xfc2e481190e92 0xfe1c385d904e2) (w 0x176c07683210b91 0xd2c01f85d70462 0xfe01585d904e2 0x8ac316819305ed)) (q (w 0x2760188243000e 0x189c09e809b0f6d 0x79c0fc8771041a 0x414040409b8bae) (w 0x176c36182af0122 0x1484295809b0306 0x3342e285c10a86 0xfc2f3834b014a))))) (q (q (q (q (w 0x20601585d904e2 0x1d2429c865b0b89 0xfc2f380810b92 0xae01585d904e2) (w 0xfe1c3833d0fdd 0xae2f0802b0bb9 0x2062ba815103f1 0x136425f80750759)) (q (w 0x26e3ff85be80eb 0x1eb2076c3d105b5 0x60e21786330cb6 0x8320dec10700e9) (w 0x18bc32d84cf07a6 0x83623081e704e2 0x3f2015c02b0bd1 0x13b432d853d0ae2))) (q (q (w 0x6ec1eb40fd89d2 0xc404480068463 0x185a044c5c90baa 0x8ac10282030032) (w 0x1b1a14bc5db0482 0x6cc32842a38c9e 0x8f432642a5835e 0xba608d84d88593)) (q (w 0x1722177c1650ba9 0x117a181c5db047e 0x1f5a182c603069e 0x5405c4313869e) (w 0x6040bf812902de 0xdae2b481788643 0x80a1e9c34d0d19 0x11a612a83e385de)))) (q (q (q (w 0x6340f2446b8baa 0x3ac0ed812283cb 0x1c4c15682af0866 0x16d432d85430926) (w 0x822240c4610b52 0x1d42044c5d50112 0x3ac09144cf8216 0x226177808881d7)) (q (w 0x1a6410981f102f5 0x16a425f862f0a12 0x69c34e82a503aa 0x5ee04b827108c2) (w 0x12220d3c3750d51 0x1dac20e8373084a 0x75c40d41f1848a 0x17242ea86490427))) (q (q (w 0xdaa152c1a703e2 0x1a4c249813d04e2 0x76c0e986330cb6 0x1b3c29380630b52) (w 0xdae217840d08c2 0xabc0ed81d30379 0x6f62a18521055a 0x15d43e684cf096d)) (q (w 0xba608582e886eb 0x1ed2240c1bd0901 0x5ee20b817b0216 0x12260eb86db0fe5) (w 0x12de08d81db0565 0xdd227ec42f00fd 0x7cc107437583d6 0x344007857483e7)))))) (q (q (q (q (q (w 0x148427f83ad03f6 0x45608a82b4875b 0xdf2281c3070ed1 0x11bc0c4437d848e) (w 0x149e1ad855c8313 0x3aa0c4c4070311 0x14615782ad00a2 0x7a424a852f01cd)) (q (w 0x176c091805108da 0xab415781db03a6 0x3ae228820e80a3 0x48e131826b052d) (w 0xa5e08887570569 0xbf40614407848a 0xc84280807e8187 0xfac0b282d90baa))) (q (q (w 0x178c259836b0bca 0xd2c33682070692 0xa9c23880870c6e 0x6a17ec5c3091a) (w 0xbf41a585e70f22 0x6e2e1848d054e 0x178a17ec2710bb1 0x75c187432186d6)) (q (w 0x140431a85d48a03 0xc8404385e5060a 0x1c141a482fd0bc6 0xd2c24682a708e2) (w 0xac2cf85e6810f 0x12341538087060b 0xeaa00dc5c30036 0x11f422683590616)))) (q (q (q (w 0xc862008294810f 0x14e21d5c41f0905 0xd3c015441f8306 0x14ae04e858e8a03) (w 0x4a402480850e4d 0xb8c19882e68253 0x13443ec815b004a 0x76c0e284bf058e)) (q (w 0xe3c1c684330882 0x11843898493061e 0x6040948006804b 0x86c10c809f02fe) (w 0x1cfc2ef802504c6 0x9624682a70056 0x15f401282fd0901 0x16d42d7865b0a9a))) (q (q (w 0x15ac2f286cf0b52 0xa9c01583970a02 0x170c1b585d7091a 0x1822012c5e30036) (w 0xa9c182412980de 0x107430f4181891a 0x12ac26e8301038b 0x170c0128180858f)) (q (w 0x1c03282f6804b 0x196167832f010a 0x196032841b0f51 0x7341fe852b0435) (w 0xa1a032c065086e 0x10441aa8143036a 0x101438d8227044a 0x17042d485330d9e))))) (q (q (q (q (w 0x7a43a0818307b6 0x10bc03f846104d6 0x106c3bf86548287 0x176c032836d05ee) (w 0x1fc16b85d50286 0xac1e985df085e 0x1961e8848d054e 0x14416a8031000d)) (q (w 0x10041e685d50b92 0x1c6c0a78199019e 0x189c36b82af0d9e 0x145c29c85a90dfa) (w 0x1942ec8271041a 0xa9c01583970a02 0x170c01285d7091a 0x1cf200dc5e70036))) (q (q (w 0x167c00d40518956 0x170c24682a70056 0xac18985e48037 0x1b3a015c48d054e) (w 0x6c01540658642 0xcba00dc0250b86 0xcba012c2d5010a 0x2341b882070b4a)) (q (w 0x123c3a7402b8d8a 0x118403f877504c6 0x103436785a902e2 0x17543fa863480ff) (w 0x175c1a0807f0d8a 0x172203fc0a50bca 0x4442f285d70056 0xae052834500fe)))) (q (q (q (w 0x16a203fc7370bc1 0x186c34e83030f32 0x175c2f085c908d6 0xdac015834100fe) (w 0x4442e4402b8036 0xae01585de80ff 0x1e7a067c23f0c35 0x17220a1c271012e)) (q (w 0x17543da811108d2 0x175c2ec817b0ad6 0x178c015801b06d6 0x1a2c157402b8bce) (w 0x1b320bdc11100f2 0x4be20686cf025e 0x6060ed83190f7d 0x1b3c2da85210f9a))) (q (q (w 0x9cc13a8461081a 0x60e0aa815b0036 0x1254219838f0f99 0x16d432d85210926) (w 0x10340c086cf0b52 0x7b420a418188c2 0x7ec36783850fba 0xabc29d86190c72)) (q (w 0x56c0ac811100f2 0x60c0c0419982aa 0x6c097815b02aa 0xae2f1802b0bbe) (w 0x16d425f85210f9d 0x176a097c69d03aa 0x606131826b013a 0x1752015c02b0bcd))))))))) (q (q (q (q (q (q (q (q (w 0xb240c1c5e509fa 0xac2eb83450fae 0x17242a186e6836b 0x60c2d181670b82) (w 0xac00d87d70bca 0x175c2ed826b08c2 0x3120b3c1b5068a 0x16d43a983ad0126)) (q (w 0x1f1c3f286cf0b52 0x13d403c81110682 0xad40ed873109b2 0x9d42ef85c90222) (w 0x5e41eb41b584e6 0x1e40fd845303d6 0xd4c2aa83690a12 0x1b3c38d84050822))) (q (q (w 0x196c30c86390e76 0x6d429c853b0c66 0x17941398461085e 0x6040c141b58416) (w 0xd141cb801b036a 0x44438641818442 0x11842d185c90b82 0x42c3f241838bca)) (q (w 0x1f1c15782ad0d9e 0x16ec1a085430c72 0x11842d185df0b82 0x3940458006836b) (w 0x90c2a980390266 0xdc40da85ed0062 0x6c0c084890306 0x4cc16c87208267)))) (q (q (q (w 0xac0b382fd091a 0x4cc0da85e48267 0xd14015801b0fae 0x179413581b48267) (w 0xd5c03980c282cf 0x18fc367869b01e2 0x186431c82270e26 0x14e429d852d0cb6)) (q (w 0x30e0f4826b08c2 0x3c608880790e65 0x10ec20d877f0791 0x12242ea82d907ce) (w 0x176c0b3826b091a 0x4ce015801b0266 0x20520b3c3b907a9 0xb642468721091a))) (q (q (w 0xf9c07c86748303 0x29417e86fa81f3 0xb640c080f90676 0x60e046865e81f3) (w 0x4cc01580f90035 0xd0419f85fc81f3 0xa9c2fd8814836b 0x3c406141cd891a)) (q (w 0xac07c81cc8187 0x133a015c5e70266 0x150c29082b50f9e 0x1a740ac85b5025e) (w 0x5ea078c27304ea 0xa8410940f98332 0x4be25581a70b92 0x3ec1fd8195043d))))) (q (q (q (q (w 0x91c334848b0456 0x4bc2f0413386f6 0xf02097c1230bae 0x24c1db82df0816) (w 0x17d41d2835d0fc6 0x4dc2b9862b015a 0x754010851f0a3a 0x1e440d87d103fe)) (q (w 0x175c15085e30b92 0x9d4097811f070e 0x48c1a0813304e6 0x177c0528263032e) (w 0x7c2010c2710bb2 0x4be2f085d50956 0x1d2099c37d0265 0x15dc2a185210a32))) (q (q (w 0xe1c2f185c90f5e 0x4be0978343023e 0x175c09781330bb1 0x48c01085df014a) (w 0x9cc13a827104c6 0x75c0ac881a8043 0x60425586f28247 0x176c13885d90042)) (q (w 0x8600d802b04d6 0x81439581470fe9 0x131c3d7412f8406 0x178408f83870f46) (w 0x29409785d9036a 0x4be2ef82410f0a 0x4ce25582a50bad 0xefc19a81550edd)))) (q (q (q (w 0xacc25b844f087e 0x150c2bd86ad092e 0x15dc2b781710cb6 0x1ebc3ae80b10ada) (w 0xe1c08f831501fa 0x177c2f185d70bc2 0x2c60978133036a 0xe1c397811f0135)) (q (w 0x26e3c881b50bc2 0x3f608f84c30e5d 0x192204dc09b0bbd 0x1ccc09c806f058e) (w 0x2c404d85da825f 0x26e010802b0036 0x101a058c65b1021 0x1a142f282d7083e))) (q (q (w 0x69c3c283450b92 0x15b2099c5df0956 0x1ebc1f383df0162 0x177c16c848d102a) (w 0x178408f85e1070e 0x177c1a081330163 0x177c1a080b08267 0x1afc21087568163)) (q (w 0xd1434285e50c3e 0x4cc2ed80b10956 0x84015801b0136 0xae18a866e8043) (w 0x26e120867f0611 0x14a434c82a30f45 0x5642db860e8163 0x9ac07e413384d6)))))) (q (q (q (q (q (w 0x8fc11e85ca81fb 0x18e43f985e68273 0x75c15a817b8a76 0x8f400d81110baa) (w 0x18c2d385d08303 0x4e42e785d303ae 0x841a6823f0302 0x75c0bd82ac8273)) (q (w 0x5ee09c85db04d6 0x14ec31c84f30bc5 0x606236801b0dce 0x6042e482550ba9) (w 0x5ec09c85db0bce 0xf1a09cc02107a6 0x5ee16683e9033e 0x1afa09cc1390bad))) (q (q (w 0xd342cd41818eae 0x1d209cc0210272 0xad43d5827503b6 0x14842a1811101f2) (w 0x3e623084f30b6a 0x90c2ea80f10911 0x3c62f180f90b92 0x1b24249815507e9)) (q (w 0x14b432d86cd0a16 0x12dc2d481d309b2 0x30c2798747055a 0x7a40cb85e30ad6) (w 0x3c42ed825f04d6 0x6c0fb82a708c2 0xf2a061c1390bce 0x133c3e780f1829e)))) (q (q (q (w 0x3e61f681d7056a 0x3c1d684f501a9 0x7b41ba873109b2 0xad40ff81fb03b6) (w 0x90c2e4811100f2 0x9d413980f90baa 0x16d427f85210a86 0x4e400d80c300ca)) (q (w 0x179206ac2210042 0x12242d185d502f6 0x3542ed40f988c2 0x16a432d80f904d6) (w 0x8406183ed00ca 0x4cc2f640658bce 0x4ba061c1810c1a 0x176c061825b00fe))) (q (q (w 0x1bb400d8139054a 0x841a680650956 0x146010806500a2 0xd1c24682a70e09) (w 0x1fe028802100cb 0x181a061c3ed0f15 0x176c1f5818101fa 0x6c120825708be)) (q (w 0x841a3807f00a2 0x14602885e081ab 0x172206ac0d50bad 0x91412385d50246) (w 0x3542f180fd0bb6 0x14603f801b00a2 0xa5206ac1430bb1 0x1441f6845908fe))))) (q (q (q (q (w 0x14603f8021068e 0xc7203fc0c501a1 0x31639580470392 0x179c2f1836b0bc9) (w 0xb41d4801281f3 0x1cf417882ed00be 0x3e41a683ed059a 0x84052873f05b6)) (q (w 0x4e01080650036 0x17c01680150795 0xb616682f105da 0x19600980510f09) (w 0x117c39580c50651 0xfb401640c58406 0x3542f0402d868e 0x6c05280c501ab))) (q (q (w 0x841a3806500a2 0x8b407d87a4818b 0x294131826b0bb6 0x1ad42e440f98036) (w 0x1b542ea85c1037a 0x175c2f185e50132 0xb6c01680f90bc2 0x6c0628051014a)) (q (w 0x4e03280210026 0x1a5a028c5650665 0x4e010801307d6 0x6c009806501a9) (w 0x861c380b08027 0x82032c625090d 0x12e2010c097067e 0x1e3c31f40818102)))) (q (q (q (w 0x1a0438b409983d2 0x31607480f28163 0xb4a06ac5af0f91 0x3fc1c940e987ce) (w 0xfe417b40f38b0e 0x3e624e8817090a 0x3ee1b984250905 0x1a6207ec63d08e9)) (q (w 0x14ec31786390fc2 0x75c20982ad0a72 0x4be14c82188247 0xaa04cc4670131) (w 0x7a42f9402b8702 0xa6407c413383ce 0x119c3ba40f9848e 0x50e04b85228273))) (q (q (w 0xb2a0bdc31f0799 0x18c4157418182b6 0x6662bf85e0832b 0x19ca0cfc4e30fa5) (w 0xe642d641a78ffa 0x5c427083350702 0x14e429f841303ae 0x25c1318673034e)) (q (w 0x6642f38123067e 0x1e5428c858a8247 0x48e09185d4836b 0x189c37e807b0a49) (w 0x14640da85b50a42 0x18820e4c26f04da 0x7360aa846506c2 0x104c0eb877d0ab5))))))) (q (q (q (q (q (q (w 0x2020eac5f9019e 0x118c2aa81fb00e6 0x18641b0835b08a2 0x14ec338855b017a) (w 0xcfc339841303ae 0x17e42f58081823e 0x48c2f581d50bde 0x56437e40bd8332)) (q (w 0x75625183aa8247 0x7c625182590bad 0x48c28b862f009d 0x9940ea81f10bc6) (w 0x128c1bd86ab0bb6 0x1b7a027c5d9017a 0x175205ec4dd058a 0xbec1b4404f809e))) (q (q (w 0x11d4202844908ca 0x14ec29f863909c2 0x133a091c671056a 0xad4156819b036e) (w 0x1f3c2da85430a26 0x6840ac84170fda 0x199422785828343 0x12741d884290616)) (q (w 0xab415a8263020a 0x1d7c04341b783ae 0x14fc0b8863909c2 0xb5c0db85390a76) (w 0x1a142ef85e50682 0x129c1a2875b06e2 0x60c2eb408783ae 0x104c04385e10102)))) (q (q (q (w 0x17840eb855a8103 0x33c2ed857f08ce 0x21e04085e3082e 0x178c20b81d70341) (w 0x192404385d70102 0x179c04080870bae 0x78439140818baa 0x98c015408782b2)) (q (w 0x1a015c7870936 0x61c05e808b07e2 0x19cc0cd85e50bc2 0x18ac29e81d70e46) (w 0x7e428e851b0a22 0x7542f1816d0c92 0xdec0f484830802 0x9642ed85d50bae))) (q (q (w 0x13c04084a301f2 0x18e40758474809f 0xabc29c853b0c5e 0x13a41c086528103) (w 0xcec0a180ad101e 0x176a045c079012e 0x26c3c040bd8dfe 0x1d2c040409b8946)) (q (w 0x129c2238429012e 0x138423e83650bc2 0xa5c29d853f0c72 0x4442ec81d70826) (w 0x3ae02785c90baa 0x26c2eb808b0f01 0x179c25181d7017a 0x17242ea811101d6))))) (q (q (q (q (w 0x18fa045c04f0bb2 0x2f634d809b8c82 0x1bd419982dd0785 0x18ac28b81710682) (w 0x69a075c1ff0a3a 0x10342d540f986ca 0x5b63c685e08287 0x175402785c901f2)) (q (w 0x66e352872a8307 0x1cac0a38327040d 0x1cac1ee802a8343 0xd1c2ef81a10336) (w 0x116c22e85e10676 0x3ca015c0a50f22 0x9743c3849f07fa 0xbdc20c84850c46))) (q (q (w 0xa9c0ea86d906de 0xe0407540f38056 0x98c3c98603093e 0x1b4c15585e10bca) (w 0x14f40eb8673081e 0x7fc28e851b0c56 0x1e407985e30c92 0x60c2f3802b0bae)) (q (w 0x13c2e485d50222 0x3e42f0402b8116 0x129c2e485d50bce 0xae027802b0946) (w 0x8f410482f50fe9 0x13e13182650bb6 0x1a41aa807b0829 0x1a6c23a813f07e6)))) (q (q (q (w 0x894113863f0c52 0x14ec29686190c72 0x7a423382af0a72 0x8a40a2818a8117) (w 0x14343f283550132 0x16bc020840508ea 0x145c28d81db0a5a 0x119c31f80bd098a)) (q (w 0x3c03f409983d2 0x3e25e862109ee 0x1fe13382690131 0x89c15684cd08e9) (w 0x146c296853d0b5e 0x119c31f80bd0a2e 0x50422a409983d2 0x18a415681d30f9a))) (q (q (w 0x14c4296851b0a72 0x26403d81e908ce 0x3ce0af862681d7 0x7e40ed85570f99) (w 0x16d42a18521056a 0xd207cc1e90b52 0x134c06980d106ce 0x2c14084b501de)) (q (w 0x74c0ed81eb03da 0xad40ff81fb0156 0x150c29084cb09fe 0x2401a400b80f2) (w 0x76c14080ef01a2 0xd7c06a403583a6 0x2f4262851b06ce 0xa0206ac63f04d2)))))) (q (q (q (q (q (w 0xad2077c1d303b6 0x3542a1800b0f8a 0x7ac007400b80f2 0x186436081fb06ce) (w 0xad440d853b09f6 0x354049809501de 0x30415a400f80f2 0x13b427d86390a7a)) (q (w 0x86c04880ad09d6 0x2b6088826304d2 0x1a4203fc07f0115 0x30614c86a70486) (w 0x11f2077c0970e51 0x7e420284f3039a 0x72429d86190c72 0x10340f38097032a))) (q (q (w 0x35606a808a827f 0x2260cb80cd0111 0x15ac04082ef009d 0x4441648097032e) (w 0x179c01580890b92 0x14f40da404f8bb2 0x2bc27584ed0c72 0x5a416a801d003e)) (q (w 0x4fc2f1401f823e 0xc4003803b003e 0x1e403d80730b92 0xcfc0ca80f300de) (w 0x15fc2f0811f012e 0xac2ec804f0bae 0x3a43d2401f8bce 0x1c7c00380a105ee)))) (q (q (q (w 0xa6401882430d7a 0x150c00582ae809f 0xb5c028400b8222 0x177c2f283810682) (w 0xd143ad8685093e 0x110c3ca4081894e 0x1b0423e83a70a76 0x2042f0833f06ca)) (q (w 0x1e400585770b6a 0x175c02785c90222 0xac0cb80a50592 0xa6410585e7091a) (w 0x8f41f1404f803e 0xd40554089832e 0x14f415782b5001e 0x146c26a81370992))) (q (q (w 0xd9c0fd85590a3e 0x101423e87dd08a2 0x1e400585b509e6 0x15ac06085c90222) (w 0x13c2f180890bae 0x294110801f0416 0x179c0158197091a 0x14e432281988017)) (q (w 0x7bc13286990c5e 0x3e00585db0bb2 0x9a00fc31f0ccd 0x2b437480af00ee) (w 0x99c029821b0122 0x19143ca83a704c6 0xe242a184cb0ae6 0x1c2c33585b50b66))))) (q (q (q (q (w 0x17842e6833f06ca 0x65c235857f0b92 0x2c2ed84670056 0xad2007c00f0bce) (w 0x150c290813b0fce 0xcbc04082d5000e 0x65c03f806f00f6 0xdc400785d70056)) (q (w 0x99c13185e7068a 0xd600585db04d2 0x34027c7cb0ac1 0x1be4208855f0666) (w 0xebc2a2830b0702 0x41415482e90762 0x176c2338267006a 0xd041dd83710016))) (q (q (w 0x17943ad85df05ae 0x179c1a284a70d0a 0x2a40278338806b 0x2641858381014e) (w 0x41408583b1075e 0xd0416b80350116 0x1d6c34285df0bca 0x176c2f3802b032e)) (q (w 0x129c00785d70016 0x48a01ac371068a 0x1f34214811b03b6 0x56c0aa8521093a) (w 0x103427986cd0b6a 0x175c0f485e708ce 0x129c1cb80cd001e 0x99c13180350bc6)))) (q (q (q (w 0x13e00585db04d2 0x8940aa81ad0975 0x1b3437c807b00e6 0xc2c2b5809901d6) (w 0x414085811b0762 0x119c01581970116 0x3c2eb81e90bce 0xd14253800b0bb6)) (q (w 0xdc401a804f0bc6 0xcbc09d8656806b 0xd6c1b085e30c42 0x11dc279840506b2) (w 0x13e08f846701f2 0x8c29f803700a9 0x156433c82b509aa 0x10141ad83610fca))) (q (q (w 0x3e418a847708ea 0x9a402783470bbe 0x1bc03d807304ce 0x178408f807f0116) (w 0xac0cb80cd006a 0x175c00585db08ce 0x35201ac5e7001e 0xd42e4811100f2)) (q (w 0x2c2ed800f0bae 0x2e01581970bce 0x3e25180fb0389 0x88c013800901a1) (w 0x10a41c083f70f5e 0x1ba432585768013 0x206420e8484804f 0x9c2ef40358946)))))))) (q (q (q (q (q (q (q (w 0x10842418359052a 0x3c2f0833f03d2 0x9142ed85d700f2 0x1724088803504ae) (w 0xac00584a30cba 0x1e1c004849e804f 0x98c23783b50806 0xc4432287470cf2)) (q (w 0x13242b9853d0c22 0x147c28d81d303b6 0x178c0fd84c50e06 0x3c2f0833f004e) (w 0x175c2ed807903d2 0x44401a8257048a 0x2c251865d0b92 0x77c25040098056))) (q (q (w 0x125c0d887a6801f 0xe1c2dc40278922 0x6e4249402b867e 0x1e0201ac279044a) (w 0x41c3e440378696 0x13e3ee82ad055e 0x202a02ac42b02cd 0x1e440140778062)) (q (w 0x8c08e80ae80f7 0x16c22987008047 0x12b4350407f8d9a 0x22609981f88103) (w 0xfbc33c87c90229 0xa045c4050fba 0x1b242498067027a 0x4413b86c305e6)))) (q (q (q (w 0xd9410b4003806a 0x2660478200806b 0xf82050c3470fa9 0x1d32052c2390506) (w 0x9c22540a78506 0xe9408b81090f82 0x1fac01f838706c6 0x19dc3744027862a)) (q (w 0x2ae12888048153 0xf3a001c46d0005 0x105c03f40ad810a 0xf7c2f240af82b2) (w 0x3461e884388183 0x179206ac3d10309 0xf9c2f240e987d6 0x3ce1ee85e481d7))) (q (q (w 0x179207cc17f0bc9 0x1f5c2f240fb8792 0x42e21d85e48213 0x1792088c3d10385) (w 0x1c1c2f241158c06 0x46e1e884ee822f 0x1e2208fc3d10e59 0x115c085412380f2)) (q (w 0xe2c3a283a08267 0x1861688060826f 0x322056c3070159 0x176a09ec18f0062) (w 0x10c41184087810e 0x9a408382ae827f 0x1960558064820f 0x198400c832302dd))))) (q (q (q (q (w 0x19d200cc24d0406 0x3c437e414182d6 0x3a6074845e81e3 0x5160c9841b0351) (w 0x17a20afc62f0ac5 0xe9a0b3c5dd0026 0xf1a0b7c30d06c2 0x42e060810b07f2)) (q (w 0x189c0fc801102b9 0x5fe1ec85e082bb 0x17820c1c0eb0cd9 0x129c2f04185895e) (w 0x4d609a85e08317 0x17820c7c3450bc1 0xd3c2f041958962 0x66e1b785e08333))) (q (q (w 0x17820d0c3710bc1 0xec42f041a78722 0x6b61d785e08353 0xdfa0d8c3970725) (w 0xe5c25941b5872e 0x8e1a18022836f 0x121a099c4a90265 0x11c0f141b98336)) (q (w 0x70e2b983a2808f 0x190a0e2c1490b49 0x9a43bc41c988ce 0x3fe07f81b0839b) (w 0x1eba0afc09102bd 0x1a842e441d58ece 0x78618382f683bf 0x6160cd8185090d)))) (q (q (q (w 0x792064c1490191 0x18437581ab00be 0x740a282f70846 0x7612182d50076) (w 0x18da02fc1b10941 0x7a43774061832a 0x6640c5845c828b 0x66e33e843c8333)) (q (w 0x6c20d5c4790f71 0xe743c141038206 0xd1c07441b188c2 0x5240e3800e81d3) (w 0x526116822b018e 0x71619781c50455 0x7720e3c26700e9 0x14e223844500a6))) (q (q (w 0x1272001c0030c51 0x12fa081c49b0206 0x9bc03a41e38a12 0x150c0de87e90ee6) (w 0xe6422240758a42 0x20604085dc837b 0x2d605a8807016d 0x136205bc1bb02f1)) (q (w 0x862090c10f0242 0x8dc2ea4179853e 0x27614c809c83cb 0x1eba0cfc097033d) (w 0x8ec0c241eb8ff2 0x6261dc8188830b 0x9242d087f50409 0x16742e141ed8bba)))))) (q (q (q (q (q (w 0x2e0b281ed0016 0x6c20b2c0090b85 0x1e426b41b1881a 0x2c2ea407b80f6) (w 0x7b627c86288017 0x17520f0c1e10d45 0x34170416182c2 0x6cc222400d85ca)) (q (w 0x41c0e341b3889a 0x71e14582ba820f 0x73440481d3097d 0x95c2ea41cd8a32) (w 0x3ce079821883df 0x1752032c25100c9 0x68c2ea417b82f6 0x6360c685d48347))) (q (q (w 0x163402687bd0869 0x136222854f0cf2 0x1c40368565066d 0x1752036c1f5017e) (w 0x90c2ea40718492 0x7c612785d4817f 0x17520b4c1690ba9 0x10942ea41a5834a)) (q (w 0x7fe21185d483eb 0x175201ec03d0ba9 0x65c213403b8076 0x6460c885d48403) (w 0x17520c9c1930ba9 0xe42ea419d833a 0x81e37085d48073 0x1752104c71d0ba9)))) (q (q (q (w 0xa342ea420d8a2a 0x85e23d85d48427 0x1752018c0310ba9 0x1dc2ea421f8d66) (w 0x2ae05585d480ef 0x6200fc01f0ba9 0x4f42ea4019832e 0x11e0cb8046827b)) (q (w 0x175200ec01d0ba9 0x1fdc2ea42238eee 0x5260cb8148844f 0x175204ec09d0ba9) (w 0x140c357406580ca 0x65e0f784a3044e 0x2a081c3f90205 0x2e00985e9032e))) (q (q (w 0x2c1f180710bb9 0x65e03c87fa8017 0x5ea0bac1750bb1 0xc543bd417b82c2) (w 0x704192810a83df 0x1a085c10901d6 0x6d40bd81ff0446 0x6460c8821682f7)) (q (w 0x17220f2c1e50459 0x6842e44135826a 0x7fe01885c88343 0x13a10bc1f10b91) (w 0x1dcc1f7808b04de 0x1722027c53d0b5e 0xd9419782238106 0xe6c0d8422786b2))))) (q (q (q (q (w 0x1184162822708e6 0x6f423941b1881a 0x196c2d785950922 0x6c41de85790afa) (w 0x10bc230840d0766 0x39403b84f08363 0x4b43ef81f101c2 0xd641b285c90106)) (q (w 0x42c07485fe80ef 0x196c2b987c3007e 0x3862f485a90b66 0x1184209807708ee) (w 0x38423940778bd2 0x13c2070c5e908c2 0x15c05180df014a 0xbac017804300ba))) (q (q (w 0x1f7c05c80170cda 0x172200bc083025a 0xd64113801706ca 0x5c03b80e0802f) (w 0x177a017c471036e 0x16cc2b980e9007e 0x118400b840d08e6 0x11c40db85e90362)) (q (w 0x5e0308637005e 0x14a017c0130bb9 0x5c0b3403f81ea 0xd2c34a85e70696) (w 0x5e2f480130bba 0x772021c4090bbd 0x5e202bc13f0636 0x1f5202ec04902fa)))) (q (q (q (w 0x170a03bc01706a2 0xe1c0bf40a38b56 0x5b2052c4130d3e 0x17a43d884a90146) (w 0x170c2d5817e8147 0x1724051848d002e 0x9342f384130496 0x9ec0f140a38016)) (q (w 0x66c05b81bb03b2 0x6ac0318153014a 0x3b401685e30eca 0x17a4052c0e908ce) (w 0x28c2ef80770142 0x93411a85e70bb6 0x5942f440778016 0x1dc2ee80a38026))) (q (q (w 0x15f42cb8114816f 0x53c37b85af062a 0xc0c2ce8365006a 0x2c20981d70442) (w 0x178c33685e90332 0x177400980b70692 0xbfc3b240b980ee 0x119c37c8315022a)) (q (w 0xd242f180b90bb6 0x104c05b866d0332 0x4c2f4800b03ae 0x59205bc0770bba) (w 0x2dc2f380b9806e 0x1dc2ee80130bd2 0x128c256816680ef 0x100420985e7090a))))))) (q (q (q (q (q (q (w 0x30c02181b8816f 0x4c2ee84ad0216 0x643aa40c38bd2 0x44c19f83590d06) (w 0x170c0dc8687070e 0x172423680770de2 0x1774256800b0102 0x17a403b80c30026)) (q (w 0x1efc18a818e8033 0x2062ef85e308ba 0x29404087b30215 0x11b403b86f1016e) (w 0x179c00580130bba 0x1a052c5e90032 0x1dc0b1816b0132 0x16c407485988133))) (q (q (w 0x2642f187b900c6 0x642f380a5032a 0x2dc2f480130bba 0x20200cc0770016) (w 0x26425480a108ce 0x40c10040818032 0x2042f386b91032 0x1f542548099031e)) (q (w 0x20600c800b00ee 0x6404081650bb9 0xca00cc0770de2 0x1c08983650276) (w 0x1bc046808f0b92 0x1ee42da84ff040a 0x12b40ca85e90bce 0x74437885c30952)))) (q (q (q (w 0x2642f1807703b2 0x2c00c81d70bba 0x19ec03b82048017 0x1a005c5db0016) (w 0x33c101808f0192 0x2e0058077040a 0xe0f380030c7d 0x5a00cc0e50b91)) (q (w 0xaa40e140338f62 0x1be23e86f70b66 0x7203bc0bf0b91 0x242f4401d82d2) (w 0xcf437440098026 0x6c05c85e88103 0x44000408d8012 0x7ec0fc84e70a0a))) (q (q (w 0x242a18521039a 0x664051400183d2 0x46004801b0bd2 0x3ea047c08d0bcd) (w 0x177c0b0833d0a6e 0x17dc0128007058a 0x1a6c2008359044e 0x42a885b508ea)) (q (w 0x23c233834b0106 0x33400880a30776 0x1a3c2b340018bb6 0x138420981d70146) (w 0x23c008843d0b62 0x177a000c0010bb6 0xd642fb85d903de 0x18e4047841308fa))))) (q (q (q (q (w 0x28c0eb80110106 0x75c20985668133 0x52406e880c8143 0xa541e586a303c2) (w 0x179c05083ed0dc6 0x14ec2c9860f04c6 0x20c1a5808d0132 0x17a405180110002)) (q (w 0x1a04cc0090036 0x20c04c8031003a 0x7600080a3054e 0x1802018c34b0139) (w 0x112c22383150826 0x113c1f285e68107 0x164c319863907ae 0x3c21480830b22))) (q (q (w 0x1a3c14c845d0212 0x1a9c04f812f02e6 0x400e803103ae 0x17a404680a30022) (w 0x28c1a580090036 0x11406a81828003 0x8ca002c005025e 0x12408881cb0162)) (q (w 0x27c0978299022e 0x163a002c0050d4e 0x1a9c00280070296 0x179a002c299025e) (w 0x20c2c98639006a 0x1640d2401d83ae 0x47c068801d0322 0x27c02e805f0852)))) (q (q (q (w 0x98434785c90436 0x42f48011000a 0x51c04681f7054e 0x6c05180f902fa) (w 0x4e42f340318012 0x8541a580b5003e 0x172408c803104c6 0x400285db0d1e)) (q (w 0x17a404680a30022 0x4440a380090036 0x28c1a580070212 0x18041c18394803f) (w 0xbe40b88639006a 0x10ac17b85390a76 0x741ff82b10862 0x5340b083c503ae))) (q (q (w 0x19b408485c90232 0x244080849904c6 0x8640bc804b043a 0xd2c0038637003e) (w 0x1a3c2f482a7000a 0x4004801b0146 0x892018c08d0022 0x7a4233870b0c8e)) (q (w 0x98c01881870bce 0x176c2e4801f0432 0x4400085e9000a 0x28c004801b011a) (w 0xd40408600800b 0x14ec2a086390ae6 0x3dc00782630562 0x7432a8429002a)))))) (q (q (q (q (w 0x6d40bd80ad03ae 0x9416a808506b2 0x1a3c1a58637000a 0x28c004801b0bd2) (w 0x42e48119011a 0x184c04540058022 0x5c42a186390bb2 0x15b42bb856f03a6)) (q (w 0x46419e80810152 0x4404785df06ca 0x3e00280010b92 0x1764027851b01e1) (w 0x172400783ed011e 0x1aa000c0050002 0x187410783550822 0x99423381ed0d6e))) (q (q (w 0x145c296862f03ce 0x1637e851b0b5e 0x1b2007c037002d 0x79c0ae40118126) (w 0x5e25485e8802b 0x17a200dc4a50bd1 0xa3c2f4401d8532 0x9614485e8803f)) (q (w 0x17a2018c2910bd1 0xa742f440358526 0x11614d85e8806f 0x17a2025c18b0bd1) (w 0x12742f4404f834e 0x17624f85e880b3 0x172202fc0d90b91 0x36c2e4406b818e)))) (q (q (w 0x2061bc85c880db 0x172201ec03d0b91 0x8e42e4408384a6 0x22e1bd85c8810b) (w 0x1722046c12d0b91 0x4c42e4408f8256 0x24e06b85c88123 0x172201dc03b0b91)) (w 0x49c2e440398072 0x27609285c88133 0x4fc0e30b91 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15368462389),(1,7748657988642724107233244725289004),(2,37781330205429362092965916),(4,532505),(5,181),(6,812186592452343420791661600838),(7,2072729),(8,3246942241384336400403),(9,1040449),(10,93098061459255695694463010),(11,17248559230),(12,8117414157133011845148),(13,141304224292990),(14,105015911309438),(15,106115691372670),(16,572010483151200281),(17,10330613570575056158737),(18,106115691405438),(19,945897424176514914283424391197),(21,1540300898059083801),(22,125907571884184),(23,1572991),(24,106115691307134),(25,1581209),(26,106115691176062),(27,105015911112830),(28,79724055724060),(29,77524495597596),(30,112709404557340),(31,911157118359003881702523519020),(32,222654191878160),(33,109959686447201),(34,105015911243902),(35,11879571501),(37,17248010336),(38,4103783587932566625626747894722230664005271582),(39,122606217838688),(40,237500820553798),(41,111225234174666047389794334),(42,196819762864198),(43,59485042142229728574220026107146895390),(44,140753461821566),(45,554002134572900388),(46,140752388079742),(47,88521089064988),(48,12953264224),(49,572025879065829424),(50,140754468479020),(53,102815008776220),(54,121506840666140),(55,309517654397566402960028082239),(56,106115557138476),(58,15975335267132655443997),(59,103916398542876),(61,3578916077418632683545),(63,563009333827641380),(64,14832738332),(65,139101174472732),(66,106115557187612),(67,837726162318172205),(68,1387210952025743396),(69,16980353052),(70,106113677860892),(71,88520954880028),(72,106113677795356),(73,88521089130524),(76,106113677910044),(77,209460924948500),(78,88521357598748),(79,8117414157133414498332),(83,106115422937111),(85,1153060608599924780),(87,68726255165485),(94,563000534916046868),(96,130857454583910),(98,10330573032681254363156),(115,96725650673923516201844767),(116,1646694),(117,15638241382),(118,1630311),(119,3800358072195683131412),(121,1076488416798367846),(126,4612235516959917588512),(127,14966546529),(131,6491133674760509635670642849456144),(138,15637200968),(141,855787295844261991),(144,1765464384605634593),(145,84628386437720248095547414),(148,120960775135253),(153,9482680415509814976614),(154,106113677393948),(155,945892580172179104599559045151),(158,103366643703852),(160,127558718529717),(161,4612140935320965455897),(162,3800484175185682210836),(175,1860069663393112117),(182,2097248),(183,106390084249003342296588320),(184,3383639),(186,100062470660131),(191,1581152),(192,1787984580960362514),(194,139101174456416),(196,1891570674280390701),(198,102816082649132),(199,1777760),(201,129205167022124),(203,15385147560757058314265),(206,97318255829036),(207,15827770334387825467417),(208,14831845404),(209,6936768498718703976492),(212,9445723876418527690848),(213,572025879065829414),(214,9445732885817342558304),(217,202317387923503),(223,1720444884831944751),(224,1900743),(226,66498889928031742979252372),(227,9445602263833748308112),(228,4612172457768638652436),(234,10367507070271575629856),(238,2361403943108284235792),(239,140754468479004),(242,869299194237763628),(245,29319919509897518963228694),(249,14500536991908744052740),(250,139104127393836),(254,1387141124380196884),(255,102815276302364),(256,1067481769849749549),(259,1139540462862344236),(260,1058450378654703660),(262,106114751643692),(264,463910897484873753),(265,9445602263833748176940),(267,106115556016156),(271,139102986403884),(273,10268876828),(320,38083487868852574695440400),(322,106115691405456),(347,4612172460517820334109),(395,3578997151557035933713),(398,104465886855320),(405,1139516821349032090),(461,115154870340786686196981849),(497,12617949228),(542,208915598368813),(605,1697253593662491852804),(606,220459195646028),(608,224852409729028),(613,3547417),(621,3481929),(623,2097241),(624,3481969),(626,1254504710997364850692),(633,208915598884965),(639,3547421),(647,13135468948546837192740),(652,175928370536465),(653,3449141),(656,3547445),(659,563003285842886726),(662,3383611),(673,3547457),(678,3449161),(682,217710416576588),(693,15301845101),(697,3514721),(702,3449189),(706,3449191),(721,1720444884832018494),(773,141300197212256),(778,1612345298024587311),(782,208915598770235),(787,169328482099220),(791,3383607),(793,3383655),(812,210565000568933),(813,3383679),(817,4686022494357153366096),(822,1900697),(828,3911115109377417396240),(861,1657394489109307472),(869,1612349146651205670),(872,1657384043010334737),(878,4612172442925231693872),(900,1711437685778554909),(905,1720444885033271358),(908,1657384043010400304),(913,1603338098971156525),(925,1720444884832018526),(932,1441205211435089949),(940,562166742929010381615983158689588224147472),(944,563017031013466192),(945,1720444884832075873),(973,227055460089926),(974,3579091739248066953286),(976,129757943210201),(983,12986944728738331959328),(988,208915733127269),(989,38388006913699798537805849),(1005,208915598680141),(1024,2576175535202539525919209641197584),(1035,140754468577468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2461125,get4 s2461125 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2461125 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xaa026c1b30099 0xe240f5402b82e2 0x168a04ac095021a 0x138430a873b007e) (w 0x16a42d886330cb6 0x674117403f885e 0xe404f40a1813e 0x28e00f8058813f)) (q (w 0x122052c01f00b9 0x143a018c0350062 0x8aa054c51b0afa 0x182c16040ad831a) (w 0x1ac11640b1803e 0x11405640b580ee 0xde01b80b4808b 0x71a025c04b02d9))) (q (q (w 0x84c04c8091041a 0x20401e8018815b 0x20601882be807b 0x83202cc02500b1) (w 0x9402e82bf009e 0x4f401d800680bb 0x32c04f403b8032 0x1ac050409f8342)) (q (w 0xaf401a820c80d7 0x5c10b808d0586 0x2860228048811b 0x112056c2170159) (w 0x23c04e804900ee 0xc5c3ed8678808b 0x5dc293809500aa 0x84416b85890b66)))) (q (q (q (w 0x292047c097033e 0x4140b7409d8702 0x1dc01b80a0816b 0x176305805c806f) (w 0x13c106809f0101 0x182c0c7805d035a 0x13e09a82170342 0x80202ec0330b85)) (q (w 0x206242881707f2 0x98c059815f0b51 0xd64115802908fa 0xbdc00c8193000e) (w 0x11401b803d0072 0x15ac2eb81ff0446 0x19c31340078696 0x18bc29084bb03e6))) (q (q (w 0x16a42da810f0242 0x74c0ed815b02aa 0x1b74002861d01fa 0x1a002c46704ca) (w 0x176400285db00ee 0x15ac2eb804b0bc6 0x11401e82f6800b 0x1e111801d0412)) (q (w 0x7ec27280690eb1 0x150c29080e70a32 0x18742d485b50a5a 0x1a00cc1e908ce) (w 0x55400c400780ee 0x1c2ed807f02b6 0x177402585e3000a 0x170c2f3856b0bae))))) (q (q (q (q (w 0x179c2eb85e3015e 0x5cc3658114800b 0x1bc10c83150882 0x98c083828101ea) (w 0x18cc15b874903a6 0x176429085430b52 0x138436885b500ea 0x19b41b2847d0b62)) (q (w 0x170c2f1856b000a 0x175c2ee804b0bce 0x242ee40058016 0x3c2e14005800a) (w 0x162ee8009000a 0xaf2003c01b03bd 0xcc00240098106 0x1e40a285da801f))) (q (q (w 0x28c02c80888033 0x8ec00c401d8bae 0x56400e80810106 0x1400b800f0b86) (w 0x178c39185810a42 0x21408d40198bae 0x1fc2f3401d804a 0x175c0ac840f0032)) (q (w 0xc200cc00b0bc6 0xa615d82c30122 0xc60c4858500a9 0x28a003c0070009) (w 0x1ec2ec801f01e6 0x3c00385c308b6 0x64002804b0036 0x1e2f185d702b2)))) (q (q (q (w 0x179c207807f0bc5 0x1c2f185d702b2 0x6c03240078016 0x179c00380050033) (w 0x3e00785c28037 0xd410680170051 0x5c15e4029842e 0x83400b82ba806b)) (q (w 0x85c01480350132 0x792014c007000a 0x2ec0e485db004a 0x11f42da84ff01a6) (w 0x1e40898365081a 0x1402585e30052 0x175c007801b000e 0x6e03883e2801f))) (q (q (w 0x160028007001e 0x15f4391800b0bad 0x11842f184f30b5e 0x16c3b14007800a) (w 0x56439185790cb6 0x178c217840f0bae 0x3e074800b000a 0x2c0c280870bad)) (q (w 0x178c074800f0bce 0x3e00280130bba 0x177c007800701d1 0x98c0828008800f) (w 0x16f424a87af004e 0x2a402d85710b2a 0x12b400384df070e 0x175c2f18159081e)))))) (q (q (q (q (q (w 0x179c00280130bba 0x4c0bf85dc800f 0x1e0038009800a 0x178c00380af0bad) (w 0x1ac10640078016 0x85c10f400f842e 0xea012c08b000e 0xac2d44027800e)) (q (w 0x85c013835908e6 0x240028461000e 0x9e2f1840d00ba 0x1eec014c11508bd) (w 0x240028359065a 0xae2015c5e300ba 0x140108263001e 0xac00382170012))) (q (q (w 0x8a007c05d004e 0x1ebc40085770996 0x178c2ef87bb062a 0x25c13e8009000a) (w 0xcec1a383870042 0x17c03681a3038a 0x1240c6822f0126 0x264048820d050a)) (q (w 0x1c10b800f020a 0x3e02e8009000a 0x14b432d85210005 0x18742d485b50c5e) (w 0x178c206800f0bb6 0x1c00d85d7000a 0x1c01f87b88007 0x178c20683b308c2)))) (q (q (q (w 0x17641538003000a 0x1fc2eb40038bce 0x1c00d85e3081a 0x241c38004801f) (w 0x3140ea85de8043 0x82c153827f021a 0x8c04d861c8047 0x11840108713037e)) (q (w 0x6c2f1840d0bae 0x14d40748005000e 0x241b0835b097a 0x1cc0c0800e8043) (w 0x1c00d85d70042 0xd6c1b085550bc6 0x142f186590012 0xcec1a18028801f))) (q (q (w 0x174001800f0037 0xe643b040038012 0x242f1840d08c2 0xc542ef400f800a) (w 0x10b400786630043 0x1423080e90006 0xe2f1840d0012 0x118400786590e75)) (q (w 0xc002842f0bc6 0x113408e81dc8007 0x2400383a70366 0x3a400d81370042) (w 0x16a432d805d054e 0x16cc2b985b109c2 0x24002846108e6 0x15a007c5e3081a))))) (q (q (q (q (w 0x168c35d8447026e 0x3c1d9842f0736 0x18cc32d84e10ae6 0x11cc2d485b10b66) (w 0xa9c003840d0006 0x2400284610bc6 0x1401780250bce 0xbc25680648007)) (q (w 0x81a007c007000a 0xbc00381f506ee 0x12b405582f7000a 0x240a185e28037) (w 0x6c2f340218006 0x3a42e185df0042 0x140178033000e 0x15cc09b80528037))) (q (q (w 0x6bc1cd865b09c2 0x10342d485b10b66 0xd9438480630356 0x10bc00785e708c2) (w 0xc00485e30036 0xe00380050026 0xb400140058776 0x263d08002800f)) (q (w 0x52007c0eb0005 0x5040014013800a 0x16002800c802b 0x117a000c0010005) (w 0x175a001c00f002a 0x362ee80018002 0x30409983f90011 0x3c22d81c108be)))) (q (q (q (w 0x1a001c003001a 0x1e019800301da 0x13ac2ed80a70245 0x1e41b28197017a) (w 0x360ab81fc8013 0xa007c01d0005 0x1f4006401581de 0x6e00385de801b)) (q (w 0x5fc00180070085 0x1042838012803b 0xc5c0bb81750a3e 0x25c108819f012a) (w 0x170c2ec834305ae 0x7400b80ad011a 0x4e001801b0bae 0x4e009801d009d))) (q (q (w 0x177c2ec8343011d 0x1c01980030b86 0xb0405a804c8037 0x73c04a85270062) (w 0x177c18a871905ae 0x7c20980070b86 0x16bc2a6845d0676 0x16cc2b985b109c2)) (q (w 0x5c00785db087a 0xc009801d0036 0x77c2f3400f8066 0x3e007801d002e) (w 0x136c313812905c1 0xce42b285610a42 0x6a40d6830b0702 0x25c1a0818f0342))))))) (q (q (q (w 0x170c2ef85d905ae 0xc72010c0030bae 0x7400f80b1008e 0x3c03081350026) (w 0x3c09a80610042 0x3e00e8017000e 0xcec00780090bad 0x7400b801b08ba)) (q (w 0xb5c04e879c8013 0x1c00485c7062a 0x117419d800f06ca 0xc00e80170036) (w 0x1e400a40098066 0x177c2ec805d0226 0x4e00785d7000e 0x15b40028363073d))) (q (q (w 0x13042a4879b0a96 0x4400681fd02a2 0xcc2e1811300f2 0xcac02885db0a42) (w 0xb5c052838101fe 0x179c2ef8019062a 0x2400785d7000e 0x4c22e833b003e)) (q (w 0x5fc001801d002e 0x2c00085dd0016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h20 h28 h30 h52 h56 h58 h59 h60 h64 h73 h84 h92 h105 h107 h109 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u43 := (R (R (R Z3991 u20 20) u84 84) u107 107)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2461125 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1335 u89 89) u92 92),Z2753,Z4112⟩,⟨Z478,Z1579,Z3200,Z478⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),Z3469,(R u71 Z748 71)⟩,⟨Z961,Z2382,Z3783,Z961⟩⟩,⟨⟨Z156,Z1447,Z2797,Z156⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),Z1598,(R (R Z3263 u123 123) u125 125),(R (R (R Z541 u67 67) u73 73) u107 107)⟩,⟨Z778,(R (R Z2061 u103 103) u120 120),Z3570,Z778⟩,⟨Z1121,(R Z2458 u64 64),Z3854,Z1121⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1533,(R u56 Z2869 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z609,(R Z1657 u92 92),Z3327,Z609⟩,⟨(R u1 Z821 1),(R u43 Z2232 43),Z3618,(R u1 Z821 1)⟩,⟨(R u71 Z1163 71),(R Z2566 u58 58),Z3886,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1549,(R u57 Z3106 57),(R u71 Z368 71)⟩,⟨Z701,(R Z1839 u52 52),Z3395,Z701⟩,⟨Z897,Z2343,Z3721,Z897⟩,⟨Z1222,(R (R Z2642 u113 113) u123 123),(R (R Z3992 u20 20) u84 84),Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1339 u89 89) u122 122),Z2758,Z4151⟩,⟨Z483,Z1583,(R Z3208 u125 125),Z483⟩,⟨Z762,Z1957,Z3501,Z762⟩,⟨Z1032,(R u43 Z2389 43),Z3791,Z1032⟩⟩,⟨⟨Z178,(R Z1472 u30 30),Z2806,Z178⟩,⟨Z557,Z1614,(R u124 Z3297 124),Z557⟩,⟨Z791,(R u106 (R u105 Z2148 105) 106),Z3578,Z791⟩,⟨Z1127,Z2475,Z3873,Z1127⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1537,(R (R u56 Z2883 56) u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1728,Z3337,(R (R (R Z647 u69 69) u73 73) u109 109)⟩,⟨(R u65 Z843 65),(R u106 Z2264 106),Z3641,(R u65 Z843 65)⟩,⟨(R u71 Z1172 71),(R (R Z2589 u113 113) u122 122),(R (R Z3960 u20 20) u84 84),(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z392 1),Z1556,(R u57 Z3116 57),(R u1 Z392 1)⟩,⟨(R u7 Z713 7),Z1850,Z3432,(R u7 Z713 7)⟩,⟨Z909,(R Z2351 u42 42),Z3746,Z909⟩,⟨(R u57 Z1242 57),Z2676,(R (R Z3998 u20 20) u84 84),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1365 u28 28) u59 59),(R u56 Z2767 56),(R u1 Z43 1)⟩,⟨Z493,Z1588,(R (R Z3232 u59 59) u64 64),Z493⟩,⟨Z770,(R u56 Z2025 56),Z3531,Z770⟩,⟨Z1056,Z2418,Z3826,Z1056⟩⟩,⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z1498 u89 89) u125 125),(R u56 Z2813 56),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z572 u28 28),(R (R Z1630 u30 30) u64 64),(R u124 Z3309 124),(R Z572 u28 28)⟩,⟨Z798,(R u43 Z2175 43),Z3593,Z798⟩,⟨(R u7 Z1137 7),Z2487,Z3877,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1541,(R u57 Z2925 57),(R u7 Z342 7)⟩,⟨(R Z673 u30 30),(R u106 Z1756 106),Z3353,(R Z673 u30 30)⟩,⟨Z869,(R u124 Z2269 124),Z3660,Z869⟩,⟨(R u56 Z1186 56),Z2594,Z3975,(R u56 Z1186 56)⟩⟩,⟨⟨Z441,Z1560,Z3158,Z441⟩,⟨(R u7 Z720 7),Z1868,Z3437,(R u7 Z720 7)⟩,⟨(R Z916 u84 84),(R u106 Z2368 106),Z3760,(R Z916 u84 84)⟩,⟨(R u57 Z1250 57),(R u37 Z2703 37),Z4019,(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2784,(R u65 Z69 65)⟩,⟨(R u43 Z506 43),Z1592,Z3246,(R u43 Z506 43)⟩,⟨Z774,(R u56 Z2030 56),Z3564,Z774⟩,⟨Z1089,Z2437,Z3830,Z1089⟩⟩,⟨⟨Z287,Z1529,(R (R Z2855 u103 103) u120 120),Z287⟩,⟨(R Z598 u92 92),(R Z1653 u92 92),Z3321,(R Z598 u92 92)⟩,⟨Z808,(R (R u43 Z2195 43) u59 59),Z3614,Z808⟩,⟨(R u7 Z1145 7),(R u57 Z2499 57),Z3881,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z363 71),Z1545,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u71 Z363 71)⟩,⟨Z680,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3384,Z680⟩,⟨Z882,Z2329,Z3670,Z882⟩,⟨(R u56 Z1198 56),(R (R Z2618 u52 52) u59 59),(R (R Z3982 u20 20) u84 84),(R u56 Z1198 56)⟩⟩,⟨⟨Z452,Z1568,(R (R Z3182 u30 30) u64 64),Z452⟩,⟨(R u71 Z739 71),Z1905,Z3449,(R u71 Z739 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R u106 Z2373 106),Z3775,(R (R Z938 u3 3) u20 20)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2729 101),Z4048,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R Z1336 u89 89) u92 92) u122 122),(R u56 Z2754 56),Z4113⟩,⟨(R u106 Z479 106),Z1580,(R (R Z3205 u122 122) u125 125),(R u106 Z479 106)⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),Z3488,(R u71 Z751 71)⟩,⟨(R (R Z964 u67 67) u84 84),(R u43 Z2383 43),Z3784,(R (R Z964 u67 67) u84 84)⟩⟩,⟨⟨Z159,Z1461,Z2798,Z159⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),Z1603,(R u124 Z3291 124),(R (R (R Z545 u67 67) u73 73) u107 107)⟩,⟨Z780,(R u106 (R u105 Z2144 105) 106),Z3572,Z780⟩,⟨Z1123,(R Z2459 u64 64),Z3861,Z1123⟩⟩,⟨⟨(R u71 Z320 71),Z1534,(R u56 Z2875 56),(R u71 Z320 71)⟩,⟨(R Z621 u5 5),(R Z1658 u92 92),Z3328,(R Z621 u5 5)⟩,⟨(R u1 Z823 1),Z2241,Z3619,(R u1 Z823 1)⟩,⟨(R u71 Z1167 71),(R (R Z2567 u52 52) u58 58),(R (R Z3940 u20 20) u84 84),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1553,(R u57 Z3110 57),(R u71 Z370 71)⟩,⟨Z702,(R Z1841 u52 52),Z3410,Z702⟩,⟨Z899,Z2344,Z3722,Z899⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z2644 u113 113) u123 123),(R (R Z3993 u20 20) u84 84),(R (R Z1231 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1341,Z2760,Z4152⟩,⟨(R u106 Z484 106),Z1584,(R (R Z3209 u122 122) u125 125),(R u106 Z484 106)⟩,⟨Z764,Z2011,Z3519,Z764⟩,⟨(R Z1046 u5 5),Z2392,Z3805,(R Z1046 u5 5)⟩⟩,⟨⟨Z185,(R (R Z1495 u89 89) u125 125),(R u56 Z2807 56),Z185⟩,⟨(R Z567 u28 28),(R (R Z1627 u28 28) u30 30),(R u124 Z3302 124),(R Z567 u28 28)⟩,⟨Z795,(R u106 (R u105 Z2152 105) 106),Z3579,Z795⟩,⟨Z1128,Z2482,Z3874,Z1128⟩⟩,⟨⟨Z334,Z1538,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z334⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R (R Z1737 u33 33) u42 42),Z3339,(R (R (R Z651 u69 69) u73 73) u109 109)⟩,⟨(R u65 Z849 65),(R u124 (R u106 Z2265 106) 124),Z3652,(R u65 Z849 65)⟩,⟨(R u71 Z1174 71),(R (R Z2591 u113 113) u122 122),Z3961,(R u71 Z1174 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1557,(R u57 Z3117 57),(R u1 Z398 1)⟩,⟨(R u7 Z714 7),Z1860,Z3433,(R u7 Z714 7)⟩,⟨Z910,(R Z2354 u42 42),Z3756,Z910⟩,⟨(R u57 Z1244 57),(R u124 Z2681 124),Z4000,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1366 u28 28) u59 59),(R u56 Z2768 56),(R u65 Z63 65)⟩,⟨(R u43 Z497 43),Z1589,(R (R Z3233 u59 59) u64 64),(R u43 Z497 43)⟩,⟨Z771,Z2026,Z3534,Z771⟩,⟨Z1058,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3827,Z1058⟩⟩,⟨⟨Z264,(R (R Z1499 u89 89) u125 125),(R u56 Z2815 56),Z264⟩,⟨Z594,(R (R Z1631 u28 28) u64 64),(R Z3314 u120 120),Z594⟩,⟨Z799,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3596,Z799⟩,⟨(R u7 Z1139 7),(R u57 Z2490 57),Z3878,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1542,(R u57 Z2927 57),(R u7 Z344 7)⟩,⟨(R Z675 u30 30),Z1757,Z3372,(R Z675 u30 30)⟩,⟨Z871,(R u37 Z2278 37),Z3663,Z871⟩,⟨(R u56 Z1191 56),Z2607,Z3978,(R u56 Z1191 56)⟩⟩,⟨⟨Z443,Z1562,(R (R Z3179 u58 58) u64 64),Z443⟩,⟨(R u7 Z722 7),Z1870,Z3439,(R u7 Z722 7)⟩,⟨Z917,Z2369,Z3762,Z917⟩,⟨(R u57 Z1251 57),(R u37 Z2710 37),Z4034,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2786,(R u65 Z71 65)⟩,⟨(R u43 Z509 43),Z1594,(R (R Z3258 u123 123) u125 125),(R u43 Z509 43)⟩,⟨Z775,(R u56 Z2031 56),Z3566,Z775⟩,⟨(R Z1098 u30 30),Z2440,Z3832,(R Z1098 u30 30)⟩⟩,⟨⟨Z290,Z1530,(R (R Z2856 u103 103) u120 120),Z290⟩,⟨Z599,(R Z1654 u92 92),Z3322,Z599⟩,⟨Z811,Z2223,Z3615,Z811⟩,⟨(R u7 Z1146 7),Z2541,Z3882,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z365 71),Z1546,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u71 Z365 71)⟩,⟨Z682,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3385,Z682⟩,⟨Z884,Z2332,Z3716,Z884⟩,⟨(R u56 Z1202 56),(R (R Z2619 u52 52) u59 59),(R (R Z3983 u20 20) u84 84),(R u56 Z1202 56)⟩⟩,⟨⟨Z454,Z1569,(R (R Z3183 u30 30) u58 58),Z454⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),Z3452,(R u71 Z742 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R u106 Z2374 106),Z3776,(R (R Z940 u3 3) u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2736 101),Z4072,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u56 Z2755 56),Z4147⟩,⟨(R u106 Z481 106),Z1581,(R (R Z3206 u122 122) u125 125),(R u106 Z481 106)⟩,⟨Z758,(R u101 Z1938 101),Z3491,Z758⟩,⟨(R (R Z966 u67 67) u84 84),Z2385,Z3787,(R (R Z966 u67 67) u84 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R Z1469 u30 30),Z2799,(R (R Z162 u3 3) u20 20)⟩,⟨Z546,Z1604,Z3294,Z546⟩,⟨Z785,(R u106 (R u105 Z2145 105) 106),Z3574,Z785⟩,⟨Z1124,(R Z2460 u64 64),Z3866,Z1124⟩⟩,⟨⟨(R u71 Z321 71),Z1535,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u71 Z321 71)⟩,⟨(R Z625 u5 5),Z1712,Z3331,(R Z625 u5 5)⟩,⟨(R u1 Z830 1),(R u124 (R u106 Z2261 106) 124),Z3620,(R u1 Z830 1)⟩,⟨(R u71 Z1169 71),Z2580,Z3945,(R u71 Z1169 71)⟩⟩,⟨⟨Z386,Z1554,(R u57 Z3111 57),Z386⟩,⟨Z704,(R Z1843 u52 52),Z3412,Z704⟩,⟨Z907,Z2345,Z3724,Z907⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z2646 u113 113) u123 123),(R (R Z3994 u20 20) u84 84),(R (R Z1233 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1363 u28 28) u59 59),(R u56 Z2764 56),Z4153⟩,⟨(R u106 Z485 106),Z1585,Z3211,(R u106 Z485 106)⟩,⟨Z765,Z2022,Z3524,Z765⟩,⟨Z1051,(R u43 Z2394 43),Z3820,Z1051⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z1496 u89 89) u125 125),(R u56 Z2808 56),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z569 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u124 Z3303 124),(R Z569 u28 28)⟩,⟨Z796,(R u106 Z2156 106),Z3589,Z796⟩,⟨(R u7 Z1132 7),Z2483,Z3875,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1539,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u7 Z340 7)⟩,⟨Z652,(R u106 Z1752 106),Z3341,Z652⟩,⟨(R (R Z859 u89 89) u113 113),(R u124 Z2266 124),Z3654,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1175 71),(R (R Z2592 u113 113) u122 122),Z3973,(R u71 Z1175 71)⟩⟩,⟨⟨(R Z410 u41 41),Z1558,(R u57 Z3118 57),(R Z410 u41 41)⟩,⟨(R u7 Z716 7),Z1865,Z3434,(R u7 Z716 7)⟩,⟨(R Z912 u84 84),(R u106 Z2366 106),Z3758,(R Z912 u84 84)⟩,⟨(R u57 Z1245 57),(R u124 Z2687 124),Z4012,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1384,Z2770,(R u65 Z64 65)⟩,⟨(R u43 Z500 43),Z1590,(R (R Z3234 u59 59) u64 64),(R u43 Z500 43)⟩,⟨Z772,(R u56 Z2028 56),Z3545,Z772⟩,⟨(R Z1072 u69 69),(R (R (R Z2434 u103 103) u107 107) u109 109),Z3828,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z270 u5 5),Z1527,(R Z2832 u39 39),(R Z270 u5 5)⟩,⟨(R Z595 u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3317,(R Z595 u92 92)⟩,⟨Z800,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3610,Z800⟩,⟨(R u7 Z1141 7),(R u57 Z2493 57),Z3879,(R u7 Z1141 7)⟩⟩,⟨⟨Z360,Z1543,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z360⟩,⟨(R Z678 u30 30),(R u106 Z1758 106),Z3380,(R Z678 u30 30)⟩,⟨Z873,(R u37 Z2285 37),Z3665,Z873⟩,⟨Z1196,(R (R Z2615 u52 52) u59 59),(R (R Z3980 u20 20) u84 84),Z1196⟩⟩,⟨⟨Z446,Z1563,(R (R (R Z3180 u30 30) u58 58) u64 64),Z446⟩,⟨(R u7 Z725 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3443,(R u7 Z725 7)⟩,⟨Z932,Z2371,Z3763,Z932⟩,⟨(R u57 Z1254 57),(R u37 Z2716 37),Z4035,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2788,Z87⟩,⟨(R u43 Z512 43),Z1595,(R (R Z3259 u123 123) u125 125),(R u43 Z512 43)⟩,⟨Z776,Z2055,Z3568,Z776⟩,⟨Z1105,(R Z2456 u64 64),Z3833,Z1105⟩⟩,⟨⟨Z293,Z1531,(R (R Z2857 u103 103) u120 120),Z293⟩,⟨Z602,(R Z1655 u92 92),Z3324,Z602⟩,⟨(R u1 Z814 1),(R u43 Z2228 43),Z3616,(R u1 Z814 1)⟩,⟨(R u7 Z1148 7),(R (R Z2562 u52 52) u58 58),Z3883,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1547,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u71 Z366 71)⟩,⟨Z688,Z1822,Z3386,Z688⟩,⟨(R Z887 u20 20),Z2333,Z3718,(R Z887 u20 20)⟩,⟨(R Z1203 u20 20),Z2627,(R (R Z3984 u20 20) u84 84),(R Z1203 u20 20)⟩⟩,⟨⟨Z457,Z1572,(R (R (R Z3184 u30 30) u58 58) u64 64),Z457⟩,⟨(R u71 Z745 71),(R u37 Z1913 37),Z3456,(R u71 Z745 71)⟩,⟨Z954,Z2375,Z3778,Z954⟩,⟨(R (R Z1313 u30 30) u58 58),(R u101 Z2742 101),Z4107,(R (R Z1313 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u56 Z2757 56),Z4148⟩,⟨(R u106 Z482 106),Z1582,(R (R Z3207 u122 122) u125 125),(R u106 Z482 106)⟩,⟨Z761,(R u101 Z1939 101),Z3495,Z761⟩,⟨Z1023,(R u43 Z2388 43),Z3789,Z1023⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1470 u30 30),(R Z2802 u120 120),(R (R Z164 u3 3) u20 20)⟩,⟨Z547,Z1606,(R u124 Z3296 124),Z547⟩,⟨Z787,(R u106 (R u105 Z2147 105) 106),Z3575,Z787⟩,⟨Z1126,(R Z2461 u64 64),Z3868,Z1126⟩⟩,⟨⟨(R u71 Z330 71),Z1536,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u71 Z330 71)⟩,⟨Z628,Z1724,Z3333,Z628⟩,⟨(R u65 Z840 65),(R u124 (R u106 Z2263 106) 124),Z3633,(R u65 Z840 65)⟩,⟨(R u71 Z1171 71),(R (R Z2588 u113 113) u122 122),Z3948,(R u71 Z1171 71)⟩⟩,⟨⟨(R u1 Z389 1),Z1555,(R u57 Z3112 57),(R u1 Z389 1)⟩,⟨(R u7 Z707 7),(R Z1844 u52 52),Z3415,(R u7 Z707 7)⟩,⟨Z908,Z2349,Z3743,Z908⟩,⟨(R u57 Z1239 57),(R u124 Z2675 124),(R (R Z3997 u20 20) u84 84),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1364 u28 28) u59 59),(R u56 Z2766 56),(R u1 Z41 1)⟩,⟨(R u106 Z486 106),Z1586,Z3231,(R u106 Z486 106)⟩,⟨Z768,(R u56 Z2023 56),Z3525,Z768⟩,⟨Z1054,(R u43 Z2401 43),Z3823,Z1054⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R Z1497 u125 125),(R u56 Z2811 56),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z571 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3306,(R Z571 u28 28)⟩,⟨Z797,(R (R u106 Z2169 106) u122 122),Z3591,Z797⟩,⟨(R u7 Z1135 7),Z2484,Z3876,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1540,(R u57 Z2923 57),(R u7 Z341 7)⟩,⟨Z665,(R u106 Z1755 106),Z3351,Z665⟩,⟨Z864,(R u124 Z2268 124),Z3656,Z864⟩,⟨Z1182,(R Z2593 u122 122),Z3974,Z1182⟩⟩,⟨⟨Z440,Z1559,(R u57 Z3123 57),Z440⟩,⟨(R u7 Z719 7),Z1866,Z3436,(R u7 Z719 7)⟩,⟨(R Z913 u84 84),(R u106 Z2367 106),Z3759,(R Z913 u84 84)⟩,⟨(R u57 Z1248 57),(R (R Z2696 u84 84) u120 120),Z4017,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1388 u89 89) u92 92),Z2771,(R u65 Z65 65)⟩,⟨(R u43 Z503 43),Z1591,(R (R Z3236 u59 59) u64 64),(R u43 Z503 43)⟩,⟨Z773,Z2029,Z3563,Z773⟩,⟨Z1076,Z2435,Z3829,Z1076⟩⟩,⟨⟨(R Z272 u5 5),Z1528,(R (R Z2853 u103 103) u120 120),(R Z272 u5 5)⟩,⟨(R Z596 u92 92),Z1642,Z3319,(R Z596 u92 92)⟩,⟨Z802,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3613,Z802⟩,⟨(R u7 Z1143 7),(R u57 Z2497 57),Z3880,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1544,(R u124 Z3095 124),(R u71 Z361 71)⟩,⟨Z679,(R u43 Z1773 43),Z3382,Z679⟩,⟨Z881,(R u37 Z2291 37),Z3666,Z881⟩,⟨(R u56 Z1197 56),(R (R Z2616 u52 52) u59 59),(R (R Z3981 u20 20) u84 84),(R u56 Z1197 56)⟩⟩,⟨⟨Z451,Z1566,(R (R (R Z3181 u30 30) u58 58) u64 64),Z451⟩,⟨(R u71 Z736 71),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z3446,(R u71 Z736 71)⟩,⟨Z935,(R u106 Z2372 106),Z3764,Z935⟩,⟨Z1288,Z2722,Z4044,Z1288⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1393 u89 89) u123 123),Z2796,Z141⟩,⟨Z525,Z1597,(R (R Z3260 u123 123) u125 125),Z525⟩,⟨Z777,(R (R Z2058 u103 103) u120 120),Z3569,Z777⟩,⟨Z1120,Z2457,Z3837,Z1120⟩⟩,⟨⟨(R Z296 u69 69),Z1532,(R u56 Z2863 56),(R Z296 u69 69)⟩,⟨Z605,Z1656,Z3325,Z605⟩,⟨(R u1 Z817 1),(R u43 Z2230 43),Z3617,(R u1 Z817 1)⟩,⟨(R u7 Z1149 7),(R (R Z2563 u52 52) u58 58),Z3885,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1548,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u71 Z367 71)⟩,⟨Z700,Z1831,Z3388,Z700⟩,⟨Z895,Z2339,Z3719,Z895⟩,⟨Z1210,(R (R Z2641 u113 113) u123 123),(R (R Z3987 u20 20) u84 84),Z1210⟩⟩,⟨⟨(R Z462 u42 42),Z1574,Z3199,(R Z462 u42 42)⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),Z3458,(R u71 Z746 71)⟩,⟨Z958,(R Z2379 u109 109),Z3780,Z958⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2748 u113 113) u125 125),Z4108,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
