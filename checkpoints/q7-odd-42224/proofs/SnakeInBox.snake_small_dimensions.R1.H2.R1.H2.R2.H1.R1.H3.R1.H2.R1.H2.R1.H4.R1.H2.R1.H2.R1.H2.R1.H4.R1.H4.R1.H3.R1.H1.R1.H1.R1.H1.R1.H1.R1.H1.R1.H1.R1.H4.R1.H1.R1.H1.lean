import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2076739 : Store4 := (node (node (node (node (node (lf 155653) (lf 1044931881915957412) (lf 53332555767837) (lf 3440993)) (node (lf 11879587985) (lf 3959857203) (lf 16040960235) (lf 123156577386536)) (node (lf 119307280507029) (lf 106115691405495) (lf 16846119099) (lf 119307280507029)) (node (lf 106113677910173) (lf 6510223437) (lf 3277083) (lf 106113677910173))) (node (node (lf 10000343173) (lf 1053937981860438178) (lf 121510330736797) (lf 3539313)) (node (lf 15944596496389) (lf 1387137825643986964) (lf 909359) (lf 116560312827956)) (node (lf 1286173) (lf 1441187619047604256) (lf 7986733119) (lf 1286173)) (node (lf 2885984291) (lf 51132995510293) (lf 3309867) (lf 2885984291))) (node (node (lf 84122371432581) (lf 11879702695) (lf 12986944728738332016672) (lf 3441023)) (node (lf 117108525703317) (lf 104465887019174) (lf 1007699) (lf 116561118134336)) (node (lf 2214846487) (lf 14228750533) (lf 3285391) (lf 2214846487)) (node (lf 95119098552483) (lf 122060287918230) (lf 3391803) (lf 95119098552483))) (node (node (lf 385041) (lf 35737416572945) (lf 127008828350631) (lf 94568469331996)) (node (lf 10268893331) (lf 1126004372998078618) (lf 2097384) (lf 10268893331)) (node (lf 1318945) (lf 15705260236) (lf 3326223) (lf 1318945)) (node (lf 100617059377319) (lf 15101272217) (lf 3457353) (lf 100617059377319)))) (node (node (node (lf 1335429) (lf 1400875) (lf 68725718556749) (lf 3539297)) (node (lf 1812111379) (lf 3959840803) (lf 1941613) (lf 98967589650476)) (node (lf 972865490711134344) (lf 106115691372703) (lf 208915598884972) (lf 972865490711134344)) (node (lf 88521223381137) (lf 6510223377) (lf 3522845) (lf 88521223381137))) (node (node (lf 13221601413) (lf 90673421184014633310388236) (lf 1826911) (lf 3187075)) (node (lf 46730922074117) (lf 169328347742228) (lf 7449976937) (lf 138550545711156)) (node (lf 121506840682651) (lf 141300197744801) (lf 1720442135784439870) (lf 121506840682651)) (node (lf 11476967587) (lf 12544200348022960848916) (lf 3391797) (lf 11476967587))) (node (node (lf 83572548509828) (lf 12819226795) (lf 9445746397716005191840) (lf 92369177608216)) (node (lf 99516339626117) (lf 855784546461073558) (lf 13651140118577370775602) (lf 138551351017536)) (node (lf 6375596059) (lf 1884359) (lf 3449251) (lf 6375596059)) (node (lf 95119098552453) (lf 1777753) (lf 3408193) (lf 95119098552453))) (node (node (lf 1433759) (lf 97318524526761) (lf 1071983720075411622) (lf 105563585773596)) (node (lf 100615985488019) (lf 1564735) (lf 1024123) (lf 100615985488019)) (node (lf 53330676293663) (lf 7315529805) (lf 3211543) (lf 53330676293663)) (node (lf 127005875364007) (lf 8255135771) (lf 3260747) (lf 127005875364007)))) (node (node (node (lf 872488965) (lf 10994520702001000833058) (lf 139103053766869) (lf 3391851)) (node (lf 14161191059) (lf 12148170915) (lf 8389500973) (lf 116559775957036)) (node (lf 32437539397651) (lf 864796144299327646) (lf 1153060609606910172) (lf 32437539397651)) (node (lf 123705863938193) (lf 5704933395) (lf 3227943) (lf 123705863938193))) (node (node (lf 7231862348606289805445) (lf 792728653582860428) (lf 15101321375) (lf 3416479)) (node (lf 86321931657363) (lf 99517749035156) (lf 1657385143260479536) (lf 1490998)) (node (lf 121506840682637) (lf 140750441922720) (lf 17249050817) (lf 121506840682637)) (node (lf 8338730055520019054755) (lf 990910679573217428) (lf 3522869) (lf 8338730055520019054755))) (node (node (lf 24740957888517) (lf 8781505959783715651750) (lf 6913024035) (lf 102264782405656)) (node (lf 6641530511650192507012) (lf 11585104751532957909018) (lf 1859795) (lf 138552693194836)) (node (lf 12819112095) (lf 12101532535097922191368) (lf 3178765) (lf 12819112095)) (node (lf 1368103) (lf 6510288921) (lf 3522881) (lf 1368103))) (node (node (lf 5435957261) (lf 97318390276241) (lf 860201) (lf 126454307012636)) (node (lf 1253401) (lf 35738356211759) (lf 1007723) (lf 1253401)) (node (lf 53328528777233) (lf 15906513101) (lf 3375385) (lf 53328528777233)) (node (lf 26940786663461) (lf 9224371956933029675162) (lf 3490133) (lf 26940786663461)))) (node (node (node (lf 4630618117) (lf 129204361732267) (lf 123709890928797) (lf 3441009)) (node (lf 29138736029715) (lf 12282388627) (lf 130307833036972) (lf 138550008840236)) (node (lf 102814874558611) (lf 1581121) (lf 140754468831452) (lf 102814874558611)) (node (lf 8264866511433774596240) (lf 1794259) (lf 3457321) (lf 8264866511433774596240))) (node (node (lf 22541666230281) (lf 3288719399) (lf 53332689952801) (lf 3539325)) (node (lf 117108525670547) (lf 11437260579116744491030) (lf 1007735) (lf 116560715481146)) (node (lf 990879889489084556) (lf 5704884293) (lf 3162371) (lf 990879889489084556)) (node (lf 29140078370853) (lf 14564352199) (lf 3473719) (lf 29140078370853))) (node (node (lf 95118293082253) (lf 4362477615) (lf 1892455) (lf 1245208)) (node (lf 30238247673875) (lf 105015911276699) (lf 974951) (lf 1884262)) (node (lf 14966579355) (lf 181426532859980) (lf 3211535) (lf 14966579355)) (node (lf 10847144907794660253730) (lf 15101272217) (lf 3342663) (lf 10847144907794660253730))) (node (node (lf 3288604689) (lf 864788446912544912) (lf 7449976939) (lf 100066832859176)) (node (lf 10330573015638421454868) (lf 34638576148527) (lf 16980599019) (lf 10330573015638421454868)) (node (lf 53330676293657) (lf 15906611405) (lf 3490073) (lf 53330676293657)) (node (lf 10920940892388331929608) (lf 68725718605909) (lf 3318163) (lf 10920940892388331929608))))) (node (node (node (node (lf 286739) (lf 1044928033423917192) (lf 68725987057741) (lf 3473761)) (node (lf 7674638256168252833928) (lf 3557187619) (lf 15906726059) (lf 1376296)) (node (lf 7969714099905612644488) (lf 106115691405487) (lf 1135045110511911098) (lf 7969714099905612644488)) (node (lf 123705863954589) (lf 5436448785) (lf 3326235) (lf 123705863954589))) (node (node (lf 11074084997) (lf 1053944579064430763) (lf 139103053717661) (lf 3359091)) (node (lf 29139004497941) (lf 169328347856932) (lf 16040935654) (lf 123157382692916)) (node (lf 10478164982626875818004) (lf 1441187619047604256) (lf 7449862207) (lf 10478164982626875818004)) (node (lf 2886000675) (lf 12544200349672429731908) (lf 3326251) (lf 2886000675))) (node (node (lf 92918464454789) (lf 12819243183) (lf 12986944727638820388896) (lf 3473791)) (node (lf 99516071190661) (lf 104465887019158) (lf 1007667) (lf 123158187999296)) (node (lf 4228128799) (lf 13691822212) (lf 3293443) (lf 4228128799)) (node (lf 99517145063587) (lf 118761350283414) (lf 3522875) (lf 99517145063587))) (node (node (lf 148437157003280) (lf 4362477609) (lf 1071984270166999206) (lf 98966515908636)) (node (lf 100615985504407) (lf 1126004372998013082) (lf 2097368) (lf 100615985504407)) (node (lf 35736342749213) (lf 1679437) (lf 3408145) (lf 35736342749213)) (node (lf 127005875314855) (lf 6376104027) (lf 3539273) (lf 127005875314855)))) (node (node (node (lf 1335443) (lf 32438747504683) (lf 51132995575837) (lf 3424615)) (node (lf 1812127763) (lf 3959840787) (lf 8389501035) (lf 100067101294636)) (node (lf 972865490711117960) (lf 105015911309487) (lf 208915598884956) (lf 972865490711117960)) (node (lf 106113677893785) (lf 15034097868) (lf 3178785) (lf 106113677893785))) (node (node (lf 11074183301) (lf 11068532859376786243596) (lf 6510338139) (lf 3219847)) (node (lf 46732801155093) (lf 12148162724) (lf 7449976913) (lf 102266795671606)) (node (lf 121506572230805) (lf 141300197630113) (lf 1720442135247568958) (lf 121506572230805)) (node (lf 15235063971) (lf 12544200349672429617172) (lf 3424565) (lf 15235063971))) (node (node (lf 92368641532036) (lf 12819226791) (lf 9445746397716005126304) (lf 94568200896536)) (node (lf 117108525670533) (lf 1531963) (lf 2056419) (lf 123159530176596)) (node (lf 6375596055) (lf 7047094341) (lf 3482023) (lf 6375596055)) (node (lf 99517145063557) (lf 6510288981) (lf 3440961) (lf 99517145063557))) (node (node (lf 11678236816) (lf 106114751783085) (lf 1908841) (lf 116558702215196)) (node (lf 12282159251) (lf 35738356244535) (lf 8389615723) (lf 12282159251)) (node (lf 35736342732825) (lf 5436448781) (lf 3227927) (lf 35736342732825)) (node (lf 1035923583082487970) (lf 14967087323) (lf 3342667) (lf 1035923583082487970)))) (node (node (node (lf 2483101701) (lf 10994736874783114616866) (lf 121510733455517) (lf 3285391)) (node (lf 10403111059) (lf 12148170899) (lf 7315497005) (lf 123156845821996)) (node (lf 50031738724379) (lf 864796144299262110) (lf 140754468946156) (lf 50031738724379)) (node (lf 123708011454621) (lf 1745107) (lf 3260711) (lf 123708011454621))) (node (node (lf 1122313) (lf 1062946280693907596) (lf 123160269373598) (lf 3441021)) (node (lf 99516071190675) (lf 12148048020) (lf 1657385143260282928) (lf 126456051843126)) (node (lf 720662262378037388) (lf 1153027620231053472) (lf 141304224555201) (lf 720662262378037388)) (node (lf 1351717) (lf 972894631594852500) (lf 3359031) (lf 1351717))) (node (node (lf 9887797112474236461060) (lf 1450033) (lf 15772475619) (lf 105563317338136)) (node (lf 7822122132367603810436) (lf 11585104751532957843482) (lf 1859763) (lf 1835104)) (node (lf 14966595743) (lf 12101532535098593296392) (lf 3244301) (lf 14966595743)) (node (lf 30239321546787) (lf 1777877) (lf 3547567) (lf 30239321546787))) (node (node (lf 2214731785) (lf 106114751766673) (lf 15638257833) (lf 138548935098396)) (node (lf 18143619768341) (lf 4362592311) (lf 1007707) (lf 18143619768341)) (node (lf 53330676293661) (lf 14832738501) (lf 3408153) (lf 53330676293661)) (node (lf 10920688686960707141640) (lf 1810525) (lf 3539285) (lf 10920688686960707141640)))) (node (node (node (lf 2483200005) (lf 102815948431523) (lf 139103322218701) (lf 3457393)) (node (lf 46730922074131) (lf 12550824099) (lf 1957999) (lf 100067638165556)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 8255299679) (lf 120409073885339)) (node (lf 8265006124671624773776) (lf 1728659) (lf 3522857) (lf 8265006124671624773776))) (node (node (lf 1677860873) (lf 7449468971) (lf 12986944728738600517712) (lf 3359103)) (node (lf 117110136283283) (lf 11437512784544503578662) (lf 974931) (lf 123157785346106)) (node (lf 990878240020267148) (lf 5704818693) (lf 3195139) (lf 990878240020267148)) (node (lf 24741763391493) (lf 14564352151) (lf 3506487) (lf 24741763391493))) (node (node (lf 95118293049477) (lf 35737416605737) (lf 108203214782563847118798886) (lf 126454038577176)) (node (lf 30238650343447) (lf 138001528610971) (lf 974903) (lf 2064508)) (node (lf 12819095703) (lf 1794253) (lf 3244303) (lf 12819095703)) (node (lf 10847144912193109418018) (lf 1777817) (lf 3375433) (lf 10847144912193109418018))) (node (node (lf 5436219409) (lf 864788446912512144) (lf 7315742763) (lf 102265856147496)) (node (lf 10330573011789929414664) (lf 4228341815) (lf 16980599003) (lf 10330573011789929414664)) (node (lf 53330676293649) (lf 14832738445) (lf 3522841) (lf 53330676293649)) (node (lf 10920940892388331913224) (lf 68725718605853) (lf 3342687) (lf 10920940892388331913224))))) (node (node (node (node (lf 141839281831940) (lf 1044931881915957384) (lf 53332555702301) (lf 3490145)) (node (lf 1204243) (lf 3557187603) (lf 15772442795) (lf 126455112319016)) (node (lf 972865490711134356) (lf 106115691405471) (lf 2072701) (lf 972865490711134356)) (node (lf 106113677910169) (lf 794705) (lf 3391773) (lf 106113677910169))) (node (node (lf 13221568645) (lf 1417261) (lf 139103053652125) (lf 3252619)) (node (lf 46731190542357) (lf 169328347856916) (lf 16040935598) (lf 1474612)) (node (lf 10478164982626875768844) (lf 175926222913568) (lf 1720442135784570974) (lf 10478164982626875768844)) (node (lf 6644129827) (lf 12544200349672429731860) (lf 3391789) (lf 6644129827))) (node (node (lf 92919001325701) (lf 16040468655) (lf 141302345490653) (lf 3539327)) (node (lf 117108257235077) (lf 100617260679318) (lf 811059) (lf 1572928)) (node (lf 6375612447) (lf 1630279) (lf 3326211) (lf 6375612447)) (node (lf 99517413499043) (lf 122060287819926) (lf 3350935) (lf 99517413499043))) (node (node (lf 1302673) (lf 3288670225) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 10671562903) (lf 1126002723126591642) (lf 1900760) (lf 10671562903)) (node (lf 35736342749209) (lf 5436448837) (lf 3457297) (lf 35736342749209)) (node (lf 127005338427555) (lf 6241869851) (lf 3195211) (lf 127005338427555)))) (node (node (node (lf 10872832132) (lf 32438613270563) (lf 68725718556701) (lf 3457383)) (node (lf 10134659219) (lf 12282405043) (lf 68726792478765) (lf 102266124582956)) (node (lf 1269787) (lf 105015911309471) (lf 1711436586065690716) (lf 1269787)) (node (lf 123705863938201) (lf 1728595) (lf 3211553) (lf 123705863938201))) (node (node (lf 13221666949) (lf 130303739125925) (lf 6510338079) (lf 3375485)) (node (lf 29139004465157) (lf 12148162708) (lf 7449747505) (lf 105565330604086)) (node (lf 88521223348365) (lf 106115624206496) (lf 1720439936224313406) (lf 88521223348365)) (node (lf 11476983971) (lf 121510599237781) (lf 3473717) (lf 11476983971))) (node (node (lf 1155085) (lf 16040452263) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 117110136348821) (lf 11584834533905444192282) (lf 2056403) (lf 1736788)) (node (lf 10805829787) (lf 5436383241) (lf 3514795) (lf 10805829787)) (node (lf 99517413499013) (lf 53332287332377) (lf 3473729) (lf 99517413499013))) (node (node (lf 1187857) (lf 106114751783081) (lf 860263) (lf 123155772080156)) (node (lf 12282224791) (lf 35738356244511) (lf 8389615707) (lf 12282224791)) (node (lf 53328528777241) (lf 7315497029) (lf 3277079) (lf 53328528777241)) (node (lf 1035927981531652258) (lf 14832853147) (lf 3391829) (lf 1035927981531652258)))) (node (node (node (lf 4630585349) (lf 96218878664867) (lf 139103053766813) (lf 3375473)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 139104127639725) (lf 1409068)) (node (lf 10404368998033204142098) (lf 864796144030826654) (lf 140754468946140) (lf 10404368998033204142098)) (node (lf 106113677861009) (lf 14698586323) (lf 3408169) (lf 106113677861009))) (node (node (lf 22541666164741) (lf 1062944631225090188) (lf 1843297) (lf 3473789)) (node (lf 117108257235091) (lf 1499191) (lf 1657385142991847472) (lf 138550679928886)) (node (lf 8117288054694580748428) (lf 140750441808032) (lf 17248821441) (lf 8117288054694580748428)) (node (lf 24741763391523) (lf 990909030104334484) (lf 3408183) (lf 24741763391523))) (node (node (lf 9887797121270329483268) (lf 35737416622121) (lf 15504007331) (lf 116558433779736)) (node (lf 7822230218758660702340) (lf 11585104749883086422042) (lf 1728691) (lf 126458870415456)) (node (lf 10671579287) (lf 12101532535098593280008) (lf 3326221) (lf 10671579287)) (node (lf 30239724216359) (lf 14564368537) (lf 3227973) (lf 30239724216359))) (node (node (lf 3288473609) (lf 106114751733905) (lf 15638249640) (lf 94569274638376)) (node (lf 18143619768329) (lf 4362592303) (lf 1007675) (lf 18143619768329)) (node (lf 35736342700049) (lf 15906480325) (lf 3424537) (lf 35736342700049)) (node (lf 10920940892388331929636) (lf 53332555817045) (lf 3211615) (lf 10920940892388331929636)))) (node (node (node (lf 4630814725) (lf 129205167038635) (lf 139103322218653) (lf 3482023)) (node (lf 29139004465171) (lf 12550824083) (lf 909419) (lf 102266661453876)) (node (lf 981871590655615122) (lf 175926223028272) (lf 7986864223) (lf 981871590655615122)) (node (lf 8265006124671624741008) (lf 1744981) (lf 3195179) (lf 8265006124671624741008))) (node (node (lf 2751602697) (lf 4228243495) (lf 12986944728738600517664) (lf 3383707)) (node (lf 86321931657349) (lf 11437512784544503578646) (lf 974899) (lf 1523770)) (node (lf 990879889489035404) (lf 1459212463857246212) (lf 3227907) (lf 990879889489035404)) (node (lf 29139809902597) (lf 14564253847) (lf 3522871) (lf 29139809902597))) (node (node (lf 112711552966797) (lf 3288703017) (lf 131407277777095) (lf 138548666662936)) (node (lf 1252017190694215698) (lf 855786745484361882) (lf 7986798647) (lf 138553901154406)) (node (lf 14966579351) (lf 1925325) (lf 3260687) (lf 14966579351)) (node (lf 100616656707747) (lf 15101272277) (lf 3408201) (lf 100616656707747))) (node (node (lf 82209907429036952849055752) (lf 1466419) (lf 7449960491) (lf 105564391079976)) (node (lf 10330573015638421454856) (lf 4228341807) (lf 16980598971) (lf 10330573015638421454856)) (node (lf 87045020344130017658339344) (lf 15906480269) (lf 3195163) (lf 87045020344130017658339344)) (node (lf 128104447402121) (lf 53332555767885) (lf 3375457) (lf 128104447402121))))) (node (node (node (node (lf 1204357) (lf 1044931881915941000) (lf 68725987057693) (lf 3514795)) (node (lf 1543675923) (lf 3959873587) (lf 9224444023324234498218) (lf 138549740404776)) (node (lf 972861642219094152) (lf 106115691372719) (lf 1711436586065690716) (lf 972861642219094152)) (node (lf 123708011454623) (lf 6510223377) (lf 3490077) (lf 123708011454623))) (node (node (lf 11074117765) (lf 59926403915789) (lf 8265136760400524181660) (lf 3449251)) (node (lf 29138736029701) (lf 1387137825643986964) (lf 16040902830) (lf 126455917625396)) (node (lf 88521223397525) (lf 141300197744817) (lf 1720442135784570942) (lf 88521223397525)) (node (lf 11208532131) (lf 12544182333624451366932) (lf 3375413) (lf 11208532131))) (node (node (lf 92919001391241) (lf 11745452199) (lf 141302345490593) (lf 85772107743256)) (node (lf 117110136316053) (lf 104465886920854) (lf 679987) (lf 126456722931776)) (node (lf 2080595991) (lf 21878325319) (lf 3350935) (lf 2080595991)) (node (lf 99517413531813) (lf 122059885166742) (lf 3375425) (lf 99517413531813))) (node (node (lf 1433745) (lf 4362477585) (lf 1071984270166769830) (lf 102265050841116)) (node (lf 12282175639) (lf 9224227823600260169882) (lf 2056315) (lf 12282175639)) (node (lf 53328528793625) (lf 6241787981) (lf 3490065) (lf 53328528793625)) (node (lf 127005875298467) (lf 6376087579) (lf 3244363) (lf 127005875298467)))) (node (node (node (lf 1089541) (lf 58827831877675) (lf 139103322218715) (lf 3359083)) (node (lf 10403094675) (lf 12550840499) (lf 8389501005) (lf 105564659515436)) (node (lf 32437673631771) (lf 864796144299327662) (lf 208915598770268) (lf 32437673631771)) (node (lf 106113677893777) (lf 6107603027) (lf 3178789) (lf 106113677893777))) (node (node (lf 13221798021) (lf 130303739076749) (lf 1576312652513886238) (lf 3391869)) (node (lf 46732801187861) (lf 99517749035156) (lf 1657385143260479568) (lf 123157516910646)) (node (lf 121506840682645) (lf 140750441922736) (lf 17249050849) (lf 121506840682645)) (node (lf 15235113123) (lf 990910679573217476) (lf 3506485) (lf 15235113123))) (node (node (lf 24740957921293) (lf 16040583343) (lf 7181492323) (lf 100065759117336)) (node (lf 117110136283269) (lf 11585104751532957909034) (lf 2056371) (lf 126458065109076)) (node (lf 10805829783) (lf 12101532535098593296452) (lf 3547567) (lf 10805829783)) (node (lf 774711505958748292) (lf 5973385241) (lf 3506497) (lf 774711505958748292))) (node (node (lf 1140957193) (lf 106114751766697) (lf 7047274537) (lf 1277980)) (node (lf 819742003801809042) (lf 4362592315) (lf 8389615675) (lf 819742003801809042)) (node (lf 35736342732817) (lf 7315628109) (lf 3326231) (lf 35736342732817)) (node (lf 1384489) (lf 14967070875) (lf 3424597) (lf 1384489)))) (node (node (node (lf 2483134469) (lf 102816082665643) (lf 139103322218709) (lf 3408241)) (node (lf 1220629) (lf 12282388643) (lf 139104127393965) (lf 126455380754476)) (node (lf 102815008792731) (lf 860289795624386718) (lf 139105000063196) (lf 102815008792731)) (node (lf 123708011454609) (lf 14295916691) (lf 3424553) (lf 123708011454609))) (node (node (lf 1677795333) (lf 1062946280693858444) (lf 53332690051153) (lf 3506557)) (node (lf 99516339626131) (lf 30239992635415) (lf 1657384043480219696) (lf 105565599039546)) (node (lf 990879889489084564) (lf 1613893) (lf 141304157438144) (lf 990879889489084564)) (node (lf 29139809902627) (lf 990910679573102740) (lf 3424567) (lf 29139809902627))) (node (node (lf 9887797121271134789636) (lf 3288719401) (lf 15772442787) (lf 123155503644696)) (node (lf 1237015) (lf 94905178124557991190806554) (lf 137454121795762) (lf 138553498501216)) (node (lf 12819095707) (lf 745549) (lf 3162383) (lf 12819095707)) (node (lf 56628540153895) (lf 1843417) (lf 3211591) (lf 56628540153895))) (node (node (lf 5435957257) (lf 797232803100295312) (lf 1925227) (lf 98967321215016)) (node (lf 10330320810210796666888) (lf 4362592287) (lf 8255266875) (lf 10330320810210796666888)) (node (lf 53328528744465) (lf 13758931085) (lf 3473689) (lf 53328528744465)) (node (lf 10920940888539839889416) (lf 68725987057755) (lf 3277151) (lf 10920940888539839889416)))) (node (node (node (lf 9463472261) (lf 129205167022243) (lf 139103053717709) (lf 3506545)) (node (lf 46732801122323) (lf 1482805) (lf 909415) (lf 105565196386356)) (node (lf 981886983952621714) (lf 175926223028256) (lf 7986864191) (lf 981886983952621714)) (node (lf 2617548835) (lf 51132995624981) (lf 3260715) (lf 2617548835))) (node (node (lf 2751668233) (lf 7449468967) (lf 12986944728738600452128) (lf 3408255)) (node (lf 99516339658901) (lf 11437512784544503480342) (lf 1007715) (lf 138550948364346)) (node (lf 2214846491) (lf 117111747289221) (lf 3252619) (lf 2214846491)) (node (lf 10773096719422698307588) (lf 122060287918278) (lf 3359035) (lf 10773096719422698307588))) (node (node (lf 253969) (lf 4362477613) (lf 128108608413863) (lf 92369446043676)) (node (lf 1252030385236402194) (lf 1126004372998078634) (lf 17181769944) (lf 1252030385236402194)) (node (lf 14966841503) (lf 1925339) (lf 3293455) (lf 14966841503)) (node (lf 127004935774371) (lf 14564368537) (lf 3424585) (lf 127004935774371))) (node (node (lf 10805715081) (lf 3691421747) (lf 109412288176133265261609002) (lf 116559507521576)) (node (lf 10330573015638421438472) (lf 4228341791) (lf 16846250171) (lf 10330573015638421438472)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 3244315) (lf 87046200935750735069642768)) (node (lf 792726454291169416) (lf 68725987057749) (lf 3408225) (lf 792726454291169416))))))
set_option maxRecDepth 524288 in
private def p2076739 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa940c885b487e314041f84625853a0a6c006461d85060a1429f430d822e0c3416e461b84d609cc308c75500d6045c16e460f85360b92306c4cd07650ed626a83b48c0f09fc15e45f984fe0aea2f2c3d10f61171612788148a8b17142a245838b8a160a2b7c5c50add15562e2855480c717e403140058bf200122c8c6250b2115ae312856a8ba718ac2f2453b8c5614ea2abc6290aad166e2e9859a8bbf189c2ef45638c62158a2e0c6310b81156e303855a8abf18742af45e18c3a186a2b3c61d0c19159630e85e088ff18f4307847e8ac7184423f407d8ac601f22afc56500f9156e2b3807c80c7157c03145578aae018a2a1c55b00c500162a180048a8b15140024815890212923d8c4710f61161e14a85868f7b0f2c3de4813852a0b0a3cec4950f391de6143877890230a443af480f88f21492171c2e300c5203606e8785800a1e142b447f7881a1fda3a9c10d027114ee29d80048e0f025c09b45c3895e12dc24e82650e6916fe24d82508b47174c2e1458f8c7a16fa29cc0810ea506fe00281bf0a7218a42c7457f8c7a1c1a2a3c21b05bd14f627f82de86230454002853d0afd0c3e1888069061d0d6610983590a8e168a001c1150006084a405c0ed05851f463e882a486f70de41bd82329013142c403c6ff05511f3e3e7850a900b039c1e24803852a13fc10e82de8b17018c2ab86290b151fde05787f68c27039421883c48abb13a428542e38c26157216ec2e3099e0b72400c27f0f291ffe07083c08b5713a42d5430786120c1c03547fd83721a0a3a5c2750e951fee04b82a48ff30e1425b47f78b560a923c0c0d7078116ae2d587810a151fd606b842907811fce0e0821b04611fc610d81b08fdf13a429445d58c4a17523f6c45509ad1fae1e183c50fd30e6421947e784de0cba3f2c2a50e171c2c1d245eb8bd60d622d4c3cd015616a23f1c28f056116a607f85a905491f861c383528ea30b14161824b0ea11dee3ed877b0a151f7e30084428fbb00940244451889e114437247db87fe0e923ecc4c107491f5e13f82a28fab036c06c86ea8fa70a9c3e8c4c707491d363c785998e9a16623e7c77b07491f3629a87cb87ae138a3e4c5090f8f1c9c25b47c584e609ac03547c387a21eda3d3c3dd0a6a138a2bdc3d10f4d15d631385748a9f153c2bd45598ab2018a3e0c1910bb91efe02e82348a97152c2cc46ef8dde07ea2cbc6270b2d1ef605287a68f771cbc22146ef8dde165a3dcc6ef0bbd1ede1c284428f6b03ac16245e78bce0d623d9c16b063d1ec60bc8263007e07ec07f87af8b3218742bb47ad81ce0f0a0aac3cd02f203e2049c09302a91eae1ed84e48f530f6c27147a782da1e8a3d2c3cf0f4700fc07f47a181ce0b0a1d3c0ab074d17a60ee82c08a830d642a085e882ab055408f45798c0e15e218dc31b0f3f1bbc2ba479d843a08d23cdc28d05891e66238838506a51e5e07382c48f2b13740eb82ba8f271bdc18e479182f21cc4284478f81560aa23c6c29506020b821f6c3ed02391e2e040806a8f130bcc18e463b8c7618f42d3478785020a8a3c2c62b0a751e0e27485088f03189c31943ef89b60bcc24f846f0dc105660ac83ef086514b61a88077069d14ae29684b90a551dfe27a82ce8efb12f42618528849b093412282048ef718cc2f7c6270bdd1de626d82fb05791dde261850a8b0f161c0358117061a0b822c3c2170b0d0ea61c783f907511dd624f84ae8bcb17941ac458786160b7a2a6c54d0b0d1dce14682ac8ee3086c172476f81821db6211876b87260ec22a3c5470bd51d5618187548ec30b8417281510ec11da6134806a87cb0f9c1f2843e8ecf1c7c316476587fe110a3b1c53109c11d86124806a8ebf071415545858c6216123aec3250eb71d0c154451186ea0dcc2884759881a1d5e277850a8eab0c14035475384861d460a8806a8e9f09b40f082048e9b152c2d645898a9e16223a5c26d00d51d260e182aa8e8f101c092472b8ad215f6315857c8b4b18c42d245ed88861cac2f64745852602cc1564743832217223a0c5690b3b18ac2ce473f851e0aaa2cfc5810c26167a2c9c6130b251cf6292873b8e3e17f239cc29305591cde1e984e28e6b018c1ac85590c561792399c41907611cc637b83248e5f173c302c6070c091cb61ef84e48c5f18bc395c6310bfd1ca61c983c28e4f1bd430b46158e3e1852392c29301760ab2391c5270e1b1c3431d45bd8a9e16f2390c10d05a11c7e31e863a8c17182c31386408e3b0a34161471b89fa135a38cc16b06491c5e32085b78c4e16da38ac28d03c60b04232846708a6093c252471387a61392388c39509ad1c3e0bc83228e1b18f42e345b18a9e16c2311c393077d16a62d486310ae51326264850b0c4618f4316470b8be216ba384c40d0a151c1e31184c88e0b17642b0c0630a8e1582381c1b905451c0604b82ac8dff152431945f18a9a17c237ec28105491be60bc86f88df71bdc18f46f9863e142c37bc5c90deb18c431746f387be138a2d9c63d0b651bc6003800b039d1bbe31385ca8ddb049409180510222043c375c00500c614ec31585588a7f001429ec53f0a791ba613f82a48ba3153c2e846e78c6217b2372c00506b214f431285e68a9315242d546e389de14220c8c6310b51060e0c8818300d51b860eb845b098a0aea202c381080a110a36fc25f0639) (q (ReplayFast.packedGroup 6 0x1b341e68820823f1b2c1ac866c806f00dc35e8121050e0bac08f864b0a8a171c2d9871f074214bc3f643a185d615142e3871f0b1e16cc14381210a2a146427384890cfa1de4390808b028e06ec106411f823e0bac225852f0bca171c2e585cd0b9e16cc2c7871f0aea177c302857d0ce61a4c0bc83a08afb0bac3b4828709b613d43bc852901b2036c2be444b85d6145428c84e709f213ec26d88150b6616dc2e386410a5210a41b083710896179240ac4db05d60a1c3bc82bb01b2036c0ea88150d220f5c34981790e82179240ac5450b8e173438f857d0a51047e08f86588fdb195c26d84f50ef214a433e814b0856022c06ec1150e56037208fc4e30a5e1fb4175811f0bca1a8435186ed8b96173c0bc86ec8fdb1a3435c86bb04b605e417987bd86461d062e585cf0ddb15d42ef85f58c0a0e861e6803f08e20e143d283550742110a2bec4f50242096c33e810d07ce04e408a804d0b0215f417185f5007205d42af8389085d047e17585e50b8e16cc08f45e58a8a1a4c111c17904c60c8a08fc4db05d60a1c3bc82bb01ae074427a811f0996133c26684f909f60f042148159086614a409b80690c8a025c05b82230ba200340d881b30a8a179208fc51709121bb426884d50736003408f8483036206cc34a872184b619f418e810d0b9204e42d2804d04551bb61e083c302b20d2409b80b7001a0a443f6411f89a213541cc839b001a0d841be813d0272025c086811f00d2088c0d881b30cfa17962f286928cfb096c18e82d10b821722339c2eb050e1a44365825b02f213d41e8831d103a171c04b858f0e4204da2a2c25b063900de15a803686b30f3c410434b82da10041e685450f7901c617d84db050e1de41a582ba803319f41e483590cba194432686550c8e0a1c175855b0a5e204432b800d080205cc26d84f504c61e2404282930b8e17242e782ad0b66163c2c286e70c0a025c15d82d1024a0eac22181d503a6043c03880190dd50d661e483590dda19cc36486be8ddb1bb4333869d014a156c29788110d76003414982ab03661792376c3c905d6156c29786990cc619b4408817904c6003419182930b960ab42ba80970f491a66175828702d61ecc2e385cb0b6615d434c4359844a1ae4368866b050e0bac0b587b30ab6171c2e7852f0b66163c38f86050d96101426d84f50efe0aec1688527047611f40e9811306b119f633e82250dda1944323828705d6136c27a82630f12171c2d9858f0e3e1de415d82d1059e149c0ea81d30222043c23e82130e820372376c6ed0cce1afc3eac0a502d6156c29786bb05e6098c19185cb0aea15ea376c2eb0d9219cc2ad852f0cda05e41e684db09ea098c19185c70b9616cc38f85df0ef214a406b8429078a0d1401f87988d9302940b582eb0f66172c2ba87a48d33029407f80f9006a00e41a587b08cfb1ae432a86d10cd60bac3d985c70b9616cc38f85df0ab614bc36584db09ea1de429480d708520f141a2867b807e0f443cc455b8a2a146427c81b589f6125c1b04037902a00dc0da867b0cf2197c343855b102e19f22adc649014a0f24175816b0f6617242e585cf0dce15d430280ff07ae1a042008443069a0eaa0dac037102a06d434c864b0d16156c40b868e8ab719841e48820836b00dc40a81b50d6a193c332855b102e1ab22adc0a50792096c0b5881e836b00dc40a81b50cba1944323855b102e194a2adc2eb04b60c742e786050792206c1eb8656836b205438281b4869707543ea41b585f20f240da855b0a62209c1a58668836b0be40da86728ab70be40da855b0cd10be635b88170d7d06d61e486ed0f461b2429a86d708e200fc052840102da15ec2b885730aee16cc2c785850a9604940da804f05f11bb61e483d710460d2e0b68401014a00fc2bd85710ae615dc2ba85b30b1e1614373854b0c0204941d58443009e0d2c0da82f98dda0be43b448238ab61b0a382c25b0792208433382eb007e0c742e385cb0b1e1c7c2ba83d70cda05e440e80fd013602a406d820d850e136c27a877f05a214a410683e7062100de40a8037104620941e78704904f14c429786c2904b19f440c86869047197440c86528417082c37547d583a61f523efc4890a311c163828669103219ca382c0a50fbe1b2427185350e0a1b5a3efc4e30f470294298852f0d861c16200816d0af615161c284f78aea1f7a0fbc4b70b2e18620dac1d3036a07da205c705068d00de40a80370d1619e43278665079e096c0b583250b9615d405287a2806f00dc166c3cf0cb100de33788230cea19ec324828705d61ecc052816b0b8e17242e5858f0dce15d407c80ff006e00ec16683e9841a1dfa166c0d9014a0a1c2a287d504160b3416783e9098213dc1d2840b0bd5208e32c8821814a05ac40ec81d05d61a3412d881f807e0c943cf80fe903b0c7c2e585750f45206e20081730f6d205640a86a0902f14c42adc331066a090c18b827780ca09da050c3c905d61ecc0b5825b0b8e172c2e785b30b1e15d42cb876907ae1b2c01f857b01fa02842ad88170fa9156e0278387870e156a40cc53109c5205640a800b0526073c155481783a606d40f9481581a6003414882ac8f63136c15d4769850e075410582bb09720b3a31ec059046118c626683b08c570964245873484e309c43b4426f84de0cb2314c21b0a7a0d82313c27f0c0e) (ReplayFast.packedGroup 6 0xa8a013c26300c1000e01380028ae30cd419883090f89009e32c80270ae2097434a45718cb202ac013803700c216540c882a88ab7035c1644027804e156a1bfc0ab0dfa06442e4837d85de0c7a01bc1b90d29009e01b8026842715c41e140378156098c01b86bc841b10b406f409385ea0bdc2a1403784261bf2001c20d00061a941bf80370ab60a3428c8515066e0ab427c84fb005612640e7837d0016069c06982c5012604e201bc0370d590dfe32c826306fe1aac34e84e309c20f2423585a109c6098c1eb86bb0b7705e4192437f8cb20dfc35845a18b9615d42cb803f089b0a340fd81f90366074415782c5012e035c07d43e382f205ac336437f84c6146428a8489099e0bbc1f1855b0d1215142e685e108e2047c25b86a306fe0f5c22643e3866e138c27082ad03660f5c235802b07c6172c2cb803f03f50f8e19187b30bca05e41f1866c841b196410685310a5e1adc35d817904c61bb4192420d80060834013457181da10cc1df40f581ea12d226fc0b70019124e1e680a508020e9217cc1b3066d083632c820d05f1101612581ea854313d400c420d84c614bc10682a103660cdc351420d84c600fc23881fb0a9617341064337851a0aaa17cc2630a5e1abc150c17905de1ef2113c263044d096e1fa83fd0bd5089e3c3821383221724106c2ef063906ee27a82ef02970c74386801881eb187c302844280fb0cdc1a2834e8033136424f852680071b6c00c82b500061adc298855b05f101c6215842d0e69018e01c817701fd018601f847103f5000e00c800300c1009e29886c480070bec0018027056a205a013c003004e1b0c03884f509b61a3c12e83d708e2113422487df06fe10a425b86150a51009e34786c1079a018c27a84db050e09740ea802680e30a1c29888270d821a3c1e6825d09b613d40ea8063004f01c43ca8779057603640e9803f08e20e14013807d0a9617842af81fb044e12da03ec385079a180c2bb864308861e9429383f507fa02a424e86e480e316e42dd85650af217d2031c28709ea075426d825d02ce05dc2b080630f2a1de4038840b01ea06ec238879903f6166c2f1406384ba16e42db85e10c8214a4293842b087212742f5849308e212da001c2fb044a156c29880030d81013624b849506c1000e2988827079a000c3d1828709ea075433480630f2a00fc1c2802704ca052c3d28097026e04f4086804d05a2170403e414b8ae215dc2c7855f05a201343a94027807e1de406d83cd00e2102c054802680c713d426d83cd050e16d42dd85b7041a17042bc86410b020b44294814907ce052a001c28709ea075426d816d02ce05dc17180630ac216042d085d900061e543bc834701b203d43cc85db0b1e1c7c168852907ce0452001c4f50b6a16dc2e0864105a21dfc294852707ce11f4001402781fe009c3cc420d8b7616dc30286410a52149c216842b093a0b8c2a0838907fa110a0eac4db03aa128415d87170a4d018615a86530a6200de2ad88168033006403086d10cba00dc35f411387ae137a030c27f00c21ae432881130ab61a342cf825b032217243c4406184fe0bac03084050426167c34885450372171c15085b30b1e1c7c05180a70419101632580f38a8a17240c8870280c309fc112840501e6084c2cf866b01460a840de80608b3f02ac152421385d615f2079c405044a0bac13f81210ab614bc01b80f309b613d42e385b30b1e1c7c3bc85f90efe0b44294852701b2036c0ea81d308fa0f9c08a859f042500de175827f01560a942d381910b66172401b440585d609fc32a84050c8e02bc152857d83221724225c26306391016175827f09ea098c3c485c70b92163c0c882d1054a0434383401980321b6a106c77901b2083402f807087430a440064359886a14da013c5650aed0066013801906b21ae4328855b022714bc35d817905e6044a1acc3a10c9a0d6402d80c902790e86175855b0a5e0e84007805b027a025c06486a10d4605e41e682630646171c2e585b30aea01c401c80fe874314bc1f1817905d6098c191874107410f8e1ac86a287431a841acc81106a30034111c293016e0ab20a5c1150112036407c40f384461b2a01bc223050e0bac26d82bb03aa1de406d84f50f2a098c191803f079e11c40ba80f300e20b8c205833b0bee0d442ed85dd0e3e1b9c29483ab07c610ba00cc0270032199c35c87d50ca10066013828705d600dc00c800f09b613d413187890b8e16cc2c7871f0ef20aec168852902960b3604581d3101900de01380370a5e0bac1128019001e0184364866d023f05e4089c2630f79018617582870cd61ecc26d84f50b8e16cc2c7871f0ef201c415d877f0a4e036403081d3014311f4002c0050b42084a01bc55b004f00dc0508113004e1a72089c113004e1932089c1130d12009e064813d004e0aca089c2eb0a8a171c38f858f0b6615f42e640a18142199c35c83590ca1028601b800f050e0bac050852f023e192c32a86470cae1514166817309b613d42e385cf0cfa16cc2c786050222044c15d877f080a074c10786e4823f047c3308691059a1a6208fc2eb0a5e17942e385b30e3e163c3bc80d901b6047c10640a1806e003c32c80a10cc21a441acc16b014a0b3440e40a185d615142e3871f0b1e16cc26d84f50ef214a406c80db085208341ac870501410d66224811f823e))) (q (ReplayFast.packedGroup 6 0x234006470389121c0a438c78504260d6c1f5872090df0cbc198826d10b91d9e3b382a088cf119c272486d823204ea0adc2c502b60b02435c66f019220e2317c3d1070a18ba434c3b307620dcc1a1462f82da101c3178442840b080401182048bd30a5c2f44867811a0b0a432c4910f05195e0b984010cad218e1118863001a1d26148874890c703240e54839801a1fe605b866e8f6b13f443141c38cca088c0e18291001a1ab40e5c1cb0565070e332822305560ab40e186ac8f471b1412f86948da30cb4128885c8d871b0429886d081770ec405d800c8cd30c0419746578ff210f22d4c17910c1134e14b81e70589126e02581088533111c13cc10500420422126c45f0691010e0f1804304070a643da404388e61394233882103c6010c1018205049a078c41e8465077a0b141638297052a0c9c00688390392019413c446783c611cc2338463077a134c162404388e613941eb83db07a621940f1803310ce0ef416282c709a609f414b829505d2118c00686bd0936008c0218201060e094c32b86c30c8e19a433585a90cc51b0e27a88688caf195c36186cb0d460f8c3d148698d8a05cc19085c70b921c7c0c886e70a4e12ec32c84930d42028c152486783c611cc233846509a6115416282c1001a056c127804300d5219623984e503c60a3438ac2c5077a1c52431c28f05c11e2e23984e4829b05343c54861807e0f4407f485f8492092c0d844ed870a10ea1eac0e707aa1ca21fdc3fb09d9053e085814f020d027604e82a490bb063c0c0806a89d70e4c1e983b0891b13ac246850890b7080410280230091216629a8193066913061ff83cd0981215e15982ad05261f52315c267091e18aa39dc5290e7610f242ac39307a61e1439487eb02ba0ec41f5843290a70334399485187f21cd2427c09701ed176600c849f0bb107c613f85d10b6216f40f8831c8f5711cc3d544ed89da142a3bac50b0a120dbc1fb85e683e30aec0f882a28e4f13a428387270ee91c2e12e870a909b0aa415180a70c391f1e2ac85430a76187404c82a489ef13dc07f470b8f8e143a260c0ab098218e431985b10bde1f42260c0ab0eee142c2cf84c10e15212e17a884985ee1cd2422c48b1089211e12c862b0e6a2116275850890871284420c49d0e691dee1ff877a907f1c7c3f7483d88a612923cfc31f0f3e03f241dc38508da1dd2233c47308cd20e612783128a070d6c1ae84550a06135a3fcc7f90bfd20de19c834e8e9b1d34013462f8c5e143a333c5070c5e10ea0edc09303f2199c0ed4835880e1572405c49f0e0d1fae1e183bf02ba02340774615903a19722abc52b0c2a207a2a8c3c507861fac26a815f1015014e2ab855100a520ce016835b068520c61c2844089670c8c3d984b2905f0ef423246b985ea128412c86b90a5520a627888288fdb1fb4304482d87260eba415c49f003214ac2788070905313cc39a4827817e0ab2412c45309ad208e06283b3004a041a2bdc0a30af5208623984e08e5f1cbc191481f870a11c425a481d8e860a9240dc5cf102b18141c28814902f13ec2088514902b0f2c221480d88d613823fcc6e707491fb62e8832484eb063c13a83348fbf13e428946278156189a3e5c52f0f9515de06b80f68a470f440bc8263007e0e1423880ff0aee15d42f085cb0c0212d419185230881044e29781128f7b10443de47db82da03e238bc71700311f560e581c300191bbe37783248f7b107c1b0450d8a1a1c9c25945a982f216a23d9c5e10b991e8e18f87430bc91e161e986228ea7091c3a945478536151a3b4c29d02320b823a9c1ad04411d0613f82f305791cf60e3873e8e63071c19b4721875e0ec4318c02d0685183630683730c611c6614b829900191c36398850e8e0f1e0c39384b08e0b15d430047038bc212da37cc509095f1c9c25746ed8a121bfc15146e5851a03f407f80d7012e0b1415781d1036607ca1d5c3cb07560e3c364c3390e691afe37f87568d770b44045847b859e0b4423d81150b0617aa35cc61509691ade39e843a86a30d4433044df8ce2032426f46ad8b261992157c28d055d1a7613187188d331d6431783cf070a05b43b24603870a11c428386330c6a18dc2ef85e10c0a1e6425b84af0876095c132849f0c051a4e1e687da8d230ffc37c43a38c6617bc1d144df89be19c2176c68f0d2104fe176831f027e0b42348c2550e6a059417b831e84ab095417a831c8d1f09840ba83248aff127429342d7865a202c3e24147828e0b420d2c57f034a0b5a346c409091e141a33ec03b01fd19ce0ba85428ccf07ec0cf81f88cbb05e418f465585de112a329c61d0bcd05c60b884428ca305cc18f45db816e164e064800c86cf0fd421e436586ce0d941d5438782ee0e1a2c0c78501bd05160a181450a510e1e01c8265070d0bae27a842d0bb508fe27a82fd0942149a001c0030d0507660e682b2834713d426d82eb050e0c7c2e385b30b1e1c7c3bc82bb0efe0b442fb85290a4e036406d823f03460f9c08a81d90b261602301c42d081517de17782a08007000c36d40f582da10041c280f4889b0c742e585750b2e00fc1e78471089917d60d3802b09bd1796140859e8b2311c43fc41db8b22076a2f1c49f09b21492256c441095a14aa1c7c38f07ea0e9221cc4b5087214aa2edc2ff0a51176630a84b08007000c36645a18e86) (q (ReplayFast.packedGroup 6 0x93e038881e848b1ecc25a423d851e209a0f2c1d704f506c614387b0835b1e2437b87828287109420a836081ab1b6c06a86c50a62050a06ac6db01aa13f414d81b10a2e10940d68457043e121c0f282de846b14bc20e851483cb093c25341b1891202040d841df87b619620d8c3190f461b6424f846d096218842e8831d05d217a417341ad810213f41b084150932145a0a1c2750eaa21ba077c5371041035622a81df08e61194231829b09ca0f6c1dc84d709fe1294122806710b502060d6803381de0afc026821b01de0ddc019830d06ba128c0f2837b05720ba42a384e705ba21f41b181ab053602040a1837906e208d2040c21b00120ddc077830d10fa00cc1bd81ab06ba128c0f282b905d2151c265829b001606cc11a81b106f2020409e80d51026040431e414386e61a0c12986c50d4a0ba4234813d012e1d7415481430b5a15242a5863303f607d4285884500e608f439a83f90d9911a60a6824105810e2e36680ab0cb10dee10d837701de0ae4174829b04620dc60d382c085730ddc10d80ef061a21f4019835d009a128c0f282b8857f071419b42b98d060afc36241e586020792077c03306ba013410d837701de186c118837b0366071425181e505d21d540c7813d012e1ac435286d904fe0a9c3df85a683cb086c1bb861b0462069c36840ef8066086c1bb80ef03ca0ae429c8371038221f411a811711050dc6077868286071d0c37442b98fe61a0a0f2c0ef04360ddc16e811710fa1a0a077c6c5009a0b9c15f40338012189410d837706c218a422b84ff006608cc2438243094e00cc10d80090c4a0d84307811701060792019c3770436002431283610c1e045c43e868306ee086c01981c50462186c15c86c480670ddc10d80090c4a0d84307811710fa0ae4019830306e500ce15c84890012189431482e9009a00cc34f80ef10f61b1a019c0090c4a18a4174804d00660c0435286b10db22004274871685730024312836106ee086c307811710fa0ae434142bf90be1b6215cc3770436002431283610c1e045c43e81ad06e6013418c84890c520ba443d86d884f70afc25e82b8836308c40d8824104f50c562e8870e81f700fc1e781f90f5e03ea0d6c0ef05361d7c35240ef810600cc22a804d04360ddc14d80ef036608d436286b1091209fc17381ac81df03bc04183030d6209fc15185490b960b9c225430380661b12077c0ef0d0506b611881b104a6074418e85c70b9216cc37a88470575020e10d829b08aa079c0d881c50d4a086c14d845503ce06c40d581b3006603bc34186cd0d8a1d34041418b89d21c8c22540838f2e1962019c21b0c36216402684e9031606ac10d83770c3601340778233091206b422a830306e20cb43aa85c50066020a181c18b0356002410d83770c36189402680ef046612240d6845506c218a4240875500660e2c0414033806611a41a286830da60c0c2ee879907961b32181c6f50a0e0ffc366418b8436186c1bb8231038a06ac026819303162174181854709ce1b4c11881b30466122432c86a50d9a02ac1ff83cd0a0e18e431985b10bde1f4a0f2c21b06ee08cc004862503ca18a2026c0090c4a0c5402686da91070de409c4315862a1b6a252c4ff094922062d9871f0e8221fe3fa8528848b0914252431584360ddc119861b0d8a13f428b821b06ee08cc30d84fd046a070414d82df04860b940ab82e9034e06ac20e83150f2e196436686d3023e1a0a21cc5cb0c3210e419143778012189402e83770c5103be0ef80ee90fb09c43f9487b89d2176413186c490bf112c2e387bf8e3e13a400c463d88ea13920fbc061070a07da0d5c3930355184623886828c1b10841b041ab87a606aa1bbc21b0012189414d805d00b20d843aa84570c1e13fc0ab8587062a217c127822f090d079612181e486e71a0c23786d883cb186c18a41ab83ca086c004862510d206ac1d784210256183c1b041ab84360a6c004834306ea0dcc1bb87bf046606ac29c813905b6135a0f2c21b001218942a3862905ba1834210805d022e025c06080cd075e0dd43df8233036607043e286c50d0619640f28595004d07960c882a90d4906b60d381ad03ca18f43084879814605ac3ae48738a260de428a4847897214223f0c03d0fc11ec617d87b08eef064437a877705491dc614782ac815b02b430e462582361404312877084af02ac1d2407184ca095c038483f89561284221843b02ee01c23ffc4f308561494255843a8fe30acc15582910d591fae10f860e8efb1b9c3e9460f89fe183a29ec50102360b82241c4830a791c461cd87fe85c70b8c2b6c56d01bd0b9e17986b08493197441f85c6842714dc27141af852a0e4c394878504260564280871107d60b9c0d784d082b7056c16081b104920c4a2c5c1bd036e14fa0bfc58b02fd188e3be879481df0a6c22a81c10fe1001e1c986230fd60574434800701dd1d0626d874087e3046c1f8446788e6119a370c267108d03d61e780f489bb137437044d189a221ca001c1ef000518a614d862890ef06b40f548758b320a8a419c4950a251fa624a85188e9f057c3f4432786020a5416042058a0a000c100c301066101f61e98393040201f41d7420187a60e4c275821310660eba0f0c327040901263a781e104da012401182008093019c024874e86170a540f0830b058121ce1d783b1005a) (ReplayFast.packedGroup 6 0x16cc2db85650b8e190421c8323094212740bd840b0d920d3a020c385012a098c179827f01e61d0428d80d707820e6434a8081001a01041f784fd02c21d8419181290b9a1c0c28b43ef80b602f409e8103084a008c3ce836082d3147c13183cb02d10ce6179849f0a56191432185bd0ace0fba0b4c2f308e214441c2855702d205ec35c849f093a102c2b0838504b613b42fe86010e3e177c294834f067220a228fc16f0d6108b627e821d045a050c28b439187221f9228ec6f50ab90c0e0578303063d146e13e84d50f020af2058c0770885025605880948a23098c397883089cf06a400644bf812e1dc225ec0af0dd112c637d855c849f0bcc400849f049e16e204ac29d01c20252256c4e90d1a210a21dc5b30e3e188a1aec2f305de1aaa04ac39b01290b1e20680ad0c721572138c43b06b905be0b786c4849b1b6c233866e833714dc3d4416f87b60d7427283db01ce066c256816f049a09e416382c5094a0ba426a86bd078213d421485290c8a174413844ad81ce1542253c0e7083b041c269841c887710ec005800902dd119e41a8639015b17442d880ac88cb06e43ad854482df039c269800c82c70e7411b8465076102b60b1809d815a0a1404e416384aa058c18f816f0649041e0738107020a01fc3a844658f7a19aa1b3c42b06cd09c60b082e9063d07060e0827103fd116e25f851b08b5040614682ad055604043cd81a70875101614a84a5080a0b0a223c1910dce1f42123c29505be0b04123887688771dcc20ec0b3018600320b7c2610125058e0b1816f0a8502b62c580ac85470c9c37e40ad815a0a8a20bc72f0f6d0f5627e8512877b045c14a858700d60b6c0f482c0876f02c405e800c828f051c35d423789f22092101c0cd0ed9066e075819b0405077e067800c812b046404a4195892e08da020c0bd008206240814027832a0614035401f803e009c024c1df09c5007e01381df003e13941db80490a6a039c2a8824d0f2e0b1c38c832904f1011e082810b01ca011c03542f185e2096418e424f8bc2093a1d7c07303f10cfe020810a849f098c40f401f803e01220b3c4d909b61aca00fc01f02ce0edc084c3e10f16039c27284e306921eb41e284d5088e1e5c0fe810882cf0edc1ed80e70aa2056e272808388e60d2200fc6c5003e0cfc1db83e1097212f426c80e701061b7434284e508d60d241ea87ad078a1b3c26a84310fee059c3cb82c30ce206e412581eb0d2e020418940838d06007c19f83b707c211c407386db074612e425e86cd0fee059c33781b3049e063408282790162003414b845503ce020c0ad43a381ce0ebc389416784c612f40b382a3094e14e41fc84090a9201cc2e58633089609544228848867f1f2c00f419b88be154209dc3a30ab9007e013801f067e0f6c31e401f876e0f6c07384e50aa2117c3cb82c7094a135438c83c102b2057c189843300ce0fac13c819b017a041c00f813a876f009c32c43af87260f54411845f0e321e5a1aec0e70692154219fc4d90cb509161c98244864f027c2c54235884208d2176c25f0b75078620b81e0800f0e4c00383c2849f1ff401b8674848b108c28b802d075e125c1a1423581960cfc1db420590060d82016c3af005a0ec20f0c3af076214443184027804e012626d86b0804f136436c820507ae009c2398245040a03c4410846703c6080c29b8049107a119411a83bd052e0b1c0f0800c804f091410283c9004e12ec25c86810d0e0f4c33f80ab0ef50916102824508e60f4c3b186cd049e1af436280ab097a0bbc30a86d2849f078c2338473052a0c2c41e8234848b009c341420589b21b6401384e5035f11cc3414167897a01f62d582a2804f136436c84db0d6207bc0788205048a009c36286110f4e1c4c36981af07a20e1435e8167091e122c03e83f30eae18d431b85e10c0a10ec41f824e80fb01f43e0835c848b081412283d309c614c436d41af87a60c9c180845f035d059e1c283d1007e12e430186f90f061f2420183f70a3a147c24e84a10c5a18dc13287350e3e18140b384ac840b1b34102824504af1f343694205815612f415283cd0156091426d84bb0b5e15e42f8869304ae0fcc05581ef01e21b6c29887a50d6205841024245804e1b1211ac82f0589076e04581150e56037a0dac4d90db1009e12286d3036a03c4013854906ba10642d0402788e200fc01384db09b203c42e5863304aa1a3c2ae83f306ba16b42a5826303b6112a0dac6cd004e12e425e859f0a92172c319855d108a1a341fc82ec804f1b6c20e82450da603c429784b109ce19bc01380370fd208d40da8518804f12f41538599004d14261eb86d2883b142436d841d0b43139c3374539897a21d40fd450987e6091425d84bd0dae139c33684230d9602ac1e787e489cf12f4051881d0d3909161e88244899713ac05c80cb00190d7625e84b105490916131817906ba11c41c285210a3a0912258c09709d60e2a253c4bd0b420c92252c2950589128e239872c890f0a5416f4245848a0c8a240c52f09c511a60bd8267064905c61c4817088c70e1423683ff0e4d0ee6248825f101509ee12f827a86f7067c3754379812e1bf21bbc4910a1102b605682a886e702fc3b943718e2e20021b1c0ab0a450d760bc82630fda20c2186c58b0bcd0afe13181ba8573030c159427b89221c1a13ac0bf0565)))) (q (q (ReplayFast.packedGroup 6 0x81642b840107e61af427e828f0a2e0ac413181fd8cbe19d40ecc081045e0734436800c80eb076403a40b18b96173c2ba8605016203fa0ecc3cd02f201ee13383890f760c8a03bc02b06a101d60bc80750d7a19741e685c70b9e1c7c30284f50e7610ac0b4819480eb05e41e68077097e076403d807509ed07660ec84bf02f219740f8c3cd08860d9c2e385c90e3e1b9c0f84077851e05e41e683230b8e17242e585cf0e3e1b9c2ba8605088607f403b870101fd07f61e6844306ce0a3c38081f1879a1f641b2819483cb1a2c116866483b318242e8865c83571a94045c08b0d89067627e8514832b149c0ca852882b713a40bc884d0552154c04980a70d1e098401c85c70b9217343c8871f0dea15743ba8403091a11e402b8525086e157a045c08b0d99055620684b08117022c369415381be06dc0de81430f0618e42e885b10d1e1f1a0a1c0ab091e122c09f85c90d1e1f1c39a854907f218cc2ae413f83221ddc15283f90ca5037e27480ab0f1e1d742a481750c661574346884510a1022e045816f09821b6a045c6cd01161b4a06ac5610bf610ba045c1ab05ee0bcc174816f02f20dfc35e83cd0156022c06a85c90ae611a40aa809301ae15ac0a1840101bd035627e83cd0156064437384470b3e1e3c1c783f307fa09f426184c5098e145c16f83a70912082400e861d03e2179a045c1ab05e60ba40b7817906fe1af4055808b0b9215cc176815501ae076409f408b83560bcc0b78179079a02ac0c886e701aa167c17685cb0b9e15d43028155011603fa0a1c8130cc904fe409868a81ab05bc0bc837f0d7a06ac17484fd0ed2008c1e682f301560354036838903ca02040ad800d001e016c09f81b30f3a050c1b0811b05c204e426a819d02a60fc209fc6e7071e064427e813f054e0fcc1fe827d0986131430e851705be179c244820903e312742b141e58dce13f4055868b052a0b7c0f28179079a0e94221838d0c12135c2a7848502aa1d4c2ad41e587e6145c2418753058103560bc837f0d7a0ba417a82f705e603540ecc2e709fa056c14a82e10236081206ac17906fe1af427e86e7015614143458561052a0b7c1b1867501aa0c2c110847704b60eaa0d5c16f02f20f34055831f0c2a171c2e485cb0986131c13f8283050a1c7c0c886e70aea14a41d3878f02aa10b400e858082d30ff41c0844282af210c0b481ab02ad072624f882b0a5606ae12c84370965065621688428313100409185850b92097c192416f804619620adc425029f125c28b413f83221df206fc0df02170a140c440dd84b615bc06f408b898e0a0c14283a7002a14ec2b4834d041a110203cc01b0c0e021c18e831f0bf201e411c837a806313d42fb81bb0c8a099c12c85d10b62168c18f82a5027e00c2011c0230da500c6057817e804700c401185370de5013629b8736804700c401183df008f056c1c987850e520574219835b08221c82018c031033501163a2800c80631b343628023029e147c179803102e60c0c352403187b61a9428f827f05e6008c0b780f109ca00c418786bd09ea022c2d385c70dfa0df418e809702c2094c085810503fa035c02386070b6a16dc2e08641059e149c10485be8063008c28f866f09ca020c17980dd01ae181c2d985c700621b7c34a4031808a1414026800d039200c206ec4fd07860f1426a81590e9e0b82045c4f504fe0bcc2d9858f0e3e1d0416882eb0a52022c1f380dc8313027c1c8414f8e921d1400687d50571038612f8416817b05cc200881b0ca101161cd80e109ca020c1e14031808a02f402d814f021600c40c4806b04d206541a041638cca088c3f8409d8afa0272020c2f30081008e01186d28083010419c402380461b1208ec5b30e3e21fc30341038c5a142a079c4910a1d008e1ed8023042500a60d584d5099a0e541cb800d05be08d410e8360804b11641a4402382de00a433c802307b61dbc04a865f004a19da063c2df023a0b9205ac375093100a601183db005202561c980c707660acc39282ad005e0e82014c02307b61dbc1c9816f00521a6c33182f302e603cc2e385cf0b661c7c04a86050d4e0e1408184eb005a02d400681d90d7a13d443f877882070e4c1f98411083e10fc1b084290a3608da079c6510cc502562d9843b0fea0792025c2f3110100a60b783db00461ac413f82f301e6093c012802901290096179839302e60c7c2e385c90b6606443a086e901ae025c1e084eb07660fac219806502a6040c012804a80531dbc1c986610ce2076401480b5018a0032014c39303b213ac1d981630f7a0a740068029005e1e720ecc45503af0a6c38d41d58b661c7c15e87f50fdd008e01186c482f7102c41b4169908620a4293402380461a0a0abc52b0a5213cc42140238046147c366817305e61004131881b064504760ab811c8047008c33740c381860762020c17b0082130c3ca40238046066a020c49f08de00640bd860b09b9008e366851f07b605a402082f304c610a438881d50b66171c19181610d4a02fc41382b302160a44011800c83ab10a4179851b104e1a920bdc5b70c8216e42b381d708de116c00c404182d2147c1798041012b1af427a81f10c8a149c27a82f304fe03cc32a822703aa12742e381b7037a16cc2c7877905a20b3c045800480830f6c238824f04c610b4215842905e60f2c1c280410b72) (q (ReplayFast.packedGroup 6 0x41a00ec05f0d62007401d405f8d4a0dcc337401d8d4a08f4337400f85ce00cc01c801d05de1af414a82f705ea0ba4131843505860b040f481e7001e038c035806d058e017c0bf8409091e1c32007c2e905de1af414a82c103a20bdc17a826309d210d4163800f0812123c346870d0dea01d40bf400f858e191c0c182e905de1af414a82c103a20b0c131843500be01b403580e9022e0034007807588e201d2007c00f09d21bd40a188650a16025c32583f300b604d203ac5c90b2a0ebc192405f858e13a40b485c90dea142c42283f91095007617786bd052a0ba427482c3003a039c326401d8d7a0a5416081d100ea017c13186470e1211c431c859b05f207d2009c68d07f209640b2801c800313a417a82f70002099c04985610bf6004c31587830c5a1c7c21785e2803b18ac13385590b3a097c37085d30c5a18e4227847f0b620844141859e802702ac1fc801d1011000617b82f50156127c274800106ae102424787770a1a18fc1c180d50bc5000617b82f501be02ac0a58175064a17242e586f502861ddc2ba88450002004c1fc85410ada03da0a5c2f705ea037c24f84e901260074425848b08da1c1a00ec0ab07f2142c31c86330b6217bc2cf83a9003a187209fc4e90d1a0bcc3c482f1063e142c422826702ca214203bc3250eba17240de813e8083098c17a82f702a500ee01d86bc806700cc03b86870dba010435a4077806613a40a586790d0a0bcc00c86450c7e17442d885bd0dea2194384865f00ee19dc3eb8607063e1ba403cc14100f101de111807705560acc1488592829700cc36c80410d6100ce34180330db1050e37a8845027d04360b581548067052c13181bb0d7a1b6c14a849f08de098c274816f04f605cc0a180330156062c17482c30582035c0e880fa806711bc24f827b0d1200cc274829504c61c1c086848905d2058c160414389d205bc131866303161c1c17a82f701be06f40db814282e719bc34a803310d61dca0b7c69d0dee1c22018c28105de00c20b4c26304aa112c19282f702fd058e40181eb048e085c12085010466055e02e836082971a0c36d86d904c606ec35e82950cb2217c08ac2e90f410436131814a81f30f8432c40dd87c21e2a05ec28d07b2129a059c28d07c2120425386dc816302cc00640a98cde1a540e3827481370f5c3c540778faa19d40e6807680bf039c38e403b850e051c3bc40398da600e418c839d035500e618c80230136017c35e80a9016200ec01c81b3066e058c0bc81a28163192443180bd0c8d02a6054809b023d02a602f86bd013600e40d98319004602a4327828709ea0aac15982930522176c0068647001e19442e385b30b1e1c7c15d877905a20bac16640a985f200e202fc05f0071026e01c82ef0d7a017e0d9873e80730c641ce803900be1b6a03bc1c50019017e1ff84e906320e7404586a50046017c17482ef05e61af414780770c9e0b0403a850b0c8e18dc0b9881480ef01dc1e6817907fe1eda03dc2e905ce219c006407787fe14742ff405f8632017c0b740758ee617d419b4063873603ac1e0405f89d21a42029c6bd051a13f43da805f05bd00e601c86d28077100405282ef02f20f34029403982de05e40d5803900760ba417982ef0d7a1ed40868057014a062202fc773011e01d202bc28f09fa0b7c3da8771011e01d435681a9055500ee0bc83cd0076029420080538ca202c402f403b82f20f3401d86bd09ea0c7c2e385c90b96173c2c7871f0dce15d430282eb06ce014c15a8773012e03e40ed82d105a6131c145820f01ba0e92029c179079a0c7c2e7860506ce13d42e3871f0a4e0bac11f8169093a014c42080630346070c33c4053879a05e418f85cf0c0a05a412f85c90b4a171c054805700f6110c02984ab045500ee3b8809700ee05e41e6825f0646172c2ba80ff007605e41e680970b9615d407c80db0b9e18140b483670b8e1c7c27e805f07e6145c244815680ef1dc404b828f09fa08940bc83cd04be0c8c2e485cb0b4a15d407f80f901ae026c03d838900c601bc1f98517091212cc114849f04120b9404780770e92137c35681e3094901de03b8678813705e41e680970b9615d407c80d70b9e18140b485c70e3e0a3c27e805f07e6145c244809b0e92070c0e482c503c6137a04dc0d700ee047c33c4077851e0cdc162802b034e073a02fc5cf0c0a05e40f840398356008c01c82e905e60bbc35e84fd051e1ed416f805f02421dc4047807501a61a2c0e682aa80bf0a3c27e82df0f6a017c04780750d16151c3564075866e00ac273405f851e1dcc0f282b0807305bc0d5807500ee017c01c406382f2018c130831a80bf13d402f8179079a099c19185c70b961c7c2ba8527093a19f402bc58f07ea0ff420080a901360e7c12d85e70a7e160c1448115034900e635e8179079a099c19185cb0b9e15d42cb867d07e613f428b828f07fa100404b80a901361dcc42b82b103b207f401c838703e6015c0e9853f0aa501de0b781ab00ea0fd41fe807709ea19742e3871f05d6149c11f884080ef1af41478401032a047c03b419582f2081419185c70e3e16cc0ca42058d7a0a3c200820504c601de10687490e7a01dc155420d8cbe19d404085da832b1dcc1fa83fd08020fcc0bc86bd09fa0a3c28b82b1091207640ca82bd01b6055a0cac4c30329076634581d90cc9) (ReplayFast.packedGroup 6 0x20437e86bc8047001c019801307a6003c3588393003e00fc01186d3049a119c02582e905de0bdc17a86bd052a00a40ad803710060204265853d0c1900a61e88179007e16bc2a485790b9616a407e868f01320b8a011c00700660f4c00786b1072600a4011866f00f21ccc04b84650d2a00ec04080410d7900a600983d3001e1ac41c984e9003e0a7c07882e905de1af401a8037005219bc05686390c8a1e0c28583fb06de0fcc275802d01a20214031858b0852203c2f3403585ea00fc23882630069012e00f804a806b1bbc0fd80350b2a064442640298052026a003c6db0066004c07883190d4a0f4c1c980a90d06013438987370f1611ac04186d90e521e1400380ed088a20b404a809d0bd207740e0873d0626019c3ee40a980660e4c1e98013007e02a435882e709b602ac02586d28157136c009803f07260f4c429866f08e205ac34e82630b8e172c37781d50aea165c0d9828703f21af415b884f0fc502a601f839307a60c64146804d09ca214c235866f02d61a7413185cb0dde15d42cb81b303f20abc0e880970aee0b1204ec3b90d29026e0408078812b00b405d409384c619ec3dc870e80f310643998057805a02e4006404b87a205e412487f50f3d00ee1c984190e6620b401680b9001a0d0c38c80810a05001e1e98006805f0f4c1c98870804713a400f80ad0c7219143c1850b07f6149c1b78479013a179a00cc02f0019004e18c80570cb20f6c352801f0046004c24086da8027015c32c804b0d4a007c274809309461b6404a86b105ce004c00c86450ba216c42de831f0fae01e401d4095803e0c6408480228127015c32c804b0d4a0f6c04986d900ee003c358409387b6116431e408f818a0cfa025c04b0003007c00086cc8097015c00ec01d0d41003e2748393001e012c1f98102801f13a400f839309d6025c00740578cb200cc021c3df012900ce366801d803a000400f86a4803b010c00e80930066000425d84db02ce19e423981c3022613940b586af0792023a021c28d003a024c01980010976136402987cb008604843b980570d0611cc0f187150f15015e342874909bd010e1f1805700861a0432f83cf011f0e1424984010bd9015e1f186850daa19c439883cd0802038434b405385d20bbc029403985d20d743da828f09fa1cfc3b882df0056023c273401d803a00cc04d803909b61abc08f8093003a026c01c84db0d5e02a4174805706b902a601983cd0976098c05284930cae17cc290831481371f2c049c001003e1a9400084db0d620c6400e809b01261a0a00ec033003a00cc13181ef051a0ba416182c101ae07443b980970c2203ea04dc1b5000100ce000801f0d4a000426d86b10cb202c432c800109b6136400f84b9063200cc354869b0d4e02ac07383db04c6134c04d84d50e32084c27182990781026e3d0810705d20edc33187930e1100ce00084db0d62196400084d9063202a432c800109b2098c059809b006502ce14681148163040424082708157007c33b87ab0d4d02a605480bd033502a63428109033500ce18c8033051a02a405580bf07b6041a019c28d0f421e5c1ed824b09c60c4c29b83490065026e147823d013602ae33880e707b6107204dc263013602a618c80a907b602cc10940a989721c2431c85d10642058407383db09a6041413c80b081370a3c0f780e70f2e10140d382aa8127026c077407b803e0472025c01f0095011e1e9804680ef0f6c1d14075803e189a01dc01f0c0d00ce1ec861280630a14152401385e613a400c863b0dd1000601c87cb0001003e179803b0dd10006019800f0072000435e84f505de1b6c352828100260dfc2f2816502ea169c2a4858f0e3e18cc16885270fde0f9c2564013886a19640188076800300cc007803905961b6c3528075000201ec05584e9093e0064322863f0ba21bd43bb831d00260c7a000c43505e6000403d407589d2003c01c84350cb20f843c586d900ea0064322863f0ba216f437a831d063e1c24133825902fe05043a081090d6101d6007803902120b9a02fc27f0b3d00ce02f800f007201d435e86db006601ee04d86d880670bbc08683190bee06ec322863f0f46174437a8033027e1ac203ac3190e7a0a3c36d86950f46219424881ad0c721ac42e8831d064a0ba40b585e910d60ab202fc00f0072017c35e800f007201d432c807781ba1b6203ac00f0bee18fc37a86db0cb221943ac80a880bf1cf407c878b0db2127c23686db04f61a52020c2bf0db1003e01c87cb001d00ee08e85a6801f003c36d403582ca19ca00ec2630899003e341800f09d2007405580410316112c24e85c903221bd43bb859f0f1e1a341fc828506190076007801d09d205bc131831d0b8e17242e585b30b1e1c7c37a85970a4e219434688450f06142c25483f90d4a1a542f380330d6200ec337808110d61f8c0d981cd03ea07ec00681d3006a021429f4033866e1dcc0e681c510710076007803305e61ac417786bd09d205bc14a82e90d4a19bc16082ad03ce032403d400f8d0600cc007865904c613a418e85c70b9216cc2c7871f03221bd429388650e121a343c1850b108a12841f983f90cde1a542f585e7003a01d435e805f0d621ba419387d680bf00e41f0805e80eb0a8c113405f8072063414a805f00da161c1de850109fe055c09c405f89d215840a28077012e))) (q (q (ReplayFast.packedGroup 6 0x177c2f085c3007a05ea023c38507fe13a402384af0a0d011e1e5838507fe13a40008491091e122c00486a5003e1adc216842b00e2174c25a85d70b1a185c30c861f068e1bd42ef86050fc220d40be8764804b009c0218025093e13641ff84e90796118c1c28491091e1adc004842908561a941df8805071a1ac413f84d909d204ec3e784c90676027c22840438db6206403e402780860f7c03e8819004e1b6a021c02700021b0c3d4402787b601f4013803581621ea2013c7a90d9a14141ac871308d60e4c04a80c109d21a0c01a807907821e141c2807701ca021c03386b100861a940238033023e1af4013832d05d21d5403d808f0c5a21a441a80b6804f009c07e80c281830fcc06084070cdd0306060876a812b13a404a84d9093e033c2ae862d0e3e1494077c42901cf03bc3c240cf87e6101c33780c109d502de060866e816702cc33740b5850213bc07b40ab84ba12442c84073870a011a030c0ab0cdd014605a8144808b092c030400b89d203da004c00b01c20414028886b02da01cc3668401012e002435e80ff019e1a0a004c07300121b34070810500fa01444358401012e05b43e185fd0e3e138402280cf0125011603c82a105d204fa004c0090017014402286588013002c0a680b70002040c004810501c221ac36285310e7e1b6c34c86bc816f01cc366400b820a025c03980e1052602dc005866b02da039c18c82ab0d86040420380cf0cfd002e07081050526002c155814b069621aa0a6c0510019052e0808682819f1f0c382886080e7014403980cf02060aca0a4c5310e6d03860a380e0828713e40a141058566040c08287390019051e058807c803b089400e4145829e1a52022c0450d2901a611280688103020434a414390661a52025c04b0d29050611286f0827f1f9c34a413585ae1a52091c26f0d29047e3e2869480b3016434a411d84321a5208ac2150d29044e13586948223087434a410f892a1a5202dc05b0d29043610d8694821308cc34a405d80ba1a52083c4970d2904160e286948207073434a4101838e1a5207fc73d0d2903f610b869481f708c434a40c789e215fa01ec3850fc2099401e84b680df0c1c197405190221a52008c16d0af2153430280ff024a048c21e844300de00441b583e7018d00f61a3840b0bae00f402885d2817b02f41b040f98a9218cc2d3858f0b6609fc27482fb0eae1b8c3bc8403028d03de24886ec81e71afc3c340ef81061c4a039c725001901560ef82b2802b0e142e987350bae0d1c2968353002a01cc3b2805481db15c434a40eb87a6022a074c3ff0a0d038e320863309b60bec3f7850708520fcc06840658d2a1f141964035806a03541ad83eb01c500d6032818502ba00d2063c5550bd5015e2848818806f14c401b405580aa0cf2014c4ff053600a2028c36d06d20d52017c057005d013e2f0883a801f01440278287001d014e3b380528187009c1948250808b030c02240c5818a031c03540e780021b0202ac5d50bcd0046008836b00a9037e05480de80d301a413b40e387261c82070c50909c5037e05a8518804713d4011402d89ea00b206ec4350331035e21a842681ab10d421940d188921b4a063c1970da503160c386d2817b103c36940bb88621b4a05ac41b0da502ce20c86d2816314d436940ad87ba1b4a055c1930da502a629986d281431224371407d80021b12019c28109de007c3ab801300fa18b42d9858f0e3e00ca01bc4fd0cd20c043c6833104da0532007c00f006d0216042829709ad0206005821b0102031a04ec42d028a10f204dc0a30fb501de03b86d8812b128c36c4093835e1b62045c78b0db1022641086d8810f117c36c408588aa1b6203cc45908e9019e22e86d880c711cc36c406188b207b202bc4530db1014e2778376803713d400d404d8602121a025c335066209cc3aa404789221c2a020c7a50f5e018201fc33506620c243a5403b892218ba018c099006100e620380f2806f13d4168877f021e0444105403584f2126a00dc02300361dfc168852708fa068404480048067008c00d82fb0ef206c43bf8527010e067c050402f89fe135a016c2ff05a205242944029843e0b7a011c2fd059e08ec293401d86b60d7c24c40138eae1bfc37e400f85120fa2003c8350146201a000c007000200cc3e5804680031a0c0098001000e003c011803307a600743b680970a461b4a011c033007e0f4c10183e301e2098c19185cb0aea165c36983d101261b941a28854803b0f8c13183230b9e181400e83d1012620c41a28022803b00d4351400f8f96001a000c00700260bbc35e84fd000200a400783d3072600dc023400f8632007400f87cb0115000601482f305d200041e9800f0d4a00b4017400f872613f42118245001d00be27e83d3072600dc01a84fd07a60e4c01b86790cea0a5401785470e360b841a4846102b20b2403180ed07da134201ac263006900de29781e0806b0f8c19285cb0cde15d436980a30b5100b61e9839309fa08940168423001f003c28b882d03ae115c05a402d8ffa097c43c866e8003000400e402980a600e2011c4290f09001e00386da801f015c1d840078026001c00f829f006603c418c84e907a60e4c00786b100461a0c3c584e5009a1cdc36c834908d61ca43c2849f01d610a4222827b0a4a13ac01686950c8a025c068800d0b62) (ReplayFast.packedGroup 6 0x2e405286fd001a152408a863301420422004c6c5000a026c060806b00320cac00880410d79001600786db00061a9400886bd050200f43628009003e001404b809501721bf4009800d0b4e152420183f70b1e1c7c31980f9005a08fc42286b10e6a0a5c03683070269001601e802709d600f436280150cb2003c36d80030d4a004435e828109d2002400f83f3006a1d5c00980f306c218b431c86370132029c23b858f0e3e16c4302802d003608fc17481230d0606dc0118005071205dc16a83e50621004600c803d0d8a0044194809b018201ac07e82dd00f202a42754011807a1b14008801d006a022c1b084ff0222013435880250051004601e86c50536035c28084ff06c2017404580c9002200ca014c03d0d8a009c017801d0022030c014808106c100be362803d004e00d41b08111005e0b74019c07700c900be01e86c500120c1401780d501ce1a0a00cc03700721af4362803d0012003c36d80030d4a0064358803307ee03e41bc84ea806f00e435e86c5006e026c060806b023e010601e800f0db6000c35283f3006a022c05f80f306c206cc08e80fa80731b1401c8037806e1af400786db00061a94140803d0d8a002407686b100660fcc1fb80f90ff613aa017c6c5007a009c00786db09d2000c35282e900221d541b8803500b20d84065839305b200ba01ec00f0db6002436680030d4a005426086588073026c0608755023e0cba01bc04b0d89007600e8025812a02e400640118eaa004416d80dc803b030c02380730039004602c80dd008e020403980b900ce0032004c147002201f435e8061001202b405980d1004a0ccc05d811e804b1af400480ad00c202cc068815f023e0cd2004c0090d9a018407686b1001e1b6c00186a509de0a0417480150cb20e2c02f80750026169c2a480d901b60fe420485090b1e11ec038401180021b14030804a801f01f4298801100ae005432c80250112003c24480030d4a00f435880370d7a0a0401c859e807b015c00a865900061a9400780250112122402f8039809e16b2012c057004a003c00a84890c221a0c12e80030d4a19643fe81f6804b1a0c00186a50f521964007810f020e0d8440b838b0d9a13ec28a8025019a0fcc1e684470ae615ea007c7df001e004639b86cc801f00e41b0800f07aa1af407180570802138c1e484f500061a9414080af003e0a9408584470b4e15cc2ff863f0f52163c0b8809d00861962007c03906c2038c1ea86bd09ea0bec28c851301be0fcc266800f00061a94057801f097a169c2d787a900f61c7c32c83c9018e0042007c0030d4a0bec25e85a70b5e1ea42c7854d0cb2003c031403989f6144a013c08b00ba011a00ec05b0019006607680c10136047c0374009865e0cc408980c4800700043628257003a1a0c0018009007200f43928027055a0acc1488019076a0fcc028403d8d9a000c36d801d0d06002424884e9004203a201cc0030db6002400e86830072008631a85e101550076010800900061b6c24880150e92007432c800d039618bc05b40218042002400186db0922000436280b1011211b4405402184a60082015c0150cb100860f7800900061b6c3a4801d0faa003419b873f0566008435886bd040e014c049401d80021b1400a86590012000c36d849105260ab43fc862f04ad000e00086c5001214c40708003002a00ac129825d065e0cd4341815101a61d2403f803d0faa0a4c39282ad003a024404684fb0ec6035404183c6807b0cdc022402b80561d2401e87250faa015201ec0010d8a14c40158089002a196400180e10d9a1d8c24f846b01e9007629880090a2a144c439801d019d00ae00a800301c2000436285310012010400e80490056133c01e40498002052436240418a6200242898519099e0ab401583ad103100f628a8873019d000e07080010d8a14c40048003099e0a4c14887630a2621ac00684890566072c0d9868304ba012423581f680070004362853100120ab415587f910d61f540d3868304ba000c01e8087017a027c1b08331066a13e43f580690486144c35e8489101a0ba427a83170bb2138c16283bb0109000e00480010d8a0aac15687f90faa1a0c12e8531004e1b3404786590366025c282819d0006058402040cd8a261454439810f007a0d82011c01f004600b43e3402b85560ab40a0802b0199038e043851881bb016406440d7821a019c04082e480a70bec02940d382420372067c12101ad033609080d2819704cc33740c9827219ba061c1370cdd03060c0866e80b3016433740bf826219ba02dc05b0cdd02f6095866e8173032c33740b7819219ba054c1270cdd0296096866e813f04bc337409b831e19ba04ac0b90cdd023e05f866e80bb0174337408b884219ba043c4250cdd020608d866e80f304a43374077822e19ba039c1190cdd01c627780e2804b02a401240638802018a033c29b0101018e052816d0249011610381ff008a018a028c6db08e201ca023c13d0cdd010e140801f0136008c171403d882a19ba01ac4130cdd002e0dc800a804f0334337401587b60052012c14300a202f428a4015802a000401a86c4802b009c02183ff01e2009404586110d060f2c02384a1093a00f424880090d4a007c2ae848f09d218b431986370e3e177c302809d0ffe005201ec3cb070a0ffc27485070cce18cc31a842d0856)) (q (ReplayFast.packedGroup 3 0x6fa002c001001e1b6c00186a501c220d431c854f0d0615ec0154001800200340f780030d4a003c36d80050922005400586590c6a13042f086cd1076024c3894001801a002400086c500c202c401f400d801a0014341800f0db60084005400d800a000c35287fd00fa0184004800500061a9400786db016202d410086bc8013003c36d84e90d620014004800d001618b438f80eb01de178a004c00300121a92006c0030d4a005432c80050d6209fc366859f0a9218cc005c00f10ca1b6a004c27f001e1b6c0058682800b000401e800909d61b14002809b018201ac00c832b00221af401e800f0db6000c3528097012a) (ReplayFast.packedGroup 1 0x800f0db6000c35280e1106a18e42c485b1000a07bc00a8659000e05b405180310e8e0a9400b82830076)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076739 : (runProg 6 (evenMask 217) (s2076739,get4 s2076739 0) p2076739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h36 h43 h50 h56 h58 h60 h63 h64 h92 h94 h100 h114 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u107 := (R (R (R Z4141 u43 43) u50 50) u114 114)
  have u124 := (R (R (R Z4155 u50 50) u60 60) u114 114)
  have good : Claims4 f s2076739 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1018 u92 92),Z2342,Z3760⟩,⟨(R u71 Z368 71),(R u57 Z1242 57),(R u101 Z2729 101),Z3992⟩,⟨Z576,Z1580,(R u121 Z3150 121),Z576⟩,⟨Z787,(R u56 Z2025 56),Z3446,Z787⟩⟩,⟨⟨(R u65 Z63 65),(R Z1072 u69 69),Z2373,Z3832⟩,⟨Z451,(R (R Z1309 u28 28) u30 30),(R u63 (R u56 Z2815 56) 63),Z4025⟩,⟨Z652,(R (R Z1630 u30 30) u64 64),(R u63 Z3230 63),Z652⟩,⟨(R u1 Z817 1),Z2135,Z3524,(R u1 Z817 1)⟩⟩,⟨⟨Z178,(R u71 Z1161 71),(R Z2460 u64 64),Z3883⟩,⟨Z479,(R (R Z1389 u92 92) u123 123),(R u57 Z2924 57),Z4070⟩,⟨(R u7 Z710 7),(R (R (R Z1759 u97 97) u100 100) u114 114),Z3324,(R u7 Z710 7)⟩,⟨Z891,(R (R u107 Z2219 107) u123 123),Z3591,Z891⟩⟩,⟨⟨(R u7 Z305 7),Z1199,Z2636,Z3961⟩,⟨(R u107 Z523 107),(R Z1496 u94 94),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u107 Z523 107)⟩,⟨Z758,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3390,Z758⟩,⟨Z948,(R u124 Z2268 124),Z3656,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1023,Z2346,Z3764⟩,⟨(R u1 Z392 1),(R u57 Z1253 57),Z2753,Z3999⟩,⟨(R Z597 u92 92),Z1585,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z597 u92 92)⟩,⟨Z795,(R u56 Z2031 56),Z3458,Z795⟩⟩,⟨⟨(R u65 Z68 65),Z1099,Z2382,Z3866⟩,⟨Z455,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u56 Z2860 56),Z4032⟩,⟨Z682,Z1642,(R (R u63 Z3234 63) u64 64),Z682⟩,⟨(R u65 Z843 65),(R Z2142 u58 58),Z3564,(R u65 Z843 65)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u71 Z1169 71),Z2484,Z3940⟩,⟨Z483,(R Z1393 u123 123),(R (R u57 Z2929 57) u58 58),Z4077⟩,⟨(R u7 Z720 7),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3333,(R u7 Z720 7)⟩,⟨Z902,Z2223,Z3615,Z902⟩⟩,⟨⟨(R u71 Z330 71),Z1209,(R Z2646 u123 123),Z3965⟩,⟨Z531,Z1553,(R u63 (R u57 Z3106 57) 63),Z531⟩,⟨Z768,(R u37 Z1908 37),Z3424,Z768⟩,⟨Z961,(R u37 Z2296 37),Z3666,Z961⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1044 u5 5),Z2361,Z3803⟩,⟨(R u65 Z422 65),(R u121 Z1270 121),(R u56 Z2768 56),Z4008⟩,⟨Z605,(R Z1602 u127 127),(R Z3205 u122 122),Z605⟩,⟨Z799,(R u57 Z2074 57),Z3501,Z799⟩⟩,⟨⟨Z87,(R Z1123 u94 94),(R u107 Z2415 107),Z3875⟩,⟨Z467,(R (R Z1339 u94 94) u122 122),(R (R u56 Z2881 56) u64 64),(R (R Z4044 u50 50) u114 114)⟩,⟨Z693,(R (R Z1655 u92 92) u94 94),(R u124 Z3303 124),Z693⟩,⟨Z859,(R Z2166 u122 122),Z3570,Z859⟩⟩,⟨⟨Z264,Z1177,(R u57 Z2503 57),Z3944⟩,⟨Z487,(R Z1470 u30 30),(R u121 Z2942 121),Z4138⟩,⟨(R u71 Z739 71),(R u36 Z1842 36),Z3372,(R u71 Z739 71)⟩,⟨Z917,(R u36 Z2241 36),Z3619,Z917⟩⟩,⟨⟨(R u7 Z338 7),Z1220,(R u56 (R u36 Z2666 36) 56),Z3975⟩,⟨Z546,Z1558,(R u63 (R u57 Z3116 57) 63),Z546⟩,⟨Z773,(R u101 Z1934 101),Z3432,Z773⟩,⟨Z971,Z2325,Z3713,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1053,Z2368,Z3828⟩,⟨Z443,(R u121 Z1277 121),(R (R Z2802 u114 114) u120 120),Z4015⟩,⟨Z631,Z1606,(R (R Z3210 u94 94) u122 122),Z631⟩,⟨Z806,(R u121 (R u107 Z2102 107) 121),Z3512,Z806⟩⟩,⟨⟨Z158,(R u7 Z1135 7),Z2444,Z3879⟩,⟨Z473,(R Z1362 u28 28),(R u57 Z2919 57),Z4056⟩,⟨(R Z702 u94 94),(R u36 Z1723 36),Z3317,(R Z702 u94 94)⟩,⟨Z875,(R u107 Z2198 107),Z3577,Z875⟩⟩,⟨⟨Z287,(R u56 Z1191 56),Z2594,(R (R Z3954 u50 50) u114 114)⟩,⟨Z496,Z1485,(R u63 (R u57 Z3010 57) 63),(R (R Z4153 u50 50) u114 114)⟩,⟨(R u71 Z746 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3384,(R u71 Z746 71)⟩,⟨(R Z940 u3 3),(R u107 Z2256 107),Z3651,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1232 u120 120),(R u37 Z2703 37),Z3982⟩,⟨(R Z569 u28 28),Z1564,(R u121 Z3136 121),(R Z569 u28 28)⟩,⟨Z777,(R u101 Z1939 101),Z3437,Z777⟩,⟨(R Z995 u28 28),Z2335,Z3756,(R Z995 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1020 u92 92),Z2343,Z3761⟩,⟨Z386,(R u57 Z1244 57),(R u101 Z2736 101),(R (R Z3993 u50 50) u114 114)⟩,⟨Z594,Z1581,(R Z3155 u127 127),Z594⟩,⟨Z788,(R u56 Z2027 56),Z3449,Z788⟩⟩,⟨⟨(R u65 Z64 65),(R Z1073 u69 69),Z2374,Z3833⟩,⟨Z452,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z2853 u103 103) u120 120) u127 127),Z4027⟩,⟨(R Z675 u30 30),(R (R Z1631 u28 28) u64 64),(R u63 Z3231 63),(R Z675 u30 30)⟩,⟨(R u1 Z823 1),(R Z2138 u58 58),Z3525,(R u1 Z823 1)⟩⟩,⟨⟨Z179,(R u71 Z1163 71),(R Z2461 u64 64),Z3884⟩,⟨Z480,(R (R Z1390 u92 92) u123 123),(R u57 Z2925 57),Z4072⟩,⟨(R u7 Z713 7),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3325,(R u7 Z713 7)⟩,⟨Z892,(R (R u107 Z2220 107) u123 123),Z3596,Z892⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u56 Z1200 56),(R Z2642 u123 123),Z3962⟩,⟨Z525,(R Z1497 u94 94),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z525⟩,⟨Z761,Z1905,Z3393,Z761⟩,⟨Z952,(R u37 Z2278 37),Z3660,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1025,Z2347,Z3787⟩,⟨(R u1 Z398 1),(R u57 Z1254 57),(R u56 Z2755 56),Z4000⟩,⟨(R Z598 u92 92),Z1590,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z598 u92 92)⟩,⟨Z796,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3469,Z796⟩⟩,⟨⟨(R u65 Z69 65),(R Z1102 u30 30),(R u63 Z2385 63),Z3868⟩,⟨Z456,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u56 Z2862 56),Z4034⟩,⟨Z685,Z1652,(R (R u63 Z3235 63) u64 64),Z685⟩,⟨(R u65 Z847 65),(R Z2143 u58 58),Z3566,(R u65 Z847 65)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u71 Z1172 71),Z2485,Z3941⟩,⟨Z484,Z1447,(R u121 Z2939 121),Z4133⟩,⟨(R u7 Z723 7),(R u36 Z1830 36),Z3335,(R u7 Z723 7)⟩,⟨Z904,(R u36 Z2234 36),Z3616,Z904⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1210,Z2647,Z3971⟩,⟨(R u107 Z535 107),Z1554,(R u57 Z3110 57),(R u107 Z535 107)⟩,⟨Z770,(R u37 Z1909 37),Z3425,Z770⟩,⟨(R Z966 u67 67),(R u101 Z2304 101),Z3670,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1046 u5 5),Z2362,Z3823⟩,⟨(R u65 Z424 65),(R u121 Z1271 121),(R u56 Z2769 56),Z4010⟩,⟨Z609,(R Z1603 u127 127),(R (R Z3206 u94 94) u122 122),Z609⟩,⟨Z800,(R u121 (R u107 Z2093 107) 121),Z3503,Z800⟩⟩,⟨⟨Z141,(R Z1126 u94 94),(R (R Z2432 u103 103) u127 127),Z3876⟩,⟨Z469,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R u56 Z2883 56) u64 64),Z4045⟩,⟨(R Z699 u94 94),(R Z1656 u94 94),Z3306,(R Z699 u94 94)⟩,⟨Z864,(R Z2167 u122 122),Z3572,Z864⟩⟩,⟨⟨(R Z269 u5 5),Z1182,(R u121 Z2525 121),Z3945⟩,⟨Z488,(R Z1471 u30 30),(R u121 Z2943 121),(R (R Z4147 u50 50) u114 114)⟩,⟨(R u71 Z740 71),(R u36 Z1843 36),Z3375,(R u71 Z740 71)⟩,⟨Z919,(R u124 (R u107 Z2252 107) 124),Z3620,Z919⟩⟩,⟨⟨(R u7 Z339 7),Z1222,(R u124 Z2682 124),Z3978⟩,⟨Z547,(R u63 Z1560 63),(R u63 (R u57 Z3117 57) 63),Z547⟩,⟨Z774,(R u101 Z1936 101),Z3433,Z774⟩,⟨(R Z991 u28 28),Z2329,Z3715,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1054,Z2369,Z3829⟩,⟨Z444,(R u121 Z1279 121),Z2806,Z4017⟩,⟨Z635,(R (R Z1627 u28 28) u30 30),(R u63 Z3225 63),Z635⟩,⟨Z808,(R u121 (R u107 Z2106 107) 121),Z3515,Z808⟩⟩,⟨⟨(R u36 Z159 36),(R u7 Z1145 7),(R Z2456 u64 64),Z3880⟩,⟨Z476,(R Z1363 u28 28),(R u57 Z2921 57),Z4058⟩,⟨(R Z703 u94 94),(R u36 Z1727 36),Z3319,(R Z703 u94 94)⟩,⟨Z876,(R u107 Z2200 107),Z3578,Z876⟩⟩,⟨⟨Z290,Z1193,Z2616,Z3955⟩,⟨Z499,Z1489,(R u63 (R u57 Z3012 57) 63),(R (R Z4156 u50 50) u114 114)⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),Z3385,(R u71 Z748 71)⟩,⟨(R Z943 u3 3),(R u124 (R u107 Z2259 107) 124),Z3652,(R Z943 u3 3)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1233 u120 120),(R u37 Z2710 37),Z3983⟩,⟨(R Z570 u28 28),(R u63 Z1566 63),(R u121 Z3137 121),(R Z570 u28 28)⟩,⟨Z778,(R u101 Z1940 101),Z3439,Z778⟩,⟨(R Z996 u28 28),Z2339,Z3757,(R Z996 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1021 u92 92),Z2344,Z3762⟩,⟨Z387,(R u57 Z1245 57),(R u101 Z2745 101),Z3994⟩,⟨(R Z595 u92 92),Z1582,Z3158,(R Z595 u92 92)⟩,⟨Z790,(R u56 (R u36 Z2028 36) 56),Z3452,Z790⟩⟩,⟨⟨(R u65 Z65 65),Z1076,Z2375,Z3854⟩,⟨Z453,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2856 u103 103) u120 120) u127 127),(R (R Z4028 u50 50) u114 114)⟩,⟨(R Z678 u30 30),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u63 Z3232 63) u64 64),(R Z678 u30 30)⟩,⟨(R u1 Z830 1),(R Z2140 u58 58),Z3528,(R u1 Z830 1)⟩⟩,⟨⟨Z181,(R u71 Z1165 71),Z2464,Z3886⟩,⟨Z481,(R (R Z1391 u92 92) u123 123),(R u57 Z2927 57),(R (R Z4073 u50 50) u114 114)⟩,⟨(R u7 Z714 7),Z1765,Z3327,(R u7 Z714 7)⟩,⟨Z895,(R (R u107 Z2221 107) u123 123),Z3613,Z895⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1201 56),(R Z2644 u123 123),Z3963⟩,⟨(R u107 Z526 107),(R Z1498 u94 94),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u107 Z526 107)⟩,⟨Z764,(R u37 Z1906 37),Z3395,Z764⟩,⟨Z956,(R u37 Z2285 37),Z3663,Z956⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1028,Z2348,Z3789⟩,⟨(R u65 Z415 65),(R u121 Z1265 121),Z2762,Z4001⟩,⟨Z599,Z1591,(R (R Z3182 u30 30) u64 64),Z599⟩,⟨Z797,Z2064,Z3470,Z797⟩⟩,⟨⟨(R u65 Z70 65),Z1109,(R u63 Z2392 63),Z3873⟩,⟨Z457,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u56 Z2869 56),Z4035⟩,⟨Z689,(R (R Z1653 u92 92) u94 94),(R (R u63 Z3236 63) u64 64),Z689⟩,⟨(R u65 Z849 65),Z2156,Z3568,(R u65 Z849 65)⟩⟩,⟨⟨Z247,(R u71 Z1174 71),Z2487,Z3942⟩,⟨Z485,(R Z1468 u30 30),(R u121 Z2940 121),(R (R Z4134 u50 50) u114 114)⟩,⟨(R u71 Z733 71),(R u36 Z1831 36),Z3337,(R u71 Z733 71)⟩,⟨Z907,Z2236,Z3617,Z907⟩⟩,⟨⟨Z334,Z1213,(R u56 (R u36 Z2653 36) 56),Z3973⟩,⟨(R u107 Z538 107),Z1556,(R u57 Z3111 57),(R u107 Z538 107)⟩,⟨Z771,(R u37 Z1911 37),Z3427,Z771⟩,⟨(R Z969 u67 67),(R u101 Z2311 101),Z3708,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1050,Z2365,Z3826⟩,⟨Z436,(R u121 Z1274 121),Z2788,(R (R Z4011 u50 50) u114 114)⟩,⟨(R Z621 u5 5),(R Z1604 u127 127),(R (R Z3207 u94 94) u122 122),(R Z621 u5 5)⟩,⟨Z801,(R u121 Z2096 121),Z3509,Z801⟩⟩,⟨⟨Z155,(R Z1127 u94 94),Z2435,Z3877⟩,⟨Z470,Z1341,(R (R u56 Z2884 56) u64 64),Z4048⟩,⟨Z700,(R (R Z1658 u92 92) u94 94),(R u124 Z3309 124),Z700⟩,⟨Z865,(R Z2168 u122 122),Z3574,Z865⟩⟩,⟨⟨(R Z270 u5 5),Z1187,(R u121 Z2529 121),Z3951⟩,⟨Z490,(R Z1472 u30 30),(R u121 Z2944 121),Z4148⟩,⟨(R u71 Z742 71),(R u36 Z1844 36),Z3380,(R u71 Z742 71)⟩,⟨Z922,(R u107 Z2253 107),Z3635,Z922⟩⟩,⟨⟨(R u7 Z340 7),Z1225,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3980⟩,⟨Z551,(R u63 Z1562 63),(R u63 (R u57 Z3118 57) 63),Z551⟩,⟨Z775,(R u101 Z1937 101),Z3434,Z775⟩,⟨(R Z992 u28 28),Z2330,Z3752,(R Z992 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1058,Z2371,Z3830⟩,⟨Z446,(R u121 Z1280 121),(R u63 (R u56 Z2808 56) 63),Z4018⟩,⟨(R Z647 u69 69),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u63 Z3228 63),(R Z647 u69 69)⟩,⟨Z809,Z2117,Z3519,Z809⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1146 7),(R Z2458 u64 64),Z3881⟩,⟨Z477,(R Z1364 u28 28),(R u57 Z2922 57),(R (R Z4059 u50 50) u114 114)⟩,⟨(R Z704 u94 94),(R (R Z1737 u33 33) u50 50),Z3321,(R Z704 u94 94)⟩,⟨Z878,(R u107 Z2205 107),Z3579,Z878⟩⟩,⟨⟨Z293,(R u56 Z1195 56),Z2626,Z3958⟩,⟨(R (R Z515 u3 3) u43 43),(R Z1494 u94 94),(R u57 Z3014 57),Z4160⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z3386,(R u71 Z749 71)⟩,⟨Z945,(R u124 Z2261 124),Z3653,Z945⟩⟩,⟨⟨Z360,Z1235,(R u37 Z2716 37),Z3984⟩,⟨(R Z571 u28 28),(R u63 Z1568 63),(R u121 Z3138 121),(R Z571 u28 28)⟩,⟨Z779,(R u101 Z1941 101),Z3443,Z779⟩,⟨Z1006,Z2340,Z3758,Z1006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1022 u92 92),Z2345,Z3763⟩,⟨(R u1 Z389 1),(R u57 Z1248 57),Z2748,Z3997⟩,⟨(R Z596 u92 92),Z1584,(R (R Z3179 u58 58) u64 64),(R Z596 u92 92)⟩,⟨Z794,(R u36 Z2029 36),Z3456,Z794⟩⟩,⟨⟨(R u65 Z67 65),Z1095,Z2377,Z3861⟩,⟨Z454,(R (R Z1312 u28 28) u58 58),(R (R (R Z2857 u103 103) u120 120) u127 127),Z4029⟩,⟨Z679,Z1641,(R (R u63 Z3233 63) u64 64),Z679⟩,⟨(R u65 Z840 65),(R Z2141 u58 58),Z3563,(R u65 Z840 65)⟩⟩,⟨⟨Z184,(R u71 Z1167 71),Z2471,Z3939⟩,⟨Z482,(R (R Z1392 u92 92) u123 123),(R u57 Z2928 57),Z4074⟩,⟨(R u7 Z716 7),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3328,(R u7 Z716 7)⟩,⟨Z901,(R (R u107 Z2222 107) u123 123),Z3614,Z901⟩⟩,⟨⟨(R u71 Z321 71),(R u56 Z1202 56),(R Z2645 u123 123),Z3964⟩,⟨(R u107 Z529 107),Z1499,Z3105,(R u107 Z529 107)⟩,⟨Z765,(R u37 Z1907 37),Z3397,Z765⟩,⟨Z958,(R u37 Z2291 37),Z3665,Z958⟩⟩⟩,⟨⟨⟨Z35,Z1032,Z2358,Z3801⟩,⟨(R u65 Z418 65),(R u121 Z1268 121),(R u56 Z2767 56),Z4002⟩,⟨Z602,(R Z1601 u127 127),(R (R (R Z3184 u30 30) u58 58) u64 64),Z602⟩,⟨Z798,(R u57 Z2070 57),Z3488,Z798⟩⟩,⟨⟨(R u65 Z71 65),Z1121,(R (R Z2404 u39 39) u43 43),Z3874⟩,⟨Z459,(R (R Z1338 u92 92) u122 122),(R (R u56 Z2880 56) u64 64),Z4043⟩,⟨Z691,(R (R Z1654 u92 92) u94 94),(R u124 Z3302 124),Z691⟩,⟨(R u65 Z856 65),(R Z2164 u122 122),Z3569,(R u65 Z856 65)⟩⟩,⟨⟨Z261,(R u71 Z1175 71),(R u57 Z2499 57),Z3943⟩,⟨Z486,(R Z1469 u30 30),(R u121 Z2941 121),Z4135⟩,⟨(R u71 Z736 71),(R u36 Z1839 36),Z3339,(R u71 Z736 71)⟩,⟨(R Z913 u114 114),(R u36 Z2238 36),Z3618,(R Z913 u114 114)⟩⟩,⟨⟨(R u7 Z335 7),Z1219,(R u56 Z2654 56),(R (R Z3974 u50 50) u114 114)⟩,⟨(R Z540 u67 67),(R u63 Z1557 63),(R u57 Z3112 57),(R Z540 u67 67)⟩,⟨Z772,(R u37 Z1913 37),Z3430,Z772⟩,⟨Z970,(R u101 Z2317 101),Z3710,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1051,Z2367,Z3827⟩,⟨Z440,(R u121 Z1276 121),Z2799,Z4012⟩,⟨Z628,(R Z1605 u127 127),(R (R Z3209 u94 94) u122 122),Z628⟩,⟨Z804,(R u121 Z2100 121),Z3510,Z804⟩⟩,⟨⟨(R u36 Z156 36),(R Z1128 u94 94),Z2437,Z3878⟩,⟨Z472,Z1355,(R (R u56 Z2885 56) u64 64),Z4050⟩,⟨(R Z701 u94 94),Z1712,(R (R Z3314 u120 120) u127 127),(R Z701 u94 94)⟩,⟨Z866,(R Z2169 u122 122),Z3575,Z866⟩⟩,⟨⟨(R Z272 u5 5),(R u56 Z1189 56),(R u121 Z2532 121),Z3953⟩,⟨Z493,Z1473,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4151⟩,⟨(R u71 Z745 71),(R u37 Z1875 37),Z3382,(R u71 Z745 71)⟩,⟨Z926,(R u124 (R u107 Z2255 107) 124),Z3644,Z926⟩⟩,⟨⟨(R u7 Z341 7),(R Z1231 u120 120),Z2700,Z3981⟩,⟨(R Z567 u28 28),(R u63 Z1563 63),(R u57 Z3123 57),(R Z567 u28 28)⟩,⟨Z776,(R u101 Z1938 101),Z3436,Z776⟩,⟨(R Z994 u28 28),Z2332,Z3754,(R Z994 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1067,Z2372,Z3831⟩,⟨Z450,Z1288,(R u63 (R u56 Z2811 56) 63),Z4019⟩,⟨(R Z651 u69 69),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u63 Z3229 63),(R Z651 u69 69)⟩,⟨(R u1 Z814 1),Z2124,Z3522,(R u1 Z814 1)⟩⟩,⟨⟨(R u36 Z161 36),(R u7 Z1148 7),(R Z2459 u64 64),Z3882⟩,⟨Z478,(R Z1366 u28 28),(R u57 Z2923 57),Z4063⟩,⟨(R u7 Z707 7),Z1756,Z3322,(R u7 Z707 7)⟩,⟨(R Z887 u50 50),(R (R u107 Z2217 107) u123 123),Z3589,(R Z887 u50 50)⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1197 56),Z2630,Z3960⟩,⟨(R (R Z519 u3 3) u43 43),(R Z1495 u94 94),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z519 u3 3) u43 43)⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),Z3388,(R u71 Z751 71)⟩,⟨Z947,(R u124 Z2265 124),Z3654,Z947⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z1239 57),Z2722,Z3990⟩,⟨(R Z572 u28 28),(R u63 Z1569 63),(R u121 Z3149 121),(R Z572 u28 28)⟩,⟨Z780,Z2011,Z3445,Z780⟩,⟨(R Z1017 u92 92),Z2341,Z3759,(R Z1017 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2076739 ok2076739)
