import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (lf 106113677893785) (lf 33538661785629) (lf 1062977070777794724)) (node (node (lf 110512261177481) (lf 11543830572) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 5167947781) (lf 7449747505)) (node (node (lf 14161240211) (lf 11274936360) (lf 14161240211) (lf 14161240211)) (lf 130303739076749) (lf 15906480325) (lf 210014103650366)) (node (node (lf 981871590655615122) (lf 15436611648) (lf 981871590655615122) (lf 981871590655615122)) (lf 12282388643) (lf 8389402717) (lf 3260711))) (node (node (node (lf 1597603) (lf 3440993) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 34638576148527) (lf 136904835915977)) (node (node (lf 112711552966797) (lf 1867911) (lf 112711552966797) (lf 112711552966797)) (lf 89464347790445215167578120) (lf 57729796874311) (lf 2056371)) (node (node (lf 30238247673875) (lf 123156845821996) (lf 30238247673875) (lf 30238247673875)) (lf 12819243183) (lf 5436448841) (lf 3326211)) (node (node (lf 990879889489084564) (lf 13422420040) (lf 990879889489084564) (lf 990879889489084564)) (lf 99517749035156) (lf 1008927827197264028) (lf 3424565))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (lf 10773096719422698307588) (lf 864796144299327646) (lf 16040960235)) (node (node (lf 927837191354318982) (lf 109961363914776) (lf 927837191354318982) (lf 927837191354318982)) (lf 1400875) (lf 7969930299079227113608) (lf 1024123)) (node (node (lf 153933775577110) (lf 16644472884) (lf 153933775577110) (lf 153933775577110)) (lf 4362477613) (lf 2785348) (lf 3244303)) (node (node (lf 12819112095) (lf 16913129596) (lf 12819112095) (lf 12819112095)) (lf 9076653868811560468630) (lf 53332690051105) (lf 3277117))) (node (node (node (lf 40133315338245) (lf 3506557) (lf 40133315338245) (lf 40133315338245)) (lf 125906229436549) (lf 140750441922736) (lf 139104127590605)) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (lf 1417261) (lf 1794255) (lf 1711436586065559612)) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (lf 864788446778294416) (lf 6241869851) (lf 3195163)) (node (lf 53328528777233) (lf 35738222026805) (lf 1859683) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (lf 123708011454621) (lf 95509714830349899919622172) (lf 9076870068535266394310)) (node (node (lf 1155085) (lf 12214919222) (lf 1155085) (lf 1155085)) (lf 127005875298467) (lf 125907840311429) (lf 1657385143260282928)) (node (node (lf 99516339626131) (lf 15436415016) (lf 99516339626131) (lf 99516339626131)) (lf 1062944631225090188) (lf 15906480269) (lf 141303956119745)) (node (node (lf 10478164982626875817996) (lf 13423370312) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1482805) (lf 8389369933) (lf 3424553))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 4228341791) (lf 136904835899561)) (node (node (lf 385041) (lf 2031751) (lf 385041) (lf 385041)) (lf 97318121824421) (lf 12101424440460528091144) (lf 16712130791)) (node (node (lf 3691192343) (lf 138550008840236) (lf 3691192343) (lf 3691192343)) (lf 16040452267) (lf 5436416017) (lf 3449251)) (node (node (lf 1302559) (lf 15436677192) (lf 1302559) (lf 1302559)) (lf 30239992635415) (lf 1826911) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499043) (lf 1581121) (lf 16040943787)) (node (node (lf 5435957261) (lf 15302066200) (lf 5435957261) (lf 5435957261)) (lf 10994736874783114616866) (lf 8560262142083443753096) (lf 1007723)) (node (node (lf 84122774184073) (lf 12214362166) (lf 84122774184073) (lf 84122774184073)) (lf 4362477585) (lf 22952001558) (lf 3490067)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665770) (lf 1585320401457348640) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (lf 8412526037914533249156) (lf 140750441808032) (lf 1067481769849749676)) (node (node (lf 1204243) (lf 15302098972) (lf 1204243) (lf 1204243)) (lf 90673421184014633310388236) (lf 1053962173398220994) (lf 141304224768221)) (node (node (lf 10404224882845128286226) (lf 123157785346106) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3557187619) (lf 14832853203) (lf 3391773)) (node (lf 53330676293657) (lf 33539064504365) (lf 15369789603) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 35738356244535) (lf 9076870068535266164902)) (node (node (lf 9887797112474236461060) (lf 12886007872) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8486322024707295297670) (lf 1026932878448541828) (lf 811059)) (node (node (lf 99516339626117) (lf 100067101294636) (lf 99516339626117) (lf 99516339626117)) (lf 4228259887) (lf 778319) (lf 3162371)) (node (node (lf 88521223397517) (lf 1867843) (lf 88521223397517) (lf 88521223397517)) (lf 169328817643570) (lf 139103322218715) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3391851) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 106115691405495) (lf 1117020815994978472)) (node (node (lf 9961593105864873607174) (lf 92369177608216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447385737) (lf 119310502125765) (lf 141303956299993)) (node (node (lf 100615582834835) (lf 12080144436) (lf 100615582834835) (lf 100615582834835)) (lf 8781505959783715651750) (lf 123709085556881) (lf 3383707)) (node (node (lf 6375612447) (lf 15034081376) (lf 6375612447) (lf 6375612447)) (lf 1396146124410372118) (lf 6510338079) (lf 3506487))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (lf 95119098552453) (lf 1441187619047702560) (lf 7315742765)) (node (node (lf 3288604689) (lf 92369446043676) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 745551) (lf 16980599019)) (node (node (lf 88520954912905) (lf 13893025846) (lf 88520954912905) (lf 88520954912905)) (lf 106114751766697) (lf 136904298930329) (lf 3326231)) (node (node (lf 35736342749213) (lf 2031846) (lf 35736342749213) (lf 35736342749213)) (lf 138001528610971) (lf 123709890961569) (lf 3522881))) (node (node (node (lf 84122371432581) (lf 3539327) (lf 84122371432581) (lf 84122371432581)) (lf 30239321546787) (lf 811075) (lf 7449960495)) (node (node (lf 10134659219) (lf 94569274638376) (lf 10134659219) (lf 10134659219)) (lf 97318390292621) (lf 6241755205) (lf 140754468946140)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 3691405331) (lf 14698569883) (lf 3522845)) (node (lf 87046201075363972919820304) (lf 68723570860077) (lf 130307766132963) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 8265006124671490523280) (lf 35738356211759) (lf 197919140020264)) (node (node (lf 112710479126669) (lf 1695879) (lf 112710479126669) (lf 112710479126669)) (lf 26940786663433) (lf 1035941177349128326) (lf 2023635)) (node (node (lf 810733704834072708) (lf 13087637548) (lf 810733704834072708) (lf 810733704834072708)) (lf 7449468967) (lf 1827023) (lf 3227907)) (node (node (lf 88521223348365) (lf 2031683) (lf 88521223348365) (lf 88521223348365)) (lf 99517816152213) (lf 123709890863261) (lf 3440941))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 106115691372703) (lf 7449960547)) (node (node (lf 1302663) (lf 102264782405656) (lf 1302663) (lf 1302663)) (lf 8560081976655523119240) (lf 128106595147913) (lf 140754200477912)) (node (node (lf 819742003801809030) (lf 13893009460) (lf 819742003801809030) (lf 819742003801809030)) (lf 4362477615) (lf 14698569875) (lf 3195149)) (node (node (lf 6375596055) (lf 1884367) (lf 6375596055) (lf 6375596055)) (lf 1107989974220161190) (lf 123160269275294) (lf 3440955))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 125905424130181) (lf 141300197744817) (lf 13429788191944845393964)) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (lf 129205167022243) (lf 1695949) (lf 16846119099)) (node (node (lf 972865490711134356) (lf 16644489270) (lf 972865490711134356) (lf 972865490711134356)) (lf 864788446912544936) (lf 136354476007576) (lf 3473689)) (node (lf 18143888220177) (lf 1126004372998078618) (lf 9445746397716005191840) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 10470088732) (lf 110511187370117) (lf 110511187370117)) (lf 10846928735012479320070) (lf 1859779) (lf 131407344681134)) (node (node (lf 10403111059) (lf 105564391079976) (lf 10403111059) (lf 10403111059)) (lf 130303739125901) (lf 14027432133) (lf 7449862207)) (node (node (lf 120409073885339) (lf 12885549120) (lf 120409073885339) (lf 120409073885339)) (lf 12550840499) (lf 53332555816989) (lf 3178789)) (node (lf 106113677910169) (lf 68723839311925) (lf 1062977070778040484) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (lf 123705863938201) (lf 68723570810925) (lf 128108608643239)) (node (node (lf 110512261243017) (lf 12080021511) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 11953832472922519257092) (lf 7047094321)) (node (node (lf 7748434236364146507923) (lf 13892911144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 792728653582860428) (lf 13758931085) (lf 141304224751841)) (node (node (lf 981886983952621714) (lf 16644571200) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282388627) (lf 6510321693) (lf 3309863))) (node (node (node (lf 873787397950718084) (lf 3473761) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644097059) (lf 34638576148511) (lf 136904835915945)) (node (node (lf 918820095555379332) (lf 1884167) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940888539839889416) (lf 44535120453641) (lf 1859763)) (node (node (lf 1677910035) (lf 15302230060) (lf 1677910035) (lf 1677910035)) (lf 16040468655) (lf 6510223437) (lf 3350935)) (node (node (lf 990879889489084556) (lf 13893173320) (lf 990879889489084556) (lf 990879889489084556)) (lf 99517749035156) (lf 1135030266232520860) (lf 3473717))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (lf 95119098552483) (lf 864796144299262110) (lf 15906726115)) (node (node (lf 1187857) (lf 10201194520) (lf 1187857) (lf 1187857)) (lf 32438747504683) (lf 8560226109437932765320) (lf 8389615723)) (node (node (lf 153933305790472) (lf 138550545711156) (lf 153933305790472) (lf 153933305790472)) (lf 35737416572945) (lf 22817767492) (lf 3260687)) (node (node (lf 10671579287) (lf 15302656096) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 53332689952801) (lf 3277119))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 22541666164741) (lf 22541666164741)) (lf 6641602578041397330052) (lf 140750441922720) (lf 139104127590573)) (node (node (lf 14027071633) (lf 10469629980) (lf 14027071633) (lf 14027071633)) (lf 33538393350181) (lf 1794243) (lf 14020088513050138345532)) (node (node (lf 32437673631771) (lf 109963645616186) (lf 32437673631771) (lf 32437673631771)) (lf 1466419) (lf 6376087579) (lf 3244315)) (node (lf 53330676293661) (lf 35738222026797) (lf 1594332548849745954) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (lf 106113677861009) (lf 95509714816837451367415836) (lf 9076870068535266394278)) (node (node (lf 24740957921293) (lf 12482723847) (lf 24740957921293) (lf 24740957921293)) (lf 127005875364007) (lf 1026932878649893058) (lf 1657385142991847472)) (node (node (lf 86321931657349) (lf 16644374568) (lf 86321931657349) (lf 86321931657349)) (lf 1062946280693858444) (lf 8707854109071898083468) (lf 141304157634784)) (node (node (lf 10478164998020239958042) (lf 1695939) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 33538661834789) (lf 6241755165) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (lf 15235063971) (lf 4228309039) (lf 128108474212521)) (node (node (lf 647185) (lf 16912449543) (lf 647185) (lf 647185)) (lf 92919941079177) (lf 12101532526851584983048) (lf 16712130743)) (node (node (lf 3691175955) (lf 100067638165556) (lf 3691175955) (lf 3691175955)) (lf 12819226791) (lf 6510223377) (lf 3482023)) (node (node (lf 2214846491) (lf 16644636744) (lf 2214846491) (lf 2214846491)) (lf 34638307581975) (lf 6510338139) (lf 3408183))) (node (node (node (lf 73735) (lf 3424627) (lf 73735) (lf 73735)) (lf 125905692565667) (lf 35738356162593) (lf 9224444023324234498218)) (node (node (lf 2214731785) (lf 15436283928) (lf 2214731785) (lf 2214731785)) (lf 10994736881380318601250) (lf 647245) (lf 1007707)) (node (node (lf 119307280507029) (lf 13087719478) (lf 119307280507029) (lf 119307280507029)) (lf 97318524526761) (lf 22951804950) (lf 3211543)) (node (node (lf 14966841503) (lf 1884388) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550665754) (lf 1585320401457250336) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (lf 8412526040113556504708) (lf 1597507) (lf 1135037413930401964)) (node (node (lf 1812127763) (lf 15436316700) (lf 1812127763) (lf 1812127763)) (lf 90673421238059478307651596) (lf 1679437) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 15302344762) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557187603) (lf 16846135515) (lf 3440925)) (node (lf 53330676293649) (lf 33539064504349) (lf 15772475619) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 8265006124671624773784) (lf 35738356244527) (lf 9076870067985174806694)) (node (node (lf 9887797121270329483268) (lf 1105987) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1384489) (lf 1630279) (lf 203417839222834)) (node (node (lf 702645114753925252) (lf 102266124582956) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449485359) (lf 909391) (lf 3187075)) (node (node (lf 121506840682651) (lf 1867971) (lf 121506840682651) (lf 121506840682651)) (lf 169328347856932) (lf 123709890977949) (lf 3260715))) (node (node (node (lf 9592613182895642705925) (lf 3539307) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 24741763391523) (lf 106115691405487) (lf 1925227)) (node (node (lf 1302673) (lf 94568200896536) (lf 1302673) (lf 1302673)) (lf 128104984289417) (lf 128107132035271) (lf 141303956185305)) (node (node (lf 100615985504407) (lf 13087703092) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 123709085524113) (lf 3178761)) (node (node (lf 2080595991) (lf 1867855) (lf 2080595991) (lf 2080595991)) (lf 1396149973036613654) (lf 6510338079) (lf 3522871))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 125905692598437) (lf 11806208975238779502624) (lf 8389501005)) (node (node (lf 5436088337) (lf 94568469331996) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 876623) (lf 16980599003)) (node (node (lf 119307817394313) (lf 123157516910646) (lf 119307817394313) (lf 119307817394313)) (lf 97318390276241) (lf 136903761928345) (lf 3375385)) (node (node (lf 35736342749209) (lf 16913318012) (lf 35736342749209) (lf 35736342749209)) (lf 138001260044443) (lf 141302345441489) (lf 3547567))) (node (node (node (lf 92918464454789) (lf 10200743943) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 1614019) (lf 909359)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 130304007577771) (lf 5167947789) (lf 139105000063196)) (node (node (lf 120407194837147) (lf 12885450816) (lf 120407194837147) (lf 120407194837147)) (lf 3959840803) (lf 9224371956933029675162) (lf 3359007)) (node (lf 88521357631641) (lf 68723570860061) (lf 130307497681061) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 4362592311) (lf 136904835916005)) (node (node (lf 112711552868493) (lf 15033171975) (lf 112711552868493) (lf 112711552868493)) (lf 57727112224777) (lf 1646665) (lf 2023603)) (node (node (lf 810733705035423876) (lf 109962706092076) (lf 810733705035423876) (lf 810733705035423876)) (lf 7449600047) (lf 1958095) (lf 3252619)) (node (node (lf 121506840682645) (lf 2031811) (lf 121506840682645) (lf 121506840682645)) (lf 99517749035156) (lf 139103322218653) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (lf 24741763391493) (lf 105015911309487) (lf 7449960491)) (node (node (lf 1433735) (lf 105563317338136) (lf 1433735) (lf 1433735)) (lf 1044928033423917192) (lf 119310502109321) (lf 136905708339416)) (node (node (lf 819742003734659206) (lf 123157382692916) (lf 819742003734659206) (lf 819742003734659206)) (lf 35737416605737) (lf 119860928987282) (lf 3326221)) (node (node (lf 86441664369572614550798358) (lf 2031695) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1107989974220161174) (lf 122610177917086) (lf 3522875))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 99517413499013) (lf 141300197744801) (lf 139104127639781)) (node (node (lf 14026940557) (lf 105563585773596) (lf 14026940557) (lf 14026940557)) (lf 1053937981860438178) (lf 1679555) (lf 2072701)) (node (node (lf 972861642219094152) (lf 138550679928886) (lf 972861642219094152) (lf 972861642219094152)) (lf 797232803100295312) (lf 136354006106264) (lf 3490073)) (node (lf 35736342732825) (lf 1126004372998013082) (lf 9445746397716005126304) (lf 3211591))) (node (node (node (lf 110512261111941) (lf 11274616839) (lf 110512261111941) (lf 110512261111941)) (lf 96218610196643) (lf 1613893) (lf 7449976937)) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (lf 97318390243469) (lf 14832771277) (lf 210014909087838)) (node (node (lf 102815008776339) (lf 13893107776) (lf 102815008776339) (lf 102815008776339)) (lf 12148170915) (lf 8389369947) (lf 3162407)) (node (lf 123705863954585) (lf 35738221912093) (lf 8707908163813707907236) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 68723570810909) (lf 131407277777063)) (node (node (lf 7379382255801213173892) (lf 12080701492) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875314855) (lf 125907840344261) (lf 1657385143260479568)) (node (node (lf 86321931657363) (lf 123156577386536) (lf 86321931657363) (lf 86321931657363)) (lf 1062946280693907620) (lf 15906611405) (lf 141304224751809)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 12550824099) (lf 53332555702301) (lf 3375401))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (lf 6644129827) (lf 4228341815) (lf 128108608430249)) (node (node (lf 918828891648401540) (lf 1884295) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331929608) (lf 57729259986953) (lf 1728691)) (node (node (lf 30238650343447) (lf 15436447788) (lf 30238650343447) (lf 30238650343447)) (lf 11745452199) (lf 6510223433) (lf 3391749)) (node (node (lf 990878240020267148) (lf 123158724870216) (lf 990878240020267148) (lf 990878240020267148)) (lf 12148048020) (lf 1135028616763637916) (lf 3506485))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (lf 99517145063587) (lf 864796144030826654) (lf 15906726059)) (node (node (lf 1140957193) (lf 13892780056) (lf 1140957193) (lf 1140957193)) (lf 32438613270563) (lf 8560262138234951729288) (lf 8389615707)) (node (node (lf 1261025489527685128) (lf 102266795671606) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4362477609) (lf 22817767492) (lf 3293455)) (node (node (lf 12819095707) (lf 15436873824) (lf 12819095707) (lf 12819095707)) (lf 33539064422427) (lf 1585320401457348688) (lf 3350935))) (node (node (node (lf 40134925950981) (lf 3359103) (lf 40134925950981) (lf 40134925950981)) (lf 8412526040113757855906) (lf 1153027620231053472) (lf 130307497500845)) (node (node (lf 14027202705) (lf 13892812828) (lf 14027202705) (lf 14027202705)) (lf 90671650296583557193433100) (lf 1925315) (lf 1711436585126035516)) (node (node (lf 32437539397651) (lf 12482895930) (lf 32437539397651) (lf 32437539397651)) (lf 3691421747) (lf 12765696389844770185242) (lf 3277083)) (node (lf 35736342700049) (lf 35738222026781) (lf 15504023779) (lf 3375433)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (lf 123705863905425) (lf 95509714830349899516968988) (lf 8781695141208057757862)) (node (node (lf 24740957888517) (lf 12483354682) (lf 24740957888517) (lf 24740957888517)) (lf 6715398561535624495238) (lf 918844288368394372) (lf 1657384043480219696)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 663631) (lf 141304157438144)) (node (node (lf 10478164998020239958028) (lf 15033172035) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1387141674136125476) (lf 8389369885) (lf 3506473))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (lf 11476983971) (lf 4228309023) (lf 136904835670185)) (node (node (lf 647199) (lf 16912539772) (lf 647199) (lf 647199)) (lf 128104447402149) (lf 12101532530700077023240) (lf 16577781943)) (node (node (lf 3691241495) (lf 102266661453876) (lf 3691241495) (lf 3691241495)) (lf 16040452263) (lf 101553310987325458780586000) (lf 3514795)) (node (node (lf 2214846487) (lf 138551887888456) (lf 2214846487) (lf 2214846487)) (lf 1396149973036711974) (lf 6510338139) (lf 3424567))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (lf 125906229436579) (lf 11806208975238779502624) (lf 1941613)) (node (node (lf 3288473609) (lf 16644243480) (lf 3288473609) (lf 3288473609)) (lf 102816082665643) (lf 745549) (lf 1007675)) (node (node (lf 119307817394327) (lf 109963377180726) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783085) (lf 136904298930377) (lf 3227927)) (node (node (lf 8191210140627843104918) (lf 2031844) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178124557991190806554) (lf 1585320401323032608) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 8412526040113757855876) (lf 565315) (lf 1957999)) (node (node (lf 3422740499) (lf 16644276252) (lf 3422740499) (lf 3422740499)) (lf 90673421238059478307602444) (lf 5436448837) (lf 1153060609606910172)) (node (node (lf 10404369013426501148690) (lf 15436562490) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959873587) (lf 14832853147) (lf 3473693)) (node (lf 87045020344130017658339344) (lf 68723570860085) (lf 15504007331) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (lf 8265006124671624773776) (lf 35738356244511) (lf 1908841)) (node (node (lf 86321394720901) (lf 1597575) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663461) (lf 12027628456416746422278) (lf 2056439)) (node (node (lf 810733705035423890) (lf 105564659515436) (lf 810733705035423890) (lf 810733705035423890)) (lf 7449468971) (lf 1712335) (lf 3195139)) (node (node (lf 86322065875085) (lf 1884227) (lf 86322065875085) (lf 86322065875085)) (lf 1387141674136125476) (lf 139103053766813) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 29139809902627) (lf 106115691405471) (lf 7315742819)) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (lf 792726454291169416) (lf 128107668906183) (lf 1153058410315186392)) (node (node (lf 100615985488019) (lf 109963242962996) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622121) (lf 1008921229322191048) (lf 3211529)) (node (node (lf 6375596059) (lf 1867983) (lf 6375596059) (lf 6375596059)) (lf 105015642841239) (lf 778331) (lf 3359035))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 99517145063557) (lf 1441187619047604256) (lf 8389500973)) (node (node (lf 9731940489) (lf 98966515908636) (lf 9731940489) (lf 9731940489)) (lf 102816082649251) (lf 876635) (lf 16980598971)) (node (node (lf 720660063086346376) (lf 15302311990) (lf 720660063086346376) (lf 720660063086346376)) (lf 106114751766673) (lf 136354476007624) (lf 3408153)) (node (node (lf 53328528793625) (lf 16913465468) (lf 53328528793625) (lf 53328528793625)) (lf 855786745484361882) (lf 141302345375905) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 10201653272) (lf 110510650499205) (lf 110510650499205)) (lf 88858040197222780681601030) (lf 1630403) (lf 7449960495)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (lf 95119232770189) (lf 7315628109) (lf 140754468831452)) (node (node (lf 102814874558611) (lf 13087801408) (lf 102814874558611) (lf 102814874558611)) (lf 3959840787) (lf 1810525) (lf 3178785)) (node (lf 106113677910173) (lf 35738221977645) (lf 130307766132901) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 4362592303) (lf 128108608659657)) (node (node (lf 95118293049477) (lf 15033491552) (lf 95118293049477) (lf 95118293049477)) (lf 10920688686960707141640) (lf 44535120453701) (lf 2056419)) (node (node (lf 1237015) (lf 11543371820) (lf 1237015) (lf 1237015)) (lf 11879702699) (lf 1712209) (lf 3285391)) (node (node (lf 121506572181645) (lf 16912449603) (lf 121506572181645) (lf 121506572181645)) (lf 12148162724) (lf 139103053652125) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (lf 29139809902597) (lf 105015911309471) (lf 7181459499)) (node (node (lf 1433759) (lf 10201096216) (lf 1433759) (lf 1433759)) (lf 1044931881915957384) (lf 128107132035209) (lf 140754200363224)) (node (node (lf 1253401) (lf 15302295604) (lf 1253401) (lf 1253401)) (lf 26941055115281) (lf 22817767492) (lf 3162383)) (node (node (lf 10805829787) (lf 2031823) (lf 10805829787) (lf 10805829787)) (lf 1107986125593821334) (lf 1843297) (lf 3195197))) (node (node (node (lf 13745036271621) (lf 3441021) (lf 13745036271621) (lf 13745036271621)) (lf 125906229502117) (lf 141300197630113) (lf 130307900350637)) (node (node (lf 10805715081) (lf 10469531676) (lf 10805715081) (lf 10805715081)) (lf 1053944579064430763) (lf 1794253) (lf 1711436586065690716)) (node (node (lf 972865490711134344) (lf 105565599039546) (lf 972865490711134344) (lf 972865490711134344)) (lf 864788446912544912) (lf 1794139) (lf 3522841)) (node (lf 53328528777241) (lf 1126002723126591642) (lf 9445746397715736690848) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 11275395112) (lf 92919001391241) (lf 92919001391241)) (lf 100616656707747) (lf 5167980613) (lf 7449976913)) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (lf 130304007577765) (lf 15906513101) (lf 210014909087806)) (node (node (lf 120409073901723) (lf 123158187999296) (lf 120409073901723) (lf 120409073901723)) (lf 12148170899) (lf 6241869853) (lf 3211559)) (node (lf 123708011454623) (lf 68723839311917) (lf 1044961022799544484) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (lf 123705863938193) (lf 68723570745373) (lf 135805189808295)) (node (node (lf 7379454313395251101828) (lf 12214255623) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005338427555) (lf 125907571875973) (lf 1657385143260479536)) (node (node (lf 99516071190675) (lf 15302197288) (lf 99516071190675) (lf 99516071190675)) (lf 1062946280693907596) (lf 14832738445) (lf 141304224555201)) (node (node (lf 10478020867438799962124) (lf 13422362691) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 12550824083) (lf 68725987057693) (lf 3408169))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (lf 11208532131) (lf 4228341807) (lf 136904835899593)) (node (node (lf 253969) (lf 2031623) (lf 253969) (lf 253969)) (lf 10920940892388331913224) (lf 12101532530700077023300) (lf 1126035161941164210)) (node (node (lf 2080579607) (lf 16644407340) (lf 2080579607) (lf 2080579607)) (lf 12819226795) (lf 53331750363153) (lf 3416479)) (node (node (lf 990879889489035404) (lf 15302459464) (lf 990879889489035404) (lf 990879889489035404)) (lf 1499191) (lf 1135030266232406172) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 860289795624386718) (lf 16846282987)) (node (node (lf 2214731789) (lf 123155503644696) (lf 2214731789) (lf 2214731789)) (lf 58827831877675) (lf 8560262142083443769480) (lf 8389615675)) (node (node (lf 153933775577096) (lf 105565330604086) (lf 153933775577096) (lf 153933775577096)) (lf 3288670225) (lf 22952001606) (lf 3326223)) (node (node (lf 14966579355) (lf 16644833376) (lf 14966579355) (lf 14966579355)) (lf 34638576050203) (lf 12986944728738600452128) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (lf 8412490009117514285188) (lf 1153027620231053472) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 90673421238059478307651620) (lf 1925339) (lf 141304224768237)) (node (node (lf 50031738724379) (lf 13893058618) (lf 50031738724379) (lf 50031738724379)) (lf 3959857203) (lf 14967087323) (lf 3326235)) (node (lf 53328528744465) (lf 68723839311931) (lf 15772459235) (lf 3408201)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 1564735) (lf 9076843046387410583718)) (node (node (lf 42334217805837) (lf 12885426183) (lf 42334217805837) (lf 42334217805837)) (lf 8486285992611741450374) (lf 1026930679425286276) (lf 1007667)) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (lf 3288719399) (lf 647239) (lf 141303889002688)) (node (node (lf 88521223397525) (lf 15033983072) (lf 88521223397525) (lf 88521223397525)) (lf 1387141674136125476) (lf 105181121531399715726917660) (lf 3522857))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (lf 8338730055520019054755) (lf 96111964126363120197550110) (lf 1049465172316979368)) (node (node (lf 647215) (lf 85772107743256) (lf 647215) (lf 647215)) (lf 128104984289445) (lf 12101532530700077006856) (lf 141303956300009)) (node (node (lf 84022336846697872777953286) (lf 105565196386356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040583343) (lf 114912724066449) (lf 3547567)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 1396149973036711958) (lf 794719) (lf 3473719))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 99517413531813) (lf 1441187619047702576) (lf 8389501035)) (node (node (lf 5435957257) (lf 138548666662936) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 876621) (lf 8255135803)) (node (node (lf 119307280507017) (lf 12214460470) (lf 119307280507017) (lf 119307280507017)) (lf 106114751783081) (lf 123709622395033) (lf 3277079)) (node (node (lf 1318945) (lf 16913301628) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 141302345474265) (lf 3506497))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1368103) (lf 581699) (lf 909419)) (node (node (lf 1234013787435221011) (lf 138548935098396) (lf 1234013787435221011) (lf 1234013787435221011)) (lf 97318390292645) (lf 6241787981) (lf 140754468946156)) (node (node (lf 87421711769747) (lf 16644522042) (lf 87421711769747) (lf 87421711769747)) (lf 3691405347) (lf 14967070931) (lf 3490077)) (node (lf 87046200935750735069642768) (lf 33539064438813) (lf 15772442787) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (lf 8265006124671624741008) (lf 4362592315) (lf 7047028777)) (node (node (lf 95118293082253) (lf 13422878792) (lf 95118293082253) (lf 95118293082253)) (lf 22542605918217) (lf 927851487757353094) (lf 2023651)) (node (node (lf 810731505810817156) (lf 11543273516) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228243495) (lf 1695943) (lf 3219847)) (node (node (lf 121506572230805) (lf 1884355) (lf 121506572230805) (lf 121506572230805)) (lf 169328817643556) (lf 139103322218701) (lf 3391789))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 29140078338083) (lf 106115691372719) (lf 7315742763)) (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (lf 1044931881915957412) (lf 119310502125705) (lf 140754200477928)) (node (node (lf 711652314142883974) (lf 12080242740) (lf 711652314142883974) (lf 711652314142883974)) (lf 3288719401) (lf 1008921229322190992) (lf 3178765)) (node (node (lf 4228112407) (lf 1884239) (lf 4228112407) (lf 4228112407)) (lf 855784546461073558) (lf 778271) (lf 3391803))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 125906229469349) (lf 1441187618913386528) (lf 7315497005)) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (lf 129205167055019) (lf 12175328519692063703106) (lf 16846250171)) (node (node (lf 7969714099905612644488) (lf 15436529718) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751733905) (lf 123159866572952) (lf 3424537)) (node (lf 53330676293663) (lf 1126004372998078634) (lf 8302034753247350751392) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 10469212167) (lf 92919001325701) (lf 92919001325701)) (lf 10846892702916925472774) (lf 1728707) (lf 131407411994799)) (node (node (lf 14161191059) (lf 102265856147496) (lf 14161191059) (lf 14161191059)) (lf 130303739125925) (lf 6241755149) (lf 8255299647)) (node (node (lf 120407060603027) (lf 109964048269376) (lf 120407060603027) (lf 120407060603027)) (lf 12282405043) (lf 6510321755) (lf 3211553)) (node (lf 123705863954589) (lf 35738221977629) (lf 1062977070778040516) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (lf 2885984291) (lf 4362592287) (lf 128108608659625)) (node (node (lf 112710479093893) (lf 1867783) (lf 112710479093893) (lf 112710479093893)) (lf 10920940892388331929636) (lf 40136939708425) (lf 2056403)) (node (node (lf 17044108140563) (lf 13892943916) (lf 17044108140563) (lf 17044108140563)) (lf 11879702695) (lf 53331750395977) (lf 3293443)) (node (node (lf 720662262378037388) (lf 16913031292) (lf 720662262378037388) (lf 720662262378037388)) (lf 12148162708) (lf 1135030266232520908) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (lf 29140078338053) (lf 864796144299327662) (lf 109412288176133265261609002)) (node (node (lf 1695903) (lf 13087473688) (lf 1695903) (lf 1695903)) (lf 1044931881915941000) (lf 8560262142083443769540) (lf 2056315)) (node (node (lf 18143619768329) (lf 15436513332) (lf 18143619768329) (lf 18143619768329)) (lf 3288703017) (lf 2785372) (lf 3211535)) (node (node (lf 10805829783) (lf 16912449615) (lf 10805829783) (lf 10805829783)) (lf 1107989974220062870) (lf 53332690051153) (lf 3244349))) (node (node (node (lf 22541129293829) (lf 3473789) (lf 22541129293829) (lf 22541129293829)) (lf 125905692565637) (lf 106115624206496) (lf 139104127639725)) (node (node (lf 11879456905) (lf 13087506460) (lf 11879456905) (lf 11879456905)) (lf 1053944579064422562) (lf 1925325) (lf 1711436586065690684)) (node (node (lf 972865490711117960) (lf 12482797626) (lf 972865490711117960) (lf 972865490711117960)) (lf 864788446912512144) (lf 6376104027) (lf 3162395)) (node (lf 35736342732817) (lf 9224227823600260169882) (lf 9445746396616225063072) (lf 3260743))) (node (node (node (lf 110511187435657) (lf 11543085063) (lf 110511187435657) (lf 110511187435657)) (lf 127004935774371) (lf 4899512325) (lf 7449944113)) (node (node (lf 12013756563) (lf 109962437656616) (lf 12013756563) (lf 12013756563)) (lf 130304007577741) (lf 14832738501) (lf 210014908956734)) (node (node (lf 120409073868947) (lf 15302393920) (lf 120409073868947) (lf 120409073868947)) (lf 12550856883) (lf 6510321741) (lf 3227943)) (node (lf 88521223381137) (lf 68723839311901) (lf 1062975421309026468) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10142c686e2949f26a431189aa93c3016c013802901860174030805f0196047413780a7015209d406683ab07520f141c689e107261e943968807149d2a663a58a8990aa1d824f0c9e1116622ec54a88b4871b0e3454483fb089a0b943e4879790b61e5a1c6c401071a0b94548ca990f412a265488a88959b1ca4401854095932b2415e4acb93ca154c083815a9593154c35e845d02b92ac6312862d13a12a66428879895232a4449c8885126a24f4497862b057a0d3c06081f902ba154c55d4a6394c62002548ca99134e2ac454882ba95332a344508993136a25fc54c82bb057a27941a78107018207e40aa4ac786fa2b16083839e958722d412782bb156b18b446649e193c225dc49a891b152b0d4412782b493c3278454a824f125e0d4455a82bc952b0aec15a862d06a2260a4f0c90f1232220454a824513ca0df44f04ac18e521dac0c64a9585761db63168926878b029c054805d00be09d41d483ab023a03340658061005200ac02d83c515261db447f88b107261e94396880715292afe36a8a978cc61bba54aca950b0615123b6c0290196033405380a900ba017c13a83ab07520f14549876d04de018402d8a971573230445988c911760d44129862b05712a4e1fb8a93071a2a9e4f587c8952f0f143b680a70152017402f827507520eac13780cd01960184014805b07261e7c3d287270e5a1f244038a93149f293c4bb89a712360d4412982b495270fdc2264a4f823a030c015805b149e2a4c3158253122a220448f82bd069e03040fc815d0a9e15142c18920952725fc4918351152e0af2527c05b1572293a545c8550f21293e4bf892306a20ad21e2c76d00ba017c01283c511e2241c45888f304ba21f447e8a4f07490f163b682c1014e02a402e805f04ea0eac1378161019a032c030802700b60f145458a170aea16345498935134e26b4558891b0cc60e7435086f295272a4c5534ab98c560aea553ca9905752a2e1f283ff157e2ae45498aa9127a250c487862b0daa198c1ee86a30bf1285e0c6844d0f27285c3b443c584de047406780cb00be018402e802b004e016c54585431002200c3938729103e1dac0c683c50f252a4e549893d04a6243a549ca8d049e248a527c39d020e293a545c5750b1a160c549476d8152017c00280010eda2a9c26a479384de1e4c544c8c11516232226ac0a9000a1e4426a8a888f271e4c55fc9351562258c554c37907391e4e08e85cd0f262aa255ec5530d792aee4a08a8d13992ae64b58a8d12592ade2a68aae95332a6455ac62b12792ace2a9854f138d2ac649a8257134d2abe38186bc93af24f44c989d6955b1c1435e4aab8932131a553c7170efa09da4b0c961111a008a549ca93154e24d4554c92f153a24ea553c79311fe25dc4d689a7134a095c383839d0d421bc23c9c793151a2a564828a95154d1e4e4e18793154f153c0ae4aa5831a1dac551c7291006150a550c25707491e4e4bf820f13851db606680cb0152029c0148027000a000c26684cf0eda0fbc0b682cb0eca20dc3c9476d8cae0bb43cd872b0eda2a7e2c5818c953b153c54d4a8b8c562a2a54dc20f02b92a665468a978c5a273254ac8f9041e2412549c8c1119223343138a8a952318a44d54a8f925e250c3828940951723244588a8b11692a363158a8b84ae0aea26ac4d502ce0b2a544c7f10ec202ac0538007000605b416384d684eb00140018001025e09d43a78781906e1e02543ca49089d2a1635586b895071aa430d86b495031bec53fca59103929f634a86b894f70df41cf4a798b5e152253bca090f0929d621286fe94e70504538c7a910ce1d4a537c0b109ae1cfc42a87f094db0ee41de81c9026d29ae354861b0d6d29a65098456941b28342274a678f9e2096413882494cb172442cc85914c7216c40f4a61942220ea52fca591071292637e8a3d947a21923e8c7d114921bfa3d9c72f0f65297631485f894b7160c0f185c894b3219c4324a5786ee0eea52ac6d50d4d294e2f2861f0c1529461be8a4f86f6008a526c5af0b91292e0ed845694931cbc4384a4790d61eb642887ac948b0ddc14283b90c1e18442f5832f0cf1290e2a48a4190d628fe428880e947b219c3e347a78e5e1e9a51dc14314731e7c51bc85b0ea9211e34986e1108e28d643388569467287c3d24a318b1a1b82106c20d018128be4238692945b02c4037873d10a61cca515c5750db928a604b830a8e8f1f8c391c0b10e461d1a513c239071d289623d854094470e44510c9f310b9287e3968806943b0d9c1c84a1b86160c1c11482de942b07a450a4a199426114250bc85b0f91285622886e114271f24508c85b10b1283e29c86a6941b0eb4505c7c71413219c3d44a0780460a3c07883bc940b004c00e8266940721443e54a01831a062c046816502c627fe00780b10e2a215439f471b801e1c6638d871893fb0d941c849fb8e5e1f424fcc85b100127de2c8859709d127d600784d70e32213c3f945a589ce16924f9c7290f4127c636386de93df05e41ee49ed8f520eba4f5c85b0f3d27a6127839c93cf0f3c18341f7840e07dc06049e5848a095401149e384520b6c272c4e5004527861ce839f04aa16c608380228b5704b42d885488b0b148c2c285cc8af315e42d585c893bf25bc49383e3082227761a0844e93b70e744ecc39f13af041c08782450045) (ReplayFast.packedGroup 6 0xa0c24c47df87ee2b5c4c58a9309861f7a57bc79308ad1f7e3d48add138d09d6013802b01960aa41cd83f715ae0fdc065802b004e2a943ef858d04ea249c55789288fbf0fdc065802b004e1ea413a89208e5320dc3ef42a980c200941548729112e18b4454472995621ca2527c6c70dc10aa608e806100b600944ec82a915ee2624527893495ef275c4cd8a4f12812bc62c185cd14c615024ebc18513ad2b7635d8a8d8d5212624ebc55302b62a3412989d6951b154c0ad82bb057e0c7c54686bb15e20462546c6bb0d360e724ecc89500ae0164442889711522a342a98a928553009403082a90e5326244ec89348553009402d80270056030c03080cb023a0e6c3948449030a0aa456e4abb8d52274a154c2a91576154c0ae815b13ae2a3449989390d7a1aec1ae86a9017a126410a85d5098d2b76012805b004e00ac0618061019604741cd872908920aec18f835c95731a5c2fc4729857a0afc02b82271572262448d89351356008c1fd81070e52056a55cc2bf0892061455c83fb15ee2b7457c8ad78aa62b5a57cc2bd00ae0afc0ad81071316279257bc2bf057a089c02b8257126624e44a0855302ba1af435d86a90d56126414884c7017a175410a439b80c201741cd88c1156a01741cd88bb15f20d44012805b004e00ac03080cb02c20f1443a88bf11820af415f822700462bdc4664aff87762bf634a83d895ef2bdc1f584051172233c36a838707ba1c1417b86ee95f30174030839b11822ad401280270056017403080cb07360f1445988bb11822be44664afb8d2e17f257cc40115ef2a943d4858d118e233c2a68aac95eb19543ccc2ed0f321b7a579c351049e0afa1e2c875117e22d452883c507392bc600e86a90d560a421e2c25711910e6e0b0811d01960184061802b004e016c01283c5073603d44bb4aef84860d2c13d82b8952b09f41c083bc81eb22444bd89751306154c0ae815b149e2a5406081c103f625f449781850f5204641f5840501ea25744c28ad58daa0f6254ac9751122260c2a9862d02ba293c497815b030a02f41a58215057e0af4121832b064a008c07a8a95154a16345578984952b0fac1ea895c949f093c56a439b878a018452789ab00c22b2c1cd45b1841e15440ae439b80c2009402d80c3030a262444b839b126a0d444d1811d019600ac01385b1018207e40ae8551134a1ea41f5845f086a258a2d8c06100b60d4415e828313510e6e1a88a95049e2944577839b045a16c24c5c47308ea1312261c4d91316145428b849109852bbe18183050a12028a527c05b078a058406580c30056009c0128a4f15622bae08e8351057e0af41218057153a2bac4de89c713361ea401183eb080a25bc4ea86d5070e0f641958aed886a0302575c05707122a740c2855302b62b6408c80f506560c945568aeb07d610141ea897095d71ea4552858d1391293e02d811d078a0d440618025149e0afc15e824f00ae25042a98ad9050624fa527c62d12821356454899b13b10f1603084d512ee293c1e24adf85022b7c21b8ae98d360efa1e2c061023a032c015802700b6009438b83c513552b9e13e8381076d0f1648d893508021ca4200815d155a083c4d689a5078a161c32a86e50ede1d2e41388608e5315443d489a48e2f225c4c4838914a21c5a26ac11d0186016c012874b09aa1ca4573862513012b9e012805b004e00ac065811d0e961ca4570898295cb0c84571c1c101812b86497840115c12aae3548aaa95c3154c35e87a9154a25f42c6870313091ca6558872895bf10dc1db4ad982ba07e44ed80c08e53016c08e8025004e00ac06180cb0e961ca2564c34f05020af23cdc72b0f451ca65708ac90e521e6a564c05715911e6e54e8a9b08021ea43cd49db8a2a145c26347a98b062a923cdc9c713620f1a3b8c72f0ee11d2e558874a8f33217c3b6c8410f351d2e56c872988e611d44cd855309891c5e49a88971312276a26ac76d122a247c4408919124e0f1e54e8553071a2b7a172c34f018109d613a80cd0196017405580a70052009c0038003000210041cb879d0f421cc439487a90ed61e640c682ed05ca158427a863709ae13543fa87170e3a1d2c3b2812f078e05b254dc9391282154c54d838c95c322844da897f139a154c56fc15d03f203041a78add857e0af4113826a95b709141ce43c786da0f1c1d64ad993b2015c4488ac9959222a24ecca5113b22b5256bc54f158315044e388030b062b0256aca5107390ea61bd839c84eb09d41d44ad386f62b46124839c958721f448188fd1216154c35d86a909322a4e26384c509f2124250bc72910410ea602f805d1162018447f83a913c32424310890a878b10142c3818c8753242c2a986bb0d5224221c6c5530c4e1aec3548499098e131427c853684eb0f1405380a900ba017c13a83a9075609bc0b0811d019a032c03080c30052009c02d838d13c22a4c50b88c1158622ca50bc0290196033405380a900ba017c13a83ab07522a4c137811d00c2030c013805b004a285c49a891b049e293c15d4acb8c4626a250bcab1057a0aec55c82ef0696093c1218933127222144a080230182154c0ae815b03f6070407a893b07aa24b41f28583142d2ae648c8881121e2b2c49349e180b6009c01480c300ba018402f80cb019a047413780a7015209d41d583a9078a0e344f08ab8959f)) (q (ReplayFast.packedGroup 6 0x171c467840508060fb445788b311720d4456e84d513ae117c1ea81f5059a03022e3c705155a1adc2a685410d2a231c40086f10b5e1c9c2ba881f0b8d1dbe02e80a700c2230406780cd0196030c014802b00b600943b788cc93b717a42fc47f18fe2135a4ecc43b07ad275e0b8817501822bbc011476f93b2275a396c72d0edd276643a88bf14a218b455289e5115d275e45a89d707f2233c31688c5117e09d42a685411632231a4ebcad71169268e1f1897093170ddc1cf4865928a0fa448847df859e0f7238bc37f02e210f457f4215842a061a26ac43315d90a0e2d786fe81eb0f641ee81c115a9029e030805b004a029c38b84d50712154c316898b13b6276454c40a7823a033c06680cb00c2030c014802b00b600940538185050603d449a89ab112e268c4c48ad707c20fd44b1891b0fbe154458d89a481eb009402d802b0186018406580cf014e0614141802500b600ac06180cb023a029c07a8b07138e033c58d47df82ba056c0f98199020a030401182d50696090c18147a98d9a1dae2d7873110ca1bfa07ac4490c5a09ec5838aab0e19029e08e80cb00c2030c015802700b6029c07a43c7850210ec1db427b8c5a2af207ac93511c226ac07a89770b6226943d4889713460fac202840112c626b448d870506a211a423081f90866030207acacb0fbd029e00080cf01960184061802b004e016c01280a70506047413d811d01ea260c54e89c70b0606260c48acd0ed503d608e85530c5a056c4c589db0232006407980f5078e2b8448a427b926622144978a9b127908564f9876a81eb047457580f4814f047406680cb018600a4015805b004a029c476855302b618b408c80f304f5029e000811d019a032c013805b004a029c1fd83f7121e22144a0862d13ad029e57b81868003047402f806100ba016c10a80a711fe2344458800111e604343cfc90b0aa6056a000c05f014e242c02f805d014e22c403088ff0aa60854468887d11fa058408e80cd019600a402d802502b605740828201004623e4000879f0e4e1f2456b845507ea0fe41f0840f11e2243447b82cf0daa0f6a053c21500ba00940538b1d115e21d445f8a5113cb0e7c1ce810913c92c760538215023a018402d8025163a04340ad87170aa6135258ec8df10f2239447088ed0aa618b454c480787ea0f8448940a7842a0474030805d018600a4015805b004a029c4034283823a0a0c4d58983153a271c58dc54116332004393881f0bab16bc2e54283823a0a0c4bb85b1134a15044008727103e2b2c2ea4b17857a089c15f45d5962a17544d64b158b0217322eac7050d6e1a5437885750b990a0e08e85530c5a276c0ae86bd0baa08040fc845d10f20a0c06045d58c5a2aac2ea4807900e22ec45a88cd15ce2c4e557839295cf0d8c1b28367116e22e43558ad988620eea403cad911da260c454899b128208040aa81050a82008c403872d0f4a0e4c1b2836712b225bc2188ae695b32b644c4889712ee24d4470820102aa04140118541100e1cb43d2839306c60d944a686ab04fa0ef256cc62d15562b62588c62d161d2c2614080c095b3154c316815d15b208042ea4ad98aa618b435e815d10f2236c56c845d05070af414188ea814f01840538b091269029e02e80a7116a2c260158001155f1e9439688070a812a4e1fc88ce84eb2abc54940a795622c22000c21500ba029c014800300020e5c1c983e106ca09d40b44b0f8d561aea586c3f507f224a2585c253057d2c2610a8161023a033406580c3005200ac02d802504f52c1e2a7820302b92aae5558b0695bb0e1c1c280229557154c557427b84f6112456e855302ba17562a989db13161aec35e870d0406175443c8aaa960f154c4ed898b15270aa45494add9282130c4ea4ad5864e0302261c3f915ad09ee56a898b13b6056c0ae84c3155e23b4454810503e6008c060827b048e0aea557c9db13162abc1548af895ab154c2a089411002201c393872d0f921e9422b845507260f84207836315aa25ba261c4c31316056c0ae8a9300b20aa44768941020a07cc01180c115de249c1fa8ad693c32a9c22b42a980b22b7210ac2a900be085403089e111fd2c163108908958717942fb438d91f221f448188fd121616c41c68ac28553017c02e82151162018447f811d0186016c01282a8960709241d14b0184ba2bc633185f88ed3216c3b44ad788ae2ad655383968553242c2a9887d120623f40ae8ac30d7a1aec54684c70baa2be210ac06100ba08544608ab500ba085415488cc95830a1415d42a980ba085403088c1019e032c015805b004a0aa445a8aa5918a21d445f8a990a9a2bc44634a9994a21aec5468a930737095c1ce42a9842a0e6c1fb805d00c22304065802b004e2a943d4858d118e2adc467421580c208544d582a9042a018456542a980c208541cd82a9019600ac01389ab0fbf0fdc55287a90b1a26944d686078aa22aba10acab1042909d654c812e842b009c01580cb05520e6c1fb8ad70892061408e80c300b609d402c80b91152131c0ae82150baa1af213ac05b004e00ac06582a907360fdc56b89db13160474061815d04ea1f7c12982bb057e0c7c06081fb15f2126430386bb15812be64ed84c5098e121429b47df84ea047402d80270056032c154839b07ee2b5c012815d1316030c2618a930fbe07ec060834b057a) (ReplayFast.packedGroup 6 0x2762013c37f004d0f1e1bf83c696070dec58140a786da029a13cc04f04f104be026812e84ef013c13b45e388e2178a241c46d090501be025806e892b014424a452d8a1a14b252bc6ab14ad2a3623a8a8c891b11cc246408780a6021a042c053010914de28a85368a6b145429a413780aa04da09dc055027504e602a8138851f015c147428d80ae0a32148c057052114ee23b853a891711cc245448f88e6123a33cc51b0cf116ee28c85ba8b7314642dc449988ea126224bc475092d2ef61948bbc81bb014c06e4bfb825215221edc3db01611e862c687a08e870dac1b4823d0e3510be3a1842e8e2b1c540074bf980e60ad25fbc7b710b621a25fac2c10c9a0c123f9c4d70bc61fcc427882a97e7217436f4bf190c60f2c3ddc7d30f752fbe3ce87b590ce1ed2572c0e115c92fb60d180f3034d2fae1a980c0945f219c5174be9859e0f5a5f3c6d707ad1c66168822e888305ac00787190ec510fe22080bd087d1e461e783028ec321543b08791001305ac00482c897cb1414283830697c728841cb4be197061b825efcb2102b12f761bf8bdb8dae0b4c1eb4bd98b6e16d45374bd597aa02c25ebc5c5093a151a0f6c0b103da2f5639e88530ee92f4e1298600906f02d405984468f4310143d047ef8d821b823e1c7ef09ad1d0e3e180b087b720dc3a143d587b61a841ea4bd18cda18422b5c56b0ada0f625e7c5af12d12f3604b819e892311cc2484bcb87261e2c14f45fb84a617942fd4bc98a36145c3084b0987760ee40998b08978f0544081479f8d821e7a5e2c439086e03025e1c239120d2f0602b80590c212efe1ab82e4959701f407345a589be16922d3c5e50c11168e2d384dd0b4501ee03d8aca8f430e443cfc7a10f3e1b825dec64905b52eee12c85f897730b3c1174bb782ea06825dac08105792ece1b383ed07292ec636086fe975f025c0ff81a68e23214c388800e8fb3213c3ec430f861e0eb23f2c4a70a8e202c3f24bad825207742a48a178b92203e50b880e82a306840cf85690a0e167a06ec0dd006e05440424bab87222ea6519853e8ff31fe426b4ba786f20e8a5d2c70d0d712e8e58c84569743051c51c8390973f0d9c1f08390973b0d941d844ad8a4e12b2571c3bd07760cac57142ab876e0aac1d04b9b972a09d43704b998dae09b2527c3ed149d2e5e41085cc898b154c316808309892e562c0853e972710441b6844d1723282c5bc4b8f8a9a1af25c6c05b17012e2e092812113fd2e261b28392970f0fb450e479b872e1e2e3cd878a970b1b8c5c1c2750a7d2e0613782a496ff1b7c5beca610d192dee13e8a6c96f304a41d74b778c5217f23aec355069a03023adc1dd0b991d2e3a5875a8eaf21443ab472f8e5e1d7239fc73f016127b607981828e631cc409489ec96eb188435a4b7381420c225b8c5530d711cae395878a8ff702c43fd88530e792dbe3338b2485bb0c7416e4b1b850a2c6a5b6c28507712dae34a8b698e0a1ada5b3c22714d9281e3508695003a03c450383bd06560eea5b2c5830a7d2d8e27e84fb0de92d86078839e96bf1a841ce478990a21e225aec25d07452d6e28185fe96b3103c1dd4b5794ce1732501ca030f112d5629285cc96a30f945a84b538fe6135a5a8c1db08a12d3e0f48b4d868a01b41538147146f1e2c4208758900328dc4004b378da21a7434a8609166e183a5a5c5530d752d262e08140968f09bc14f4b4583d20502590c0f916412d0e0ee8b3c9683153459fc6270d692cf603681469677154435c4b398e0a1bd259bc32d0cf12cd630f85f8966702640d14b31881e0ccc22f4b2f84021bd428481a6965b16a42ed4b2b8cc217e2594c27d07712c9e11d82a68feb0f8c227471d89ae1c743fa4b2581420c2a591c325045a0b7a590c1c303052c7e413875a93ef1a742f389f70dd92c7624385fc96370ef41dc811d081e05042268b1994061d5a583c66d0926184a57fc3e915fd2c16169830895ff0d9c5134a9d8bca187c54e420d84b2083257bc3770779083615d85f90bfa140401d848c83f707ec1064aef8c2e14942564aeb868219545754467816a0d54223846695db187c15b4aeb8d8e104436f8ae79426113a570c04d009e0ec2543c68f150d202e433880a84db0dfc21883d884cb099400a826c95bb100c1c747c38e8620dc3e14ad58c522b2e12c82ba955f03840604aad82660302555c41b089d28d651a87b4954b28844eb4a9d848e17e254dc6470d4d2a66142860e8fdf120c3f788530fa91c4e38987ef09ad29462d7870093cb0d9c1f0838e93b31264312849693af1b0436f480394421b7a3cfc85110b908663208679065e0ca41eb4213842602cc10c476f819a032c22a47278d9a0f22261c68f0dfd0f16100820312f90e361968323057909d642e818990a2200a053c425075d018634786e080bf009c060805d82e210f41ec4027859a2762000c05f00ba029c458806111fe000408e80cb018600ac013805b004a09d4486838d11e61e7c08688d10b1a06221c6c05f014e009402d80290186032c066806111fe01744588275121a130c02f80a7004a016c061811d00c223fc02e88b112162c141c642759216154c48188fd160a09d2053c11d019e032c030805d018600a4015805b004a029c3b783c51199171e1a7845f06560af21e2c8bb11820f1445f8875118a18b45738aaf072a))) (q (q (ReplayFast.packedGroup 6 0xec261ecc2d181e28042a68c3d189f160c2d78bac981f303c46d4c2d92ba30444b84a01989e30d44d688ab133a26fc4c287091392185c5004b43988226b2500c06d0b0607745a187530eaa1d6450487690e560634616808b1401313e607812912ee01b46194a019402301e2108c06987b303c4be4c3b98320cec615896f11da2e4e0ed8b9298570cec60c8c2b0a9a308446c88e703d22e4a615c33b1832261c61588d8986f0db4366872707961bfc1628c098ac6110253ecc13187630dc61e8a7d12b2256c6048946989b008400f8832988f1c14381897c987b23e44868c09121530de49389291812245253ecc3714f930ee46788bb1812233261bcc3712de0fbc4764c3798760fbc61e4a7d986e29f44c1899913aa229c4dd896f11da311c38389c7084a160c0ee8c1f18970db43a9875514121da41d68c0718930634138808b1401311e1b689bb114e266437886bf084a04a461980a700c6019c3d587b10f6e2c7c1e58727028206ac0b282c5188b0b0c4ff4a7d987629f462388ef133a26fc4c287091392160c0ee8c3f188a18844e94c478e0a1c0c4b9897911b625f42c181dd187e31143108980988b109402d8c47141231140534c478ffe20742a285cd08f614742644c4580ce018c1b68a09075a301c55dc271171529f653e8abb0d7130de61b8c4392de26ac620c06d187f04a46194c37986e30f646d8c0911dd30ee4ae8c0912e130de61b89ad130a2aec35c8709172e272261cc7b10fee152a61bca7d186b1c14381897712fa2e5e2c181dd168614943ab8b969867050c3a98a09014d30c63c4883c985b09c411982a298273064609891112b2256c47a88b7128a235c19d81db08ae1f3c41287c714b230c420b8c2c98631c0c617c9530b062932616c6cd0dfe16a42d785d912a5304e6098c199832234c1f188d89827304c46988d9115e234419d8c2b86da1044614cb91089d304e60988f7184f30944584c13984e22cc46788b9117a21cc46188cd06760db4208844f0f8e1f3c50487b514b2209460388cb1826231c2c181e30b0a17342e486cd0e4e16cc2d686fd0a5618ec5374c279842244c612c36d0822308e5c88b509843076c19d84570f961d5c60fc1290281307630d85e5183717f42fc8501091930661f283fb1225305e1628726930f076c4c384111226258c19d806d08ae268658c8146930f11443e387cb14121d5c0a0814700c601b403389871342258c603836d171609c41d64c15916622e4460833b0822113c3e788251196304c463858303c62d52609c70315062322608c705181f118c2348321181b111c605c0b306b530263828a7d94fa1bc2603c36d04e60eb2602c90111f627fa601c1c301f204ea600c09706052ffe4c689af113627fa5fec3390c9e29ba57ec37f059e090c13e822f0d2e0ef41dc81330876030403e835305692a362188a4508be0d343ae8133140d29161a8845e940f0dfc1db83bb0d2a1ab41eb82cf051d27661678be70041267e1c38bdb003d266e29980e6932f0d94449839113d61eaa4c9c6d90ae5263e1e78459060d26261c3838509c525d60bc86d904d9252e1b4836b0e35219e36c886707b124ce0b8843d07a901ce03980e692330d341aa88de91fb1a6c57e48df89aa03040b883d4917f15b436c8885910a22661c283dc912b04ec0aa489386ca0eba444c3650759221636c84e310ce21f61c383dc8c1b183434b861090cf05fc271485b8b5e2ec242ac0410145214e00f882e90a31ab4522484f8032281a154c5170551008e44e8022908322b4420483f90ea20fa419c8a9106520c64448830905f2244417482d910a20b2415c8a51055209e43c88269037228440d481590fa2052408c88110211f1644b87c4909b145c4ec44e9913213a223ac05908e911ae449846a90970cbc5fe48498a2e2a3224cc5170931125e28b8496892b143c237849489d322542744021804213a200bc01709d1007e00f84e88047263c0114841933e008a41fc8bf004520ce4cd80229063252c011482f92ea008a416c933004520ae4cb8022904f237c011481b9326008a40ac8fd0045204648c80228f8b262401144e389c6008a23ac475004511ae235802288ef11dc01144db89b6008a239c473004511e623c80228e431f1439047678f8a1d9a3a8c7c50ea11cee3e2873a89af206c26b40b1903602c2007c81b001d1f8640d87e08e7b213c39e47f1909e20ba3bfc84f0efd1d36427874c8fbb213c3ee47d790aa1fc238ac8550e291f4e42a87d68f7b21543de473990aa1ce2392c8530e491dee429877a8ebf214c3af478f8fa61e3a3a4c8510e911fa642887e88e8b216c3a2474190b61d02019c85b00651ede42d87b681df209c07747f7904e20423f6c8270fd91fae420883e8ee721043f5456590ce15920ddc86703751a4e42686928e93212c349474590921a4a31fc8330c7d1d06418863e8bc720b42f1473d9056178a2b2c8150ac9135e3fb84d683771dcc0dd40ef8e9203ba058c74501611c9639e80b08e3f1d0405840338e4a00ca007c71f001d1c86390800e97fb190433c4a0187de28025a7c617169d281e00f8a06971701345c54b4d8c2e2d32106c0170419119e059846680bf0dfc02f42198a360862575c3fd15d528b60258a2c93ef11e44fb4b2f8b3a2cba154c475055117ee30f85fa960b197c58249d988ea) (ReplayFast.packedGroup 6 0x1b341b687ab0f621eb461d87b7163e21ac3b283cb0dfe06d42b184cc80130db43668b9112f2223c0ee81d503ce0f6c05887650f2a2de436687ab0f5a1edc43583cb0e4e1bfc37e85630c760022206c36d0e0a1b345c88c4712f2223c60987c118b610323e0c36d0d9a2e444bc8973111e1f045bc8c3b8f621eb4412886b0dfe1bf42d985ad0cde0f6c38e852b186f15fc2e64c1383ba07540f3840d0f7a1cfa5c8c2730ce60eb452386fc8a2b0e9c45d87050a2a3042462c7a90f3921d637a86f10d7e1b4436983cb02c206840d1803d0a12007c08b4515918a145205bc0b712de10445c883e110ea2e7a5c8c0b712de10441b688cd18262e444934c13816e27544a0896f08220db44668c13184623b2609cad3043e0e7c1d281a70d420c04379421f8222042441940b7816e0d9410f88cf12e2104460a8b9e843f0d9410f88b918263084403891307220cec4f587c9155530864b38c20984f0f8445987f5184b1f244f58a26982b1cc43ce487593d61f24270c345089d087e1f08365068a2aac07fc7c913d60e4205bc0b712e2250c07f892910ea233a07fc41106da233c07f8c2311dd03fe60a80ff02122b4c42040ff83420e7c07f837b108102de05b84e1043e259c45c8c13184308ec6244c138e0625a40f4841b068a319210fc21f116a304c60ac09d0222069a609cad314fa20fa032c6170a4a019423f84ae8a2b08ec629421f843e14525bac93b15a6008c53ec37d02120e7a10fc70308220db41708b790f561ebc3d88a090f5a1edc4fc872b0ee61fdc3e3886b08221b3437e86ff0b5e087a266c16b0242050210fc5130d9a104444d898d068a19cc337845503a6079439280b10e461f543ca87e3043e1fe4094854b092a01b430b847d0a4212ba10fc36d099a157c2b183cd05920014138821f053a01b424185449403148c53745158de21bd436886d30cce198c28a85198476280228ac41106da146428a85db068a26c40f48c2e9403007c010881a89c302dc27088d912ce22e40ed8c2718a208ea440c45510f31f242acc9f90a7d138605b841109c223144578c2707ca315c11d44e189c21c0c208836d184a30ea007c00f0f2a0b22270c0b709c2146428a88e50bb629f2270cc2704771bc437a86d10da6199c00b40b7816e08ec2ac84e1125915662ac84e11169156643a890f09c304440d3803f074908ee60c823b11b2244c61088b88477306405b802506da104411d870309c222cc45e8873118622bc46387f503c61b343e387cf110228243da882502ca059c1d687270b0a09c416389f489c31044631423b983202dc008823b116622bc5008c15119613663548b74847710441b688751846234a05bc5590476136405b80bf09c224e405281a7034604240c1423b8476244c45c892d08360cec43c870312d207a4632487986761bc437a86bf0da21b4c61e84fd0a12069c0d181090306071c2ed896903d211543e38a59179e1bfa11dc41110f222cc45e88730fea1f1c52c823b0e0631a211dc4110fea1f1c52c87b514120f8c1b681850de21bd435f864d1102029c60980eb036608ec61b4b9197221fd243cc41110f2318e3818c6298df07a459e487988221bc437a86bf0da21b4c43c8a090f5a1f1c43587f50dfe16a463684fd0bb6317a636c01f00422042635c231073931a64638c678d9a0a0a632c4550f8e282452c8b79179e130a631cc5f0f8e282443c4c618c2e19343464c5f8fea248462ec1e918570d1422a4c2986da2de2609c33b07c6220422781610f92068c3cb808905d9220619d83e3089e0f2c3db87c88feb0cec3fa487986da106c5bc487586da0f8c208833b185115661d388750ab2304c4628c2b123d21d660c888110f2308443a4c5b989e311a62cc6f10dea1b443698667189929f6208836d03b62d443e387c90f961f3c50489f90eae209453e4c27984e23344b78c2511d9309e61388cf117222bc20883e518a6315e38188c70d9a0d145558c558ed61f1a629c6f10dea1b4436986670042007c41f4c27984e23644b881db1892314638189690b06106c1a284550f9e20945e785c898931bc437a86d10da6199c61ec021003e2582613c36d082230944778c270e0630ee47381e9068a30be5c88454984f1bc437a86d10da6199c607c021003e209a53ec1470282018c0338c0f0b0617342a2850d08da29f2607c98d135e29f655d83ac930f01b457745598ab223dc47a88d1121a242c6138c1111f1156653e8559124e24a44598911130e304448a498791a6244c60c8411130e2d442a687cb12421d5c0948b448ab329f42ac895912b622dc4a288d7181e30444a34c0f87de0cec0ed84570f961f3c3ab8825028e01b44a6854d185d156653e8559119e22e445788cd1402304445d4a0188220fbc19d844f0f9e2094500854d118e160c0f18a4c940310441b683ef0676113c3e38a0911961aa424b83ad04de2802019c08d08fe019411d80329403296436686fd0cda184c2f08a2e8ab330ec50089831332275445389bb12de23b41b683ef0ab21c1c62489c6957709cc55d455986da1bc437a86d10da6109462684fd0ab22de42ed87b10b521fdc5fd4a01985a28041f788db11de1c146074a01940230f43828c471897313c46d4a01985a0db447788ab133a26fc500854d139231262c181dd025205043a98755189628243b484211892)) (q (ReplayFast.packedGroup 6 0xbe2a0802f09e60242429c85318423042429cb9f07c227822ecc7050bb2251c4ae885312fe1c1430d898090a71c144bf86ab188e16bc1b386cd0e0a214c48a8aff0f3a202c52c8a2f1302151c37d85e1186b124c336860890a7198c382897b192a1bcc46d869d0da21b4c61a85f70bf2011c242824b10a532564bd86630de61a7436886d30bee17e4023824b105e007c0508bec8bb31c0c1a284cd12d207a4608896b18e61762649c7c714b21c02639c61b12d930464038913169f08e456b47c1883a107c38f45d992ce198c379869d0da21b4c2fb85f9187608c42428b4f12c513365cf83e118e502fe05f80090bb23044266892f0f821aac35b86b90de211a423186d306420d6c21c80e50b76176c2ab8c6d8c4224fa266c5d9182213346364c918f1e1cbc6444c6d8d561adc1bb86f50de232041cf86d10da617d4021866904ce142400e822702260ef459081a2982324ac4a38b2d899a30422ecc5d9128a24b435586b706ee22346108c6c8bb317645964c8f8cc2196c49c4c8d8f8e296462bc6cd082e0a0a49cc93918ad32261bb82a504de0ef408e81428f6f155c3108283138917661a286f50de2193435f841719121edc48787f50f8e1f3452c87eb05061bfc49d85a90bb2176c2a6851d126a185c3464c898de21a8437a86ab068a320435b839f046217d430a8c890f961e2414f826f19170ee41de81c901e204da644c6f1082e1b4437a87f5124614663338518990f07a40ed88e68f6f24e437886d30da21bd411d86670f6d2cb637a86f10d7e1b443698951082e199c5b189110fea1f1c52c8c670dfe2cb44a9495192a2008400b801f10611f461a281e918be115205fc70500120dd43e8894512ba24b41a2896b017e25b2642cb450a92320e4058752817f1c0c355861b0d76155c382895d0e0625a40f483770d5632041cf80bf049a09741308b1f12c21f3c0848c1908ad31561958227051d1f4638280090fa2251c54786cd18aa2602421c825108531561bb8c470d561c1462a8283081e295c1dc828919020e7c02180f1105d315662385af06ee1aac382886910de27e43fb8549023a0eec1de832b08860a240e28b6511b6068c640839f007e2dd6084882e8fa31f4435486ab12ad1f461ba8c550fa22dd2637c32b051d2dd620b83450e062dd43e38a5918ce271259bc231190126c62f2861b0bf11f461a287d1082e0d143818b750f8e2964366828313851f46381861b18de105c3e88b750f961d5c05fc7030c361aec2f2837719020e7c05f824d04c226c459b8022817f1c1430d86bb0bca0ddc640839f049a09741308b45023a0eec1de832b00ae110c05f80b3038a320c0898b3781ee1a9c3738b37096217da641c1090346136c05247d18e0624ec36684170b5e1f445ba4c6f8aae1aea62fc7cb0eae31ba5bac70318be11545a881e91276239c1bb8b7502220e7a640c377073931fe12e839c98ab0d14381895303d21b3420b8c2798aa11523a7c6090c1e0cb433c437591720dd4613874e98fb1e9c1ca4c7587c20d1463a4c7b8df631e6520854698ef15dc2bf87f898eb2794639c9eb0f92105c2274c2786ce1c1445d83e1082e0d142278c270f9227ac4f288cb04622324638c5e50c362bc21bac8b506ea1d3a636c39f0dea0e7402185f504ce00745b3474f919229ac46547298b7a155c31088ca86eb22dc1bb86ab11721c1438188bb118e1b3420b85af0dfe21c4437886d0f761fdc41287eb0a92151c08e83bb077a0cac22181a9068a105c36688b706ee230c43988cb05120dd4097874f0e9a1ca424a86170a4a172c34581eb0ce61c7a1bac0e906ea03ac41f83cb07c60e7412d88b2985b19bc3eb4b438bca1dcc3f5868d0d16193433685f70c1211ec24984a6816f188435d4009816e0024467897113aa30b45a14c6982520db43ce87a51412202c58f8b790a96050c211842100da019c609c71f0fba12525a4c1290f3a1e944058b1f143e2fec5a4853e968725c421286cd06da304c21286cd168617642d486ff14822fea5a1c54d168530a62128c28985b30b44ea4c3d807e069a616c98506da109436687091827304c4e44009816e0e9c004895d12de1c146108c2c9877005c61e45158c42182a004c0b70012109461d851498cb1b4c3784515919a31244e386cd137a0db437886f50da21b4c62684fd0bb616a428a4c4d802e313262cc9bd04763162631c0b107b61e543b282c902d60f3261dc8cd13061c1c62489c68a2b145437f4c158b5a16cc5374b3980ce079c0a3451590e21ecc5bc440d80da185c1534009816e1454004842518762ce4206433d867a022c1764b3986da2ce460a8c6195fe247c37a86f112461b44369866118b7005c6364b399672197c33386630a331bc436989b50a31103661d840d122a0fa4629c129132d0026212800918a60e9c6084c578042007c00b882c98a70024624897d18760db43668b79122a0cfc3d787ad0fd621ac37f85a90bb2176c2a6851d12ee318437a4c518042007c00b882e98770db461d8c4698930db461dc6cd18272de43d6886b050500263e0842500111f064978a8f12722ce4378823b0cbe199c36987b78042007c416400985c20024266c6f50de21a84206846905fa0e72206c6f10da61bd4333865f12f608ec010885280131c14623840d0012316c1b686cd172225e44b9888f16f2) (q (ReplayFast.packedGroup 6 0x7a46544cad8c362422655c37707c60f94640839f11e22344021810915a62052654c3770d56315c2d7886f0fee20942a485c9023a160c1de88d119020e7c1138043194f042440a40bf817e22c235ac01705bf008400f8814817f0b7c47c86b5017d32963668a2e8d6b0f8438186b512090b7e38280bf920e29ac4844009801202fc16f89d49667315c51e845085bf256c4b882df09560ddc5998333067e0d1449489850e1232041cf845f1392096c124840f108204244778c6710d227e45b24b338d56233c59989850e1a105c650844f0f96274c3ab8789016e26b40368617191102de2a680b699430ddc1f183e519020e7c49488ef193b096c1248ca096671c244e483770d5622b45998c9d0ffe2d944778c8119470e7c1138043194304244204c9d8b5e202c52c854918ce04745e5c40f14ad2cce1bb83bd16c229b216fc2df09551cb62a684d88957273c53589d285bf250c4b882df099a261216fc709139225c44a18367119e0b7c4e784ab072608c44d889d285ff16bc37d42df919e256c4b8894306ce22b44e089cf09560e4457f839307d624a411888ef0cca197417f845f086e2f1404b8303034e068c16f80f30be7005408b42ff85fe1d740d381a301e605cc00b811689570d9c4df899d11561e743d287a714b22c7c50f8b39109e1b3463385af0a7e1a4c37d8429084e15fc31c8a6e85fb1dfc13c40bf801202fc4b782fd0be612aa35ac1e9192917ce4668959128213344c18707138e0d9c4de85f30d3a1a8434a86d10da61b9c62689cd193a0e4c3d2872d143e20945998333067e249c5e588ed07d607742c186b497972c94050825f0496069c0d180f310652cce4668941193a2ccc6508bca993b22a44de8231047217fc49384850a0626ac1858b9708b21d7447683bb0386068a5e5c39317961e941378b1f19393286466894103ba23b465082310bfe140c24481a7034603cc08b4ca187261e8c39589d1081a2d9c4d54c9d828204741de4c5f8b9631463408700909f15dc29f45f38de617cc4e647b788521bfa2f9c64d119a1b344a08367137a26ec4538999193e198c3308927189a08e41f4833f15fe15743ce87a50f4603bc3da8b1f143e1db44768b3905da0b9c04482c3034605841e584290e4a1cdc01742fd85fa12ae37886d1137a1b4c62686f50cc2273217ec95906ee26f446684ab13061c1c1cf839d138e08c402182fd124e0cfc2f9869d0d2a1b4436986e7189a1edc476811303ba160c00e80f1109e099c1de826f16662d9c4d5806d0a4a0a842e688250f192d9e242861d0bed2cce30a86170bee12144d547b786ee22a44de821f044e0ee41de8bc516422cca2f9c377073a0e7c379886500860ddc3db8113003a03dc13385f30d4d1ede1bb88a9043e04245b342fd8e0e0ddc1cf839d008622a44de8ad3106603c417e86950da21b4c373884f077a0eec626828b08b22f1404d8a1a85fb0ddc1cf839d00862b4c41980f301ee26f4379865f0cce0bf4626845f0ae610e42dc46b5831a15142e6808908f6147428544ab92b212ac4e645f194be1a1a255c8cd08920ddc4b786b5124e17643db8231193a1854466834510ca1f2c3f487890eae0ddc4de8c9f0be21bcc34e86d30bfe313423d848513a226ac03684ab054a050c249826f023a0f04309832f0cf117c630a87cd0fd60d144de864d0dce19842f8868d0d4e313428e856f18a223344d5855b18be175c4e34c9f8da2196c3794c9d919a1edc118834507c621942ec87c90f2e27441bb83a3115226f42f285fd0bf21404022864d0dce196c3538c4d01ee15c4239811303460a24044822f18c30b0417547b7868a21942ec87cb0f1210344d587b718a318744e848658d5a27423dbc377068a17643e58789081a26ac4de87b70de61a7436886d30bee121462647b7868a17643e587570f921e5c1f189bd0c9a1b9c330865b05da0b9c62682c3058e1edc35385e513a11ede2ae80891376229c4cc8571034623b40ed833d011e05043fc81270e451ad64de825d0cc60e8c379869d0da21b4c2ff8c4d008a140c184830b063a0b7c1af801d0166060c0d181128bb3105c3fa42c5882e2d4205fc009058a02fa077c239072e1e8c3b687a5067a0bb4173808f011a03ba28cc2ed05ce024416387130e6d0dd6234846308721d72162c3750d6a176428c82c506660cfc2348914858b0dd42ec86b50a32314442988650f461fac395879d0f6e0b124f6c62112d91ede4298615053e09bc2068a590f6e25fa44bcb6513891ede30a86f50de2193434e86950d7e1a1c33688970d72118c2a6840f0f6d225e3178897092e184a432c397072621941b386f50de2257448986d10da61004334846311b2142421c81a713da068a628c5d90a320b1430d8c51067e2492628c2c50c36314411c892498a30b1430d862712da31843d1872b081a26a2162cc510de103be1b382c505860b1c5a987f90e361c8c0b2811f01dd326635586b698a31a5435b497b92f6314228cc5d919321bd432f851899372dac3784c998cc61bd264bc39714722cf264acb9f13d61f2420b8450981f005c60748538472248a35ac5d90d6a214c266896a98230134025814290a718541a28627099a258c0368c108d6b0d142ec885303d213344a289690d561ad42a6896300da185c608cc21100e244c11c83970f160a9a266c3450999) (ReplayFast.packedGroup 6 0x364208ac1150026046a172cd791a162f140fa82e508c135e6102835708d130ee61d86f10dea1b4c6bc4c3b92ce16542ce8d79187636be36886ee9b5b0d946d5826f0c1e17944b54dab876229c40a14da98b06369e29f85471b4b27e44064da38d5225b26d0c7f70f4936163818d8512d5367e19f82a69b3b0cfc2064d9b943e1ec26ccc78b08192d1e3958b469b2f1e3c2064d95945e1e725d1c34503b62e8c6964d938c4e17da6c8c6d1187536062c1852503c636026c7c7cb15551d660f4834500da149430b81470eb21d5c3f587cb10421a2c22a86f90b9536362a48c830281362e535896c9b13106c4a24a0b941611526c3c2570c520e8434d86b69b0b259c6c286d30da235e461d85970de9361637886ef0b2235e26c1c2a7146e05126c0c5cd10861a326bfc773104535f61a2840c9af7092c12f84e49af3259c32d86611875280e50182a49aef17943074d758bca34c26b9c9450d8e256a69dc3e71a7535c60e7815e9adf1fac3e64d6d8b1a35ae5c18d06994332841f0894296eb2dd448a4d6994120eb24d0cad708ae00a44d04d5f864a357a6b3cb13028e1d544f589f9072600c42a04b13805200ac5894d659ac621045f4c38517d1358e1c3817507b135865bc8d279a4e2fea6afc22d05b535761fb841b132d356e1b2841b075d35661278aa89aaf093c6404d5593f2150256cc37f15b1354e2c18d5183ba29342c18d4c9a9f0fdc5254d4d8ab2207a60fc1dd183d03ee07d813a9a97018c0a34d498d1e1bf2556cbc507720eec1458aac9a8f0e041c184729a8b049c09189fe9a870dbc1b88714942f285c5fd4d4194d21b9269fcc7f04ba0e94351837d06f617fc02289609a7b1bec52f868494c3275c530868698e731cc4b54d3b87f20ff41ff892d12262364661825b049234e64b08cc514f534de4058a590a8e30d437d4d358a8a213c23e8a6e9a670fb450e8a21149d34c6354860f0c1234be196828c8ecf20040a14637879603ac1e483cb0c6e05ac3b387f89a5b076c59e4b8f8c4e2e3a695c655067e2dfa694c6270a9a2c3a693c7f70f612d063848b409a4b297c3454a8195021712691c25d04c2093468f4d21873e0e941be837b04ba09844084d1f91a629f44084d0991d604446844d1d91ae04444184d1b82120e8a551caa30db934661bb83a09a2f1dcc4024a4b868a292a68ac37d06f620ca689c52b03ce2c52688c4e70cf131262128c489a1f160436e8d0d90ba06245ca4b7586ee32041cf804304922dd2685cbc508c531b66368934959b2b3442e4a158b022852551caa310b934264758109105534161aa8a2899ff33d467f41b9812e069a0d6c1ad0372172220ac4151a0a1142683c6c707e628c2682c1ab0795340e0d6814288470db409284229a031f5c66480bf14dd33fe19a8a6f03a6107c2284335866a10742274cfd8d5a17b4144860a99870e741d2837d06f6330a67dc37d107d33e61f383ed125d33de21286fc99eb0d0c0f2845699e719bc37e43ab87560f2a678c1b3079533be47381090222008a676c5890ca61b72675c37713160e74130825d049a204408488d299d30df44184ce786c60db41d18ce584ba2442671c5e50c3a17e2608cc1116c629ba670c9b31322227c5374cdf993e1b4c33082de964f018c5934233846609c414f4abb875a2aec1d74cdd8bd211e266dc2a7043a0a92660ccc10c15336613c82a48847108c1d747fb8ff614b266bc9c10042005c00f884099ab07a42284cd3882e0d141f0844e99a311ec2ff4ccf80ce07640a34ccd823a0eea665c33f068a2452664c42d08561cfa663c94b16a533160848cc382222582660c26f04620a7a0e3c68d038e14ac39f4cbf87ca32f60f184508abf157c38ec53f09e21c7265dc109022220fa65cc7150e361cfc338c67116a532de490825d1385329e2bb85c8985b0134025814489df1434289868a89db13bc2768544984711dc23c86a697df143428885ca9033148c2bf85c489e314fc27885408e3b1c7440c858e8acb059c2be855f0ac92d8e236854088270cd4209844e965b198c379455f8abe14fa481c5770b5a15923dbc6cd03721eda43ac7250faa14fc2a084f109051ad60d781b10dfd176e5ea81f088e3144c28886fa882311c4517423b8d9a16cc3db41c78d1a1a1c2918c2c81931b3421380bf8ce61bf2004c00911ee243448580bf047623d420880c906da22c40e38c230dea1bc436886d305be199c47883e30f01071e0f481db120a234437a86f10da21b4c16f8b630a12176c0d181c70b750b7e48186b4847723dc05f88f5019223e4596842501920db445888f3047623441f58c52847723cc48186f50de21b44369887507d223c411d866705bd21d61c88bef10e9032645888fb10f62404382870311f224140f48c9511e603246534cb58da21bca659c66d0c1532c60538a711689032636681e908220db41f2858316a21f1c3e487cf14121ed452c8769104a0eb439386ff0dfa06342c285cd063218ec0648c14994f23443c083e311e22b4c653837d102a32b60888ca984b60e92653c39d073e096c6534c85825216bc64247818d9a10441b684510f8e28243da8a59014e0eb439383cb0dfe1bf40908125063208842b1816b04ee1e043b24c9587c2325205fc8f7017e23cc4588ca90d561adc6568906995f16f42ab4ca991ee1c1438188f9120a))))) (q (q (q (ReplayFast.packedGroup 6 0x16042e24d898aae36226fbc3ad052a0e3a6efc64d1361376e4fc853c9bb30a4c24d8557111a125c4b6896b1bab1aa430d85e50c1e34c400a8227183536fe354861b0d7536de6ed85c4970716345c186e49afb1c7c4a583908aaf155c6db4cff8d56324631486b696fb2df43724a039706280a54cc1890a7d280e0308baa8aaf155c4b48a031bb2258a501c6ab111a126c24b8a0311ee36444b6896b0bca2a62501c11b12e2155c4b4870912ba34ec6df88b90d56222c4af8965068a185c0368ddf081e35f4496837719220ee4431826f140633fa6bec55712d2185c08d89710e12257469d8dbf1172222c4af89650f3635f411888631baa33fa6bec78f0e5e27ec08d89710aae25a4384895d1a7636fc45c888b12be25941a2806d19ea0cd46be8cdb047a35140a14df5883a107c53746c38c9e1b0a5fec33917fa29bc361c6c30dbd37ce0f48a4c9be319cc3378a6e8e870e5c3a18390951316045cd4a6594ca1b822abcc731b7e1aac35d85bd0aae046c4b88bcf172a1ffc544896c9bdf1b046874ded8bd619e26f5c451163205126f4c03700860aea6f3c03b008e0aea6f2c8691bc727e45ca4d3f823625c43268655122634fc4b546118c46184268bc32f088512be2a28d17095d3786314835104a60afc68286010076021267fc6c113ae1b84676864f0af633fa3cdc79b1af9377e08d89711a7636fc45c8345089e1f2c6ea8789046235f26dfc96d1b7e1aac2a88db50d7536fe355811b12e225a46df85530d66258c2c08bcf0d8214942e2881d12da25ac2f28d3697af20945eb853c9b7f1aac6df4ddd8b02216636e88590b89376e40785469bb31aac05b896c9baf16f43864a89823625c43608a590506103c40586210d52152469b811d151137563e48a11023625c44eb864d12d626c44b64dd38c4e153435d4dd18b0e1fba6e6c9d7083628626e4c3fd089d371e1c086ad05120f026e0c48d0cc213fc6dcc6f30d3a17e26d8c5e90bfa17e4330848c9b1714942e54d858216067a539ca73112535be07f8cd494031c0452f8abc8d031a0450086c90df92b164058a3f103a21ac62f47378f96208441e886b08aa1c0414181d703d619cc33786cb14de071c50084f50b891a163d887f70a911a0e1dc83bd081e047452187008cff26c432ccdb90bed02463928737012105a61ce825b15a62b144b0411b9b1625746c289691b8205a408d86850cb2107c2d981d70cfe172c3418dd10f8e115233fc81d105229644fd87010cfe1152342cd85179e36144b48819103e27e4278411b823637043598d851b1625746d189690b5a1a146d88d6f1039371623d85f69b6315dc2e24d6f8b5a1b2c4058a590a920a0c08e840f083625b44a28d3715131a8c1dd46858b5a14946e88963103a154c45c81e9194d19666e08d851b1625744b48659179e258c2a988b903d2222c4af89650d0a2d4c3ee84950a8e204c40589fb103a370c50085ca8d0b1b2433782ff18f621c4437849513f620943ee8dc30b9614ac38f465982d2046c6e086b31b0a362c4ae8da312d21b6c292861712d625b447b86590d9219bc342883512260d04344883914b20bfa41ac6631b891d1e22a8d6f0d111a1632686511362094c489465992da25a4292849b12be259438987d7106a2f3c4b585e5111a222c4b286590e7e07ac2e5881d141229646e484970c1d19664b5841d0ce60ce4380887110da27ec3f5844f0d12193432c89b107ea095c4964169823637043598d851b1625744b4888b12be25946d8868503ae07a40f181eb1172154c4b1852518a2349439f8a890e8e05a43eb4d25883a19cc19c8d250e0131462bf847d1032240e531853c82d31b2c2bb85c5103a202c481854901d605a23a3c5250d9219bc17f886910da27e43f58dc70a811a16445895f12ca1a14292852b0a4637443e3881d1b8617242bb8747147e21ac6e6841f18a211526e6cdcd14de1254364866f18f51d1e4b185531172222c4b285470a92125409387469ba314944b18553117214ac4458965101629642a38549024e373e6e684948f7b1b243de4dcd8fc61f7439187c10ce61c02342c5cb103a20a44118a09101629643c787eb0d0a19b44b68dcd04de372447b8345053e1a34118864d136225aa6e6c60d0926151a6e4c26f050a251420d84c307591a162e5882910461fac41087e90e5e207452c87010d16106c1998345128a23dc6e4805b0d0a258c2a9814711711a16345834511ee1a142574dcb8d960bfa6e4c2bd050a25b26e3c68b068a23dc342c47b12d61a2c34283410c9a2f4c4894dc584a626c26e1c41d067211526e0cda31b7f31cc35d40ed81da04ba2eac4550f9e20942ea47bd8d9629ba205c73f0f7a102a6dec10d073d36ee2f586a6940314ac5004db9808e123208dc11b1b0323dc613896c98770d945a48390984f1aa431186b6894b12943454a6794ce115255ec5250c2e1a2a08dcd8b12ba36dc4a28d8512d2046c4b18c3b11b227b455e88b9025220065b288011689046e08d864d1b1625741a28d8512d2185c6c04c219842244a08dcd8b12ba36dc4a283451b0a25a4377811b0d7e236420d81e3184d36de3558c730d6d36d630d896a9b03360446c8c3b987625aa6d9c1e908a9365e292868d1b2e21126c5c96b0e0a362a6d8cd85179d3646311896c9a17139c334411b92ce1bd437785950b3a) (ReplayFast.packedGroup 6 0xafa66bc1c3026d12d630584b50c2533161bf83ba99870a241de4c0f810e05725e4c159006e05725e0c58d0a7d09ae1c08474829f0adc06f82ba816f0a143118c270d76053c1358bc117920ee41db86a306c60e041bf80550c1e11d408d8493092e12dc2a980b705760af41c6813704620944059835d0e0a2b5460788e711de16bc2c08da6981f270c49e8beb87d62f3e1ca87a5143e2d925e4c6230d762f046138285065e37b43078059092e12dc2a982bb057a2f3c5364bc1850a188c308860b1782125c351855314d909ae0a786230d760a145e48013003200741c183bd0772072460786110c1612dc2f282bb057a09ac1908bea981f0a1454d458783c616bc1ff86c10b0e29925e8c40507ee261254dc38307720cbc1de80fd1bda2a6c33c4bcf87020dfc22c84751a2e0944059835c96c3179412c824708ea183a0a7cb61050a0ddc1de80550c461aec5368b4b029e125c560860f04aa091434e8c22896f12dc24b4b6186ee0a145b083bc96b70de41ec48e591ca303a481c9030b890f7e1bf86a90bca186c307874f0c120a2436b86410c921a9c4d885f707be0404023847696170fe42704ae98d52188c35d43b795d20eda579c9bd0cb619846264aaf837a2aba556c6d50db2335a4f6c327065608ba4b7c50916b50ea612683a892cf0fbc1e5496596f2232a2b9c53901e615ca4b1c5250b890efe1ab834f178a030409983be911b19342ba86f491171ab4556476f82be06fc0ad4557840a155a3b3c11b12dd155e0fa80c0838f080423440cf819e032c2e5411b92c623dc6c8811b12e21d9c69d895d1a7e1c244468557128a071c02d811b12e2258c47b87671a7625743b7888b12262bcc49683650462257e3ce83929117258c47b811b12e2101c20188d9125a091412a8d388edf046c4b8896311ee34ec4ae82bf06a2244c203840311b2330c4964767838e016c4b188f7023625c43b3876f12ba1954489896b06a22c2a3b7c767023625c436081c713da155c4a2888b12be259420d89670f8e215c555876f08a21b840e984f50af62ff24b3c557128a106c0e3805b12c623dc5048bcf06662aac3e489eb17a209bc15d823112ce24b41b2838e92cf258c4b388f697a3155c4a289ed02520eca5e7c557128a071c02d896311ee0afc15e826f111224b44b3c25712d51d9e2ab8945023625c436081c700b6258c47b89ed0dbe215c504876706660af4137896712ba106c6e6813f0765259e08d89711a7e1b0436f88570e1222364f68557128a2f3c0948d808ecf046c4b88d3f0d821b7c42e818910c627ec2ab8945155625743848dfe8b8707a422b41c78aae25144f681290286046c4b881c712ba34ec5e88557128a1d5c6c741c7998a1c244b4811b12e2258c47b8767111a259c3608357069e03040d48351122619545e889ed1116257c4b285810dba215c431885d10be218452c872f03121fac4128d13038e051c42785c30df620646f845c38df2170c34441c792c623dc3b389ed198a1c244b4811b12e222344b386c106a2244c32a85810dba21844128d1310be1fac42e818910ae29641ab834f018206a45e8888b12be25945d886fd0b5a19cc33781c70e3e1fc469a8618998b362408d897112c623dc3b3888d12ce155c4a286c106a2244c32a8357069e03044f68463038a04a46cd89d70dba101c201857511b224b40d08cc3048a33126cdc9ed1bf2218a6c4c11b12e2258c47b8767111a259c360835112260d5c1a780c1039e07f40fa896911b2161c2038bcf14c9360640585489a7f258c6c04bd1823625c45e88d3b12ba0ccc3b3c9ed0aae251409487669a7b16045014bd1866627b42ab894502522f444ae87678ece046c4b8853f172a16344b488d91a4f1c241048468947704a41b28a3b07212f464f68557128a04a44b188f70682244c6c48997125a093c66188d903b637aa523c7090d79258e4b68db50aae25144f681291c0e25b43548a4712ba046c4b8888d12c624b435b8709179e25a43608d3f1a4e0ec41378bd11b36079c2c08a1697a3126c2928617092e2f4469e4d9b8aae25144f68a4712ba25b435486b70e1237f4216842b1116259438f87dd12d2046c4b885811c09349e2ab894513da291c4ae896d0d521adc3848bcf1a4d27fe139827113fd258e2ab894513da04a4703896d0d52291c4ae811b12e222344b58d9b12d22d044b1849700da36b26cdc129172a366c5a4880907261cbc14b81429c0f291c4ae896d1c0e1c24535896a9c0f155c4a289ed0252222c4af8965179e15246fe88130e5e050c03180671a8633226cdc12906ca2e546cd83b0948f155c4a2841b148d381609484950a96369429f4e0383d238062c085c8948f291c4b18dfd12da1aa405b4dfd823625c43608557128a27b40948969179e290c1414c738dfe29fc2e44a47893631cc4b6896b0bca1aa44f68557128a046c4b8888d092e04a4307860904de19b4360841b0dfa291c1d94df98e5e050a6fbc129028917c62f886fc94ef0a9453b83b29bb315ec5374da386ca27ec3d387b31bee113a4f6cdd912c627b445c8dd912c6368c5a54dd99172376447b8df91bf937ee31486ba9bf3380408d89710aa225a42c08dfb0d821ffc0c48a5910ba208437d86dd0cfa37e2700c11b12e215446ffcb9512d137f66c88da30d7537ee2a88bce9bf325a408d8971179e)) (q (ReplayFast.packedGroup 6 0x343c4e14a3994720502618cc310d0d3b367668cfc9d93006c00a87df059e3ad47628ec91d66273a767c6ab1cbd3b363098621092d3b267648eb5059e006c00a87df1d8a273a765c3230cf13b2636a86f3059e006c75a830712321b54184838507ae0c841ee81c5045600543ef801d0b361bbc222870f0d5638aa17ec2fd0f813b1e1fc89469d6b006c00a87df01423ad44ec4bb984fe2ee2260c4c90982188424c4ec584963ac41844ec3868a23ca760c62f0d753afe0e28ae50642030406f815e9d7b0d144824eb79d6e115275dcead120d3ac632e8eb09d730d945bc4eb783d2113c54988b49d6b0b3c00d80150fbe0e140508097004213542f788990dae071402f844513da0cbc180864a9d67199c32f80209d6319940104eaf91320082756c617134d0a1e113822d050e300446f4eab83b62b5a754c553092d3a9e37785050de112b603584ac9d4b10941d6406193d6284403083909d470de41cf4ea18cc61b4c37947df82f21b644c487de8cfb19f433985cd0b8a079c60a4e158d9616b470a4e9f8daa327c379866112a1192613f8625045e0adc305834f0c9219e274ec43307a93a6e0c28a7d1d360e7c68e83a912a93a6e0c28a7d1d3233a413089549d330e941ce837b1a393a5e2d78c729d2b16046994e93847e252a748c2d911313a3e0bc81a29d1b16042a24aa5954a0e5a745c09d061533a61bd8ce89d131bfc18d86fa9d0f1b5c21982d707ad3a162a886bc9d071e3c1534e8188060d8244cc6d7113139fe16683029acb1b640bc83d897cf19145f34bd5812a069a5dbc5950de12d360838203176d270620d89548eb338c41dc822f064e110a285c23d046a1c6a0f7cbd503dd0f4e4e7875913920f4c118825f04962d346b28841039e2ab40ba85990142068a1e9cbdd06fe22b44e0850b1cfe1a74556896f0b3219945b98b25063a0f4c0fb81a29cff27041ec8d6502f2122400b450b8a161a7455686650bfd142e5ee837f115a270402f83d91aca025c0bc80170b321994298850a9cfb1bf46f8c66f0abd370653e8adb1c1e21025dcc3850bda090c5dc4a71828a29c41d94cb384de32ca6d8c5831755264e0bc89929a7301f40aa46818a1a1a022afcb630abd19fe354867e95fb006c57e417f803205fa05bc6ad016d2e6e28b851b0c190d862c086c117350d661ac80b506c11cde2d7873697fb0d245fe4d0188e2340269acd391a6903be20080ee8abf14442af4cb98a2632e254dc6ad1535123e6e0848e9a8b144c6f849ff809e27fa5ecc04d1a891b3e2888bd88acb1b3c2b24c158a2230526c0c0191b01361e00a8db0980b0a4c0044ae390f630124ecc38513b108367148ae280f701ec1064b618c3e2d825bdc01b16f532ee67f8d8682ff1b640bf4bf986a62fe2308c6a90c212d9e2f28b6699430f9c6504c5b821a32ea48fc91f18b531364de8c4c896f016425b4aad8dae2ab242ac50310a9213602c884c90930164424449980b212624cdc09713351a4e116828e8b772de43d986928acf17742b385ba9cf71c8c63b4ad580ee2b54148c2bf063e0a4273cc10f04aa0e8273bc2d307b939d632f86ee9ce72c640a04e71816601f409d815c9cdf16041fc8a029cdb1f2c22a4e6b8cbe1bd26d6c43307ba08a416d48678b5e35820bfc17f070e007400984e710ce36b41ee4e6980f60ee4733c383106539964e88e63850a1ab472d408186ae0202730c6630615397e218837f07712fe61288bf880f718ac03d4e5d8c5617da72dc61f1aed337e37a8cdf0de139663688e578cb61bba72ac5e1144a17f2722c4310daa3912564c0bd15be2b24009813694db38a4536467f8bca18243a784df0c8219fa24bc059092d2b2605a80851591394e0a78085057539461bf828108760ee2727c6d50de539364128d8a9c970dfc08d4e498bda11e2515ca111455391e2d78d8a9c8b0dfc1368e4381f20eea720c59d0de938fe2ca8c8e85cb1c141724e3d92aa193432a89b104a6244271dc46108c60d3c2ab4d878c52324412b8d870d2e306c71cc015006e37a402282bf0bfa0c7c2f2829096f700745bd4e379a32384c7048d088a4f149c2e54e3582ea0692719c5af0a8d38c61de81c9077138be022848c9c5b23a40888e069c5714ec3534e2980aa015c1de4d1b86fa346a1aec2b7029e0d72713c2b700720af25bdc38116f5389612882be96530e045944e2381e20eea710c2db13dd387e5478c27127d345e14283bc99af0fb41f8890e973319544eb40f981f2335a13ec2850c160ee41de81c91a2d070e1bf843107760ee4140827d1b6a0d441ab80c111be070c5cc82da9c3b096415f4e1b89fa14da70cc1e30b06364267dc3a5073e091412a8cfa9c2f16042d786c110ba208443586dd1c2b171433e82fe9c272aa469d4a478c5a291a708ca7d1c1e008c56dc37b15b5383e0888e049c1b1aa44c04a478a9a291a705c42518cd38262c68be09c0f206c08488e896b71b545ad4dff91ae29f46ff837b10623474702c255074937fe46b8a7d073a0e7c1228d1c9bfb1a6c1cd4df98cda18326f5c981068224926e6c97f0682248a6dac55708bd36962d78b951b4a15226d6c32705b5369e32282da9b37332439f85b30dfd36466a685c89b1f309c4654d898b0631ca6c0c383178a36040604bad8b062eb26c0c135077534fe04182be9a7311b42a140818102) (ReplayFast.packedGroup 6 0x3c4e2f282530bf93c46113828c9e1f0d042e14f0d84721e6a429cbc310a623c2785c3870045145e32686551362094c49042d98a2e0b6233bc5170ced0e3628b838c9133145c44c46318a2e18c2248c51709210a1e28b82868293145c0a44bbf8a2e2efa759c5171d653ac628b8eb09d7f145c75f4ec98a2e3b226dac5171b692abe28b8aae877f145c1df4e3b8a2e38ea172c51705c9070e28b81c29b03145c6c045578a2e155a445c51711150dd628b8374802f145c00b401f8a2e007a4cfc517133d1d7628b875c95fb145c57e49198a2e2462010c51700412a3628b8a8c978b145c5e24ae58a2e2b92584c5171611083628b820c93ef145c4fb41fb8a2e07ea07ac51701e9017e28b805e89ab145c26a48518a2e2142060c517018107de28b81f69e13274c1fc89809d8f3b1c4ad4f07833e069c2b681829e0b2c344c2840312290f4e1fc890d07a626b2781cbd111de0fe446d4f018de23a9c37789d90b22239432f88d29dff145c5ee899f002e308a5fccbf91065394e30f85e516c201ec72949e187ea0d044f083909dfb011402081a49df7179464f874e9df3188c30d89068f3f188c31088fe871f1e7c1c74ef788b60eea77ac6d10da631326efc2311bbd3bce2ba86f29de31b4473a42fd85fa0a9214cc29902893bae20b8eea9ddf0474776c37f07793bae1f084509dd30ddc1cd46858b5e1a12773c47d0a793b9638286ee9dc71c0c35c49dd87ea2772770c1eb0692115a76fc02914593b761008a449d6b095475a4d018c9e34024dec26f13351b9632986e48a2f145c4de4edb82223b6604e81a495a327ec5684ed78caa1b7a6d6cdad07b13b4e07c83b69bbb1b0429285af1bb93b460f485af1b213b362858b529d8b16bc70c4eb5821e0e92757c10d13153a961138a6c84eb09d436e4e8b821a0e924dcc22d051926d62d783651ac1145e4dc8517136935e61a28ab5089d145e30d85169a4f04c41de4cbd84720e5a5cdc3f719792c5e1bc8dbc95df09745d34ad1881e113a553c1eb0e45292617a83dc942f09447454a0d84a200f418549ed849e0e924cdc36d1d4923f628582a68d5f16bc50b45a787f2275a28dc34308a5145e28b851b0d52169a2f4c36508360eb225bcaab1426275a16cc59d0b2a0082154c2a913360b6400d89b913021c1433b42d993360aa44dc88df0d561a6434b8449070a0b644e58247096e27b4330865b088a00840e5859513250b6631886d5070a23f41eb8179045208b416c82d500423a9c357835c896f17a425b48df9372237a4ecc7030b361bc246fc3850daa112450688df0bde1a9c27389d8941b1b542ce86f30cc2272a4ecc01d0a75237e31886d5070a00840bc859507ba1bcc11682d511be19a24cdc2a913a5237e123862906b919de6bc84d51c7512de1238a5c871b1aa42f683850daa1a9c36a83850ced0aa61c686a90bda09fc311860f0c162e6c1c2801d096e1b5415486a71d5229b433bc2190ced12de13f86a90bda188c30784b70c921aea44cce311ca20302324c54d092d12de1c6870d184d0e3635486230d7617b413f860f0c162e6c1c2801b092e12dc3248b17071a08a41ab88de8cef17b41c2869f0de615a42ce802105b22264325867707ae05c42224933836e05023efcaa713f918c675a82cf003600543ef8ec513961246143801b002a1f7c1678eb51d8a0e14568893c850f052414385ed1d92006c00a87df059e3ad476283850c6208c44bf895507f20d944e084908c6318c40a4801b002a1f7c1678eb51d8a3b2449983f912aa0d941c789f30f9627045854933850e006c00a87df059e3ad4762897e8c63006c00a87df059e3ad47628bb9120d1246181822f066609bc506432390c61e9c4fe4149926618c4167801b029200543ef8eb51d8a17b4144828717723b244bf89cd0a2a39bc1918ecb13860d7c26f854d01be039424884c092670b3c00d80150fbe3ad476283850bda0a241178249127918c6167801b070a17b4144822f049200543ef8eb51d8a24f4167801b070a17b414480150fbe3ad476286ad050e2ee4764890712fe0ee424b840f0c2619b4259c6c114922c2a0a4c14909660e1416785ed051208bc12486ad12663ad400d80150fbe007429d86a709fa10ec1e880c1034a07fc08b44b98dae38aa259c2cf003600543ef8be503263aba0a4c2cf1d6a0c1c35682890bda3b2436d801b002a1f7c0a48be51da6008436b864100be33f430984b30972266a259cbb9003600543ef82cf1d6a3b14183814917ca00843208cfd0bda0a2431886ad1d99052600d8015059e0e142f68289045e092475a83070d5a24cc00e81a3034e045c27e843b07a2030410c8cfd0c260ef40a484970966039a27ec6ad06330a241dc4287859e3ad400d80150fbe3b144e682cf003624646938ec90d823b4400d8015003a0b3c75a8919060609243ef8ec90db63b4c0d3811717723b14183864d050e17b44ec84fd08be1354425831901cd2766768801b002a00741678eb512320c0c12487df1d921b6c76981a7022e2ee4183864d050e17b4762802113b2190426a831901ce14d44e685158d52145218cc6db00b601fc234870b0d52184c249890713863b5c3f38aef134d0c4e18c831305413b5e5088ed58b021b72769cbe50b3d3b4600d80150fbe0b3c48c8eb51d8a0c1c3268ec90412155c2198be90d7e))) (q (q (ReplayFast.packedGroup 6 0x23dc4794095812a0ddc356820d138e260c7ba88ed03c616bc2c185c9103a202c2a4811d15ee0a247c0cf7d073d3dfe05981c102aa00e40434f7d820e043c4194f798daa1bba7baceaf012908367548553197e25fc7578377041a0e7c3568107021e052c011828915ed08362a98f7506ee08341cf4a438b5e290c633420d8d5a0ddc7148107021e052c57b8a570512103c61188270d7e160c0a8c5af11fe0a0a04ac09502a2260c0a889c7041a0af676288ec841b05444e382850aaa020c31282bd02a216bc45482850d5a3cd42498547147e21ac70b8c5713aa1d9c1bf88991dda083434180d9029619b40d3884d0bd63caa79ac60f0c1a17ac7654151850a1ab475486231e69025604a81510aa63de44be897711b616bc2c1853f031220844b14f799d52154c7bc8e7a9ef71b047044f799d52154c7bbccbf1ee53dd676288e09ee73b144744f6f9d8a23420a8cea90aa6054473dccbf13850546754855302a22f5e65f893c82a33aa42a981510cfd23fe434886f13f21fdc5eb467f997e25fa0a8cea90aa605440d58e6f121906ae2d788ff10f623ec48085250cfe34947b7811b0d9a0d9c1f0841718ae21c4434886f0f761d1441283c9079618f46c585c5035607ac73d4f6f8b5e14946928c5110f623ec48086ad06fe1b54714805d1e8223c466183f50682103c21d80c101863dbc22981d70e461ef4141886f10da20943f585c50d163dc63378c768cff185433f8eba9edf16bc3e387cf14b2209414187011b161b2436586731edd05460a88f6d82362d6662b887113f6334a0a8cb5907ea0fe4356837f1c52154c2d781511e82246c48b887f123a330c1a28617081e1cdc3c48189147e15242a3811d1dda09bc152849f0a810546356837f041a154c4d689290c623dac0a88841013a069c0cf857507a201c40aa811d0a92202c292881d0b890f460b886ad06fe38a402f80c107a20a2c1dc420d829a08325acc6ad06fe38a42a983610b5e2d647b686d500ba3d0448d891710fe2474661840f0876030406183450a4a185c62884e1140234943e387cf0cde296441282831b161b2c7b7c1d714dd3d0636a837f0d5a18c402f8f6f020a3d027b7c09703fe18c436a8baf033e16542ce81750a76308c6dd80169edb16bc356837f1c5224a43188f6b02a221047b687c71016152408e8f5b041a055438b807101813db631886ad1ed60544420809d0b5e0dfc270840f077604740a68549034e20342ba85589ed70414085884096b30dfc3568b589ed3113c7b3c7c70f9229644f584c3144d2d662d78f650f8e1f244058a5913d61524513811d16b2130a7b2c33b0b5e113c2078f670775330e36a837f0d5a358c1ec83b907ae05e47b28d5e82a30dfc0988175020608340a84cbf8c3619fa04ac9c70b5e260c04a8e1911d932366468cbe812b02540a58cc2812b25044c189c7012a3cc63b38c9398ae0c6643887a7173d02562aa89c71306242c73789d5012a1c3c79889cc812b16bc73789d50daa0c644548095124e017c5d78f2b068a17ac32f8bdd05a6103c325844f0cda324a04ac5af012a3d9e08e854910163d8a04ac0131cde275436a837f11521ab41068f5f012a069c79585951ecb14ec6dd431995a2249c1fa831895a322a4318805f106607fc04b8175033d0c66356833b1eca0474098854906322b444094f6586fe22a4356820d1ebe01fc0aa4f6384721e741cb4cc38d5a04140858e6719852d3e19d8b4e9ec31b045f04be38d820fe42c08be30dc13d7e7ad805d01813d760d380490b3a122a7adc6ad051610ec1e04cc3998620ca106c1ff041933c61228255106518de67886369eaf0a141bb85ed048a1d62790cadb073e3d5c1ce4dbb8da236ea78bc01d1e2d01ee351828500f63c827acc0450bf93d2604c81a69e73005c0108f489dff19343318ccb0d19396e085807103fe055a274c4e91dfd09ae1428f391cb609ac1de43bf850a0efa7abc04310653d5614283bf05790c66733831910653d4e12f85fe9ea3082c0fc80c09e9f3cac4764f4d84b2091c4194af184a62bc27a5c6650cba31327a4c01f107d106620c8339089d3cee00b801f0042206a78dc3450c2e1cac3f5829f19663cea248c8e912461654248865f1e3535de30d8d769e8f042c7a2c10510653cde45483bd076e3cdc7334f4381960a927a0c10b18453cbe45483f507c2249c79787669e7b01fc79e4f3f80fe030279ec1ff02bd3cee1a28abc9e7301dc14283b7077a389c6f48ae502a901ee30f807a9e6f01dc5e4815b15ca010c15a4f358c1e183435183b9065e37b2799c4170ecd37e613784931bf13cc61fa83e1124e2afc3b34a93952622ea797cbaf00bd39a6714805e9ca70a141dc8383165239a4729484d8c2621343054cf987123cbc67c83f912b93cbe79789849e5b3cb41fb83e111b13cbe1f0897080370064008801b115a39bc417496187c225824a8c5950b3a2542796c95d07d6236a795c5950b3a3132794c6671899070e0e180571cbd3c9e32d85fe9c4f1a8c142860f1c4e09aa792c64d0caa17e412989269e470f3416083029e430a141358e5a842f0a0406040d7834206940df80d7042d09ae1c1826a9e3f11ec5614f1d803e005c01080229e37007c00b881a854708c41514f19803e008400b882a9e2f0a245364e678702399a47bc3e111ed3c5602a8057076d) (ReplayFast.packedGroup 6 0x29260ba8103033e1a7c5244a3d947a1fd2284c1a70de614240524b61875a0ebc09589fe96b309bc3064ad1813a3d72560c69f02052ad6419892707fa0f8c4ea876702ea1b540cf81a107b20f742838327014a02cc2224a9584c2093440a4a5b84c220c2521c41b082e2512076c41b12b102ee130824d1065025604a80ed01761aac6fd8a2795d2272a4f2cae9130102ee4e3898301760af2341c2850d5a187c5b08ac08177025407689d10d5a01541428f37023a04c42d782850d5a152451f886b18ae1d9c1bf88990d0601f40ff866d02be21340858e4881731c3c37886ef17ce3caa02ac05500ae02e405d8f151dda110a209c017091906ae4f2879d13e61ed43e5841281db06ac076809511bf27146df89c28ea3179c32541ab81da1aac04a86b90e1a03b404a88df01da02540d587510236105c3668eaf1f4e36fc2d7828310de209452d89619d5e23a23a8c3770d563bbc36a801d190208ac3a841ab835603b404a88df930236fc4bf485386fe017c0388c228d2739bc4e741ab812a03b40d586ab174906ae07686ab012a1aec34988f31212188424b81ab1edd1a4e04a80ed0d2636fc429811b16b224f2429cdbf127a36fc7b986ab06fe38a46df8f4110a6330c2078dbf11be21c44fd8f9d1245237e1a285af081e1aac35d86150e02130c28981a9072621fc48b89f30e6d1a4e35586bb0c2a228c4ca89b7127e324c1a285af023638641bf86d511d638a402e8693081e10ec39b80c10f1228fc0ff8549023a3bb45c6815c900f0dfc36a86311c52308a076c9c71306274407685af06ee1ab475788ed03c6160c2e4881d101629642a48c57023a1d9c1dd8807081e216c4ea480786ee1ab477786d5073a00742f6875184521a9c1ee87178ae214ea0a4c9fb0f4e0f1a076c9411ec6242c4a089d11d8a23b4076810b020a399c41984fd081e06a44938149099a1d9a0d4c3f504722ad47ce40ed92823cc4485894113a202541bf86d50b5e03b4568892707ea3d942078d6309fa20ca076c5af0daa0dfc45480250e2e03b43e3880b0a92047472d8f5e81db229c4cc89bb074e04f43a88807124e06a407681eb13d61f044a58a26900f22a47a0475191523e747a089268e2f1b541bf88a91e5e0fd4795892717ba0b4c32f809d07ba3afc4f3463d82e23baa1e3c3f70e860892140c36b0721089619a8f9308a23e5422b421787ca3cb20f6c5ad194d06a61fa8f96812b02544e28f6d03da02540d489810b5e0ddc1cf86ab06ee38a4083810d021e052c52b8a95081e308c41386bf1b1106a67b686ab03da02540d4814b152a26042d78e1911d6042c082882a835302544c080951d1206a40a681330262015408e8f6d0aa61aac0f68095127e26a47b385af0a92202c51f881d10d6315c3b38e510182258c46f857517aa20aa0d4c09513023db40f68095042e3a2435583830776103c1de828101d200642a983a7027a3e8406081a9087a046c366893f132a26dc4d4836707c2290c2d78c57025e21c443488ff0ea21eec3a28c770c7a0f2210bc0951d1207b47b686ab152a025410b811b0d9a105c1e3893f114626544db882b06ce290c2d78c57004a31bc43888690afe15dc3dd874507960f2431e822501d627d21e3c961100e004403b87170696094414082b4842f3e841bf83c7042e10f471480c09f53042c7d441f39f4207ca7d4c10500453e967be83a08e2f01dc0858fa102aa07ce0f980c0842f3e8438b82169f4301f40ff81549edb02544e842179e2a085c1db4c6f92da20ac03b86cd082e05540e78c7283db02544c081ed18de3e847b64c5594ae315457b4fa18d5632044c58107021e052c7d280229edb271c637c1ed012a3e847b68c6f19430d844e94c6f8d560ddc650839f073a1d9c0a58fa518dd3db63558eaf1eda1d9c7d3c6cd082e16bc4758d8983c636227d2c22715ed3e8e75788ec9f4307b475782bc9edb0ddc1cf839d02962bdc1138eee83db02544c0809503da27127b4c85710c61ed44fd841283db025449f809503da3d9a637c37f1dda31bc1dd4f6793a63c241b04f639cde27520f6c095121202540f68e898b5e386447541ed9d1202540f680950aa62742076c5af1eca107420f833b0f92203422b854903d63d8c3e087230e9a252c0768c7717553d9619d8f6883db15547b685550d560dfc36a8693081e07b42d78f671ec93cfe34782828d270dfc1eb83b9064a1a4a744c3e10ece0fd404a81ed86fe1b5402e89d1124a1aac31880271c520a3c06083bd0262052c6118baf0b2a167429d80170d4e179c4e540d39d1217242e286b501a607b2775c1f3033d104e366836707c23bac209841503de105c068844e80a7014c79f4bcd803205d45e680c09e5b3cb44964f9f8b2a0682783cf07038a067a7cec3f50676113a7cdc40706c13e6612d80229f2f0cec22b4eef86ee38a436a898b020e043c61145278b5e0a14356880b14b2149c36685491dde2572293c5af050a1ab414186fb081e19b41dc86a3109907860f085269f2b0d0c3e04f9383a2077c38f4f918fc21e0a076ca590d920bfc1418639083e03b45174f8f9c66304e2878c129f1b202c2378e329f170134028854a9f131c3c3784f8798ae25c27c2cb0d12860ff44874f8391e60fe44864807900e24b41f1890e92c32584416409f813e069a7bac70f0ddd23de0eb85c8841b)) (q (ReplayFast.packedGroup 6 0x10467b38a830d25055e2d7815686530ca4183400f87c21b3420d8365184a334c63a8b910cde1f1c11a823d14121ed42088f6d014e0f2c1e480eb001d055e51e831901da055c032811a845b18845a5406588361b3437f88710f66029c08e836d180e3db443787f70fda27ec1a28cd308aa073c0eb81eb045a24c449b8e3316c20194609422d821a05620abc319147a03b404a8157162e24fc49e8b170bca0e34071822d0b9200740bf8263191e26c2116c6a90daa08b441640e38c361794541810b090e01e456184c10bfa1bac70d80e318790e3624b8dd482af03b404a815708360e342d585c909411cde4448e331bf21c022e4c6d5020a0e1c0ba8d6307ba0b4c1668d89033e06840508595003d16ae28785131c66290438044a18942269c1a28365083618c44c8881b004a172440e88291412202c4fd85ab08aa07ac5b044a1868a0d9420d8b590c2e12842928a0115c21f9439b81d703d634943378c510312213c537438d88362e344914157812a03b451e86d502ae18c459687e30b3a16541c689510f8a189c4a74951870e05d473b801e929f11d46ba882a8d4b125c65f89a8871b126c24b8cbf1dd5055e20d8b8d06ca0e2448b891d068a24943548a830bca1a94533891b0f8e11540e781d703d6055c1c6801d020a05d413181a10dd626c21c6c6a90daa2044116c385071a1a9c28a853b045a27ba0abc025021601e45b08157023a1a122e4c6d50b9215d43798b010cce197c0bc80168b9301e40858d710b911f8e36a8b2d0b2a167404e825f160a005a352c34508362e3448e887f122e185c2508a010a4a24940eb81eb0ce619bc30d8723168631dc4118962863328f404a88d70b5e0c62325c6c10b021b8443189fb066a1e9c6be4319812a0c644aa45b98daa0b4c17b89510de50c6604a8319148616e4744895b0b021b044a78949110e3b1c53281eb0f822f8c11e894b175516e6521840f0daa192c2ba8e9f165a327c0bc83d907aa1a941c2899305b602f42dc464b929e221c6a6841d0b92258c55387e30ab2203424a8e3286330c644ad8581176221c443489fb142234bc3f789111d8e0f9c495811b021a2bba18cc64b063224aa325c10d074a29f452d4319971a2444331831902361b54379857512a2179c16983450c9619b43808a0110d225344fc86271b8a14f218cc6cd06321bfa51ec983147a242a615cd49075928f651e8c2b1ebd37964a08c5787ee1f7c2284a3d91da242c7af8a3d0836275455acde510b528f604a8e19021a3d7c4e685af133226ec20d8c5710e221bc4fd87b30fee20942d58549025628f41d183630d4234541d68f89004a15d44ff81eb0b9128f651e824d04ba0984493833b089e11540e78ab498af16bc62b82830e021d9c35f866d06f22bbc7c483a30b3a3cac12682610bce196c325883305ae05d46b184451b1202cc052819e9c530934130882a9c33242c7af841b12822c1c6498e6f0ece38644ea4a678b5e28244058a59111238cc5338700960f2504493836518492c060858ed894cf09bc58344a1868a299c6c540ed812a03b47ae84a08a3f0ffc7bd44a181da271a189c61d0bca2c02076c09501da260c2a98ea91e8106b671481ac83c311ec2f085f6835b16bc2c1888f12e625e447f8b6518ce0a0c38087ff101206244ae880b0f1e20841bc8e330a9217140f0839d035a147c25084a304620c4c3de4e29881e10944ae83791c5226141b08407073a0e7c48a8f9584b6041c7b7c249105d38a61bc86d5073e0e741eb8107021e08a441740ed81da3dbc07680951c523e52615c41b18553e762c3895a94330ffc50c4f9791ae23bc470841b174938a675485531f2e30ac20d8e289857078c2c185af0b9220a44fd8c2a9f2f3aa42a988eb1baa23a2553c1d7154d286650c87ee9f2b03b415e4f759d462b4c7be4f7386f231fa7b6c04d009e0eca7b2c10f15a6209a7afc09512b1296e1268a5a89231b547c440ed81da124473dc5531d5239ec4e24f5d8aa63aa44e28dd5138512464e380ed81da3aa42a98491121232fc4834f41930237544bf449181da154c04a84910cff3aa433f4f31925e043453e839f074a3cb61bd882f04c225fa33fc67f1301124675485531c921244796810d1e6226b41b08f379d4634ea798c41b174a274c6ea89ce9e5b106c7968935174a250a796ce6f13a6375434944919c92106c75485530922043453e839f074a0de41bd811b18ae21c44fd87f51a423bbe491825b1035124620d818517ae124435f86d50506046c43883e11b452f5e5eb893e89233bbc4d3841b06ca2b842d78ead16b21f942484ae1809a1a145704b598a260d1450047e588de11b429287e48923106c2d789cb09221acc1a2873714021eb43368b5911113bbe65f89a91dd7106c1b28c25114626544db8925165a15d430b834515321cda75fc95b1cde0d844958b171a753a2658b892a9cb732fc4ab4e499d52154c714c957197e2552076c90b130602540768e29021a0e941cf8a3d86f234543b3825b18ae28f44934e29930625042d78e6f19262e344ea8767124e386636a8f891e56197c7ba4c2587ea30947ce4d8983821112697c33b1b91330e0bc8f9e994f183c30482271a5d31be130802297ab17d43774a5586f229525d2c5af0b0223fc42d44918b5e24f43498c9302361b543788ea70dde12445c6c3f51ec9) (q (ReplayFast.packedGroup 6 0x15d42ec401180ca054c0088913125d004603280110932054c04a894706ca26142c086c1027a0d845e880d30e1a09ea069c5af111e25e44bb849711fe0bfc069866d103a28bc2f089810c461aa4304415380ca00440a9848f03ae106c55a41538022075c20d815b1cde054a0adc1e318ad054e0088499012a01940a981d70712106c4778c9302360b7c08e815b1f0a2124504880b14b217a47198a5104de124c33686111ecd056e4568ec91ed6056c0ac807703e62104166838702ea2b041ee41d780ca02544ad81d71cde24aa0ebcadb1d6a2b1c418415382a6078c7ce841b18ae161c24741538aa63e5c75f841b02a6075c7378361174a34ec6ac893483af106c2a98361174a0ff448d415388363aa4456848f19260b7c0eb811b023a3b247b58fa10942054c0aa81f306960afc3118f6682a73dac0a9807710820e1c0ba8bc689433b24456825110820e1c0ba8a4902061a7c07a448f92862b6c75a8ac71081075e2d7841b1e0a2124247862903ae3d9a24cc01100ca02544c18959093227540ff8e6f03d5126620d81e318ae237a0ffc9d5124e0ff41b041eb9282093c1d2810d11d904ee0c488210bb1004609d801100ca279440c413b802220642a9867e802301940088adb158e3ad409d8ec5104d04ee5638adb021a383c1d28257103500463f2841b1032019400881e318ae04ec574893e8277154c7548bd680231f940328819012a0044574893f00ca206457488eb0942019440c8ae909321f9404a813b010618b426284c709f207fc29b413b8276125c0f5413b8b56125c20d86db0d4a1ec441285af05be280408e8ec90b921ebc09d46a58b56125c20d86db1ab617a408e826f14023b242e486a5027704ec3e246a58b5e1a9440e87af8f5e042c40d47af82b2073c6c546a58b5e2964380866d0c2204ec41545ab892e1ebc0f589ee8023154c7548bd700221286649811a80233aa42a981eb00223ddc47541eb83d6216c247c41b0b5e282452c85e90e0209bc3368611139507ae20d81eb0f8e27720f5c41b05be04b42d785ab06ca2b8452c8f8d0d4a277425087cf03d63932008c41b05be047475485530db6280476485c9091e004440d448f8c52198c12987e3091e1802008c10b0021280649189ef997e249240cc819130522fe2f3865b0bf1222610e82769033019424589410fca106c03288bf11da206449388891399206642d881913a2264e30f89cc91ef16cc47b494f94661512489cadb158e3ad441748df9282122e56d8f7d074a0e7c1be8cf08093043453e8cf1074900461288077013a0124008848b15a122fe0f18de49113198c4448f2b0da21c3c54b448b83e6122c1a58b6e9127144c288870091131c3c37a485b87ea21263ce89fc903316bc20d81d713a11f967af8065012a251c7248ec511ae25546fd86291092396c0418af903ff07fc79e81051ce11dbe13f860e827701dc085876f0276056a3d7cdfb0c52198c3cfc25315711a4e1a58e7e81db078c1fd845080cb019434980ed11bd1cde4738cef14fa3e641d2469380ca271a342c19f0342028417a88bf0b3d17662d789628b971f245088ed686330f5c18c83dc8a3b34bc2ec8970861b24a41f3891281c702d4222406580ca038c4c281ad8b022a6470b40e380ca16bc51e81ad081e02544a3842512ba03b44c0897f0d52025436a85e5071a12fc2498da90a8e236c4058d63061a038c2ba8475193e1bcc1c286610d4e0f642b8897a897f186c2f286a9194e1d3c32d89b0895b124c2564453890e1802186c7ff0a7d06b603281ad130a160451e80ed0b5e216c5d28e1710de25dc0c48a3f104a14f471985c508f6124c28e897f0c4e12fa0d6ca3d00ca23e40768453061a24bc04a894713021aa435d8621035a25da229c06511b63cc4186ca3d00ca02542d7894713021aa4186897708a617944bf44538c421aa4229826f11121ec43d687f710d638cc61a870088a7188435485150c1e19b42498c790e010c3624d88f9128e14944c0897f0c3617946ea8493061a1ebc436888919661c02186c6170ee61fac2538eff1e3d0b7e342889283af28244058a590e6d0196762806511a2075c4868e6f11e62c5c69d836083af16bc0eb420d9a8a1ef437e41d7947a0194468809511ea106c07681d711e6043458b83a514fa0e7c08d837b0d9a205437f825b007221c4478815f13f60f8c1a081cf08a5075e51e806511a2025447a820d03ae07ac484841b10f623ec16f830d0f621eb4412886b10320ca2186c9090f3e1aa420d887b11f624042f4826f0b96207440c832910de1fdc719849318261834307830d1bd9172e4058a591b9e38ca194c7010dfe1b2c6a242df883621ec47d8901094221c443789fb104a27744b188f10aea1ecc16f826f0bd10b7e35489071df217943318c9f1d42182c2fb82df1d9619e4281832889431c0437f867318a21ef2106c065012a23d420d820d1b2215fc2bb84a10f6228243d688250f8e21ac260cc5f08a9128620d887b11f6356c09684a10f8e1f3c52c88250e02172c2958d44894311546e18ac506923e3a106c38911ea106c6c5882913f6277422888f1041a18c42e488150fc6241a032cec500c90c660e2818082af043c654406580ca28f407688eb1b7e23a2032c5af02ae0c640328a3c88230e1c507406581da0194386811b08222c5c49f8a831279) (ReplayFast.packedGroup 6 0x2544237825109c90a5647386d50d4a18c444e837f00be025c14a81cf05723c744a8846f09ca128612f89c288df1b54318889d1e3a2544582809d09c90e2e32f82d306090d763f184e485bf027417c888483c7161c00081e28573165474742958d5611540a08ebd023a0ef414289c483c70fd449083e102361b542ac857500bb2cb44e140018572000420d840f0b0e078c0f48c950236017414a8755168a0474762835c852b1b544f589f90ab20e441cb8b63109e15d42c1857f06c61a3c34886f310ee238c1eb85410c9a0b04018894b023f0a545a9405d8572000420d840f0b0e078c0f48c9502361b546b1805d0f921d547878b45023a047a02ec2b903c607a400889eb13f2156402e839116c615fc78787c70f96202c3ab82df09410d761ae88d6823f047c488835d8d56331215cc00107ea0fdc20d840f0b0e078c008805d11ae07a464a829b82361b541bf83d90d56390a02ec58703c60004008805c852b19bc3a042419abe0ee202ec1e9192a046c20786d51ac6106c02e811f8c6202a441887e3138102a636a86a50c621aac1bf8bdd07b205e4274405d83d2325408d86d51ac62444355837f00ba1f12000c1e30002001e0f484511ade1f1c347876a8003161c0f181e907ee0fd4003887711c62374000887110d227ec39787b31b8611545a28147069220641c5802901520ae446b40a988aa0d1414a400183d22374471887700021f2440f845503da0d24424400183d2325408d88dd10ee27ac4fc829b11ae0d9453981211712047c054834908aa1f1c3e58a090eae0eb40a38b39043a000438a877d0b55047e0f48a73024a04841b2811f0c021f1c3e58a090eae0eb40a3821d00521c443bc8240853707a414d830f869214ac2ea429b93f227ac46e887703d2325408d876f023e0a5646880cd816e23aa003c58703c607a464a811b06ba0a6c14a800710e221a443789fb0e5e1ecc4fc88251b8611545a2814716c62fbc0668819071600a426082b9898a0eb2003c1e303d20a6c2c38c9502360d744498007069214ac22a87c90f961f343e789f90eae1fac4128b63109e051c59c85cd00d215d42bf8e4f0c9a1d1c346866f16a61fc430c4007912607a414a8007061d0a560268a73110d001e0f4846f000e002c006846d12922d8c1b28a73024a1ffc4048805141227ec3d3872f0ee60eb46e184551712051c1378295145a2b8c199823100b60ae42928615094d0c3e44981e90d02224c0f489eb13f21dbc1c5811f098229cc09081250c021f1c3e587cf14121d5c41283ad028e087401487150e422e2c39a830f00de31dc5aa4601909e224c0f48dc30c0214fa260c6d50a7e15d459689548537161c0f181e9192a046c36a835d00221304456829b10e221a44fd89f908aa2d8c1998345103208c429f8575165a241c3d789ca915b0dfc35580c31cd10a6e14d846f16c621fe3ff880b1c650a6e44981e905361a063e4881f0d01212642d87f98afe148c2e6429b93d627e414d44c185be1d4c4058f8a8537213c44981e9192a046c355835d0daa1dbc118811f0536015402f83531452193429f84f10b7e16cc260812716891ebe3118285056d0a6e36a853f0aea2cb4483411f909e224c0f48345047a08d46d987cb0f9a1d5c3f58b45028e14fc14d85750afe393c32685bf0d0e047c3d7435d87ea1fe41ae89b5122116fe6a2820d0b7e0ca21aec8f110fe245c0f48c9502361b54355837f00ba015472880c10186212440c8231124a188c142835c8b7f0ce42df874690b7370c22a820d0b66317a424c91d10fe245c3e4881f10d21a066e1845503da317c2d9820d0d0230da40cc1e913d627e42ac83930ede15fc438886f0e5e1fdc250c4a1028d1fe61fa887f122e07a464a811b068a36cc3e387c90f961f3452c89eb13f21d5c3f58b45028e2ce4031876f046a0a6c48e89170a7e15d4727864d0d0e1f963398bd88edf213c1c9853f0d1e130c2bf86fd0ceb16cc6a241e38b0e00443b78675083622dc20b811b06fe1b5420783d903c62f743e986d50d4a05e479c41e3882e046c36a841b116e0dfc20783d902c222cc3f288af03c6160c0c587690f920d0422b47e5881e106c45b841702360dfc36a86ab00ba358c3e2c137077519d60088675117223145cf46758ede004443988bd118619d445781e30b062e6c3e387c914b21da44f589f9031a0e5c1c8802d0d1e0da41b584c30dfa150c39085ad0cde13cc3fc4675802219d4008876f0f891f4e76288ae8f8b22cc4ee87c913d60d0443988bd118615641c8839706d20dac543823f0f5f1c847b8476f8b0e00441fb88af07ea22cc1f0811b0ceb19d446446a58b3a19fe33386f28ceb1b5436d8ec9165a1f8c2ce859512a220fa300c57f0419161e2c38f63138d17a6356828514a516ae504827707590c3e364841b0cea1bf443889fb0f660c3c22a4587802223344e381e9192a1d9c36a85870aea3e22260c7530eae29643e588210981161e00888cd1da2271a29bc18910422932263c6c90abd131610e8b8a89430da41b5854100561c443ea8483093e38ca24cc5af019d123e3e9848285bf01345a2887283e7189c30085f9090e33720a9c6230bda1dba032c01503e5004603282df02a62ba400889c485bf004473d815283e718a456a41d78bce3c9a0adc5e70cb62eea0a9c011138d034e30f85fc812b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ce45d897d0ab2207c4bf81f311b6077452641f39306103c0f9858592ba0d9c2bccba9072507ce45d85590f0e1b546b1853f10121e9c1c98b8906c6251c1eb83d9015205e40f983df12f6149e33086f283e7332c20689771122196c29382d703e6011c4f145279122196c0eb85e71af617dc6658627081a25da017c011000225f401782950a4e16142ba858311b60d7c2bc895d118a28722bcc8f90af216162ac88690a7e20243d38f3f0721149e14a800112fa004401782310a4e15d42c188db06be23e42c2895d07d224544bf85878c52198c6dc458592fa149c2bcc58311b615d411886db1c9e0aa42c3435f84621b6c149823912fe24545968663193e3a8436a897b180a2dcc592831d01c20d7a293c97d0a4e2574366853f0ed61ffa293c011117625f427488f9111e25cc4bc853f0ffe20240c48a590e5e208429388db03ba15e40a385cd0b0a00a42958525098201bc36487130e65149e11886db0552149c727858792fe102636a86290cb62cb4330897b02f205fc41784090d463bf42fe44098cb619844bd81790daa2cb41ee8409064e0f62293c23107be25fc31488be89d308c411c897f122a198c262c9b113010f7e2ce859512f50a560008982805f000414a802e86d31b54378402f92fa004445d83970f3a00bc47c89811876149c4a3402f92fa004445d83970f4a1e7452c8a1f0a7e160c2bf8575109e1e8c3b68b1f111e25cc4bc8b3909821b34364895d18ee393c39d864d005e25fc331891519960bb214ac001052a23e44be83690f3a0f7c253c52713010da647c897d13061b6c1c98b8906c61a3c1b3894712ba1aac728828310d227e42ac8b650aea236c72782a906d20b844bf84098daa327c3308e2112f50da61b3895d0daa0da448a42958002004445d897d111e25cc4bc83df052a10041f4833f11b6257420483930f3a1e943d18a59163e287c3958b39109e103429f857f0982129c6b381d50b820ca2260c6fd0cea1bfa253c6c90f861502204c00107be0dfc36a833f05c200444be838908121e5c2ac85751c9e19344bf8c9f0cc225ec0bc817f07b20f7421d82c105b60ba400a8089022e0692204c68f10d20a0a1efc011117625f44da8946852b004445d897d052a25741b388c507250a5636a829507261e9450f853f07be245214ac37f0daa260c35589151122102402f88db03ba160c14a85590eaa333a204c6d50786245436d8891111e25cc0618295039e077446d84090d4a18c404b87bf0572252c4a8802518450a5636a8915111e25cc14a83df8aea0da6596897e852b0dac1b4868f0ab231cc3aa881f10d216b42d981470b9a1bf403185231971033e06781448483239c643801b8b1a2862003c80b14f1000600085870022006c08d8cf90d9a105c1208c95173e001c0f281d30f3a27cc4d7898d1136272452c885d149e0324676857b0419006e0008587052a107c20e801b09821c344e484c507f2226c4c689af120a3af417bc2f7047a0f7c2d3886313f61e9c67a8d7c87bf0fe4329864f07a61f2467a8d7d14de27cc2bd885d0fdd0f4e4f58061072215ec66342f787f21b041cb8ad713e6079442e87ef19da1b0c6ec401b8b0e000414a841f083a13043868e6f133a22ac4df801b05ee243461389d285ef07a41a285c313421f243e589eb0eae2ce46be401b852a106c0008587081e107c2608e6f12b6006c3868f031e0a129c1e98e6f139e0dfc3558627167e274c2f283df09622b0c2fe866505ee2ab41eb44c18e1a004446188bd10e6231c4678a930b021fbc43189fb1b1e22c47708be3047a192a14ac0010b0e0a5438689c909822414262cc27138913061fc84e10f92270c4f58a11138a0e5c6ef85a6852b00442c380010482001c1c480110e1a090414a8f83094f309c78442959cde26fc455899d03d20e241a28eb70f8e1f243e58a5913d627e43ab8b45028e2ce4031876f046a1f945284241918e39bc46741e394123ae202ecb9f082e27cc3e589dc8003004400088c70b0e0174207841b082e254c08d837f0daa0f641eb81610582078c12080a911ce321c355889b131a26bc08f8755199a050208fc76913d615640c38391072e15d42be858b005a1a3c348836906d61bcc38d864d023d0906207841b12a6105c08d81e30daa0dfc1ec8161083a107c49083410482239c6438eab13c2115c11b823f06d61f245ff87690116061a120c9210682105c08d86d5081e106c4a9837f07b205e449081e307ae1aac44d898d135e0a543e4845703ca1f0416f87a5143e09045f38e4f08df15d429f42df87223a4c1cb42958ab215d437989c30cb6198478e41e387ee0fd447380a9124101760088001118e161c0f1829500ba25a45cf89f30f96113c4ee89c51d7a248441a89c2852b239c6438c5708a2254c3e489eb072e08c44e280b7120a08e44908c71138501760c286d50db60a5449086a500ba061444d898d0db627ac4fc855907220e5c1b4836b04621504278846f0062157438d88170b1d0a561a089dd0f8e1f2452c89eb13f20e442618df1150d078e0088001118e161c1fb83f507c2248408d81e300bb1f243d5875511ce1b54352889d052a254c1b2805d039e0794253859502f20ae416f86f2894f1b54318889d131a26bc78e8951094e139448280251575017636a84551d7a129c2ca805c894f1b54318889d1e3a) (ReplayFast.packedGroup 6 0x37fc35583bd050a3422187c6d50aea1bcc326811d112607a42e183790daa1aac64083bd00aa010c11382671846196c330817f003d00364498abb018a1a3c6cd400b817202a4008800b081e106c20b811b0daa0de45ad83d7001a061475180f3057a044c488825b073900361bc86d507ae2d6c00680f3057a24445f48d1c857b1aac6408055008608a4611400d86f2262c15e83a2801707cc006800a809b07a459c83430eae39b2006c1e9061d002e00881f3015202e476885770afe160c2ba85b90d9a002c00687c70f921f2c52c89f90eae224c11d86fd019219bc608400d8d9a07a436d8cd508aa370c1998345001a0f6c56d8dff009a11ac26088710e5e1ecc0a3899b00b609bc15a8043049e347a235c8dd0212044423543db8d9a0f0c004887b11ea234447888fb120206641b68cb1024a0484084811109820f6c40a88710eca09243dd816b1e4500362c38caa80171b340f4898b094e17043e387cb0f6a29643ab889304761bf40648c2d041a19bc005800d12920db463145c183d211541a28c4911e916e62ba811b0daa1bcc326858303d217042dc84550f8e1f2c52c8757185a05042bb857f190a224c0f485c39292049c2df45b982360de42c185b9068a16162e18adb1ab216141ce45c391a223c43188109022220522e0c3790d56262c64085870086348c2e0834508aa1f2c3ab8141023a0ef41138e068b8323444788109100d16e625385830aea046c36a83790de60e8c1a288d111e218c4180825b1c6a20522d5c3490a562d5c22a458f88da00ac1a28d4508fa01ba2c3c4a715b632046ab85858086347a253cadb074a0e7c12a824f06fa2042027cd4d11ed0136026804b009e29c215ec9110b72235a062cd43157502e606284170836103c05482bd0b0625643b388ed06ee02e215ec2bd03e6031420b841b081e02a44ac876706ee2d6c2c2890b0676129a05cc6d5017116161bb8ea301e63c82253c6d516b605840f484a709d30fec22b87930315129e05c88ec87bf1bc436a8c20857b031420b841b081e02a44ac8767124e2f7436a8b5b1f1215b479585a10e1e3a9a062c0c505790d766b487fe818b07cc3878999114e0d74493834103d211543e387c90f961f3c52c87970eae20940f687f910f215d437883690dea1afc3b3864d09820f8c062435d98b23bc479540c585da03140a340a986ba000400880a90537103c20d8417053624aa054c001127607cc05488f306ba07a4253857507be20a44fd84550682243c262c4c512790f7e000893b03e602a4479835d094e15d42748935127a23cc316893b03d21314487834108aa1f1c405893f0d520f7c77d44e9800224ec0f981e91c8d13161298586894f07a46f9882913f611541a0890f127e20d449e440b83d2335422a8dc30682102a217c4550692216a054c001127602a476288d486bf00041af893a81530d740f98001127602a42ba842f081e106c20b892b02361b54727837f07b205e4647893c885f15d41498ec31b661f443e3880b127e31b4354840987be3bec49e43df892638ca054c011000224ec0f9835d06be103c20d84171256046c355837f0daa358c1ec80a907ae05e449f837f0a7603e46dd8dc71eb60b6a1afc2931d8607a46d987cf104a29321aec00112810c6e3748c0484fb1b5408d41f38022231c00088b5005e0c6c13e8583115e0d740f988b086bb0d7467d41f38022000445a88c7005e0c6c13e8583115e07cc62d83a9119107ce0088001116a231c017831b03e6232218dc40f083622dc355837714ae0ee41cf839d01e2089c021883e84fb000400888c7116a09f418d88b10fa60d7656d8c5a863709f40178011119200444638001116a0c6c1498c811196186c25f85e5092617f423d887f0a890c6e00888c7049a316c3e9427d802209f44644295991a22ba13ec001002222d413e8aa1116109f6000802f0022231c45a81f383e60e8c351869b06f20df41bd811b107e232c4d8861b0cc617f445987f50f9a121c78d88c083e709841268a7b107d00be00888cc800300044be802f03e626146f7864d130608c4262897e83e707cc47c8011117625f44c285810ab221a440f89830d82343c501888f12e625e432786531a26385438684c112fe1f5c67f8cc91d8d07ce008897d130a16042ac881f0d82280c1f68ab5052a1564434827d03e50a562d981af1c0109f618d82fe83e722ec2ac87551672223c4bc842f02b72d245c4402f83e600bc0088001052a056c27488f912fe2574212827d128d056e4be88bb02b60aa66a988da82b71b542078d63055223e40ad897e8553224411c835f12fe24541ef863106b909f635586291302179403d827c83e70004008897d03e6260c2c188db0aea00bc207858511f20aa44ae8367084a0e4c4a384a70f390aa636d88bb12fa0aa472785ab13021aa420486d506fe02a41eb8be70b1d16ae36a839317120d8c4a383d717ce1aac054858f9ca20b6a2c2c00112fe0004008897d03e6160c46d85770afe15d401788bb111e25cc2c2895d0d9a0d9c21483930f3a1e9452c8b1f1672351417f4585993e25f4207801111761b54727866112f605e41ec836306fe0e4c204cb49128d07ce000802f002207cc47c840f0b0a1b5429f88090f4e0e4c5c48363128e0f6476982851301056e31486db0daa358c154882f02b609641ef84090de5)) (q (ReplayFast.packedGroup 6 0x24dc4988883001a250c003823105360134479804f01461f1c3e587cf14b21d5c41281ed0ff229342ba80a9028e00a424c84c10b7e1b242d987131b161ccc03740a98c9a1bcc49e869d14b9013e0178449000200440068943116a01344798007053624dc4988883121e02a408d86cd0172013c16840a9805e1124000890f002222d40068943053601344798ec5126e220c1e180a9017315d426240a983d2013c43c85ab081501360178449000200344a18011116a0a6c1498ec30fa236cc49f8c6d0f8e0d7c354880b0aea1022017c00704620e9401780a9009a242c4768adb043d028e0f48cd505c61152017c02f03d2084c2c180a306662202051c02f0426160c02784490022001c00680a9009a02e4076818513aa229c118899913761d9c48589270daa0e2c7c480a30a0a31342ae82948147355c506830b060a044c28380a3059a03cc059844516b5013610980a9005e229c02682d90aee15fc1878c5d0f8e29644cc87670d9a1302187c213015200bc224800d13aa0b642ba849085b321e462e402f815200ba14ac53f14c60a52168c1e90b5621e46e187250e66115463985ad052a2074414881f14b21cbc4fc86fd028e163c2a2429583d216ac43c8dc316aa1fe421788710e5e3b7c0a3419d833a165416c8eb305a20c22054c0a9052a0c3c08d80b9000e08c41ce837d190a3a62062c0c511dd0a56054811b0426001c118844900220e741d2837b18b60a52187cb37000d02a605480068427001c20b876701530de4635400d889200040068941001a112400085810d82004445a81e901523a5a0ffc041091902a62248001001a004445a8417125a106c495837f081e1aac1dd811d0b0202a205fc21f11d902de49380b711d902a65a285590ea900be224802e801b07fc2248011017d001e224800b0426004446780a90002001c006837906ee290c147895a801b11240058213002202a40008007119e003408d80b9082e23bc1b8892907c60f6c66a400d8892002c109800d121a02a400080071ab224a46e088ef01da084c224800b000202a40038011119e103c20d834312b500362248011001602a400080070426233c006811b017223bc1ae8929061e0dc21aec11b06ba1fd41edc7c714b23e1a1b8c39d193a0e7a187ca7d06f632b4420400d8892002c0548001000e084c00888cf06ba07a44df899d11560de41b885830aee15fc477830f14fa0e741cf8043108201347648929067636cc235800d023a256c3558eec86e33534224800b042600446f988ce86bb103c20b841b12e2256c1bc83438d560eec1dc811d061e2004477430f86f2328c1ce42bb87fa0ffc79b85851a75084e224821303ff0aec0ff42bd881e270440d86ab1c450aee2c08d4c851f16bc4338bfb1482130a006c7c70f9600343ab8d4a801b29645048abb001a1a3c1b8836f0dfa1c6c33842138152000400580070022233c05fc0bf06c107ce4c58c81044e316a05fc3ff115e0ff469d8f37017e22ca003c1f3002222d420b811b083624ac1bf86ab081e0eec08e8213000e2072109c94303ff16bc70141f3928616043608011116a07a474b40b78c62087a054c0110002002c4a080a9016e07cc17081fe83e7105c4938d590ecd03160888840817f18c462d40b7817e02dc46640bf919a07a44ea86c10b02285450c83e7124e1d9c4768631043e2bbc4e640a98022000400589410152233405f890b03d20cec4ea858107fa29a43f740bf921602fc4ea83ff1bc61f2452540bf924e106c4ac8377082e1d9c4768631043e2d744e640a98022002c05488cc816f275436083fd142902a648581e9114e0d144cc89d51b661b042c087c70f9231cc2d58a59142216b467684c0801700440f980a900160d0c05f818504260a3c0628037068202dc4a983fb05762e4c4b442bb86f20e7412b89c2806f02dc4a98185124235644f4824f094e25a41b1837d022600dc16287c714120eb413789c50c460aea05bc185016e2712147c40f0836105c4a9811b06ee1b545ad83db07ad0316062895303b63af4094846a818b24140ed80c507f60cec22687cb0eae2cf44d2818505c20ddc35586db131632040218113003a03c407b826714ae0ef4313832b051e32642f28a550d4e1ba400440c586ee32dc1ce40bf8686002c05488e7018a384405f40c5881e106c20b895302360ddc4c586d51ac60af41eb40bf801602a41a181f300220c3c27489050676254c05f81e503a61b6c4e280c504e619cc1ae88710f661e3c1d9813f05390d7637e87010d1e0d7426340c5913626bc39f89c312a6241444d898d135e12fc24981290b0e152c03188130f660312293c59d0a4d161e094854b1906050a05fc98d135e11543e387cb141229643ab8df700ce018c55d85870d1e02fa2c3c7c714b2282444d898d135e2aec06284c30b6e1cfa274c8e70d560ddc4c58c8114fa3a94677446b9ce61152187c30f12410d0e00589c6861f2b4c39b40b98b06105c43c8b50801702e40f981e90152002c187840f0836105c08d8b5b02c20d0c2c1834109d10f6e4c580f305790d0e1bc86d507ae2d6c75180f3057a3474114839c861f0c3c076c58310f203b2187c1e9061e046c1f18b32861f321475182e103d20d0422a87cb0f9e1d5c4128147093207a43e58757028204743e788250ff207b461687c714b20de443c830f15b6) (ReplayFast.packedGroup 6 0xdc446581591396112c49283fd0caa12da225c25d074a0ea46844371868a1b041b88aab096e272c3e486551422249414d825d1d1623aa1b8c3ff1a762c5c4754035806a242219aca030b12355423f844c85fb107c2258bfd0e96050201ac0350d560e9c0038449114626dc4ca89d30d820d140ac8371127e3c244e58dd31352185c036879b140608f411a8589089a1f243c38335161633d417e444d94221b0c1e943719902262c684824d1395006e0ed801a867738b44c5415987fe292c509829a806b242401a89d280b70d1419a84e108ae107c0f7403586e211243558055000e16f436088cb114626dc4ca893f0aa2110c78486bb11d61854101833b02b2057c098805b089a249401a811b06ce334c7b48c750f8e1b8467686c3046a28bc2bd87f2806b080c318885310561b6436b8035002e12462cc81a6889b0d1416882391d06218a19dc6ab0216041441583810676249431884cd02350cee19d81a90472103c1cb83b9168e1e8a221c6c10292218c14d43719316001c22183711395110e003849b0886232c086810f020e0ea4413851f1081110e3558ec10aa2232a217c6cd0be21f1c3e687b514b21fac4b386ff0d1a059c0da85290a423512148c2911bcd102e2a88dfd1bf510262a88ae887433d1447642e386ee0e84356828500aa0ee41de8e3102620b8c426832f01820a544d58cf10c4a053a1d0c9d113521544588435d86e21ab402a83db135610241ed86ad06ee0d741d0828b1a4e02ea204c3db020e02ec64043db8aa236fa1b8c9d11a5226a21afc6d514aa0c642b883dc86bb153c0fd815902be04cc02942e38d3a17b473c8c2283db126c00381ed092e0b8c73283438d5615446fd42e388920ddc17189d10d5a0a141de813119e2262c5548f571ef90b8e2a88a2683db126c1bb8007089207b41a1835d13a21ab41af8ea3074202ec0988af705c60eea1afc5e50d5a0ddc0838f7d01760a24554875886bb1aac2a88ee31b7e274a1a1c1ed000e273435585511dc6273a171cf7f0516110a0f6c2e306862744356890b114e2664360849b06ee11241ae8f37074202ec0988af707763dfc1458443162e07b44764343800e15446df8909000e15446df899511461b041a18d191e6e093413081ed105623ac098820302b10d0e086834311d50b8e17189cc86bb04341a188ec85c7001c24d8551161e18bc360835d1e6e3abc77c889f132223a40f6c6c10b1a0a6c42b886310ba29644fd818917621bf4171866f0ce607b21aec10d11d20d0e1ff8e08863b2aa456380ba861f2b4c7c042e383be146a16cc24f1d150b461fe8b9885370ffc5184299850a188c3558ae90c92184479a8a9b1c4e29b214ac62315d2192442842418af61b8210dc8cf0e0629ac464421394aa2aa475180f7008611da0f6cee70d9d07a67bd88d480e301c4060828b127d035e4ea8f7d0daa08a41eb40a999e2242a005c00b023500de12b8a94805f1ab45b6400d86f21aac52b898b077203c402181f30225002e5638379073e04341ce80430d560ee41138e09104d001e003802f120a1124000893b002200dc00680a91392002c11889c7118e0b847088c81074a2aa41ce8c871832254c08d837d022611444e287c70c4628244de8de881530034003802f120a1124000893b0022231c7088240806f001c4e384490002001c49d802f120a24841278011118e2b6c6ac8c810e6e290c01b40a383ca1cfa017c007138e001c01780a313861124000893b046232044a9800d052602a44e489c50d5226c430d85e50cb6198478e80d702361b343fa87c7033b282452c899b19661bf206bc6d306f2295410c85710c162d6c1ee832b137102a619d800707fa12dc32689b11389028e0038449000224ec0178231074a001c2248001127600bc1188aa9000e028c4e489210892000449d802f046232044a9800d0022231c149811b06da02a40c28cef1d7a067460281cf185d02a614988e71d7a0f945c940a3800e24842248001127600bc1188c8112a6003400888c7113622744d786c10482061468d80a919de008c5d3809d02360f9c05187ef0dbe15d43268edb034e0c24185831d155d02a62248011000e231c0068241030a1b044908001127600bc1188c8112a6263444d89af0c62046c1f380a8805f1124003800d00162724360802f02360f9c06b85cb0a3903b61b680b881af001c224800b139200bc08d83e70022231c0068241030a1b04000893b131a226c4d780d719de262c4a980a986da02a4051c85701462824138899a81af001c490844900162724017811b07ce0044463800d0482061436080011276263444d89af04360924640895306da028c054c7ef0dbe16242bd80a90f8e28243da80b98c6e029a054c3e705263af422740a386da0f9c360885710c628243da8a5913f6029c60384230e4e0f2c5d886fd19ea03ac027c63b0ac6318a017c449000e003400589c90d8200bc69783fd0b95013612689da805f1124000800712760de400888c7001a002c4e48241030a2274490863119de262c1d1895304b6008c0ba8685039e04a40268575005d01360ba80d71c6a040c050869f0a722542017c46b0ab21eac3aa8299076500362248001000e24ec20b896906f2106c4a9840f138e32043558a5713160ee402180f1044e008a003c449000200bc4a084490022000401788b503d2))) (q (q (ReplayFast.packedGroup 6 0x3252006c0c5000e002c381800d00aa09f449f40558e0603fc13e8055135106c636a821a81ff1c0c07f81b1023630641f1859b13b2327c37a86d30cc2247a0d8c6d503e609c202ac70304fa06c408d805511d6166c4ec8213993e1bd436986611e3103fe331825d01fe2a5c4fb85ff0da21b4c20941b18daa07cc37786f11d4e196c2c88ba311c900364d380c50016001c006800700161c0c0d8821302360f941f188e91246166c4ec80ff1cd61b4c79d42138daa07cc37886ef1d4e23a42c883fb1e76197c49141b1868a001c3818ba3155623a43e3859b06d22824614811a81ff165c33386f480ab34b458c82c4801b01b4756813d0e0624f44aa89cb068a1aac64c8377001a3c5c3e5805508aa076c19d405588921aac02a8377081e105c1dc811b0c06084a062c00700161c0c07f81b104fa0a9c062800702561c0c4ab841b06ca368c6128871124a2afc08d86cd001e1bf2153c0070e06232c13ec2bd150506c60d8812b87c209f409541b191921c0c062834512aa1f7c555412b8e060fdc1fa8f0081ff001c00580ff03620e3446582a7025626a2153c70316761a544ec8a9704e31bbc3788ea70cb6164447283fb123d04ae4ab841b000e154438183451556228c4db8995127e1ae43e3869b0d2a28243da8a590d7a36f4475821b02361b341b6899b014e0f2c37f82710256158c1538c7f12490a9e3e38a590d9a1bf433787c90c2e10bc019865713e9086e5ea8aa88363001c0058703119206c43548b3a83e7166c1b441b18c5e181a07fc00700161c0c36d80c50436232a076c41b18a503163558b3a80e31c7c504877f16f20ecc1b7827680c306c40f7403599b63362005c007006a002c20c89ce803323bc08480c4801b1d5c3c48c88801700d4003800b0832241a005c6c1006a0d14005850d0a2611c41b8887110d221b430a87a714221fac4d982d10d12179448e864d0bf208c412e893707f20e5a005c00b0d8200d4003800d07f200642598b0b0cde1f244f58a1100c20e441cb8ced13ae15ec1b582310c9a26c44c8889f1d99006620c83f91322227c17b400d801600d40038071001a0ff41f3811b08320062031c86310ba217c3c781890fd60a94025868c803324f43608159000e0de447489230c6238b45d3825b0032206a006c6c102b20d1422787c70f921f2c50487b514b228443c486fd05a233b436189d70dc219b433d864d0af600344c8893d12462d4c07f895501da23a44c8889f0c6238b45d3823104b60a7c153881b04e2018c074871a81ff32044c5825b0492381a038c00b0d82056401a8007081e105c20d811b03e60ff4038892b11ae24441bc8d650c6203fc12d8831021212644cf80a11c6907ce20d86a900e22554495861b03e6193432a8ce5136107ce20d80070b7a25542f28887083e10741a286c10dbe215c431885d10be27ec0c487eb19ea1c8c0f987fd0c2e1132038c007082e046c3608159083201c2226cd370df21a24278852c88331aa46df8dd3057b192465f41f38d821b7c42e818910c61e3c5308b7f0cda012c5c0860a80e30dfc20786a9127a23a41dc839f0512044415e404b809613b425f400b806a001c00588c307b626ca005c035001601c445841e98d82215c4318a5913f61bf45d8844f08a219cc0d8834903dd01c600383db120d002e01a8007001607cc03883f907ce0ffc0f4811a87a305d424c81a080e30d143608007089e1f1c3e487cb14121ed452c89eb14221e2437e8bb105a20a6c67689d70dc21b0c33686730c9a19ec2ba857b001a23a44918071173e046c1e889fd12a90f46354844900aa001c10184190186017c1e886d90dae068c0508f3a8833264444f86ce80e31064038400d8d520032038c95500e22644076441987b6258449e41f383e60fe41fe83e707fe22d445988af02360de43188c5b174e096c00c883e83e70d1436086a9089e1f1c3e487cb14b228443c486fd13ae19b4326867b1192003630d85e5198226c2005c035000e002c43983db113d002e20b811b083600d4003800b07f20ffc00688b712562c5c46b400d882e046c207800d03d30f6c038c93d162e23a2006c37f116a00341ce400b883600d4003800b116e106c1ed8954801700d40038071001504d623d854280e3105c08d837f083e107420783450d5216f4224805507760ee41458289026a0f6c09980c101862644221807103de16243298d40826b103c20b811b06fe0ee4137841f083a0d1436085bd117a110c09a85890ca633b46a08a1103d207ba09ac44900aa22f4207841702360dfc1dc826f07760d142de80710186030409a883f03e607a60f486171192374c46041f3804a22f422641e98f921e1c7a1845680e3110c360805b0f92284437086c30af637d2005c41702360dfc20786c1006a1aa4003844900aa0eec1dc828b0512002c45a8551026604c40fd882d00e2057c08581e880171aa408d837f077207cc0058e09115d00c6018894a87a71b04676841b1556106422886e10d860d240e98dd881eb0fe422b8ad70f9208f41e94019803203d217bc345083a107c17b44bf80ce01b43fd437188e2297c27740f582ea126471a81a10142025c07a86d906e112662c9859906e3254436b801e81db03b408d40ff91ae346c68e8ba6806b274c484803506e211244ab893f08360d9478480ff16150dc6360834512ae) (ReplayFast.packedGroup 6 0x89422b879d0e9a077c02780d7025e000c1b58bab09e228bc2be8a6f1a8a18d443a86170d0d035e00588a713760d1420b876708362564031894107ee115c0ef89990292002c453841f083a21144098809068a152c2a485410df2304c30b849d0d15018e1bf840f0db6262c06b839c801b002c00689d4809f13c43de401b83b60502006c01b07f2002c4cc88a71376003407f829512b10036027800b1376229c00d83f90d82003400385bd01fe25641b287a103d2169c4e6806313a103fe005804f01fe249c454800d139a094c4e882850d5a187c03d8e3115da053c1a580c0818f27344e8866d0bd1013e027800c80c7187c2f28f24809f105c3b3800b083625641bf840f01e9006e031812b003603fc00682930016266445389bb1282249c12780c70ece0f9c640895906da1e040e981e502b228243da804f1336088439341598f8e215c1e9404f86da1b0450487b514b2029c1e5872717621bf40648121009d031e09580ff0016249c4a080630036031c00641538c6222a46b283d71ac60b34169883303ee054c626412b825600320a9c09d092104ae20d8417081e002c4a0876712b20de407ac02f13a1031e05b89ec80c7003400580070b7a018c06380f481ff0ff41a08ae705a103d645389bb119a03d43b383e703d207ac168892681eb23b458b8940818f1b04149800b07fe163414d8a1910ae218c0ef81d1141229644fd84710dfa113c339834113a2229c4a088cd124e1c7c3bf80b912b2031c3b3899b06da09dc1118846818f093c5dc8f7d074902e6003844903da0b8a031c00d0836002c4a088cd12b232045638cf0801b002c00689d480971b24365871c801b0034005804b12160fe4360800b09c212cc3e485130cde27ac50887ef19da15ec4cc88a70e862d4a025c00b1216002c02583f91332229c4dd82f680970d1420f841d0836105c20783f90d82002c00385bd1332229c4dd88cd0ece256422188ed13a2012c0f780c70186018c493823915e9018e10188a900be0a1c5ee86d9189a16640508f47034d012e1a283f90d82115c3e48a110d8633b407a400d80162754005890b017203b43608159068a002c00385bd128223b4025800d0f922844168892704ba0e941d4821e801b34bc22783e70019012e4e885e512821b040ac88ed1376229c1a2840f082e106c20e841f0ece00344ac837907fa0b4432a86ad1aca215c431885f13f61fac67a87c10e461dfc3fe804b0c2a018c2758c4d0dae2f9c6b180bb0bf1018e30b86150a5a1a2437c8d36809721740c488630f1e195469580630096336c13c40b98016242c1a280ed0016250446689d101fe02e41fe83e707fe003205cc00b128226ec4cc86c1089e1f1c3e48a090f6a284414d82d119da275c3f788ed001a3e8c2bd810d19ce02e44ac40ff881e105c20d876712b20de435683bb077204c414480bb1f4903b600589cc80ab069c04e8832801b25044938767016e2bba005c00b001a18a400380550e06181c67f80ff01da04ac0f9849b04fa0dba076c2a70e060af4076893e81ff1c0c16288cb01db126c13e405580160034314800701fe04f402a80ed13a60a644ad8153161a3c4c23d841b000e16f40b5833b04e1054e0768007001603fc09e89d30532256c20d8c5300a903b607f8055001a002c1fc815301da0fe431489570bca38f42d388630f4e0e5c11883b282a701541fc86c101fe04f400580070d56054c14c89a9136e228c4ca833514061f244068755107621a42c4857b0686105c72582fc8687114437e81d303ca351217ec40f077604742a5854902860bf437c84a30949015607f800b001a001c1a184090836112420c89d3127e006c12b844b1c2624946f5865500a90d0e09e86ab0532274c49f8b7b0d82095c71b40ff801a001c07f841913a503fe003800b001a0d0c07f836508361b043d0841907f218a42de89b71146232c0f4855105a2169c6fd89250c9a1e7a07fc0ff08160f7a1a1c343081310644ab434386860f7e20c88ca876717e42fe864d08f62b342d342a78e060a9c65d43718cca197449c433b9aaa21a2006c9cb000e00343818c27001507ce003800b06760b14095870303e6153426c836f81da255a19dc7030aa209ec57489a8858b1c0c465872d11810af63818c27054e26a215dc1db08d50a9e3168ab683e703b44a6416b86ca106c0f98d60818b05ac3af8774801b03140058007139e227c4c889b3127a0fe4006813d13960a644aa829593fa27cc3e5885d07a509c61b280070b7a1bf437f866f02522de46ae87ab043727e42af41f386ca04a45bc8d5d0f5627e426341538a9a2c42051c1d3014503fe45a8409127d0316006800b000e031408d8417139e006c4e586a9052a2ba44aa864915d6054c71684a6818b0a4c2248d5906f2273c4918dcd05760b4432a84b710c625544fd86ab1b92115c20781db165238b41cf400d8016001c0068a2680ab274c25b8956801b1544464400b801a001c00580550e0603142a684d912110316381827d12110156483800d8016001c381800d171e002c003800d0e06153426c89ca801b001c0058703001a015413e89a880ab269c006c0c5000e002c006806d025604f438186db00aa09f407f811b06ce2e840e781db11d6166c00440ff83e62afc5d18f0d11a5015609e86db0f362e8c11c88e90b360da41ef8009039e)) (q (ReplayFast.packedGroup 6 0x306a007c00b13a1000e031800f000601543e489eb00162334476890b0092035c4a040558006003c0954003801e018c02d8003001a002c003844912b2233447682030b36018405c892713ba1f244f583f513f9003e071844900b6027c21f80630006003400580070ece233445488ed06da1b34101859b02ee1f1c50487b514b2266c37e826f0cda003c08681a7034205841e583cd07c60b044938baf1606015468d816f05f60cc406041778ece277c6698941021a069c0d08b030142015468d8177060232d4626409f80c6016c0038003001a002c0718449119a23b4101859b013e2c1c05cc5c90c6201567a38054813f166c10186d506f22d3408680b907ae1bcc66183a302a6027c1148da681c7016c005895881731b541bc810d0de6069c1d181a1007e0c040b880e30a11018e031805b0006002c4ac8767114e26644dd836d0d9a0f9405c81ab0f8e1f2450487b514b21da44cd80a707920f2c06486fd044203ac31d816704ee1df43bf8a8b0e2a1f5c7c982c9011a2a7a0d5c0b900c604ae005805b12b2277c170812a8173002c02d895900c61d9c366800307ca0d1422787c714b21bf4007836d0f6a0f2c0b083c90c760b0450480a701d6266c14388cd089210fc00680b9000d003e005800f128102e64e88185139a179405c892704ba198c2ff8309060a036442a40b98d9a1f1c52c86fd0cda1bfc2d487b7023a09bc3e489f9052626ec4cc88a9114e0b841ac833103f6073406080c313fe1b3c0b484810a89018e03187c913d6016c005895901720fdc4fe40b9801623344a080b907f6249c0058f74826b2964504867304e630aa05cc00b1282233409a89270016001c0068185017104d600180630f8e2824005805b12b200344a0806103d20d143e487970ed206ac09a81d1036616dc09681ba8367296450481b50366130c1d741ab86f2077c04586d5031a061c2ba81610de60f743268c60826b1f1c52c88a7133205a417089d112b21f244fc81ab0c2a273409a81eb8bca2b0c2fe8af302fe02ea0d5c7cb0f1208cc0d541e9868a19cc1398a87075906ae4cc88a70f8e296444987c90f2e0f0c058879503d21f1c52c81ab065107a62678657011e0b2c17541ab8f8e29642da820c82d315f42c5820c80c7000c03183f713ba1384095c00d0016249c48580ff93a203d606889cc80c7018c1fd8185000e003400588cd1282249c05cc9cd06f21b545ae8b2d020e3df42c882cf0631018e001800b089e0d14030c90b11be233202dc06300b603d403087c913d602e406bcb9f0ecd02e600588ed1d5e2502030c0f5017201841f0876681a3187c06b4061800602e407a805b000e16f4005844f06920ce42288767114e26ec03040b981ea018c02d800b017203444a040b98172016c03180030016113c1a081eb124d03d603180b900b6000c006800b000e1b5436d88ed1d5e166c4a080f5124e0fd4063406183de018436683670dfe2fdc20a40d19d5e04ac60c40b981fe016c03180070b7a000c00587671216229c4cc89bb11da1b34757894107c2334c0d583670f8e1f2411a823d0f6a29644f583cb0dfe0a040da8c0880b7018c001800b00b603440b487c913d61d9c05c8b9f128105a6031805b02d2000c227834101a2002c3b389270d9a355c4a08367072227443ce86ad050a296437e866d14a627320b4c18507ca30640f4837702d1034602d800300161d9c48583e5068a113c3e489eb173e000c0318007001611244a081ed06ba2732030c451089e034403042998bd60a62153c6ad1ea9019612c806484d71ab413542178d5a085a0f4c44903d10836449820c853719bc33e429989ce12e2025c6c1009500c62368030852b1ab4729428788562e4213ec4051ef509e61fa8b4e84d7187c135427184b238e2112c6ad077d085e1c08f1683e71a6c71340d38bca034a028c051182507a60c2821680f71a6c03d41e58c3e3c4a0c0c38109f905ae1058d3882b31b54772414f89363aea0a4c7091d0904be1bb8ce881ff016c00680030016001c07f806282573abc4c58ac71ec903fe36a86db121623b42cd8eaf128203d40d4892681eb22a4764805f1e8e2eba06bc5e515e1016e1bf800b00c6035c001806300b6002c2458941018e249c4e88afd11520dfc14286ad1dda22640988bf8818f27741a087c913d60e440638a8680b70dfc005805b01af0fdc1fd8927061e250202dc00d0016016c1bf86d51216249c1a2844f0f9227ac4fc830f12820e5c11889cd165a198c4e885750bca33442a1405b830a002c06b898b021e016c21d8ac715520b841bf88a91efa278c115886506bd035e005890b03522502031c00b1199016e1bf86d516b6262c1eb8ac71e2a2aa4087822909c6060405e8133140e278a001c41b082e103c006800b0ece25641bf800301ea242a018c39700620e42016c7a70ee20e5c1c88187005a252a001c00b119a105c3b3841b12b2018c4a0837f0daa26ec45389991152103c00385bd000623b42cd83d9040605d40b8817907ae027c06080c30f82035c02d87c913d61d0a06bc3f51e5e249c5f48f46813f0b5416b8f471066027c62640038016233420b876708362564031894107ee1b5400187c913d615641cb85750472013e4e68b2d124d000e00588a71376233420b876708362564031894113320524422880907ee0d1420f841d078e) (q (ReplayFast.packedGroup 6 0x9060018980846b07a40d142338db21b5c78c41878b1a341c370896d080a3dcc49f401584b20054384862919fe32440c38afa845b195436084030dbe218c3d38cbc824f179459a40b182520d943ff880914121e9c3978eb907620e4c0a18141024e0c5c06580b10f060852114c3671949088611c833f072a2a44176421f88d2118410584d482cb1b341e5872702c60594622421b9792303a10cc265044e213210ac297111101ae0358347054908363668cf6840f08e414f41458b1a2a8a034c06903ce05120e0c1c11e0d07ee2d78bfb1bc6203206bc01103f625fc06b83db1301035e06b897c84070d1c19b8a6e81af035c1b041fb930a15447068ee281af035c56381fb12ba0fcc46d8e8b04b63dba06bc9150db6101c06b8b1711b507fe354822c83f70de41cf8f95073907de36b86a6836b10a41e581b50dfd07be26a8be683db0cac15a41eb85a6246418341e98aae0b3474e41df8c522f4a000c7030001076e3138b4a83a700742f68e2a83a3109c1e483150df907362018aa48377137468541b98d56322a096c5490a8e04b402841b38b1a1b040948bc10ffe20240c4880b14b21cbc42e8549199e33b436e85b70b6a34020d7c3650f4106ae37d870106221ef20d4c365023e314c51d8bab035e032c2c681f08317000c49387051229061e01d829083030984126847681af035c4c2891507e225720bbc431000626120b7c5210a5208320b6ca21170d05a62ca893882a70d941b3894481731b1c05c4147927e314c4ab412b86ce2eaa093c1af1265047e4fe8129147103fe7a5892681f3162437240f58d8a0902071c373182d018636b806081b71b5c73b40d7861a0ff44d140cd8a0607fa063c6590bf102e61b38d95170d028e318882a812708c463e4071809a02ec229883280c319141ee405f819a235a02ec2571551013e36c86a68097242430b89a8808f20cc0c089d08063011c239402d86ce1d9a015c5510021003601d815e800f1aac43240038056002c006800700061d9c45389bb173e325436683e100ba0d9c3ce81db03a61ed452c87270796032437e86ff0ac6028c33787608057003c016400d9e66001e025802b001e0034001813d0892001c005894111da013c018892713ba0fd43e480c713d627f44ac40318b3622a436a863100620184419809d00be0d4c1a580c103ee05c40d1406191520e1c0ba8d6307ba0c9c16981f7088a068c1e881cb014215cc626405f9152094404e838b06060c2c166866703ee0ae462640318b3622a436a805f0062081c04b83530346069c02ac175079e045c0218c00809f0034003802b001623b42cd800f1282012c36a890b0352013a025c41b081e00ac0068007001623b44ac837f00aa2732018c37f1aca1b546b188a900be18c40a98bdd06a620cc7948a0c8057012c007800d005a0fdc005802b0f9227ac4fe89590062031c07f89268063003c016800307ee00ac3e489eb07220d8c3b4800b1376266445381db001a1b541e1840f0062249c1ec8161031615d459689cc8063107c1fb828103b60b7c3b187c10116061c0c6857d02d900ae007802d07ee000c0ed802b08a100b600589408057000c0ed8dc3001e002c4a083f708ae002c45389bb0006003c4a083f71332076c00686d5083625641bf840f07b205841eb82c1023e1d541a487c100060fdc0ed802d1012107c39f87390682051c2a084f1006200ac0498214809701c403087cb0eae002c001800f03b600344a0890b00960fdc6bc8d2d046227344d5866319c62742038c00b0836103c001800f03b6003436a813d12b2012c1bf802707b203e450340618006003c00589411a9e242a025c941121609e4493401b8d5a345a007c0b90016256400385bd0836000c030890b1376229c0068129001e006c476859b00961d9c0538a090f8e03d44ef404b91da1b6c1bc86d50de6086402583a3049e33c412281751ac60f741938da6809723b409489bb1332087c13f80710c4a1834249854b101a28fc4fc886b009639f437f4071892e264c306401b800604a420d81db0576006c6c6834906721d4c2db8070815302a41d240b980160ddc030890b01ae02e447640d794fa3c8205cc003001601844858d57124e0d041bb81db07f627443568b1a80c3001c030800b12b2106c0018345001a1b6c09e8129057623b42cd80b90ece301405381cf141502e60058003068a01844ac841b02520aec4768a7d013f2aa4031c0bb13990186030800b00c61d9c3668999114e001c2de8003068a003436d813d013e23b42cd8c05039e11543e387c914b21bfc37e866f0435027e00186cd068a076c5a883e508d61f1c3e487cb024e29643b489f90eae032437f86fd199e16d40b48d450a8a13cc0c64063801a1b5400786ad001622a4030800706ee000c09e809f087a10ec06080b911da166c0fb86f300c6086406b85e515e6295466182b90ade087c06d85d7051212d42ad40d785c21b5437986ad06ee035c10f81090bda0a6452a866909ba14ea06bc1a70342026402d8dbb0cd102e6001800d068a076c22a87c90f9627e43ab8d2d13562734189861d144a07aa04fc00b001a1b5400786ad06ee2d6c02d86a70bca2732031c8ed124e02dc0dc4061882e1d9c00786ad001a1b541bb840f16b6016c35385e501d9016e080871680ab1b542cd8d650a4e327c62640499eb2) (ReplayFast.packedGroup 6 0x232c08a890900da05320a5c011138a052c171414d9196003c49f89b7114602c451d853f0aea0b8a08ac8cb001e24fc00889c50e0626dc451811512ae02c429f857505960b8c4b68147884a051a08ac011138a1c0c051ccff1395005640f85d880230b540c988cb13a2028c4ab8007002a16f416886b90022260456c8431029a118a008c5bd0326232c22480108147003c49f8365022a028c2ba8baa80cb218441285d8802b028c650800f127e25b41b389d100ca028c0c988cb022a16f416881bd12ae326454285531b6218bc47585950b3a00520dec9d10326232c007893f0b7a0b444b6800313020d9c03280a3022a0e9c6d888eb040216542ce846308d2076478c83211cea3032049c6d5151a009c7a840659396274400781bd13a6028c0c988cb022a15d42de893f05a218a413d8c9119fe26a434b895700ca17641b28c1b012620a20dec3610147064c465800f127e06f478489d30146045420288eb04020fb44b68403124a0af40cf856d0c7a18c40ba882b03de2294546875d0a0a3c641698303007222520f7c8a50eba0af408a85bd060e0c2c2cf82cd007213ec07380c0837b064c46589d1022a09cc2de800f127e0b443778ea703de06f44c08f1907ee16544754273801e24fc36a81d912da16741f588ea83df003c49f85bd05a2045445286ef1d4e09cc34d800705223c6473a892507d210044b688eb043e01840f782011806065c06f81548523003c49f88a50b2a23ac20083eb124a25b416f821f15ca15aa139c5bd05a216bc08a85750d72154c4d48963103e27e44e58b650cb623ac2ca8f188327064c120829105a908ce3518989008a3d4a0dec00f127e260478483f50cbe24920cac43106fe0f5a0c9c19311d616f413941938326274c08a85950b3a076478c86ef0cb6272a0c9c115001e24fc45286db05923c2420283ed080623ac4b6892505be064c0f44115801e24fc0ca89d31a7a08cc0ca89d3022a003c49f88a51e1210141f6840311d625b449282bd046a069c0de82050eba13542304233832a274c08a800f127e08cc16b840507da100c475896d124a0af417289ca857b18c445282bc85cb18c44528e35034e20ac22e855704be39fa16bc19519410b260078d3d127d09fe5a989f50a16336c3c58bb28467375c0cac9d1032a1c14120419593a20b8c11988cb001e24fc4db8995114a228c0018981059625b41b38a1d0f3a1e943d18a59163e287c3f5884f169236c4278895711d63264172861512121bd459c864d0b5e08ec0ca423393a204542de823304fe274c16882cb12da0b5c4758b650ffe296416480071c16255a164c9d104fe274c11985bd05a2045416b88eb16ca062441085830d72154c16442d7965e0764378413b82762d9213fc233022a0d84007893f114a10141f6840311d625b44928201175e068426a81710eba117a119c5bd002106ae1288692822b04544e841959a8a06ac343418f8cde34d42bf8d44822b000c4c0811513a6084c4e5411584fe000c4c0800f022a0b5c49f88a51a7a0fb4201896d124a03cc11a8097013a028426a8233022d03ce08a818f01e605c40ca81170eba010c3c88464831f063c0f442df88d2118c1aa84d484ff09fc16f42e3801e24fc37883690dea07644b6866707d2249213fc2e305ae16f400886f10dea1a540ec8b6b0d72198413f42e385d6028c17142eb86c20b8e4e982e30c52272a171c2d70b7a326c00842df93a60d84051c00f127e0fb4201840512da249447581050216028a16bc00313021c1416ac1ad13a50b46382801084271c1410986f085971b5438286f0859317644d441e38726078c3ce42c580ee387215ec097013a028426a882b046708cc6b142bb8aae07a41668191060d003e007824085730cfc5934135885604d213cc6cd14e906ce1f88ed6830f04a453c414b8b2e164400ac1d91cae3c62007c9cb04f2061c007840f0296255c4ca88a3002a1a6c34a839b121227440d9828f13a6271438286f10dde3a9c32d85911e3100560c3800f081e052c4ab8015051e27120d8cb3d146e103200ac2791396061c09e800f081e052c4ab8015121227443848b8f0d6e26a4094806d02861d4c3aa8a0913f225945e0836d13a606c44b64049874a0e743518048802b272c1d4839b06fa20ac00a89d083b31b4c3688f18831b07640c64187830e232a13fc5530c5d061e0c389ca801f272c00788cb030f2b1c13f400f93a2272c0c381cf0296255c15c89c5001e2e3c0948461135232ec1998909009601b46c18231155230cc4b642b984f2160c0c381cf02961abc4ab42ad8d820a620c3c4631396061c13cc9cb11d609e453e8e28830f0a444e989d1001e27147cd86c1124a34340c3427f9c520ea413f429f8b061d6a14cc3f315110a5e36d831a85231c144e8428188d2118c21c8bbe84e7271444b81dd0b0614da0a5c9d10482052c00782731389052e1bb839d073e010c35586b70d72052c1408185022603c41de82ad18a90a0635586b902960ddc1cf839d11d6342453e8ea484e70ddc1cf82731a120ea44e542738e0a274c1bb839d05022b1c1398f9b12490a060c28377073a0e7c02186ab022603c462a8ee91395003e384800f1301052e3558377073a0e7c5638043029620ac56d8c5484ff0e94087882a84f30e941ce837b1a1109ce12d8249105509961e58a350dbd))))) (q (q (q (ReplayFast.packedGroup 6 0x263420783c907960b042b083070c6e025c4cb834b12a5071e11b800312fa06141a883e1078a0b6476e81c71276103c02a89690d8e0fb41b381611f522e1c121879d13e61ed442e83c917ea0f5a0b0c36707c20fb4363840f046e105404b8d330aea06840b081c504ca0f2c060864d0f720c9c4f9830504622eca20ac36707da1b1c0d3819f0aea05845f88a4e846f08dc205c93b081305144e3422f84ee08ba1ffc62b16390aae10582d082d70ddc56f816b07a60d2c1558154879f2ac404182a683b7076c1b5c2e31d520c6a11fc0590d7508de4e3823703de270a11bc9c307c2248432a8403131a226c1e7849b0d82275c5c2886310ba16243d38189072e1504118823f046e120c72a87d50e920dac38843cf938e24841e78953029a26941f086550d56125c19d81a903662414336826f067e185c6188206879f24841f0830d8caa0d942018a2313ad094617181e39d52154c18d405587c2239c1a28205086210d421986db0c62025c02a81e3033e2f341e789e70ada008c6008be5109600e4128801701ce0a343218535061a1c2a0f1c0550aea239c31883e10d820d142188953081e33bc7d4893b118e0d940f18d050c9a1b741fec73110ad08d60a686a683c70d9411881e280ab239c1a280970c6208140d3823519de3ea402a43fb8266086a1ebc3ed13e105164e1814d03de0b8c0a2829307520f5c1a18c81009212c416a43d787ae0f8436083f9196d0f5e4e183a911ce0f5c53e8c6e828b270c1f089050d8238444738257062a0d0c23d814487f3195413ac58d04ea2f021f0c3e1138d0fde071816486930d2c1a443f58482001c1c086a687bf0d9c1ef43e7868a0f62103c33f040d0f961c28f0a87c327241f083e38016311a1f0c14b13850f7e1f5839487b712146c943d7874a0e741bd8cee86af2d546bf8986863f10146e841c38d56070a070c463063e06fc07080c083f30b7c10f81f907190c661ab8aca8503007416786310631015e02b828081e7015c079409380ae024a119c05704650b7e02b82de8577015c15d423580ae08d20c0c057030107a602b81e88063015c018421f80ae087a112c05704490f4e02b8f50854f015c153426b80ae09aa1e8c0570ced0f3602b8bbe878f015c6da43c380ae38ea1dfc0570aad0ece02b8d46875f015c6bd42d180ae0b421d6c05718450dd602b83748747015c4c4438d80ae1d721c5c05708e50dce02b847886df015c271435f80ae13921aec05712310d6602b84da86a7015c546434b80ae2f121a4c05716110d1602b84d48183015c060416587de05921a1c14d03de17f217bc6b305ed08660f586b8801f086400741ff83fe003a093c127001d074e0e9800e833b0674007434189b2003a00dc01b001d00be017800e8677398c00740d181a2003a19cc7af001d034e069800e866f1a0c0074331994e003a194c38d001d0c4e189800e863732fc0074225844a003a10bc217001d01ee03d800e852b0a5400743158a2e003a0f9c1f3001d07960f2800e854f0a9c007426b84d6003a188c84d001d0c3e77c800e861b1454007430195d2003a17ecc1d001d0bde3a7800e85d72b0c00742e59b8e003a171cdbf001d0b5e69b800e85ab34c400742d19116003a164cb67001d0af6671800e856726c4007429199fa003a145cb43001d0a262fd800e850b2a74007427f9506003a13dc28b001d09de144800e84e7181400742418bda003a109c285001d07be30d800e83d71aa400741e78c3e003a0ecc61d001d06f6305800e8367183c00741a98c12003a0c9c5eb001d05362f2800e829729ac007405780ae228202cc621001d015e00788a900b2015c3548d768293375400741478c46003a091c57b0a7d045624a8f9104ed033e0f380ce81cb309c00740118c26003e4e8800f000626040a581150022271410788a508d2118c1908123018203942b385de8247083c2318469029202cc0e581c90bba16c45e482b3097a021a08ac00f002227142a889d081e7087c231835709a9003e00789d081471b1c0d9404b88062e62007c00f127e04544e9814b00962424001898101e6048c475858d0a7e20243d389fd0146255a091c04b1212000c4c0814b114a19dc4b6811513a6052c02589091196000c4c080f31396052c0078cff028e255a079c00f127e229420283ed11d619dc4b6404b829604544e98011138a003c49f88a5009610141f684031e1223ac4b6892504120af407985990b263c640f5865d139503ce0d380f30469012e00889c50482012c09180071682272a091c00f127e04544e9895713fa27cc42e82410892232c00889b7132a1b0467680f50d861f5c3bb81a88097232c4d4806d0526003c49f811513a626dc4ca88a30096048c4ab836513fa2e843ce87a50f4627cc3608a59163e1cac42e8ced01ea1ad40a186c30242080c47e8b528247003c49f88cb048201b4224811513a600444db89951146001c0a6858d0af6162436083350eaa21a459e81430d6a04740918ad912da287406487a513e6176c50f885d068e1504361847f04fd053608a89d3001e280c49f414b802227143848240822b090400889c50e0604542a68a8512ae291c48488cb001e24fc4db88a3016214fc2ba82cb05c625b463489fc822b003c49f8011138a1c0c4e5814b022a255c0038e4512da04ac2ba8212822b00444e287031352) (ReplayFast.packedGroup 6 0x83605584d6831f02ac3eb415381561cfa04cc0ab16a500ce0198099128103a610681a681330b7477a82c9015a054c0748033045e08c436a876713560d9c04c8beb11d9026614982310da61b4436a86950d421b6c7958e41031e010c11d82d10132083211dc6d50d2a1a8414b811701e23bda106c0b3040a00240d181050305063e3b38367031e249c1f4833f0612233416882011e91063e2ce8e4101420f920a9cef50066250416e82c901d208bc11886d50d7e1a5434e8153015a1d9c4cc88a712b226ac14380ab0c2e0e4c3ce87a5141229643f68a1f1336083411d884f04de19b40c784ad00210a861f58db084c7004c00e826281d303a477a4247892e0cea074c90b03ce00cc4a086d50ece08bc129892707d20d9c12c824706b20b7405682310d3a17dc28184ff090a13e4074895907920e52074c9ab0d2a0c644668ac9053e3604476820517d902b60ce80ac80670f141a48615045e0974126825704621b543b380bb1dea242c4938ac709d6233403680e912b2367c56388cd0daa1d9c212836d0d420e7c055878d163e1e143da8787114e266405f8ccf00660eda074c0ab12162b1c466806d01d2229c4cc86150d7e1a54350898b01e202fc1dd83bd07de103c1a5826f01860cfc15087850f0e1e3c3da89f90066038c1db86910aca27d4163866f0ca218fa1e2c3c5069308bc12e824d04ae0b7411886d30da21b5434e86db0bee00c400f8ac709fe121400481cf1356242c49388cd067e06c216ec6d10da608bc2fa8661003e005c0108003105e0b746478b6b01750b7611786950da61b4433080170042198c373838904c63244579422f8da61b4411782dd0cc2007c010801707160d0a184cd9907290b761a4822f00021b4c368869d0bfe17e437a862709fe104a000c705000108be36a8767081610944ac840f1dea1a743698af30bfe1214244896f07ee08bc1a44047877604c4023422f9dea13fc00189830dea26ac77a84ff12161b543b386d10d2a1a84184892707d208e411786950d42011c1dd845f0262073c64b88cc845f1b4436a86950d421b6c22e82dd001208bc1dd430986160c241c68b231c61102e77a869d0da62bcc2ff84ff08f6000c4c186d50ece1bd40ce85410f521ffa1fbc6d30d2a0fdc2048af3024d0a7e29285831a9a0a7a204c70519210fde00186d30da21a744c1897b0c522caa1a4c6d316be323c1598940845f1a8434e8131045e0e2a18cc31906910f960d281a716423bda1a4c6950d420d221f0c0bd18150f263ce8a591c150f160ec89aa877f06146758922847f042408880c900062b4c41740c980062452055c0ab137e1444289850f0d8231ea057c1eb047d02b611486f48157032426980ab015e132c26880ad19c2125c1df43c38e0a07bc35b43bf81920c6c4dd40c9819226ec0f5805916d10ede1f783f684cb1b1c13241d18d9a07420dac6cd03690c661058318875716f4385435d8b7a155219ac5bd0b410c9e2de859e864b16f429a43158b7a168a011c5dd00450846108802283fb07f401143038b26008a179c59100450bbe2e88022841f083c01142d98a62008a15bc5d3004508f62998022846f166401142298b2e008a104c59b004507a62e7802283c3154401141c78e12008a0d5c2090045067638380228333198416441458a9a008a090cb6900021ada064c00312f10216201880280d707ac35b4055884a0672011c02312d208dc001897d010a0324473806b00aa04840a282bb08bd0516177835c824302144e382b3138503264e3814512760f842c6840501921fba042c9c7028a24ec1f086c10c9a0214473858d080a2b3c064c86310ba1e9c0c483970a8608c423d834313850216001897d004625a411b808505e60d72042c02312d2021411b83e5013a000c4be818500d601541e382cd09420c0a042c02312d2000c4be8185046e01ac02a8bdb1aca3c7433289c280ab08dc22c805480d70b7c0fa83bf071a10cc2304023938e008c46389c306d6270c2a982e28047000c1f086c7004624144d7898d113604844d2806d0c2e271c0a2893b06ce0fb43d08d33066a2e8450e85890af61d543c388690d6a1e744f9814301921ed442e811d0bb60f5c1a3806b0c6e0214137840f076e254a090c40b07c20fb450e89c3138e1e743d289f30c4e287c42e83d70c9a15040f08228810b185c50e879d1412108c3d1872b0f4a2c7c3da8367081a08f4036814319b60a9409084410755008e01188e707c202144b486c7081224ec1b387a082db094c093408588160214001897d02c310c41bf802e810b0f8401188e7080a254c4e389fd13e621741f089d7062a270a011c237000625f41a88185010a25a4011846900aa117a011c2370c620efc0f48175032206ac0114085800625f40b083c3046e0f240b6800312fa08dc0b081c706a20c0c04e8097138e11a41df832b056e0ad4316808482db000c4be823702c20d4419383bf08d1058620583e107da0d9c0b087b913e60e420b0c237000625f41a8819902da116c0b0416d87c20b640b683d685b308dc001897d06a2117c11b800312fa0d443268a17038e0efc10289c304a60c1419282b7056a18ac042419987c208dc001897d06a22e1c69989f310ba0f5c32682d9078a066418583c984a6270a1e2c237000629144be42d989ea19341b383e107da1b1c11b8185135e)) (q (ReplayFast.packedGroup 6 0x35c45d40238046071c569831514fa32b403d40238046071418a82ef0431071656981ab14fa066c1d2825b00f5008e2318469071a07145698023062a29f40e5811100f70d641b7832680470dd40118ad308d20d441a6828d08c60e340e2840f05be046c1c48575038201ec53e81cb02220dcc1af84751d9607ac00841cb874a0bec0cf407b8aea1694765811b06da072c47786c700f616ea0e5c4ab038735ac08d41c192b60f6c6b983f317c1008e2318469071a072c1a882df08ce0adc0e083150046070c45b41c1871a2b4c53e8c5b03820bec1d241c388c611a41c681cb06a20b7c23382b715a6008c0e18303046e29f462d81c11e7202741af41c385be0adc233846906a2118c1c681cb0046233c08d86c706da2b4c1a6828d0aea16944578ecb07e6211c03dc5e103d6022c121402383c2057410d8023097a1af2017c07b005d05a62d78a5910160bfc6e587010d1e0fec2a3413f802a2502092c36d084a1c9a034c40f05050056001892f002a071c03440af9ea6032204ac3750191005600a88b5015e126c1b5893c80d3052c49e4015800602544798e1f012a23cc03486cd077e235409e80af0936000c4978581127a049436e8a110b02005405741258c9a19546f080c8812b01a436680af093624c44418095127a0384249831a81c316044c383570fce1fa40ea8a11104220f467686dd12c6193c14d85ad04062af204ac3bf11aa000c4a18a8f127a396400082131d4e05a2034c76700d20254495406980d223cc001892f077e2354057893111061aac56c84311cbe25d413780e1151e24f40928333067e117c0648371057504962c086c10c2e01b415287870f1a1e245088825107a33b436e829b157901a6001892f077e23541e88a8f038602bc49e85810d82000c4978525093624c4441892b067201a436e8859024a215c42e885f10c216b452c87e90fd620946898b150636073c09f8493069e12a21dfc29f015d0ed632081a880d314942c086c106721b7442c885710c6217442f88610b6616b452c872f03121fac412806916aa073c746834f88fa351437e8b310d1100ee314835103ca094c15f803b05f90ce63268655078a032204ac0af000624bc2d781fb17f6250c40582cb103a0252057c003126a02bc19c8145116a16bc49e834f125607ec0948bfb12862a3c409872f0f66307c05388d50ece0da471f8f78869f24d449e8627015e05140018c99151e385c36085810312343c29e864d08f60baa19cc9350aa602be0578934864b24ac5638325073a296c4aa43259d361a840978157021e0e9413089590e0a0c9215bc46308d220dc0e48321018103ce1a780f2856b10cc1ec42b19566083c0af4235982a04b2109c0010de107de000823481c3038423041bf837e03020c9c21315620ac20c5c007032607da064c2b7031624a40648339122103260c58929056e249c35583b501920ad466b8767076f2b6408e8da4856b0efc1bb8927056a04f406483b5073a262c02186ab031624a4469811307e603c456c8766876b062c4948361056d0e060588b9486831b0413a433983f60ad2192c6ef076e1bc20c5c923124e1b6c0c5814a856f249c06481c7056d0c460e380e4856b0ad445942d983d607ca16bc1e104310ade0a589228317062c49442b5924e094449142a78b5e0b5a045c145068101f6046808b06da01f214ace950ecd003e19d890b001e0a5415389aa852b084c55882b1052a2732158c43906960f345da42a79216126c12389cc801f242c007833a84d7198432d801e8487125c008401b86ee006a03bc0771c490906179801e844b0d8447741f38e0a1ae20b5c1c70d7104c61b089ce80fb038c0b2400f842608940078339056a01dc03e80739cce0b42007c225001e01f415881f305a1003e1098007081602d4007816b048a0954188400f881602d41358213000e0e041de813100e6090c120800f0cf2139c323820b8a760fd2039c2130702001c1de81310816082c05a82250622010c01f80730416057c1538147079e0b6419282b700ad0b661ae82d886230d7c1b9867906210e061c083830d46102c10580b50426001c1888413076a19e40aa804306bd104e205820b044a117a205c2250426001c168834b0d460c44336845f054e051c0b083cf041e080447689ab0ece1b342d785830a4a2a021ffc8b507da233a0bec17d07a90fee52c83fb092a0bfc3ed86c9031d0fee37b8a2f0c7212541fbc7dd01310d3e1a783d284b309641ff43e5829a17e2161c2c705860a1a1edc92b1d36235a1e2c253056505ee1c383e702f6030219bc5811a1e1a3c2bc416b820e04c40b5426b84d604c419b4149852e05140a441fd88c2118c0fe83cc876f3a9c33484e706690e5612e82bc8693109474b421183fa08440604055829a015216ec2df08c208441a24297828a125a117c0b307f5047e1bb80070d4d00ce1bc86d500c236b4554400b86ce0e443ce8a0908462d245bc811f147610840658296800308bc000824d001600cc24b831a801700cc16e822f0da61b4434e8627069217dc00f8030800300cc0058001072a24ba000c0330002052a1cac69507850d2601982dd0d3a0f6a019c0330677000c4c140ab81560eda058c0ab0161080e055820282cb02ac0b240918156024218cc0ab0c6d0a5e05585da81df02ac0774287815629ba11dc0ab0a31) (q (ReplayFast.packedGroup 6 0x100c47f8069083504f63ce8857027901ee0e181db062a1bc2032c1ff044a07ac0b581c90db6019415d8dd704fd019610c81c90b020dac18089a70a4a37743268655003200541148065149e0c7c3b3805f085e01ec05a841d012e0d541e382690832361203dc42f068a01ec22f881b071a042c0f64229839e080458a805f103e284418f41c983920b64112c36b057507261b589ce81f7300c1ee83d5039203ea108c5d914fe382a0fec40304720e3a0f6c09d0c79077e0008326810b0d9c3638084835706ac02f41db845210f20c0c0011d4d017e02f88ec81930d44064413d81ea03e436187430131047e0a680011902262c08f80f70301043e04a83d3086e0d3423040e186ce0c2202fc05f029623a202fc05f11de1c14087405f91d20b8c04381ef029a07ac02f8015003219543608ed5054e215a043c145052e0c6a02fc8e900be234446e887703de0b8c0a5808706860944457810f0382071c24984b10d820384470408783d6076c457810f02961b040e3823111ba21dc2c083370ab2194c40f886905360bfa02fc8e9021e0c4402f88ef03d6102202fc10f00be04f404388d91552005420182e3007618a4087805f027a021c46c8aa9002a100c1a882bf0d8212ec0ef864d1a1d07060f5814d05c6052c17b83b5056504f636d8224821f000c46d405f84ae0054314805f11de07ac090405f821e017a097c15902fe09aa087c257002a0d940e28231020f1b0404240dd86a60dfc155408787da0fc400c801480f7004c043837080d730ec4644023803220ca00ec25d078a17fa00cc01d00320374011869b0d721adc394801900461a6c0c9839906fa0ccc0878b7105fa206a011c01d0666064c1ce841f04b62324083881a803b006400e805900d500760f580dd027a006465786b88033037400c800303da00740978b7505510076382801901ba0e2400e895b0b02008c55481c10ecd008e12e8954803b1c14199802300f6064c06e83770d56320421a841f04b6007442080f115b23bdc004401d8d56206c71680f115b200720f6c07b003222dc1bb841f119104be001894680f700640c9810f025e041c20f83331035006600c807b0ece10cc554833304b62324563881a80f700640f6800300f507b60f6801903260374382833318b607f456386cd10820a6441341fd83260ccc62d80dd119e0ab445741ed8032064c06e8111021e22bc1ac82ad119d006600c81ed04b62aa43b38c4901b900761568766803303740fd80dd0006064c0848c4b003a064c06e8705189e00620f6c13d032603740898333047e1c140fd88408327104c0c940dd849203740a582ba81bb0ccc06e8193873e34841d2837d1ddd0376124808b049203740f68907134e0b5c0f581930d7107b6124814a81bb093c0fe835108d2084406e81ec83871b4421d41938666070c0c988cf18b622bc2c6853f0312217446484331a0e1d9a0e1c2e104920e2403681c30d460de41cc87670d9a30fc1ed812f008a25540e585ff054a256a0e1c1eb0492107c03681c305be1d9c61f89548387092420f829703560bbc108834d05ba1184195832f00221a7437888e9139e16340e142e184920ddc3558095077e322a124c1c704921d9c21982ba8493000c0e383e3130a09244a38b751ada236a124c3e3038e261412482e11a0e08fc46d42e1838e10941b683fd00f5092600183a504b609240e38a7b105d094e21185f88193094c064404180820322011c023019100ee01d80c880ef01dc06441bb85c206ea019c2e1006510f633f80c885bb0b7406443e185c20f820fcc1f90191055e0ab80c885030a04064426385c2098a0b6c16d019107960f280c885130a24064443b9cea0322049c093019108ce11980c886270c4c06442df85be03220efc1df019110e61708a04872b0e5406444359aae032206dc0db0191034606880c888673dcc064442f8c620322213caef0191108e75880c888430b846d6417f85c205fa1d7c3af0191107e63f80c8883b3414064441b948a03221c6c38d019110664c780c886a70d4c064441785c22ef220acbdd0191009e01380c888272c0c0644097812e032217cc2f901910bd617a80c885e30bc4064434d869a0322169c2d30191102e170866a87f7197c064409d813a0322167c2cf01910d461a880c884cf0b8413340a585c202921adc2e106b50b6e17082da87eb286c0644307860e0322050c0a10191026e04d80c887a3199406443cf8cce0322182c30501910c2e18580c8878b198c06442498492032212dc25b0191097e12f80c8849f093c064435586aa03221dfc27b04210e562f7871886eb1b4c5db41cb83960322166c2cd019103ce079821e86e71b24679437182ba03c40af436f80b21ada1acc70506b10d5e1a5846083270d5c466402f832600ba1acc00311750d5e1f188c90426396417982291e710d3e32686550bfe097612e80c8867309840ec8b1c86672b4c0644327965a0322129c62b04a634fa010c0210a9105f621a817c8083097c2ff80411cc10c561798f3a85f704a40a14149829209fa15dc00312fd0ade0948c3916f10a963268274854331243b340858caa021456e428d872a0322125c24b019100866ed880c802f008400b801f08e90a0e2008db084870ea45638f7d017702ec1d2421b892e0c6c4e741d586ce0a820e5c001152d071612980c880f7) (ReplayFast.packedGroup 6 0x37c0aa810b020a065c748835e826302b4004893d03860f3c79d86d30de201ec065856d07d62d943b3880904da1cbc4aa8c1f03f22322056cdaf0159044e00481d5127902b60898f3b001224f41148f7912d60fac1b380ad001236c449e41138da61bba076c1e302ae055402f80d916410356107834b0862035402f8157040207a45ef40098012273202cc3e702e2030201cc09503ea07b41c683568013006401c802b0012262c64082170086099a004c0ed12fe016401588c912aa04a401c8907038e00244e780190caa0cfc0f586b9028a269c03686b70c2a0a5c3608275048206ac1f08463081e0c842f88a77088e19b41378aa91d4600441158e2c80b300244e78131003100e600c8009139e195456d80591036381401c811080b3006400489cf0caa0df41cf81090073101c5c1400981da25fc38280e502ca00e400480ed12fe1c1400c81410376044c350805882831c1400c86ef0d42044a02cc6f11d4e061201cc00901da25fc382801902821a6c350837706fa0dec5b486ef1c5a206c32683a51c0a08c401c803f120e0cfc02c88c903c60554601805e80b318546cb8059134d0506076897f0e0a00641cf839d021a04247168141044e06c406c81e1032e066c79d846308d23a441f083210372111a0d8c01901da25fc1ce839f02120504483833f0e0a043446482310db61bc41b48b6b180a073c02c81b1134d0026076897f0e0a1b6c01581f3048206ac10486f106d21a845b58009055e0e720f9c0ed12fe1c1400c802b03e6039408941f381da25fc01588c90d360ddc1bc8b6903e625544b58145134e3104187414184aa091440d40cb8dde1bc475383fb01b23cea03ac0750a5e039a037c09d0216055a014c129173a1ec458f87ab13f227ac1b28dab1712050401480cb00de1cd42a084f1091d085609482b70a96161c4098b130f4e1ecc2418b8907621f5418b877b042905861b3836512e205844ad424982ea041a120c1ab08d103a607489d4847f1d9c1f4813e82fb0ecc16840bd89ce02f416d817c82270e741cf84390086044a11dc4e702f205fc1f383dd03da0b6c2f98106846f05e4136422983c21bd2112c2cb0035086604b81a28367068c17883d4833f0b3c0d3817907b9052e3238678828f202c0c340f180da340c59e40db82ea036a02dc6a700b60f6200dc97f03de006c49781eb0242052c1718dd7010d035e03c810b02bd006e00c80d70432051c640819f042e010c133882f01e2006a0cfc219028e3204021837703d6067c00c4147843207ac00c814700860e644bf819f849a0b8c0d9882f010e03dc7cd81f71309051e10c80d7033e051c56d839d03660df4089827112fd067e4bf821903de0f941a18501008a12340cf84b105c508661d28a7b1e5a0e7a0d9c111021220ba0cfc14d03de07ac0d981a905aa0cb433c8641009906160c28334822706140894119830a046202fc19f00bd068e0d1805e834b069402f42098412017a102c23700bd0806181805e83eb07d402f4097812e017a04ec09d00bd065e0cb805e8217042c02f41118222017a0cdc19b00bd07b6102805e83c7080402f4105820a017a084c10900bd0436086805e8143028402f41e18b3a017a0bcc17900bd05ce0b9805e82e305c402f41918322017a0bac17500bd023e1f7808e80ab1b3402a400b8006002a03dc19d00f501061e2804083b71ac417b4069800e01a20e0c1ef038107361258252839307ac1e141bf8db210420d3c385050106860a6833883170dfc0c540b7803202da0c6c6d1031905ae179816a831b196c3a84181838a2dda0b5c19d18c9059601589cc82b3359402f4157834e017a0a7c3a91f01008e0ab8ac70666008a098c6c10caa343a097c655039904ae11e84c881df0cfc1b383e902562bfc077822109ee1e8c3b6823a820f068402f40e987e21d9a047c2ed05ce023c16140d98b2a017a027c37f009d02be24380ae80fb2434467895b04722fec6d08b8880d30ee41dd827b037d019611c8106806f242c03280d901d21d9c366802b116201a4486870500fa04c4483803719be04bc53e85751932017c47a81dd069104c63828907006e337c72c8181048104be0008bd480fb01a4486839d0d360c3c5b4406981d21d9c01588b1003221ec47d83f10146215c43187b50ee201a41ce8c81074a0d8c1be88f5102a1094012811101c6017c2c6816500fa0632034c06904c2241a034c01901d21d9c3668069102a29f413a805e81d300640348ea31552010c06c881504ce29f4097805f0682243206cc3a9120d01a63268655121a241c00086ef0e0a019600188f8805701942a981e100d20064015836b134e273c29285af0d82160432a8858805701940f0802b00d200642a9870504a2269c29285af01ca241c0a7833f02b21d9c06c881d1072258c446868c81b316bc1c4880b14b215247058c67023a2f2c192406980d20a4c00a8065005607842a981310e0a078c4d38ead0a4a16bc0ac876701b2043c0e1895504f2075447f805f0aea0dd437a83cf1e7503661b386cd0b5e1b6c5e183e9179e017c100837508d2118c1f0840f06421bfc06088ff01b215d407441598e0a056416581f90c9a15d419f868d10861712098c0650aa60dac03281e1035a273a034c01500ca00ac0f0855303c6269c48385250b5e051c0f58121139e04c436085810452)))) (q (q (ReplayFast.packedGroup 6 0x4fc1b2849b00421d9c11f86cd084a382c438886910de1eec3a287f7024a038c71982c7092a1f842f14021809606640ec849b00ba256409f8365067626644538021121608e419f80510b5e0a0c46681e3007a15d47a78633032a089c23d853d12061ffc291852b101604d411a403d8002067c3798c4d0c9a05e40a78107011200f41d18b8907ba1e8c160876d05d1008602e8959027e0d9419d804b0b5e01444668283010603cc0a6822b033207640f185c7010215d43758225037a032c23d8155023a0082040c19f189a05fc0528241010101462d7849b12b204fc1b288a700ae02c40a38867025215fc2a08753103a10ac21680cf00a2085202ec04b12b2077c2ba805d13560844025805d1356077c2ba813b015103460a6822709fe031a054c04b0676077c1288001029a3d3c04580750152032c04a804101c102a60ef85750151017602581df0aea0344485825112b2126c0ec822708f616bc29e89030ffe14ac40581350259012e19d805d13aa256402589d506c207ec07482591199012e0fd804a816f02dc0e1405d80ba242c4ac813f06ca27542c0812703fa27542c08d330ece0eac0fc412793aa1604054c057119901764ea8581029a0a4c0f3819700ba04bc09380a903221d9c326847b0d8e0fcc371885d03123a320cbc9d5027e3a044ea86c10b0205b432686dd10ba0624746847b03c9064e23a833082cb05940eb401d84a2094c00086f3029a007427f8e2f032505ce0f3819715b6069c097837d03660e2c069416982d2125433783f6814b029406081730345063617a818c824f04bc09341ed8e7a0262089c1c506a2097c126407b82f201ec0f681f5068a044a11dc23b02f20ad212fc0cd061508461088766808f399c023401184ee092c1ca84970021097630b8d96803731244ad40038006006a12dc2391b39053e0bc81a28013053c0044259863a0022057c0af001106360c68008830306040044087810e002202ec05d0011047e08f800883830704004401d803a002202ac0550011095e12f8008838b071400440c98192002201dc03b001109561d7800884a70c4c0044251878a0022127c25d0011034606880088397072c00440ff81fe0022121c24300110936144800882db05b40044041808200220e6c1cd0011092e1258008848f0d3c00441df83be0022122c41f001107960f280088293052400441a183420022109c213001109067a6800883ef07dc00442379cb20022000c001001108ce1468008845709640044229858a00220ccc199001107260e4800883cf079c0044127824e00220a6c14d0011089e1758008809301240044225850a002210fc2330011085e15e800883b307640044207865200220f7c1ef0011034e069800883e70d0c00441d785920022063c0c7001101c60388008809b013400441d5983600220e7c1d70011070e2138008837b397400441bb875200220dccaf3001106ce13880088363361c00441a7954200220cfcc9f0011066e1458008832f0e6c00441958cb600220c8c5fd001105ee130800882ef121c0044171891200220b2c3d10011054e3308008828b17dc00441318bfe0022097c257001103be2428008802319e4008402f801200bc12340bb80122b1c05d406982ee0dfc22f81ed00d101d60fa81ed071a0d1406082cd01de0c1a01ac77d02a6019c1a38034804f1b54013808b04da0dfc218823702ea05c402c841510660e3404b81ed00ea3132056c0ad071902760ab8107014202740ba8179189a048441940278daa009a090c6d7034d044e06082cd07a9044634c81bc810b02143b3410f9aa6233a07dce81027d02a601b8adb015102fe090890c80f300ac03c80fa815302fc53d80a881f701fc03940ef83220f5204ac355071a0d340b8817b012a017a073c10902220d7a070c35f01bf0e1c06d40cb82160e8204ac09d106501ae060805301cd015e453813f02822562025c01900462332004c04b00d6273c004827d1279012e0258009127a01ac4e78e810129012e065804b139a000c4bf81ab038e015a065c095001224f45e1806b025e273a025c009127a02544aa836500d6273c201839113e62174004893d00d6012c4e74095800601ac4e780950b0225fc004893d139a34cc3b3809500d6273c06586ab076d032e04a81651192002449e806b139e227c1c08954815b05c40d94095939a02540e382ba812b02b415d896b035602544aa806b139e002449e83ed113e059400588c8815b000c4bf81ab05bd01ae15d806b0e0a2732045c385033d01ee0bc821903460d1417c83d480d701ac07289cc80d7241c004893d02ca232403d8bc301be02b432689cd011601ac4aa8c990c2a002449e8991113e0e5c3d287a3163e287c3958b39109e0ae4103826f1d9e03bc4b5406b8116059406f806a8117241c03d89cd067e05944648009127a2f0c06f808b12aa2a1435581451c8a269c070896a8117241c03d89cd067e0594004893d1786037c004893d06ca241c46483090116269a03dc0fb015a0fec1e78f3b0da6037c378807b019615b4035895504da044c4b5406b801201ac49e40fb81be002449e810f12aa0d9405683fb079e3cec369807b1b62032a06fc9cd015a1124004893d113e04c411f81bb0802089436a857503c23cec322819501f6255406f88c9028302c429f40df83c6087c231832106b6) (ReplayFast.packedGroup 6 0x1ed458f8a1f079603c40a1812301d62f0406281f0803b04fc4ea827d13aa00144d588cd027e002400780431332229c1d3801d0ece0d9c1f68a1d0f3a1e943d189f30f6a296458f8a1f0e56217407881231a6607441eb85890c9e185c0c78034803b06ac005841501fe313410280a1034602b400e809c80870cec021800901ba1d9c4ea8e95027d010e09f833b0012275474a8767086210541bf800f000a26ac466806d0b02001c0a6827d001603fc6268075014215643aa87870286047417283c104de010c0b884ff00ba0e2a021c145026218541514005867600144ea804b01f6002403c8ab3041e0574099837103b2010c35082d1016a01340bb838b02960a42021cab3001201e41078371056207640a68051023205dc021819080a3002403c82b1041e2acc0ec800701ae032c73380730522074c05a8d10809b2acc029812b0181012e002804b03b20534027833b0012399c559807905a2083c0af8371016a02cc1aa823d0232025c035404b800a275409f833b0012037414a400593aa012c09f80510d3e01343b3813f170e27cc42e87a5143e1e741f686c706ce126c4cc89d70c9e194c07a8099041a1f642a08a2f090600142f1404b93aa012c09f8051801208b4007404b827e002419d81d9029a013c733804b0ece02e409f8009001e2e1c4f9885d0f461cac3ce8a590f6a0fb41b388cd1332229c4eb81b501ea03e436181d10c9a02641018287042e1cf4033823104460a72027c17704ae0642026c009000e0534027818b01fe075c626404b88620534003805a808b0004003814d06fe10c402d400d84a20534098835d091a38bc006403183b205341288093044e085c057817d049600c404b807f020a03b201ec19903b2001c0a682510106077c11380af00660ecc0fb402383be078406c82510102072c00380130706007c24681f7039e03f408080f7077a3bdc02f827303190076185804302ea045a005c37f08620562004c01d067600240ce800102d606e4377400992b2266445389d5001600f4485804504b2008c3b380e906da109400489ab0096163430b8655067e028c1328a6116fa215c0b181670ce629640b7404b821a02ea004c00b008a068468a8008808b256401e890b119a01146218959008a1d9c212836d119a012c2da8d608097126c4ac80450ece10941b688cd13aa1b044cc8b79056e1eac3d68495142221ac3ed8ced06e6063a022c8cd007a242c00589d512b2053402289ab00961634026847b048e0d02026c06d0a8a202439782fa809700f448588cd008a26ac19d800b13aa1b0400e81ab155202dc19f86550462018c206807714561e1a022c00b13aa1b0402581d90676002c00e814d035601140778205032201dc031404580160cec022803d06f2313436b8e8700b202cc09c804d00c205d404f404d989a1b5c05b81d906f205340388217009a04240ba887d1e22040c20b8110808b0cec00589d5029a1374022805106821954123824f1c5e2e9a028c33b001601144ea86c1009709d432686550465011636c84e706f202dc0bc8421155100f60b9800b93aa1b044ac8999114e04fc1b2800b121600f43b383ed084a04f43d08d3314121ed45c3857b008900f601e813f12b2242c1b286c10676007403287a101fe06ac02b804b040a313416986d70242032c04a80510609012e04e804b01960b3c125830480af007419d813f12b2242c1b286c10f4206ac01e806501fe233402b82df0096117c1a280970832086201ec13f12b2242c1b286c11332229c2ae803d0ece0fb4212813d0f4234cc50487b5170e01162c480a713e60c645f9403d827e256448583650d820cec00e86d900ca1e8401e81ab0402053c0bc8107012e087c1f3400b8016275436089d512b204fc022865508060c8c36f404581fe05b2005c9d503ce04fc360833b029a1374273800b017a01ec3b383ed014a02a4022833a814b256421280a5027d02f609f801d04021014704407b89ce13740f389d5029a01ec054c40b018d01ee09f8959022606bc03d400b93aa256409f83650d820cec453801d017a032446687a1040202a43b383ed001502f609f89d5061a2562054c959027e0d943d0807b02d9029662988cc80af15d402b4089833a000410486f0810706740e540778212092202ec1750345014606f825480970d541a280ac808b079c0a68351038a01dc0ea403d840201ea019c5690309008611b8f4e803b012c4ac8021048605cc466890b007a26ac5cb82a10676007402281b902f200ca022c9ab0486233472785750bb2203c0c3403d809600844ac8243119a07642d78c49051e2eb43b3840f16b605e40ba81b900e100864ac813f00ba00f43b3802112160f2457f402183ce00f43b386cd12b2109402e823f004226ac09f83650096266404081b90aba16bc7058c5110e221a43dd8745024a038c16381ec807b008402e8959027e0d940258045050626ac19d80511216185c19f813f0472149400081e3007a1bcc2ba85af0bb236dc4818829093e3a0a01ec1530372036401e4081800203443794051800205340f380f300a21bcc0dc817f048207540d88229017a0f32028c6eb01a1011601089ab00ba04fc025833b12b2233414f8045121608e40ad404583ce01147a7819501a1011600086f3037205fc11d817904820e8c0698045019a0692010c05d12b2)) (q (ReplayFast.packedGroup 5 0x45410a400783e6070425886ba800b0004001801503de05340b2804f000a046c0038009119e22dc45e887311620ffc00081eb03de015409e40099d2a006a003c00103d607bc0a6818106a2071435d84bb057d001600081ef029a00141c38385071611d40034005800207ac0a6800501b606fc00f4005800207bc0a680050dae1b640e680170716001e0c082d4800b00040f5808b075900060048001023e2754360800100120ddc12283f91902262c084806280030cec0068005000e00240078011027e100419f823900022664453819d008a1d9c1b383df0f3a1e8c3da876d00261bb432681b904420cf42ae808d015610a40474013827e0024007800d047200140038011008a1d9c1ef87a5143e11ba008c0890675001e19d813f0012003c0068239000a01143b3823f06ce2f3c0068009000a0084022823f0ece003c19f813f0472000400889ab0c2e149401180d9000e041410580ca800f001409f800d0012003c11c833f004201143b3823f003a1b3400889ab0c2e149401180d90dd615d4003840f02a1001e0f1800500120114006800f0526001c0a6804708be004c1f0818300be033401f813080470d9c00086f30c9a1a3463e88448043233409f8009001e0034002833f0472000400889ab04b609743c3864d1de61562008c005001a0024022823f002100760108212802304fc004800f001a08e41cb879d0f4a287c427853f1016126c4cc857f0b5e05a42a3400d800a0034041833a801b0cec00282510012001c0ef801101ba003400e8e6700e607dc05a83550066137c04d83f4803b0024006803d0396003c149814d008211741c6835d045d00360ef80090062078c7a781e1004609540064011800a002400788cd002200f45cb89aa8023233409f8009000a077c2ba8251003a009c0168010803b077c7a785750012003c4d580230c2e14940368255039e11ec2574011829a076410b8145046211ec4a78392800b0cec4ea813f0022100c7bd813f13aa0044004800f047200142188084800b04fc4ea8005002200740048403001e08e44d58999114e001c0238025067e185c32a86c113ae1e646958a6110ae148429486730cde202c52c80910d9e2ec40db8548803b100c004800f047226ac46683970f461cac12d40118676010c00289d5027e002400e80dd0ece0fb4008800901ba1d9c3638e0880230024003814d007200d41a58437012e012c08580cb1cce0042025c20f01aa055c0f4815e806b002401c820f001e0a4c003804708be01bc1c681e9045d0076004800f000a26ac466806d027e112402189d50d820074207843106961d9c061836707da28745d0879d0f4a) (q (ReplayFast.packedGroup 4 0x3c004800103de07ac00386bb010e00640028583035a233c4d681dd0a4a2d5440f882313f2151423d81f3025e00dc19f86170335002600081ef03d6001c35d8087000a07fc2c180091aa2233a004c0011f360062003c00103de07ac35d8087002a00140158583021e10147b04005800a001c00081ef19322c3c0a68c81131606ec004817b01ce0032003c005000207ac0f7814d19321aec003800b001f3aa40d481db09be1904063400b800e0004001800503de32640e381eb195e1aea003c001000600140f78c99038e00bc00a81eb029a00ac003800b04c63a0405f800f02361b3457f82a70f39003e0008005005e07ac56c806907c204da005c00100060014003823103de32640e3801503d605340b2800b02360d9c36682a712bd002e00081ef03d61aec64c814d0862002c20a801703b5001e00081ef03d6001a002c005001e00040f581ef029a06ec0248009025e05ec0c9400f800a00040d081eb03de05341b781bb0d7600241af800d88ea076a004c37d02120e7a002c0010006002400281c701ca0522004c02b00010016002800901f6086c0004009800a0004001803b040d00160008015000a002474085af00f9002624d8009035a233a004c00100060a4c00a8e811156256c0b08867028202c45a480290a8210ac2bf8393043a) (ReplayFast.packedGroup 0 0x80030002072400081eb03de053435b86bb0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h28 h42 h43 h44 h50 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,Z796,Z1517,(R Z2593 u122 122)⟩,⟨⟨Z186,Z3902,Z186,Z186⟩,Z948,(R u42 Z1730 42),(R u56 Z2869 56)⟩,⟨⟨(R u65 Z431 65),Z3988,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1121,(R u101 Z1937 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z647 u69 69),(R Z4074 u51 51),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1276 121),(R u42 Z2341 42),Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),Z1564,Z2681⟩,⟨⟨Z293,(R Z3928 u50 50),Z293,Z293⟩,Z993,Z1824,(R u121 Z2941 121)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,(R u71 Z1163 71),(R u56 Z2023 56),Z3327⟩,⟨⟨(R Z701 u94 94),Z4103,(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R Z1338 u92 92) u122 122),(R Z2377 u106 106),Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z887 u50 50),(R Z1602 u127 127),(R u101 Z2729 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3948,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1023,Z1866,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4031 u60 60),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u56 Z1197 56),(R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58),Z3385⟩,⟨⟨(R u71 Z739 71),Z4129,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1393,Z2439,Z3602⟩⟩,⟨⟨⟨Z154,Z3878,Z154,Z154⟩,Z910,(R (R Z1654 u92 92) u94 94),Z2796⟩,⟨⟨(R u71 Z368 71),Z3968,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1076,(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z599,Z4052,Z599,Z599⟩,(R Z1234 u120 120),(R u37 Z2285 37),Z3443⟩,⟨Z773,Z1501,Z2488,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,Z800,Z1524,Z2641⟩,⟨⟨Z247,Z3906,Z247,Z247⟩,Z958,Z1757,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z472,(R Z3994 u51 51),Z472,Z472⟩,(R Z1127 u94 94),(R u101 Z1941 101),Z3309⟩,⟨⟨(R Z674 u10 10),Z4080,(R Z674 u10 10),(R Z674 u10 10)⟩,Z1288,(R u42 Z2346 42),Z3510⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),(R u63 Z1569 63),Z2688⟩,⟨⟨(R u7 Z305 7),(R Z3934 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,Z997,(R Z1840 u44 44),(R u121 Z3027 121)⟩,⟨⟨(R u43 Z503 43),Z4015,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u71 Z1171 71),(R u56 Z2030 56),Z3333⟩,⟨⟨Z705,(R Z4109 u51 51),Z705,Z705⟩,Z1355,Z2382,Z3572⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,Z895,Z1606,(R u101 Z2742 101)⟩,⟨⟨(R u7 Z338 7),(R Z3954 u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1046 u5 5),Z1870,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z574,Z4036,Z574,Z574⟩,(R u56 Z1202 56),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3408⟩,⟨⟨(R u71 Z748 71),Z4151,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1469,(R (R Z2458 u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,Z914,(R (R Z1658 u92 92) u94 94),(R Z2802 u120 120)⟩,⟨⟨Z387,(R Z3974 u50 50),Z387,Z387⟩,Z1099,(R u101 (R Z1904 u69 69) 101),Z3187⟩,⟨⟨(R Z620 u5 5),Z4058,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u57 Z1244 57),(R u101 Z2307 101),Z3452⟩,⟨Z777,Z1505,(R u121 Z2523 121),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1554,Z2645⟩,⟨⟨(R Z269 u5 5),Z3910,(R Z269 u5 5),(R Z269 u5 5)⟩,Z969,(R Z1763 u106 106),(R u57 Z2927 57)⟩,⟨⟨Z483,Z4000,Z483,Z483⟩,(R u7 Z1137 7),(R u37 (R u7 Z1973 7) 37),Z3317⟩,⟨⟨Z680,(R Z4091 u50 50),Z680,Z680⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2358,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3803,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,Z1580,(R Z2699 u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3940,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1012,Z1846,Z3084⟩,⟨⟨Z522,Z4020,Z522,Z522⟩,Z1177,Z2052,Z3341⟩,⟨⟨(R u7 Z714 7),Z4119,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1365 u28 28) u59 59),(R u43 Z2389 43),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z902,(R (R Z1629 u28 28) u64 64),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z342 7),Z3960,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,(R u37 Z1879 37),(R u121 Z3136 121)⟩,⟨⟨Z583,Z4040,Z583,Z583⟩,Z1219,Z2268,Z3430⟩,⟨⟨Z761,(R (R Z4159 u51 51) u60 60),Z761,Z761⟩,Z1489,Z2474,Z3619⟩⟩,⟨⟨⟨Z178,Z3886,Z178,Z178⟩,Z919,(R u37 (R u1 Z1678 1) 37),(R u56 Z2810 56)⟩,⟨⟨(R u65 Z415 65),Z3980,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1105,(R u37 Z1910 37),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3458⟩,⟨Z782,Z1509,Z2568,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,Z1558,(R (R (R Z2671 u50 50) u51 51) u60 60)⟩,⟨⟨Z288,Z3920,Z288,Z288⟩,Z976,(R Z1817 u107 107),(R u121 Z2937 121)⟩,⟨⟨(R Z491 u106 106),Z4004,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1999 71) 101),Z3321⟩,⟨⟨Z689,(R Z4097 u60 60),Z689,Z689⟩,Z1322,Z2370,Z3530⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,Z875,Z1585,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z327 71),Z3944,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1019,Z1854,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R Z544 u107 107),Z4024,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u56 Z1191 56),(R u121 Z2109 121),Z3373⟩,⟨⟨(R u7 Z723 7),(R Z4123 u51 51),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1389 u92 92),(R (R Z2433 u107 107) u127 127),Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z906,Z1641,(R Z2778 u50 50)⟩,⟨⟨(R u71 Z363 71),Z3964,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1067,(R u101 Z1889 101),(R u121 Z3150 121)⟩,⟨⟨(R Z595 u92 92),(R Z4047 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1230 u120 120),(R (R Z2272 u106 106) u107 107),Z3436⟩,⟨Z769,(R Z1496 u94 94),Z2484,Z3635⟩⟩,⟨⟨⟨Z182,Z3898,Z182,Z182⟩,(R Z943 u51 51),(R u101 (R u65 Z1704 65) 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u65 Z424 65),Z3984,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1112,(R u101 Z1932 101),(R u63 Z3231 63)⟩,⟨⟨Z635,Z4068,Z635,Z635⟩,(R u121 Z1268 121),Z2333,Z3488⟩,⟨Z790,Z1513,(R Z2589 u122 122),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,Z1518,Z2624⟩,⟨⟨Z187,Z3903,Z187,Z187⟩,Z950,(R Z1735 u50 50),(R u56 Z2878 56)⟩,⟨⟨Z436,Z3989,Z436,Z436⟩,(R Z1123 u94 94),(R u101 Z1938 101),Z3302⟩,⟨⟨(R Z651 u69 69),(R Z4076 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1277 121),(R u42 Z2342 42),Z3505⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3761,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z827 1),Z1565,Z2682⟩,⟨⟨(R Z295 u69 69),(R Z3929 u51 51),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z994 u28 28),Z1825,(R u121 Z2943 121)⟩,⟨⟨(R u43 Z497 43),(R Z4011 u50 50),(R u43 Z497 43),(R u43 Z497 43)⟩,(R u71 Z1165 71),(R u56 Z2025 56),Z3328⟩,⟨⟨(R Z702 u94 94),Z4104,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1339 u94 94) u122 122),(R Z2378 u106 106),Z3568⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,Z891,(R Z1603 u127 127),(R u101 Z2732 101)⟩,⟨⟨Z334,Z3949,Z334,Z334⟩,Z1025,Z1867,(R u57 Z3110 57)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4032,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1199,(R (R u42 (R (R Z2142 u10 10) u41 41) 42) u58 58),Z3386⟩,⟨⟨(R u71 Z742 71),(R Z4147 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1447,Z2444,Z3610⟩⟩,⟨⟨⟨Z155,Z3879,Z155,Z155⟩,Z911,(R (R Z1655 u92 92) u94 94),Z2797⟩,⟨⟨(R u71 Z369 71),Z3969,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1087,(R u101 Z1898 101),(R Z3183 u58 58)⟩,⟨⟨Z602,Z4053,Z602,Z602⟩,Z1235,(R u37 Z2291 37),Z3445⟩,⟨Z774,Z1502,(R (R Z2511 u50 50) u51 51),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,Z801,Z1525,Z2642⟩,⟨⟨Z261,Z3907,Z261,Z261⟩,Z961,(R Z1759 u106 106),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z477,(R Z3996 u60 60),Z477,Z477⟩,(R Z1128 u94 94),Z1957,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R Z675 u10 10),Z4084,(R Z675 u10 10),(R Z675 u10 10)⟩,Z1293,(R u42 Z2347 42),Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z847 65),(R u63 Z1571 63),Z2689⟩,⟨⟨(R u7 Z306 7),Z3935,(R u7 Z306 7),(R u7 Z306 7)⟩,Z999,(R Z1842 u44 44),(R u121 Z3029 121)⟩,⟨⟨(R u43 Z509 43),Z4017,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u71 Z1172 71),(R u56 Z2031 56),Z3335⟩,⟨⟨(R u7 Z707 7),(R Z4111 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1358,(R u43 Z2383 43),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z897,Z1614,Z2748⟩,⟨⟨(R u7 Z339 7),(R Z3955 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1049 u5 5),(R u37 Z1873 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z576,Z4037,Z576,Z576⟩,Z1209,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3424⟩,⟨⟨(R u71 Z751 71),(R (R Z4153 u50 50) u51 51),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1470,(R (R Z2460 u44 44) u64 64),Z3616⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,Z915,Z1659,(R Z2803 u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z3975 u51 51),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1100,Z1905,Z3198⟩,⟨⟨(R Z621 u5 5),(R Z4059 u50 50),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1245 57),(R u101 Z2310 101),Z3454⟩,⟨Z778,Z1506,(R u121 Z2525 121),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,Z807,Z1555,Z2646⟩,⟨⟨(R Z270 u5 5),Z3913,(R Z270 u5 5),(R Z270 u5 5)⟩,Z970,Z1765,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R Z488 u106 106),Z4001,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1974 7) 37),Z3318⟩,⟨⟨Z682,(R Z4092 u50 50),Z682,Z682⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2359,Z3522⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3809,(R Z61 u10 10),(R Z61 u10 10)⟩,Z865,Z1581,Z2700⟩,⟨⟨(R u71 Z320 71),Z3941,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1015,Z1850,Z3095⟩,⟨⟨Z525,Z4021,Z525,Z525⟩,Z1182,Z2055,Z3351⟩,⟨⟨(R u7 Z716 7),(R Z4120 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1366 u28 28) u59 59),(R u63 Z2392 63),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z903,(R Z1630 u64 64),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z343 7),Z3961,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,(R u37 Z1880 37),(R u121 Z3137 121)⟩,⟨⟨Z590,Z4043,Z590,Z590⟩,Z1220,Z2269,Z3432⟩,⟨⟨Z764,(R Z4160 u51 51),Z764,Z764⟩,Z1493,Z2478,Z3620⟩⟩,⟨⟨⟨Z179,Z3895,Z179,Z179⟩,Z922,(R u101 (R u65 Z1692 65) 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u65 Z418 65),Z3981,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1106,(R u37 Z1912 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z629,Z4065,Z629,Z629⟩,(R u57 Z1253 57),Z2325,Z3460⟩,⟨Z785,Z1510,Z2574,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,(R u63 Z1560 63),Z2675⟩,⟨⟨Z289,Z3925,Z289,Z289⟩,Z986,Z1818,(R u121 Z2938 121)⟩,⟨⟨(R Z492 u106 106),Z4005,(R Z492 u106 106),(R Z492 u106 106)⟩,(R u7 Z1149 7),(R u101 (R u71 Z2000 71) 101),Z3322⟩,⟨⟨Z691,(R Z4098 u60 60),Z691,Z691⟩,(R (R Z1335 u92 92) u94 94),Z2371,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,Z876,Z1590,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z328 71),Z3945,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1020 u92 92),Z1859,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z545 u107 107),Z4027,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1193,(R (R Z2112 u106 106) u107 107),Z3380⟩,⟨⟨Z728,(R Z4126 u60 60),Z728,Z728⟩,(R Z1390 u92 92),(R (R Z2434 u107 107) u127 127),Z3596⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,Z907,Z1642,Z2784⟩,⟨⟨(R u71 Z364 71),Z3965,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1072 u69 69),(R u101 Z1890 101),Z3158⟩,⟨⟨(R Z596 u92 92),Z4048,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1231 u120 120),(R (R Z2273 u106 106) u107 107),Z3437⟩,⟨Z770,(R Z1497 u94 94),Z2485,Z3644⟩⟩,⟨⟨⟨Z183,Z3899,Z183,Z183⟩,Z944,Z1712,(R u56 Z2860 56)⟩,⟨⟨(R u65 Z427 65),Z3985,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1114,(R u101 Z1933 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z637,Z4069,Z637,Z637⟩,(R u121 Z1270 121),(R u42 Z2335 42),Z3498⟩,⟨Z791,Z1514,Z2590,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,Z1519,Z2627⟩,⟨⟨Z189,Z3904,Z189,Z189⟩,Z952,Z1750,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z467,Z3992,Z467,Z467⟩,(R Z1124 u94 94),(R u101 Z1939 101),Z3303⟩,⟨⟨Z652,Z4077,Z652,Z652⟩,(R u121 Z1279 121),Z2344,Z3508⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,(R u1 Z830 1),(R u63 Z1566 63),Z2683⟩,⟨⟨(R Z296 u69 69),(R Z3930 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z995 u28 28),Z1828,(R u121 Z2944 121)⟩,⟨⟨Z499,(R Z4012 u51 51),Z499,Z499⟩,(R u71 Z1167 71),(R u56 Z2028 56),Z3330⟩,⟨⟨(R Z703 u94 94),Z4107,(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2380 u106 106),Z3569⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,Z892,(R Z1604 u127 127),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z335 7),Z3950,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1028,Z1868,(R u57 Z3111 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4034,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u56 Z1200 56),(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3388⟩,⟨⟨(R u71 Z745 71),(R Z4148 u51 51),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1455,(R (R Z2456 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨Z157,Z3880,Z157,Z157⟩,Z912,(R Z1656 u94 94),Z2798⟩,⟨⟨(R u71 Z370 71),Z3970,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1097,(R u101 Z1899 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z605,Z4054,Z605,Z605⟩,(R u57 Z1239 57),(R Z2299 u41 41),Z3446⟩,⟨Z775,Z1503,(R u121 Z2516 121),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,Z802,Z1526,Z2643⟩,⟨⟨Z264,Z3908,Z264,Z264⟩,Z964,(R Z1760 u106 106),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z478,Z3997,Z478,Z478⟩,Z1129,(R u37 (R u7 Z1962 7) 37),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R Z678 u10 10),Z4089,(R Z678 u10 10),(R Z678 u10 10)⟩,(R (R Z1309 u10 10) u28 28),(R u42 Z2348 42),Z3514⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z849 65),(R u63 Z1572 63),Z2693⟩,⟨⟨(R u7 Z315 7),Z3936,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1000,(R Z1843 u44 44),(R u121 Z3040 121)⟩,⟨⟨(R u43 Z512 43),Z4018,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u71 Z1174 71),Z2033,Z3337⟩,⟨⟨(R u7 Z710 7),Z4112,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1363 u28 28) u59 59),(R u63 Z2385 63),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3841,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z899,(R Z1627 u28 28),Z2753⟩,⟨⟨(R u7 Z340 7),(R Z3957 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1051,(R u37 Z1875 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z579,Z4038,Z579,Z579⟩,Z1210,Z2266,Z3425⟩,⟨⟨Z754,(R (R Z4155 u50 50) u60 60),Z754,Z754⟩,Z1473,(R (R Z2461 u44 44) u64 64),Z3617⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,Z916,(R u37 (R u1 Z1666 1) 37),Z2806⟩,⟨⟨(R u1 Z401 1),(R Z3977 u60 60),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1102,(R u37 Z1906 37),(R Z3205 u122 122)⟩,⟨⟨(R Z625 u5 5),(R Z4060 u51 51),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1248 57),(R u101 Z2311 101),Z3455⟩,⟨Z779,Z1507,(R u121 Z2529 121),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,Z808,Z1556,Z2647⟩,⟨⟨Z284,Z3914,Z284,Z284⟩,Z971,(R Z1788 u51 51),(R u121 Z2935 121)⟩,⟨⟨(R Z489 u106 106),Z4002,(R Z489 u106 106),(R Z489 u106 106)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1988 71) 101),Z3319⟩,⟨⟨Z683,(R Z4093 u51 51),Z683,Z683⟩,(R (R Z1313 u10 10) u58 58),Z2365,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,Z866,Z1582,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z321 71),Z3942,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1017 u92 92),Z1852,(R Z3099 u122 122)⟩,⟨⟨Z531,Z4022,Z531,Z531⟩,Z1187,(R Z2058 u120 120),Z3352⟩,⟨⟨(R u7 Z720 7),(R Z4121 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1379,(R u63 (R u43 Z2394 43) 63),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z904,(R (R Z1631 u28 28) u64 64),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z361 71),Z3962,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1060,(R u37 Z1885 37),(R u121 Z3138 121)⟩,⟨⟨(R Z593 u92 92),(R Z4044 u50 50),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1222,(R (R Z2270 u106 106) u107 107),Z3433⟩,⟨⟨Z765,(R Z4165 u60 60),Z765,Z765⟩,(R Z1494 u94 94),Z2481,Z3632⟩⟩,⟨⟨⟨Z180,Z3896,Z180,Z180⟩,Z938,(R u101 (R u65 Z1698 65) 101),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z421 65),Z3982,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1108,(R u37 Z1913 37),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z631,Z4066,Z631,Z631⟩,(R u57 Z1254 57),Z2329,Z3469⟩,⟨Z787,Z1511,Z2580,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),(R u63 Z1562 63),Z2676⟩,⟨⟨Z290,Z3926,Z290,Z290⟩,(R Z991 u28 28),Z1819,(R u121 Z2939 121)⟩,⟨⟨Z493,Z4006,Z493,Z493⟩,(R u71 Z1158 71),Z2011,Z3324⟩,⟨⟨Z696,Z4099,Z696,Z696⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2375,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,Z878,Z1591,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z330 71),Z3946,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1021 u92 92),Z1863,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z546,(R Z4028 u50 50),Z546,Z546⟩,Z1194,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3382⟩,⟨⟨(R u71 Z733 71),(R Z4127 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1391 u92 92),Z2435,Z3599⟩⟩,⟨⟨⟨Z152,Z3876,Z152,Z152⟩,Z908,Z1652,Z2786⟩,⟨⟨(R u71 Z365 71),Z3966,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1073 u69 69),(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z597 u92 92),Z4050,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1232 u120 120),Z2276,Z3439⟩,⟨Z771,(R Z1498 u94 94),Z2486,Z3645⟩⟩,⟨⟨⟨Z184,Z3900,Z184,Z184⟩,Z945,(R u42 Z1723 42),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z428 65),Z3986,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1115,(R u101 Z1934 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z641,Z4072,Z641,Z641⟩,(R u121 Z1271 121),(R u42 Z2336 42),Z3500⟩,⟨Z794,Z1515,(R Z2591 u122 122),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,Z799,Z1520,Z2640⟩,⟨⟨Z190,Z3905,Z190,Z190⟩,Z956,Z1754,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z469,(R Z3993 u50 50),Z469,Z469⟩,(R Z1126 u94 94),(R u101 Z1940 101),Z3306⟩,⟨⟨(R Z673 u10 10),Z4079,(R Z673 u10 10),(R Z673 u10 10)⟩,(R u121 Z1280 121),Z2345,Z3509⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z840 65),(R u63 Z1568 63),Z2687⟩,⟨⟨(R u7 Z304 7),(R Z3933 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z996 u28 28),(R Z1839 u44 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u43 Z500 43),(R Z4014 u60 60),(R u43 Z500 43),(R u43 Z500 43)⟩,(R u71 Z1169 71),Z2029,Z3331⟩,⟨⟨(R Z704 u94 94),(R Z4108 u50 50),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1341,(R Z2381 u106 106),Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,(R Z1605 u127 127),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z336 7),Z3953,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1032,Z1869,(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4035,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R u56 Z1201 56),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3390⟩,⟨⟨(R u71 Z746 71),(R Z4150 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1461,(R Z2457 u44 44),Z3614⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,Z913,(R Z1657 u92 92),Z2799⟩,⟨⟨Z386,Z3973,Z386,Z386⟩,Z1098,(R u101 Z1901 101),Z3186⟩,⟨⟨Z609,Z4055,Z609,Z609⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3449⟩,⟨Z776,Z1504,(R u121 Z2519 121),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,Z1553,Z2644⟩,⟨⟨Z267,Z3909,Z267,Z267⟩,Z966,(R Z1762 u106 106),(R u57 Z2925 57)⟩,⟨⟨Z480,Z3999,Z480,Z480⟩,(R u7 Z1135 7),(R u37 (R u7 Z1971 7) 37),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z679,Z4090,Z679,Z679⟩,(R (R Z1310 u28 28) u58 58),Z2353,Z3515⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,Z859,Z1574,(R Z2696 u120 120)⟩,⟨⟨(R u7 Z316 7),Z3939,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1009,(R Z1844 u44 44),Z3083⟩,⟨⟨Z514,Z4019,Z514,Z514⟩,(R u71 Z1175 71),Z2050,Z3339⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1364 u28 28) u59 59),(R u63 (R u43 Z2388 43) 63),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z901,(R (R Z1628 u28 28) u64 64),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z341 7),Z3958,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u37 Z1876 37),(R u57 Z3124 57)⟩,⟨⟨Z581,Z4039,Z581,Z581⟩,Z1213,Z2267,Z3427⟩,⟨⟨Z758,(R Z4156 u50 50),Z758,Z758⟩,Z1487,Z2473,Z3618⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,Z917,(R u37 (R u1 Z1672 1) 37),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R (R Z410 u10 10) u41 41),Z3978,(R (R Z410 u10 10) u41 41),(R (R Z410 u10 10) u41 41)⟩,Z1103,(R u37 Z1907 37),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z626,(R Z4062 u60 60),Z626,Z626⟩,(R u57 Z1250 57),(R u101 Z2313 101),Z3456⟩,⟨Z780,Z1508,(R u121 Z2532 121),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,Z809,(R u63 Z1557 63),(R u56 Z2666 56)⟩,⟨⟨Z287,Z3916,Z287,Z287⟩,Z973,(R Z1813 u107 107),(R u121 Z2936 121)⟩,⟨⟨(R Z490 u106 106),Z4003,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1997 71) 101),Z3320⟩,⟨⟨Z685,(R Z4094 u51 51),Z685,Z685⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2369,Z3528⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z869,Z1584,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z322 71),Z3943,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1018 u92 92),Z1853,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R Z541 u107 107),Z4023,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u56 Z1189 56),(R Z2061 u120 120),Z3372⟩,⟨⟨(R u7 Z722 7),(R Z4122 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1388 u92 92),(R u63 (R u43 Z2401 43) 63),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z905,(R (R Z1632 u28 28) u64 64),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z362 71),Z3963,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1064,(R u37 (R Z1888 u5 5) 37),(R u121 Z3149 121)⟩,⟨⟨Z594,(R Z4045 u51 51),Z594,Z594⟩,Z1225,(R (R Z2271 u106 106) u107 107),Z3434⟩,⟨Z768,(R Z1495 u94 94),Z2483,Z3633⟩⟩,⟨⟨⟨Z181,Z3897,Z181,Z181⟩,(R Z940 u51 51),(R u101 (R u65 Z1703 65) 101),Z2845⟩,⟨⟨(R u65 Z422 65),Z3983,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1109,(R u37 Z1914 37),(R u63 Z3226 63)⟩,⟨⟨Z632,Z4067,Z632,Z632⟩,(R u121 Z1265 121),(R u42 Z2330 42),Z3470⟩,⟨Z788,Z1512,(R Z2588 u122 122),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z817 1),(R u63 Z1563 63),Z2677⟩,⟨⟨Z291,(R Z3927 u50 50),Z291,Z291⟩,(R Z992 u28 28),Z1822,(R u121 Z2940 121)⟩,⟨⟨Z494,Z4007,Z494,Z494⟩,(R u71 Z1161 71),Z2022,Z3325⟩,⟨⟨(R Z699 u94 94),Z4100,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2376 u106 106),Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,Z881,(R Z1601 u127 127),Z2722⟩,⟨⟨(R u71 Z331 71),Z3947,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1022 u92 92),Z1865,Z3105⟩,⟨⟨Z551,(R Z4029 u51 51),Z551,Z551⟩,(R u56 Z1195 56),(R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58),Z3384⟩,⟨⟨(R u71 Z736 71),Z4128,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1392 u92 92),Z2437,Z3601⟩⟩,⟨⟨⟨Z153,Z3877,Z153,Z153⟩,Z909,(R (R Z1653 u92 92) u94 94),Z2788⟩,⟨⟨(R u71 Z366 71),Z3967,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1075 u69 69),(R u101 Z1892 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z598 u92 92),Z4051,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1233 u120 120),(R u37 Z2278 37),Z3441⟩,⟨Z772,Z1499,Z2487,Z3647⟩⟩,⟨⟨⟨Z185,Z3901,Z185,Z185⟩,Z947,(R u42 Z1727 42),(R u56 Z2866 56)⟩,⟨⟨(R u65 Z430 65),Z3987,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1118,(R u101 Z1936 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z644,(R Z4073 u50 50),Z644,Z644⟩,(R u121 Z1274 121),(R u42 Z2340 42),Z3501⟩,⟨Z795,Z1516,(R Z2592 u122 122),Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
