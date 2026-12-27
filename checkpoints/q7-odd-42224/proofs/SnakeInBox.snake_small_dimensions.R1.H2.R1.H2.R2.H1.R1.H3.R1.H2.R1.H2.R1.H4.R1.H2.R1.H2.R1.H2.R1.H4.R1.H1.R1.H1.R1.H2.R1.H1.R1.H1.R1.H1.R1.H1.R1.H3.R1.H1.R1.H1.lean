import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14228602964) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 1810525) (lf 3293443)) (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 1387137825643986964) (lf 15772475619) (lf 3473729)) (node (lf 100615582834835) (lf 647245) (lf 9224444023324234498218) (lf 3359091)) (node (lf 123156108132504) (lf 14698569875) (lf 1666398938913718322) (lf 12483493912))) (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 129205167022243) (lf 8389369933) (lf 3326223)) (node (node (lf 14027071633) (lf 136355548954736) (lf 14027071633) (lf 14027071633)) (lf 846779546229620890) (lf 130307497435301) (lf 3178833)) (node (lf 1261025489527668744) (lf 5436448837) (lf 7315693645) (lf 3441021)) (node (lf 2751766563) (lf 121510330671253) (lf 17181909224) (lf 12483625000))) (node (node (node (lf 1237127) (lf 14362001480) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 123710025195735) (lf 3391773)) (node (lf 1220629) (lf 1614019) (lf 131407143526599) (lf 3277151)) (node (lf 120409073868947) (lf 647239) (lf 13503521126143666995278) (lf 12080701492)) (node (lf 99517145063587) (lf 999917878962176150) (lf 1711436586065690716) (lf 12080144436))) (node (node (node (lf 92919001325701) (lf 15436734566) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 9445746397716005191888) (lf 3244331)) (node (lf 99516071190675) (lf 954875284410613892) (lf 136905372803241) (lf 3359079)) (node (lf 10671579287) (lf 101553901283135817486237712) (lf 141303419347121) (lf 14362402902)) (node (lf 100617059377319) (lf 1117015867454570648) (lf 1007727) (lf 1491016)))) (node (node (node (node (lf 1597573) (lf 15436562534) (lf 1597573) (lf 1597573)) (lf 128104984289447) (lf 68725718605909) (lf 3449251)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 103366241173652) (lf 59930162274341) (lf 3178821)) (node (lf 118209782145171) (lf 12175328519692063703106) (lf 7584194667) (lf 3375481)) (node (lf 3422855203) (lf 46734814781461) (lf 1859795) (lf 10201194520))) (node (node (node (lf 13221568645) (lf 15302418532) (lf 13221568645) (lf 13221568645)) (lf 3288637453) (lf 123709890928845) (lf 3227927)) (node (lf 1543675923) (lf 1126002723126591642) (lf 1062975421309026468) (lf 3391829)) (node (lf 119307280507017) (lf 7315497029) (lf 139104127639781) (lf 3359103)) (node (lf 6778298403) (lf 990909030104334484) (lf 2056315) (lf 11274936360))) (node (node (node (lf 22541666164741) (lf 16107044936) (lf 22541666164741) (lf 22541666164741)) (lf 3288670225) (lf 1004422578034032798) (lf 3211559)) (node (lf 5704425491) (lf 1613893) (lf 1044962122311188646) (lf 3440993)) (node (lf 2214764557) (lf 1695943) (lf 1080995317913600174) (lf 1523847)) (node (lf 125906229469349) (lf 123709622509781) (lf 208915598770268) (lf 13893009460))) (node (node (node (lf 1155085) (lf 16644694136) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 9445746397715736690848) (lf 3457325)) (node (lf 117108257235077) (lf 98531217785703672605851654) (lf 1117024664621465768) (lf 3506535)) (node (lf 270361) (lf 1008921229322190992) (lf 9445818464107210014928) (lf 15301927012)) (node (lf 6715398561535624495238) (lf 6241869907) (lf 141304224751857) (lf 14362787926)))) (node (node (node (node (lf 1597603) (lf 589891) (lf 1597603) (lf 1597603)) (lf 1044931881915957412) (lf 68725987057749) (lf 3178761)) (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (lf 100617327796375) (lf 13134568224772871192612) (lf 3375433)) (node (lf 7896026205551489900678) (lf 1925325) (lf 68727060930661) (lf 3473785)) (node (lf 11476967587) (lf 1531270608053633044) (lf 2039929) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 16107724912) (lf 13221798021) (lf 13221798021)) (lf 1351106279309082636) (lf 1008927827197329612) (lf 3408153)) (node (lf 5570224147) (lf 16912982196) (lf 1612349146651181126) (lf 3539285)) (node (lf 972865490711134356) (lf 14832771277) (lf 139104127590605) (lf 3473791)) (node (lf 6778331173) (lf 1540282755446358086) (lf 1007723) (lf 123156577386536))) (node (node (node (lf 40133852274697) (lf 14228774996) (lf 40133852274697) (lf 40133852274697)) (lf 3288670225) (lf 1585320401457250336) (lf 3326247)) (node (lf 5704458261) (lf 46734143692805) (lf 136904835916005) (lf 3539297)) (node (lf 1279039888104259596) (lf 53331750395977) (lf 62129856946257) (lf 589831)) (node (lf 1026913085091496068) (lf 123709622509721) (lf 141304224522429) (lf 125356405981236))) (node (node (node (lf 9664831620) (lf 123159530176596) (lf 9664831620) (lf 9664831620)) (lf 12282388643) (lf 7181475939) (lf 3424565)) (node (lf 954846693886673028) (lf 44535120453701) (lf 7315742819) (lf 3309935)) (node (lf 794657) (lf 5704933395) (lf 9445818464106941382832) (lf 16107233392)) (node (lf 1384489) (lf 14832853203) (lf 141304157634800) (lf 16107618416)))) (node (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 1400875) (lf 8389402717) (lf 3211535)) (node (node (lf 82209907429036952849055752) (lf 138553766936676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100617260679318) (lf 130307497681093) (lf 3539273)) (node (lf 10330320810210796666888) (lf 1925315) (lf 8389533805) (lf 3219847)) (node (lf 12013887651) (lf 119311307530437) (lf 3080313) (lf 136349643374616))) (node (node (node (lf 188423) (lf 16913031292) (lf 188423) (lf 188423)) (lf 11879702699) (lf 6510338139) (lf 3522841)) (node (lf 10403111059) (lf 565315) (lf 13208364209366475784230) (lf 3473751)) (node (lf 1269787) (lf 14832738445) (lf 62129856929895) (lf 10201653272)) (node (lf 3557072901) (lf 12617996332616565440534) (lf 16980598971) (lf 136350717116456))) (node (node (node (lf 79791760533807327459983364) (lf 15034081376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030849705) (lf 141302345490593) (lf 3457321)) (node (lf 3556941829) (lf 97926681115943859833552900) (lf 136904835915945) (lf 3424613)) (node (lf 1279072873855746060) (lf 53331750363153) (lf 1657386792527724592) (lf 1695879)) (node (lf 1324114368157466630) (lf 136903762026649) (lf 1153060609606779068) (lf 138550545711156))) (node (node (node (lf 148439304372230) (lf 136353669906516) (lf 148439304372230) (lf 148439304372230)) (lf 1482805) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 1252013892092182534) (lf 1477224663142154308) (lf 16846266603) (lf 3457393)) (node (lf 6509830161) (lf 14698586323) (lf 1007667) (lf 16912539772)) (node (lf 1333091880732508196) (lf 14967070875) (lf 3162371) (lf 1597626))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362820694) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 53332555817045) (lf 3326211)) (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (lf 169328347742228) (lf 15504007331) (lf 3506497)) (node (lf 100615985504407) (lf 876621) (lf 1941613) (lf 3391859)) (node (lf 123156108083344) (lf 8043744303020015894674) (lf 2056419) (lf 10201096216))) (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 128654538793122) (lf 123709890978005) (lf 3457297)) (node (node (lf 14027202705) (lf 138554572243056) (lf 14027202705) (lf 14027202705)) (lf 1126003273486450858) (lf 1062977070778040516) (lf 3244369)) (node (lf 88520954929301) (lf 6241787981) (lf 8389501005) (lf 3473789)) (node (lf 29139809902627) (lf 990910679573217476) (lf 17181909208) (lf 11274838056))) (node (node (node (lf 1368199) (lf 15033172040) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 123710025195679) (lf 3440925)) (node (lf 29138736029715) (lf 1630403) (lf 127008828350631) (lf 3318163)) (node (lf 102265185853586) (lf 778319) (lf 132507192090855) (lf 1490951)) (node (lf 125905424130211) (lf 972895731106496662) (lf 208915598884972) (lf 13087703092))) (node (node (node (lf 92919001391241) (lf 16107044943) (lf 92919001391241) (lf 92919001391241)) (lf 3557187619) (lf 8302034753247350751392) (lf 3375405)) (node (lf 117108257235091) (lf 1026932878448541828) (lf 1117024664621465828) (lf 3408231)) (node (lf 14966579355) (lf 101553901350691461298487312) (lf 132507057660081) (lf 15033171975)) (node (lf 127005875314855) (lf 1117015867454554264) (lf 1007711) (lf 1491023)))) (node (node (node (node (lf 1204359) (lf 16107651184) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 6241869909) (lf 3482023)) (node (node (lf 3288473613) (lf 126458870415456) (lf 3288473613) (lf 3288473613)) (lf 99517749035156) (lf 1603340847750594628) (lf 3227973)) (node (lf 118209782210711) (lf 1695949) (lf 68726792478821) (lf 3408249)) (node (lf 2886000675) (lf 51132995510293) (lf 1859763) (lf 13892780056))) (node (node (node (lf 10000375941) (lf 15435874371) (lf 10000375941) (lf 10000375941)) (lf 7315267621) (lf 139103322218709) (lf 3277079)) (node (lf 3422724115) (lf 139100906021045) (lf 1062977070777794724) (lf 3424597)) (node (lf 119307280490633) (lf 5167947789) (lf 139104396091621) (lf 3383707)) (node (lf 55528894275619) (lf 990910679573102740) (lf 1024123) (lf 13892911144))) (node (node (node (lf 40133852209157) (lf 16643981384) (lf 40133852209157) (lf 40133852209157)) (lf 7583703081) (lf 1843297) (lf 3227943)) (node (lf 46732801122323) (lf 46734412161093) (lf 1071984270166769830) (lf 3473761)) (node (lf 6241394709) (lf 1827023) (lf 1080995317645164718) (lf 1597447)) (node (lf 125905424130181) (lf 136903762043093) (lf 141304224768237) (lf 116560312827956))) (node (node (node (lf 139277) (lf 16912449615) (lf 139277) (lf 139277)) (lf 12148170915) (lf 9445746396616225063072) (lf 3522861)) (node (lf 117110136316053) (lf 98531217821735768159698950) (lf 1117024664621449384) (lf 3539303)) (node (lf 6509830169) (lf 1728595) (lf 9445818464107210014896) (lf 15435874311)) (node (lf 8486285992611741450374) (lf 6107586587) (lf 141304224751841) (lf 15033876576)))) (node (node (node (node (lf 873787397950718084) (lf 1597512) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 6510321749) (lf 3227913)) (node (node (lf 3288604689) (lf 126459138850916) (lf 3288604689) (lf 3288604689)) (lf 100617260679318) (lf 1603340847750348836) (lf 3424585)) (node (lf 7896026205551422750854) (lf 1794255) (lf 62129722662989) (lf 3506553)) (node (lf 12013838499) (lf 12544200348022960848916) (lf 3080313) (lf 125354526933016))) (node (node (node (lf 7231862348606289805445) (lf 16643981379) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351139265060618276) (lf 1135030266232520908) (lf 3424537)) (node (lf 10134659219) (lf 401441) (lf 1612349146651181094) (lf 3359063)) (node (lf 972861642219094152) (lf 14832738501) (lf 1080994218402152652) (lf 3506559)) (node (lf 29139809902597) (lf 1540282755446358038) (lf 1007707) (lf 125355600674856))) (node (node (node (lf 40134926016521) (lf 14362001487) (lf 40134926016521) (lf 40134926016521)) (lf 7583703081) (lf 1585320401323032608) (lf 3375401)) (node (lf 29138736029701) (lf 55530236715013) (lf 128108608659625) (lf 3228003)) (node (lf 1279072873855795220) (lf 62127843418185) (lf 1657386792662171728) (lf 1105992)) (node (lf 1368103) (lf 136903762043033) (lf 139104127525053) (lf 126455917625396))) (node (node (node (lf 13691388045) (lf 125358553464916) (lf 13691388045) (lf 13691388045)) (lf 12282388627) (lf 6778806307) (lf 3473717)) (node (lf 954862087049461892) (lf 40136939708425) (lf 7315742763) (lf 3375473)) (node (lf 2214797329) (lf 6107619411) (lf 9445818463007429755056) (lf 16643981319)) (node (lf 22542605918217) (lf 14832853147) (lf 141304157634784) (lf 16644489336)))) (node (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (lf 163834346430498) (lf 68725718556749) (lf 3244303)) (node (node (lf 10805715081) (lf 131956831289446) (lf 10805715081) (lf 10805715081)) (lf 12282282134) (lf 130307766132933) (lf 3195211)) (node (lf 1261025489527685140) (lf 1925339) (lf 7584194637) (lf 3375485)) (node (lf 15235113123) (lf 121510330785989) (lf 3080313) (lf 138548666662936))) (node (node (node (lf 319495) (lf 647240) (lf 319495) (lf 319495)) (lf 11879702695) (lf 6510338135) (lf 3195163)) (node (lf 12013756563) (lf 581699) (lf 128108608643239) (lf 3490135)) (node (lf 155037179535378) (lf 8707854109071898083468) (lf 7584211051) (lf 11274616839)) (node (lf 6778429477) (lf 119311441649815) (lf 16846250171) (lf 138549740404776))) (node (node (node (lf 79791760605864921497911300) (lf 15301640271) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030800529) (lf 141302345474265) (lf 3506473)) (node (lf 5704425477) (lf 125908377247941) (lf 136905372803301) (lf 3457381)) (node (lf 10805829787) (lf 62127843385361) (lf 141303419363565) (lf 14227767303)) (node (lf 96218610196643) (lf 136904298930329) (lf 1139548160517701820) (lf 1523894))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 169328347856932) (lf 15504023779) (lf 3375425)) (node (lf 10256777027746147745798) (lf 1477220814650114056) (lf 15906726059) (lf 3482023)) (node (lf 123705863954585) (lf 14295916691) (lf 811091) (lf 92369177608216)) (node (lf 10920688686960707141640) (lf 14698569883) (lf 3195139) (lf 1523784))))) (node (node (node (node (node (lf 1204357) (lf 15033909344) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 68725987057755) (lf 3350935)) (node (node (lf 1695919) (lf 136353804124246) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 15772442787) (lf 3522881)) (node (lf 118208171548823) (lf 745551) (lf 62129722712165) (lf 3473779)) (node (lf 1335331) (lf 1744981) (lf 2056403) (lf 13087473688))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (lf 128655344124075) (lf 139103322218715) (lf 3490065)) (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1126003273486450842) (lf 1062977070778040484) (lf 3342673)) (node (lf 84122774184073) (lf 7315529805) (lf 132507057873125) (lf 3506557)) (node (lf 55528088969251) (lf 990910679573217428) (lf 16712007896) (lf 13087604776))) (node (node (node (lf 1630343) (lf 15301640264) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 123710025162911) (lf 3490077)) (node (lf 46730922074131) (lf 1728707) (lf 1071984270166999238) (lf 3375457)) (node (lf 119857371898002) (lf 909391) (lf 132507192090799) (lf 1491079)) (node (lf 125906229436579) (lf 999917878962077846) (lf 208915598884956) (lf 12080185396))) (node (node (node (lf 684626317392527492) (lf 16107823216) (lf 684626317392527492) (lf 684626317392527492)) (lf 3557187603) (lf 9445746397716005191840) (lf 3391789)) (node (lf 117110136283283) (lf 1630279) (lf 1080992019110461608) (lf 3424615)) (node (lf 14966579351) (lf 132506252353741) (lf 141303419314385) (lf 15033491552)) (node (lf 127005875298467) (lf 1794139) (lf 909407) (lf 1695926)))) (node (node (node (node (lf 1335443) (lf 16644522104) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 8389369947) (lf 3514795)) (node (node (lf 2214731785) (lf 131956428636256) (lf 2214731785) (lf 2214731785)) (lf 846776247694688404) (lf 1603340847750594596) (lf 3227975)) (node (lf 6715326495144419672198) (lf 1679555) (lf 7315742821) (lf 3424633)) (node (lf 3422871587) (lf 1531274456545771588) (lf 1728691) (lf 116558433779736))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 7315267597) (lf 139103322218701) (lf 3326231)) (node (lf 1812127763) (lf 12685099188) (lf 1892455) (lf 3473749)) (node (lf 119307817394313) (lf 7315628109) (lf 132507057823949) (lf 3408255)) (node (lf 3557105701) (lf 1761367) (lf 8389615723) (lf 116559507521576))) (node (node (node (lf 40134925950981) (lf 16912449608) (lf 40134925950981) (lf 40134925950981)) (lf 401425) (lf 1585320401457348688) (lf 3260711)) (node (lf 1677893637) (lf 55530505183301) (lf 1071983720075411622) (lf 3490145)) (node (lf 6241394701) (lf 1958095) (lf 1076488969238724782) (lf 1105987)) (node (lf 125906229436549) (lf 119311441764505) (lf 141304224653533) (lf 117659824472116))) (node (node (node (lf 5167521805) (lf 16913129596) (lf 5167521805) (lf 5167521805)) (lf 12148170899) (lf 1859683) (lf 3375413)) (node (lf 117110136283269) (lf 963883583311200390) (lf 1925227) (lf 3211631)) (node (lf 270353) (lf 5839167571) (lf 8892402629997261095088) (lf 15436144742)) (node (lf 8486322024707362447494) (lf 104576584825608357357961242) (lf 141304224686305) (lf 15302312036)))) (node (node (node (node (lf 1089541) (lf 1695811) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 68725987057741) (lf 3326217)) (node (node (lf 5436088337) (lf 131956697071716) (lf 5436088337) (lf 5436088337)) (lf 12282380454) (lf 130307766132963) (lf 3457353)) (node (lf 1253401) (lf 1925327) (lf 7584194661) (lf 3539321)) (node (lf 15235063971) (lf 1531274456545656852) (lf 3080313) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 1351139265060618252) (lf 1826911) (lf 3473689)) (node (lf 10403094675) (lf 21475229728) (lf 1612345298024710182) (lf 3408215)) (node (lf 972865490711134344) (lf 15906480325) (lf 1135037413930598604) (lf 3539327)) (node (lf 55528894308389) (lf 1540278906820018198) (lf 16980599019) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 14362992726) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 123710025212113) (lf 3408169)) (node (lf 46730922074117) (lf 55531042021381) (lf 136905372803303) (lf 3375461)) (node (lf 1279072873855795212) (lf 62128917192781) (lf 1657386792662171696) (lf 1695751)) (node (lf 56627600613411) (lf 136904298930389) (lf 1153060609606910172) (lf 131953475846196))) (node (node (node (lf 13691363460) (lf 126458065109076) (lf 13691363460) (lf 13691363460)) (lf 12550824099) (lf 7181492323) (lf 3506485)) (node (lf 1237015) (lf 44535120453641) (lf 16040960235) (lf 3408241)) (node (lf 53328528744465) (lf 5839151123) (lf 1007715) (lf 16644104312)) (node (lf 26940786647049) (lf 14967070931) (lf 141304157569248) (lf 16912924796)))) (node (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (lf 102816082649251) (lf 6241820749) (lf 3260687)) (node (node (lf 11879456905) (lf 136354877866086) (lf 11879456905) (lf 11879456905)) (lf 100617260679318) (lf 130307766132901) (lf 3244363)) (node (lf 1261021641035644936) (lf 1053962173398220994) (lf 68726792429645) (lf 3391869)) (node (lf 8338730055520019054755) (lf 121510599237829) (lf 141303956185305) (lf 98967321215016))) (node (node (node (lf 581639) (lf 1695816) (lf 581639) (lf 581639)) (lf 16040468655) (lf 6376087639) (lf 3244315)) (node (lf 14161240211) (lf 680003) (lf 131407277777063) (lf 3539287)) (node (lf 102815008776339) (lf 1695823) (lf 7584211047) (lf 11275395112)) (node (lf 6778298373) (lf 118211661586583) (lf 16846119099) (lf 12215287860))) (node (node (node (lf 84122371432581) (lf 15302516836) (lf 84122371432581) (lf 84122371432581)) (lf 97318457376912) (lf 141302345474257) (lf 3522857)) (node (lf 5704687637) (lf 117111747289221) (lf 132506789388457) (lf 3506533)) (node (lf 10805829783) (lf 62128917192721) (lf 141303419347177) (lf 14228185172)) (node (lf 100616656707747) (lf 1117015867454570708) (lf 1153060608667254972) (lf 1491011))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 169328347856916) (lf 15772459235) (lf 3408193)) (node (lf 1252047976952643590) (lf 1477224663142154248) (lf 16846282987) (lf 3506545)) (node (lf 123705863905425) (lf 14698602707) (lf 811059) (lf 98966247473176)) (node (lf 1333088032240467976) (lf 16846119067) (lf 3227907) (lf 1523791))))) (node (node (node (node (node (lf 1335429) (lf 15302344804) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 6510321755) (lf 3416479)) (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366241173668) (lf 1876069) (lf 3547567)) (node (lf 118209782161559) (lf 876623) (lf 68727060930667) (lf 3252619)) (node (lf 2617548835) (lf 51132995624981) (lf 2056371) (lf 10201137176))) (node (node (node (lf 11074084997) (lf 15301640259) (lf 11074084997) (lf 11074084997)) (lf 128655344099490) (lf 139103053766869) (lf 3211543)) (node (lf 1204243) (lf 9224218816401005428890) (lf 1044961022799544484) (lf 3375445)) (node (lf 119307280507029) (lf 6241755205) (lf 139104396091627) (lf 3539325)) (node (lf 3557072931) (lf 972894631594852500) (lf 140754200363224) (lf 11274879016))) (node (node (node (lf 1122313) (lf 15435874376) (lf 1122313) (lf 1122313)) (lf 401449) (lf 1008928926708908190) (lf 3522845)) (node (lf 3556941843) (lf 1859779) (lf 1071984270166999206) (lf 3408225)) (node (lf 6241394715) (lf 1712335) (lf 132507192058031) (lf 1523719)) (node (lf 99517145063557) (lf 999917328870719638) (lf 1711436586065690716) (lf 12080242740))) (node (node (node (lf 756683911430455428) (lf 16643981391) (lf 756683911430455428) (lf 756683911430455428)) (lf 12282405043) (lf 9445746397716005126304) (lf 3440941)) (node (lf 99516071190661) (lf 56630687899719) (lf 1117020816129425576) (lf 3457383)) (node (lf 1318945) (lf 132506252353681) (lf 141303419314353) (lf 15301640199)) (node (lf 127005875364007) (lf 6376104027) (lf 210014909087838) (lf 14228570196)))) (node (node (node (node (lf 1597587) (lf 16912957564) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 53332555767885) (lf 3547567)) (node (node (lf 3288473609) (lf 136354475212896) (lf 3288473609) (lf 3288473609)) (lf 103366241058964) (lf 1603336999258325028) (lf 3342663)) (node (lf 7895918115861830975622) (lf 1794253) (lf 8389501035) (lf 3449251)) (node (lf 11208532131) (lf 1531274456545771540) (lf 137454121795762) (lf 117657945423896))) (node (node (node (lf 13221666949) (lf 16107044931) (lf 13221666949) (lf 13221666949)) (lf 7315169293) (lf 139103053717709) (lf 3375385)) (node (lf 3422740499) (lf 16912982202) (lf 61029808136231) (lf 3490133)) (node (lf 720660063086346376) (lf 14027432133) (lf 139104396091597) (lf 3441023)) (node (lf 2751766533) (lf 52232641372183) (lf 8389615707) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 14227767375) (lf 22541666230281) (lf 22541666230281)) (lf 925745) (lf 1585320401457348640) (lf 3309863)) (node (lf 3556974613) (lf 55531042054213) (lf 132506789404901) (lf 3514795)) (node (lf 6241296397) (lf 1712209) (lf 1974385) (lf 1597575)) (node (lf 810740302977712260) (lf 136904298930391) (lf 141304224653501) (lf 123157382692916))) (node (node (node (lf 630797) (lf 117661971955796) (lf 630797) (lf 630797)) (lf 12550856883) (lf 6913040483) (lf 3391797)) (node (lf 810731505810817156) (lf 1035941177349128326) (lf 7449976939) (lf 3285391)) (node (lf 6509830161) (lf 6107603027) (lf 9445818464107209818288) (lf 16107044871)) (node (lf 8486322024707295297670) (lf 14967087323) (lf 141303956250849) (lf 15436529766)))) (node (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 6510321741) (lf 3162383)) (node (node (lf 5436219409) (lf 136354743648356) (lf 5436219409) (lf 5436219409)) (lf 12282380438) (lf 128108474425541) (lf 3490121)) (node (lf 13745439023113) (lf 1794243) (lf 68727060930637) (lf 3187075)) (node (lf 11476983971) (lf 121510599237843) (lf 3080313) (lf 131951596797976))) (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 1351139265060569100) (lf 53332690034775) (lf 3490073)) (node (lf 14161191059) (lf 1597507) (lf 1612349146650951718) (lf 3424599)) (node (lf 972865490711117960) (lf 15906611405) (lf 1957999) (lf 10200743943)) (node (lf 55528088969221) (lf 1540282755446259734) (lf 16980599003) (lf 131952670539816))) (node (node (node (lf 79790579942186610048679940) (lf 15033172047) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7583703057) (lf 141302345490653) (lf 3424553)) (node (lf 46732801155093) (lf 97926090784102505085681668) (lf 132506789404841) (lf 3391845)) (node (lf 1279072873453092876) (lf 62128917192777) (lf 1657386792661942320) (lf 1105999)) (node (lf 1324080283297005574) (lf 123709622493337) (lf 1153060609606910140) (lf 136351522422836))) (node (node (node (lf 647185) (lf 131955623329876) (lf 647185) (lf 647185)) (lf 12550824083) (lf 6913024035) (lf 3522869)) (node (lf 47830433718291) (lf 44535120437257) (lf 15906726115) (lf 3441009)) (node (lf 6509830169) (lf 14430150867) (lf 1007699) (lf 16912449543)) (node (lf 10920688686960707141640) (lf 16846151899) (lf 141303889133792) (lf 1523779)))) (node (node (node (node (lf 4630618117) (lf 14362001475) (lf 4630618117) (lf 4630618117)) (lf 129204361715875) (lf 8389369941) (lf 3293455)) (node (node (lf 11879587985) (lf 138553901154406) (lf 11879587985) (lf 11879587985)) (lf 103916399648939) (lf 128108474179749) (lf 3342667)) (node (lf 1261025489527685128) (lf 1679437) (lf 8389501029) (lf 3416479)) (node (lf 1351717) (lf 119311307415701) (lf 140754200363224) (lf 12215189544))) (node (node (node (lf 1122439) (lf 14227767368) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 12913153249393756520526) (lf 3277083)) (node (lf 7748434236364146507923) (lf 811075) (lf 128108608413863) (lf 3440987)) (node (lf 120409073901723) (lf 663631) (lf 7449960551) (lf 12080021511)) (node (lf 55528894275589) (lf 999917878962176198) (lf 2072701) (lf 12483723316))) (node (node (node (lf 92918464454789) (lf 15435874383) (lf 92918464454789) (lf 92918464454789)) (lf 131953275027600) (lf 141302345474209) (lf 3195179)) (node (lf 46732801122309) (lf 125908377182341) (lf 136904835899561) (lf 3539301)) (node (lf 14966595743) (lf 101553310987325458780586000) (lf 141303419347153) (lf 14362001415)) (node (lf 127004935774371) (lf 1008925627905638552) (lf 8255299679) (lf 1597622))) (node (node (node (lf 1695889) (lf 125358687682646) (lf 1695889) (lf 1695889)) (lf 1387137825643986964) (lf 15369789603) (lf 3440961)) (node (lf 87421443301523) (lf 1477224663142137864) (lf 16040943787) (lf 3539313)) (node (lf 88521290481808) (lf 14430134419) (lf 679987) (lf 12215058456)) (node (lf 1333091880732508168) (lf 9224371956933029675162) (lf 3252619) (lf 1695930))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x194a53dc27d14f323cc1c7495589c2255253bc5970e161c7c35480dd14a222ca53ac4190b891a7e34f830894e706d41004a71823e29be4fc82b494db048447cc8f904f929ae21383fe94d30d6417e4a67851616341d34a6586ae25862cd89610e19298e364845294c3035c0904a5f8af215f42e38a5d8db6123252dc36d059e0e444ba848a94b311d423b88c094af10441c74a558aee0e3a529c1d3053128961678a2494a315fc1c74a4f8d66194a4b7c9e90cb325bc32c4a4d8b8e292e4dd838e94930f3c2d14a478b8625f6494855892e30b9c25a46db92fa1b6a31bc9710c6d18e628885c28c671c3c319460f8c1e18e2522c24f1309186630c8078948723e40904a41849e28e251fc2e7147b11bc2584a3b848e26124f5c9eb0b3126364c686588c17182c32c42398472089251cc171130928de0c78294946b0db42cc8957071d28ce46782008caf1c3c32b4a31899e1292517c0d1142128b62f488d0919f233c32b4a2b919e1a4a514c35708a51a7634e8308944f196437d863491ef23dc3544a2588de122a511c107078528861678492943f011c1004a1d82ee046a50dc0dd1433104c5094a17891e15ec1c84a15859e238a509c2cf072928460b58a0f80aa0482506c3db0b45282e08382969413134c2524a0781ae0e42502c1dd052922ce459859a94070b6c2544a0180aa166c4fe811c93ff166c08d89fd8e2627ee3678636918b160c23e88c50ba927e6467863293b311ec26989d893eb277c0e589f493ef099c14c49f584261294253833500520b82475c17b11d527ce1ab82fc93e3041c14c48b3916609f24f7c48d0aea170a4d4c58f05520de44d442a185460a842de89a982c205120c1c1830bae0ccc4d449ed82ee24e42e149eb916609ea4f0c42713c127a606b82828d671cac35949e7816a27961f9814493c7137c0e5821293c30de41d449df83960b7c25349dd8a86120426249db88820df41df49d9838612924ebc259010d2756292847d0945274e07483a693a3051415449cf88de12324e6c7190bf5272e2d585c293931c3c39049a789ea152412082a2830717742ec85270a5e269a0c0c18100f6060a0b1c16307f2111a4e3c36d0765271617d809105f1270e06b827d138315fc1c848cd8aea15e424788cd04f526fe3eb81b5112d26f643b85ed10e126ee39086ab8e1e1aaa4dcc53f0bcd26de2bc85c4936b0dbc2048392936714f42a949b188fe1292322c69b061118363068644935f072414546078c0e1aa41c849ad83c20a4a279c231046e13cc10d49ab8b120e924d4c5b5134f16dc18e49a58e521c6a4d1c215031e085a4a3c41108a51b864a386e093430784043499f91e60e424cec1c30425266e28a8558933311ec25146418e3e19024cbc52b0949265628184010ba9264e0af817e93230cd419985d492a719bc141492d87b6254a337c92d0cdd263e29e84b2931b182c388492d8c0e24b24c5c5ab0a3e170a4c4c979130f1b5c2ca49858d0a0ad24c1c41302b1235e46b848e930315dc2e2497f8d8e114245ac237116a170a4bec6fb0e4525ee0ee820e92f311bc2474977919a123a4bac6db0df61ab24b9c1dd04e20a4a4b8c6cf0e4925be30586728c8f183c32348b58e4619a637d86688daf22d436b496d8ab2124c4b5c6f512d31c7c36b496783820a1a4b2c26b050d258e1bc83a492c3114c304c6090d91238e1b683908d0b1a14471859492bf104c1ca463b8e3218ea332c71f0cc92576072895092b709b4070828892b3114c497c92f0d51197e38c865e92af231c38548df91be19024aac5e90b4d207640e801292a717ac2d3495186f602fa457c8130ea622ba333c6670db31c3c36c47f98ff21d24009494f8f4e211426e88488c9b1bbc326494d89a2167a4a5c163028925261e585a2928f1cac379494580f20c2430c87190d3510ce18d84329287232415a49418b120e64253493f89b6167a49ec42b074924ee26885a09273237415a49378d061b3636786cc926b167424f83a692670f642d24931889e1c7638e892f8e3e1b1a496c67d056924ae1bb83c29253236c37a49278d02249630586f91219248e39486f2924309b40728288923f093c15a46e58e1e1b9248ec413123705c422747298e561ca248cc267052d245e2dc858e922b1c3c386491386f6163a488c8d50e11243e0b080b90219243629e855492171c34304867f1213091c483c16905692416133890383c60a52480c72f11ff1c3c35b48fd86f2163a33bc60f0ced23ee1bb83be91f319bc47bc71f0c6123d628185c291e71abc33a48f181c60dec1d248ef883e1712476c19f042d23ae0be80868e031c042c0468f80f2016c30b87170c211886347860580f2181431048e98832113a473c1ad04f523960dd827a91c7183c38a48e1917a1c82357c60d0d5d237e38f867c91bb19f446dc71f0e3923661ec85a291af1b5446ac72b0dc1234e002800d03a1234627085a0919f1c3c33f45ff800601e42fd87190c3117f600185ff0bf9233633988cb8df61b6a464c60f0d09231e38f86a8918b1094216831c9187030414648c180060c242fe87070d3922fe21585d4917b182433848bb8b8622e62ca88b78e3a22d638f870a91671c2c458c71f0cdd22be0e081c7002522b626b81e3042922ae3fd880710020b3c1c648a98322088c18cc3190025229e2038437089d) (ReplayFast.packedGroup 6 0x3d408e4b178166043a58ac7e5002200240078702962707e4588c1d305292c3e366844e961b1acc3174b0b92d21232566c3570aae1bfc37b86fd0c1e2b32567c17704a61fec56782b4961325ac2aa4b078216111c1df4aef95de155a582c6cd0df92c0e0d8887e960311ec26884a495ff03441c84afd81a22872567c6830d9a19fc3498633159d2bee133828695f3131426482430a9124062f3890107612bde0b882b492db092c28a835712d92bd6016849d15e728dc0e8490d88de14540d8848d12d21bd44864af186b20d445714aef8dfa1b342294aed88f6188c34a85590aae140c29b84a3098a0b2417282f895d705c42294ae98c021a1c1744ae78d261bda572c46f096929ae0048a6a94c700245314ae388722512570c04f02ea048256fc05504010926124806b046d2b7600786d295b70dc41c74ad98022003c00486fa95af035c13e4a218a2a288256ac62305f52b3634986cd15992b4e2f48ad189aa1682567c177159b01541ab8a0f07170bfc1c584529187067c461462182d6104c3108a2e94d7004400787f88e9700443a54a638022003c382462186ae18cc53142eb868218841754839849e156241ac4d108f620c625384a5066a0b82416c9f9024120a62f4882589aa167a410c1b10401207620c817102a520663d487a30bfd205e2c283a49027208c42b87630bfd1f7e283894481ff038c08080ff025e26b40318086828316f40a0844107fd1f0e23e858e8f4b09dc13a83168f0b098c13285fc8ee30cdc19a83a88ec316f43a682a48ebb017c052413d8f6614443db40ff84ee0dec07f813d017d1d3e1f985bd0e9e09d415347578b0a0e9a3a9c58d07511d3e2de83170e9a09dc153474d82820c5a3a5c00f0e311c7e16083a880271dc400947178eca1c5a387c7790e1d1c1e39c87068e0b1dd438247038e8a1c0a37dc7410df51c663ae881c8df31d8437c46e78eda1b9a369c7690da51b3e39e86ce8d871d4c361468d8b6e29aa18ec759063919e63ab868c806b00d433c42c3808a0b0a15bc74d056d0bb61a482ec85df0d2417746bf8eb21afa175c34105d50ba61a082e885d70aec17542e985760ba218ec74f06390046008831c8013002418e400f801e0c72009c83100251c5e41280128e1f20e400947078f0a004a382c83500251c0e3ef80128df71f0c00946f99042004a373c82d00251b4e41480128d9f1e9400946c39026004a35fc81900251a3640b80128cf31d2c0094317862e004a161c2c300250ade15b8012858b0b14009430d861a004a160c2c100250b1e16380128c0719e430146518cf21942316c6790c59185633c861480f31b0c03c40038d86000a23cc70708f1192e383864a8c531c1c31446878e0e1a32322c7190c8917ee38c85fa8c2f1c5c30b465d8d0e1972335c6870cd51a4e38786928c3f1c7c30f461b8d9e186a35dc6cf0d751a5e367869681331bec04c46958df61be2312c6fb0dcd188e37d86948b031c142c0461f8e06160223cc6d308f10fb635f83ec8133188c04c461b8c4a026203cc61f00f1185e30b80788c03186c03c40038c02000a301c603000527d600489f486130d141844a59857e29620c1c2c10305269e1a689a68d1f00dc34748c5858e2312535c37914d526b613789ac83b300ec0ec41d78076075a07cc03901f111e615f847886c30cfc1b04541868a150221fc343087d0b6615c82d885af0ae416b405b806e016a02cc03700b1015e01b805685d700f417542e9807a0ba21afc33f06bd0d8e19f836281fb00e407e40fb807203ea170c2c105c1019e01f806680cb00fc0324369868e0da2087c041021d044e0208112821b01040864111808204420f6c04303d907ae02181ea83d3010c0f441ef808607ba223c34b088d0e0e162838285c70b041714549869a15222a5c34d0a9511261a5844885db0b0c176454d869a1532177c2c305dd2a361208a8c82c70d2c0b1490f8082243a562c34b068e2b12565c53d159311bc259461d8c3a01e24e6c003139a189a54ac41f15292b1e1328263036617f22fdc5fb00052b162318858958714dc2594ac188fe067255fc57d09191cae2d588b90b811c0608482968ddb1cac380469b8b760a8a184c3090a821a6c38c86ec953b1ca4384433980c62a7409b8339005601d255ec10b052d2946528827c957723841414a4b9496171255cc0150bf92ade08383c4943f287c09b49c99392021c13782938082010c14949c98ffe272255ac5890b0a1402559c77b036a1e4a558c14505492abe21e8944955b113417883b0955714dc2664aa98a7a202254ac0dd15292a9e082844507891bbe2d585c48c3b1bbc30e4aa5900a10ec40146b786da1adc2cb43898af60e242474aa386da0e3a4d0c297052a040c4d046718b5619c21f8c3f107de0efa550c1bb035a1eca54fc6b30e112a7603180a48e1b0d341a385708d531c34385870f0e3e1c8435485c50aee0e3254dc36d07692a6628f851911292a5e23d84c4952b19c413e4a898b2e22dc5444a938b562a4645c85c493931d2404346718ce227242e24a8f81ea10d41e04a8d89fe088a545c1cb09492a264db88b2950f0dcc21b83b0950b1c842e045f98e2e17e4001468b8e0e1a2a541c70d0e1e1bda4abc0f50769184e38386128d6f255c1c64609889e182435b4a8187860f141be844694ff235438d4a7d91aa)) (q (ReplayFast.packedGroup 6 0x30de0bb825300aa0d5c09086350c661a543648557186b17942284c338bd62f72501c7ff0b6e16d46088a0314d5306e1ab8c1a986312ac1cf85a4985f0ccc2554c2d8d761ba2566c25302ee2b32615c16914df091c5378bd698531ffc61485b70b6a3044535842d0bb930a62ec85d7084a3042613c2010cb627ec08f8c2581ea24643ed4c23838e07043fc4b0588a62c142ac4c2184ce0a242e885a2983f188c3654c1d84a62b7a60dc5591833303c15a4c118ffe14a42988a6a919f233c0ff4a678516299c136826b1821305e23d84c8946728cc15a4c13900a0f2c6094c158b1a0e92609caa5089d12861d484a10bb5265e26e899698230b7c16048f391e609f2607c6950d0130361e588fa905b034c4a982b5003220b2604c23f1811302e0df827e9813065c11149d784b6275a517c5ef0b3e13541774551859e11bc1738a5b11c61a9c35688d50c4612c42a882f88c4328bc3dd884d09be226416784d9113e11bc31088a30a7a14541278b090915301e33d867f0d022354319869509620484602c2f50aad300e45888c7138530064268bfd97ae18cc33f8b1e945f2134517862111461a0c58f46998c62231c31786b30c1e03441b682e71546238c1938a9b08160b4407b8a590d312cae3078bd6945f27ec5eb48f7836a28bc2be857b133e09fa310c6210bde138426d87bb109a226416780d11492221c5eb88f711c528be0da8b2a8c432244209816b01a2188444c8a2f0f7613844518bfd109928be3108899145e22425ffc8c9163d2a3e4fd86cd02362a3c22746219122136c26f88a3109a18843dd4a2f945e21325fec35712b2284a5fdc15d02192fe61d18bf7874a2fd601782e2819b1d5c1998816809301240668120977b14345de4bf386e60dd44604bf1820e24aa5f7c22103392fb6138827305812fae07b85fe97d316241d34939927217225a5c5e71246154a567c801159e2d2c4024929939624a42aa4b4b97d62fa440384d10ff620242d58b4a8d330b9c02a86990d7a1bac17d82fd153612d4168835b01ee07542ff4b4b8ffa1fdc3a38a491696200a5f5c2530b3a16ac5f4880709a21fec40480550a7a2eb432e860f0cee07fc3ed8b1903a61efc14a826115ad2eb637f87350aae179c1a78bac97d316ac5c287fa959f2b3c4004be397c6147c5f3c8cb0e46170a5f2c43b0bcd2f4e2e189290aa5238628881b50b86238413d4b4b85ce14645e885c317a60d4c1ad871b0af60dcc46a84b10a722512592c6b30e520ec459285e6871310442e287210db21aac38d82cf14262f6c5ea838d0a3a142c2bf837107121a7c5a581b70c052f8e28f8b1a97c313242628bdf848607a25eec3cf0b3d2f6e1678bd9891615ec1c64bd781a22d125eac36f08122f265e485c497a714645e885c3069e1c6c23386b3086a0ec25e8c519179f092c5234bcb88222f2c2e04bcd84ce0a2a5cbc33f06822d8457382fc970b015428882cf0b861c8439186930d561b6434a82fb05fe2dbc2498bb709162e5c01e82bb06a606dc2bd838d072210245c24bcb8e421aac1ca4a9d953a165a5e4c7210d560e325e3c41115212f1639389079192241a5e1c24713d92f061b88390977f2e8c4a24bbd88e22c6a5ddc34f08d52ee61af8556976f11c42454bb58d3a11cc2fe4bb3883e2a4a5d8c48303ca131a5d7cba30b8617242d685af083625125d6c43508c52eae4b488c705aa06dc50b4ba98e162e9e46d88ee974b143c2e14ba384a22e860b982b4973f015417d4b9d8836145c2e04b9b867e0d0c2264b99857a0ae41c64b97867e0d142a94b6f88e62dba593cb2716ae25125cac85b104e1d9c4a24b93965e16dc2988b46972305a45224b8f82e618025c6cb29023d2e2e23f84a8971308040c381fe970f07640ff4b29965207fa5c2c0c511812e0e289850509121a7c3018371018a0e425c0c86d00220024007870e8e9721443a54b7f954a0ec25bec52b0ba92b7656e8b7b8a5614c443280110012003c0094add912a2174297801100122b725bcc7d50a561f425bbc5b50b6e2b625bac0f5052d2dce0bb898496e31e1434e4b6f834a12325b6c26304ca06cc2ff490b921616525b5c16913092da60b7845296cf07e400c81fe96cb01540fe44038806113a5b1c039006e047a5b0c33f068a155a5afc32306420e525aec2c5058e163a5adc33f068611421aac355081e1132193c38f064e0e425acc0230bf6192221fcb53087d2d5e15e82b907212d56027817302412d4e1b783e7071d2d4621d80fc939b0db41b889cd01f92d3e1a283430bcd2d3615e82bf0dd92d2e0d2847307121bb25a3c7ab168d2d26398862509612d1e0048011001e1b3a5a2c169141d2bbe0b5841306ae2bba5a1cb050aad2d0632581d8967f10d459ec53d0bcd2cee07a811a96730dbc201838e966f14ec2828554966b21a42ee85d90a4e14bc2db8a6296671b3432d4b31891a07e423681d3098d2cbe2da85290bb51d2e004874a965b01540d882470402182c34089069657123c36f86dd0cee1abc13f857f140d2ca60e980f505392c9e01c803702392c1e58383c2964b0b9429b84c4959b14f45664b23835a254a517c0d1082628bc31888c714252c8632e860f16312c7e129890695eb168413385dd15f62bd41444b1d8a6214a456cc7c915b12c6e0d8848c9633099c10081ff033e074c14582990182) (ReplayFast.packedGroup 6 0x294a175c3570ff50b962d88c7a8597114436886c911921a4c16585370a7a202417282eb0f42094c15a42e58e92131c265847b05ca201c3fd82ed05f20f2c1678800870f0db41d842eb83c61f6a165c451081e1b2a05dc4af06aa167418f85e9101620143a387f70ffa10d455283d307961e043fd880102ee0d5c28286fd05d60b2416788070596202423d84a3094e140c60885cd0b96154c1be83ff0716163c02a80bb03261e840e587f885970b2c3fe87f70e8e0c7c40284af0bd2202c0bb85050dfa0d5c39886f30716235417984b108ea2b8a175c7fd0fee1d1c18f8805095e17a44058355154a1fec1e5880107a61e040bb85050dfa0d5c21c82eb159a0e1c207c6950e610e1e1ab81770e8e1fdc3fe86cb08a6180430c840f0c9619142d884750fb60e1c25988d50de61cc21c3c63503a6075c14d818d01ea16041c3811a95eb235434842eb8ffa1fdc3a386fd06ae10ec17582f90d261bdc398c24f0aad1bf61ab843b0a7a14ec1758ae3081e0b2c2298c1f05f114161ab817704ae01441c585e50aad0e2e37f86f70dfa183c34986cd071604821aac7fb095e0c7c40285e9101616941aa880909a2201c26c87a104a60d5c4cd84af063e20142f4880b0b4a0d5440484d1100e13643d0850506ae1bf4366817108a1141612987470fee1ff42f28c570dfe1bd437b88c912d21a4c282851382f20ad2282c357177a31e21aac4af0fb60c7c2f485a5101620143ff87490e8e1fdc3fe84ad0a7a0bbc1aa8435154a30341e283bf1002041c085858d0f020a5456681d30f42137c0f08807010e144c23782cf01122b8c25985050dc625a45db43558e9212b4177853d06ae1d1c3fb87fd0e62179c2d885b318fe15d44a28513100e137c3d0825318ae2bd437e82e70d9a200c228835502ee2dfa63fc17904ae2d0c22847318e661cc4366869508a20acc2ab4c7d86ee0e8a289c35708de144c16689b312d6122a63dc5b3128931e621d8ae305d60b3417c4c778af612c263ac4810b1d31ce07483a7005204ca638c42707492fc62d985e696ff1e045f88800895f12bc4058b7f0f020c7c63887bf184f20140bb88d10b421e8426d87fb00aa091c40381b1184d31c63fd8b7f0f020c7c4028177095e202c2d088d109b61e844038055036a31aa637c57b092131b646a84b098d7091c5194c6989b6128c1978c678ae615a411e854c98cb091c15a4c63836a273a5bfc7fb095e202c5bf8c6195a220225bfcb7f11b220025bfc4af10162dfc4038c5f89b6168262ec99118b300c41704b7f859e0c7c257880b0b4623441e987a110060b9c1b68b7f03e711bc0f94aa988a21b1436886b30cee0ec42bf827c895f093c18f88050ff60d5c25787a118b21e0455485570de6235462d88090b42168c26f83d3100e28fc4014aa9895e1e845548c5b89b2168262cc31f100a1fec1ab84af0f4205dc60c85a109b22aa42ab4af595ea155a62bc3570aad315628a8554960b03ac15649f38b6e109c2ec44af863e20143a387f70ffa2c1425787810b42168c46c83d310021fec40183570a2a142428d841302e2201c22984d10d8a1b2440486b30d260b9c4f98a8700a62512629c8c7071d2bb637f88c915ed12be129831f100a05dc60c831f100a05dc5828253056a19fc34086570d2614544038c510ff60d5c02a855715da07fc4f984af1011314626887fb10120d5c02a855703fe12bc4f94c1b82ee094c60d4b0584a60c7c40287fb06ae156437f88c9160a1e04614c17705692c1618f880504a62364582880095ff14f44d98af58dc212c20f9c6b50d7225a43118625091e0bec0f984b494b712c437486e50d761cbc1d888f78aee2f9234cc5b50bad174e16788f6863f17ac2d0831f0a0617ac5248803189220042e98c29100e1a6440487fb12eb11bc1b68a5b059e1004245897507191a662f58c29100e13642d187fb0f420f6c167878118a223dc3df8af50fb5174e2f58c491002174c40484d109b2168c3fd88070f420f6c167878103622bfa2e9c31f0ba6312440085eb1492200c28187fb14b6201c29584df10161e8434c8a0d0f011a663a387f70ffa1a6252dc2e706da11bc1678a5b09161b5436e86b30d2e0ed41d882f905f610d41a7811708c20f6c3c04c498bd630f234cc69917ad280e33b88e4863f17ac18f8c3d10010c7e5018c49063d23de06b88f69897057c224431f988a17ac40387ff1492200c1b685a307b61e043fd82cf18a217542c385b70b6a29ac18f8c4b0722281c060828b0f7d312e16785eb1492200c1b687470fee1ff4358860f18a6312c4044c538d5a232c31186a711aa1acc23782e709160ec425889c509de2aba628c7fb0bd6292440188070802313435880d10c1e312c5eb88090f421544270880a989f1bb43364c498bd6280c2d0819f100e17ac2d183db0f021fec1678aff9492200c1b68c4915fd31361b683851155312635886ad0c1e232c6258c491011312e26c85a30ff61e841ed8bd70f013126237848f059e1fea620cb1f1015280e2f587ff18522314501880118821e8426f84a503920ab2501c5eb0ffe23141ea842b0baa161450183a3093e167a620cc411016311e26d8c458bd61682620cc410f02310e2f58a0c98832ff43fd4c3f81ca03b43fc4c3d87aa168a61dc0f50231303e58f8c0f0aa92c16209835702e22c1261cc2e71201))) (q (q (ReplayFast.packedGroup 6 0x2a9440285ef101602ec4078a7f10020db42d58aeb0f021d1c3fb87fd177a1efc06b8bbf1396293439387210812106c33b86ab15ae281c131826505a2180c34f853b186f093c4944bbf817614644074bbd85ea2a9440285ef101602ec4078bbd0f4229fc40085ab120a1d2440481d30a7a0b9c25b8ba70dc52ef653f88010176203c55288050bde202c57587810e8e1fdc3fe825300aa2ef43df826716420a5439381d3119e2d225decaa5100a17bc4058a7f100202ec4078aeb0f021d1c3fb87fd12de322c0cf8727186e2d2253fc7fb154a20141ea85ef10160bd457587810b4a29fc3d0825300aa2efc3df8267052a074c5de81fe977f2a9440285ef10161fec17a80bb101e29fc3d08c8715d61e043a387f70ffa322c3938c591396145c5df89450cfe033c3198b5494ff02ec40784d909be202453f88069917197430788c9154a20142f7880b05ea2bac3c087470fee1ff41298055174630745c4861903662fac2fd80c3023932260608282990f2a9440283d50176203c55288050b5617bc40582f515d61e042d287fb1872202426888070a22272c3938c8709b21e82643c65d04a601545908a730f7d30e61b9843d0a7a30e263dc2c907512a9605d880f08322a9262cc50718b131e63ef894518b316b42e14c138a7625125e7c283158e09f2552c44b05ea0eb457587810176203c55281770b5624c649885c495ff19dc13d4aa98176203c2d58c130e3b1c742e24a0f804a00b4109469386ae24bc55486c50d921acc34983b7022e0bf24d9c0bb101e144426c88090ff611bc1ab82e715fd251e1ab89b28e93099c14a459d89b2132a17ac7fb0176203c4a3880b0b562bac3c085ef100a05dc40187470ffa1d242ce83cb100210442e2871b0e4e1c9446a88c90c1e1b3415a8453089e091404b85e50c0218a450787a1179e011c17a88ad042a2024629c1d3096d2f3e5e78120941f01545078bcf823e031407e47498ff602ec4078947101616ac57587810bde20140bb88030ffe1d243a387f70ffa16945e784e109b6202417787a1100e141402a838901ea200408f837711f618bc3198b07086a1ca433f86c907ca179c2288ba30a7e0d444a24b6d819e29b409086310c6622c433f828317462db25eac50b13952eb65478724928f251c4014b8598a61b1a4d2c511148d251e4d28947159e20125a4c5ab139617145ce850708122efa4b7c96f1839251e4d28aeb0f0216940bb80bb101e0f2c3fd880106ae10444a386c711b614642e44acf879e16924d2c0bb101e16ac3a489a505de134426c84bf100e1e845a48294934b2bac3c0859d0176203c2d5854f0bea31e40848b85052a09842c6826704e20efc3df87f9086a116422b8acf0f42136426f8809100e14f428885e7134a272a567c0bb101e2b3c47083a305be201a5c2caeb0f02167405d880f0b56153c2fa8c79021203d43fd81d3170a200447d837708b2115c1d183a5018200bc3fc81dd03ca1e84404805504a614f408e860f17592e1605d880f170a1e8426c84df1012201c28889cb176f1b6c5124b858176203c2d58055170a094c0ff88070caa196c32e84d111b627ec40485c5023e14f4200816717592d26130826718b12bae05d880f15d617bc1ed880b0b4a16ac63d8aeb0bde202c1ed85a50ff602ec40785ab0e8e1fdc3fe8bb710120b9c29e8a7f100e137c3d082531252141c28b8ae7155e24042f3857b16912b9e029835b190a2b9c2ab4a7f8a2228fc53f89ca976f2bac2f7880b07b616943fd80bb101e16ac3a387f70ffa134426c88070f42144412989cb1252291c38d87210a760d6c1a986b30db22abc4a2837307620ecc17880f517aa124c5408bb710012bae05d880f15d60f6440083d318a21fea054c0a901f1321617382fc98a3200c1b6880508222a942d585c50e361c8439286b30d561b34556838c95d720143ff87490b4a2bac0838bcf05de14125e7c0bb101e135426884d910161fec40387a106ae14441298c51148d2bae2d280bb101e2bac40484d509a2136440587fb100e1e842888c51100a0d5c05d8bcf101d314605d85ab101d2bae62880bb101e16ac40588050176203c3fd83570832171439286cd15d5314640185a5100a045405d880f0fee1ff426d8aa50ff6201c173846f190a12d420c82e70b56171438d86b318a20eda642c6e30dd2236c35d89cb150e0edc1d8850b0a3a1a741ba8c838c5203e2640c4d50b4931fe0da81f8947b14f451e4c7b9006041c63ccc790786163414b4c798176203c3a482ef097e134426c829913ee201c3d0826118b323843df4a3f8a7a28fa628c0f50fb631060e9829a987f1a0434a867f0d26195c26f87a104a6314261bc6810d2a19f446d867b0e52094c05d880f0e8e1fdc3fe85ab13961714281832d0a0e14444038b01101214f42ab85e707ce25141ad87fa977b195c33f865511b602ec4078bbd100a304620c86ee977b0f542d185ef18812ede0cf81b50f7e30fc5e64b7f8592122a566c53d12512a0613881e50539294e2ec855d0bb5250e61683b6925f0d5c22846fd87860efc0b280b3021917360678c368b97250c3684581856a24dc228450587862a042c68abc895f2c04207cc5909450d562c58296863f095c15a42cb8776132205dc4af06aa167418f85e91016201405d817105950bae497838c85970bac165438b84c2) (ReplayFast.packedGroup 6 0x1c843774d0d8a22273a5c2cb85089d342e28885ab0b8214f4684c71b11ef235456446e9887614f456486e90dca1aec39788f70765341e155880c82c305840874d0581a6012c090493d879224f2681c26f052d34060988025026933fe25f82ee87731acc21e80f9077133f613882c299df003400281ce813b084404e821285db078c26c8cef052a0a6c2c5804105da132267dc0dd019e1e32676c04505d913062608cec99f310ec67bc17119eb16ac679c4191261167613982948777078c26c859d098e0eec2c5829899e3231c4b48a1699df13642d281e319da0eec14d4ced83c633ae26c8ce98992162c14a4ce785d61132672c26f08f613442648af9098a07942dd84f509fe163c58084a3055202f401882c499c713642d24a5b85ce10ec52d85750af62402670c377079210ac5fc4cdf90d214a42988a6299bb21a4297852714c5336e2dc85bd170125960e2896499b3003c00480ee99af06b43cf4a5594aa170266ac3910af6122a669c48917060dbc1c84cd18afa1b5e36b8598999f101c21c844e976b11c45da4ccd820e0f344954a5d94ba262a665c69d184710346114c8d850609ec06380d90af2098c4db85fd0b8610342108c8c999307e44c685988d1317e434482d6998f22dc4e54cc5936e09ea36bc6d70919330e2098a76997f04dc0ae8132997b078c10a8137026605744eb4977874a0e8c06082c912ee0a0a501ccbf03761fec50187470fee32bc38a870b0cee25a413d8283091e123413182650182037406780d905920b342fe88010f0215e465787130d9a1c2c46d87090e521d1c3fb87fd197a20140b88cc10802101c1d5869d079a13bc5f288029983114c04b8600997f06ec05d880d140628e44028caf0e2a1c2c33b896911b609ec141848f0182037406782c910021e0465ec3d70756100421589b7101d32ee3258600940715f405d880d0b2a280c38a4cb9818e09f265bc27b196b15f42474cb3899e2662658c1b5092532be05d8595101932b62a18481098d32ae04780910ab125f64be85c2995302440468450994f0f2c2d24ca5830e09ea651c37707960e925d2c5ad174932862918944993f0ad433e88db08221bba64ec51f100d260646d88c70822260452b4c9b8a7e25123efc2570a2e1f7a64cc6b3076d325e0b2810c987f09f461f85c4992b05dc208844e99270ddc1e58c0d12561bf40b283a519230fbc2234bdd8bde2f72645c0c501aa17ea643c4091289314646d86548d2716bc54386930b89309e26f85a4984716bc2e24c1b8b8a170c19684050d3902ee05d87da977f1b8c463838c975f06d416788cd07112cae26885a49367094428948ab8bde24fa356c46f17c51a4e46d86b4886f10dc4a242f58c4a1ab205dc2f50d261efc45585a30176200446c83d5184e1e0205dc0bb101e0bd43fd85a313661e041e983db18a126ce17a86930f7e22ac62f88070b421fec16784d5101211bc2d189b30d621b7c645848f01822aa60cf8bcc93670bd445588d10f422cac3fd48ab91561fea4bec575091522ae40588ab0f4225f43c08055177e1a4c3df82f50b4602ec40787470fee1ff44d9819f0496306c60e88051642195c1ea87270cfe2ebc40049b38d261efc57d80bb055d25f605d880f0a3202ec40782f50b460f6c40287fb11b220041ab841111561e84125897c91571a4c3df82f518b620242d087fb191e201c05d880f0a2222ac4008a250db21c8436e86af0daa1acc16785a304ce322c0608bcd040e308c14c85c301ea04242bb880305ce0ed2455c2f5191e201c2d085a312920f5440189b310091a4e17a88ab0f42234434948ab91561a4e349880a91570bd4455880111b21e0405d880f190e20140bb8c9108322aa2648c2f5115620043fd88d90f02321c402817700aa167c26d8807036a033c5214c8785ea22ac40087fb11b21e0402a83d50b3e136c40381b518c3033c0b48a4394860a0a61fc0c108020e925e5c28304f62ef606987849693186430085fb0f0a030c13e4a738a2206d45398655116225a44b7cabf04f51a4e455880105ea168c4a485a111b20f5440187810ff620140bb835712de094c3d08c5b10120b9c21d869292df05dc05d880f056a1a0461f8695100e14442ac48ab8176203c5de88ab07a60f3c5e548ab977a321c1ed878105ea22ac4038c8f0f421fec4018c61101602ec40787470fee1ff402a80d712de2d2408e81a303662d545f54c8f89be1682643c7fb01763144407497d92fa17225e5c781100a25d62088a7891571fec05d880f18c2202c2888bbd059e25d41e983cf0f02201406b88ab0aee2f2a4bacc61101602ec4078511177a0bd4401836d115620141ed87810ba61e8462d897491570b3c2888487070a104445586ad0d56232c390848b0aea1702630cbbd070a0bd405d880f0e8e1fdc3fe8c870f020f4c1ed87fb100620141b6841118be201c45586a70d5a1acc31188cb18c20b3c1738a25150e271428e850b1289321e05d880f190e29e606b8a790e4e1c8433b86ab14a129e606b89b70b8a2b5c2bb8a78991b142c34e4c8b8176203c4718395100610441e788048973074c25c4c878176107c4074be788021bba5a4c6310c66236c33f8b48977b0bd42d14aeb8db22baa4bac97510112bae39089ca954b06d424988cd17cd29fe33b81bb13d10bd617a87fa949b267c14142f585ea)) (q (ReplayFast.packedGroup 6 0x1e2c25381770b16376e0238b75023d01963f28005069201fc1a58d4b184e2154174885107b201926eac50313961c6c35983490696063c0e586bf0fca20f40f18d4b04e6218442a843b05ce2dd41db46d790ca0c5418586d70a6a37540e181cb0d7e16743f24dd5862a0c2c29a84dd1bb637544344ddb90da375e2818cc68daf21946ef886103320c4c18a8add0337066c3ff4667833e06ec57d87c88ae30a6405986be8337140c2b885b903361f24119c2690545066e23782330bd2066c43445718a06173c15587c9046706ec4688ddd10d1066e0dd86d6833321941898085062a08646eb8add044a088c60481990322066c2818ddb0f5606c4119868710c2273c4b4870b010a01fc1a3834d04ba15c42f4859510d1157612e870c84671eac2dc8503062a15746f08861107a199c2ec823318c628943e4885115f63682119c6df0cd606c412382328ccf0aac3e48c630cce374a6f0c349069a13326edcddb10c2377e26b86869bbb261c4e74ddb9bb628b44344ddb801a16e428185950e1625a44e781bb0f920aac1528313010605126ebc50310ca0c54185886d0a6a375c6ecccc710d1375e18a8085044630240c8850300fe0d1c1a684db1bae1eac12e82470ae224e62f7885902e2106449c4dd789b637561088561191d374e12381ad0465374646e89ca9b9f24542c94dcd8a7a373458487ce9b9b14f46b68b09849e2c226b5c8931ad62222584c5151612355a6e5cca719d937261e78cec9b8f23744c54dc58a7a370e2ca889c944f01540ff8a270239370633988bd11961c844f74dbf93e236b26dec7210afa1b642464dbb87b6118a5ccc23d0a9118465cc80cb0bf517e62fc861096832d043004cc7998e16526dcc53d1a4536de44b88a10a2222926dac7d504a61e726d9c357134936c63d88253111936be3be87c515be1e726d6cced0999368e3d887a70f5e368c3da4dab8a22124a6d4c0cf02d2254a6d3c3d319d936962eb83370bb129a60298a689b4725643db49b79162236c4db827c88670c442194da1884e10bc58a4cd38c022eae06c878484ff035c6058cd304fd035606a8baa9b3f031456d40ff859e03fa6cec2df0ea5366e45b898a9b3306e43c24d978a3e06c445a4d95838a0a326c9c7ed07121f8252ac8c711b629526c8c52509491a6e27d869a9b1f187431580fc9b1b079413882949b17015408f4bbd9162236c141827b177a306a6c4c41f06da292a2e3c3db141a17bc07580e701c2099c5958d870e1e1c6436186d30b562a6420f82cf0b8d361e0f282949b0b06cc0d185fc998314b42928b808dfb11bc4c38b1a821b0ddc47d86fd02ca34dc002810c819b033466d48c38d621b7c1c888c3091d31a61ed85a697df16ec27d82a895cf1624251425584aa2b9a4b6c52d18d103fe0d8896c8017002c07f49cd857a27321ddc4d907751d860058760927b0ddc49e4aad890a2fba343c349069a132a174c4110b56171438d872917ca1acc1b6843b07621c84355838d0e4a1b3455689c7068a00e4227844d012a180434382e90642185c350853d06c131e612b8c7887730dcc1dc4cbd96b6330261cc4d719792bc61a18af098270d146094437868610da5f5c03917d52abe1a18aae95c70d0c571468985721a222d9c5b318712fce15e8bf2939b00e44e648198e762062517c045145d28c623d8a3097df09d45f7414186fe0502659c52b19652dee2948b7a94d71ffc5354a6390d2298a67fc04319fd336e2dd8cda85df0114177480d817620326c1c19703d5360612981f89aff047c51381f685eb11bc1b682e7059e12d417a83908dbb0b9c1b6846f059e123c36a86dd0d661a5c35783b505f60e4407a80471afb03040994d7b8dd619740fc4d7981ce35de0e3828a9aeb32fc089409b8136019a2d3c4e10bde169a6b9c2ab0bb135c62118429002135be16981bf091d23e647c811a9adb1f144ac87cc9ad721144ac887e954b14445524d6990f20ddc442476184ee003400287609acf0b9c63bc6b311aa31dc1da4d6584e61c126b1c1e3182d35863ba805f05de352c3824c1789a6305a5c9c5dd172617626afc5290bad334e0d58cd28523163414883c69abb072c16f84aa895f11ec2628af9062213d42574d5b813a01941094d5984de078414a4d57837614544e74d5580be085a6a9cc0d160e0c3c1f78ca317ea0e8a4acc53d14b505ae0b5841312b235460688a189a9f0b8c1d4491392262d726a6c0c11709352e1bf8109078d0096012821687770eec2d24b6986b22da26a4c9451a8f0d642284d4588de25c260dcbd51835350e2d585e69a830e0c2c74d3f81a215422e3c5c70e421aac36c8bd89a7b0dec69d858d051534ee0e081c7058934e646d84010b9134de1d383a506660b8a585c6f50aea2c2a509c46f059e1aac36c8a13091e03040cf828a9a6b30b41da4d338422009c10a4a0584e22812698c58907511b8637085549a5f078c14c4d2d834e17f2695c5191395058605c81609a5314f428885550de6349e14a88d503a62b22692c1cb042d2e160b884131709259e13589669a4714444944d2184be085a68fc0d11a29347615580ba9a3716e413482ab0549346644885e91119345e0bb8cf294eb236c53a4d15883e292a686c87b0bd221da374cb110dd12bae2888aeb1a191ba65ba86e89a270e941d180e50581344635989c69a1f) (q (ReplayFast.packedGroup 6 0x21b41a3834b1b521e2c391867f0e420ad43acc16702e221645f38dba8e470d343e480650cae22f43918d808ae30d343e480b910da019440a8755067a06d42888dc1191a36f413d40b9869a1f2405c80650bd621640b88253056a19f433f88b10cae15c4430807f10ba06d463f872384f61f940e98261052915c603280b90bd621641a687c902e2094c15a86810d2a14f42ab835d18ae1d5419e81ad12a636a4519860101b2184c02c434d8ae20d3454b886c869b01941a6886104a602e43ac8af310ba14644938b1f0f1624d4428841f0b922494391493581d624d2493c92700c924d61ec893314ce24d40e281cd17a30dec1624af380ca0d3443082531b710d362b8834d1a3a21b21a6c07f10ba06c4032851504a60d241a685ab0b862f8c5e887270e4211b432e86d9099a124c0e981fb05ee20f22b8c1f1010a2bcc03f87e504ce2bec4b28289039a15c2579c1f10fca099c5794ddf86da10ec5c2457183d615c26a0c0e7051d339e29e824b0a2502e63f280b90f9201941298ce70f1605a415a867f0c66195c58c80551079339e0328a0d11b22164428883d02e2104c1ab85cb08a530c60cf8a3293770b3c288838d1376170235fc41319cd066e0cb81e881731f942c8880d04de02140f8819b095a1afc43680b91b060a52539c25310cb06b46d446bf80ca094c0cd853d0a271464494419b80ca094c40a8755067a218403f885d033616ac552851114e62384523801b0f0a0244300419b90c201fc42e81b500ca1f94129859106260c2c406826f19b636a43c588d90b42168c14a829707a612ec0808d4080ff134435f406598622174289859100ca21941a3834d00fe13842b68569048a17a42f7886d10b2147c4c585ab0e3627b43f2880d11aa1e2c6ef826f10c20a5414b81d3020e066c42a407f80fe37944364de9859e0db421d82e703e60ec26f3c05518c1159e07a83b680ff144c0328865010a01fc1a3834d1bce13542b34de7986221743d588611a9311bc6a44de58a260194432808500fe0d1c1a685e904ba15ba6a4c5ab17c530c603f806510ca0d1c1a6851309b615b4042825d10ca144c1a6834700ca136c2b485ef10b217a4436856d048a0c2c6a487c903923794252878b0b1630a4145867d018230c44c088509a932194289834d068e019426d85690bd221b42b685ef10b209146f3885106920d2c6068855087616ac40a8755067a16941ec883d0f1605dc61489ed12621a0c2878523080a1b346a44de792ea0ba43c5885507a616926f2c1c9094a12ac2c589331bd20a2a642c1c9132d159e12e856c8a27159c3c5834d068e019443285130ada09145b58868958f2b1c4f445678ace21b41a6834700ca2194289856d10d2021403f8de51bce0f5c1e8885504ba20f4428834d068e0194432856d048a32126f4c0e705c1321640a8755067a165c54989850e161c4c20d840911b61a5c5d287e5128a023404a8ddf190a21826efc1e31bbd379e4368245068e0d2c54989850802059c2314de58ace0d341a3806510ca144c2f9856894eb165c53a870a9bc706b4141466784ce0a222b3c8690a2621941a6834700ca15a42f6856d10b2091451c451390d2199c436851300ca21942f68313062a0c2c2ca8715119229ac2dc88bf10a2159c20085d7055629dc3e44567868e01941a688650bda159c2b74de1812e2512289c8690b26144c38a49e784d20214041831505460a9411189e703220a326ecc2471471144e42c866710da21a443285130f9223240b88313010a0c5418582b5048e1eac53585b9055609a415189670445366e15582888a27216440a8755067a165438a870b119219dc32e89691b3621740dd827b050615f424780210f0a180412685129b3720543aa833d09ba1eac41e81ad11ce091c51d820102f201343c286008ccf21a433385ab10ca366c3d584dd10ba147c45d4d9b8b56165438588db0b8a366c20f88509b3716542d5870b11b617142008859048e165438a88c9068e0d2c15a816708c60f5c5b5878a8acf0d1c1a582450ace0ad40b38466927305e4302470d80620b8a333c44b0b7e01944328347069a17cc2b78869010a01fc2ae885d09ba09722aecd9b0b25066620c8a9280cb0c4c281819910d201945bd8cc710d901960cc806510ba06c4434885d0a060d241a682470b2a377438a870b10c219744b481f91636074c23684cc8a6b10ac230419980ca140c4328313062a066442e8add1982136c0f8808500fe097412389390e190666032819910ca0c5418584870a6a157426a86670fc92bce57d8289005a2bca36bc9691449199e2c881f1101a02e613785b90626021404182a9028a02e400681eb053915762438315061614d42f481f1010a01fc2ae45cf85ce21520cdcd45107901963d586d700ca21a40cd850306260c546ec886d15ba173c3f281e30cce37744304dd98a0637626eac24d1289066e43286d700ca21a40cc850306260c540cd885d15ba331c660419b8a060c5418584870a6a066c3e481bb1bba21840f187e48337375426b819a9bab1c341018dd5069202141a6858b04ce09ac26281ee9bab0a1c54bc2ab0ffd019636b819910ca0c4c18a806510da2b742f48c5b0337066c43046bf86920d3454b4065862a0c2c2df853509c2140c64789cb0ac217bc39388590c1e375410b80650fca077435f80610052) (ReplayFast.packedGroup 6 0x6b471c4e3b8a5628c271cc17101ba254a05fc37f021202fc0b18d4a9c6f07040e387049c6b0a2c0e38d369c6716942d184d50be92166139837f0212216405f4e2592ce0a24712828698eb16d463a4e178906385a718c5e90b4138be07280ed16b937c617d89c500ad27c62c581e313e237c2716c0dd170938ae2178e1f8012004470f4e29805e12a2713c03b1681274e16f89d29c4b00b43824e23992e361c3824e218a5a14945314e1f801e1c1a456c8c5115938762b48e1b814615aa70cc42914c5385e0f284c8933b07744ce4e158f863592709c05d026d38461298c569c1f078c083829a9c1b078c14d49f189a627d222cc3db19c6041c2d285a305de288c1e2858d08b227c410581349c17041c2828e098b4a13641774e078c1607fa639c10718e6329a702c5ef1049380e1e985a2897f141425f829a98e70ddc6668c73097e33f44f84e01820e0bbc2824dff9aca2662380cc970e021c12032c42300c937f64fd811a9bf725d43bc4df98a5212a26fbc58b03c613246998cfc9beb134c23d89df1be2163a6f9c42f1b7537c60f18cfd182d37be0f080869bdb35942534deb86fe163a67ec27319f9019621483c900ca002400782c311f537961e48d6518f93706004800f00221be20b5c42b06ee0f242c7816b18f936ee007800900221c5a6b8c009039d359616f82db063a003c00882c09aa3003c00880090dcd350623f858e9a4f370413d4cd9885a10945314cd38c1e03d408f4c9784e23592022c041008a0f0a622c04100860a6a61cc889144a222a5fac0c102352efe6ed821695df063c0f44ac5849e30a24f3c245069e15ca4ebc42b077527261bc8b46821b0ddc08683c289370eac24d85d49343325c1df406580ca35c24b5c06519b11416032850491d7019461c48c580ca275a004c0650011003e032800e80170194005401180ca0042436c065134121a603289c8830701940c1486180ca231242ec06511d5021e032808690b3058c1e0485589220b241d5485181ae287241ec47b05b6163c2dd85bd14c520561d1802f07491306213842f14c50eee1d183a513222fd2165c1e30776136413784c1059514d60f18535052919be127866f15ad1ffe26c87a687ef0fdc2c746718ce209ea3f2c04309911f260cf8b0085970b2c14c478b81ea340a3aac4db17b91afe2dc880c8d0f24f401780ee8a6b09bc406434b962231fa1a3c8a511220f3c44343238bde168a185c829109105ae1d2802f17d902e6227832308a1020e1678a0680ff2274270889a80cb019443480b90b350196041886d068e0d2c18588590bd6019442883d50a690196041886d061621642f5807f18b621840b5830b10b201940418c4510d90196343878b00fe019426f885d1a7e20f2343c08310da17ac03f8065068e0d2c1ed892d18b6118441e84df10c2100421582e710ba214451e82cf06da2efa18ac357059e0db435f430b862a0c2a1a4c4d912650c560b5831500c905ae032808310da01fc1a4834b10aa3034428816b07a6168c61385a5107a17ac42e84d910b2218419ec3570a7a1454512896b0aa506262f58a4882d721540b58065061614f4041886d0bd6216441e878b06920d2c606885100ca093c577416b8f16292442c883d00ca0d5c1a4834b181a214403f8c8f02d6217205cc18910d202e4185c8610d0e1f9205cc7e5010621b40c48869061602e442a8c4306791cc62f585a2867b019442c831592b220f2185c18910d2019429e808310da1c4434a878b061617ac42c883d00ca0d5c398430b831221a4032870b118e1c2446a807f06920d2c647885d147a20f41738855181a29244288d5110b106260c487c9067a1f94041886d00ca153c03f83150616099c3ff8cdb0556176c14381c90a650cf60c487c90ffe020c43682ab0616336c4f3418983121c54464883d067a019412782b51472059c0b48859158a0f5c3c5433d810621b40328401085621640b88a6483131c5442886771192019440a8755067a093c06e82b504fa0a0c0b6818904ca06e42ff4ccb84ae2e82646c26f14152ffe0bc831e9757074c579c0f505351eae0e38d4080ff01fc3d54ab78a7a144e1278512924f0b9c1d840838ffe1f94137808310c2019429e892710ba14444e58d270e35249e041886100ca14f42df807f0f56153c49389cb0e361c8448a859510d2323c61382970bea0f3c07a883d1ace2152041c06500fe1eac1a481e30d0e305c434808310b91a1e03f87ab03c613643434a978a2e10842e440838a22331a03fc07f0106249e28c806480ff01fc4348cc701051d6621d89c6810721b404187e486272ffc38a408581d6199a041c31506260c2c53585b904de1d6415182a5062a0c4c0428083028a0034111492597560a0a3acc31506260c2c535807f10d2019412988150eaa0cf415587c9035a165438a88c90cee0ad414188e702da334a391cd850f0a032c13e45cf8aee2cf22e5c1770ae3094c2e5892e869b0dac1d941d998fe2dbc0ec40b986920d2c1e98ab680ff1d6437288bd069a1f2439181b300ca15c442e807f10c2094c05c886d0b2220543aa833d0a7a1f94494880d04de141c28b85cf0f162c7c067867d04fa236c3c28cca8b9f01fc4308295052e074c08384b70b9e20f23acc06504a602e44368347069619fc3908b1f056a1d643c54723869a1f2403282530172))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac1338bc71416221a6a6c1eb04ce3764755843b06da341c6a682889d57099c72eca0b1109344613382ab05120a1c09389f7031e39f20f5c1eb01fe344472e87ce9c87107c7214e5d911e2034445884307a621f417383d910e2293c3d84d1183d603fc68887d70fa61e741e983d90f9a1f146b687cb08760db417387d50762394c62f85e905d21f62729c7cb0fa207ce16781f29a2307ac7298d10949f09bc12381ad052e0a5407a81d3149e2a6a688cd111d560f4c1ec8e5d1d493ab62d5843b0dde24c4349872502f21b344a2835108993aae43c88a5079a3a9e67c8884949f293c0fc4d11870a3a9c1e98e4d1d4e34444064ea985d2227a688c26f07a618441c282e91a2118463af8853103e210444384110c221bba753c86710661dcc3dc88a508221bbc42586118e421c9435586cd16d2390430c8601034606cc6c2861106e2295a729c1eb01fe394c3dc87b507a60f643d78da30f4e1eb421d836d05ce17a41d88c5f0d6a1ecc4b4846f059e2a842474e5383d638e475383d307b23a94427875b1036394c41f4ea790ce20cc3b9887910960f34729888494a322c44638a509d4b22141ec886e9d4709bc1518ea1852a360e11f8d8299070dd464186009d3f0aec15e881f08760ec2749c5db0bb214ac2fb4c9985ce32620f5ce931ce9065e0cb81ea9d273a4c07f8dd90f6a3a763d487a30e761ebc0b8843b0b2a1c4c3d386cd02de296c45380b919353a6e01c803d076d3a663e68cc310dd3a5e12682b49d2b1c4c3668b9b0e121acc21d8a35138e113c05481790c521802749c3cd1bb21e7466187ac9d031c544648e64832f0a740cb82a29cb31efc71dccc3100107ae14e82a3047e07aa07fce3b04ce240c07f8e810f62165471d8e590ec6208c42b87150e16232446d8e891d232244747c5ab0b861714746c32d1d17308c5d28c650d3e05b43024e898cce3a1e15588049d0303fc74085949d0b33e43d74cf382e233ca740c0ff1c761c2c46d8e811bb23a0e60887ba8eb3221c3ac887a9d031c544648919024e199c15581711cff31943d04e7d84ce0a4c15585b90cce39ee07080e716b9393672687ba9cf3392c4024e3b9c7639e43df81e31c9539e60f18e0f19da305c14a826f1cef280c4034d478876078c2f38537052a162c6d6416f82de351a71dc0ff1c7639d63e7885710461d8c3d88e738b2e1c5433b8e6d1cde39c44c2825184a21802738c16d0c0139be6c289249cdb099406388b29cd703746f140af815203e405788b2870f10ec1c34ae986822ba2734c039007a2a6c3af4e6784ca03e271dc0ff1c7637640cc87ba9c7703fc73180ff0b2e1c5433b88c91cca1ea43d1873b02e22614126824f0c021edc492819f1c762a82492c92504f539961238af69cc737643ce4e61866614d25e3c5ab178d14d6659852b05c200c451840ff8a6a099c07f81e319d627dc08081271cbf38dc14540ff8a6a03fc447817104ce397c43c83cd01d60a24442843b1a0e33d44524e5f84ce396e1c28a0b07b90e2607080e70e0903fe07f84d50b422b4c1ec8da707a60e2443e884310e222441b685ab083e171439086ab071a0b24167888908f626642ad84c48713369c56983d907a6396c1c4886f1cbb33e443d438987a60bac3af8853103e1ebc1c4884085d710ec1b682e9109a22640b88413059e0bac2274e5b89aa168470b8267052611ec262855b160226640e682c11377040448c40ff9b4e0f6425783d304ce03fc43e884310e22224446836d1cb20a2468e88910b56107c4dd4e5981c2039c093871703ca27da07fc3d907a6099c07f8841107e10ec1b6817108262e1422780c10d8e0a2446d8d1d0dde213207fcda707b212bc1e980ff10de1eb443b88730876094c1ab899b82e224bc3658695133503fe6d383d9095e0f4c72b8e5901fe1d7c429881f0f5e0e26443887f0b560e2272cc2671a3a0a2272bc127123115c636d849281ff0ba43dd88a301fe226229ac5350ae1392e137829499d3078c26b8ce89c7b1aac3648a28973313242658481173133ae0f18da719d515c671e8e4b07b215c43e787cd0f9610ec0b88413089e1b1435989c701ea340c3df457187b2369c2b8887d0f62210c438836d01ba2934444893b095e17a44488baf8b563622526c1b5059e29322b8c3d91b4e39442b88cf9175d15c61ec872d15a615c2396c8871c9e21ea2b8c3d91ca2369c257872d10de20fc43b843b02e215c2396c72d1c9e2102396c3d90e5a394272ace4f10fd1cb65508e55059e1cb44668b4f01fe220c417876f1ca5395643f885b0ece209c729c43b1c9139463d787ad1c9f10ec7224e4d8f5e0ba43d643098612179a396c7350e5a19dc4b48cb69c7f03fc3e844af89a212ba688c43b106e1ddc435887b1a2219ec3598b75138d3446123843b056a05e414b8e3f01ea34425d7c5ab0ebe214c40f884110de10445d785c510fe1c9423d84d1127612bc36684c516d2156c3e48e409c97223c71e88850fae1ee4425843b0ee620cc4338e4982e2091c0d682b512a619f434180d911621b3447384510f0a0d643004e478fae21e4722c36d1c5938fe0d6866d1c7e239a5f1c1ad17c6147c2be8d269647091c5914e4381ba16ac54a857f149539062d584110b8a1c9c33b827b1c7f0a0c055826301be17fa71ec3d30f720f4c3eb83d3111e0f3443c8e39848e) (ReplayFast.packedGroup 6 0x22120f5c34f08a504ae21c8402824f38e43dc40ff8b1a33f451140f395ea0bea05fc1eb01fe02fc1e983d9024e222c43e884310e21d944b980f313ee074c0958ec5179904ae0cf81c9111211bc16788d71a8903ce0f580bf024e03fc445876507a621f41ec887110860b9c3e7825f018204ac3038baf112238c4446853d0aa222241aa8ed101e50d56507802d005e074c10b84ab096e091428186e084bf02fc1ec812710e207ac07f888b0eca25cc1e9887d108603743038baf112238c444685511112097c768871684bf018409789e3039607841aa825e8c0f0db426f82eb11121b8c16786068ecb0f4c43e884305ce0f6443887650ec6208c07a8101020604a454d86b911fe189434a872f05d626ec12288c5111a14f472bc4b10aae15d423a835b06a62d0e5578b3c9377268c10a82170e2e074c0e58d4511110bae26f84e1111228fc4464127817e07ac07f8b43024e395c5e682eb0382071c474c9bb0dcd0bae21d83d9179a0724175883f1d822564173810102e221dc57888d10d8a23a468642eb9cba0baa093c3d31d9a0384073812712e61be2766c3d3179a26ec75f4ec7945229443634b439d8e02fc1ec83d303d603fc76580f507b20f4c1c38b431c9e20fc427875b1036105a752c4e11c9e3b3a5a1c1290206040402083d30b223a94420817108263b3450286f91da6085c12288c511060d5c29e8b4314513b361e9817107b2137c2708ecd1ad53b4e420819f039621fc35d846f059e123c36c8721131638c44434ed184e60a5a1c3c7cd0f8a1f2c21d83869d9f20fc4ac88769d9b0f4c2c88ea51082220c71ec4131c7a286a6b6cd6d0fa93b2e3e988751c9e2202764c6fb0df2393c38c4ec7817e395668180ba84bf323c26f84a5042e027c2b0825e9ad71f4472a887298832564009491b9ad6225235dc87f1b9a220a05fc1eb0d76246c13380bf0202049c1ee828a817f246c35d80ff017e07aa1eec1c1038e1c5a05fc267111e222c1778843017e21f41ee82e701d60a2c0e488890b261c2446a8c4115c902fe4b980bf1d8b0384761c0e70e2d02fe13380bf1aee1c5a48dc6bb01fe222c0f5891b01ea041c081812910fa223c3e785970e122354359876510860b9c1da8c770afe15ec29e84b5111a074c462820f033e27aa48dc88b123621f444785970e12235442182e715e2397e2f28c53053537862fd864903ad246e64688048d771aec13381eb1bc201040838101024e246c72f4ec18382071c38c4ebf8382071c37c491b84ce0f7414581c1038e1be421d859312363af636687129d770e241454eb98556199c4b380e101ce1be272dc0c10515320e64187129bc3246435d4c838d9a2472578c6b311aa0ec42bd8c4109691aee07f8e5b15e2219c4198773113a21e41e6884b1d4a1aec07a841785ce10ec1db88ff0e5e105a35dcd031019105e0b8843b05ce37841db4375837217f2036c43b05ce01b439986bb0d9a0edc1d8816f190501b60b8843b05ce3ae41db8a87076215dc1ba8be501f214fc313862b0c76191430e813b082e01b405c81550c8e1b4275cc1710876378635986c5199e05bc05c894505ca14fc5f24af183d603fc57880f5020e04040948d2d068610ec44087cd0ebe165c7368a390e121c5412288d50cee179455c824d0c012ae640f875f124a067c10781d303ba12cc37c8477157134b66f087d30ed620ac42f8847110239b42cb87090e261acc36683b302de15fc30088b313d603646964de18b2e1c2438986b30e521b3474f8eb31d360ecc1db857706e60d042f381710a7e261422880b91bc13ace420817102de3ae264dc09705ca26e44a24af19cb603fc64d843b08720d0c75988810f9a1d7c40f884102e2165c73687090e26235436685e50536074c259857d08ea22cc57880d908a6105c52c4c9b81fe326c68188089937396c75985970e121c4c35986cd1d3e340c0b88ccf16b6114405c87fb10061d1c1ac8c9b14b53ae605c8b5b0ebe0b943028ccf0bce14fc34f4eb7815e0eca48dc71f0802246a759c3cd1d5f32344004e9585ce0bea38fc2c50e3d02fe13980be9bdf31146f7829a9cb7396c137880d19861efa748ccc30fa5344615781011a052e160608d8883d72e1474888910b5607ac68880ff07a621f442183d910e2107c44582e70b8a1c6c3598a9b01ea2462748c1eb1cba34465c287b10ec6208c42b81eb111e166c38a870b1192236c6888e909a3b107c3774d1184ce3a2407080e7024e1c5c40282ab0536063c1434b8583d634745c287b907a60f644068d111c992e1668e81eb170a1eb41e680eb1a9b1ebc333843b0f420aac67b87ba970b34745c28bc70f752e1668e81eb1d661ebc21d836d170a030433382ab0f4134760f580ff1a9a16441e983d91d5e3a9474a843b1a3a33dc43d4eaf9cba3abc21d82e9113e21341c3c2e702e2104c30483869d5f39741e98267110e1d7c40f888110821044377871b0e4a2354366817111d2114c57884750a7e2c442594e5d8b2234444064d4d83d635347578e5d0876376467b88a49cbb353472e81eb1a9a3abc7598eb58332221a759c1eb1d63099c5054eaf9bb221e40758eab9a0e199a74ac26705120a1c07080e701d6049c38c818f13ed397644283cd10f135366a68e5d1d2a0ba44524e95875a04542ca87090d6639a42098e949cbb35340f582671cba)) (q (ReplayFast.packedGroup 6 0x12ec63f89a90caa08643328dd28a0b21f442187b10f9e21c41b680dd14990fee42187b10b7e168c68c888b0a7a0b9c402826f035a0a540e98d8114fa12da153c127017e14142d242a1824e02fc15085a50b460a9c71985f509b60bbc21983fb087633dc21d889f11322134303c26712320a542c0c0f5097f074c1a543fb910e16ac44387af11021ab443f42a7824e02fc15082a706bb099c14980eb18420a2c1d583a500620dec51b82c4854f049c05f82a10176003613383fb1cfa0aac2dc8e01001a2bec0ca8191054d0c2e359856715e10a8609384bf11b224cc18585f509aa0a821a6c36b07610a8605d826f05620a5414b8ea3020216ec60482a08697351417389428617049c25f830b069602ec05f81270c0e1ebc21d893311b217a43db87ff04de16e40b8892f0d8a1acc14a8297097603d41a6858e8697049c25f88d90bd20c2c05f86071b450c2e05f8127097e181c46c85e906ba0c2c3e68db5087623642f487d50f8a0d5c595899b0fa10c2e09380bb024e12fc05f860706ba2cac46c85e9197210ec1a5830b0ede20bc4318e48869702fc0938607165632e421d826f04a616040b882b50cfe195c1a545818b02211265cc8d90bd2214c3af881f10fe220c42081b504a605c415a8a330cfa014c4588c81924a18021aec8d90bd20d74308cd6d0fa50d7646c85e90c2204541ae458186ae05c42c0435d9902211c3a8883b10922044129853d02e20ad433e868111621a5446b855706ba1802640c43b1902226c0b88cb91cb132064ac876f105e218c036461191b217a444088831082094c29e8aed1c21181e6398606897f12fc3088e4d097e320471f4db384a636ca640c611097e3942308c0bf024e184425f8e03190217d2308c4bf017e380472680bf024e18442d24e519ca21f6417487cc9ca33944174872c9ca3221c429875f103e1d9271fc7cb1bd31d6c40d884f0eca21ea694c2531a51184605f8127097e380450d84db0c221f4c3e587d10f8a37a43e6461189b61844439887b1bbf16ac5f146118c223aa41748899109a06d436e4a1b8bea168a25fc127017e169425f879d1ca21416083843319fe0a6a25fc0bf024e14142d284bf1656168c2f48a1b0f961f1471f87d494372cac2d185bf1ad6286c21d8e4f1a1a20fc0b88ddf1cb31b444974a1b90de21041aa86b1143512fe05f8107097d14167008ecb0b4617a46b685bf0a0a393c3ad881b109e343429e82531bbe1bfc39a85550aae2f941ae832505c9141671c886e8867041c28243558cee232472c4127817e049c1aa888b0f62223c2198e6f1cea22442ca87631046215c38a870b1192236c7474e7581d63a22737c8711cde2ecc4484e6f87f62012330c67719120e9a219c3551cea223a1aac127017e0d5444e86611cde203413380eb0512341c1458297052a04040f381e50e0a00c41d58be90eae10cc11189a89cdf3ac4442843b04ce21e40b8841306da113c36286b311cf2dd41d943fb84ce39f415585b9050e00340038483032239bc153c58f054e0e0e1fd83828cc30d5433087b88ecb130c60846618fae05c4632867d11621dcc419886709e7235c33088b10cca091c0d688e70c02098c03584f28987320c3934355824e02fc26180c11bb21ed41aa80e101ce03ac73787650f590d566ec81270f6a130c1aa87ad01d2038c6c686ce86ab37641aa4e6f820e141454082c29cbb3a4443a4d4d8e2a1652261cdd90986099c5058d4c898737643ce84c30f5e165c38986cd0e2a232438486b308761cec3d480bf022a39740b88451089e0ad404b84010c3a0e94315836b1d6d39766ec84c31ca21e72261c5971bb2049c3da870b11b61e84741879d017e330c26187ac9cb3214c3af881f11fd130e1378107053a24ac1bb84c3122d377e33b88c9109e1d6c40d88fe997319dc464876b1056217c47f4127824e201405f8127111e377c06087b119721f3c07588711cb228d4200841f112216e41558e930bb6222428186fc9cb312b4700887c9bbf20143d887631046215c1378cb90f9e366c44885ab0b2a1c5438588c911b622ec74686ee99731d8c41188571ce5320e464867711ff094446bce6f04ca32e2128ce7104a20ad2453c0b9114e2512093c8ff101a23fc09384ad017e181c46b4af58b7a163a47fc26f14162bd447f49e382e2278a57ac26f1416376474e4127824e030425680bf1c022bd44428ddf10f12bd657a8dd90f592bd605f84ad1c02049c0608dd90ecb377c3d7417985560a1a093caf502f2049c3b287d710f222941338a0b19051d9672c82671416200440782e9100505e61378a0b1cba09bc5058765109e1d6c40d886f02f221ea3b2c26f1416165c3b28bc7110d397643c8d43914a320e174888495eb049c57a8c831d561f5a64dcd070511320e6ec87a095eb09bc6cd87d704de366c3e5826f14161f342ca87658876320a093c7651c76049c43c476584f209bc5058765110a10ec723476584f2330c74c884f0eb6206c3b249e38e4e232463248ff822a23fc44249bb86521a2247fc7731066219c036884a91af1ff43a387f70eca200a303c1070c0d1d960b8843b0b2e261438487130e521b3422880b9114e326a303c2ef125505e621d859715261c2438a8713082a101439488c90d9a350c29f894502f20ad4201c09708a10d56661879c832f09bc0cb425f9d32) (ReplayFast.packedGroup 6 0x286400684f301761ef407587fe89e700340b88c650cfa22c43f187dd0e8613ca5efc48304ea245a5e8c4271ac92c2645e872118212bc62008a92870f14f41c34a19801a28643cf40fb86da0dc407d4adb81962b6a50cc99b106200343a187dd0fc61f9c50c87f50b56168c2d285f509b6364a50cc7451c721ef405d85b904d20aac50c828715a706441514ab983221c0a49fc5e9127d100e67684028e4716ac20885c50e4e19dc30087231c81076628a8d5703b129f61b88a7a933700344cd879e867b06dc19e4a4d838a07343824a37838a07343734831801a20c43f54933884e37ca418c00d0f3e003441883d91265286613485b91cf6366a418c831142700343f54831801a1e7c006899b07a620c44f2c7f519f21fa2418cda707a61f6c3f387e90fc216e421d836d123a38b436387bd118e0aac13488310512105c3f6499b801a24ce6ec87f284bf071412f491b8b6e23de6b283a8906b0cb41f38bb48807134420148318fc220c43f789590fe214ac2f485d690632b4c25747ff84d2366a374c4c9098a063c5ef46bb833e123a24ec49d0bad10ce1348916880711ec5f084c9000e063c41a40938126100a19ec2d5091d0c563f987e7178e1fd2175c1cd038a1b3a12fc1cd0e05082e1678978817f34dc01883a6801b02fc006820b0696097c6138ce30b4a0bbc2d184e1086617d448d85bf062a222c438884310fa346417585150dc625a461c431589c2164419e843b0d7621d4423831500fd1aee35d883f12b2343235dc43b04ce104c48e86e90d92284c424433d910221bc420833d11050d2e133803f0696010201fc061007e03ac14581c103922f4469b44bf82020a5a12fc00d04be12fc105462385f614163118710897f018c01f826710d9097e1058267001a02fc1a58041120a097a20bc0c1142901060758133051635e402081c11a760b041d3438791aa1ca4259857516790bd60e484dd0516039c418425f85de02fc006820b069610cc12f888f111621c4421887d05ce164c38486b3153603d409989731d85097e05f800d05de10cc622820b0696099c12f82f512360e1c21d841710ea211c18a889a882f105c3748848882f10ec4ac82a111410e1e440846f070d0bd613381c90516039c50288f684bf0d2c133825f05ea085c4d181c71d7e38dc373849b0d850d2e070810102650bd64628103052d097e26e825f113a224c4408875108e10ec16785930e121c2c35988c7138e238c07a8d7c84bf137412f846f070e10ec17a884b107e1ffc48e42f5882e141406080e105ea03d4081834b118a12fa17ac9f712e6074c17a87188a0b32fc09988c501ea04041a584bf83a6083c0cf86dd1d81105e07381c7197e04cc46280f5097e083a1c3c267110a21bc42082cf0b261c2c4638969091e067c72d8a1884bf225c43f849b1089082e05f800d04be338c1058e0b0f9e309c444888b070e24cc2708dcd11190e1e438884319c6382c43e8c271112222c0dd86dc8417097c00680bf04160e1c4998e0109c218421c3c20b001a097c05f8e0b070e1f4a105c00d04be02fc613841700c20bbc21985051266138410586bb024a34dc2c682948d7725cc14c827311ed141605f825f001a105c177843300c214140808a051d91141603089731d9209cc14c820b0b49105e006825f017e309c28288d912663804270891b0bea266c07a81010d76279420b8a1b940a1b9a4f2cc271266138448d899b0202040c35d843b01ea23642c880e9026e059c20b884700fe24bc36286b307660dac05d83a504de16e44f285d10549105e6e688490ede20bc43184168d771aec440499b826625cc07180e911ef1be43618c410dcd1416006825f017e309c7058d6b188a23dc08081030a0a169450d886f1082220c396c1711c7914164aa84e10a0a231439681dd042e3b2467c88811da621ba47bc00d04be02fc7058133053603040e9899b184e35ac2d288f7143710ec7528e4510e923de440886f1082220c50c853d11ee1a9a4cdc4e10b491416270850484bf003412f899b03c639e24d4c1bb0505266e12f888b111e02fc700887d1286210a2e7c5cf0765250e15082e70b2a1c244a180f50bca31da4a1c70911aa397a150c2e705411ffe75e859284bf02fc006825f1c1e1ffc442843b02e2391c442843b03c60a6c08080f512861b142278401052a388c2c68814928710ec3598729076615dc6a347ff801a383c3ff81e31c96200a3ffc43b001a383c0f185950e121acc3948d470aee2bcc1d947f98a7a2c223c5c60103762492282c8c50429097e12f800d188a02fc17784330ff214143c58a028ff31f5c3e987c50f9a126e173843b05430a842c9425f801a311405f82ef086614143c5880704be1e2c406849b0b1a09cc13889d30ff11e2e137849b10ce20cc3b9889d10961e2c20b4505910a1f3444088530ebe207c51c8e6d0b2a091438487150e26235439486770d9a200c759826f0bca21b414b808900c6040455c860084bf097c21d8e471cba0e1c24d826f1c75126e21d8b751a590a861858708824f205c24d400d817e049c15087b1001a22442d585a51c66286c44584db0d5a22221fdc41f054f320c39386ee801b0a8409380bf054e0d740068804854f0a843d887cf024e02fc2d285bf0b463464153887d07f62cac44488050b72141413782530a2a0a5c14a810103a6))) (q (q (ReplayFast.packedGroup 6 0x1dfc3c082670556346c14380b512e9281e020877d0ffe1e024bac1c1038e1c1a428c0410f32165c740879090271dfc05d826712320a541558d9b050e02cc0c7802d0e0d1c8e3bf878104de16e41558d1b0bae17646d283f30d36387a30ac5171825024629b856c80b70e54229812101222d7c17b836100b6185435242d589be0b5215ec041057a204c391878d10e21d6c40d884f02ee1f9c05d826f10a237a43d68d59052e03d40dd81a7037221cc61389750c022d242fe8675018637f24bac0bb04de02244348abd07bd2146438887b0fce02ec1378de90f5a356414b80f516122142476cba51ba921463f3878d10e205dc427881b0eb62f2c13d86010afe02244348abd10de10ec1d986bd0d66183c3628ca9023d1c8e40982bd15921c8c06b885110ae208c3b188910fd602ec1378975052e03d40d381b914f2106c5038631023605cc4768b48940f236c5d28b7092eb27a4476c8bd0e423472428c2bd10262b24391897502ee37ec45180bb0fea09bc47687bb09c23564502829701ea214431786310c661acc458867f0eb227a415a8abd0212067c12280871aaa1c3a476c97510d61ddc06b841314a219f43188251140e2142391c0410f221e6c3cb877f0e46138462280bb140a0ba43c787370f061e241378d59052e2af40848087118a1c1c044805f11da3902391c4110dde1c9c46487370f061e243bd89b30e452b2615e80bb10260af45648b510a9e17d444887eb04de2e746478c5b11120a54445851103a614f468489ca973b1d8c41188570a9e1ec46d88953034606cc5ce89cb0e4e232433b8ba316912e7606b85170a0e2dc433e8ba31692251445e84091a1d2dc645889b704fa10245b849538b56035c4f48953117a05cc39086ef173a31646434ac9857a204c5a880d70a9e17d44ba88370eee21ac3fa826f17fe1eec6478c5b11320a5c14a8ac9113d2ffe0bb82531852254c416867d0cfe068c458863315c22d22564c0f503a614f44288ac90c4a18d25a8c54f0bea01043c487830e6e1e443cd877f082209bc377872711922d443bd8bff0e471c8c7204b51991e316c3c982950f2a074c685472383661c8a409c2bd008216fc409878d16a2343443b887102ee033c59188d10f592d46409887100821e3413c8b51055a05dc56280cf0fce19fc13786331ad72cec14b4b519026010415e80bb10e21e343f385b904de0a9409c82a3019e05dc1278ac5164636a433e87ad0376190443981531ab228142008b2f0445204e15e804116a216fc3c888131a32223406b816911a22c8c3d84d2196fa398465948138a9e035c12780bb02d236a43378b23056a067c0d381bb0372098413287b10cfe1fac44488130c66137c0448d591bb6348265ecad71b3227a25a8ccbd02ee035c020841314a219f431886c7056a35ac5a84a078c52393c2098a06997b0af40208cfb02e2104c591877b145a1e5c7638786857b0af444788790826010415e8799111e21e406b81770ee6294433e86310d8e0ad45a8ca1d089e32f421d8629140f03f41328a7c857b010415e879110ae208c3b1887101ae165c38a870b0cee183c46388b3050615fc50380230f0a05a44c28121011e180215ec0410b2e1c5438587130cee183c46386cd1ad60af4661878d109e05dc4c28b51019e22cc09082631b03023c00c8b4896a305dc13d82831796098c13280d30c0217ec04780930c4e2d4408f4d7d8f0a09ea6b6c4ef0d390af615e82b91036281c3c14d6b80721d6c428873691ef16142de85bb11ed355e0738d47839a0a3a479c0cb11e62f02648c4d909063242509c58b051501060208a129a7715dc19382e499ef09b4070828a98e32a2c17049e588fa37e24aac37918e11cb626984a680831cb402084f3001a25544f28cbf994e32fc4a44041801a25543fa81990fe500fe075803f00820dec4cf4ca3807e01024cfc28b039238d24aac95509e6003462049558e5a13cc006899f07b20d244aa816517ef1fbc3f887e912b21f820b2ce0906ee30344958c2702ca111c187842717ee31f24cfc72d09e600343f98cf7194605c41bb87e30fba1d0c2cb8e6d130a1c5438986770c8e1b346678d2d049a093c20086010f161fc41d28815124a1fb40718703033e267a696c453197a025c492861d0c7e04ec114815499ef00343f9872d079a328e3f487e10876165c38986cd0e2a19dc3f187dd0e8639b40b786190c0224940dc81a70bf51cb6396800d0fcd058e0b182a88e5b328c39684f3001a1fd417487e907a6168c2d28cbf89c217d265cc72118df1b643558c6f0719328e396800d0fea2f1c3f94c218fb22f1c3eb48398a2a0d5c41c4c0b80c204ca4cfc47f132d0b5623e85290949037e06f82d5133e302a53ec0cb14f9302e06f8c0a9783032c5e0472d89e60034610872d0f7a30e405d472d984213cc00687e7194625543f88c270fc21cb43f64ca38fce0f4c72787e897c3072c5f04c9183be1322610c00d0fce13cc6108c418f7a1f6c61cc2ab04d2259c6cd8d7901c21c0a610ccc30fe52f860e1870294331e140d3827a89e7003427987ea9337328c1778c0d07860594648483184ee163a279c00d0f3e13cc4cd8a191062003408a87430fba1f8c3fa81710832091c15a867d11b617244c585190fda1fc459584db0fde329c3f0806d0fd12d3641b85ab169913ce006879f1336) (ReplayFast.packedGroup 6 0xa1462282ab0f7607040e382050e1d1b26622826712320f6c14a8a0d0e6204042d2818f0bde081c38780e7039a009c09b885d03ce1392347c7810f361ffc15585b91a3600b415180b503221c1a244c26705561eec244828a8c43164c4888d448913039c0708413940a1c3a208c2670176246457d8bcd05560a5450680f5020e040407381d30bde221c38788a31b0e227c29e884d07d70b9c54d8c2d096d01a603480ba862b262c28f86db139d0816080829b135a081442e812e85d7072417542e988de2c6a0facc4510da018c0be8136835f00dc30c863b071e0fac1b8813a80d3256c1348289050e00b40608919052a041c0c78d890df1016e00f80410f220e1415e87cf00b620143f58269055622440b485ab083e03442e289fd0e4d016e00f8385057a1f3c40287eb04d2016a02fc1c51361016e57d89190cce0a5401680b3031e1c5a00fc385057a010400f80690efa05dc02d87d70b2e1c543238985045203444c1405b80820e1415e806900be007c3ec877d0f7e1ef413781af00b61e720d7c1770f8e1f04068841314a206bc12381a111be2b8408d80ad17d600e20bcc6210b4101a602f801f008201a40bc41818d9a2d6a0bcc19f02f21e0440687db02ee165c13387150516232432380c1056a08a44c1417981fa2a143cd40fd84d205e2034c0bb04d2067c145828701820aac3cd87f502d2246420980f5143a18c431986410cfe056411482b480bf0e1415e805f082201a454987d680d30e1415e805f0f7e1ef4137801f00821df4034879d052e03d40cf81810fa2034407e418184de05dc2df8c8f0bea137c3a0841105d21bbc3e68727157a183c4628bbe80d31f1c03440fd882203f2034c17708220ba437787270e42232430786ab174630a46cf81f50072047a02fc01f00be067c03440fd943a18c44638a5509120e52034c411152601a202fc05f0b7e0104409405f803e067c2c8805f00d305dc20885ab101a09a438e828b16b6325422980c108762604525867d0c620dc46148a1d012e00e202fc411003e067c02086ef0e421c9435586cd0f0e2da43bf8bcd01822ce405d84110dde1c8435587270c8e1e2439b819f04d20a2c0608a5706e2207409d861d0c7d007e1c2801f062a0af407e805f04d202ea02fc385062a02ec209805f070a007c34787bb00821e6c0bb87790fea356414b8a0501ea06040688a1d0c5e18c431986b30c8219fc364875902b20ad42298abd021201a4122834f010e1d74387468f870a0af400f831501fa017c020879b101e09a43fa829503a60a5c07a8177109a0154095c2471afd00e601c8d8e80bf10442d58385062a0af400f80fd0b22010440682690d1e04ac3bf8293052e356450282e90b8a1e3c393872502e22af408488c90d9a1e1c04389750e0e0ad4514805f048a1e5c27082168d1f10442d581770e3a114c42880970d1d214664a843b082205dc5ad85ab0b8a1c9c390860f0d562d8c6cf89f88d1f171446e8c288257007c020879b0ef610444f186ee81fb1f6420885ab00821df43de80bb04de1a3c07e8c8f052e0a546ac8a050fa2074c0f187d31a161f54270812a81fb03f43ec871d882216ac38e40fd8fb210443be817701fa281a347c0bb0f7a09bc3ec84110b5601043be85f50d1e138414b8d59140a04ae38e854f02ee1f1c3e0873f0e82325421d87cd157a042446280870df6022402f812b042e072c3e8468f8fb210442d5871d01fb1e742a787d908221bbc39387210c1e1aac6cf80fd11922e8a07ec1770822114c64a843b0f8e1cfc07e83510f890c5602082bd003e3084428881302ee1a3c54285ab08222f1c3778931062a219c4198d43101a1c9c392843504ce2af446486cd1ab20a5c14a8a0510d20ad4562810903c602246b08245114238dc095821709ba225a542c8a50fea165438a860f04ce0a5c07a8afc90a3010400f881310a21eec5e387b890a305dc1238c9f048e05dc4c288a48257181435284110b5604ac2298851128a0d8428582cf19721702428c51d10a22a1207ec6010c0a18a435280fd1b160d82409c79b178e1e62321c1eb0add007e00f864310262c263f58ac98176099c2dc82ab1a362c2415148138c86007c7438643111e204c2ca87151192007c0b4880504d231943d88d1b0ffe0a1c05a83dc8c87007c32182ab01762b225a8c1c70382004a564c01f0c86204c15580d102ee341c3ed859704ce1c544fec60f1ad5190e4fe881302ee007c05d8d1b0272034420988df02a6093c12386430c8218cc35586c702422b241ca4b098cce02d457d8c45005a06445ae49fd8826204c00f89fd0fe6203468d8b330f72091c5844b3384ce1ffc05a8e249613346c09c817701a2237e15a88df02a527f60bb868f13fa09344c249fd82ee165c38986cd16b61c2c46387150c1e367c227843b13f3180431480fd15f9257e29584dd0ad92146190832518dd1a3e3b98b6313fa165a00fc813057a1f3c428879d003e1ef405d826f00b728b414b87d501ea03441278a1d13f230a200fc85110260af43e781770fae165438a870b0e26183c32388c70d9a2614068841312be0564127801f00b5005e00b868e9593006c02d424184821532428c813057a1f3c0bb885114a318cc33f8c64940f1f546da87c51b5e2ccc514485197ae1f12409c041057a1df44098041057a1df4428877b140e)) (q (ReplayFast.packedGroup 6 0xc8e2c8844b068e0c8a0bcc5ef02f1292e02d8015144f17bc50641af9c8606ba4dac5ab0ce217142be87210db2123a480c341068a0d0c480495385ce0db44c083b50bca03d414e892383a635ec25b41af802a06bc02d87a7103b17bc40985a10f6a136c5af47c986da07ce2d58d1e835f00540d784d503e506be00a81af09b607ce02d85ef0b4106be0d787ed0fde2aa43f041af83e606ba364c6c90cfd07ce0f985ab123203d420dc16901a218dc47741af802a016c2f78c5f0b56016c20d8813035d106e2f787ed14921fa43f082cf15a506be0d7805a83e71f4c3e88aa90f8906be0d7877d07b6168a0d7c5ef141a24643ca80f503e5005620d81af002a1eec06b886b106e1ddc3e4867d0cfe22c431989b516aa18023e4cb1f11451d065c48b868db70b3c60e8cf10ca9106e00a87bb083606ba364c6330cae2c6220dc7d91146094c05d87f504d2246414a80f503a621340688a26835f005445187bb035e1e6c20d84af00b5170606e8282895f094c43588370eee02ec3fa826f052a2a140e9889918fe195432b88b10cfe23fa20dc05b002a06bc204c7d90fea1b242e34015835e00543db805b070a2e7444a8a4b109100560d78015095e17043ce80d70f521e8c39d85ab0db6134423d87410836102440e89cb18f2140c3e48952903b11ec26887270e4219dc35589e9033e129c16489c28db704f43d989cb0e4e232433b8ad713d2098c13281bf199620622e0c05b0b560e145c2879e895f237400a406985720afc245405d9b9212ba00ac5ab002a1ea41298922802b06bc02d80690ef60f6c3d1873b0b5602ec3cf826f188a0a5c14a81030202079c0f286cf010e217400a808900ba180409b80e70f3a1e1454a406984a616ac0348037007607fc5d38654850b14442e087270e42197435586d916ce07fc5ed805880d3094c0d7805b00d21dfc3ee828507f61ef2142c7dd017616ac1348a850fda1f8447785111a46291c36d82cf0e420d6c1a9819f0d56304c40e828a80d306bc02d828500d11d062e287270e4219dc355828304fa067c2bf84a705920e4a142c285150a0fec15c8aa5104d0a163c183fa80d302ec13785ab035e016c6228297052a03d40f381e500d21df41ed8103020e040442e87cd0df61d0409b80c1175d01a605d826f052a074c52b83db0b8e2a140348285004d295e12988ef0e4e19740fc819f179a03046c481b10f1e1e4c1e78b2a936b2b1c56b411982e62e8c027867f0c66195c594811891d3093c474841b14f123a606b89b502e60ad433e882d11d126d64a9853d0b5618044da89450a0e24a24dac0d70812171439387210cee1aac56b89b5149f008c3c24923969e248c5b041af835e1fd40d7879f035e10463f88ce70fdd06be0d784108c6f18dc08d48e991b631645b841af835e293c4518a570b56091c4248055164223a2527c1af180223762d58b1f11ba23ba0d7c411035e2efc3cd87d9113e02ec426826f1416221c1738a4e977f06bc5df876b10be20ac1fd87d2977f06bc6738a56967332ec0eb4a578ede218c41783fb0fa923a639388ee835f10440d78bcd14ae07340e28667178e2ce4474870f02023952474cce711d12ce6688801294af2efc02d47498d5a22520d7c74900b62efc0d784118f7608be3db87b50a7a2ce461b41af83a603045e380e701c208bc4b2870f035e1b9a117c05b178e0a1420885ab045e3ac452b422f83a603040d7c2470b5623bc20f8d890e361c9c39087291192191c32e86ab169e0ad40ff81f902da06bc48c8157020e08bc5668882978f1e6c3cb8ce70f292efe13385a307b61dec3cd87970f2a34a43c94701940a1c025d4c28b01822ea25dbc84106da347a507ca0f1ab51d7614a80f503a61d725d4c511059e170c39086ab0db233525c2cb85173b12bc6e48b2a970b1e9c3db87b3027a0b3c36d85c3033e1c845e686ab0db2030466a4b5f95521eca59cc5190f6d2cd60e48910963710b42ea4afd87a233b46744a6383c6135c5078c970529009e0f381e510ba074401381368d332cd4216842514c6337434c4ae1833e1b6a488c5ed12212b4e1b68a289553262c28f8bb68daf193428a86d70de919361278c548c5711bc173836d11aa1bb45548ae504c618ac32681d6871315d446a838906152b462f684dd0a562184251438b91aa11bc572838b0dd92ac63ba810714460a6c4b9837f058a078442e8d0095530db435986ed1cce2a6a2d1c5a50b4617bc2724a8587b62caa0a3c147071d295e5c2888094ab0f6c613407f80fe241444e407f9d620f6c2d28ce30e6201fc4498881113e16ac5c28aa90db529461ed87311656227a525c2cf0ae3262c28f81b10ae128a620f8bc88db70b3c47786db1b55171e2e38bcc940f0aac07e895b05d527f675c880293f3070438745df812e023c17e43898bbe12c217ac1c9051622841c4847f05e9278e1298804936307140e6801293070aec15f84b093030db449349118a5621844cb48699752164a428c1e309b2338c6e48b991bee0a5205bc43301fa1ffc05b802d0589207606089b4902717bc56841f38bde292462f87870f1e1e4c17381f315352016173853d0b66155c2aa84b1064a0d6c23a89448ebb14f41f54759863616ec558474183a60f6c1c2805d0f8a021c0f387d305ce0fac54d853d1ca622ac3ea471d914a0e242dc8ad2840b) (q (ReplayFast.packedGroup 6 0x5402e805b00fe02ee2f58c8e80ff016c00a805d00fe137c2d28a55109a1e1c1e785ab176d01fe00a805d09be016c567807f0175045e26f81c91ab6283c50989f481771fd455b87f080ff045c1b6807f017607cc4514117910e2adc441407f802a017426f805b159e005402e805b00fe29543bf407f802a017402d8a550f2e02ec3c7405d802a016c02e85eb00fe081c449811711a22252103c05b00ba17ac62d8014822f01fc3f6805b00ba01fc2f58a49108a21fc05dc0bb04de1d7414b40f394fe1ac203fc05b00ba005408b80f300ba005402d807f040e1f844288846840f016c00a820704660d1c61984d90fdd0d1e1678c030cfa035c13c87f10fc61fa450a86b10cee1aaa119c05b002a081c3bf87ef09b224b2103c2cf04f217ac506885114921e5442f889b1102035c6018a150cfa1ac433b8ad704c20d1a03fc05d01e6081c3f0805b0bd628344248787017620443a8883b04de01fa103c0f3040e1fe43f8420781e6016c02e820701ae17ac524823305ce19bc50a42338ff2220a103c05b0bd6283452487970f1e03742a840f380b6017400a80f3022e016c00a82070fa621443de420780b617ac00a8c5b0fde081c2d040f380b6017400a86d701e6045e2f588d081e7016c2f58a4901e61f8407982331a7e1fc2079c05b0bd600542d080f3040e1f12079c23307160b9c1b682cf0faa03cc51f8551022e34d21c5c2e707160e2405d86a7082e1ffa1c5c36d059e11bc22c838b01821b5435d8bcc840f099c14a80bb040e03f2119c23311051b5e02e805b002a17ac4688a0d0f0e08cc3cb466f88b20e24353445986da28541c586a680bb116402e438b85ce1acc4ab838a8c7317bc62d445980b600541f5c5ef11a10e4e0cf867705050d1e14a81e30cdd01fe14a81d315961bac46486770c71017600a805b00ba228c44a807f113621443f8405d80ba02ea13fc77d0fa60f6c671405d80ba005402d827f11321f441a3885b104e1d9c3f688e910a2224a1a3c01500b61e4c1ed8ce3112614f400a805b07b6338c44987ed04de116414b829510fe0fac422427f87260d1c3ec886b106e1ddc00a87f504de0a540e981e3113e2b2c37586e30cee231c4b4884d010628942bf827e8d571ef43a187dd0c710d1e1c983470a2216ac00a805b13961c6c39387210e52232433b86ab169e19bc42887bd0fc20b3c4e1466f8ed620ac3e9863993d22b5c0df81ab063f1e145a48b8f063d0d1e1a380148727005402d83930f361f641ed8ce30ff2227a1f5c0f503a60faa1c9c015068e005402d839319c60f6c721877c872716ac28889cb0e421aac3e9841f152a03742bf8393059e211a1a3c1f1030f14f428885ab13962bac6dc8bd30e36095c19f88d5159600ec0c38b3880bb01744518895002a01fc44d89050fe101fe554884880bb01fc00a80bb00ba22641278bc51a5501761a3805d0a67227c48287f480bb09a42d5805d108e24143f0407f802a016c03f80ba81bf14f432640b78c721e6a03fc2690b2202dc06f8ce300fe228c42488951552226a03fc347108e01fc3f74347868e213442284e5849e36e21a3c53d0466144c44c42338a7a1b5a06fc79b0f0e1e4c5548795120a1dfa05bc3db0f361e1c3cb87930b5601765708ba8802b016c00a80df188e02dc1c2805b002a037c1a3879d0466035c3db85eb02d2093c33782b50afa1e9c02e87b5071b14f460343478bd602ec2dc82ab1726175c6d284250a522d1a06fc0b70f660d1c06f879d01ae0e3433a86730d5e232c3d382cf1542285a201caa1049e36a21c6caa113d1037e1a3811500b600542f5838509ca016c00a85eb01be02ea1a3c0b700b60054119c5eb141a1dea06fc5b90556175c6d280de83b3091c0d681f900762d84128864b03b1037e29984fb046502de06f816901be02dc06b8b22816f037c02d8015070a02dc1a387c5071a100a1a3c5eb017616842dc8346816f037c08a805b002a17ac1c280b70eaa13943e2475580b600543aa87d100b617ac05d82cf0b7203445eb8631118e25a41ca899519a91d561c285eb022a139605d81d18b720aac13485d90bae36942128527001e002400881d101e20a3205bc4e50f8a1f8402d80b70029139606f801500b6100c05b8bfd0fe112ee3ed85b904d2346c15185d90bae36941f984fb1629100e5fe87d4816f17ac2d0826709ca361c6228267052a02ec25d80b681e71f543e68a3f05ce03ca06fc05b002a17ac50680de835f123c36f86770b81037e1c2805b002a06bc5108279071a037c3c3438d8bd6136c295875510c233b425284a300620b84188896d0806385c0e740df8f121e0c39b805b002a0e143c98ab3059e2334525866d0cea19cc35788cb1962123c236857d0af611bc3ca882909aa0f3c479838d01be1e3c41a8b24949733ec1414a2194420054621805a9443016c00a85eb035e1df43c0849d8b720aac2eb85d91b4a149c2128e1e835f016c00a85eb035e1274506838500b617ac02e87970efe28843ca405d80ba2532510c2530f121e0c39b85eb0a7a02ec1378a210a06155464186fe944316e43c487830e6e0e1443085d50b1e10041b58cfb19061ac41c7449d98861e5c39b87830f121e1c3c98ab31442320c36f434781fa0aac24e41af80b600542f58a0d0e461df20bcc055035a318200ac05b002a06bc52581790f35) (ReplayFast.packedGroup 6 0xcac2cb87110d2a1c2446a87c70e7e1f0402d844b07da0acc52243ed8c2e1a8429e8805071715542ab832506bd0dc6137890303e20aac50380fd1af2259c4ad86d3033e1b9c28a8ddc82af09bc1c5877c828f03ec0a387a10f7e165438a88c9078a165438886950e16231c38a88c90f02099c505880304a61d1c3fb87fd0c02055c0a682b482af1d1c3fb87fd02ad053631486130b2a1c5432e87090d660dc20a3c0fb003205340a2879d1b6a165438a88c9028e0f160b68c64828f05340a287c70e7e18040a2879d0b2a1c54464826f00b6112c15a86290c26165438886950e16231c38a865d0e121acc3e3873f0f82051c0ab837181b603240a580a90bfa1adc54d8b8905e601620abc36d146a0c9c2058c13128a14242aa41478b2a1c2c46387150cba191c3848729122a1f1c39f87c10f9a041c14e81d303f22d9c0d085fd01920dc40a38156828b09bc2dc82ab1a36199c151895b188a03f40738191062e051404088a8829b05343be431f8802102c2ed8c13063d05363bd85950e221a5438a865d11921c2446a85b904de0aac1518d1b0e46094c3c4873700b6112c12882b50c26192c0b6814d0e821dec2ca87110d2a1c2c46387150cba04e43c18737078a0eb41b68161053a074c0fc8b67033e016414780c11546238c193840b05ee304c2ab43c58b2a1c2c46387150cd6191c3848729043224543c487830e6e0ebe0ab80c102920a340cf823082af18743608d3b087e179c1d78c13083a055c1ca43af86de102c1f6438b8b7e1a3c07e414d8f121cdc30b86a104a61e0c13785b900b6112c256853d0aaa155c28183250bb60d7c216842508b6115c4f18e1f05de1e3c6a583c502161d6207dc019002a1e6407d80150f7220343f9826f1206227429e8c8d110a006402e87d70ee620cc06e814d0cf619f446a88b1118e0e2a0a6c015101a1fcc02e87d704de240c44e8c8d110a0534195c257046f05b415a414d802a1dcc433860101ba0db4419891f056605342bc82e5083a29ea0a6c77301ba0db4419814d0d6219dc4928d9904f9053606e88670ee620cc193838f0722102c0a6894508ea07cc33686730dda19a43c28509037208da0f9c925149e09f200ec6770c8e249413e8151003a1e120abc32b02ad03ee00a8799101a1fcc02e87d701ba03ec33e88b11bc503ee00a877310ce1e6440687f300ba1f5c4198c830dfe1ac406e825311fe094415a866d0c5205b469d81f301f203ec1328a7d064e1bb42058945182613c42aa41f3802a1dcc4338253101a1fcc02e87d7056a05b430e86c1106623fc339860b0cda094464187350d62037413785b900b6112c0f98885087e041c59e85e7053a227429d81d318fe225c23d858f03f22d9c1b581a30f0a11e437641f3802a219c3b986170d421bfc35e86b104a60db454d83b3064e0e442f281f315d20bc42ab41f38dfe1bac129801510ce1dcc419805b0896278c5dc405d84de16fc68386670e3a0a1a00cc1f31146116402e8015114a21ac41b877700310c7e28185548033035c2cb87150c1e19dc464816914c222cc4f48019063d01760f987d900ba07cc45183af08b116860b480d102350ebe00a88a50b2e1c2c46387090e522354359886b0eee016c225880f0fea09a4481889f0a7a173c2d085e7087a0db42cb870b118e1c54307870911aa05a406888e313fe048419380f7075e006c52c84b08b9f240c44f853d11aa1de443588370eee221c55e8d59052a021c0e9808909660e1c30e861908ee1b04645843e88b301740f988a30f360054452880f0fea165c384871111aa1a5422c45a18a7a15d42f184b31756173a2a8c5970e16231c38a86770e12235429e80dd071511661378903113e3234443886b106e1ddc127880510990fee6cc892483e716ac477801503e616ac47788b907f5105e481882a87f70fec02e431f84c60c7a1fdc80d002a0f3e3f9826f12062adc44e438b86da09f4141857d04c6099425981d716b20e421a3cb53164d0c4e39388c9123d01fe39b8e69191a1d1a02ec01500ba01fc3dd8777106e21ac73988a480ff017403f8863105e1edc3b783fa80ff01fc00a82850f7101fe03f82858a32331a03fc01510661dcc43383fa80bb01fc3dd88a318020172046c60101a227fc07a829d03a607e40d285fd139a367c193840b1289017603f87bb11461f6402e879b002a22942ca87110d2a1c5432e88c90e121acc1298777101e1fd41348297052a0ad407a810703a6221c0ff89c7153602342f28c0515d101fe03f85ab11de00540f9c8b9114101fe00a807f11ba005403f85ab00ba07cc43480150fae1e6444e8233901a1fcc1348297052a04040f28a4d1d7507ce2d58869002a1f5c44b8db710ce1dcc12985ab1396291c3f9872704ce232415a8095052a18040e9841f0c260a1202ec01500ba07cc3dd88a51146081e189859483e700540f98bb3114107ce00a88dd00ff2ecc3dc405d802a17c402d805d0f761ddc41b886b114a228c3cd82530b2a14f438487150e221ca446486950aae15541a7832518ca14240b6816705ca251459e843d086a221c1e8846880bb00542d58ab710d2228200ac01500b60fac00a805d00b602ec0f9807f002a017402d8385040e137c4288acf113e1f2444041f3870a016c00a805d00fe07ca103cb9d0fdd07ce52a8b9d0f2901fe02d801507d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c075828b052607c417a8347804e0a5217ac3db03e2168a0fdc5ab0b7e099c43b887310ea094c69185110a6e291c2e1883f0b8e1c9c390819f0cba1b646d5848d05ee11b40fd81d31b7d02de144827900ba1e343cc8795016e204c26a8791194e02fe67c878e816f16ac2df8797016e1e442fa893b0f0e36cc3c940b784a61e0c39b85ab0b7e099c1ea878716561e4c69189a5016e14ec1a9835b0e361c8435986d905ea0a2c05f819f06d60ddc6d5878f05e22abc1d842f581da03946c68706851316ac13c805d05ea01041448a2710f2099c075828b0d5a225c19ec4bf14990a2617a85bf04ce09e402e8293067a0d1c144828b038a07341578d03020229345ae82c10e320f643ab43478b56339c3a4433d81d6339c43b42f584f201743c687990b560bd43c383270f2205c420c834709b60cf21a3cca70f1e0b9c21d844f06161b1219ec6ad0f250c9e2f78c3c85eb339c3cb420781522ecc44f82f5040e226217ac267052e0a5408081e50e1e082e07381cd0515081e13385950e2a19740d882471625081602e820704160814119cbb3101d081602d8bb30f76081457d895b038e27e2102c2050911082e2ca871511921c2c463870911aa099c10585790aea16ac5a6803d10d609441238c6502da282c1728887083a0534551420b8b2a1c54464870b11b61c243948267169e23bc3bb82510b2a1c2c46d88ef0eee20dc3848729169e231c38a88c911aa091c632816d1416221c1b6814d064e2a8c205894508ea14fc25882e7109900f601e803b096901662ca870b12d211bc19e87150cba23240d8824718ca082c100816d00b1081e02e80a997661e6a02ec0150fae203400a87990fe609a4505888500ba22942d588ef0e4e2324054890304661ee444b82471b2e0ad40a48d888153005440687f30f32017445285ab04d2282c442807f113a081c05487b8840f0db4425838514520b3c17a8896815316ac477872711920054433877304a216ac00a862911de1c6c359836d1a2a02a454d82e7109506de0568038818b15e45a7407f80fe2e44062820700fe06dc33e88b10c82005443388330ee6032e06580d102d232f431e860100d605440ac821b881604ea103c0150fad06de06a807e834b1f5c59187b881ab05a448f40b5852e0a1c1448967188a04240168b5c811b16e415582690546346c04682870512259c622802d016a0c62062c24f00fe2dac00c408d98120a6a00cc019002a1fca00cc4f1003202343dc880d082e346a046c019011a02f63ed8d1b04d216e415580fd0ffe0a8c01680b51571023628d837109e201fc00c808d040e0aac2dc8267022a0e1405e847b043610cc146837f06fa03c466f8e28817b225c43388330ee6212c06882cf17ae1b6c31881a5036e231c4b4839119aa0dbc5c1408d8032346c15585b906e212b402d844b04ce01fc1298115070a058414e81d3017a163c23d80c50b2e332438487150e161c440cf86b30c1e19744638695051a39a40ff8b6716c2030402a804f16ae185c350838b0a760d1c43f8169011903161b880190b72099c1c28d1b017a163c23d807f022a058414e81d3055613c40628884817b02f41c140c589e2219c419877306e212b41338897018a01fc1298169071e183c02480d4871f01fc068836d04a61ac435e86ff064e0e3c59b840b068e251431a804f1c0d0356068860f0cba16845aa81f9034a2faa062c36d00fe094c02a82cf03fe195432d865d118e035434b88c3142a0bfc23980c506b617fa1b8c3710a37081c406437189e201fc0f880190b720aac68d8139032e03d428d83708aa300240088b5c8a37165c38a860f0b41081e103807e86e300642dc807f04a6227429e816906e203442ed840111bd0dc61298503181d0d1e1b68b55064e0d1c1b883b089e32b2400cc54f00310c0e6758ce2846b24ec54285f4843711ec6f58a4c80df0c0c28d806f043608d203fc54f00fd1276125890c88f32d6c45341f3857207ca22dc4050d25116631c8850887f17b424e441785562cca0b2c3cb02c90afe15f8bb487f717b434c43d387a631ca1d7c47b0e590dc601e8ae8863f0f44553423f885624ca10cc52b1981066e6e48a2e828f08fc0cd40cb819603ee132827c80ff03ec00c807f0efe1f6c0a38c390f7a165438a88c90cee0cac0abc0dd04fa1d0c3ee87e307f618020a3c79f0b2a1c544648c6502da1f8c3a186010fb616e43ee879f1ce61ef413482ab0546086468d81390b2a1c2c46387150cd6191c46487090e522454129805b08960ad41d785950e221a5438588c706da0534193831f071d01fe07d814701ba055c03f87fd0fee1d1c73987a10b2a1c5433b827d04c2240c50588090aa2200a03fc0fb028e055c1378371191a165438487150d66232403f832b12061654384872901ba1c5433b827d0af22d3c131870b118e23540f886010c96075c06e827d0afa105c0f988e3131e220220bc2bb096a105a1b8c5950e2a23241958256806f00dc01d873b04a607fa12bc0dd0cee09f41328263050606b40dc881882af055c12b816d1309055e39b87890c021cdc3c180dd0b2a1c543858677118e09f40f989c0828f03ec00c805b0896051c0ab87810ffa1efc3fb874704ce3ac448188031012093c2cb89850e121c440b688d50d2a0fb20abc26f02ae323448183710f9a1f4c2cb87151192) (ReplayFast.packedGroup 6 0xbd6006802700ba02dc03682f50082339c45587f085eb07ec256804100da22ac1778ccd156e212444182e705e90dc61d184970b1d0d262c285bb0b7a0d1e6b283a285eb202c137829503a6091c0d681f90ca6195446a88b1096a15f413d41fb808207ec54287d283f701040fd80410f3a339c51387d4846b14f42d588d50dca1bcc39785550aae2cf4283851706b62aba05bc0b7004e0174020823503b2226205bc235001a009c02e80b705ea0104634834918860a4e149889e85eb0034013805d016e08d417a834686bb17bc41287ee868f010446c85eb0bde1eec44f84af11450bd611a800d004e017405b804111b217ac2f782938ff2228a11ac02700ba08d414983491126010463482428527009c02e823506920a4c3f7805d004e0d24020806d140a203413781f501c603a43734293808231a40f8806d030e1fc40208c6903e2061c502880b04de0a5c0fa810104ff03a40094235804e0174020806d046a09fc44987ed00821da4406826f052e0a54081810103ca079c17a86d284ff23642f78243956e225211ac00d004e0174020824304fe01b414987b70f6a08d439e80410f4209bc14b8295020604040f281e705ea1b3a149c0b7008201b40da829311361fc4622880b04de0a5c14a8103020207940f3801305eb217404380e91c25090e013805d0082090c13fc5ef11b109262d582f4848716ac27286ad0f6d02de3e88041016e07ee3ec81d98bd6236205bc0b703e231a413f81870fa902de3de8a271b6a1f546dc87d30f8a0f4c3e685110b561f1c3e0873f1a46170c523853b0bca1c6c1a9835b0d6625143df837304de239a02ec02700da017400a87e7002a0104621887b016e21cc54288ab017f21d455b8876816f00540208c4310f602dc1768e050f5a21dc0da8292816f00540208c4310f621d405b81f118d2061c43b40b7802a21d40208c4310f616ac35687ac80bb003402e87ca80db0f6c0204027801a00543c680270ef601b405b879b0b4a338c398878709c21e543c8816506e21e5a05bc06d004e1dec05b8c270f2502de03680270ef6169467184e10f2a061c3cb406d804e1dec00a878d00da1e6c3bf83cb19da0f543c88a2d140a1e5c0fd879509b2078c5cc859d1a661c1a036c015017e1e32013c77d048602dc3cd877f004e24fc3cb81d90f2201b4595879480db094c29e8aed18ae1e1a013c1d90f221e4c03688290f2e094c0b88027056901b60ec8791002a1e343c487830e6e1e5412484270f0e0bbc03683470f1d092600a878d06ba17a4124435d8f261fe43cb41d9802a1e342f5842b0b3e07643c0826f0b72175424a85310a5223f470f41d9802a1e342f5842b0f121e0c39b879304921e54414879719061b7c37f802703b2196447f42498f2607c455987890f061cdc23789770b0a17542818c630dbe19dc33588d7049218021a3c377160d0c0e1298c8306061c9c61189cb0c2a140c0b6805318622c02181c2531252141c28b8c830dfe1c9c2ab8c2306b6251217ac40109861712149c5ab11c214442be8a5c816f1dfc3be80b70efa00543c683270f2e090c3c0826f052a074c149879316562adc3ca429384a6144463f825f98a2272a121c77d002a1e341ea83cb0f221e3c3c3843b0f121e0c39b8e48827b0b9c52d813d0a7e105475641ed8fca339209ec2e714b6116c29f894514d228ac4d940b78f221e243c187370ec900fe1108aad0a02090c0f6402784a6097c3c3400d801a1fcc013800d016e04f401f804107b203ac62187790f7634f461382f4807f01041ec80eb064e0c0c3db8c2711b200fc2c683a50526117c09b430381d608d43ed8269135e1e7a17ac3a5052604dc22f8a0c8527018469b42358fda1e7c0c383490fdd04f6006813d0469097e28a81b10cfa19fc34089690cae1a54249820105ee156211ac0bd0fe904f60f8802709e6009c05b85bf001a0c9c09e825f046a1fba12fc32704bd00a6014813684bf16ac3f687f10a22094c2e18a470fc21c9c32e857105ee208209ec027016e0f6400680eb0fb609a43f8828b04a614f46dc87ed0a32097c2aa88f11a721bd205bc27900ba00343f340278efe003613c805d016e0d1c01388790f720d2c1eb800c804f0d1c05b827900ba009c09e83d906960d743dd413d90f6310c006402784ce0a4c13c805d068e02dc2df85ab060603ac46c83d90516282c49a834b033e1ecc17a813d0f6e17d42e181870e421ed436c848d19da11b40138aab0a250c0e3d6830310ea01046348a5510ee061c4394347816e09e402e878d0f321dec3c383470f3628b4624879705da1e440b2879506e325643c743478ef602fc2d28c2709c21e4c3cb818719c61e5205fc3d5079602fc3c840b784ce09e402e80b7068e0dc443c88a501d6326a1b8c34703e20dc462184f286e309e402e80b7068e0dc40f8887b05ea227c46c84090be90dc613382930082289c5068c4310f6228c49a849d11310d1e05b879915921e6a19ec0ed01ca1c1a144c6f30c9907ee1e5878f12b21e1a05bc1f104f2017414480b703f60bd443c84f304ce03ac14583d7067a227414981f1068d0bd651384f283f702dc0f884f3016e0a242df826704f201740fd82f510f203ac19e828a85eb099c1498a0d046a24d443a41fb84ce0a4c05b828903e209e402e81fb10f2227407583d7068e0a2a0fdc1fb04ce)) (q (ReplayFast.packedGroup 6 0xf2c086408b87960ddc6a9405387ce0dcc1d84027804e005443d887300a61eb404588750fce116415e408b83760c52029c00d002a20fc0148872809b2f2c3c28c4e805306d46f34027804e00543e540278052009c0068015107e21ec439887102ee1f9c0068267002a147c4c5871b0e4e1c8446a860f052a1b640e981e310ea24642378ae501ea122c179811e80530034013801510f621cc3d688710b56147c5e14027804e0fac01380150f9621cc3f3801510f621dc48284e510e9009e0068027002a21ec43980150f5a16ac40986ad10e9009e013802900fe22540d887b6805321cc0d887ac804f005441f887b10e61eb443b851104be3072006c027001a2284014819f0f32010402683d70eea022c02984dd02aa01bc051847f094a07d410885610ac623140bd846a83eb009c0ee87f282ab11f46c8406f88463862006c027001a1ee40298799009a01041eb81550856028c50287f2801b009c006806f0fad0556406808b004e0f3c45240a380da23c4382408b804e00343eb87b900df06b401440538052009c00687d70376225a014c029004e1fca014c029004e1e64026804100a610ac1eb88f11096022c4428ced03ea01b46b18c970e0a22740ee81c308fe0b9c488819d114214f40ee8185004e1e640f8804d008210ac1eb877510ce1dcc419815512e620340818125024608741078087048a028c04484630c02186421a864b0cbe075c25b83870dca198c397806f05eb0b942f341fb8b720ab20fac0530052009c44b8799009a00343eb804107ae20342dc826f05ea240c45087f9113900a601387b90f320104029804d085600a440685b906ba228412983d711e201b438281fb1b1a221442581f50dd61bfc38a873506050d762f68b7c80db0b7c03643038ee620cc44e8dc505ce395a014c053001a009c3eb88970f7201343cc804110ce1dcc419880d190609bc2dc802910950bd621585ed077622fc1bc8cdc805310ac1eb88f10eea282c44282f5113a388c14a80e903ce0eac42e802885eb1bac36f8a3f18c6228428185ed117d07d600680270f721f5c43387731066320a045cccd020e3834177406d81d20eaa029c0271096014c40687990fe63234442826f12062274173800d0fae2294020804d07ae219c3b9883300da022c20088f102aa030407482830e0a22f44b98721024a267469584dd114105561eb81f481171bbc338871b0e4e098c13288c90cee191c141892501b218f43008e710bf60ad4313808b077204ec0aa41d58a7a12c2036c0271096014c40687990fe63234442826f12062274173800d0fae22943ba88670ee620cc44b806d081a10840ea8bd5128a022443641d588de1c6c393872111aa19dc36c84b1124a35b44e7406d8dde26d4338871b059a0b4c131826514be1e142fd850b0d3a189c1dc4053804e1e64020804d07ae20343f9806d03aa100402981fb84de0ddc6668c7d00af20f41774053801a009c3eb88a50f721dcc433883319061c9c4e5850303aa10843cc804d00da01041eb840111e2212c02b88a10fe61dd44428ced054e22740fd847500a50a9e23d84cf1462128c70b824980620b020fdc00d004e1f5c45287b90ee6219c4198c830e4e1bac0ea84211096227417384b10a7e014e123805283ab009c00687b90fae2294433877310660a9a036c027001a1ee445285ab0fae2f8c44b4057804e00343dc88a50fae219c3b9883319061c9c695405398462514029816d1465013600680270fae1e64020887900fe228402b81fb114a01340cf8911035a1ee2026c02703f6229402b887900fe22843cc80410bda14ac430804d09ba24445688a8b05c20c441b285730ad2319c101806d03aa305a026c027009a1ee20eac3d119d90136013884b001a1f5c3cc804110f201fc45081fb114a1704339860b0cea1abc2f6805710ce1dcc419880d0b7234845be8247113a100410081f9009a014c0ea860115b617f20fdc027001a1f5c721887883b30b9c35988d51536260407a85e509720a6a0d7c2e70d6623544c0805d8bca12c202bc0270f32010443c807f1142015c02e87b90fe6227426b877514c62bf40f188eb05360184083810119da385c382405d804e017442540b782ce3192036c5ed0eea150c2a3885d19b211aa02ec027112e00343eb8879036a0b3c0d784730b8219cc305805710ce1dcc123882103f2014c5a04057804e1fcc013889700ae009c3cc805d03e212b400688790fae01043b9883310960bbc1678ab1110a1b74173806d037e06ac34886a71be22f042fc4057804e1e6402e81f108de003443c87d700821dcc41983d11096221416782e700da1a4435386d505f627145e08d6f091e015c0d585f880db0b9c1c4862a80bb009c00687d710f21ee40da846f0b8219cc465848f059e212a013c02700da02dc61380b700ba003401381d904921e7c020806d06ba010403681fb0bd625343f741fb8fe207ec3fa87e30fba1d0c3f783030fc109260fd804100da23642f58a51150a1ed43b5885f10560924406834905623a8a0ecc02700ba01040ec82f487071e7c3f8853d04a620342dc8cd7117e140c29885290aaa2c5437f89550cee322217ac00d004e017405b81fb00da0bd43dd87f5095a010445582ef109a228c666853d04a6221c173880d04de06b4491829485eb009c05b806d05ea01044558ab70f6d) (ReplayFast.packedGroup 6 0xddc4ed87c31bc9009e01280170086009a078c37b1061010e1ea8c26804f20340128017001a009c1ea88ab00861e7c3f884ad0a32094c3f087e30e8601540b48b1f146619fc34081a10cae1a540ff855906b62d02021c4110f3d009e012801707aa22ac1378b2b045e2c44006802700aa211c6738848804f05a412388cf0569009601382bd004e005c006810d002a1f2c64785f5101a04540e481170086137c3f38269051604542d283df12322af408488c5004a03c2086c027001a005441f87cb10e21eb43f38055123205dc1e74027802e00344068027002a20fc08684df002a206c427875b0fce09bc64784590bde0a54567829710ea21dc0e9886f01ea14f417385b318ee12dc38d82350fbe272a086c015107e1eb405fc0551036213c3ad80688147232433b8ba30c022f2c6c280c3179d01a60b48b6c804f009c00a87e6804f009c64784590bde005405f4027804e1eb43d3807f103a1eda013c169004e005441f87cb10ee015448c825301ea29c2013c5ef18bd005e013801701461eec034880d11321fd4426889104de32fc443843b12060a5c14a8581113d01a600b80a30f7601a444c802707aa338c1938292814701a400b889904be2132045c2531b51005e01380170796022c08683d88117009c00b83cb06ee01a400681150116028c0b981ab0fd505ce0cd87f103760c8a045c027002e01a46ef800d07960ddc406826f02e6022c17784ad082e06ae0bb81aa837f262c12687270c0219dc5e541ab819e10645d68c1082e70f2c1bb81bb06460ee42378977080226d437782c90cc21c9a00bc027021a005c3f68845001a21fc3d9885b104e1d9c2d58173111205dc21d8931082a1014406826f12060a5c44980f505ce0edc35e86b51192236c4768c2882e71164121401780d2009c006801703ea1f840c085ab0fba1d0c3f487eb02ee10ec4988415080a05cc0df81ab08b505ce191817308260e220fac1bb06461fc40fa83150fdd005e08680690b5600341e983eb0f4e20ec40887511082210c0bb843b12621054406826f12060a5c42380f508de005c46d8bbd18362f540df81ab0f0a2fcc30f401782ee19f431886c71852047c08d8093002d0fae0dd83ea830316ac5a788570e6605dc0c0445b88b62f5428587270e4a27b433b86cd01262d2222dc69d128a1e142fe8051018629b21f5c00d0b56116c406826f07d6207c3d188231d3e1ae414a89030c4a074c6a2882a88b72d3c42989010e6a15fc57f43eb84de0c8c1f58315082e05dc21d812b02e60e2220bc7b11206222a0b9c1730b562ef421d835912fd104e17385ab02ee2ef421d8a5b08b61b1c05c8451081314fc1ac894487d71ebc481831511010f4e0868069004e06ec1e943db97d618043c288f887a70c8c18a83b987aa0ee40fa85ef11a21ed21dcc7b719c6226a1c4c5ab0c0201e45e586f10cda22f4394872113962f5428e8541155e179a191c5110513272c6de8d26821b01a4086828886132f9418484ef13950a26422800d03e22a846f3425f80520032095cb63161a3a6a034c00d004e04ac03487d90fea0f2c1bb83ad04ce097c19188a305121eec4cf80ed01ca104a144c84d113201541298169036228ca095c0690fea01a43ec812b0f76221c42688990512224421d82ed0c0e227a144c06902561eec443884d1132009c1c48459113e0b9c29e8a3d11aa0a22095c0690fea01a444c87d907722244426800d02ee099c02a8919052a03d40d881d302550ee6034884d001a1f64013805503e20f542d181f50766228a034c02700d21f441dc83cb07a60f663d98cbf19c6090e193824311250f4e01383b9001a1fb4422805504ce097c193889502d22c7c129867f146618cc32b819f03fe2f340e980c118760a621dcc87f004e0ee43d983d319f222221e9c3d519c6224c2d38242877321140068055077222240bb87ed12320f3e07a824714e10ee6422800d00aa1fb419388950767094c3648b1e871f2054689438b950e1014304418788a2307c17e4069804e00340868069030e045405182ef0796338c3cf418780d20434013818706161e7c1ea8ce30fdd061e0c3830b8fd233e43f5418787aa061c3cf85a70fe101a60868027061601a43d387c507160bb4423438b908216ac00684ad030e0e2c421843b1a2d0c2e185825f071e11643ce894907961694133837712320a5408481e519fe1b3c606845710290e3e1bb83cb0f6a0bbc3e9892b04ce04244cf80ed14350c2e256818705de022c18587d50f3a13845ee430b85de0f2c045837704ce0c9c2d1899f140a0c0a034c10d004e0c2c034838f05da3a143d8438f910233e4445406980d20e261c7845903ea1eda034c38908b21e7439d80690f5d0e263e9876b110201a628889cb0e421b64034871b0d6616ac1278513134a17941a9835b1232304c07a8388861712b40c3838f06161f3467c87ce861711bc2d5826706163044679871b11aa0a540e985e509650c2e43e805d85ce11bc4c5871b11aa0174185438f87161f541f5879c87170f541338c450b460c9c50283031a7a267a181c0ed01ca004a086cd490606211c3f08027001a0e2c086825e87170034420810d19f2210a086c1f5021a21221c4c37307650e1e40f8cf910450c0e596800c85e706c4635425f8796022c107ce3305dd07d61ea8e04821b14446e88b1e8147))) (q (q (ReplayFast.packedGroup 6 0x275a024caa106ee0f2c2dc840300921edc0b480cf0bd20a0c1dd804d0cea1004547405d802a21cc59687ac809b1ec43db83d5085622fc1dd852f0a4e2722014c2ab0975009656480bc802f005c01287ed0f3e1f8401487bc804b005c01287a70f8a091c4324025802e01340128177087604ac02e8aa11bce1ecc3d487a3019e36a46308283049a012c33a867313f61b34465811b01721144667847901ee0afc17b850d092101763ce87d100aa0bca012c017017e00944448b2d0f61009600b804d00ba09bc5508169019e36a45918283049e1ecc3368025077102fe3ce8b2d0fa1017600a87ad017e1f2a026c7af0f9a2c0c024c2471b51005e56482ab0f3e1f843f484bb0bd617a458487f102ee10ec1298c29126e24ba000c01700021fca00ec3e51ac90006024805d002e2294006880d04de00041d6801d10f235a402b888f02ee01340df87d6823b1014037404d8392066c380401d901a09bc2d5800d16ea106a000c01700ba01246768d63113a212c0068885114a219c3b98833023a21e409e87d702d2033c000812114da31843198263037219fc74b83da8003033c0b485ab00960144300861d07b6007431f8001034e11dc09d8373009904f602e8017009233b46b1889d10960034442880d04de04540e4828b018203b407281690e0a07744b98a0f01ea137408d88a10c5e14f46b3411d801a1f24452404980922032037c5230a1e1a7a024c0170f72047413780171096003402a82470092223c0bb8c290cfe18cc32b8b8c8093005c02e826f0092015e1bb805700de01a62dd87c280af0f241bb8c7d00ae01a2024c247002e212c006888500aa22944338773106605a453882b501ee19f433f866511b618cc32b81210092272c3778ba51846148c0a7869f0c0606840fb818b0461047600b884b001a21e461587b880bb005c3f9880d023a003400b884b112e22944338773106601740d9813d0fad06fe67a822f086a03d41e38d2f05dd06ce13789030e0222740e38aa910f2066e076828a80bb005c02e888f1d4e229202ec05d1019061e4908e2480bb005c3f98017112e047400b805d0fae229400688330ee6219c09ec98b03761c9c0df88c90cee0ad45e58b8e80bb09bc00b88a51096240c44e805d110a1c0455488791ad20f24076899e80bb09bc481805d1139047600b87b9002e212c4528897023a003402a82b313163144410411d9b8e3192013c6170d420d8a012c2e708de1acc46a8d450962074c2f285670539005e0068017004a009c08e880d030e1fd426f85a5059604f20c3c7f5002a21ec448888719da21343bb883710d61de46b1826f140a227c10787d902e70b9c21d8177052a0a5c0e980f5076e1af435c860f0c4a047c08d8d0500a2030c30084b508ee17f208ec025004e005c00687bb023a20343dd87f511222134137813d09a211ec0b9887b07960ddc2cf858f0bea16ec2de82191bfd05ce0bb8a6e827b005443d83cb008904760068025004e005c406801510f62244676811d113e1fd423d84d102e609bc08b8187133204f410c418785b60e6466d858e823b221c21d884d00aa05dc3bb883710d60b9c4ac818714b6228c3fa834f06a20d6429b853f09b609bc0bb894507ca2a1c10c86bd0ada183c32e82451719009e0128017002a21ec1ea8c27004d01961ea8ce2804f00943dd87f5004a005443d83d5002e0034406826f004e0474177847b00ca253208ec37713b601a42148b8119b61f0a034c3490085009e4268ced110e005443d83d51156228c02a844b07661f64451825300aa1ddc41b886b022e227c29e82550c02009c60e8b89036636145f580c31ace18bc08e40278ca6195c46a86f707d9009600b800d004a009c034880d197e0c2c26f8c8f0bea32fc6e58d63033604545028c4504de0a5c07a81f513be244c2dd85bd1aca128c281852d13963704007871b08761b9c64c86c2845f033c31b8c10841f137c2d281c9179a0e7c07680e5058e129a0cdc11509be2814137819b03eb160c23e826f052e0a540b08c090551066e4ef871706f6163c2dd85bd1aca36ec0c0c52d0945028e07680e50e2d01a60138025002e0034051880d022a01a40c0820f192506060348ced0302134423d894d098a1ba42fa855b160106060c0879f0fc21f743a187e90fd61fbc02a8177033501a60348e33008b0ddc022826f05de266c4958c0d160e02cc1f785bd18fa20542c7847f058105ce13784d108f6253426285f50ab6150c4cc8d65027b16f447e406980d205ca051c027004a005c006880d079604f40c081f50f3e1fa43f580a30fc107d609e83cb030233b43cf87bd0fc21f743a187e90fd609a402a817703361fbc268847b098a1ba45808941094e13d42c781ed8b7a35920cdc43b05ce0e2c0c38a5b06a2102209ec19b079601a2051c5ab02ee10ec4988405082a04ac02a80a305760ae474f8ad50d71028e21d85cb0b56028c09e87270e6a0c220d5c475096101a60c0838700d233e460887af06aa1c9a034c763108601a43d8419b879605ce0b4817319f230443d788410f9a1c9c02a8cd3123105ce3e787b1123203d41238169056a29c433e805511b6304442140f199222be438185bb01e10076300801d0e4e272c5d28c23194101961bb858f0b760d2422b8064822f11ec26881ec821b2124431882f0ede01a602a80688087) (ReplayFast.packedGroup 6 0xcd46708cdf028203ba022c015002e1f5c15e800110f201fc45083fb0087005c15680150096223c0248045002e1f5c0068001019e05a42dc801900860ddc42587f304de37d448b87c3113a0bbc236847f009a228426e852b00ae04246ae870480af09bc14e83c71812058a026cac5049e0e32025c049001a0054000801900860ddc00b811508560f2449e881501de09dc02b4049808a005400b87d7001a033c0b48019075a219c44b81bb050619d433989fb0c1a232c6d4811b0fe6093407a826f1a5e06dc44e8151045a273a022c015002e1f5c00680cf02d20692021c017055a005402187b90002005c3eb82bd10f201fc45085ed1096219c3b98833001a16e4022889715a23174488404581ae06ec1678c610506014433a86730d5e232c04183950af60dbc20e84910a1a2512021c015002e1f5c00681791095005e00a8043002e01240224017802a010c0228017101a09a44908a4d050d005e00a884b001a1ee402a8017111e05dc1798896808b005400b805b10f1005e0008019075a00543ba800d022a010c1fd88a100fe21e46b4842b07920e3c1d18045165e005c23f8d6502d61104346890f0781011600a8019075a000402183fb114201fc6b48879079210ac1d18ce1066a1afc2ed4043809a000200cc0191019007e2c285b5123500660218015110a00042dc8019111e007c43c80451d26100400681770876113c368864711921fcc13782a50272054c15a80cf048e1f5c02487b8808b005400c888f001a05dc021884b110a33b443387731066000415587d7019e1fcc0d28d63113a10ec02582e7019e05dc02282830372069c1ed404b82ee0144126835900d605bc04c86ca808b10ec33686750d661ca436683b108f215dc4dc4019802a00643eb800d0002033c0b485b90086221442588670ee620cc0d2804511422b4429589110bda26440e588bf05c101160678169049e36a415a882d034e1a0c1ed805106b601ac30d4019802a00042dc804305560fec450801910f210ac2ed8cdf0ec2293407e4043802a212c44b800d110a010c3eb8045111e05dc4338773009501164068015112e221402187d7008a21e400085b9001a00540dd80cf050619cc46587f304de02f445085ed117e140c66e8379122e11b42464045801a0054425836d01e6020a021c043002a0004022888f003e21e4024804d85562032024c0490fe50116022880c8093099c0c340458002010c00a826905560fec4508019030e21e2021c015109600343dc80550092203400a8045111e0034021811507c209a400085b9002a1ee40068177110a341c425843b009a228402a8775022a346c3f9816100ba2a0414e8e2f03a60a3c4aa819f19ba07f42ed865b08022c3a02ec0010b7200546838196809b003400a87b90b96212a022c80d002a212c3dc800d00aa0114024c7d7137e3182022c0010b720054021842b112e212c3dc8ced110a0aac13483fb0bb6269c45084eb0a06094c02287f3113a1dd470b84c51c5e162414783a90ee21c32022ca3f0a7a1b82021c0150f72225c4258001001a045443c807f00b6174c45085ed0fae07444064025907e01fc42440178b0a16d42db8346802b00040068115101a005c02284df004a00540458c3306ee010c64982ef08f62f7c4ef891704ee0b0a00ac5b9002a0174024804d0fd201943f58177087602ec2f48b7d08023684067844f05aa0e4c36840bb99da137c5fb847b13be03c2032c5b90bd610ac45f806516fa140c3f787f102d214f41278c190aa9013600a805d0b7204541378a051ab20a5c0b480f502c2033c08d82a90c62088c45882d5033e0a0a024c0bb057901160068001101a005c08a804d004a01241e5804303122cac1778c9280870ddc1e585b904de245c23d82ef008a10ac021404d801a00044068017017e1e7c3f087e9009a1fac21d85cb0fe2136c718404d801a00044068025017e005c024804d0bd60f54455894d07061fba05fc017004a012402685b9022a09bc05f80f709b617a449f852b16fa10bc213839d072e12ac2518069032a35c207bc26f19da045c6d1810d1b4605a412980f71076204442080cf1b522c7c4168119034619fc5f58633023503de1298055172e1734129816910fa1d8c411888b019e36a429e8255105a068c1ed40bf8bd60f5421588bf0b3e14c42948495024e23f44b5404d8b721ef4137804d0f9e02fc2f4893f16fa10bc213839700d22b6205fcced022e1842026c5eb07aa10ac45f859f163a0de41b84049802a1eb43e582bd188e29cc43b40178b72005c012804901160f2c1bb804d02c902f612781bb1b51022e04581890579022e3e5807f145a1f52024c017004a005402e8049108a1f841768a2d108e1fe4424405d80ba1f2a024c017004a012402e80bf1892022c46880bc809706ec21d80cf14860a0c02586750ce627ec36688cb023602e4667845101ee0afc17b848e817b1fc444180bd111902fe00b8025009201742df85eb0bd2022c4418d190fe202f6417876f10c609bc17681731135022e0b4824f056a20b433f8633019e36a4090811b0376069c028882710b62fac43f405d8f7a09bc51689030c2231243e74049804a00543e587e710e60af422c8a2d10ea1fe443b4017802e009402487a70f8a21140da8015107e25242f4808b1091012600b802500ba012405f404d8bd6)) (q (ReplayFast.packedGroup 6 0x594225804b02e61df40dd87930f0216e43bf826f029a1e546b18df51a5e0ef4676414d82c61e640b9877d0b2e1c4434a81bb0f2605340ab879682e71e6c0cf80fd0f0105360b2879b0b22067c4cb852b029a13742c185890b1611fc23e877d095606e40d385930e261b3422587390f121e0c39b82bd1c2a05ac16f87810e9a0ffc3838435014e17f40b7860082af0d5c4a3853d0456155a0a6c7990896012c0a6833d08fe32145208796829b055c0a6416b884e38aa0b2c1630f3237643bd41638b2200020a9c539035505360a6870704da054a0abc26b038a054e146814f85561e020a6c1cd05be27944f08e1f0a6210bc69884a88283099c4d7413d8b2a000209dc221151904ae2c1847d054a089a093c5b90bb104661e48c7c822f147c4f7410d9aea04ca07bc1cd038a0b12006c247001903ce1338d7681e332742e440ef831e064c14a40dd82fa010206dcd650301035e0e18210816b06ec4e7408d84de0a9405a8161011903462978b1a81972dec56e8527112903264c88531133103160dd80bf99a227aa05ec31d001e1542041c853010502ee5d288ed17422512056c3f91295022e0e6828c8107207c3af894480bb13fc604402580ba0004012823280bb000402e8bb30002165c3848729004a01ac38588c70e2a183c33b88c90eee1f6441b80d713d22b5c04182630046022c5a48b8f056a023c530408b949e27a2035cb4f0b5621aa02ec269004a00042cb87150c1e2ecc2d080f5052e1fd2012c05d004a02ec3df405d804a00042cb87150c1e30942d040578c022e3c74b402580ae16e401280010b2e1c2c46387150c8e183c33b88c900b605a406885a1056a2d8c09080f5011e0174035826f1a5e022c05680bb0f8e18640db863b04362a8a05dc0010b2e1c2c46380d116ae1c54307816916c6191c33b87090e522b5c06280ca811703440a88153045a08a420089e906ba1f446ee87d280d7055c3de405d8002165c38588c701a22d5c38a860f02d22d8c323867700fe218c06587d480af0aac01280010b2e1c54307805b00fe168407a808d0fe217b425d40258002165c38a88c9004a05a473f4025804a00042cb87150c1e23240b480d1056a0484047805704ae1e7202bc90b0001009615585b90002165c38a86471192016c03f816901a2346c09c8153080217642f68c650f6d000e024800100fe015c001805d105e1dbc43185950e2a320c3ea80251015017600080030052015c295804b0bda017403588610fb61fec3fe87470fee1efc133804d0b2e1c24385824714761acc463816d1ce2053447182c9196612a4404819f12a501ae00087fd0e8e1fdc739405d809600a402b805d0bda14ac00181f1009200042dc835d1a42175c20082ef0556165438a88c90cee0f1473587c70e7e1f041238a3b04a21ef4137806b0f9a0f440838a23063e0a741bf8d8313a101ae0a68a3480cb103c2524025828a1fc2001c02900ae012403f8065004a000c3ea8a071015000e00085970e16231c38a86770e12235403f87b710c61dbc41780dd14ee39b42e0808b010622cc20e840b033e1a7416482d10afa098c1d780031136193c29f81d70965019602b80010052012c03287a10bda14ac59a8ad1055a060a032c5ed0a5616e41ae85d7080210b4155806514ee1e72032c52b0bda218456884dd18e1015e03580650f761ddc41b886b0002165c38a8c8300ae1f62054c7090e522d3a045c0dd03e6020a035c001009201943fa880f04de32344818887109a250c44f405d8b6e10941ae4049809200a403f8797009617b400087230f021df42dc835d080229da02cca190bf90116561856a805300a402287e70f1a20040a287cb10e60004137881b0eb6213c3c6883f0b2a017438a87130f5a232433b8697191a1e2c481886f02da21d415a82e70bbd00a6022804b00fe01643f687f10bda00a43de800101ba022c3f0402980521f6a02cc045015202ec02c806b100d016602280a9017601643e888450002165c38a86770e12216c413876704de0374641827d0f6615f4646890310fe07644494059808a02a405d80588133165404c871480b300042ca87150cee016406e89a880b300042ca87090f8e1cfc3e282cf017a01643ce40bd84de323448187cd0fa611bc0d740598002165438a88c9078a094430980010b2a1c2c4b487150cba06c41238059091e07e42398b40817700040a2804d0b2e1c2c4638969100e1d1c3fe82670ff631341678a15083a102c06080c901b60afc35d828a8153000403f804500961e4c3c08797087e1df467d808b0f0d026633b89a881170b3c2ca870b118e020e1c8857f116501ae50187be80cb2ecc000404b8082016c3c640458002011444c8bb310e50116022804a80bb39cc000404b8002012c00085950e1625a446d898b109a1f6416781bb196a27aa02bc279000221ec3fa8267040a081c02b40458002012c022855d0fe901160008267008a081c2cb870b11b6262c02bc89f12061eea026c7811d62200a025c55d10f501260548000808b09e4102404398da1c2200cc5b90556176a00ac58909060e3a006c24f0f6d00064068015001a04540008019002e010c022804b111e05dc2dc87d700923a4c21384c119be11f406785d7034a17dc4cb84dd0396070c2518705073a0e8442c87f2809716e41bb842b079224f42ed83a3102a) (q (ReplayFast.packedGroup 6 0x1a74345806f0c5a1c4c34b87150cee1c2405786b305ce0ed42bf8aaf03da2712034c4dd0a4a11f4034815509460dec0e18248879711fc16343c7850a06921dec21b0b1d069600081a509e61e441dcc90b0f61022e073808a876714ac151420b84ce082a0d2c04111220e5c3e781a51d0e259a1d7c47f190906961cb87cf0f22009443888911d0e248438b83dd03490e862da821d04aa14021cec25104e2163a1ccc1f519990e5e0b1888f00821e443b1882310ae065a0b2c67712d205921aec8d50a7a0b9c629835c872b040c043439381d6071a13bc3770b1d03de13a82770025016e02d80f682af016c0ab424980b6092200ac05b00290a9e02d82a6871f016c1c7439180b634f21c6c05b0e3d0bb602d82ec8717016c717438980b6344a1c3c05b17d90e0e02d88c486eb016c533437180b61d321b7c05b0f490b0602d82c0858f016c163431780b60c5a18cc05b06310b1602d82c486db016c3a7430d80b60c321b1c05b10d9021e02d808683d308ec0f4423188321caa08cc42b023105d60ef823081a3033c50e40bb80b600d4383830d062e0c64020817501a100d6000859500b600d41b182c5058e0c3418b8319086629aa01ac70f0e16236c38a88c90cf200d415b80ba847f0aac093417588960f5c11f817486c71bec33c8035056e065a1aec53d15e6359a1aac24303c608b2120c9a1078506862568240832712b40d040038326000a064c0c90005005600a8002868f2774001403f895a00fa153c2a700050c9e69780028647240c001431f9ac6000a18ecbdf00050c2e6908002861314d400142f398ea000a177c9f100050bb6456800285b337d400142d59c1a000a168cdad00050b2e1768002857f12b463342bd9332000a158ca8100050a966568002854728c400142999966000a149cbb100050a2659880028503276400141e783ce000a0efc1df000507960f2800284bf151c0014257897a000a12ac54300050946241800283c7078c001424389ae000a11bc4d3000508d625684e683df12b40f74233899a000a118c4cb000508be2638002845b13240014227898a000a111c4ad0a9508762408002843711ec001420f895a1532103c4ad09c507d625682ee837f133c00141b3895a13a20d1c385035d066e6ee8023091503460d7871880b731143a240039012016c06882b10336045400180010fde016c3e9859103ea066c0df888b07ae034444f876d04de081c0d181b305460a94478847f03220874056885d08ca118c2f885650abe1292103c0d1113e016c3e98893040b06ec28f828883eb100400080d11526227a0d9c19b037e222c1eb806d11e21b9a068c1bf1116016c3e980010b2203442f6889b0366224c0fa8dc2836706fc44581b30856066c1eb88f100da1b9c0c2800101a217b444d824f00b61f4c2c8885f10561dac6e189850e2a19dc0fbce6d1ce20dd449240d1836600040df888b0856066c1eb88090b7222fc28180d103ee226a068c809037e222c2dc88bf0856066c1eb80d106ba149c6a881fd86f20eea0fbc1bf111629140b38bbb030d03ee2ca87150cee03ea0cdc05b0fa6058c44e819b0f2907d638a870b0cee25a40f9c8e50376145455f41ed85b20084011828083b3070c4bd41d180c2349206bc1dd01ad071e1bb83cd074906fe000805b0fa6112c42f882b0ed601040cb8794836f09f4131828302ee04846c08984836b106473685970e2a1c2c38986770c8e236c3668c231a59016e02d87ee835709b44ae41a581da0a3a0d0c267028a16e4151808d1d41060607a8a00822f147c4be405b82c6227408b805b004a21d40728181028206aa0c0c11700b6009443a80e502c622740d288930aba227a02dc11700b6222c0b1889d0f2a060401483d7069623c43da842b0341060608b87950202038402d888b04ce050400183d70301000e0018874822f045c0d9c875035f0094001411782c6227408b80c101da03ac373879502d206bc0ee879515e627fa0d7c163113a045c07587950357242c3da411782c6227402d888b04ce06ac3ca83d705160d2c51b87b5112616543858117034a227a0d5c1ab113e202415586668357058c44e885f10561dac2ca87150e16232446d80bb9526308c4e5832d0175016e0b1889d00b6066444f405b80b61ed40b18dd91139016e225805b10ea069407680e50dce070407e8808834b1ffc40441a18342227a0d1c1a30f6a16a44048183034a137445d8519113506962c184a30a06272c45b85911b85068e2df81a30b2a1c2c46d87150cee16a42e28401035a0a0c060880911ee107c43a41a3913e068c2d488ba8347224c28f889e823b171408e85c2822f236c4b481b1022d068644988b90a3e06c44c389ee8337217c415876b032f05a406785951166261438a82630cee183c1418d81024103ee0d681968187030c07d41978a3209ec0cac5791175064e23d8a0883170b7c0e68a130951062662c8c23152e251463c82368167048c0598bfa830f093c2cd8a830ab105d618e80110012003c16082c50745047e2c6836b12ae0a62028c05102ea047a0c1c5bb03d906061458131026607340be806682f31a2c35141738b76163a0b2c28304f603042be885482af0ddc2c7826b071d053613482670fb5012e3c887830e6e1e242ca87150cee1e1c0b88199130a012c1268c80809301243c6404b8f36) (ReplayFast.packedGroup 6 0x35cc4004431800210b63ad881b032d10ae43d85b9100110a608c8b7c884b00043ad881b08471f2c20ec34d1a99105e43b89bd0bae17646d28527082d0bfe17f8115005207c43f38801083a21ec2d585950e2a1c2c45d88db0dde0cb4464875b10360e0220ec1bf02320c9c0a28b7d01920ecc0c883db01410bfe02482ff10e6165438a865d0362091c56f883e88370f6c1da80d085ff06fc2a7875b107e01542cd87150e161c4c46488db0d2e106c43d85ab1522272c5d1832d0a06009c17f82c90579106e08c83270615105e1ed874a882b16ac38a870b1192236c4d983050239064610d825502aa275429285bb0a0233bc0c88248882705546f6415784ce163a00ac01502ad062638588db0311104608089f6881f01f4107856e83db06bc3e54017802e07b2057c017015d047600b811c832f005c0cb41f7802e07da0dac017036906de00b81b687ef005c71342f5802e0bd20c4c017031101be00b806e87eb005c4604027802e009a1d8c0170f150e2e00b88ec8073005c01c4381802e3a2a172c01705c90dfe00b88fe869b005c6414345802e24e21a1c0171ce10d0600b8bf2867f005c4a2431d802e1912183c0170d3d0c1600b86048603005c30c4079802e01e2179c0170d390b5e00b860085130d941ef4119823216e40d78800824316dc2da80d0823316dc2da85831aca04640008289085e16d42db8d65024216141d482d7038a039418642d7851210bc2da85b71aca16141d4859b0e2a19dc060819f050616e43df42898b6a16dc6b28121001e004405d41218b6e16d42c2802d001210bc1d441198952034e29880d1801e004400480ba814300446b8409787ea0fda035c1c919ed005e00b8001153a01aa047c1b10511020e1b283b907d500c61f680a107d5005e0008031002e0d7c069401781a6005c0418c7d059220ec1a0833f069a166a041c031002e0f441e480d0806300042cd87130d9a0b5a00bc853000220ec00b803100ef1c242cc403186861acc46a808f124d005e41d80970f8e005c15587fc802f20ec0008031002e2a740904031812e1f1c13387e2802f20ec0008031012e1f1c14685950e121c4c35987290d2e2d3c2bb87fd002e20ec04b87c7060e0c14180807706860d0419f82f907620b3c041884f06ee0c741c54031800220ec00b803110c6067c2ca80970f8e1c2438587130e5225a43668121169e15d424687fd0a060aac00c85d708022e6c1934031833e0d0c1a2833f0a2a2d2c5858552802f20ec04b87c7060e0c141808077172a086c01885b7002e07340e28317070209b42c74017860e01dc1808305172a0ecc00b886280630c1c03b8301060a2e542088ced1076025c3e3801710c60a641d98031038a02ec207826d06fe0bca00bc83b012e1f1c08c8016882320ec04b87c7002e104408c886288230a640df8347081f3594069440b86be176201dc03b1bc1102628a80c481b70c3c06d408d828a02321f1c44b07c51016225843087c3112c1f04403889617da1b4c44b06d10fee2258446814711a405143f988c6028a1f7c46701450fb623280a287d7118405143df88d6028a0bec17d014505ee0bd80a287bb110405143db884a028a1ecc42301450f261e480a287a30f4405143d788ba028a1b3c36701450f5622a80a287a7111405143cf8886028a1e3c45701450d961b280a2877310a405143b5885a028a1cbc3d701450d7e21580a2864f17b405142db866e30ba020c5ed008104861a183450b52179a08cc5950e221a541278b6081a303443c4409782421ea416d80a302c6219c04b8343068209e42ca87090d661ca403587e3169e15dc1d887fd10a609bc64683270f120424012884f0d0e04621a6c50505f104860b18867067e0d0417e878906be0be416485990e121ca4090884f059e216c04b806b053201fc431412182c6219c2cc87130d9a1c5433b87090e521acc1648343067e01ac1a680a3169e11345ad857902410d361a1834107ae04642158853069a0e8a1afc16306be219a17ec05505fa0d7e2828598811f15ec0474097812e000216dc44b00810b5e0b88b5a8243052c13e40a9924e2a7c2cc4097812e15d40548594812f025c2ca40d3835e213a068c025109d025e38488d5011f0d041a284b080af093c43b404b88a6113c04b843680830004051804102ee165c38986cd16b61c5430786770e121acc4c280c300963a7c06880cf075a048404780388097028c02081770b2e1c5446487130d9a2d6c3078b6300ae05dc4c2824d0b2e1c4c3668b5b0e2a183c5b18677036e034c50c8b488083010402541ed8b2e2a4c3858405082a236c47641a581d60a2a051c163111e01043c883b9034a0ed412180a3072e1f3c0208791004a21c41e38889043607244ef8d5a834b01043c88163111e0ee40b1888f034a07b42ae888883db0e5c3e780410f22009443883b502c606942df81c909ba05542f981ed0a0612ac15f82db06d201f41078e1c83db058c4478cc70349028e0208791004a21c41cb87cf05ae1ec40f680a303ba1faa0f6c3970f9e0d7c0f68bcd0fd50f1e0d2851f02c6331c447435f85ae1ec40f187ea85af074c12380410f22058c447884300aa16644c681fe82f30c8416b817906bd0ed60b1888f078e223211dc23b15dd07b60d283970f9e067c0e48315111102be21e85930e16236c5d289cb0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0058973036d002e4d6800b072e04cc09880630881002e000800b0f9a27f475a400b8002165438a88c915ee06644438973036e0174005812f00c202ea02ec29b0b7200042c883bf048a09bc06e8def02b60aa402e8c09049e0c4427d80f706d215ba06bc445100602ac073810301ae1be40db8061026e03746ac808681af165440187150cee207c3af80f3130a0914127824d01ee0ec443f84dd01ad03ce0c2816701e6030413e828304ca06e421540f3826e3564031808681cf25cc37c81b7181502ae0d7886e812b330c757402d805a045404a80ab0f8a01ac014834b025a002c3fd40ab812a20443a881f1015610cc422839910820114424894f088d0256016810104e6068c41f80e312a204bc0ad80dd1bdd00b60168095109101162ca87110d2a1c24394853d0089025603f883f0732210429e88110ea2165438487110e521a54022c24f0aae26142aa8325012a14241728b42805b01143e2802d0a9e07c4055894e808b22bc01684dd022a2f340758028805b045401687c504ce011403084470d8607040d28028808b011436180e701e501160ee81c1042500b602281e1065208140168383020605ec09a8397086500b610b89a30059081622382e0808b018c12d8217134608540cf86c303a6072c422846f0b2a377410287090a06213446a80410089078608a832903c2040c0bd812f0262111c1cb802883c30ca408a8383010e07841088215033e111c42280290aba26241cb884d05920fea194c5950e2a232422582e1908a02ae2ca870b12d21c5433b875103760264170827b139e008413180ab0652068c344444b86ce1b0c0e8824515ed111e03083670d8611160808ed0886706bc41f436783ba035c1c18103053509fe1b3820684c311241fc402d805a1b0a0dbc0e301d21be20dac7d509ba1f420b2c87b01d21c3a08fc02f070d03de0da811f1146202c0d18877036e20bc3b787f101ee220c0b2835f06ee0e942dc8ccd04fe07d41ce40f78fe2047c45181b5034621dc0db835f01ee030406783a507561e5c1bd82c90b2a1c543858677086625a4130806d140a004a130c2e1112903de40581b701ee20bc3b785971cda22cc38487150afa098c46a867708660d344d48283112a067c0dc8003109200ec4b841b7836a068c43b882f0ede0e5c0b2c1970f2d03de08f88a30b72068c43b81b506be059444a80cb06f20e8c40a849901ee163a0b2c503023e228c0d18877036a0d7c0dd85950e2a059438541b5836a06dc3cb41b58b2a1c543078677105e1dbc0da41b78b2a1c542198849036e39b42ca871511922bdc417876f049a069c0dc85fd05ad06de0f88e6d0b2a1c5433b870911aa20bc13d82830fe2202c130857d04c603646468323007625c444141b5819e06da08fc11f105e1dbc0b881b51309047e08f8797087f033c0b485970e2a1c2c464867711b60ad4141827d0af208ae11585c2823f047c2ca84330e29047e0d18877087e0e5c578806d11e2047c00980c1030a20bc3b78597151239b438a870b084210340e3c67711b60a0c5d281b907e9047e0d18877087e21241cb806d11e20e940e3838d1106165c38486b3023e1fc2221c17d088305ec043411f85de0774173811e887f081444a443786f60b12219c677119220bc3b7837f0f6d10c6012802884ff038c13f442b8bfa0d0a20ac44907dd0fee1af83aa87e30e5c1af88f082eb086c11b89df02ea0c5a1f1c52b0bb5024e21d8092861b0394076830c848316341368240877f010420142ef83c60bbc14a404b8e261b3438588db0b8a16b40254357839205520f7c24303c60a92011c8c712d22f62003c1c9000e01840e8820b042609640f7402180460084141432f83720162170c1bb196d0af61af85d4808716641738042850b10841c5424b8b2a062638a88c90311027615e8057013a21ec43b8519159a092a04ec001057a21dc04e811910020aac17085d90a5229041df424b80020af443b824b050a21ea125c24b06ae0ed41974357813a0464219432f813a046419785290e960f6c219432f813a0b84400424b80020af443b832f0f5a092c51c432f80020af4197809c866705dc522432f90ee20fc0e480030a060d5c0c342f792ca256c6ab8718857b027400082f70eb6206c15e87ad10020b8443d82ff998e165429187150e16232446d838085c3046415585d6857b0af404e82f7039213742558155057e0cbc170802f02821f9a17bc00105ee027215ec001013a086c0df875b10360bdc25282bd00ca072419987ad08560bfc20a813c85ef140c2958cc710f502760b1809d10f21574439409d805221ec17b809d0f5a21ec40083c38fce16e4046409d82c621e4169809d048e2dcc17f43bf87b60ed43a542d3907e1f9c085c87302c621e42ae887b04ce0b4c43781f502c621e4439809d005210ac08a82f7050e067c6ee85030bae16d408583e308350bde155880082170fc42c285b507860efc20d810b07f50b4e3f382e702c621e4439846f0b321c2446a84b1037b17941504179837a0b4c247409d88620002044c46f0112164428a87090e161c4446a89690d2a273c2458559033e06f40bc82f115ca081c0e9809c803716546e787150e161bdc32e89690a2a06c4125820109261564655801b05ee05e2218c05716d600a20a8c0c102a110ae43d8429005210ac21887cb0867) (ReplayFast.packedGroup 6 0x58c2ca87d6832700cc3de417981ee1f5209dc1af10ed01e614c842917a201e2085c0110012003c16140e784a20b1a055c16d067d01e608c830a80eb2abc4938373067d00ee23780750b321c544648c650e1223544c2824d02762614126824500ea166438488d50e2a19dc3858969119231940d1803b08de0b9c25880c3139e0c544bc8503059201e40c280ab03c20c9c0de40ab80ea166438a88c918ca042c38488d50cee1c2c4b481a3007605e407380c303261edc181835f0155078629b856f06ca04840dec1bd0fe9048609082bc82f311bc03a85990e2a2324632870911aa19dc0dd827b130a098c126807881cf01d42cc870911aa1c5433b870b12d2232463281a300760b9c23784b10a6e05e4061810b0faa2614122824d00f206a44e783150a06039c1af83270baa15bc1b28b7681cf20dc3ec81bb04f6099413180e6832701d42cc870911aa1c5438589691192319423788db130a291412688a30a3e27bc09dc1a900f1042e23785990e1625a438488d50e221a541278515139e15640d4835b00f100ee2378179103635140618487147e1574014887710f60c9c01d82d30f9501d60d180c308de165438487150e16235446486770c1e25a401e8c6502f22614127824d03c201d4441886f103e15744438803064e16e408581970f99042e155840a815b0f2447d4075849a093c122846f02f2030c24382d70aba01d443b87e7103621ec193810b040e1f2a03ac1f5079201d4407835f125602b40bd407583ea01d407b88a30fe21f54066c2ab032501d61e480cd06ee01d447d892b078e03d45fa83a4819b033449580ad81822cea03ac3770792121c03a87f504de23ec49583dd01ea042408d80c1074a0ee41ea8b81015a2fbc154813b0add07860fa820503c20b5c2ae820703a108160f081fd00161e343c781e306ee08143be82d7040f06ec6be420584ce281419e899e83fb1ebc3bd8ccd0f59078e3c683c90f1d07863d187dd00161e0a0ecc50d0a420c720ebc00b199a1eba0e8c1e30fe9030e0b885930e2a232463281d103ae164c38986cd0e12235423781d9018607820ebc46f0b261c2446a803d03a20ae451c824d05ae192c0b88715119231940fe82cd0e1625a419f850d139e06a40eb41fd88de164c38488d502e2074438986cd15ca12cc1788c3483c71e7c620877e83c30bc425841d983b2114a0c6c43917e1030e2c987130d9a0784237870911aa00f416b864b0bca1784227845107d20bc43768ae5031a030a0f0cb6906b207661f3845080f30b9c01e80c300f2193a0e8c46f0b261c2c4b4848b03b21484286848f035206c438488d5007a1c4c36681e10c9207440eb84b3067e17940b741e18b261c2c4b4846f09160764290850d063a074620381d083b3147c28185930e1625a423782b9106e123c0dd87c103a2100400c87f683a3164c38986cd16d21c2446a8171089e07442f2898283a31484286846f007a2b8a099ce1b06d1026e098809b026504d6133858906ee0dec1bc805b094a12a46b282df063233b40d981e5026a2b020dbc5b51abd06961d483ab06ee0f82089c37b06ee044a0bec44307f105ee1bb83c9074905ce07583aa826b13fc119412f80b60a32096c041085104a62d685af05e5049608c83bc810f0574043412384e23502061c1d7096901a626e837915ce01a46b2403b818600ec1318ca481e7078c725402184f632dc4b7826304ca00844dd40e780761882055c3910751029667c8396811308740b94077884e16dc0fe407586be0eea039c10900c30f24495405d82062462019c033022a00a4019805d00160eb403080e900e601dc08181230156039c00080890b2209fc1cb807504b6081a03ac0a5067201d41fc830f0891022601980e7015601cc03080e901c61bec0ee83850fa2017410a824504b61f54044859481cf01cc03080e901c61bec03b810303ba00cc3e8800b075a0b2c176825105a21f5c3ea85370c9a035e6e786f68157018407480e30df609c41b1407780c203a407189730df501ce03080e901c61bec0c280330fa21f0400581f1008e04943e282b108de0b9c000859905421c24389843d11aa1a5c57284b105f614fc16681d70ca20c1a030c05d072e01cc0318061010e040c0bd813080c301cc00080330fa20174030855d0fb10186030839706be205c1d58d5905c60ab419a85da80e701741cb80330fa204dc0be80770fb20d7c03983a480ef157400040738b1a0d8a019c05d00ee018405587cb072e03a4036813700660ee40be8072815701fc03b8005090e01743ea81b50156040c0bd80d71a0101de24380e70202040c03b87d5036a02aa03bc00100160eb467687c500ee0c7a073c00100160b5407387c500ef0d7403b40e7890e1f540da83671da21bea06bc39703d902ae1c1836703a21bea02ec00b02c61f5c3df826f00ba0c8a019c2df039600ca04ac53f067d017624d87c48017002c0838a0b0b1a01741e880ff078234041e9817d1bdd0176000800b020e0b5475883990536282c0fa859905221c4c21a86cd123a02543e5400b822a01743e68267015600a4075828b1d7e040400588028157050407580aa80bb0004055805d10fe035c1cb8a391006091400581010252093c0ec80f70df213740e8405d8156000440f875f00ba0e5c2ca81710e2a261433b80dd849a0ec202ec0d70001)) (q (ReplayFast.packedGroup 6 0xf6c2148001009600c40348028806300ac19383db085200c4032807100f60a5a038c39706f20c3c0b08071079e1a3203dc02b0b6e0c9c205804b04de0ab2038c397162e043c002820480cb0c9c01583db085201dc032804b00020c9c01583db085201a6218842d0f950196193802b07b610a403b8028806300ac1ee837d0062005408383d1078100c608a802b07b60f742db837d07fe012c0008327085217542ec8503055a04fc03283ed006205fa032c3c9042603140f6404b80ca0c9c01583db0b6e176411f8429100e00040b48985048e012c3ed87fb04ce00ec1914065864e00ac1ed8429002a01941bc839701a6020a032c32700560f6c214802880570c9c034805300fa0d7c09082bd06ca160c2c285b900ca01ec04f8087016202cc088809f0bba0c440fb817f0102056c01583a912a20b7416082ad047209740e081df033900ae1cf833b005601c2088c99307d502c6029832700fa0af42dc835f0bba0e5c5828816810f019403d809f00a601f41af832703ee01a414a829703ce021a03dc06500a60c9c03e82bd0b520d7c090836500d20f7c1f783c9086a1124040807b016215a4121825c8163000429b8a9d0bcd0196193805300fa0d7c15e85b902420d940fb806500d215cc2b7825701620a5473b87bc81670574059817b022102c6193805300fa0d7c2ee806902420d942b98243034600042b7825f016204c6485801481630e5c058407d864e019410b843100cb01a419384290a56086c0df83b506be0192034c001064e01f4214835f083604c40d781ed0eb6206c20e80690f5904c603e832708520d7c0d7809c80fb0c9c10e80d1083614bc2ee8131042e0af40fd821d01a214bc19381630262085c15e85b90b0a160c1b282bf046a106c0fb82090ade083c03e8081041a0e4c1e4815e841b0c9c041839702fe1052104c20d041208e4145819d0619057e1b2852f08360c9c14483eb02be0e0c207817e843b0c9c1888527024210c410bc001013a1f2c3ad881b032e00a2109c43110e501a6293831108fa01a2103c4710a1a12320fbc5870ba907ae0b187d683470004025c1a30f5a1cec3d187a105561eec0f581f70ef60e5c1e6817108321a143d78af70462165c291804a83d71e7c3d082ab0f7609a40d187ad03d61ecc0fb877b01d6082c0f181ff8202026a0fbc73b0f4605ae0b4816a83e7308c19f8523198d07ae3d082ab0aba1eea0f1c2eb051504c61c2843082270d4419f40e5863e084c16c4063888604dc09880630729019e033807b022500d607580e501da00d419e408387462054171830f06ca020c62583de83b7002c3f441c780261eda0a7c011029d069e26e8154829f003c0048129806a1c1a093c8d319ed047602a8b65045607fa009c1270f2e202c00988a302521f54155814e8027058c4508cc7024e1e5c0b188a11016140c09487d504d22a6403581c9023a35e4075801310ee2e2c20f82c90d521652094c16301ee228202cc52300b204a2093c169024d061e13181c6824f049c4518163114220bc3b7816b8b32261438588db18460a1454941279016058c45080f7004a1f5443b82ab024d054e0e48374824f259c4908303024d053e3d5896712b6004a093cb51051d04760e48269051503f624281db043e067207cc3cd06ee31f447888150581007638a870b0cee25a400e40dd85820e9a069c0eb02f502c62218288815f02743e5408d860a1a92037c26b1b2901a626e806480931c5438988c90d9a0ad412281ea8043165438589690e2a19dc061801d8376008200ac781003a1e6c00a80010b22012439b878300d21df41df85950e2a0d343bd877f04de01bc06e8793029e081a037c5b9024e175c34d816a80d3000400a801d0f360aac2dc85950e2a23240b88c650ef602343bf40538a4e14bc068401d800216ac53a8014802f00042ca870b11b61c5446485ab002e04741a282b4802b1dfc00080150f36165438588db1396148c38a88c90e6e1e0c00e83810ef500763c0826f002a1e6c00085950e16236c4e585230a0634ac3cb898b0f262e9438a86770e121acc2d58a91080201241c287370f0601a426e80d30efa1e1c00e83c903c633b418f80af05ce249c1db8053016203e4316806e803b0e8c1d28c3f018209941318283033e06e40aa801d07e9034e0a08a050679005600a85b90f010056024835f01fa1e4c0f98797002a1df400085950e2a19dc39b8783148a07dc1a181a712490056024835f002a00643c0401582a601241af80fd0f2607cc3cb80010a06093c2c987110d2a155429e80d3002a33b20a9c04906be03f43c981f30f2e0e1400087370f060f240f18ced0f0e164c38488d501a616cc173878102a600642818217030d034e024835f01fa1e4c0f980010b221dfc10d831f02ae04d41bc852901a507ce1938b7c81fb01241af80fd0f2e0c9c15e850303e61df411f878083e7031400040fd8002164c38a870b0cee25a407e81f30ef903f63c085150002164c385896900920d7c1c2801b0ef603f40cf81c112ea124c19e837b18f5085e1a9835b067d08562d588bb0001084e1bb8cec840f1e5c520800083d710042e8864281bb00040b887370f0616544c287150cee1e0415580dd0ef9053e0b880010a5613740a7877d008204b42ca898508021c4c12286cd03d615ca102c35f1a9d07861af85da837b) (ReplayFast.packedGroup 6 0x1e9c3d9803b13fe03d415840838192051400a816904ce0aac146819f0196020c3d340cb800235340b480011192183c5b18c6501961e8c3d982b500561664126870b0e2625a43668ccf01990326058838500021e842ca8715119231940b8802b019102d607580b5002901360f8806904f2000402687e10fb61fb43a187dd03a20aac1348d1b0b3205a409c87150e161c4c32389690d9a2e444c28013049a00ac66780cd033e08a40a8828c819b0c040ec820709260b3419f404d8002099c19180cd0ff6201c061803b0b2a00ac0b4870900260d7402640d58e2a2324065c16901aa31940e340c9900e006c4054069800202c444c80690f76165438a88c9019239941c280010036001600288a28193000403485950e2a23243dd89090f3502d60608b4480d3226442680b5000216543888695130a14cc06180df1146001403440b5909a22640008533056600ea034c1690f35011e41b87770839008e41b8777038610743dd40058056013c1cb854f01d6043c011889900d203240658005038a031a011c02b02c62294027839701d6008c1bd8cf711e20e9c164819f0056058c4528989008d008e0278397029a03ac651828b0f76067c2ca82470e2a261432e8167143d0016015804f01d60e5c01181530192032c0e2870f000a1fd2023c047090e02c2023c02b02c6229441b8777016a1eec0d882470b2a261438a816702d219741a6879b04021f641cb80eb008e04da05ac02b07720f645c081ef0fe90256011856b07ae15b2011c02b066e025406b8b8109f613dc27c854f00d2226400085030802008c06e802b109a1654385896901ee074c3fa81ef016a1f64310888706ee055c3fa40f7805621342ca870b12d213b43bb811103ea11bc4e780f70916067c0d482c9059a04bc05a888702421f62097c46f0b2a1c243598341124e04ae2f2804282430f241bb83a702ae03ac01a82410339044612182a481bb00ac2818001012a153c06b806911321eec0d885950e2a1c2c464865d12d20ba45b78247078a0fdc0fc40d78002140c200872a8047213444c887b059e008c062c70b0b3100462818cc7018900261ec839701d60024008800f058a0372064c39701d60dd204ac3d9009d020610d815680f300ac08c80790a5606fc0648255010101fe213837907ca0c3c00085910f8a01fc3e88bf90f7a165413787151192035c025846d00a2025206bc02b072e04840bc409587c200cc732879c80a300042ca870b12d21c5430787c10e7e0f241e6877d02ee0a5c07a89ff00a2030418083a903b22dfa03fc09504360c3c03f87d501ae0c2203fc095043601fc00c80d786f2012c3de409587ca1f0439f87c5012a14f412780d70aae15541ad83250a120cfa06bc0d70001025600084870f821cfc3ea802b009e06f438487150e261c4439488c90d9a1a540b88c650f3a1ef40da80330efa044404a81cb090e0b7c25589e116f203a4090cb910ef9025600083e506e21a3421a8121038e00ac51c81710172093404a82f4824314f41278b3d0656155c2aa85b1064a0cfa088c0250032070c0ee8aad08fe129c6b2818306f2048a087c3d912c50126024802a81ef11bc0cd409d883a000201fc485007d0016002809c81db261400040e1837e064200fc01f0941036e2c6812e800f137400340d389ba0d9a067c4dd06ad032e076818a818f10dc1c44069890e01a2062c1631c4102ce29383a0816310c400c40af840608ea055c39702e5027e005831f075a33b204ec0e303fd023e000843f011e20dc3bb8196811f2e4407b808f005604b40bb85970802261438a86770c8e033c0ac82290505023e04788270ece065a04cc3131a55023e0678098811b00640128014810f036406383f480f70c4406d4057837e11f412a822e809f06bc00c402f8b2a1c544648677065600a646b82d6803300a400080190b5622ec2ca870b11b6206c3ad850f049a07ca014c001003216544c285ab11761c2c46d85c5065a206c3ad850f184602aa00cc81b0eb621ec40080190f5a00a4015813b009e00543f380010016011407940298002013c014802f1471013e000881b0eb6065c3e5887b10020aac00c83c30f5900be12280190f5a21ec40085b9005e015c015852b09ba010409685730ad60cc4202831b07e6013c0e181cb151a0dbc154404f8b72265c1d9858b03420aa2017c87b00321eb4400824f0f9607241558269051a02bc2dc813b137a14ac64283af09ba0f8c16d84ab080a00bc1b683f30255006643d88010b7200040438873084a0aac00c801b082d00661238801084a09a443d82ab013a00042c880870b2a1c2c4b487150cba183c01488730eb605dc201854f0032013c0d8808c80330aac04e85950e261b3438589690e2a19742dc84530802006452985030ab61bf4047404f809e067c14680c114222d5403d404f95be0804027807a811b0c841928492810f000440d875b084621ec40082ab04d2021c17b828712ca073409440878002021c0708130810f20043ff887a810728ec0004081826615a203ec379072e0f641d2407b811a0d8203bc5191576272a038c427025901a60658219114501961bc85b702ad012e1378af480630774507402b809600c43de802b064e01941ed842900d200541cb807680d3000401887dd0e86065a032c031064e00ac1ed842908621f9a018c3270056))) (q (q (ReplayFast.packedGroup 6 0xae415d85950112204438987a30d2e2e7a012c0b50025005e3fa800f001200040588017033e0094071811d009a1e7a012c19f000216ac13c807d004a05e428c8099049e01dc0a488b4804b0e5c09d813300f62c540a582a504aa03340c780af0e06025447840178e86000413c824b02f2375c098400f8012023c00a400982c6002400b800f114a099c01288a3172200540758145179a037c25f870e804b04ec099807b0096038421b808119b6203a007c2670002003c01980eb028a282c5e68ced01be10dc040802501ae2bc41d4403380020054007801181aa1652007c267027604cc03d80e1009610dc0198081141605ac6768347001e0044097404b8266099c09d80df03ca0a4c0ce8093029a097c0258224806705640008015027604cc0708437010200cc2ca87150e16197446d8a9313961004281838f0262032c1e4819f024e33b411681d316ca1fea019c267006505660cc80008067056401981a3050d038606680e101e105ae0a283fd062e04040d54025827608b411381e709fa152200dc0250035008e011801a80f301e400d41618796006a008c01100350206040801a80f701ec00d407180e2006a0afcd9d0035015e02b801a813f027c00d415d834e006a037c06f0035056e0f1801a81cb039400d415382a6006a0acc2ef003504b6096801a8247048c00d40d381a6006a06dc0db00350496092801a82af06dc00d4135826a006a08cc1190035001e003801a82ab0f8c00d415182ea006a0a6c4130035033e067801a80d701ac00d414b93aa006a045c08b00350516105801a82830ebc00d413f8766006a09ec2370035000e001801a8277086c00d41399362006a09bc281003504ce0df801a82630a8c00d412f854e006a02dc05b003504ae0a0801a824f060c00d41219c2a006a036c06d0035047e4af801a823b2f8400d405f80be006a08bc9d3003504466b2801a821f0a6400d401f803e006a084cb1d003503de5bd801a81e714a400d40f1894e006a076c1c30035039e0e5801a81c3073400d40df838a006a06ec5310035035e24f801a819b0b7c00d40cb8946006a064c4a50035030e255801a817f11f400d40b589ba006a050c52b003502260e4801a8067006c0d1892105d5005e00487d9002e006c01981eb0e7e086c1258179037e01ec66385030f7e0a8c02580e10141005e00d81bd0e16236c3be801903d61cfc10d80171a561efc5f38179011202d4676835480970de402540b5803606fc10d807b0efa1e740f585ab0b2a1c54385865d11b61f1408e81d3054a2b64048c37900961efa004c7f50f7a024400a8001016200243f887430495002600d80eb00fa0e5c052821b037e104c0e681c5018e0024152825503d20252058c743002d029600d80eb043608dc4ef81c900d6129c034828a812302443fa4093803606fc0aa409180021ef42ca87151192242400d85ab0e16236c3cf81c911ea000a044c01b04360f241a48276810b305408f8c7c805f1eb43bd81a3010a1e7a00dc0010036157401740838f821cfc00b406984d60b02029c77f011e1ef2028ca650f4d00ee2c4837705a100261dc8008805f00bc44c803b0fa2209c3b38001027a2a4c73687150e161084206867711b62e94179832f124901361238595130a1c54385867711b6378c0a58cc480770004109801b00760134028879301d60e4c43f8391014a0e92028c01b104e1d9c0b5404d8f66091c0268b6b0f2501363f6801b00760e4c43f812719f203ac5e680ab01de092201dc03b06be2bc444c403b8332006a017c5bf003500961cd82df070e385200cc02f04d201342008001003200ec45c80f0803300040268115005e09ac1368129004a00642c582df039a12a4028835f084e29045bd4051805e0454012801904d609b4094803504d20abc6a3404d805e09ac0128019006a045413681291b3a00ec0128019022a00bc135826d025209a401a8d9d100e1d4c657870b11b625a41648116805f023c01787be808b023c0de89070e2900be047826f0f79008604787cc803b023c3ec401b800202c401d801b0eee20dc44c87d9011e1e6c40785950fea02743dd800b004211bc00e812b054100763bb83850039008607987f4803700ec05880210fa2006c017805300fe1efa017c02b0f8a00bc3e6843b000200ac2ca87130d9a1c5446487090e521cfc3e0817102de114405c834f18ca030c57b879d048a0bd41218090805f1f14000802b02e2165438986cd199e0ddc38a88c918ca030c3ce87bf0f7a16e403f826f03de0a5c13b80d1021211b4073842f00a2205200dc00102f200843e287d101620e1400085950e221a541278839003626143ce81690f7a00cc00a4021805e008442288270ece000440385970e2a023c00a834d0f661fb4137800b09360c8a010c02f000201140bc8a03016201040dd85b9070a00040b8804d010601a42ea842f084e03440498751108200841bb80b3053e0222049c0c30b32095402440838a0602fa034c5d70bba27cc2da842f01a101162048000805f0004015817908121fb4403826f104e1d9c000802f0f66023c00a800100160114191404d82e200041d6843b0b2a03b438487150e261acc33b86cd1d3e3a6c04983b0807701a40588001009a00ec3f0879f0fb6165438a860f016a1ffa01dc0b1000203240a2801502d2020c06080351476) (ReplayFast.packedGroup 6 0xac1af817902f630544d580130a7a00643ce81b30f4e1ebc0648043033e15f44f5401980060034013835f00fa0e5c1d5811100560e9460a801307e201b41c680ed01fa018c1118ab504421f6a00bc019005a1e743dd873b002d00b600680030032165438986970e1200840168af10fea002e1ae800a805b000c0068021004e01f41cb88f100da05ec1d583a5182a0e340ed82c902220dac07682e705f202a407e834f086a05f200cc003003a0e140fa802d0f3a1eec39d87a30f4e165438a870b0cee236c3cf81fd0062100400c4031801a009c1cb806d001a009c1cb88f1006206141c6402d801a009c0bc807d072e0094016819f01da039c00f8437074a0e9c200811100661fd403182590a8a0252019c5950e2a1c2c33b88db198900c60068003004e01f41cb83ab074a04441b584ed01522a4c21e8421010e006a017c00d004e0e5c478817b00c900b60bc8025001a009c03e839702ba05340888be8804f0004520817114760074006800700023764520817902e2009c08c80a1003e04b40208071080210bc2eb802d0e761e8c5a384ed0f4e26142ca824d0e122584024872906a214dc0c6833e805b05c4012898513ce2582013c00d000605640fa884d0fea126c0eb400781d60e140178003001a071c0358007011200940b0815b00d203c2010c00d000600b43f0401f801a064c3ce401d822a003200cce6d15222a242e480d900b1005628c8195116500460b380a2801b000400a8011011a153c00a8001003200342cd871511920074484804a803b000400a800d0b361c2c46d87150c1e23244e5852302d23194611898516c61e8c1c5400d803200ac006854f0112009400f801d0fe9007e00680cf0a9e00940448001002a165c38a870b0c1e236c4e585030a46030c02f8111006a0f940958169130a2d8c3ee838a803b04ac01880348033003400a800102b2006400e8119003e05546ec81a2803f00340ac8015003200740008177080210bc213814f09da166c6ec8a390e261cec3d187a7049a1b34667811308a500760008dd90f75006600c8089003a050401a812b00ce0a3200ec00102ee0074060803513fe03d44b987f4803b04ac3fa400d811a0054000801f003a00ac0478e63002a007c00e802b011e06f438986cd0e2a232438487290e7e1f040bb80a100a6153c012800d004210ec22880b9069e0ad4122824d05ea14dc08f400d802a000404781bd0e2a183c00c8177023216441d683770246163c02287bf049a01fc090800d018610bc07381a50df6030405380390235007e001854f0002005402881f500ee164c38a870b0e26232446d86970066023c5f3873f0f3a015400f802105ce3a5417e83211746009a00fc061003e05ea019c0030002005402880770b261c2c46d87090d6616ac029808f17ce1f0439f8ba50b86148c019802116d6093403a40338006153c01281f506ee02b41e48073102a0f7409481610065014600a808f0105012e0e3802b0f7500ee3ec802b0fa900ce076814c803f03040c0401b8b2e39b44598715030e1c2a007c37b01b500362c1858b017e02f2004cbcd1232040402d4003809e058c00080090232003c001804b003e00cc028801b06be0e5c1f8802b00da05e400680bb04e207941ce803b0a6e16544c2871102ce1a542ab834f053a040c13040518012007c1338013010100ce007813b199a0f341bb8277022e33f200dc0090006046400f80330036043c0bc8401009637640b8805080670024001801f009604640378ced0065004e08c80128067046402b85d50066100a037c00f02760f340428276803f04640078379084e0e740928273062e03a40af40038012003c00f835f072e01b400180eb018e01bc033c2ab0fb5000e004801f00f233b400187bd0b2a1c5446486770e861f741bf879e80cb01b41d2810d00ce026a001c00f06be0e5c036802b07e204ec09e806500ae000c09b82490195019609e831b062e05440ef80ed00c901e6007800907e20e5c1af811902760ddc13b839301f209d415681e100ae0f741ff83c1020a050a02bc0dd01e6034200fc0570fb6003c07580a5001209a4155808b051a01bc21b801f084e10bc0688157080604cc05981470549015e00487bd00ae29040bc40658a9208f41084057808201e200bc0fb0f46092a004c017000200240258057008e1eea02bc00904f2015c0bc85190429015e025827901220194099813b00f6012c0078ccd020e0ddc1e0811701fe025c0a6810b039e079402b4091809609e400783cd00cb331c67685030065012e04f800e8013003c08a83850012012c05280eb005e05141238bcd033e037c15b8cc903a61042025c7c1001100ce0988cef025d005e3ee8016801f058c007401381ba03cc05e400f8026003c419878300660464072804b0f4500ce0078783011e00ca025c2b90576012c4084033801e20cc41b87830f82165438588db139634ac281882f006604c2007c001002a023c009800f002a019404880dd01e6053c1bc801902490246015808117221f52032c013001e046409d809301ba03cc048826700ca02f2048c0910211024e009811901ca398c040c11901ca02041bd813500b604fa009c7dd0002003c009801500562e443f84077811e1f12009c0131bb21e7a009c0130112014a009c015001e04fc19980128097166402a86228067)) (q (ReplayFast.packedGroup 4 0x16542be870911aa00f429e898301390066013801906be1cfc3e0801500161654384871114761ca434a816702da00340018253004e0e5c29e85570aaa0d3c19283f905ca2cfa00cc00b005a00560058017018200546f188b101890056013800b0f821cfc17f803a8017000c00f80170182009c005802b02f2165438a8677050622cc2be870911aa00f412781b9130a0d0c3c282bb03a9002e00680030032165438480150f761fd40058020802b005c0608019002a007a00cc0170182007c00c873b0f461eec2ca870b11b626dc6118421003500660068179002e038c1c2801902ca034c3fa4019801a009400b80e301d20584060859511661c542bc867711760a0c281819f0191005e001800d004e0e5c0b1807d002e07c400c802b07e20d7c0368c15135600bc0d9838d002603bc0644019802e07c401185950e2a232433b865d006e0064195803115e220dc014403195e21f62016c1f10b2a1c5432e80370f8206243ec4023802e00640118af1008d008e0138af1007500660068027002e01f41cb88f100da0eac1c68111003206b4123802d1992074c0118aad101d00b60d6804c8033000c0068027072e0e941b583ab059205ec00b87c50f9a165405482e70e2a1c4c21a88c90d2e0be41a780b707f1005e0068003004e01f41cb8163002e) (q (ReplayFast.packedGroup 3 0xc00687110d2a1c544648009000a003c129800b0a9e009c075807d072e058c29e85f10fea155c02e8eb1069e11240088c64801300340058007000a03ac01383970b2a14643958715080219741d2803700121f74125400f801a002c003800501d6009c1cb81a30e761e8c00783a506be092c3dd4007801a03ac013839702a500160068003004e002c075807d072e058c00381f1000a00ac1f8835f01ee04e44d581b30191001600680070016009c002800d000607c4013800b01d601f41cb8af1015623c40368817074a0e3466381110012016c3ed8503007d001e00e800d000e002e00180170182002c00a80191166) (ReplayFast.packedGroup 1 0x9e00040068003004e0e5c0b1800b01d601f4002854f000e00241f8835f074a30544d581b300b6004c06440098b2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h44 h52 h58 h59 h63 h64 h92 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4056 u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z996 u28 28) u52 52),Z2329,Z3325⟩,⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1313 u30 30) u58 58),(R u121 Z2525 121),Z3617⟩,⟨Z522,(R u37 Z1873 37),Z2748,Z3833⟩,⟨(R (R Z807 u78 78) u96 96),(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3944 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1067,(R u14 Z2349 14),Z3390⟩,⟨⟨(R u71 Z369 71),Z4162,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1494 u95 95),Z2586,Z3689⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1906 37),(R u22 Z2772 22),Z3876⟩,⟨(R u22 Z865 22),Z2161,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3983 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4106 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),Z2409,Z3452⟩,⟨Z440,(R u101 (R u65 Z1692 65) 101),Z2632,Z3754⟩,⟨Z644,(R u37 (R u7 Z1971 7) 37),(R Z2829 u23 23),Z3904⟩,⟨Z892,(R Z2219 u123 123),(R (R Z3179 u58 58) u64 64),Z4020⟩⟩,⟨⟨⟨Z181,Z4123,Z181,Z181⟩,Z1235,Z2482,Z3521⟩,⟨Z469,(R Z1760 u100 100),Z2691,Z3784⟩,⟨(R u71 Z742 71),Z2034,Z2900,Z3924⟩,⟨Z948,(R Z2274 u100 100),(R u63 (R u31 Z3226 31) 63),(R (R Z4038 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4060 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,Z2335,Z3333⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,(R (R Z1337 u92 92) u122 122),Z2560,Z3632⟩,⟨Z535,(R u37 (R Z1888 u5 5) 37),(R u22 Z2757 22),Z3858⟩,⟨(R u1 Z819 1),Z2126,(R u121 Z2942 121),Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u22 Z1088 22),Z2366,Z3425⟩,⟨(R u1 Z389 1),(R Z1499 u95 95),(R Z2592 u122 122),Z3708⟩,⟨Z581,(R u37 Z1911 37),Z2784,Z3880⟩,⟨(R u22 Z871 22),(R Z2168 u122 122),Z3105,Z3988⟩⟩,⟨⟨⟨Z155,(R Z4110 u100 100),Z155,Z155⟩,(R u22 Z1194 22),(R Z2434 u127 127),Z3500⟩,⟨(R u14 Z447 14),Z1712,(R Z2644 u123 123),Z3760⟩,⟨(R u14 Z663 14),(R u101 (R u71 Z1997 71) 101),(R Z2856 u127 127),(R Z3908 u29 29)⟩,⟨Z905,Z2250,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨Z247,Z4127,Z247,Z247⟩,(R u121 Z1268 121),Z2486,Z3531⟩,⟨Z481,Z1788,(R Z2698 u100 100),Z3791⟩,⟨(R u32 (R u14 Z770 14) 32),(R Z2059 u100 100),Z2906,Z3928⟩,⟨Z964,(R u37 Z2281 37),Z3301,(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4079 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1018 u92 92),Z2341,Z3351⟩,⟨⟨(R u7 Z341 7),Z4151,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1381,(R Z2566 u58 58),Z3652⟩,⟨Z544,(R u101 Z1892 101),Z2764,Z3862⟩,⟨(R u65 Z843 65),(R (R Z2141 u44 44) u58 58),Z3052,Z3953⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u22 Z1097 22) u30 30),(R Z2377 u78 78),Z3433⟩,⟨(R u1 Z402 1),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨(R Z595 u92 92),(R u101 Z1933 101),Z2796,Z3884⟩,⟨(R u22 Z877 22),(R (R Z2191 u44 44) u59 59),(R u63 (R u57 Z3116 57) 63),Z3992⟩⟩,⟨⟨⟨Z159,Z4115,Z159,Z159⟩,(R u32 Z1199 32),(R (R Z2460 u44 44) u64 64),Z3506⟩,⟨(R u14 Z453 14),Z1727,Z2675,Z3764⟩,⟨(R (R u14 Z673 14) u30 30),Z2022,Z2862,(R Z3915 u100 100)⟩,⟨(R Z913 u86 86),Z2256,Z3200,Z4028⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),Z4133,(R (R (R Z294 u69 69) u78 78) u86 86),(R (R (R Z294 u69 69) u78 78) u86 86)⟩,(R u121 Z1276 121),(R u57 Z2493 57),Z3566⟩,⟨(R Z488 u78 78),Z1819,(R u37 Z2706 37),Z3824⟩,⟨(R u32 (R u14 Z774 14) 32),(R u57 Z2074 57),Z2910,Z3932⟩,⟨Z970,(R u101 Z2307 101),(R (R Z3312 u96 96) u127 127),(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,(R u14 Z2345 14),Z3384⟩,⟨⟨Z360,Z4156,Z360,Z360⟩,(R (R Z1391 u92 92) u123 123),Z2573,Z3660⟩,⟨(R Z567 u28 28),(R u101 Z1899 101),(R u22 Z2768 22),Z3868⟩,⟨(R u65 Z854 65),Z2145,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u63 Z2385 63),Z3439⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1666 1) 37),(R Z2620 u59 59),Z3721⟩,⟨Z599,(R u101 Z1940 101),Z2807,Z3896⟩,⟨(R u22 Z881 22),(R Z2196 u59 59),(R u121 Z3138 121),Z3996⟩⟩,⟨⟨⟨Z163,Z4119,Z163,Z163⟩,Z1215,Z2471,Z3512⟩,⟨(R u14 Z457 14),Z1737,Z2682,Z3778⟩,⟨(R (R u14 Z678 14) u30 30),Z2029,(R (R Z2885 u52 52) u64 64),Z3920⟩,⟨(R (R Z943 u23 23) u27 27),Z2265,(R Z3207 u122 122),Z4032⟩⟩,⟨⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z4137,(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,Z1288,Z2511,Z3613⟩,⟨(R (R Z514 u15 15) u27 27),(R (R Z1839 u44 44) u52 52),(R u101 Z2734 101),Z3829⟩,⟨(R u32 Z778 32),(R u121 Z2096 121),(R u57 Z2925 57),Z3936⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 Z2317 101),Z3317,(R Z4052 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4057 u29 29),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z997,Z2330,Z3327⟩,⟨⟨(R u71 Z331 71),Z4143,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3618⟩,⟨Z525,(R u37 Z1876 37),Z2753,Z3835⟩,⟨(R (R Z810 u78 78) u96 96),Z2112,(R u121 Z2939 121),Z3946⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1072 u69 69) u86 86),Z2356,Z3395⟩,⟨⟨(R u71 Z370 71),Z4163,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1495 u95 95),(R Z2588 u122 122),Z3691⟩,⟨Z573,(R u37 Z1907 37),(R u22 Z2773 22),Z3877⟩,⟨Z866,(R Z2164 u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4107 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),Z2412,Z3454⟩,⟨Z443,(R u101 (R u65 Z1698 65) 101),Z2636,Z3756⟩,⟨(R (R Z646 u69 69) u78 78),(R u37 (R u7 Z1973 7) 37),Z2833,(R Z3905 u27 27)⟩,⟨Z894,(R Z2220 u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨Z184,Z4124,Z184,Z184⟩,(R u57 Z1244 57),Z2483,Z3527⟩,⟨Z470,(R Z1761 u100 100),(R Z2694 u100 100),Z3786⟩,⟨(R u71 Z746 71),Z2035,Z2901,Z3925⟩,⟨Z952,(R Z2275 u100 100),(R u63 (R u31 Z3227 31) 63),(R Z4039 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4061 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,(R u14 Z2336 14),Z3335⟩,⟨⟨(R u7 Z337 7),Z4148,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨Z538,(R u101 Z1889 101),Z2758,Z3859⟩,⟨(R u1 Z823 1),Z2135,(R u121 Z2943 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4093,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u22 Z1089 22),Z2367,Z3427⟩,⟨(R u1 Z395 1),Z1533,(R Z2593 u122 122),Z3710⟩,⟨Z587,(R u37 Z1912 37),Z2790,Z3881⟩,⟨Z873,(R Z2169 u122 122),(R u63 (R u57 Z3106 57) 63),Z3989⟩⟩,⟨⟨⟨Z156,(R Z4111 u100 100),Z156,Z156⟩,(R u22 Z1195 22),Z2435,Z3501⟩,⟨Z450,Z1723,(R Z2645 u123 123),Z3761⟩,⟨(R u14 Z665 14),(R u101 (R u71 Z1999 71) 101),(R Z2857 u127 127),Z3912⟩,⟨Z906,Z2252,Z3186,Z4025⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4128,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u121 Z1270 121),Z2487,Z3534⟩,⟨Z482,Z1791,(R Z2699 u100 100),Z3792⟩,⟨(R u14 Z771 14),Z2064,Z2907,Z3929⟩,⟨Z966,(R u37 Z2294 37),Z3302,(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4080 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1020 u92 92),(R u14 Z2342 14),Z3353⟩,⟨⟨(R u7 Z342 7),Z4153,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1388 u92 92) u95 95),(R (R Z2567 u52 52) u58 58),Z3654⟩,⟨Z545,(R u101 Z1895 101),Z2765,Z3863⟩,⟨(R u65 Z845 65),(R Z2142 u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3954⟩⟩,⟨⟨⟨Z87,Z4097,Z87,Z87⟩,(R (R u22 Z1098 22) u30 30),(R Z2379 u78 78),Z3434⟩,⟨(R u65 Z415 65),(R u32 (R u31 Z1614 31) 32),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨(R Z596 u92 92),(R u101 Z1936 101),(R Z2802 u86 86),Z3885⟩,⟨Z878,(R (R Z2193 u44 44) u59 59),(R u63 (R u57 Z3117 57) 63),Z3993⟩⟩,⟨⟨⟨Z160,Z4116,Z160,Z160⟩,(R u32 Z1200 32),(R (R Z2461 u44 44) u64 64),Z3508⟩,⟨Z454,Z1728,Z2677,Z3769⟩,⟨(R (R u14 Z675 14) u30 30),Z2023,(R (R Z2880 u52 52) u64 64),(R Z3916 u100 100)⟩,⟨Z917,Z2259,Z3204,Z4029⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z4134,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R u121 Z1277 121),(R u57 Z2497 57),Z3568⟩,⟨(R Z491 u78 78),Z1822,(R u37 Z2710 37),Z3826⟩,⟨(R u32 Z775 32),(R u57 Z2076 57),Z2911,Z3933⟩,⟨Z973,(R u101 Z2311 101),(R (R Z3313 u96 96) u127 127),(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1049 u5 5) u23 23) u29 29),Z2346,Z3385⟩,⟨⟨(R u71 Z365 71),Z4158,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2579,Z3663⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1901 101),(R u22 Z2769 22),Z3873⟩,⟨(R u65 Z856 65),Z2148,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4103 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),(R u63 Z2388 63),Z3443⟩,⟨(R u65 Z430 65),(R u37 (R u1 Z1672 1) 37),Z2624,Z3722⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z1957,(R u63 Z2808 63),Z3899⟩,⟨(R u22 Z882 22),Z2205,(R u121 Z3149 121),Z3997⟩⟩,⟨⟨⟨Z164,Z4120,Z164,Z164⟩,Z1227,Z2473,Z3514⟩,⟨(R u14 Z458 14),Z1755,Z2684,Z3780⟩,⟨(R u71 Z733 71),Z2030,Z2887,Z3921⟩,⟨Z944,Z2268,(R Z3209 u122 122),(R (R Z4034 u27 27) u29 29)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2516 121),Z3614⟩,⟨(R Z515 u15 15),(R (R Z1842 u44 44) u52 52),(R u101 Z2736 101),Z3830⟩,⟨Z791,(R u121 Z2100 121),(R u57 Z2926 57),Z3940⟩,⟨(R Z993 u52 52),(R u101 Z2320 101),Z3319,(R (R Z4053 u29 29) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4058 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,Z2332,Z3328⟩,⟨⟨(R u71 Z332 71),Z4144,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1331,(R u121 Z2532 121),Z3619⟩,⟨Z526,(R u37 Z1879 37),Z2754,Z3839⟩,⟨Z811,Z2117,(R u121 Z2940 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1073 u69 69) u86 86),Z2358,Z3397⟩,⟨⟨Z386,Z4165,Z386,Z386⟩,(R Z1496 u95 95),(R Z2589 u122 122),Z3696⟩,⟨Z574,(R u37 Z1908 37),Z2780,Z3878⟩,⟨Z868,(R Z2166 u122 122),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4108 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,Z2415,Z3456⟩,⟨Z444,(R u101 (R u65 Z1703 65) 101),(R Z2641 u123 123),Z3758⟩,⟨(R (R Z647 u69 69) u78 78),(R u37 (R u7 Z1974 7) 37),Z2836,(R Z3906 u27 27)⟩,⟨Z899,(R Z2221 u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4125,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u57 Z1245 57),Z2484,Z3528⟩,⟨Z476,Z1765,(R Z2696 u100 100),Z3787⟩,⟨(R u71 Z749 71),Z2051,Z2902,Z3926⟩,⟨Z958,Z2276,(R u63 (R u31 Z3231 31) 63),(R Z4040 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4062 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1009,(R u14 Z2339 14),Z3337⟩,⟨⟨(R u7 Z339 7),Z4149,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1339 u122 122),(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨Z540,(R u101 Z1890 101),(R u22 Z2760 22),Z3860⟩,⟨(R u1 Z825 1),(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u22 Z1092 22),Z2369,Z3430⟩,⟨(R u1 Z398 1),(R (R (R Z1547 u78 78) u86 86) u96 96),Z2594,Z3712⟩,⟨Z590,(R u37 Z1913 37),Z2791,Z3882⟩,⟨(R u22 Z875 22),Z2170,(R u57 Z3110 57),Z3990⟩⟩,⟨⟨⟨Z157,(R Z4112 u100 100),Z157,Z157⟩,(R u32 (R u22 Z1196 22) 32),(R (R Z2456 u44 44) u64 64),Z3503⟩,⟨(R u14 Z451 14),Z1724,(R Z2646 u123 123),Z3762⟩,⟨(R u14 Z667 14),(R u101 (R u71 Z2000 71) 101),(R Z2858 u127 127),Z3913⟩,⟨Z910,Z2253,Z3198,Z4026⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4129,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u121 Z1271 121),Z2488,Z3563⟩,⟨Z486,(R Z1813 u100 100),Z2700,Z3820⟩,⟨(R u32 (R u14 Z772 14) 32),(R u57 Z2067 57),Z2908,Z3930⟩,⟨Z968,Z2299,Z3304,(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4082,Z35,Z35⟩,(R Z1021 u92 92),Z2343,Z3359⟩,⟨⟨(R u7 Z343 7),Z4154,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2568,Z3656⟩,⟨Z546,(R u101 Z1896 101),(R u22 Z2766 22),Z3864⟩,⟨(R u65 Z847 65),(R (R Z2143 u44 44) u58 58),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3955⟩⟩,⟨⟨⟨Z88,Z4098,Z88,Z88⟩,(R (R u22 Z1100 22) u30 30),Z2382,Z3436⟩,⟨(R u65 Z418 65),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨(R Z597 u92 92),(R u101 Z1937 101),(R Z2804 u86 86),Z3886⟩,⟨Z879,(R (R Z2194 u44 44) u59 59),(R u121 Z3136 121),Z3994⟩⟩,⟨⟨⟨Z161,Z4117,Z161,Z161⟩,Z1201,Z2463,Z3509⟩,⟨Z455,Z1732,Z2678,Z3775⟩,⟨(R (R u14 Z676 14) u30 30),Z2025,(R (R Z2881 u52 52) u64 64),Z3918⟩,⟨Z921,Z2261,(R Z3205 u122 122),Z4030⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),Z4135,(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,(R u121 Z1279 121),(R u57 Z2499 57),Z3569⟩,⟨Z493,Z1825,(R u101 Z2729 101),Z3827⟩,⟨Z776,(R u57 Z2080 57),(R u57 Z2923 57),Z3934⟩,⟨Z982,(R u101 Z2313 101),(R (R Z3314 u96 96) u127 127),(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1060,(R u14 Z2347 14),Z3386⟩,⟨⟨(R u71 Z366 71),Z4159,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1393 u95 95) u123 123),Z2580,Z3665⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z2770,Z3874⟩,⟨Z859,Z2154,Z3095,Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4104 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u63 Z2394 63),Z3445⟩,⟨(R u65 Z431 65),(R u37 (R u1 Z1677 1) 37),Z2627,Z3724⟩,⟨Z637,Z1958,(R u63 Z2811 63),Z3900⟩,⟨(R u22 Z883 22),Z2211,(R u121 Z3150 121),(R Z4017 u27 27)⟩⟩,⟨⟨⟨Z178,Z4121,Z178,Z178⟩,(R (R Z1229 u86 86) u96 96),Z2475,Z3515⟩,⟨(R u14 Z459 14),Z1756,Z2686,Z3782⟩,⟨(R u71 Z736 71),Z2031,Z2896,Z3922⟩,⟨Z945,(R Z2270 u100 100),(R Z3210 u122 122),(R Z4036 u27 27)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2519 121),Z3615⟩,⟨(R (R Z519 u15 15) u27 27),(R (R Z1843 u44 44) u52 52),(R u101 Z2740 101),Z3831⟩,⟨Z802,(R u121 Z2102 121),(R u57 Z2927 57),Z3942⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z2322 101),Z3321,(R Z4054 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4059 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,(R u14 Z2333 14),Z3331⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4145,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1336 u92 92) u122 122),Z2541,Z3620⟩,⟨Z529,(R u37 Z1880 37),Z2755,Z3854⟩,⟨(R u1 Z814 1),Z2124,(R u121 Z2941 121),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4091,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1074 u69 69) u86 86),Z2361,Z3424⟩,⟨Z387,Z1498,(R Z2591 u122 122),Z3707⟩,⟨Z576,(R u37 Z1910 37),Z2781,Z3879⟩,⟨(R u22 Z869 22),(R Z2167 u122 122),(R (R Z3104 u92 92) u122 122),(R Z3987 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4109 u100 100),Z141,Z141⟩,(R u32 (R u22 Z1193 22) 32),(R Z2432 u127 127),Z3458⟩,⟨(R u14 Z446 14),(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123),Z3759⟩,⟨(R u14 Z656 14),(R u101 (R u71 Z1988 71) 101),Z2839,(R Z3907 u29 29)⟩,⟨Z904,(R Z2222 u123 123),(R (R Z3183 u30 30) u58 58),Z4023⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4126,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u121 Z1265 121),Z2485,Z3530⟩,⟨Z480,Z1773,(R Z2697 u100 100),Z3789⟩,⟨Z758,Z2057,Z2903,Z3927⟩,⟨Z961,(R u37 Z2278 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z4041 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4063 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1017 u92 92),Z2340,Z3339⟩,⟨⟨(R u7 Z340 7),Z4150,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2565 u52 52) u58 58),Z3651⟩,⟨Z541,(R u101 Z1891 101),(R u22 Z2762 22),Z3861⟩,⟨(R u65 Z840 65),(R (R Z2140 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3952⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4095,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u22 Z1095 22),Z2372,Z3432⟩,⟨(R u1 Z401 1),(R (R (R Z1550 u78 78) u86 86) u96 96),Z2613,Z3713⟩,⟨(R Z593 u92 92),(R u101 Z1932 101),Z2793,Z3883⟩,⟨(R u22 Z876 22),Z2188,(R u57 Z3111 57),Z3991⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,(R u32 (R u22 Z1197 22) 32),(R (R Z2458 u44 44) u64 64),Z3505⟩,⟨(R u14 Z452 14),Z1726,Z2674,Z3763⟩,⟨(R u14 Z670 14),Z2011,Z2859,Z3914⟩,⟨(R Z911 u86 86),Z2255,Z3199,Z4027⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4132,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u121 Z1274 121),(R u57 Z2490 57),Z3564⟩,⟨(R Z487 u78 78),(R Z1814 u100 100),(R u37 Z2703 37),Z3823⟩,⟨(R u14 Z773 14),(R u57 Z2070 57),Z2909,Z3931⟩,⟨Z969,(R u101 Z2304 101),Z3307,(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1022 u92 92),(R u14 Z2344 14),Z3382⟩,⟨⟨(R u7 Z344 7),Z4155,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2570,Z3658⟩,⟨Z548,(R u101 Z1898 101),Z2767,Z3866⟩,⟨(R u65 Z849 65),Z2144,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u22 Z1102 22) u30 30),Z2383,Z3437⟩,⟨(R u65 Z422 65),Z1659,(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨(R Z598 u92 92),(R u101 Z1939 101),Z2806,Z3895⟩,⟨Z880,(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121),Z3995⟩⟩,⟨⟨⟨Z162,Z4118,Z162,Z162⟩,(R u32 Z1202 32),Z2464,Z3510⟩,⟨Z456,Z1734,Z2680,Z3776⟩,⟨(R (R u14 Z677 14) u30 30),Z2028,(R (R Z2884 u52 52) u64 64),Z3919⟩,⟨(R (R Z938 u23 23) u27 27),Z2262,(R Z3206 u122 122),Z4031⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4136,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1280 121),(R u57 Z2503 57),Z3570⟩,⟨Z497,Z1831,(R u101 Z2732 101),Z3828⟩,⟨(R u32 Z777 32),(R u121 Z2093 121),(R u57 Z2924 57),Z3935⟩,⟨(R Z991 u28 28),(R u101 Z2316 101),(R (R Z3315 u96 96) u127 127),(R Z4051 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4087,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1062,(R u14 Z2348 14),Z3388⟩,⟨⟨(R u71 Z368 71),Z4160,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1478,Z2583,Z3670⟩,⟨(R (R Z571 u28 28) u44 44),Z1905,(R u22 Z2771 22),Z3875⟩,⟨Z864,Z2158,(R (R Z3099 u122 122) u123 123),(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4105 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),(R Z2404 u15 15),Z3446⟩,⟨Z436,(R u37 (R u1 Z1678 1) 37),Z2630,Z3737⟩,⟨Z641,(R u37 (R u7 Z1962 7) 37),(R u63 Z2817 63),Z3903⟩,⟨Z884,(R Z2217 u123 123),Z3158,(R Z4018 u29 29)⟩⟩,⟨⟨⟨Z179,Z4122,Z179,Z179⟩,(R (R Z1232 u86 86) u96 96),Z2477,Z3519⟩,⟨Z460,Z1758,Z2688,Z3783⟩,⟨(R u71 Z740 71),Z2033,Z2899,Z3923⟩,⟨Z947,(R Z2271 u100 100),(R u63 Z3225 63),(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4141,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1312 u28 28) u58 58),(R u121 Z2523 121),Z3616⟩,⟨Z520,(R (R Z1844 u44 44) u52 52),(R u101 Z2742 101),Z3832⟩,⟨(R (R Z805 u78 78) u96 96),(R u121 Z2106 121),(R u57 Z2928 57),(R Z3943 u27 27)⟩,⟨(R (R Z995 u28 28) u52 52),Z2325,Z3322,(R Z4055 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
