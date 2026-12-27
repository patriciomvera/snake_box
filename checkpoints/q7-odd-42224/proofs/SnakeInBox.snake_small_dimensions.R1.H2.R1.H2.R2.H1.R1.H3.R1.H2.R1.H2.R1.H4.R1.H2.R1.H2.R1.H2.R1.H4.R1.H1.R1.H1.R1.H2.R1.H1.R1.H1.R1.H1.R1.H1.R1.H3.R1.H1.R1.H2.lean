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
private def s809082 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1876069) (lf 16107044936) (lf 9518817198302440767492)) (node (lf 972865490711117960) (lf 140754200363224) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12550840499) (lf 3490133) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 11274879016) (lf 14430150867) (lf 14430150867))) (node (node (lf 1237127) (lf 1071984270166769830) (lf 15436775508) (lf 1237127)) (node (lf 11476983971) (lf 141304224522429) (lf 11476983971) (lf 11476983971)) (node (lf 846776247694688404) (lf 3449251) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990910679573102740) (lf 123157382692916) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 12013707411) (lf 68726792478821) (lf 131956697071716) (lf 12013707411)) (node (lf 1026913085091496068) (lf 3482023) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 1695879) (lf 1630403) (lf 1630403)) (node (lf 1008925627905638552) (lf 1884342) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1237015) (lf 1974385) (lf 1237015) (lf 1237015)) (node (lf 1044931881915957384) (lf 3424565) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12175328519692063703106) (lf 13087473688) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 139103053717709) (lf 14228676692) (lf 139103053717709) (lf 139103053717709)))) (node (node (node (lf 1335443) (lf 1603340847750348836) (lf 1753167) (lf 1335443)) (node (lf 14966579351) (lf 140754200363224) (lf 14966579351) (lf 14966579351)) (node (lf 12282388643) (lf 3473761) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 123156577386536) (lf 14430134419) (lf 14430134419))) (node (node (lf 40134926082057) (lf 128108608659625) (lf 15034138720) (lf 40134926082057)) (node (lf 29139809902627) (lf 1139548160517701820) (lf 29139809902627) (lf 29139809902627)) (node (lf 12282380438) (lf 3441021) (lf 12282380438) (lf 12282380438)) (node (lf 972895731106496662) (lf 16644472884) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 3556974613) (lf 8389533805) (lf 2031846) (lf 3556974613)) (node (lf 127005875314855) (lf 3244303) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042054213) (lf 15301927012) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810525) (lf 1597626) (lf 1810525) (lf 1810525))) (node (node (lf 118209782210711) (lf 141303419363565) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745452199) (lf 3408193) (lf 11745452199) (lf 11745452199)) (node (lf 1794255) (lf 116558433779736) (lf 1794255) (lf 1794255)) (node (lf 193520556802080) (lf 1884355) (lf 193520556802080) (lf 193520556802080)))) (node (node (node (lf 10000343173) (lf 1044961022799544484) (lf 16107044943) (lf 10000343173)) (node (lf 2214797329) (lf 16846250171) (lf 2214797329) (lf 2214797329)) (node (lf 1482805) (lf 3391845) (lf 1482805) (lf 1482805)) (node (lf 186923151433796) (lf 16644374568) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 1695889) (lf 136905372803301) (lf 2031830) (lf 1695889)) (node (lf 55528894308389) (lf 141304224686305) (lf 55528894308389) (lf 55528894308389)) (node (lf 1126003273486450858) (lf 10200743943) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 119311441764505) (lf 1597622) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 99516071190675) (lf 139104396091627) (lf 16913465468) (lf 99516071190675)) (node (lf 1384489) (lf 3490073) (lf 1384489) (lf 1384489)) (node (lf 954875284410613892) (lf 2031623) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8389402717) (lf 15033909344) (lf 8389402717) (lf 8389402717))) (node (node (lf 1261025489527685140) (lf 9445818464106941382832) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 925745) (lf 3522881) (lf 925745) (lf 925745)) (node (lf 15906480325) (lf 15436283928) (lf 15906480325) (lf 15906480325)) (node (lf 141302345490593) (lf 2031811) (lf 141302345490593) (lf 141302345490593)))) (node (node (node (lf 13221666949) (lf 131407143526599) (lf 16913129596) (lf 13221666949)) (node (lf 123705863905425) (lf 25502392412) (lf 123705863905425) (lf 123705863905425)) (node (lf 169328347742228) (lf 3408241) (lf 169328347742228) (lf 169328347742228)) (node (lf 119311307530437) (lf 12080185396) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 11879456905) (lf 16040960235) (lf 131956428636256) (lf 11879456905)) (node (lf 99517145063557) (lf 3227907) (lf 99517145063557) (lf 99517145063557)) (node (lf 139100906021045) (lf 1491079) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904298930389) (lf 14228570196) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 117110136316053) (lf 139104396091597) (lf 117110136316053) (lf 117110136316053)) (node (lf 128104447402149) (lf 3424553) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035941177349128326) (lf 98966247473176) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139103053766869) (lf 2031802) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 119307280507029) (lf 1859763) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 3195211) (lf 132503030849705) (lf 132503030849705)) (node (lf 1958095) (lf 98967321215016) (lf 1958095) (lf 1958095)) (node (lf 15772459235) (lf 1753160) (lf 15772459235) (lf 15772459235))))) (node (node (node (node (lf 1204357) (lf 195720318328900) (lf 2031688) (lf 1204357)) (node (lf 119857371898002) (lf 17181909224) (lf 119857371898002) (lf 119857371898002)) (node (lf 12148170915) (lf 3539285) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 13892911144) (lf 14698586323) (lf 14698586323))) (node (node (lf 1368199) (lf 1071983720075411622) (lf 131955623329876) (lf 1368199)) (node (lf 15235113123) (lf 1153060609606910172) (lf 15235113123) (lf 15235113123)) (node (lf 103366241058964) (lf 3219847) (lf 103366241058964) (lf 103366241058964)) (node (lf 119311441649815) (lf 125356405981236) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 10403111059) (lf 68727060930661) (lf 16644866148) (lf 10403111059)) (node (lf 1368103) (lf 3514795) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 14228185172) (lf 1728707) (lf 1728707)) (node (lf 14967087323) (lf 16107618416) (lf 14967087323) (lf 14967087323))) (node (node (lf 100615582834835) (lf 202317723697200) (lf 100615582834835) (lf 100615582834835)) (node (lf 1044931881915941000) (lf 3473717) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1695949) (lf 10201137176) (lf 1695949) (lf 1695949)) (node (lf 123710025195735) (lf 1753155) (lf 123710025195735) (lf 123710025195735)))) (node (node (node (lf 1597587) (lf 128108474179749) (lf 15034081376) (lf 1597587)) (node (lf 270361) (lf 16980599019) (lf 270361) (lf 270361)) (node (lf 12282388627) (lf 3490145) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 125355600674856) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 92919001325701) (lf 136905372803303) (lf 15302574180) (lf 92919001325701)) (node (lf 3557105701) (lf 1153060608667254972) (lf 3557105701) (lf 3557105701)) (node (lf 100617260679318) (lf 3473789) (lf 100617260679318) (lf 100617260679318)) (node (lf 999917878962077846) (lf 138550545711156) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 5704458261) (lf 68726792429645) (lf 16913318012) (lf 5704458261)) (node (lf 127005875298467) (lf 3408153) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377247941) (lf 1884295) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369947) (lf 1523784) (lf 8389369947) (lf 8389369947))) (node (node (lf 6715326495144419672198) (lf 141303419363505) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 3440961) (lf 16040452263) (lf 16040452263)) (node (lf 1925327) (lf 14362542104) (lf 1925327) (lf 1925327)) (node (lf 193520556703776) (lf 16107044931) (lf 193520556703776) (lf 193520556703776)))) (node (node (node (lf 11074084997) (lf 1062975421309026468) (lf 16107823216) (lf 11074084997)) (node (lf 6509830169) (lf 16846119099) (lf 6509830169) (lf 6509830169)) (node (lf 20669964324) (lf 3424613) (lf 20669964324) (lf 20669964324)) (node (lf 186923151433748) (lf 138549740404776) (lf 186923151433748) (lf 186923151433748))) (node (node (lf 1695903) (lf 136904835899561) (lf 16913186940) (lf 1695903)) (node (lf 6778429477) (lf 141303956250849) (lf 6778429477) (lf 6778429477)) (node (lf 1126003273486450842) (lf 10201653272) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904298930391) (lf 1491016) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 117110136283283) (lf 139104127639781) (lf 117110136283283) (lf 117110136283283)) (node (lf 1333091880732508196) (lf 3522841) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1026932878448541828) (lf 2031751) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8389369941) (lf 15302344804) (lf 8389369941) (lf 8389369941))) (node (node (lf 1261021641035644936) (lf 9445818463007429755056) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3288670225) (lf 3547567) (lf 3288670225) (lf 3288670225)) (node (lf 1712335) (lf 131951596797976) (lf 1712335) (lf 1712335)) (node (lf 9445746397716005191888) (lf 16913031292) (lf 9445746397716005191888) (lf 9445746397716005191888)))) (node (node (node (lf 13221798021) (lf 1071984270166999238) (lf 14363033684) (lf 13221798021)) (node (lf 11208532131) (lf 208915598770268) (lf 11208532131) (lf 11208532131)) (node (lf 103366241173668) (lf 3457393) (lf 103366241173668) (lf 103366241173668)) (node (lf 990910679573217476) (lf 13893009460) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 11879587985) (lf 16846282987) (lf 16644833376) (lf 11879587985)) (node (lf 125906229469349) (lf 3252619) (lf 125906229469349) (lf 125906229469349)) (node (lf 401441) (lf 1523847) (lf 401441) (lf 401441)) (node (lf 123709622493337) (lf 1753270) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 117110136283269) (lf 139104127590605) (lf 117110136283269) (lf 117110136283269)) (node (lf 128104447402121) (lf 3457321) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 12215058456) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709890928845) (lf 16912957564) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 972865490711134356) (lf 1728691) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 132503030800529) (lf 3391829) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192777) (lf 12215189544) (lf 62128917192777) (lf 62128917192777)) (node (lf 15369789603) (lf 15033172040) (lf 15369789603) (lf 15369789603))))) (node (node (node (node (lf 1335429) (lf 195720318328868) (lf 16912449608) (lf 1335429)) (node (lf 14966595743) (lf 17181909208) (lf 14966595743) (lf 14966595743)) (node (lf 12148170899) (lf 3408225) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 116559507521576) (lf 14295916691) (lf 14295916691))) (node (node (lf 1630343) (lf 132506789404901) (lf 16644735060) (lf 1630343)) (node (lf 1351717) (lf 1153060609606910140) (lf 1351717) (lf 1351717)) (node (lf 100617260679318) (lf 3391869) (lf 100617260679318) (lf 100617260679318)) (node (lf 999917878962176198) (lf 15436513332) (lf 999917878962176198) (lf 999917878962176198))) (node (node (lf 1220629) (lf 7584194661) (lf 138553766936676) (lf 1220629)) (node (lf 161630826807302) (lf 3547567) (lf 161630826807302) (lf 161630826807302)) (node (lf 1859779) (lf 1753095) (lf 1859779) (lf 1859779)) (node (lf 14698569883) (lf 2031798) (lf 14698569883) (lf 14698569883))) (node (node (lf 118209782161559) (lf 202317723467824) (lf 118209782161559) (lf 118209782161559)) (node (lf 128654538793122) (lf 3506485) (lf 128654538793122) (lf 128654538793122)) (node (lf 1794253) (lf 10201194520) (lf 1794253) (lf 1794253)) (node (lf 1008928926708908190) (lf 15033983072) (lf 1008928926708908190) (lf 1008928926708908190)))) (node (node (node (lf 1597603) (lf 1062977070778040516) (lf 15302516836) (lf 1597603)) (node (lf 6509830169) (lf 16980599003) (lf 6509830169) (lf 6509830169)) (node (lf 12550824099) (lf 3514795) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 15436415016) (lf 1744981) (lf 1744981))) (node (node (lf 684626317392527492) (lf 132506789404841) (lf 1884374) (lf 684626317392527492)) (node (lf 6778331173) (lf 141304224751857) (lf 6778331173) (lf 6778331173)) (node (lf 12282282134) (lf 3506557) (lf 12282282134) (lf 12282282134)) (node (lf 123709622509781) (lf 1523894) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 46732801155093) (lf 8389501029) (lf 16644964464) (lf 46732801155093)) (node (lf 127005875364007) (lf 3424537) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182341) (lf 16107044871) (lf 125908377182341) (lf 125908377182341)) (node (lf 68725987057749) (lf 14228602964) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1253401) (lf 9445818464107210014928) (lf 1253401) (lf 1253401)) (node (lf 401449) (lf 3473729) (lf 401449) (lf 401449)) (node (lf 1053962173398220994) (lf 123155503644696) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1585320401323032608) (lf 16107724912) (lf 1585320401323032608) (lf 1585320401323032608)))) (node (node (node (lf 13221568645) (lf 128108608643239) (lf 2031695) (lf 13221568645)) (node (lf 6509830161) (lf 2072701) (lf 6509830161) (lf 6509830161)) (node (lf 20669964308) (lf 3457381) (lf 20669964308) (lf 20669964308)) (node (lf 186922681532436) (lf 12215287860) (lf 186922681532436) (lf 186922681532436))) (node (node (lf 1695919) (lf 136905372803241) (lf 125359358771296) (lf 1695919)) (node (lf 99517145063587) (lf 141304157569248) (lf 99517145063587) (lf 99517145063587)) (node (lf 9224218816401005428890) (lf 11275395112) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622509721) (lf 1491023) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 99516071190661) (lf 139104396091621) (lf 99516071190661) (lf 99516071190661)) (node (lf 1333091880732508168) (lf 3227943) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1630279) (lf 16912539772) (lf 1630279) (lf 1630279)) (node (lf 123709890978005) (lf 1884346) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 1261025489527685128) (lf 2056403) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 7583703081) (lf 3424585) (lf 7583703081) (lf 7583703081)) (node (lf 1695943) (lf 16644243480) (lf 1695943) (lf 1695943)) (node (lf 9445746396616225063072) (lf 1695816) (lf 9445746396616225063072) (lf 9445746396616225063072)))) (node (node (node (lf 319495) (lf 1071984270166999206) (lf 123159530176596) (lf 319495)) (node (lf 11476967587) (lf 141304224768221) (lf 11476967587) (lf 11476967587)) (node (lf 103366241173652) (lf 3482023) (lf 103366241173652) (lf 103366241173652)) (node (lf 990910679573217428) (lf 116560312827956) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 10134659219) (lf 1941613) (lf 138553498501216) (lf 10134659219)) (node (lf 125905424130181) (lf 3416479) (lf 125905424130181) (lf 125905424130181)) (node (lf 21475229728) (lf 1597575) (lf 21475229728) (lf 21475229728)) (node (lf 136903762026649) (lf 15033876576) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 810731505810817156) (lf 1135037413930598604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1044931881915957412) (lf 3522857) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1477220814650114056) (lf 12483493912) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139103322218709) (lf 1597512) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 972861642219094152) (lf 137454121795762) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97318457376912) (lf 3424597) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843385361) (lf 12483625000) (lf 62127843385361) (lf 62127843385361)) (node (lf 15772475619) (lf 15301640264) (lf 15772475619) (lf 15772475619))))) (node (node (node (node (lf 1597573) (lf 195719848296484) (lf 14228774996) (lf 1597573)) (node (lf 10671579287) (lf 16712007896) (lf 10671579287) (lf 10671579287)) (node (lf 12550856883) (lf 3440993) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 14362673192) (lf 14698602707) (lf 14698602707))) (node (node (lf 40134926016521) (lf 136904835916005) (lf 138552693194836) (lf 40134926016521)) (node (lf 2751766563) (lf 1153060609606779068) (lf 2751766563) (lf 2751766563)) (node (lf 12282380454) (lf 3416479) (lf 12282380454) (lf 12282380454)) (node (lf 999917878962176150) (lf 131953475846196) (lf 999917878962176150) (lf 999917878962176150))) (node (node (lf 46732801122323) (lf 68727060930637) (lf 16108011632) (lf 46732801122323)) (node (lf 100616656707747) (lf 3211535) (lf 100616656707747) (lf 100616656707747)) (node (lf 1613893) (lf 15033491552) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 16912924796) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 118209782145171) (lf 1657386792527724592) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 3522869) (lf 16040468655) (lf 16040468655)) (node (lf 1925325) (lf 13892780056) (lf 1925325) (lf 1925325)) (node (lf 1843297) (lf 15302418532) (lf 1843297) (lf 1843297)))) (node (node (node (lf 873787397950718084) (lf 1062977070778040484) (lf 1884367) (lf 873787397950718084)) (node (lf 794657) (lf 16980598971) (lf 794657) (lf 794657)) (node (lf 12550824083) (lf 3539297) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 131952670539816) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 148439304372230) (lf 136904835915945) (lf 16107880560) (lf 148439304372230)) (node (lf 29139809902597) (lf 141304224751841) (lf 29139809902597) (lf 29139809902597)) (node (lf 100617260679318) (lf 3539325) (lf 100617260679318) (lf 100617260679318)) (node (lf 136903762043093) (lf 1491011) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 5704687637) (lf 132507057873125) (lf 138554572243056) (lf 5704687637)) (node (lf 8486285992611741450374) (lf 3473689) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026937276964839618) (lf 16107233392) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6510321749) (lf 1753274) (lf 6510321749) (lf 6510321749))) (node (node (lf 10330320810210796666888) (lf 8892402629997261095088) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 7583703081) (lf 3506497) (lf 7583703081) (lf 7583703081)) (node (lf 14832738501) (lf 125354526933016) (lf 14832738501) (lf 14832738501)) (node (lf 141302345490653) (lf 2031683) (lf 141302345490653) (lf 141302345490653)))) (node (node (node (lf 11074183301) (lf 128108608413863) (lf 2031823) (lf 11074183301)) (node (lf 123705863954585) (lf 25502392428) (lf 123705863954585) (lf 123705863954585)) (node (lf 169328347742228) (lf 3539301) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531274456545656852) (lf 12483723316) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 927837191354318982) (lf 1080992019110461608) (lf 15436873824) (lf 927837191354318982)) (node (lf 125906229436579) (lf 141303889133792) (lf 125906229436579) (lf 125906229436579)) (node (lf 1126002723126591642) (lf 1490951) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136903762043033) (lf 1695926) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 117108257235077) (lf 132507057823949) (lf 117108257235077) (lf 117108257235077)) (node (lf 1333091880732491784) (lf 3408169) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 963883583311200390) (lf 92369177608216) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139103322218715) (lf 16107651184) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1261025489527668744) (lf 1859795) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7583703057) (lf 3457353) (lf 7583703057) (lf 7583703057)) (node (lf 1827023) (lf 138548666662936) (lf 1827023) (lf 1827023)) (node (lf 15504023779) (lf 14227767368) (lf 15504023779) (lf 15504023779)))) (node (node (node (lf 1122439) (lf 1044962122311188646) (lf 125358553464916) (lf 1122439)) (node (lf 15235063971) (lf 141304224653533) (lf 15235063971) (lf 15235063971)) (node (lf 99517749035156) (lf 3252619) (lf 99517749035156) (lf 99517749035156)) (node (lf 972894631594852500) (lf 14362771508) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 10403094675) (lf 68727060930667) (lf 15436906596) (lf 10403094675)) (node (lf 125906229436549) (lf 3449251) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 1105992) (lf 1614019) (lf 1614019)) (node (lf 136904298930329) (lf 15302312036) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 954846693886673028) (lf 1080995317913600174) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1044928033423917192) (lf 3391797) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1477224663142137864) (lf 10201096216) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 139103322218701) (lf 1695939) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 972865490711134344) (lf 141303956185305) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12282405043) (lf 3473749) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 13087604776) (lf 132506252353741) (lf 132506252353741)) (node (lf 15504007331) (lf 1884232) (lf 15504007331) (lf 15504007331))))))
set_option maxRecDepth 524288 in
private def p809082 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbac1f444f3816212420cbc19708790c2e18581e8832f065c20244f1833613be0ce84ed8032054a242c109021604fa23dc48505350f9e1f383cc84c70a5c23d826287cf0f9c275c3d3044e0f521f3c4e107950cae1f3824d08b20cac14b44e9848602c414b830102250f9e12683e689cf06cc14042ab80960aaa272c0ef0925138e07f811e89c3090c0c8c14904060a5a079c32905fa0642042c0ed010902460b080f3012204f21eec07507ba035226fc419001a001c0058332869f0954151400f869e095412d8413001a001c005800e869f11042068259001a001c1a744dd80c204a20a2c143028a09f2257c07706f90b561c18007001a002c17a407780ee0f6a155c08b0959007616a801c80ef01dc155447380c201c2155c375084a03b4045804b08e50a9e20b82ab054e094412c828d068d11ce09e82eb059a12b420144558516094c154407780ee0f321f9c3e102250fb607a846308a60ba4239415f805202b407680d705820bb4239407786ba057c03b43dd81860184097415f81da0134045815e80d301a40d4415f81560b7a03bc15f07da01dc1cb41978096073c0cb84ae80ef0d7403b8283011603b41ee41978596115c0cb43dd81fe04f417582cd05b20f94014840104620f721f8c2c9058a0f921f6c35d01ea0eb41cb83e905d60b3416c83e500520f2a1f4c0f508e50f9e056820487cb03fc06b80d5014a030c08f812b008a018403943dd87ba0f920afc2ad02be0f5a1f2c0d307bf030c093415f86ba0abc1e8809301ea0f2c0af813c80d301a40f281a485df012c0e78192838f07dc113820e82bf0bbc18582eb038e0b340af43dd815a0ff218cc0ff023503ae10d821f01d6097a122c0ef048a05ec18c43c98292081a1d8c4bf01810dfe0c18264868f001c1a343618052035a1aac439068610da1a7c00b05ed0d2e0268114831f08ac141415f812600a40bd84ad02be063c0f64349814a11521a3c00d00160c7a03bc0ed011604f417582cd009601dc01483b286870ab41a0c22b05010cfe05680d683f307e413e433d8716090c1c7400f869e003a19cc34706fd0cce1aa836086430ccc190431f86a60c7a18ec33906390cd61a183c886370d2c18d42f786920bda17ac33505e90bce19f82f2818b0a34062416d868205b20a0c0250281055e0ba815682b305d40ac42dd86820b720b6c33d02d90036006816c800f001c0b6400b801605b2007c3ed001d0dfe1f2800e86c30fcc007432186c2003a18fc3f1001d0c761d8800e86370fa400742f787ce003a17ac37f001d0bce1ee800e85bb0f7c00741418282003a0a1c143001d04fe09f800e828b051400742d5863e0b52164c2f305b9071e19082f483070c7418d4177863a0bda017c2c9005d02660038098818b060c0e3401d803a031201bc177006d054609f8150805b007c016406b804201aa067c023019d07960bb81e48317050c0c5414f827e053a0a9c13f02a5097e0bc825e82af05040ab415982820562043c021010d134e0e984d289b7019c09444d980d204a2092c0210046049226bc35701620dba26ac0b10881134e02784a089a302cc055838a84e305e40b98270899f09341248440899b07dc10d44a1822a0b8617084a10531132e0d481ab030e0792264c1b3034d119e08a8467032511a60248468898f02c406b44c580ea126e05e813c88d301dc2348114838f07640e34327864e126c14c44c3823e09ec0cf4327839a064a01dc03b05b70c9c16d44c183660a12249c297065b11ec133420384060c56249831485a30cb416842d384860a5a166c32105990b1616282d285830b0416d44bf8136049a25ec2b901ad0b6619082d88977089410744af809612ba25cc2ad05750ae615c82d8896f019c09542cf85b60c74167431186220b5a25ac065035112ce04980708963073c0cbc149032d12be04684ad805201da255c1bf050912a60328128894b01340ca40c7818e049a186c30d05a102f615c82cc8133129405e8098894f03fc095409981be083c1088171002a054204bc09701310466032812a810b024c24282968077013408c4037810a00ec01b44a5817a053410844a383c6061c0d240f981f200da250c3210651127e103845b88b6044a24ec3a90162110a24dc32905fb0c8417e4499839a07b224bc1f7041911fe0b8816f05450b7e08c82bd85be0af423f4495849a0a5a249c31d0655124608b845b040d0cb6186832c864f0b04171431984ce082418c8311864e0c42247c0b502351236081811a8903073c17dc1ed09020bea1f0c45305d10f261f0800e86270c84189432387920cec00742f9844e0a02163c1af050905860178161058e0c8c17c42f185e204f2245c231050112260ee819c890f089c141448588c204f2185c30d0615082e13f820b033d120e0de8286864b07a41928481864e0c1223fc2e9027911f60c081a888f7117c18c4479820a014c08e447781fe04a223ac28f04f9021e043804300d511ce045813c88e303fc237c0c9024d11b608a82e7858a0b9a235c181034911a616f83270595119e16182e488cb074c14c4099813200da231c0ab02250c0615f832885870b0c180446185d2117e193832488bb06f414242bb846a0a0a15cc32105d5000600082bb0571116e1718459863a0c52178c2c505e1115e19382fa88ab011409042bf857e0b82229c32705bd) (ReplayFast.packedGroup 6 0x41c246824f06ce11741418285024e04a40db821500c614aa018c22702e9003e209800f076e0284207400f882e003c2098035006205cc0bc840f0456039207ec1b7050d039607e826e81430324116408381fe0472019c1390239003e20b80e5047a104c0b4816b00661034007806b0462034401a803101fa03b423d827080670394050841302d6058c100825d044608ac01983b680870c6408e8017076100ce06883d5020e0a3c0b48035006604dc04180430012033c0974223840205ac0b1825d055a034401a803109a903961c1822301c905d60ba81790999088e1db80c9081d03962678412814704ac01e82dc814300d40b580e50142028c11144d581fa09c2111c40f02ea05e411144cf881e08b6116851888f70acc205808f03a211ea1a4c461052d0c5e1e68324861f06cc19242f788c2125205ec0bd00dd0b3e01480d5059e01ca12fc0e704bd007600e802e85e70e3c26a83a684af090c104424f8092022c16f4245836e0c920c9c04d032506460a48244815f032c0848126815306fc25582b300b2015402880ff034a02a4199833505e60bdc26781908153032c0934001815e02a4000406b84ae093c26f4003830211ac187808901c2000c035427786060c5c0ca8349040d083613b820c848b02b412241a3845e068a244c181091114660ba8179044112ee0fb84ba87af09541eb4347882e0d1a27cc0230a311236148848c82b300940ac428980aa02e408f4265846a0acc144423b83aa076c0064239884a0604218419982160c7a0b3c0c902af08a427c40df83ee086c07581670472099201cc1f70382055c10d80eb047608e4106814d033100b601c802d01bd14b608380ee89630f340c081af046608bc0ac82fb81d201a40b281c3079613b40cd40e3811a073c17d804b0961004600880e28347068c143452b831609f20a9c0b50172050a070c19f033a05bc0a940dd81ba004c07040c78212031a294c23d0419123e12482968207040c24745278486098a291c13901dd04ce1478101027204ca28ec19d0336014c09f43d982720f62244c1ad0911146e083812880f707c403d801100fd146610b81588a1f04240a0403981ba00e406f44b7819208bc2878127025a09e40108157043d0c96012815684330864283430583a20c9210ec10b096d068e064822f060a08740d182790255143e11782870a13032428381a30259141e06484f1845e13ae10f8279024d12861a781c908cd1266117828684b306040d681dd09e1094e20b825304b60d1a128c41704b209441a3448d851e0a4c26f448b816e12321f8c0ab06f50f6e03281b108f9072e0e5829887af089424b43d581de0f621e6c1af050d0f2e0c081af03390e5e0c081af01d211f41878089033a0d760e181e485af0acc273429b88be0b5a0e9c233050d03be07783ac834b089c14340fb8566122a077c1a50a1e0f2c1eb849906fa0a6c1ae802907aa074c1cb80fb07b603bc1f8832f052d0a6e07d83db049203ec1ed81a5050a06fc1e883cb08ba0f340bd81cd09320df4077829a8933069428443cf85ae114c08941d383a60f340d282c7079d0cb6119828285370cb414d43e7839a12620e9c3e703a6141c1ae41d381f60f6c0e98499809a12820e9c0fb03a60f6a1f3c1a505090f5607d824907b506660cc848504f908fe11f8296864f073419343d38022005c06f4305845e08820d2c0fb07b606941eb851d06ba0acc1e88093079e0c140d783cd06770734192c32505310c160d283d70566148a120c241052d06961e781a5060a0c8c1e8403b807613da182c1a50a3a0d74143809301f60f6c0d783cb079a05ec0e68499060a117c124829a864706cc14341a581f60f6c19d81a502b2089c117821707a60df428c8126834b09fc07d8261056a146c03383d5024e09ec07f8109034a0e5c19181ef0a4e03ec1ed83e709d2066c0a683d287ab09fc07d8261056a146c03383cb09d60f34235818103de066c0ce80190646032c1ea452786fa08bc1ea44eb81f60f6c27084ea8a3303fc28c451d8a4e0acc0df83d70a3a0a1a293c5070a45149613082b489cb05ec12184e48a470a1c07d83db07aa08ac113822f07ae0f2c1e9837d04860f440bd80fb09ca0f6a290c22b050d147e05880d28a3b0f3c032851b8a3606a413d81288a3703ec1ed833b02b2085c113822f094e0f4c1be851989d20e5a285c1d10531140e08480cb025d0c3e0d481a5011200f403542f185e20c3a265c1a9099609ec26c430983ee059c1298265838e142c10640f781ee04f20f5c1a3043d03ee07d8503055a0f5c1e8808f03d605ec1e541eb83d60c240c180f104c9145e0c0819a8a2b07f413e401580ae067c00a807c8a2703b425e451181da04f207dc0fb07ae143e0c783d48a1b08c4141450b8036054207dc0fb06fa14261ea83e1845e0a0a027c08f009e04f41f0811481f703ec1ae82850a0f06dc1e740fb81ea140c1e8809301f6140c1e880f5079605ec1324505812604f2152c28b054913ce0a4804d09e5140e15784c1079d14060dc828489ff018403744fd855e139a27dc08b093703b424d82aa854303fc08e82a1050913de07a836081f703ec09e44c385720352082c11f0986041408184f689f307dc10f44bd897a04f227bc14d027d03ee0c182ec81d306bc23540a181d2028407240f981f603e227ac2ab059a)) (q (ReplayFast.packedGroup 6 0x134c1e340f1808201bc1dc83bd039e05a2071c0f1057a0d2a037c041007601bc1c684210326038c1328447012a112c121829706020d2a071c00f00de10dc0208421009a00ec0c9842d07fe056407b84cb0606018416284b280df12dc08b806f007601041c783850566038c1c0411780de00ec0208499071e0e141c4834307ce0e4a037c03b00de010424c8385022e00ec0208499070a0134125839304160e2c039c1f700e5045e1c082af01c70be4046c38b02aa03da037c03b093201041c2804d00de05e4113820b01ee0c0c17384d1022d01be01d8499071201041c2826102ee0a0415a837d020e0a3c04681f704fa061c037408d870205ec071838a80df0e1418482d504b604dc1064041808200ec037838d01ca0a1a037c03b02ee010424c838f04560b5c1a18389072601760498304808301040e4808d00ba077403783c680bb023402081c900ba0ef2046c041007605dc0c0808d02b203a416381c303de01a2046c041039200ec24c808d03ba01bc1c9408d893201040e4803b07120176024808d06160b9408a4041807605dc0c083cb0336011402e83c106f608bc1408041055e08b41e3404187820f2c00c826103020ad41ea828f008209f40fb8211077d0106020810d0639017601d8177079601140f5805d03260b1c1578241089501760f5806d007605dc1e58045022208c402e824b850e08bc125405d830201740cd424b87260906121811506020a5a118c03b04160a1a116c115057e0ca424741eb807605dc0f5838d02b211f401084b083d700ec0bb81eb042302cc0ae41eb807607ac105c22f044e0e2a0f5c03b079a05da0c9c38d03a610fa0bcc22f070105de1c38499085901de0cd8077033905ae170811282bb06bc0c083cb033601de02281470921017603b805c807307dc11381a5079a0c5c01c8023043d04de0a3815c81d707ac095406f85320cbc024846c807700ec075804900dd03ae014840280df0454172830d00760f14045806f07aa018428d403b807600a4045846881230cbc173846280e701341a582e5057e0b0c1948195052e051c294403b87fe0fe409b803b07f606cc1fe82f905660fb4200403b807604dc05884e902260afc1758329052e090412583fb07f201cc159822b09cd01ce20883eb069a072c048403b826e00ec228843d03da08b201dc193026e01cc01d842d086e0abc27380eb087e08c41f6844681d700ec0758137086e0abc058811705c61164102823d04ba0a8a075c045009a05aa01dc13701d600ec0bb851702f210741aa804d041610d427983fa841707dc113821107f60294105417981d604dc01d81770a2e0d0c15782f902f20fb4220420b822e0b6c27b4179841602c401484f3084603d40f4417786860fb4217403b807610a418781b908360fe4279842b044e0f5c06f403b836606bc20e83fb09e610d40fb822707ae084421c80a5007503ae09b814701d605dc0d981af02ba10720bbc4290372106c0aec4a502ab0c0c173834a81d7051c09b834301d610a421782af05f210ac058820707f2053e18884f681d704dc07580a1077903ae1a18147026e05e40a7818d07f600a42798435094a07dc113830905fe03ac0bb815502b9053e0c682af05f2053c23f825d851e0f520bcc343028e04dc036811102f2097415782f900ba108c1fb841f01ea00a405884c70622081a02ec05d0911097620e81810796006419c810903fe09f414783d082f304dc0bc80778312019c0d4810b055e139c10b812e80e7064c09b806d022210ec21883c500e601dc21282390912066c02e810b09b5017600c805c80ef0d2c17282c300ee051c252407780ee110c2798402849f041c1ea421581ea0f7c28f407788920f5c1f6844c80e70f142188449026e10ec03681ad084a100c026802909e6110c1a582e505c60c3416182c100e61294030814707ae113407a80d500ee030c100c107025d064e09b81c9032607b4100843b03ba0852100c1c9026e093c21481af04021072127c1c9037206cc100841a83db114421e81b30865064e0c981ed08a208b611183ed089d088e159828483db07240ee81ed042b080421241ed855e07b4105c3ed07fe0d0c20041ed8052082c1a182f903da03d422084f30845082e2108201809a119a0f6c34305f207a4068811107da0bca0f4c3cf01ad064e09b843b087a05e61f6835482eb067400c848482e703b40b1416b885a0f2c2104137815604da0b4c09303260bf418381e8826f012409b416387e604f209bc09301da0b7a082c449085a0cb4163843f07fe108407bc149094903962248235088d033e117848281430abc2604095855e0a1201ac09501ed00c607880e4801f0edc2078417001e0e0c064822f0a31003e20b800f081a00c4207400f806a0e6c050841909d2003a050c0350736028400782af0816023c07a813d05d2114c2078031081a02c40894035806a103a051c059037a120c082820b016e02fc021c185028500d601a80430a461062021c0310656103201ac0d1006a010c01883b701fe0c64245811d017e028a021c0d1076e03fc02140a3819e028a050c3b701420e6c00780f5026e0d9c045813d05d60b3416c83e500520fd209bc00f09561174205840707ea023c0e7817b05e207b2072c24904c50286007840f00621034274840f00621034058800f076e03d40b4816307aa) (ReplayFast.packedGroup 6 0xa1c1428159096a06ac13d81f10232036c03f4041896e10b2017c03b005e00dc0db8065012e00e6143822f02b100de01d8035896e0dc2017c42d045e03241b58499048a13aa000c111006a0e44000802f08a200dc221849d0082044a01bc035072200040178451006e02ac08982bf06520a5c11e8449044a07dc1078497003602cc01c84d3084900e621884490302038c1ea4037806a0e4401c844c805f04440178443093a044c171845900ae01dc218402f80760dd421881b508920d4c0fb8039005e1134158825507ae089425d801b02a2077c0bf827303ea07cc13680e7006d00e601d83750862019405580f502260b8c16080d3018608041ea402f83ba03c428b828b051a0032000c035072210ec000845103a202ac0b54001806a10ec218839100760dd40888001006a10c41c8803b06ea044415b80390362100c212802f088612740a5403980760dd42248391022200bc221849d08b600e2017c03b06ea10c4032844904aa07dc1eb8225041e006c0598128800300040178443093a044c171845901fa112420182070292109411c806e805f112412a81f7044a083c052808f02e500061c8844d01ea10ec218803b06ea0d441f78415005e06c40008402805f113407a843b06a20fbc20a8403026e0006212802f000104de2188449030201be03783d481fb06c402bc4030792109201cc4310806081c0a38149084a08e428b819f053a07640f08057068e02cc28a4035806a00e407e81bf050a00d401c80fd056606fc09b814d089605641ed84d30841053601a803901fa06fc1598137002a0694032814d02aa0e3c1c2838107160cf40a4820305a5055601a803901fa06fc159813700ca06940a6801502aa02c4274811308460b8c22c8207029210020aac035007203f40df81a5056604dc032814d002a134c20f401580ca00541e6414d872611140aa80b1030205740f784c8826f10b42178433070e0694274842a81fb00ec1ab837106ee0dac0d981a506de13a41b9809185660d02023c0a5038e08f41314039806a00ec15784c1012a06fc1b54035806a0a0c1428039036e10b4115848708ba053201cc035050600ec1b8822b00760d8c1b6835706e603d401c84d7022600bc171403980760dac1b8803505f206bc0234035807604dc01a82b5045600e407e809081e703cc14c4155884e111420280b10297052424f40918456120c21983870852106c0e6809102d602c42154091845606940fb81bd048a086c20d8269039a12ec052816a807308ac01d835706da0ddc1b583cd012100d601d82ad007200d41b8842d036e08dc143403580720ab401a814b036e01941438097042e04b20a5c2ad0072052a0a6c41b070e10a41a2840907c610bc2158001058214b410a414b870e10a4217842b022b03d4085c0b1021500d601d835706da0dcc26b80f5022600d4171401583020f6c00a82170016046201cc2ad007604dc0d2822700720454023c03b06ae0d941af833106da0dcc1b48047000104de1b8842d036e04be0328159012d045612280de807306940de803881230da40e6816b014a135c0e3823d01220a5a023c37301ea0db401ac363005f05ec1bf400185da0b8c01a8115022600bc02380008217023c0b14109801a125a082c08d029a0a7c24b400783aa001a06ec2790192087c06e800a81f303240058156801f062413e400b8216143a003c1db035a003c003800b028211aa07bc1ad001a145a03bc1dd030206b403b40f183ba06040d6827d02ea145a006c14d029605b4005800d027d01d6162806100e902ce0848198804b008401281a8815f0084011812c809b077402640038302000c0d4400f801e08ea04bc00f099501ce00780f8800f003c003400b801e002a006c00f00190126007809680830afc19484948077010401d83910892100c059845100920d2c17282c301ee110c1148072809301040598431015e109411c81ad009204541ea83c5020e114422482bf06520a640e4819b01c6125422140e383ee052c13e829105260d1a059c3d5008200ec1c883c5016611242188403020e0a3c1a582e50586129407b8147088608a40fb849704fa061c12940b380820f142128239086202bc22483d5035a0774083828f04fa07dc22180b300ed02be1ea8041078a10ec0838049008200ec1c883c501261124064811505ca04bc1868472811b066c00c819c80df041c147827d03ee07f402681d903c20d1a026c19b033a11fc2764041811a010403783c68083023402083bb035e0ee402681b3064e0ef2037c08d00820eec0d983bd035e0ee41e0803b06f60f84156806f07850236020808d085a06bc0d98421086e0134193844b011a010421681af084200ec1c680af04fe055408240af811a010421681b3086e06bc2108283055a024c0718446811b010401d808d03660c3c2838386811b02bc09b808d0082142421483e7086502be09b80c9045e023402083e102d203c40d781a3043a108c13580dd015e0cd2078c137019208bc078841a82d314941f04137811a010401d838707120e4c0d783e70709045e06481a3045e041c075c21901d5023604680c9049e049a078c31709d50236020803b070e0e240d7838507020134078838f055a0df414784a1011903c601d8041070e06bc1c2806f8126038a020c03b008201bc1e083bb06f60ee411780f109fa))) (q (q (ReplayFast.packedGroup 6 0x3fc092802f01a204440028031084a112402c81bb0026047a018c03101fe06fc02c811f024a034401980138026049a019c1bf01a2031a018c423083e03d4293402f822200141b4837506e200bc11583cd06d500be14a8373005e0db415a848706c613941b7402f81ea06e40d2852706dd00ae03e804280430acc280401986e210b40db8285056604ba002c00b005e0f54083800506b212a4020400587aa041c005818d005612a40108431000a0062015c3d5001600cc1b8802b003100be1ad83c507820eec1e181b70a4100660838129003200bc254808f085100be047836c8043008401584a90862018c217402b86e6018c1ba402181b20dc200cc43300ca0dda005c019001600041d48395096e0e92005c00b003200041bc84f50731006601583c5003200c400583c107760dec11784fd01160ecc01083bc805700dc018801907220f540178132804305ec24082ee803300c400c8017875a04cc080828f027202740158131002e00fc0284019801600c401b843108920f5409c828f01fe01b40c6804903ee003c01081210312061c02f82530031012622184030096052415582cb08ae065201bc0830063000401883a9072a0e9401b84b706f100de0188001001603041d5403184c200c41e083bb078a00dc1bd822f07c20c8c15a4037801600c406083c6806303fc01b8449006211bc1c8403784c20634018803708e20e4c024848700ee0ad201bc03101fe0984225838d07fe020421f832d013e0ad2018c00b01fe04a40308127018603d406080a880170004018800b00ae0ea41d28041006e06dc05081a5074201fc1cc4057801600c402b83c107760f140db8095093206941de837b077e06441d940578062015c03cc0df0861015e018800b031a00141ea400b8062000400584310752037c1e2400b8062000402b8395074a010403281b7095209ec005804f050a01ec0d340578062098402b83c7078202fc1df84e10765015e01880570062098407c80bf01ea03fc25484330a4e10aa018c001006600c2002c079012a0012055c0ab093100de00083a906f20e9401b804080af015c25b80df070d015e216838d00ae02d205fc487017e0ad207cc0ff01b312a4216403386ea00cc1ac403180620dda007c1f7001e010a04dc0f9013500be09c802e807306bc01c40af8562036200ac1b7002901ae12a806a813f08cc04d8099864610b2016c233017600b4057809f013103e615983e081a70acc15d408181a60202077c1e703da088a070c2b309550376031838c80e3022c025807108c902a6202804b059d01561d583c700aa02a2066c18d00ee1104059840080e30b4403840c187d211842324081823e011404040af87a600b2040c24302920a5c19482fd032901de03b830f034901261c0838f07160cf40a480af052e029419484e305fa01140ca4013819a032c02480c10026020206cc2a703be075c1a382510549034e05280ae818f0a1c14282b3046d02fe0df81a481670524058c495049a02b405940af8292119418a8256815302a4271409b819208bc24c830f0162037409340638566063a02ac0af01fe11dc0df812709560254031828701360acc06c833300aa02fc00980810092033411b40b9818e0cca04ec10101f1020e07780ff051e04e40998131010600fc18c80af002e02740a2402f81fe00ac01f802e80670d6c07780ff08ee049c09c8033023600f404d8017064100ee01d846e816f0d3c05c83d6813f09e408f4089879a027c163406f823e02ec037403980720604074847d03a602240f2816503b213bc28b40b5836e0a14143809f846a0ad204bc3cb02b203a40d4808906b9014604e831c808702dc05f831e805704040194021820211d200fc0ff003e0144010401f8056007c02c811f016a02ec02180e080fb018c094402180b201f408f8289004202d40a9813f033d0146028806300f9006e063831a801303fc09280590542047c0d0819d0036061425f8142800b03fc00280d302720a3c09780090632027c04e80fc800b03fc0698139051e046c004800503fe027404b80fd84fa04d40e2818a812f019404b8503028103e609c811a81cf0f6408e400b84f6002c25a40df81fe12a203cc0ff0272047408d8079094e026c06940db886206f420d408f811e0c12069c0ff024a04e4147808300a201540a240b982de0f5c12a8151003612ea059c315041102c610f822103fa097a055c0c9048a13c203fc191074501de11380de80df047c05c80e0809f0a1c142822b0569011e049833a805f040c08e802f02350106000839e807709e4064804101f1006600c8212805f005c18f402783b60d1a000c001078a0f041dd803b06b606dc24c83c1005e0eec1bd8027044e08ac1df83c3076602c427483c700ee052c1dc402786f60f0401783bb09fa0b5c1e383c301ea13a41df83b3008e03d41da83af066e044c0f482bf004e0ca414b823f048e072c0b0402f86f600bc1de822704560efc08a83c2805f0ef41bd803b06b60eec0db8281009e0ef41e180f5005e042c1df402f878603d401d835b077606dc14082b5077a07dc017404f855a0f1c0e883f102d500be077828f009e09f4087810d063a0414017404f877a0604017c04f0771000601d8001005e0dd422484310192019409640418452026201bc1b7093100be01780370082015e0df849900ca) (ReplayFast.packedGroup 6 0x2840d28159072d005e0c081af051e041c23a81f702b200940ee802080030a3c000839d074a002c1d382ad016d001e003800280130a3c0048011000e00640d78181002e00e200cc001073a002c25c83a6801300440048001073100260088008802f0abc026400980020022008c083002d001e003804080130de40af83a2800f020c1dd400380060f14003800308a200141ea810700220064212800900ba10ea00cc3d5020e001426e80708023000c0038011064a059c224401187aa000c1c8801d020e000c2018005005203b4008843b0126141417582cd05b20f72008c003000e041c008800983020024013829103f100260d681810a2e002400c401d8006100c002842509f60e42008c0030861001e1ea8003078a001c083800308de1122003c0030722000c20184510886001c00280290276125414d833e800f0bdc28840038006004400383d508660f1c1198287022e112a003c011000e000c002801d07aa0e4c1e3843d080a041c225822703ee008c21381af03020a0413e82b505220a4c03581088047024c24d401d802210ca003c011078e004400e84270372000c1ea81070866008c0ac81f7000e0be2011c181094600640ed84df091a07e200cc0190041007600580ef089d00460018011003a008c04483bb0466022418b81670859008e00e80110006001401583d500da008c0168049072d00b61dd80238046013c012c181004a041c0ac809708fa03a4034803d03860a4c28b808d04fa07ec09f40238002008a015c01d002200140d783bb000206bc011c08b0046142c1c383f9073e0cbc014807508ed008e1d0838908ee0184076808b027a1314174802908be142c1fd4007830209f4148801903de001a010c181094607e407b401d8022000c00e81b903a500761ea80110006001401081b901f60dec1e1824901ea0ecc1da83370052022c1f484bd05d60bb405382d903060354133817d0039008600880030372041c0d2838d07be0014010802907fd008604580ed098604f2008c0010042000c002802b005e0e7419682b507aa01b405d802d004608cc1dc8101023e01b414381c108ee136403380730022017a017c03f0076011c21b402b8042001401583f7073a10741c283b9005211dc04980348057011c1fd84fb071100860018005000200841dc800b00620f0a010c0210466026c04c402180420e1400580dd071d0086045802b014a008407d802f07ee0e74211802908ee138c1f48061008a02f2017c00b005d00ae01080fb0056108c017c4fb080100ae00580f507d20fdc15c8360804306cc01582b30a19000e0008005005e008400183ab078e06bc0c080ff006603bc2278037072601bc02d8053017100de2028445005203d404580ad097900862198003805e000c1d1842b035e00841c58499087d0086017842b000a0efc1fe802901fe00cc010844101160fa407a82eb097a0b3416c80a501aa138c061804509fe04aa01ac06101da131200dc08d0a39000e0178005006a006c01b806d000605640d7849906f500de1dd801b806a00bc01b80330036026c1bc82c7035e0a1c07f818108ee049c03380cb09f20bd407481ef0119006e0c081af071a05641d2847d01fe019c037805b003500de01a842d096e0e1a01ac05107fe0ecc017800507f200cc01b8035080101460af8004809702b42894033835e00cc024c04f02b100de0dc8090806b090c1a483e8800706bc0014033835e060417d402f800200140178033073a0eac02383a0806700d4017800500da00cc0e08037084211c41dc4037801600dc22583c7089e08ac06481a301fe03aa01bc03f001603fc0238439086e08d406480eb034500d60178005006e109c20f8385006a107201bc005006e11140cb8392806f00dc002403f808e0ef201bc03707160e041c48149039a03ca01bc037008e10d201bc0b307f600d61268084805f00bc069802f005606cc019c2870932108400580e4805f001401780318566018c260842c805f00bc018800b088202b41c74031883e02b41c2402f805e108c1c78447019a113a017c00b07ee109c20f83850486053c102402b8836002c217402783aa009a004c0e302b100160048005003f00041d4401984ea0a441498015801a066a009c0ed01ad00160048013000a000402083a5002a0e52002c001001200141ce4013801200041ac400980120f1400980090032007c1bd80cf0781007e004801f002e0f1a00fc013003206f40048295003e013c1e0401f8026006414a80090042007c05f83c0803f00841df83c3048603d414b849307660cbc16480b102b60cfa00cc111000a00241dc401386b600260888005002600ac00484250722007c0d88430801300ac0098111000a006401781bd003e00241c9401981fe049408880050056004c14a802f00b211740de811f0146007c052838b00320cf414b832906260812017c38501561082015c01306ea00d41ab401381fe04440028013005600bc212845100b2039a017c02b022200140178031037a0022018c0df083500be0888005002600ac21380190896117402a82b48057004c1ba808306ed004e0888005052a00bc00980790033038400c802b009d004e01782950222001400982b500f20a14015c1b701b5004e017829501fe044400280130062109402c802b023d00c607f8125095602fc05184208027)) (q (ReplayFast.packedGroup 3 0x141ea810108f2010c08d40058002100c00283910052001c21d80930096110a001c0010012001c001801108060a54002806d084a002c2268449078a03fc006844304aa12ec007828f095d003607f8391005210ec049814904ee0b1416484ad008a048c0528012800f000c008800106a600140368009015e11340058425047207740d6801b0336005c22a800703f6003407881e3018a021c0d34017800200440018009015e11340058239084a06b40ee819b04b205c412e82a8802b112423883c4801300240014011800210c2004c13907a9001e13a828b051a0052000c00500060f54004806d000e004400081af002e) (ReplayFast.packedGroup 0 0x2007c00180010029000e00080090006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok809082 : (runProg 5 (evenMask 217) (s809082,get4 s809082 0) p809082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u55 := (R u63 (R u59 (R u31 Z3229 31) 59) 63)
  have u47 := (R u63 (R u59 (R u31 Z3230 31) 59) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s809082 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2541,(R Z4110 u100 100),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z598 u92 92),(R (R Z3099 u122 122) u123 123),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u121 Z1268 121),Z3713,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2093 121),(R Z3987 u100 100),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2645 u123 123),(R Z4135 u51 51),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z3200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1339 u122 122),Z3861,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2169 u122 122),Z4027,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z2758,Z4154,(R u65 Z421 65)⟩,⟨(R Z913 u86 86),Z3335,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3920,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2271 u100 100),(R (R Z4045 u27 27) u51 51),(R Z2271 u100 100),(R Z2271 u100 100)⟩⟩,⟨⟨Z493,Z2859,Z493,Z493⟩,⟨(R Z1021 u92 92),Z3566,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3947,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2372,Z4086,Z2372,Z2372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2567 u52 52) u58 58),(R Z4116 u43 43),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),(R (R Z3104 u92 92) u122 122),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z1276 121),Z3761,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2106 121),Z3992,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z161,Z2677,(R Z4140 u43 43),Z161⟩,⟨Z866,(R Z3209 u122 122),Z866,Z866⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3876,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R Z2220 u123 123),(R Z4031 u60 60),(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩,⟨⟨(R u14 Z452 14),(R u22 Z2768 22),(R (R Z4159 u51 51) u60 60),(R u14 Z452 14)⟩,⟨Z952,Z3385,Z952,Z952⟩,⟨Z1726,Z3928,Z1726,Z1726⟩,⟨Z2329,(R Z4052 u29 29),Z2329,Z2329⟩⟩,⟨⟨Z538,Z2887,Z538,Z538⟩,⟨(R u71 Z1167 71),Z3615,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u101 Z1895 101),Z3951,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z4094 u51 51),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2591 u122 122),Z4124,(R u65 Z63 65)⟩,⟨(R u32 Z775 32),(R u121 Z3149 121),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1288,Z3776,Z1288,Z1288⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3996 u60 60),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z322 71),Z2684,(R (R Z4144 u43 43) u60 60),(R u71 Z322 71)⟩,⟨Z879,Z3304,Z879,Z879⟩,⟨(R Z1495 u95 95),Z3895,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2253,(R Z4037 u27 27),Z2253,Z2253⟩⟩,⟨⟨Z469,Z2781,(R Z4165 u60 60),Z469⟩,⟨Z970,Z3437,Z970,Z970⟩,⟨(R Z1760 u100 100),(R Z3933 u60 60),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u14 Z2345 14),(R Z4058 u29 29),(R u14 Z2345 14),(R u14 Z2345 14)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2910,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z3619,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u101 Z1937 101),(R Z3955 u51 51),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2471,(R Z4098 u60 60),Z2471,Z2471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2632,Z4129,(R u65 Z70 65)⟩,⟨Z802,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),Z802,Z802⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3827,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2145,(R Z4022 u100 100),Z2145,Z2145⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z2729 101),Z4149,(R u71 Z366 71)⟩,⟨Z904,Z3321,Z904,Z904⟩,⟨Z1533,(R Z3906 u27 27),Z1533,Z1533⟩,⟨Z2261,(R Z4041 u27 27),Z2261,Z2261⟩⟩,⟨⟨Z482,Z2793,Z482,Z482⟩,⟨Z1000,Z3510,Z1000,Z1000⟩,⟨(R Z1814 u100 100),Z3942,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2361,(R (R Z4062 u29 29) u60 60),Z2361,Z2361⟩⟩,⟨⟨Z576,(R u121 Z2943 121),Z576,Z576⟩,⟨Z1215,Z3663,Z1215,Z1215⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3981,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u121 Z2519 121),(R (R Z4106 u43 43) u100 100),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2562 u49 49) u52 52) u58 58),(R (R Z4111 u60 60) u100 100),(R u65 Z21 65)⟩,⟨(R (R Z647 u69 69) u78 78),(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u121 Z1270 121),Z3715,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2096 121),Z3989,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2646 u123 123),Z4136,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z856 65),(R Z3205 u122 122),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3868,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2205,Z4028,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z424 65),Z2764,(R Z4155 u60 60),(R u65 Z424 65)⟩,⟨Z917,Z3337,Z917,Z917⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3922,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2304 101),(R Z4046 u27 27),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z522,(R (R (R Z2881 u52 52) u55 55) u64 64),Z522,Z522⟩,⟨(R Z1022 u92 92),Z3568,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u101 Z1889 101),(R Z3948 u100 100),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2409,(R Z4087 u43 43),Z2409,Z2409⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2583,Z4119,(R u65 Z32 65)⟩,⟨(R u32 (R u14 Z770 14) 32),(R u121 Z3136 121),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R u121 Z1277 121),Z3762,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2112,Z3993,Z2112,Z2112⟩⟩,⟨⟨Z181,Z2678,(R Z4141 u43 43),Z181⟩,⟨(R u22 Z875 22),(R Z3210 u122 122),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R (R Z1391 u92 92) u123 123),Z3877,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2221 u123 123),Z4032,(R Z2221 u123 123),(R Z2221 u123 123)⟩⟩,⟨⟨(R u14 Z453 14),Z2770,(R Z4160 u51 51),(R u14 Z453 14)⟩,⟨Z958,Z3433,Z958,Z958⟩,⟨Z1755,(R Z3930 u51 51),Z1755,Z1755⟩,⟨(R u14 Z2339 14),(R (R Z4053 u29 29) u100 100),(R u14 Z2339 14),(R u14 Z2339 14)⟩⟩,⟨⟨Z540,Z2894,Z540,Z540⟩,⟨(R u71 Z1174 71),Z3616,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 Z1896 101),(R Z3952 u43 43),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z4095,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2592 u122 122),Z4125,(R u65 Z64 65)⟩,⟨(R u32 Z777 32),(R u121 Z3150 121),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z3778,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z3997,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z2688,(R Z4145 u43 43),(R u71 Z331 71)⟩,⟨(R u22 Z882 22),Z3307,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1496 u95 95),Z3896,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2255,(R (R Z4038 u27 27) u100 100),Z2255,Z2255⟩⟩,⟨⟨Z476,Z2784,Z476,Z476⟩,⟨(R (R Z992 u28 28) u52 52),Z3439,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1761 u100 100),(R Z3934 u60 60),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u14 Z2348 14),(R Z4059 u29 29),(R u14 Z2348 14),(R u14 Z2348 14)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z2911,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u32 Z1199 32),Z3620,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3956,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,⟨Z2482,Z4100,Z2482,Z2482⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2641 u123 123),(R Z4132 u43 43),(R u65 Z71 65)⟩,⟨(R u65 Z840 65),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3829,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R Z2164 u122 122),Z4024,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z2740 101),(R Z4150 u60 60),(R u71 Z368 71)⟩,⟨Z905,Z3322,Z905,Z905⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z3908 u29 29),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2262,(R (R Z4042 u27 27) u43 43),Z2262,Z2262⟩⟩,⟨⟨Z486,Z2796,Z486,Z486⟩,⟨Z1006,Z3512,Z1006,Z1006⟩,⟨Z1831,(R Z3943 u27 27),Z1831,Z1831⟩,⟨Z2366,(R Z4063 u29 29),Z2366,Z2366⟩⟩,⟨⟨(R Z595 u92 92),(R u121 Z2944 121),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1227,Z3708,Z1227,Z1227⟩,⟨Z2028,(R Z3982 u27 27),Z2028,Z2028⟩,⟨(R u121 Z2523 121),(R Z4107 u100 100),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z4112 u100 100),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u121 Z1271 121),Z3759,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2100 121),Z3990,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2674,(R Z4137 u60 60),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,(R Z3206 u122 122),Z864,Z864⟩,⟨(R (R Z1388 u92 92) u95 95),Z3874,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2217 u123 123),(R Z4029 u51 51),(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩,⟨⟨Z440,(R u22 Z2766 22),Z4156,Z440⟩,⟨(R (R (R Z943 u23 23) u27 27) u51 51),Z3339,(R (R (R Z943 u23 23) u27 27) u51 51),(R (R (R Z943 u23 23) u27 27) u51 51)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z3923 u43 43),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2320 101),(R (R Z4047 u27 27) u60 60),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z529,(R (R (R Z2884 u52 52) u55 55) u64 64),Z529,Z529⟩,⟨(R (R Z1072 u69 69) u86 86),Z3569,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨(R u101 Z1891 101),Z3949,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2432 u127 127),Z4090,(R Z2432 u127 127),(R Z2432 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2588 u122 122),Z4121,(R u65 Z33 65)⟩,⟨(R u14 Z771 14),(R u121 Z3137 121),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u121 Z1279 121),Z3763,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2117,(R Z3994 u51 51),Z2117,Z2117⟩⟩,⟨⟨(R Z189 u100 100),Z2680,(R (R Z4142 u43 43) u51 51),(R Z189 u100 100)⟩,⟨(R u22 Z877 22),Z3301,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3878,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z2250,(R (R Z4034 u27 27) u29 29),Z2250,Z2250⟩⟩,⟨⟨Z456,(R u22 Z2771 22),(R Z4162 u60 60),Z456⟩,⟨Z961,Z3434,Z961,Z961⟩,⟨Z1758,Z3931,Z1758,Z1758⟩,⟨Z2341,(R Z4056 u29 29),Z2341,Z2341⟩⟩,⟨⟨Z546,Z2906,Z546,Z546⟩,⟨(R u32 (R u22 Z1193 22) 32),Z3617,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3953,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2461 u44 44) u64 64),Z4096,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2624,(R Z4126 u60 60),(R u65 Z65 65)⟩,⟨(R u32 Z778 32),Z3158,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z3780,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z4017 u27 27),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z2691,Z4147,(R u71 Z332 71)⟩,⟨Z892,(R (R Z3314 u96 96) u127 127),Z892,Z892⟩,⟨Z1498,Z3900,Z1498,Z1498⟩,⟨Z2256,(R Z4039 u27 27),Z2256,Z2256⟩⟩,⟨⟨Z480,Z2790,Z480,Z480⟩,⟨(R (R Z995 u28 28) u52 52),Z3501,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1765,Z3936,Z1765,Z1765⟩,⟨Z2356,(R (R Z4060 u29 29) u51 51),Z2356,Z2356⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u121 Z2940 121),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u32 Z1200 32),Z3654,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z3957 u60 60),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2487,(R Z4104 u100 100),Z2487,Z2487⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2642 u123 123),Z4133,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),Z3187,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1337 u92 92) u122 122),Z3830,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z2166 u122 122),Z4025,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),Z2753,Z4151,(R u65 Z415 65)⟩,⟨Z906,Z3331,Z906,Z906⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z3914,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2265,(R Z4043 u27 27),Z2265,Z2265⟩⟩,⟨⟨(R Z487 u78 78),(R Z2804 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1018 u92 92),Z3515,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z3944 u29 29),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2367,(R Z4080 u100 100),Z2367,Z2367⟩⟩,⟨⟨(R Z596 u92 92),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1229 u86 86) u96 96),Z3710,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2030,(R Z3983 u29 29),Z2030,Z2030⟩,⟨(R u121 Z2525 121),(R Z4108 u100 100),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z4115,(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u121 Z1274 121),Z3760,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2102 121),(R Z3991 u43 43),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z160,Z2675,Z4138,Z160⟩,⟨(R u22 Z865 22),(R Z3207 u122 122),(R u22 Z865 22),(R u22 Z865 22)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3875,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R Z2219 u123 123),Z4030,(R Z2219 u123 123),(R Z2219 u123 123)⟩⟩,⟨⟨Z450,Z2767,(R Z4158 u51 51),Z450⟩,⟨Z945,Z3384,Z945,Z945⟩,⟨Z1712,Z3926,Z1712,Z1712⟩,⟨Z2325,(R Z4048 u27 27),Z2325,Z2325⟩⟩,⟨⟨Z535,(R (R Z2885 u52 52) u64 64),Z535,Z535⟩,⟨(R u71 Z1165 71),Z3570,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 Z1892 101),Z3950,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2435,Z4092,Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2589 u122 122),(R Z4123 u51 51),(R (R u65 Z34 65) u69 69)⟩,⟨(R u32 (R u14 Z774 14) 32),(R u121 Z3138 121),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,⟨(R u121 Z1280 121),Z3764,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2135,Z3995,Z2135,Z2135⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z2682,(R Z4143 u43 43),(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23)⟩,⟨Z878,Z3302,Z878,Z878⟩,⟨(R (R Z1393 u95 95) u123 123),Z3879,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2252,(R Z4036 u27 27),Z2252,Z2252⟩⟩,⟨⟨(R u14 Z459 14),Z2780,Z4163,(R u14 Z459 14)⟩,⟨Z966,Z3436,Z966,Z966⟩,⟨(R Z1759 u100 100),Z3932,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u14 Z2342 14),(R (R Z4057 u29 29) u43 43),(R u14 Z2342 14),(R u14 Z2342 14)⟩⟩,⟨⟨(R Z567 u28 28),Z2908,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u22 Z1195 22),Z3618,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u101 Z1936 101),Z3954,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2464,(R Z4097 u60 60),Z2464,Z2464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2630,(R Z4127 u60 60),(R u65 Z69 65)⟩,⟨Z791,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),Z791,Z791⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3783,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2143 u44 44) u58 58),(R Z4018 u29 29),(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2696 u100 100),(R Z4148 u51 51),(R u71 (R Z333 u69 69) 71)⟩,⟨Z899,(R (R Z3315 u96 96) u127 127),Z899,Z899⟩,⟨(R Z1499 u95 95),(R Z3905 u27 27),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2259,(R Z4040 u27 27),Z2259,Z2259⟩⟩,⟨⟨Z481,Z2791,Z481,Z481⟩,⟨(R (R Z996 u28 28) u52 52),Z3509,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1813 u100 100),Z3940,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2358,(R Z4061 u29 29),Z2358,Z2358⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R u121 Z2942 121),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u32 Z1202 32),Z3656,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3958,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u121 Z2516 121),(R Z4105 u100 100),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2644 u123 123),Z4134,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z3198,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1338 u92 92) u122 122),Z3854,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2167 u122 122),(R Z4026 u43 43),(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z2755,(R Z4153 u51 51),(R u65 Z418 65)⟩,⟨Z910,Z3333,Z910,Z910⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3916 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2268,(R Z4044 u27 27),Z2268,Z2268⟩⟩,⟨⟨(R Z488 u78 78),(R Z2856 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1020 u92 92),Z3564,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3946,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2369,Z4084,Z2369,Z2369⟩⟩,⟨⟨(R Z597 u92 92),Z3095,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u121 Z1265 121),Z3712,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2051,Z3986,Z2051,Z2051⟩,⟨(R u121 Z2529 121),(R (R Z4109 u51 51) u100 100),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p809082 ok809082)
