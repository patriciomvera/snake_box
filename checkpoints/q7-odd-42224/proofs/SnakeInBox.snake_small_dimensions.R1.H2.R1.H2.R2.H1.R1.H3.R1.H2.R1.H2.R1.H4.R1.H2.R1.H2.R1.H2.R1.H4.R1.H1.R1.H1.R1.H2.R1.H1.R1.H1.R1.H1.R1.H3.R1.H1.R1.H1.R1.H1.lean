import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2331718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 647235) (lf 57349) (lf 57349)) (lf 3959808043) (lf 1108007568553951430) (lf 141304224751841)) (node (lf 1187975) (lf 12550824099) (lf 123710025162911) (lf 3359031)) (node (lf 84122774184073) (lf 21475229728) (lf 7449960547) (lf 3482023)) (node (lf 12013838499) (lf 14832771277) (lf 679987) (lf 1245263))) (node (node (node (lf 872488965) (lf 16643981379) (lf 872488965) (lf 872488965)) (lf 3288719399) (lf 6376087579) (lf 3350935)) (node (lf 82209907429036952849055752) (lf 846776247694688404) (lf 141302345474209) (lf 3547567)) (node (lf 102815008776339) (lf 46734412128261) (lf 7584194637) (lf 3416479)) (node (lf 6778298373) (lf 53331750395921) (lf 16577781975) (lf 13892911144))) (node (node (node (lf 1105927) (lf 16643981391) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 68725718605909) (lf 3490065)) (node (lf 3556941843) (lf 101717107974313) (lf 15772442787) (lf 3424597)) (node (lf 6375612447) (lf 8486466157489704943750) (lf 7584210991) (lf 12214255623)) (node (lf 10846928735012479320070) (lf 14430150867) (lf 8389615707) (lf 117659824472116))) (node (node (node (lf 10268844169) (lf 138552827412566) (lf 10268844169) (lf 10268844169)) (lf 1466419) (lf 139103322218709) (lf 3326247)) (node (lf 30238650327059) (lf 1414197357163462698) (lf 1062975421309026468) (lf 3440993)) (node (lf 270367) (lf 1679555) (lf 13577312605488510795824) (lf 15301640199)) (node (lf 22542605918217) (lf 120960574963908) (lf 139105067180253) (lf 15436529718)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 1108007568553853078) (lf 141304157634784)) (node (lf 1302663) (lf 169328347856932) (lf 53332690051161) (lf 3522871)) (node (lf 101715631349897) (lf 21475229728) (lf 16040943787) (lf 3252619)) (node (lf 8338730055520019054755) (lf 15906611405) (lf 2023635) (lf 15033630816))) (node (node (node (lf 2483134469) (lf 14227767375) (lf 2483134469) (lf 2483134469)) (lf 11879702699) (lf 16846135515) (lf 3514795)) (node (lf 11879587985) (lf 170427993702422) (lf 1153045214564941984) (lf 3227975)) (node (lf 6241394715) (lf 15369609413) (lf 132507057873125) (lf 3359103)) (node (lf 125906229436579) (lf 12396644407632502292496) (lf 206716307046488) (lf 125355600674856))) (node (node (node (lf 581639) (lf 117661971955796) (lf 581639) (lf 581639)) (lf 7583703081) (lf 6510321749) (lf 3293463)) (node (lf 5704687637) (lf 136901614297257) (lf 59930162520133) (lf 3424599)) (node (lf 10551960966121102983190) (lf 114362498449544) (lf 132507192058031) (lf 1105987)) (node (lf 100617059377319) (lf 14430134419) (lf 1007675) (lf 131953475846196))) (node (node (node (lf 1140957189) (lf 136354475212896) (lf 1140957189) (lf 1140957189)) (lf 3557187603) (lf 1135030266232520908) (lf 3244331)) (node (lf 10256777031044682629126) (lf 9224227824150620029082) (lf 1108016365720846502) (lf 3391845)) (node (lf 794657) (lf 1925327) (lf 141303419347121) (lf 16107044871)) (node (lf 10920940892388331913224) (lf 120960574849172) (lf 141304224522429) (lf 12482797626)))) (node (node (node (node (lf 1597573) (lf 15033172035) (lf 1597573) (lf 1597573)) (lf 7315267627) (lf 66526963769431) (lf 3187075)) (node (lf 1695919) (lf 169328347742228) (lf 53332555800609) (lf 3522875)) (node (lf 828746454143238280) (lf 680003) (lf 68727060930667) (lf 3449251)) (node (lf 3557072931) (lf 778319) (lf 2056371) (lf 16644243576))) (node (node (node (lf 4630814725) (lf 15033172047) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 14967070875) (lf 3326217)) (node (lf 1812111379) (lf 105015642841255) (lf 7181475939) (lf 3260747)) (node (lf 1279039888104259596) (lf 15369543813) (lf 132507057823949) (lf 3506559)) (node (lf 125906229436549) (lf 15101206673) (lf 17181909238) (lf 138549740404776))) (node (node (node (lf 1630343) (lf 131955623329876) (lf 1630343) (lf 1630343)) (lf 7583703081) (lf 68725718556749) (lf 3391773)) (node (lf 99516071190661) (lf 136901614280857) (lf 13134568226422340206660) (lf 3227993)) (node (lf 14966595743) (lf 647245) (lf 1974385) (lf 1105999)) (node (lf 127005875298467) (lf 48933972254741) (lf 16980598971) (lf 12214362166))) (node (node (node (lf 630797) (lf 136354743648356) (lf 630797) (lf 630797)) (lf 3959840803) (lf 6510338139) (lf 3457325)) (node (lf 100615985504407) (lf 12685099188) (lf 9076870067985174806694) (lf 3211631)) (node (lf 88521290481808) (lf 1053962173398220994) (lf 1153054011731837104) (lf 16912449543)) (node (lf 101716705222821) (lf 52232641470487) (lf 1153060609606779068) (lf 116560715481146)))) (node (node (node (node (lf 1597587) (lf 1884227) (lf 1597587) (lf 1597587)) (lf 1351139265060618252) (lf 1794139) (lf 3252619)) (node (lf 3288473609) (lf 103915996881045) (lf 12986944728738332016672) (lf 3440961)) (node (lf 3959676955) (lf 1728707) (lf 62129722662989) (lf 3187075)) (node (lf 29139809902597) (lf 1827023) (lf 1126035161941164210) (lf 102265856147496))) (node (node (node (lf 11074183301) (lf 1884239) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 1810525) (lf 3260687)) (node (lf 10134659219) (lf 9076653869361651925142) (lf 15772459235) (lf 3211601)) (node (lf 1279072873855746060) (lf 8412670172895966150788) (lf 1135039063399416012) (lf 11274616839)) (node (lf 1368103) (lf 1728595) (lf 17181909176) (lf 13087703092))) (node (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 97318457376912) (lf 123709890978005) (lf 3359007)) (node (lf 810731505810817156) (lf 1116994424628740248) (lf 13134568226422339960868) (lf 3318163)) (node (lf 14966579351) (lf 745539) (lf 62129856913457) (lf 14362001415)) (node (lf 8486322024707362447494) (lf 12544200348022960848916) (lf 1711436586065690716) (lf 116560447045686))) (node (node (node (lf 647185) (lf 16913318012) (lf 647185) (lf 647185)) (lf 12148170899) (lf 6376087639) (lf 3424565)) (node (lf 118209782210711) (lf 105015911309471) (lf 66528037642281) (lf 3342703)) (node (lf 2885984291) (lf 7315497029) (lf 1007715) (lf 12215058486)) (node (lf 828755251310133384) (lf 12617996332616565440534) (lf 25636585582) (lf 15436562490))))) (node (node (node (node (node (lf 155653) (lf 1695811) (lf 155653) (lf 155653)) (lf 3959775267) (lf 999917328870719638) (lf 141304224686305)) (node (lf 1302673) (lf 12550824083) (lf 1008928926708908190) (lf 3408183)) (node (lf 101715094462613) (lf 2621488) (lf 7449960491) (lf 3359091)) (node (lf 15235063971) (lf 15906513101) (lf 1666398938913718322) (lf 1695896))) (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 104576584825608357357961242) (lf 3416479)) (node (lf 10805715081) (lf 846777897163456660) (lf 141302345375905) (lf 3178821)) (node (lf 120409073868947) (lf 55531042021381) (lf 68726792429645) (lf 3441021)) (node (lf 55528894275589) (lf 62127843418129) (lf 16577781943) (lf 116559507521576))) (node (node (node (lf 73735) (lf 16644694136) (lf 73735) (lf 73735)) (lf 7583703087) (lf 6241869909) (lf 3424531)) (node (lf 5704425491) (lf 101717107974297) (lf 1876069) (lf 3490133)) (node (lf 2080595991) (lf 13356277897) (lf 13503521126143666798638) (lf 12214919222)) (node (lf 96218610196643) (lf 14698586323) (lf 8389615675) (lf 123157382692916))) (node (node (node (lf 11342585993) (lf 125359358771296) (lf 11342585993) (lf 11342585993)) (lf 3691421747) (lf 139103322218701) (lf 3424553)) (node (lf 47832446984211) (lf 1414197357163462682) (lf 129757741613220) (lf 3490145)) (node (lf 6509830175) (lf 1794253) (lf 13577312605488242360368) (lf 15301927012)) (node (lf 57727112241189) (lf 120960574963860) (lf 139105067049149) (lf 131953610063926)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (lf 128654538793122) (lf 9076798001593970114710) (lf 141304157569248)) (node (lf 1433735) (lf 169328347856916) (lf 53332690051105) (lf 3359035)) (node (lf 6789122479188201341064) (lf 21475229728) (lf 9224444023324234498218) (lf 3375481)) (node (lf 1351717) (lf 1695823) (lf 2023603) (lf 15302066276))) (node (node (node (lf 4630618117) (lf 14228774996) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 14832853147) (lf 3547567)) (node (lf 14027071633) (lf 1396146124410372118) (lf 1153045214564843680) (lf 3162443)) (node (lf 1812111373) (lf 13758931077) (lf 139104396091627) (lf 3383707)) (node (lf 99517145063557) (lf 12396716465226540220432) (lf 25233924200) (lf 15436415016))) (node (node (node (lf 1122439) (lf 123159530176596) (lf 1122439) (lf 1122439)) (lf 401425) (lf 68725987057741) (lf 3195163)) (node (lf 99516071190675) (lf 136901614297241) (lf 59930162520101) (lf 3490135)) (node (lf 10805829787) (lf 13289160840) (lf 131407411994799) (lf 1597575)) (node (lf 127005338443943) (lf 8043744303020015894674) (lf 8255135803) (lf 136351522422836))) (node (node (node (lf 139277) (lf 138553498501216) (lf 139277) (lf 139277)) (lf 3959873587) (lf 1135028616763703500) (lf 3309867)) (node (lf 87421443301523) (lf 9224218816401005428890) (lf 1071983720075411622) (lf 3424613)) (node (lf 6509830161) (lf 1794243) (lf 132507057660081) (lf 16107233392)) (node (lf 97318121824421) (lf 1761367) (lf 139104127525053) (lf 13087752250)))) (node (node (node (node (lf 1204359) (lf 15033983072) (lf 1204359) (lf 1204359)) (lf 7315218469) (lf 66526963769429) (lf 3195139)) (node (lf 927837191354318982) (lf 103916265447589) (lf 12986944728738600517712) (lf 3350935)) (node (lf 828750302635278472) (lf 811075) (lf 68726792478821) (lf 3473785)) (node (lf 55528894275619) (lf 909391) (lf 1859795) (lf 16912679036))) (node (node (node (lf 10000343173) (lf 15034081376) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 14698569883) (lf 3162383)) (node (lf 1812127763) (lf 105015642742935) (lf 6778806307) (lf 3342667)) (node (lf 1279072873855795220) (lf 125908377247941) (lf 139104396091597) (lf 3539327)) (node (lf 810740302977712260) (lf 16174948497) (lf 140754200477880) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 7583703057) (lf 6241820749) (lf 3440925)) (node (lf 117108257235077) (lf 136901614182553) (lf 13134568226422340206628) (lf 3359067)) (node (lf 12819095707) (lf 876621) (lf 62129856946281) (lf 1695879)) (node (lf 127005875364007) (lf 12544200349672429731908) (lf 16846250171) (lf 13087719478))) (node (node (node (lf 13691388045) (lf 138553766936676) (lf 13691388045) (lf 13691388045)) (lf 12282405043) (lf 6510338135) (lf 3522861)) (node (lf 118208171548823) (lf 16912982202) (lf 66528037642341) (lf 3244399)) (node (lf 123156108132496) (lf 1679437) (lf 1085498367919390896) (lf 16912539772)) (node (lf 6789194545579406164104) (lf 12617996333166656897094) (lf 1139548160517701820) (lf 117660227125306)))) (node (node (node (node (lf 1597603) (lf 1884355) (lf 1597603) (lf 1597603)) (lf 1351139265060569100) (lf 6376104027) (lf 3285391)) (node (lf 5435957257) (lf 846777897163571364) (lf 12986944727638820388896) (lf 3473729)) (node (lf 3959644179) (lf 1859779) (lf 7584194661) (lf 3219847)) (node (lf 55528894308389) (lf 1958095) (lf 16712130791) (lf 11274838056))) (node (node (node (lf 13221666949) (lf 1884367) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715651750) (lf 53332555817045) (lf 3293455)) (node (lf 10403094675) (lf 9076626847213796245654) (lf 15369789603) (lf 3342673)) (node (lf 1302559) (lf 1630279) (lf 1135037413930598604) (lf 11275395112)) (node (lf 30239321546787) (lf 5839167571) (lf 2056315) (lf 12080242740))) (node (node (node (lf 10268778629) (lf 15436791894) (lf 10268778629) (lf 10268778629)) (lf 131953275027624) (lf 139103322218715) (lf 3211559)) (node (lf 954846693886673028) (lf 1116994424628641944) (lf 129757741859012) (lf 3342687)) (node (lf 14966841503) (lf 876635) (lf 62129722695729) (lf 14362402902)) (node (lf 8486322024707295297670) (lf 12544200349672429617172) (lf 208915598884972) (lf 117659958689846))) (node (node (node (lf 647199) (lf 136355548954736) (lf 647199) (lf 647199)) (lf 12550856883) (lf 6376054815) (lf 3473717)) (node (lf 6715326495144419672198) (lf 105015844192430) (lf 1925227) (lf 3408241)) (node (lf 2886000675) (lf 7315628109) (lf 1007699) (lf 12483493946)) (node (lf 828759099802173576) (lf 122609976631495) (lf 25636585566) (lf 131953878499386))))) (node (node (node (node (node (lf 286725) (lf 1597519) (lf 286725) (lf 286725)) (lf 7181131819) (lf 1108007568553951382) (lf 141303956250849)) (node (lf 1433745) (lf 1482805) (lf 1004422578034032798) (lf 3424567)) (node (lf 88520954912905) (lf 2621472) (lf 16040960235) (lf 3424627)) (node (lf 11476983971) (lf 14832738501) (lf 2056439) (lf 14228324436))) (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (lf 3154468903) (lf 14967087323) (lf 3449251)) (node (lf 11879456905) (lf 1499191) (lf 1153045214564942032) (lf 3227973)) (node (lf 119857371898002) (lf 11953868503918561476612) (lf 8389501029) (lf 3473789)) (node (lf 99517145063587) (lf 62128917192721) (lf 16577650871) (lf 117659019165736))) (node (node (node (lf 188423) (lf 16912449615) (lf 188423) (lf 188423)) (lf 401449) (lf 8389369947) (lf 3211543)) (node (lf 3556941829) (lf 136901614297269) (lf 59930430972003) (lf 3539285)) (node (lf 6375596059) (lf 13960265924) (lf 132507192090855) (lf 12482723847)) (node (lf 100616656707747) (lf 14295916691) (lf 1007723) (lf 125356405981236))) (node (node (node (lf 11342651529) (lf 15436873824) (lf 11342651529) (lf 11342651529)) (lf 3959857203) (lf 139103053717709) (lf 3522857)) (node (lf 47832447049751) (lf 105016045559979) (lf 131407143297191) (lf 3514795)) (node (lf 270353) (lf 1925325) (lf 13577312604388730732592) (lf 1884167)) (node (lf 57727649128487) (lf 117112082825364) (lf 141304224653533) (lf 136351656640566)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (lf 128655344124075) (lf 53332287348821) (lf 141303889133792)) (node (lf 1433759) (lf 1387137825643986964) (lf 53332690018385) (lf 3391803)) (node (lf 720660063086346376) (lf 565315) (lf 1941613) (lf 3408249)) (node (lf 2751766563) (lf 663631) (lf 2056419) (lf 1884312))) (node (node (node (lf 2483200005) (lf 14362001487) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 14967070931) (lf 3383707)) (node (lf 14027202705) (lf 170427993604118) (lf 1153045214430625952) (lf 3195211)) (node (lf 6241345549) (lf 15369674949) (lf 139104127639781) (lf 3408255)) (node (lf 125906229469349) (lf 15101206733) (lf 25233924184) (lf 131952670539816))) (node (node (node (lf 1237127) (lf 125358553464916) (lf 1237127) (lf 1237127)) (lf 925745) (lf 6510321741) (lf 3244315)) (node (lf 117108257235091) (lf 101716973658265) (lf 59930430971941) (lf 3539287)) (node (lf 10805829783) (lf 13960265864) (lf 1080995317913600174) (lf 647175)) (node (lf 127005875314855) (lf 1744981) (lf 16980599019) (lf 138550545711156))) (node (node (node (lf 5167521805) (lf 15436906596) (lf 5167521805) (lf 5167521805)) (lf 3691405347) (lf 1826911) (lf 3391789)) (node (lf 100615582834835) (lf 9224227823600260169882) (lf 1108012517094375590) (lf 3457381)) (node (lf 123705863954585) (lf 1925315) (lf 141303419117745) (lf 16643981319)) (node (lf 101716168335525) (lf 52232775721043) (lf 1153060609606910172) (lf 12482895930)))) (node (node (node (node (lf 1335431) (lf 15301640259) (lf 1335431) (lf 1335431)) (lf 7315267621) (lf 1549304248486510676) (lf 3219847)) (node (lf 1187857) (lf 103916265447573) (lf 12986944728738600517664) (lf 3375425)) (node (lf 828750302635262088) (lf 1614019) (lf 8389501035) (lf 3506553)) (node (lf 3557105701) (lf 1712335) (lf 1859763) (lf 98967321215016))) (node (node (node (lf 11074084997) (lf 15301640271) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 16846119067) (lf 3211535)) (node (lf 3422740499) (lf 7010591510958326464662) (lf 13060772240729089523746) (lf 3539277)) (node (lf 1279072873855795212) (lf 125907840311429) (lf 139104127590605) (lf 1245191)) (node (lf 1026913085091496068) (lf 132506252353681) (lf 140754200477880) (lf 102266661453876))) (node (node (node (lf 22541129293829) (lf 138552693194836) (lf 22541129293829) (lf 22541129293829)) (lf 132503030849705) (lf 8389369941) (lf 3473693)) (node (lf 117110136316053) (lf 833265998702641304) (lf 13134550210374361710628) (lf 3277151)) (node (lf 14966579355) (lf 745551) (lf 62129856946225) (lf 14227767303)) (node (lf 6715398561535624495238) (lf 12544200349672429731860) (lf 16846119099) (lf 12214460470))) (node (node (node (lf 253969) (lf 16108011632) (lf 253969) (lf 253969)) (lf 12550840499) (lf 53332690001951) (lf 3375413)) (node (lf 118209782161559) (lf 16912982196) (lf 62129454227497) (lf 3285391)) (node (lf 1335331) (lf 6241787981) (lf 1153054011731607728) (lf 11275534376)) (node (lf 828759099802173604) (lf 12617996333166656897046) (lf 1153060608667254972) (lf 123157785346106)))) (node (node (node (node (lf 873787397950718084) (lf 16107044931) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 8255152219) (lf 3318163)) (node (lf 3288604689) (lf 846777897163571348) (lf 141302345474257) (lf 3506497)) (node (lf 6107389979) (lf 1613893) (lf 68727060930637) (lf 3375485)) (node (lf 3557072901) (lf 1712209) (lf 16712130775) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 16107044943) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 68725987057755) (lf 3326223)) (node (lf 7748434236364146507923) (lf 9076653869361651826838) (lf 15772475619) (lf 3375445)) (node (lf 2214846491) (lf 1468216364241534982) (lf 1957999) (lf 12080021511)) (node (lf 30239724216359) (lf 6107603027) (lf 1024123) (lf 13893009460))) (node (node (node (lf 11342520453) (lf 131955757547606) (lf 11342520453) (lf 11342520453)) (lf 131953275027600) (lf 139103053766869) (lf 3227943)) (node (lf 954862087049461892) (lf 1116994424494424216) (lf 129757741858980) (lf 3375457)) (node (lf 8191210140627843104918) (lf 12175328519692063703106) (lf 13577312605488510992464) (lf 15033171975)) (node (lf 1384489) (lf 121510330785941) (lf 208915598884956) (lf 123157516910646))) (node (node (node (lf 647215) (lf 138554572243056) (lf 647215) (lf 647215)) (lf 12282388643) (lf 105784551419033653416149022) (lf 3506485)) (node (lf 7895918115861830975622) (lf 105015844192414) (lf 7449976939) (lf 3441009)) (node (lf 11208532131) (lf 100344827939109294114897932) (lf 1007667) (lf 1245251)) (node (lf 828759099802157192) (lf 135804653068487) (lf 25636487262) (lf 136351925076026))))) (node (node (node (node (node (lf 548869) (lf 1695939) (lf 548869) (lf 548869)) (lf 10994736881380318601250) (lf 1108003719927611542) (lf 141304157634800)) (node (lf 1695889) (lf 1387137825643986964) (lf 1843297) (lf 3506487)) (node (lf 101715631349909) (lf 21475229728) (lf 16846266603) (lf 3539315)) (node (lf 15235080355) (lf 15906480325) (lf 2023651) (lf 14362542166))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 14832853203) (lf 3482023)) (node (lf 14026940553) (lf 170427993702438) (lf 1013431976714698912) (lf 3342661)) (node (lf 2214813717) (lf 14295867589) (lf 8389501005) (lf 3539325)) (node (lf 125905424130211) (lf 12396716473473078771788) (lf 2039929) (lf 123156577386536))) (node (node (node (lf 319495) (lf 16913129596) (lf 319495) (lf 319495)) (lf 3288670225) (lf 68725987057749) (lf 3277079)) (node (lf 5704425477) (lf 101717107875993) (lf 57731139264549) (lf 3359063)) (node (lf 6375596055) (lf 114362498449544) (lf 132507192090799) (lf 12483354682)) (node (lf 127004935774371) (lf 14698602707) (lf 1007707) (lf 15436513332))) (node (node (node (lf 6198790635083801870468) (lf 131956428636256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557187619) (lf 1008927827197329612) (lf 3195179)) (node (lf 10256632915856606773254) (lf 9224227824150620029098) (lf 1108016365720846534) (lf 3342691)) (node (lf 6509830161) (lf 1794255) (lf 141303419347153) (lf 1884295)) (node (lf 10920940892388331929636) (lf 990909030104334484) (lf 141304224653501) (lf 138550679928886)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (lf 3288686629) (lf 66526426882133) (lf 3162371)) (node (lf 1695903) (lf 1387137825643986964) (lf 53332690018337) (lf 3440955)) (node (lf 828750302635278484) (lf 581699) (lf 62129722712165) (lf 3424633)) (node (lf 29139809902627) (lf 647239) (lf 2056403) (lf 16107372656))) (node (node (node (lf 4630683653) (lf 14362992726) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 16846151899) (lf 3211529)) (node (lf 1543675923) (lf 101717107859607) (lf 1859683) (lf 3244363)) (node (lf 2214764557) (lf 14295801989) (lf 139104396091621) (lf 3441023)) (node (lf 125905424130181) (lf 16175079633) (lf 206716307046488) (lf 136350717116456))) (node (node (node (lf 1368199) (lf 15436775508) (lf 1368199) (lf 1368199)) (lf 3288670225) (lf 8389402717) (lf 3277083)) (node (lf 117110136283283) (lf 136901614280873) (lf 57731139018789) (lf 3211609)) (node (lf 12819112095) (lf 13960249480) (lf 1076488969238724782) (lf 1695751)) (node (lf 127005338427555) (lf 51133264076821) (lf 16980599003) (lf 102266795671606))) (node (node (node (lf 106501) (lf 131956697071716) (lf 106501) (lf 106501)) (lf 3691405331) (lf 53332690034775) (lf 3440941)) (node (lf 118207768879251) (lf 139100906021045) (lf 1108016365720617126) (lf 3539301)) (node (lf 123705863905425) (lf 1925339) (lf 1153054011731837136) (lf 16644104312)) (node (lf 101716168335497) (lf 52232775720983) (lf 1153060609606910140) (lf 13893058618)))) (node (node (node (node (lf 1335443) (lf 15302418532) (lf 1335443) (lf 1335443)) (lf 1351106279309082636) (lf 1549304248956297302) (lf 3227907)) (node (lf 2214731785) (lf 101716973625493) (lf 12986944728738600452128) (lf 3408193)) (node (lf 1269787) (lf 1630403) (lf 68727060930661) (lf 3539321)) (node (lf 6778331173) (lf 1695943) (lf 1728691) (lf 100066832859176))) (node (node (node (lf 13221568645) (lf 15302516836) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 9224371956933029675162) (lf 3244303)) (node (lf 82814444134824463330082835) (lf 9076653869361651925158) (lf 15504023779) (lf 3178833)) (node (lf 1279072873453092876) (lf 125908377182341) (lf 1080994218402152652) (lf 1245319)) (node (lf 1026919682161262724) (lf 8855446076609906966672) (lf 16712122552) (lf 12080144436))) (node (node (node (lf 1188959098322862084) (lf 123159664394326) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 132503030800529) (lf 8389369933) (lf 3522845)) (node (lf 117110136283269) (lf 1116994424628740264) (lf 13134568224772871192612) (lf 3293535)) (node (lf 12819095703) (lf 876623) (lf 62129856913489) (lf 14228185172)) (node (lf 8486285992611741450374) (lf 12544182333624451366932) (lf 2072701) (lf 13893025846))) (node (node (node (lf 385041) (lf 16644882552) (lf 385041) (lf 385041)) (lf 12148170915) (lf 6510338079) (lf 3391797)) (node (lf 118209782145171) (lf 105015911309487) (lf 66527500738601) (lf 3309935)) (node (lf 2617548835) (lf 5436448781) (lf 1153054011597390000) (lf 12080840756)) (node (lf 792726454291169416) (lf 12617996333166656798742) (lf 210014909087838) (lf 125356808634426)))) (node (node (node (node (lf 1089541) (lf 16107724912) (lf 1089541) (lf 1089541)) (lf 3288719403) (lf 6241869851) (lf 3326211)) (node (lf 5436219409) (lf 828761849185206420) (lf 123709890896033) (lf 3522881)) (node (lf 10404369013426501148690) (lf 55531042086981) (lf 8389533805) (lf 3391869)) (node (lf 6778429477) (lf 62128917192781) (lf 16712130743) (lf 11274936360))) (node (node (node (lf 7231862348606289805445) (lf 16107823216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 401455) (lf 6510321755) (lf 3457297)) (node (lf 1220629) (lf 9076653868811560468630) (lf 15504007331) (lf 3391829)) (node (lf 2214846487) (lf 15503909063) (lf 7584211051) (lf 12080701492)) (node (lf 10846892702916925472774) (lf 5704933395) (lf 8389615723) (lf 116560312827956))) (node (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 131953274978448) (lf 123709890928845) (lf 3309863)) (node (lf 1237015) (lf 1531963) (lf 125909249589412) (lf 3408225)) (node (lf 1318945) (lf 1695949) (lf 13577312605488510992432) (lf 15033491552)) (node (lf 26940786663461) (lf 121510330671253) (lf 208915598770268) (lf 125356540198966))) (node (node (node (lf 9961593105864873607174) (lf 138555109113976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388627) (lf 123710025195735) (lf 3522869)) (node (lf 7896026205551422750854) (lf 105015844126878) (lf 7315742763) (lf 3457393)) (node (lf 11476967587) (lf 14027432133) (lf 811059) (lf 1597592)) (node (lf 1400875) (lf 122609976533143) (lf 141304224751857) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p2331718 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20dc426891f10c6044c088816d1102024c11581f8929f170c2ee407781be014c00f894f00ed257e2cd859d0681256e4ce8982929f256c3a5804f00a21cfc49d8671927e260a03bc01f00a600840118095012e037c4d4895b0132009403b894f0ce2208c3e5889f01960442338c4c303d619c4089825d011a08bc0b9895f036e060c4c887c692bf04444af85b712ae25c42cd8878929f07ac4ad896302260444440893b0f721ef432a85b90b6e09742cd859d011a0d040b984a3069901de00f80530042008c04a809701be045c4d4895b013200940fc822b04ba01dc33888230f9623fc14f80cb003a071c43b4671898619c43de86548ce324fc40386558b7216dc2b6859b0b3a0d3c1a68315068101de4a7887110461f2c03b898109ba1434297821b10fe19c422a86270caa04e24a7c94f0b7216dc2b489ad8b0e13724a7c837102e253a4d4c95b1352263c4d5c1fb009e07f408880cb1332227a4d4c95b03fa07ec0be804f035a1ee43de87cb022616e42db859b0b3a167c1a081db069a02344d3c4a302e51ac610d86b10bb5269638087249347227c14c894a93430cb426f499f838a09f415d499d869a0d2c19383b6851b098c146499b803a266618a83170695201e1af8807072a0e5c19c8348857b162c15e4997838a09f415a4995845a264e0a780929323166c274494f8b7216dc2b6859b0b3a253a4a1c395072e0d32374c4490caf04e432986250cf21b04147858107b118ae31586568d631c94340c7010ce119be196894d09bd18b626c86fb0c371c843744615865a04444a684df019a069c00e40079286026404b807900ea00940118021000e000c00082910cea19e431686250d02194c33781390436085c20f837b09fe0d7400286b10c2a186c322864f01ce262c08f498f83fa07ec0be81b691070b34441498d834a0a6a4c5c26b054d25c6292845512e2086a4c4c3150636137a4c3c277053519261e183e28c3b187432449858e761e843ce87af127a16dc49f859b0b3a0d044c1c34d06960dfc19c49818b26165425d801d019602f248fc9730892104c48f494d8b2612ec4a683e492ff103c1dd83d692e304e433887010ca9250e4a18099012e0094010897092fb0cfc1a6497b875e15da4bcc4f30b56238e46183088d3f1a7c47185aa92ef0cb42714975867e13b24b9c44908260f6a4b8c301042e1a5c4b7c7210cd925b6067894a92d709e4065829c923f126c48f86be91b3236437449698c2a191407449678e1a16aa143c301050e2596450869692730334088466791721c322c8c5910be5192e2ca84dc80ef1f2c49f8852800b01dc00286671272192a4b1c7cb127621c24a1c07700aa00044a18099012e008c010800506021a5c31186510272107c32586150cb606fa4b0c5ff0b71257e49f81a50196202e405801c92bb0ebc1a6495b85a60b343e54959881e16b24abc6010b7122063e288171101255619684db0b260f824a9c7571056024a4a8c3af0959253e1a0834c929b033400e494b878a02f2375c7110dd51fae3f5874700392526328866d02720dec10d49438132025c01180211286251e09c8945923a19424a1c099012e0094010837b043619b448ec6231239250649e893f81aa044249ec2d1059a1eba49dc2cd035a07e249cc35b023a081a325c6ad0c9601e403a80070006047c102835c926f245418149358b3616c2499c90d0db924c62ce85b4925f01fc1ae86350e361ab2234c36f08d124b615b82bb02ae03f2485c90b0d0124ae18288cb055124a623083e2924f235418548cd919a0c0a492c69d0dc71b94371492385a216da490c4950e3e247e39086de923b1a5c185491b8782101a48cc279019e0a7248bc90b0e5124562fc88f191e21ca247cc69f11f217ea344c62b0d11244e2068911889205a424a490f82d20c1a486c72b0e51242e31689098d2a0c12483c29b053a033c44f49058ba21662481c7110e1d240625b84e891ff09e413b801c91ef23dc34048fd835206c400e48fb88da17da47cc62b0e6523de3168695060523d639786858e221a12479c273039a0adc27684ef097a08e42a646c98e221b22478c72b0d2919fe315867e91df0f0420047038b061774381872b0e3923b606683c507c523ae22a85dc91d305bc049463d8e06160a310c07f0c4218f2473c195051123960cf828891c718ac38b48e185c2176c108830291bf066c14446c3915e1c8a314c6290d852376132828a91b7235418248d98e421a5a46bc3050bba235634b88d38e421c7a468c2cb0b69233e16785b2919b0a9c465c69511931cac34048c7801a005c0da48c5860a230e38787110d31046609c813300de046c08c88c1801201fc309871b0c69186600486178c32185a45fc7010dd922f6131828a917718ac34f48b98e421afa45bc45b08c60dc245ac00906ba185c38486ae916711842f648b18a760dbc23548af8c4a19e2456c5c30bb522ae1da82570ae922a62ed85ab114f1c7c452c7210e19228e38688a18e4219da44fc1a50356007244ec1cd03f5226e16785b6913305fc105836d86da007223ac0e508ea225e1fa8581055111be1cf844d093510fe21f846f09292256208878691272124208884a91230cb41f0488f8fb610443ee488d90da222e279887491131f7c27987e2910f21ec442c24d0605220e14d829d1103032c06881a50039) (q (ReplayFast.packedGroup 6 0x199e33383d293f7101c20483c7090527ae16782a28d7f16b438687210d7e03244f589ce93f3170c22785dc8d671acc1ae49f7833613d40f449f584c60aaa4c9c3c107c510de22e8436914b0aec15c823513251c7e38f88a50b5927ce46285ac93e30a7c2cb83e48ddb1bb426949ef80ca0d2a4f6c263051127ae2c083d48817037c236840a923b24741ea49a5838a24b2376c9a50dd927a634b83048c6b18d403f49e7839a0ada4f2c16911c7238c2d746638e22198a467c5ff119d278e07b82ba8d5f1abc1ae49e18b1e16144efc0f5080d27760dc81e693b703d415c49d981ea0b1c15c49cf939e16b24ebc1c5056d22de2c684b9116e17b24eac33109bd23a60b688e893a712dc2d0897493a3166c4b449cf91460a2a4e6c5db11aa0c0a4e5c045008e0aaa4e4c5a30b4a213c207885a938f17ec2a385dc938b134c2bc85da938715f449b465184c62332313c6270bde0e1432849c1924e176a4dfc8a305111b1e22e89be88571cac36340bb817610ac09249bf87860f9a4dec4b7134126ee0d7833709bd26e629585450add26de295856e936b151425e84e6936711fc1e384009363057c18249af87860f824d5c1a709b926a614587298e521cac33a425584aa024a4d3c529134712e426d499d81a60f92355c05b065e0d2a308c6110d560d724c4c0f5067e101a4c2c265051126062de85da92ef1c4439149718a0a153411c823305cd189e2fa85f10a5614cc3134969867e026c2c984ec82ab0554218848292c70eec1fa495b8b920b824a4c57d0bf5251e3e5819b10e1251642886031095250611b822f03f5247639186c18e221b02483c14d134d23fe2be85dc91fb0cb426d48d989761372440c6ad06b91ba60d6829e8cef104c2d6409988e617ea04bc1c905ee0ad2010c2d30b7100060008099012e008c0108945026119be2c983e28cdb0eb425646518b9a189e2e783708c4710442d64547921a1c72251c1fb02fa07f2146c1c9012506162cf85b680ef09540fd4053834e07e2012c0510c4d007e45185aa800f12dc26d40058b56228c1464001803e014c01080270046009404a8055012e026406f811700ee1dd425180070e761e7447f80050f5a1e840c280d5021a252c00e80010f620c2c34b86230ca204e421c844f07d20f8c3d383270b12164c1e083c3075e05b41b8834d01260d042a381cf09d1000602a80770eea035404c8097004a008c010830b0d2e188c328866d0272086c21c850d07c6163c2f6860300021e9a0c2c01f00a600840138023004a025402a80970132037c03b87750cde128a003c07700aa001c3ca4005803e014c01080270046009404a8055012e026406f811700ee1dd4251873b0f3a19c43ca88ff030a1e8c06a894b0009061600f80530042009c0118025012a015404b809901be01dc3ba8185094519be0c287a2800b1cec3ce830b0d2e188c336800504361ea4286898111fa137232bc7210ca119564b2829089471ebc251866f0f5e16e430285ff0f4e1ec4227894689471ebc39d87a10f3a19543d189410f2a128c16586568947044c31385b906960d3419684a312b519563d786550cdf24f416587950caf19dc3cb46558f5e1cec3d0879d022619543ca89850b7216dc4af834d094619ba32ac6570dd211543d389570f6101de03b8099012e02540128023004e008402986550f22001c3bb8881120e1e3c46c83af069e0cb43c5891d0ca219b409c821b0872149444186030f25247e2868572920f0c2c34b86230cda001410d878b0a1a06b44bb48d980021e2244fc52f09b9220e25284ad02a205c2440c0770caa1e440c28784900f0e1c1c285ec8e1f07340fc465580ee1e0c39b877f022e037c04a8053003e001c3bb88ff059e1c3c48389a30ca91c3e3c187370efe0b3c2db895f130606b432ac1f903fa08ac32a825c8ce319c4148467784c60a1a338c91d0ced19be4a1834b069a0ca41db462792be16da03bc00700ed189637685ab0c4e1c4a03bc0df00a6007c03b874b009e014439f893b059a19c204dc33f0b42101a03bc07701be026404b8095004a009c010805301360b343de86250f8a00043e180050f920ebc403834f01261c3c3374807800a1f2412a891d0cda086c28687c70a9215ca387c16d021a0f7c18584ad0d2e180c31187cd0e3e01d62de85250bb50016279851b0616000e46c84d88003026404b8075004a008c010800300020012337c07701360b340c287be8c4b01dc04d82cd0f72007c0c287bf065a19bc0d3801d0c2b03340e1c3c507c9061604c809700ea0094011802100060004440409b81be014c089801f00a600840138023004a025404b80990136037c03b81850386130c4c787bd0c2a05b404982550f9213cc28d85ab043625bc38646158132025c03a80250046008400180010f86001618586970d32188c312866d12921c3c10b85ad000a10444b441c3898624fc40381130222032c4cc889f003a07e40e1861502da024a30ac01d038e219448f884e830b01dc08b80df0136026404b809500ea009401180270042014c00f8003000206143dc87c50c2a1efc440c30b0d2e1a6431186250cda2524387821712b225a40024185927e26ac44081ad131223fc14f80cb022624ec115825d035a23fc4c0801d1106137c26e8185065215ac2978529069a0bcc1cb809306e2053c2ea82ec9103) (ReplayFast.packedGroup 6 0x2e407e4a9d8b3a16c254dc7d70036004400c86d8953322ec52e40f981f2120c20041d7846a075a54bc5c901312a5625b84dc91f3172423988f914b92a4e4788a5c95230b14139829a951f02643ed4a8d89ce13b411b854c95170cfc25b89d309ce08dc2a681d50a0a05f426e4a858ef62a1c5424a898a1a14f42af4a8784ca29b2542c7770ef22a0e16281848d1b14fc339433d8c3e1a3419e4a578022295a540c39d0ac929fe4388a7d896e294250fc011143d091e123806b043529ee00c86ca8e531ca42fc4a798036006400886d694ef14fc45a4a75837a15041538a7391ea17e2538c8a10d2e0c0a537c8a10d2e2972536ca5d14d71a5c45088e694d3140c533c07f14cb1bdc23e4a63873e24ba530c9350f1928ce519894894bf164c2004a5d848a0c0a52dc90d0bf1208e152882294b3006c00c86fe94af006c00c87ea8e33006c38c4a1f8036006437248238f0a1de450f8775048a1e4c3bd879104d60c0c34a88c90f1a209c3c4840d10461e1a52ac5c90bf5287e3ba87930ef61df439a87810f22091413583030d2a1a74464868b121a1b8c40f878d104e22543c4878f089205a4237849b092a17244ad847708e217e41d28503125d257e2cd859d10b523ce101895a912b166c440c5ff0b61209e2cd86010b61208e49d82a701be06e44e8481f84d606f4153481b90c613dc3d348178f3e1e6c46048138b1e0f8a155c2430a2224ba0f7c1b90556037c08681ef021d203e2de870b0e2e1c3448688bb11a6280418283030bba050420d8325013a202e31086da900b033407680eb0216025c02f80928fa70f141f047b9912a1e223cec2630e420a2c45086828eff0a0c140836a8eaf099c13486188ea70e241c383e68e37175438d82e88e971ea428b87ac81d70a0c1e280eb024202f2395c58f07c91c8613182a889df098c15344eb89d6161c277471b82460daa38cc0190e111c462d188f2804b0e5c012401d8ed60072382c75f0e091c063b987008dff1cdc37f46e58ede1b9236cc7430db11b5e39f86d68e131d5c40546d38eb61b4a368c7670da11b2e3b186ca8d6b1cec35a44378b9e10da1b8c75306e11a4e3a88692862f014418b4707872e257a1a0c39706810cf61c7830f06790dc63a583708037006c1b8401180220dc200cc01906e1007640f801c8e0b204c00e4701904e007237fc77f00391b96411801c8db31f4c00e46d78f720072369c80f00391b4640d801c8d97205c00e46b58f3a0072349c80500390dae1b5801c862f0c5c00e4319863200721b0c36100390c5618a801c86370c6c00e40098d260022330c6930cc118c6349863080ff1b6403f46a98db21b5a350c7090da11976384865c8d1b1c2435446738e362202309c71b0c2518ce38c86328ccb1a8433246598d4219ca31dc7110c7502de38880b68c871c8434646378dca18da320c6e50d95028638080a08c7f1c0437f44238e56108a0a4c72b0291160e38385828c771c142c144238da6108a1bec6b506f9052632c8148816f190c05b40a18c7e028231bc641014101fe31d807e8c6718cc03f461f8c6e01fa004c61f001123ce16088f2851b0b1c1464999942e287a1aec39306b9189e18a862692e30e6c4b8494d863625324c1c999130522de18d88b692d316844b44025862e009221bc3c3086d025e13d8096920f02ac483493b84d60aa22a1c0651275070602381c081cf011407341bf808e06fa1d5c38d075511f61c98542864b0e4423e4057861a0c92021c04300ad0cf6024833c87530e341d443a7871a0e9a074c04501d10e061ca838094a718142dc495f862e257a033c04b00cd0ede1ca83b681fb013407e40ff809a03fa07dc04d01f5076602781d883af013c0eb41d5809e07520edc04f03b5224e51a889289070e6424143cb86320f2a2a6c39b0a9912161cc848486830c5c1a0454f8736153a0aac39902a929462d0833f09cd293e19f89ee8c7318e403f4a0d88aa2832309c6130011265627b84f910dd1a4635086908d171cac34546f181522652373c4bb03111ab62bf84d28c7b0ebc25246178e5618f225ac009096a187c34986e685fb002430b864c85f70bf404682fa86bb0d742a186ad0e361bc2526c3af094d292e486870a9493103c3c34a478b4a03e415c4a458d860a4206ec0ed01b9247648e85dc92ef1fbc4bb4a4380ca0452520c77503361e2a51fc47b08f224ba51ec53d09e128360648a0c881303cc2408403880616242044a3b8b7a177237ac5a1067e102231cc6f50c710e061c083b69473104c3c44a37831607da51ac413081e215a519c7f508e61fca516c8f51401287e50f8a2c86730c5419c4a31867e1002333c3bb081e199c2d64a2f81de1012146c2b9056e03c414646798b7a19e2516c5750aee0e242828370945714f42fc4427884e10942004a29839a274c3c54a2780ca044a512c38507020d12511c5a1067e12dc273840911f714f447d4a21833e06543d44a1f862a0c5c1a24a1d876212aa50dc0f502252866215870a8e3f1c7c2ef497d80ca25f250bc39b072a15d250ac5250a3e21ba509c4f90b55284625b84e6941f07344e94a0d8cf20a2a505c5bd14131c7c2ee4a0781be10124bbc747012519e633c89770bb9281606f846d0809280e15981fa940316f42fd460f8e32183c00446a58e121a924ffc4f30b5127f60e6806503f5))) (q (ReplayFast.packedGroup 6 0x2bc25d6c90b0e412eae28f8b78974f06f40dd88c0973f0a2c5cf85dc970f09dc13c87ea968f18141d78345069a00dc03380a3014a2c342558425133124ce2fd8933092923de3028a9c8d1b0c7458a41ef970e1f3c34687ff0b7a07bc3cc877b0fd21fe42cd89230b621ed457987270e66176c2ee85f914020dec27e841b11ee12dc3fb851711be0d74457869915f123de5c387cf0d1a1ffc2de81ef0f321dec2cd89230f6a2bcc39985f90a7a29cc19f87f301321fd4274860503721fec277825111ed2bce13188bb0cfe1a245d3830294e713b427381b90a7a29cc27741ef8ef62e1c3e7868d0ffe1d143f487ed0b7a2d1c3da81ef04c61a5434b88c9121a228446982890516177457985da968f1dec5a3892295e70dec01685bd09de1c8450085f902ee02bc20d84fd116907be3da82d3170e1f3c34687ff0e8a1fa43f68303060a057c04e823d04c616f45d585dd13020dec5d6867505120a2c0c580bf03ea07bc342872f140217e40a0841b04462bca5d6c37b0b7a232448684ef140217e40a0822708362bca5d5c2630e3a1c9c464867f09de0a240dc818b03e92ea62e085dc974f0a9c0ef8288974b166c2db4ba38af213425d0c59f11a12e7e05f843907c52e7635682889737144c3574b99887228ea5bfc4f516fd2e5e19689bd07d2062c5cac0bf05210aae12182ab125e16fc2ed4b938a8214fc4974921924217725c8c90d14012e3e019803903f12e3601b803d03f12e2e11c82fe9713144c4c04b4396861b7a5c3cb830ef52e161e0889097070b2c0c24b81815e039a11ac405057608d40ad82fe96ff066c0f34b7d865a0fa2538ca7105212d765ae83f296f7113c51d4b7991b626025b7c27d0b46074415f4b49880e10040ac80b901f51b861c283388d1b2d245b785ff16f1124e34c86e10dfa1cbc18485fd0132058c0b585410a7e171c497868d14c60dec2494b5f8d0e1a14320872f16bd2de63fd824d16f21f3c3bd82d305a21e643da826314e2239a5bcc2cb0ef5291e201840713f6165c0ad8a4696ef03541f14b6d8b8a2db25bac3bb07e52dce0dc81cd0f9e25241534b7187820f825b7cb470b6d2db62e3892e966f2cdc3994b6b897a16625b4c0d307ca00dc0884b6788ba0f8a5b2c32f07c12676197899c94c70e945314b638aee15bc117854e96c309141854b5f87ea2d762bd809896b70a4c26e85870b61232e4658720924b24941844b5982d20324185896505152d5e28d855e91bf098c46f4b55878622425a1c8b907a92d0645d890e8c971fbc5a0852b0a66192c5a18a5696a717342f74b518cfe23925a7c263169b29c41444b4b82a212125a4c5b1168f166c3fc4b458d320c0a5a1c5cf0be12d062f785f50b9a192a59ac27705822692325c7ef08ba2cd22d9c2cf035a16cc4f5829f0bce192a313c52f0bde189c2c684da8b670b3c0d6829f0b1616ca599c2d10b6927c614f89f104f209dc5994b3f896e13b259ec3c516770cb41f24b398b2e0f8a59bc8bb06052cd62328a5696670cdc18a4b318c761c8a597c16306092706126851f13812cb62ce88ee965703243ce425584ae0952594c6050b610d1e18e8346895311b40af84a8964f0ebc1a7472b8e560e144094b2585522c8e2be85f8964309cc16182ba963f169407a891a963b08240c44b1b84fa09fc18a4b1984da09bc3094b17865a137c58ac59307c9249e49385de95432a8429288bf0e4a176a589c5170336176c3618288929f1b0c4a74aa18a4a2a82588c59b09da139c587c23703a92c363028950961716742db40f781ee0f2404d4423823a108a584c413088e2822583c9d30fed2c161328a0c9497292c2fd413d827a0c12581c5c311d504f609e82e29603088c1ae4aff90ba274c43a4afd8d5e12cc30c4afb88aa282a57cc24106052bde2d184bf03a213a257ac70d11a623aa579c4fd125d2bc628a85da95df14fc2fc4aed871a0e442494aeb84f21b62574c9cb0e812b9e411877495cb230c1814ae38a662ada0c6c18d0376079a570c4bb09c1208e411879295bf230c2d64ad795ae13a256ac8470036004400c87009047208c3c2482b88da17ea38cc82b0e31208e4118ad5159613dc27c8adf0f161e3c2c68a590a662ac252cc5cf0b9a1e0c0088a5895bf13dc27c878b0f1e2b7629785ec94f729ec56dc52f0a6a2b6641f801b0022006400e4a7b90de20dc299801b002229ea56acad5104529663c185cd0b9e296256bc1b90316079a346c5650d1a0e9431a4ad5959a1e3c3018a3915a72b242d64ad184ca0b8a567c16906092b3627c8acb8b562b2654c871691c713e412888e2958f0c6418d8598958b184c32d4a8b8b422a2a21dc8310c0620f21dec3bd08360f52211c3bd087611c42114ac38b92051c2fd4141828217ea560c393072217da55fc3110626185a55ec5c908ee17ea346c5650abe0e7c3464abb8b9215042fc43238646184a411c8230ee92ade3d08ab6957314f42744a3d837228f255bc0110036006435a4ab58b92185a411c8230f21143e29f850f0abd2ace42185f50be214ac29985cf143d2ac619484da955f07fc10c4aad8b4621da38cc0110e312a1617885f49047208c5424aab91ba259418240f981f2101a554c90d0bf92a9e1858aa58d2a243454b46118756184435b4aa384a20c0a53cc7bd14f12a860cb84d2953f0adc15d815701fb) (q (ReplayFast.packedGroup 6 0x26225f6c7071651048e0098122963b0f0449444c189822c72249c397073613aa12fc4470b7a177438e890d0131096e12d808504bd0aae239849284a7094c15548fb8b4223ea5c9c3931725298e1c68a62974f011c5d34a3f872228fa402c2c710092cd62c98bec898b0c3426249a5802e2cd2411c1dd104503e62d280f8902f1ce440b48a597c222920c2c2c90309172e00a89a48847172c21141238baa048a600c2c917492f061698bc093bf16944ef4b1d85022c72558c4b715612ffe2988ab092c7103c4b149b98b4a26e25fec52f000d2b6e2968ada943f210c50f40eb819a03aa5c3c275170d1c1e0288706868301441a047fd83de1ff205cc0b902252fee33281e697f3260c5fbc0d103560a7a006c00d0b3a167c2c480d300b20b4c5b480ff829a03fa485c0a700cd241e0328115069a241c088471b8a5e23f21b7c90b09dd0a0e22c845f0035082e0ad842d0905048e0918283002e00341b7871b04160baa5fac27f0dc92fce19689a2925b2f844964bf184f6072417b82b697df12fc18d4bed87c20f8c01d80b906352fae25f81c709d1269600b89a496bb11cc5ae41578576055c15b4be98b7a17da5f3c3c517ca165c14f4be5834a06ac18c4be391a610e42ef4be1809a013c15d4bdf83ea029412e4bdd83ea00d40fd49a584fa26924ebc27d13ad2f6e1e280b907cd2f660e682ba91f70cfc52888fb08012f5e0d781fc97ab0e0c1db4b4382d211245a1498d84ee26325e9c2ef154e07ba5e8c5d104ea0bbc17449eb835627aa5e7c38706712f165e2872c979b10e44994bcb87c60f840678314841708c41054bc980ea1e2a5a1cb430929076e25181da978f1c742ee4bc591a601d25e1c7850f1210343c34bc180ca07f20bcc16b05c205e410f88c0976709f40e882ba9753043c0198112974700dc19c4b9b8f461e9c20687a491af113c2de816911ad2dce13e831696a312142534afd802e00340d940a583ea02940fc4a4b81921e124f1c1b703f1248623981690b7a113c49049b984fe278a15ec4b7035e069c18b84ec856b0af415a49878af617da3f7ca4b0b591fae421852d0a6a287a3a3c8430a6614ac50f47458352261a258c4b115f91c3e076893885fb0bf408f46ed8dda01d235fc44517511a8e1488289018203142be826711fe18642ed844508ae2e6a307c4110fe5131630786a300ad068e453898081bb1fe40d187f1019207bc3fe80dd0f3213dc0cd801f052103763bd806503461fc406481ef0ffa0a1426487f50d7e098413184c50f9e0b1c0e685a305762e3c06e46bf8516228438681ef0ffa273c2d5840f09e61fcc3fd855d867e2572264c41308921afa0d1c19f0345102e163870e83471d142ae874503461dec0f787fd09e61fec3fc84f70f322284386867b117e19d448687ef0e8e01944dc87eb04aa102c3fa83af164e0c7426b850d0aee15cc301853d0ffe16f42fc440b91421c3433a890d119207bc3fe86230b5a1fcc264833f07662c7c4bb87cf0396102a3f5c06511421c3433a890d119207bc3fe874714ae1f3c13187eb019a034c4cd81c716a21fd431187f301e625a25a8c3af164e0f7c52684ad08da180c50087fe94af0b1c078811293731fe44dc8a56950b0b1c44e4a5783de1ff427b879900ca13cc3fd87f90fde1d1c12a8a57075e2c9c474831d0a92247c26b4a5783de1ff43fa8173076613242d649b983de1ff40b681510fea16b420887f3067e168447747eb8e8e1fbc03287e90f9e043406f82a8829b04540a681108fd30b1c0e681fb022a04440a68254898b1fbc3a38263098a1f3c16381cd03f61bc408a4745834607bc3fe87ef0e8e1d143f4828905220984131826704d203143e7860f0ef61a8c3f584f709e61e643fc87fb058e073403285a3057607ec07882548fd70f340f787fd0b561c3430d84d50c97134c1bc80568abb22843868bb28997197430f44c584c2098c3e781cd0b460b1c15b41a38ff212bc0f787fd03461fd40b484b30f32131438b85ad082610443f887f30ef6168419f84ed12361aac0e380ef0fd5131645d8304896715fc27b819b137e16aa0d1c4b30ff60ebc0d144b3898a1fe42bf84af03de1ff43a287e90fda13cc2d5870b0e2e1c4c464890d0cfe18fc25982890316066c265877b0f3215742b280650a7a088c11e825314a2187c0fb87f308f62dca0d1c1a30ffe1fe43f786030c962a144dc8a56950b068c3ff8603050a14cc2318a848c97068c3ff845b0b9e180c14282f10be113161ce81a30ffe1fe42bf81ef0ffa0a1426284f709e6131c3cc87fb0512228438685ad09921fd430182f116a21fcc207864a96a31fbc2d0833f164a0d144d9834d14ae01940318385110513260f787fd08221fcc4be877a898b15fc0f787fd0b562d4438b41a38af207bc3fe8ba30bb6131426481a2974715fc39387230cfe240c14484c70b55068e2bf8bb30e2e1c3433f861b11a60a242658ba28327064c0d187570c262efe060828a896715fc259828b0182031430c4bbd85122eee2bf84d4964b151425e8a508817168427584ed0a7a164c592840b0bf92ee62a284bd09d12c1e0f787fd09f22c1c0e687988c97192c3f84b0783de1ff42798b06976f0ebc2ba4bb5896e274c5878a5097472e8c2ed4bb383de16ac3fe4bb1867e2c7a5d7c5470bf127362de89cc95e308f40fd45bf8b7e) (ReplayFast.packedGroup 6 0x1b92611c4ed09d612f46114ca98cfe186c5de4ca7954632964b28984954b2a945674ca38f96214c64bc3bb192d247606485bd141a160448e4ca18b46074c17b82be993f1a545674bfb848a065464f46c583722fec3624c9f82d203243384c9d834a06ac3724c9b8582073413984bf034a06625b5c5cd16d531f625f8c7c869300d401e8348925b005c4964c99819e035c5634b6981ea2c7c5b48316992f03245a14179816205e2646c01100363232601c98901ee274c1e3804f03a22b6c18c833118052cfe16381cd17ba2cfc5b982ba992b0b1c0e682b499272fd437281d1056d32460308114991f03bc0884c8d80321bfa645c2430605322619883c90631321e008801900361b2a642c3290035320e12a889c99030b1c3b782bb056a31d45fa4c7f93ae0adc3728597171e0cbc1f24c7d83a213b2029c1c500a531ee042817282f3058c0bc4c7980c2024a63bc085076d2f7602c82c7039a0ad415d8bdd171e1bc40854c7580b22ea408886f1007207ca639c2c9161531c65e7857298df14f42fe4b0189fa2c02636c30502520b8a635c8d31475138629684e097bb16540e684ed17ba2dca634c1b703ed319e2328c5c98cb12dc19688fd0d8e14b429a8c5e98c7072404949758666137a3c1c78312e931861e4859896e709fc5b94c5f8022006400d86d298bb0064008801b0e09316e00881b28707274c027833f096e0f1c1e483190e320cc4558838309be00d41a44333866e0ccc62cc37118af006400d831498ab006400d80110da1311e19684b717fa23f442e8adb0782311a629c461170924b60e8892c98a3118c22d8a1e989f0cbc1f44bf584fa2fd2625c4b711fa1fac1e18c4788ba224261bc04d00a2101a612c04d009e0ad2608c5930a1a1372043c087186d0a0e0438282948f021c52347e9810e1fa2313c0870c4d095604382548023021c0084019810e0062402c0871009006e043801a8de3021c378428d810e0a32452c087114927ee04389fa916f021c45b48e9810e23a2388c0870e21024e043809297a7135c18e83e896bf22bc3918074942311742328a1e93b3029c05681fa92871b0c4c048c1885e166233cc67905110abe3c1833f12360abc27648bf875e0d12423c87710be274c4384375892a0dd424c484384f60aea3c1c4bf0b260cfc04d88ef01f201342128b34810f021c3c1483b8b360b4c2db483788e62d7a043c943010d16d630085b49067169413d89d8905f032446e4803835623423ebc5ab0f7b1c5c3d0c8bb1109021e04387a08e9f13cc2d5451982ee2302287c51f11510e6e28e839988ae177a1cbc5d705e50e2e6088290811f2b942d74087811e210c566808681230ee41fa408f811e024441b408f811e1ef41cb8847010e200c3a7838b09ea066c28b88bf0d4630941444397811e1ef428c80870c0220cc41d8a11106e13d4287408f811e20ea1b4c1a9036202ee1e28318811f023c04382510a3207741cb83990176211c30085e905de20cc0b48bd3105e2cb4573835f85a22e9205dca11106e021c27a87d7072e0e6c2de8aa1095e139a047c08704a2023c423883b1422312a047c08f0123284441d408f8fae0774623836906be021c2a885370122023c162827315220a7401c81b502fe05f415b82ff0ba20bac05d85f2989b0eec2398b4293ef145c4e648d181a20a8a3ebc59b1075146662687d70b3e23443c1450f810e0944181869b0c7e1a6433186970c36228434a890d10061d3c1c5819b13ee143c14482910afe252413382690046134c23880090a321aca626c1dd054a311e623883a989730d441b4c4992ca27b241fc2d31615021e3c1808712861e821cac9030b550d9e13982c3053d021e0438367107e0e541cd85730122077412c4c4381da0aea61ec1950521297e13982c30539276e2d289da93cb09144f24a1791762b3a4eec2ef053913c652f84f08ccb303c2d54493889e282a1b3ca171086310c1b3883709ee065c12285ab10761c5c249866513b90d9e621850d06ce2b6c61d8846942f310c286883f06ce0da461e883714f6285c6044c3b848a273250bc1dd0122021c12c82451876285a61ecc43107e130c1b4835f0a7617fc0ee8091010e30f2623c39701220e6c2cd84e7092612fc0ea4c4398861e824a1c06512853116125892e9887250c0328782919b09ac4664a11872e0e6c2cd8a10988319cc11f824b0c6930fe1968344987b096450b4c3b8c0a20cc493c169089e249a4d5c4bb135530e60dc88cc986f055c5f88092986b0c0c46a807498670b3c4c64c318f5a265443d4c2f8f8a1e5427b87ca985b16ac43b4c2b92ca22f245fc67b115e22fc39189c4922b16f448a8aa29853168c0e88b6f02060ada613c7a3109a13dc4294c258e4615fc37584d2940b23244868721140a17ea611c22f0a9926fe2d58263137d30860d185aa983f21c443d851710fd30763e482510f29306e2de8098951f2a3c3ee4c198606259446f4c178bde0e242f845918b220a8260ac8a111a623fc145446986ca11a2609c45d08ca2a6a608c0c50ead303e4538074981b06743ab4aeb84ee2baa605c52909b92e4629585ee945f0f24517423197221a520ccc157056e062411882fe831f06640c78618981314c42948ad4980f06e455c4c0585a6294a601c59309b52c5647e832d162920160098804934b00544d249898b4a)))) (q (q (ReplayFast.packedGroup 6 0x21cc41a8761102a27820adcb8302b5251e18286950d2e24344508949051120461d9834c892b0ad44218c7a855f11cc2068c96838703d4523415b855e21943d3886902b609cc161849501aa0a7c38d886b102216ac40d81a903620cb40e1870490231d7440888310e2e1c3445d88d319711c6e3d38a5d0d32240c38d87a6892b125448ec89315a5182657d886a82b70abc43487a710ca1f0c4a3886b02b6212c3048a130b56219c40d84b7137a0cb447e8bff03161434294898118ba1c9c1e1867f172a0f920adc5a30ebe247451a80f7067e262407a89fb0806056c0a88b6f0632016c086803b0695251e15788690f861e9c43289470c121c6e2d5881b09f212dc38d8866928f0abc43487a710ca212c4a385ad0b5628d440d84f91805251e3e186098f4e1d7440888311a01125616182730b4603d46778a4717660f2e06582e981a20c5a157c2af10ee1ebc174827305861d1442f83cb01aa0a7467a86090e8a217c161827301aa0a7467a887f08e605a42278245060e1a5434b869d121a234c3718be90bbe125c29e850d0a3e0e742b7887a87971d1442f847310a605a4224840d092a1b744868a970ffa0f2c60d887e8e8b0b0c13980f519de2ecc65543cb858609cc2d18cb705de174414d8017001e12fc0bf87450b320bac21983ca85d30abc43b87af128e0ba24f0c65516f5251e4a38bb110bd251e2398cc70f9523e623987cb12920a2462589468cab2efc39342e9855e0ba43d74383832a195452e42e999ba214a157c2af017e0ba43d583830586032c06880d50e8a1e8c3d28b9b18990e0e17482af017e1e541c187b102d2113c60a89e887070ba43ca87ab0b460abc05f83830f46034c06686b502d209f425f8aab0f320c144828adf078210443d2438399be0ba615783830586032c06880d505d223e43a28cad19fd23e6584884e85d30b0c1748cbf0cee213c47c87458b4603d45238bb3062d0ba616182ef197e19dc384884f0e8a0ba4613889313c90e0e1578ce7195a19dc31185ad0b5613e41c189e10f8e2ec43e049e182d2278467580cd01a6169407a891b07820c5c202846d15ee245c63749e190f2278468143839126213c07a838299cf339c6568cff19fa341631185ab09ee13e4623885899fb188c42d4ccd999a213a673c2af017e169407a8ce701a6033448d83c119b60c5c202846d19fa2b3c34a8697121a22842fd89490b920a2c3da4cfd920a12fc25d886d142f285c27b8cfb8e2e16aa673ccad0cee341442748f191e22b3a157c2af19f60abc3d58cad0cee2ec43d141798e2e19fc0bc42af855e32fc6738273058633bc67e867711f2319631185ab18ca216a47cc7f111f22122673ccbf055e339c31187f3150e1f02632c4f718c9339e65f867707d603d467385ab09f22ec41c1c5a5184e214404d833f164a31f41c14d058b5613e468340b58c8e02d20bcc8dd02f22612157c27b055e0b0c4ee8cef197e33f60b4862319d733ac67e4cff912616b2157ccbf055e1f1c33b87bf1762188c3e042af84f6132431185ab0b5a339c1578d0519fd340e3938b7a855f13dc68185a309f209ec67782af1a0f300c6134ce999d21c5a4f0c67f11761d9440c883915f10ba619f89e105d1341667785a3055e03d442a8c27153216f43998a229a07224c632cc6510b1339e42d85ad0826339c42742e981ea09ec4c486f502aa082e10582e89a031c5c5dfc8bb0cfe2be657c818f831e09a45df4af995f22e041824cf18b4a03d45238cef19e2044211ac5a501ea0f0466d8235057117562ea8598830f174413d85a501ea0f044218be1158e061c4824cff99fa05a46754cfd96f6218267dcce30f4933e646d8b7a99ef0bbc14d4cf582d22a9a679c413198933c602d8b7299df169407a8ced8222043c05188a499d71c9c674c8bb16c10de61bc84c499cf03d42d2891b0782339620283e307ca10941a1848302a20432671c169118a188a04fc09f093133860af810c994710346514cdf89921e5266ecbfb0f95330e3858717121a22ec2fd848f891e0c12347ccc310bd18ee31d868e99b7165c5b989de99b332941824c7b829e31ec17f4cd785f2265a66ac1a503561c22669c1a503561b4a668c2c705de297c4c680cb01a21b4a0bcc02d04ca172438587170d1622ec171830502f20c0a584cb0910f1286650c85ac999f2b7c1814c63984a318c15a4ccd89921f1a0ebc1d71641332e22a8a3a9993122c182491d88aa2472663c24506061a5434b890d11422524473430f861e0c44406847307e5331665685ac99871f0426488488c230e3c38a86e30e2e22ec1bac30906ea1264127861098f3012c63c4cc184a213e41554cbf8e2e32be45d8cae997b168c0e68b2101da09cc1618157056e2f8452f829f05de06940d582ff063632ee11c84e8997316f42ed85dd15f20dec35f85bf16c21acc0b081650c4131ae22a8c6a996f0b0c1398be105de174452f80cb01a22b1a65ac717117632d24b1c473085624344b18a9701be210c3da4cb5858e073403281fb187b08f41814b8182c2059430f418f831e0e2a073c0c9187902d65c080e7016a273a659c47316e90cf61c7833c99632434215830f16ba20321c5c38b051132be122890e995b230c567420f930a0b8410783029767168c5d9416382c61252584c5bd16112a9e17787fd048a2a9a655c0cb01a2) (q (ReplayFast.packedGroup 6 0x1f9a473c0270782056c473879702d20c1434a88c90e42037c04d87aa91cf056c27887e50e821f443ea8bbf0e2e16ac3f084f719ba1f7a41bc4b70b36328c546852d1529055641b8720804f05540ad80270f2e1e8c0b48cfd0f2a0b445d287aa874b11240b489330af62d0a1cfcb9316da17e20efc5fd0bf6171c5c9402782aa05a45fd802703be33e442a41df82d2112467e88db1a15009e013846d08e60e7c424859d03be2b3c34a88c90e42037c37a884e873f009c239846d02d233f41cf895f12461f1c3e08c1d0612281c34a439f82d233f401385ff073e17fc5ac439f88e62a743e04027804e2b3c34a8697121a22844a4884f0b36239c0efc9230f7d009e0ef8d11004e1f241af8874804f077c224816904a20c2434a86970d321a74464890d1172198c37189490bfa17ec489849705520a9c1c9853f0aae15ec2e485c7074a0e7c06f81b903de2494168827505de277414d80bf03160f640f4830d004e1acc3188042924b24943e04d138d2a2972688c1df0aa217fc5918b5985a216e20efc16904c62d644a381df06dd2fee0aa815b17f61f62687c15302492fee0ad8bfb0f660b44686cba50fc1342e43c8cff8b36248c3e648f58b92262c47a85fa98ef2bcc3998a0096471f1c44a87c8924b27443e3432389ea065c28d818d064613620eac983069a0d2c007832b18ee0752488c9cb0eb123162ff862682ab05a40aa87a3118a1eba36ec22104462c8c15343758196034435a415582d20dd441088531a1a21c40aa8473081a09064898241124905561ba816919fe3424429844911b621fc42f8a5d0d2a05542368d0a82ab243446485fb129221dc2dd85c905521ff406f82ef02a909061288241089205a448889330dba1b7c2bd85c50b8e243445c85fd07a60c7c1ae4d0d86ea214c52e869d0dc6244c0ad837510a611240b488db10fe217c66e887680ab01540504d0b940e21da684c8530f9633f60648c2b98560c121bac37519fa340e46b885499fb05a467e437582b605a467983751a06309c683cce90b550dd6414880902d2224c424847306e9340e66e884e99ff056c0b487e50fb233f6674867699eb1d1c3064cf184960c22675c983007a0d2a673c1a903621b92503c90d1192339a130c2610b2e281c1544ce7867e1bd4105c0df041533860d481b10da128f62778a3d0bf9337e11382a689e3098c536420b8b420ab415481b90afa25242fc846d0a7a13c20aac6f5013605542cb820a99bb0cfc2d084b71516328c44f4c6788ba319a666c16b054d32e61688cba968717245a181ef017e32ea462c8c50ced238e06488bc91b7236c51d437591c616b43f787170e2a17142e388bb0dc60dd263dc0c701862e9c63d4ae9808a011c15646118f5e1e943d88473197105ae0de8ae902d618424e5c045106e272a65dc27513b932e62de87ee996f05ac5744ca389da139c0be8b0e89ab062c26a4c9784ea241204fc09d013d325632e81be98ff0a9c15480e3174d31ee58c82a695d31fbc4a485fd0b8a2ba45e6c39314cd18be0d881a90d690d1e3178042851f037c67041c3873a0d1a0adc15b051e070c2cf889a95bf09cc16380651272275a0e1c15b00ca0a3c139815b058e24e44eb81c30b4607344fd815719061c4420581a503560c5a4ebc0d502220a7c5fb804d034a2f9418a83e48387056c14781c30b4a0d04163827317ee0ba2489c47312250ba616389390696260c163854300a60cc402783148387056c163828f127227ec0e1834105d221941a082c71272216c2398a3510ee2dbc427887513ae27fa51ac411081a214a174cadf04e60b1c24a8983035607f20e1c2c701ea33c40e1899f05d1275e38a86e312250b960e289d7097606660cc82e5031124e606580ed02211256163825504ae03c44528a56851f056c0c2815b058e0a3c3af88691272168c0e68a35196a16ac24a80ed01e2258c641886709e6218a5b4c19f0521125624a8112946b07342d1875f058e016402f8a3501da03c438280931946275a51ac5a317660aec13f870492730a3c432468f9272034c18b428f82b628d416385a313f631ec0e6868f0f96320442f80ed08e605a45b4806518fe102c0fd818b047a1bc418381150d2a1a5c05f890d114225241474963839a168c15e840a8d1f056c16385a313f631ec347896308e6104464a8169192e165c13f827d04f61b5c3da8b650b922f3264bc1cd0b460b1c15d8157056e03b464b805900be1b5c0498ca3897e32ea64bc2c70b46073415d80ed02ae104464187c9081607ec15e823d0f8a0c1c46189fe992b104464a4963839a168c16387c102d2019420581fb031608f466c86710fe602fc13d808701520452347c15b058e168c4fd8c7b039a224c3478473192a1efc4b186dd12253256239815b058e168c0e685ad0e1610ac48680990afa15ec4e783f5017e037c24a810e98f707342d182c701ea070c4dc8c95133e31d418b4a3590ee338c51a85a510b5317646285aa980701945f4c32d06952e6e12a81fa972b012c0884b6f90da0d2c02983310da128d651a8877195a33f25b4cca310a528d60ad82c701ea01944cf8a35199a21da584c039036d2b7e03282c700a60d341a5833113362c6c076811301562292523c7c50992213251ac0f5078224e45b449fb809a013c044808b184a210c17f49e988aa2efc3938a3a93cb) (ReplayFast.packedGroup 6 0x6e446488a10e4227b445e80df015e062c0168177017e043430981f70c8a02a4074813b02e5080e1008cc510a5080601b849b004e1c6c1778cf3108220843b687fd02d217241358aa5159e1a5434d88c90d162434211893b05c6256c55e811b0402080c10280e90c8a191c33986130c7201c41d080010496028238dc2cd19e6194a24dc49b19e61f2a24dc0370992126a0b1c47702c51b7e166898d12d61c2466a88d08d6f06ac1514653931a32ac151829d04f23272319c2cd035a0a6a24dc1691a1111d61c983910bf90eae47188af0d322b3a08cc70b0e2e232445d867f09de0c0c4f681b9047a28da01bc02702b600dc1698d0c806f056c3ec80270fca11d43d987a7082605a422487cf0b9224cc23987db08ee00dc3ef8119060e1a74371849b073a25f43f0411989c61c6c2248169059a104c3ea87d10e8208f411f824d049618cc35b881b15d61b6414f8175017e046432986570d821b7c4b9849b063e0eaa40dc2cd00b207f2271c2cd019603bc0328110806f1e9c16681690f9e172449984730fb611b40d68037060e1a5434c869d121a240c37185f90b52126c2ab87e30a5e227c4d68595097628bc5fb86d8806f08f412687e30a5e227c4d684e303fa12ec51780370db111d60ad84748f4f0b341778275131a27745fb80cb0db11c6e0d281ab0db111d626487e4804f009c40d84750f861c6c3d3886a923b09444fb47a781aa1e9c1228c35139a218c2868b148e37009c23a87c3123a009c43288690e36206a491ca5d18d61a5a40dc027103611d43e1891d85a2244e5d2886488eb009c3d3815b08e9206e013815b0fba21a440d884b10d6244c4498afa922721ac3d3886514ba1a544868a0108da281a40dc02702b61e9c43488651226206c565491390d21e9c66e891c8c2334042d6447589e21f72234c61b09b105ae2c988c9121a13bc2fe8069837214f44c8402780d2009c2344069804e05ac03488d71a1501a60ad80271226098c5358ace80ab20942de8abe804f056c02a8797004e05ac03487a508ea1e545a18aa503dd11d623987970e721e6c3cf8169159e0dbc34a86970d3a232448688a10dc61c8404c85fd01c603942e285c7044e27b445e8177005a186440b86af089a0e8424b4069946218443ca405588ea05ac013815b154e01540f78aa50f82257c491405596861f043d9873d0f6e1eec2398acf0d2a1a6c34e8169119224343718949013217f459182a7055217142e3854104a206ec07180e514c6125c2268b930d5e186403480549687035465c4aa789e22a9a599c2e71a1e0baa553c47502b62a9a596c3e9017e19c2553c7db08e6331a23ac16b004e11d4518c59d078230dc06a82d11666264c1f285e90546246414e803d04ee0c5223ac0270782056c23a87b3159e1a544e5c8c9121a082c3e348f19192344a23ac15b004e05ac27884748c2316741e08169060a1a5434b88c911421c8445e80df017e33942034261897e098223ac7e1198e11b419f8b2c84c30a04482416b82b609840b5861108ea21fc42f882b91e2306a23ac82b08ea248646b886088eb11cc20886230fde1c2c481857d0b7a2324215890d19620a9c4e5884508ea06f45088cc1196d20ae3f387db111e24820b5c261105605ac3cf879b0e721ebc3d281691423104423986230fde1c2c38a857d0b8a171c464842b121a1b8c15384750bfa1264473c22711f105ae415826102d6009c473885f0f962a943fe8169154e0354239876d104221042e88a5d0d2a1a7446486e31462243421c8a11013217f44a4849709f6171c15482a701ca06f447c4a3187c617c42f983c319e923e6531847d06ba1be41d0862091cf056c415826102d6009c47380d5195a3192473c73d0f6e1eec3e387c11a0a11cc208870b12061fbc464842b121a33042be857b0b8a171c23a8ccd07e520ae130815b0f2e056c3ed87e5197e188a234c8d70f610986130802702d611a2245c8d710fd11a61e088d70f9a21e406a85a107c60f94234838515aa1094518420b81360cfc10543958e4613dc1ca4261804e05ac1308795078203541f1845d08ca2adc1f287ab0b422dac13c8277065e1ad2130c02702d6056c24583c10fca1f2c06a83e3142221dc2d084bd16d6325c3fe85c9159e1a54464890d10560982245c15b004e0f040b5848b159216ac27b8c2f10da03542d0809b067e0f8c07988ef08ba120a245c3c1091633743e3448b81aa2cea0b5c15b0916239c0b586118f5e1e94208861082d7244c0b5887f10be11cc63b416b91f220943b8884510c211cc20886230fde055438589030af617142e380e5119210ac4868cc109de05ac1f948f998ee2bcc50587270b5a122451d48e78916056c47387970f5e1e9423984110c461fbc385857b119210ac48684ef07e617f40dc833b0a7a13ac3d548e78916009c0ad88e7050a05a4579830506de1c5c3998697114227b40f185ab10be23e443b48e78fca1d043e887d50fb63404311448b82b6009c1e088e709161e5c3d885bd0f56168461b833f01361aac53980ef17dd282e2de8717198622ec5058cc90fdd122e1e089131686122c43f8a1710e52d6627b85aa891716f463b8af3072211c423b87170e4e1ccc4c08a3b0bf213f4244844b091616b41b788210eda21c40de835d04a630625a1cb3b124b05a405f8c2a92271d043e887d513c2))) (q (q (ReplayFast.packedGroup 6 0x10ac6598cdd0f0d0f3e00687890f221ef433b43ab8c621aea12fc5f904be17ea1d0c5bf18890da622a88da85fb22f401f89ec85eb067c4c241ed83da00343c241ed801a07b43c442af915e1a64442425f88ee2e4a10aca950f1907b60f6800d14960abc1d583830f0e1de4639877483ef168c0e6890083db00343c8800d0f120034264878483b728e43c24193965e3104181415b965e16fc6228302807f00b439080af007d02ae19689bd06d20f92036c0d3129900fe181830509de02741108518801b009c006803f10d601b405587c3059a1d7c06a8be707ca0194196811510c604660af852516f102ae036800d007e21ac0ad87dd004e046443280ab0cea1a5438e89ed060608544c040ab84c616f4464890d0e42280406f816310ae0fc41f786170b5a12bc38b870d015619fc4698589173d058e1e0809a80db003401f815b0fba009c036811990d20b4c48940ab919224342778c070bf102462de820080db21ac42586091126019403687c3059a115446d8a3b02be1c9c08a88bb019603441818705047a128a036c06d121a28042368a0710c901b633a871d117a0f3c51d403f82b600343ee8027007e1f0c04887f504d6058c16680d500ca0454088815f01be24aa01fc16302b6009c036803e80e70c0c1828c8b013a05840c9403f804e01940b1800d10d2056c3ee81190156218c3a7886710ca00fc43182850eba20c40ee819f13da19d445788c90d3213bc1818305037208f4110824b02c207dc30f81b70cba05d40df403f80ca1d7c069832f133a0fa41a7858908ca319c1d98bb900e6072c01f809303da0532055c065065a0d3c43289bd000e2ff40d781a717aa14b438280ab18ce03345ed810c82c7056c013816305a625840128ba505a6076a0b1c00d02b61f74013886905ea1f0c16680910fea09ac032825f02c6260c17e88930b5a1c2c38b88c91176262c18181b915e10bf619f886482c7019413582cd035a150c0b181fc81230b3404842f5801a21a40ad87dd04c6212c0648b2b139e0a2c06f88930cea232427781b912d22192151c27901960a7a12fc1ab00b207f40fc8163847a30e209dc4b909c102461778275131a25ac5fb8704806f2d7c472402987862d9a006c037004e00a400680d5059a024409d883b0682241c0104091859a035404884e3093602b2048c3c107ca0a8c14e8919131a06ac2c58c37062900360138091004200dc0488027107600a41698b0b0682182c2db800d00ca0d345f4856d131d024601480910277122c66284111241024601480910f9a1f2c2de8a0b05ea16b2048c15b0052009c04883eb00ca235c41287710275024646b87e6805300dc013815b00da00a401b80d5004e0b3465d816302b60244032893f022a037c0af83050d2a232448682a9127628ca0b1c0d507820f9427180ad0b1609dc61b899d062902b6166806513ad024616680d50fca1e9c3e781690b9202b43ed888f151e11cc398893300ca24fc320843901be02441f140ad859a0f04032893f133a03bc57589d68053056c01b80290f6605a405683050f821a541e089ca815b1f2c39e87b70f762842014c037004e056c014806d85a620ec4b0802505a601944f7834d064e02b2014c02905fa058c42088210eda217c2398169154a2b3c1b786950d2e2324486865711421c8404c85fd01c603942e285c7044e251c45e8177018a184c30c86350c9a1abc08f844d00da04d20b1c2fd02c600a401384110eb2203412f40c191420fac1e689ed117a05dc06080c50c261b3c20a42fd806e0f040148169159e0dbc34a80471192243417e820b10310bf61f5802704bf019409d41638052098c01b8163198a2444420882110be11cc0aa80e502d22b3c1b786950d3a243437180990bfa10fc24c85c511cd058e1f583c1198a20843b6816906de027e567869511921c8434e86e30d2e22844f688bd02ee00b405f80c10c260f8c322843902c603a2014c037004e056c3f28029111e027a014ccc500ca00a20c9c6350c3e064c1c54029959e1a5434b8699121a228448185ab074202fc145802909122522014cacf0d2e2284145826904ce05a455582910d3a1b8c32b87d10e82097c2388477027204cc01482fc87430f041f283e3065a304c4448b250fc1097e24b839d069a02d619f87e0813f16b438b88bb165e1c54371870b121a10ac3ed84730faa1d0454785fd060615ec111809f07ea18e405a403784be00dc68142f5881a17742448491122e280212fc027091e0b4c1d080370042019430586470e36097c17a85670f810bd62ce889b05e91c6e032802105a61f342b3c89b0b161c1c5fb834d1306159c0d689ac893709d417943a1806e123c01386470936097c41f83a08c8f00dc24783ab004e0b4c0ad87e704be2c2c3ed43a185a61f0461983a112d61b4a24dc2d30f9a30cc1d0896b0e01123e01b8cf30915103638e8727121a22ec2478a008403098c5064037806e080401382d3076f2e9442741db80ca27bc1a6837f015b0edc04280ad03b6276201bc201004e0b4c01b840d174a2c2c42d4037806e009c10082d302d233f45d2883f0f8e0e94239885a874303444f5420380b20442100c037004e0804429820311260e8436f82ef0fe217245678695121a17ec2368a07109d0e8601382010406019451a803710121d543df813b82d22b3c1b786950d2e) (ReplayFast.packedGroup 6 0xb44529454f8a9e21f43d886310f261b24128859b15461a5434b869b1192228431f875710e62e9425b82cb0fce27b4277818b0372078c54a8a8909d11d5e551869711421cc60cd871b81920a42364c54f19fe18c22a7c6310d92207441e87690f5a1e3c1af854e8e0f0b8437ec17b037d1b3e63b87d48d9318c430b87750d92090e2de80c908aa283447588db182a160413382690e4e1c8c0b281610d2e19fc360830305220f641218031102d1b262cd85a70f2a0b4414d46bd8b361af2362c2510b7a166c18186950d2e1a6448688d30cc617e44c0853d0a1a145c2a9878b0d7b12dc56b8a948d770c741ec464d8f421cca323c0310ead191604887968c6321e449187aa8c5f04fc01f461784a2182e28f89cc8c132354475454f93d21f220f5c1c903d6153a2dbc8070671153e2ba85770a56153a2d9c1ad084516a623185ec8b2301943f4458b839a168c3b78b8f17ea0aec0ab8101190515b6032895d022203d41a045679566118c22d8a1f0e8e2d4a28cc15f11d20c1c0e58af0817301940fe81f904aa053406880b884bb019419f8a4f069a260c67583b1171a07f40e5825c89c30d044ae44238c06108a26ac065075e25743018b27068208ac0d58bcf06720d945b1422b80ca07e40fe822b0963095447480f3022512be44d80650b161c1c5fc449b980a06b42db8bc10e0e01942a1822b069a0ec412e4497849a2d5a24ac065039a07ec2d184e915ee165418d82b7171e08b423b448f8ede3204245c113039223a21e9c8e90225070e0078471079609cc3b2883910320d0442d8065081e24e44ae8b6f111621d42d4870d0e2622e430d863f049a0f4c28d81c30ac911c6139848b0b4607344fd82b70576055c076847109d208e40498c01193a0292245c18510ed066624585a313f606645d285a304e611dc14f81d31886339a0cccba50196339c0cc448b950621da244c5d1192e2ccc21982ea88ef23a4087811501e231e214dc5b70f5d066606580d10b4609cc14d8ba51956324c0e884bf03310dd6139837488e3163425f8bf7158d0dd607a8cef17660dd21e9c3bb12fe0f4c05f80c70186114c221829f09621352237cba510f10f3e17783a512d60f3a1e5c2730b4a03d4677844d133e0f2a234c6030b7617243fe82ef156617bc22d8746889b09cc2d280f519de277c4fd899f01a2032c18c444982ca33c221fc0d106311056139876f10f601941d78939069a32741a081fd0b4a125207ec47910bd02162d18273039a055c15d82b713f6180c14e80fd19760bfc04283af0829108e29788b7113d10564fd82b702ae095404982390ae90a762d2827302ae26e412a829d03e90f5622085dc81731d0c0e581c711d202e436c43cf835a18ba155c5a313cd0856019803b164d07be1d88092801f003c0f6c00d0f1107560d488d8801f0f340f6800d0eee00340078cf30f21003e1ea82cf11ae07540c5800d079a1e4c3ba800f05de065c41182150f15003e00683d5058a1de400781ef159e2a9434a8787119224ec4c580df037227443c6400f801a0f54167877511ae1e4c16281d503160f3413a82a1079e1e3c20a8bc30556003a20ac0bf089200343ba88d70f260f342388c4d001e1e1a1e7c8c5079d0f56006846f11ae07540c5800d074a1e4a1e7c1970f150e9613a8cf683ab0f340ea88d7001a1e4a1a4c5bd0aea15dc29e850d069217e21c0c53d123d0d262a385d8863f202c192425f8356069400e4241867e1f6a0eac00d03da1ddc3c481d50f1e097c2ff831f04821dd416788cf074a16742398786848317fc120831f953a2f0a120c5ff0f12090417781ef154a1052120c5ff0f121df4462878b02d22a743c384730481097e0068791001a097a14ec1a503561bfa12fccf30f1107560068789089207b41e7800d0eee0a745e1859d11360aac12f8a83001f16742a8878d067e2d242c98b1109da2a3400781d506ca113212fc78b0b3a226c3ba87890e6a1df41a4831d063e0e04177888503de1a5434b851b0b922434211896f04bd0e062ce889b0aa21e3419f834b068a029c5ea838100ce00d42c843498b3a226c3ba878b09ea221434b851b08d10aae58582c519ba1e3214ec1ed079e00343c48777053a1dd416783a508e60d2214ec29d03da0f3c00687890eee11c43c584f515061e043be8735017e094415587870b3a1e3421f8b490b260ee427686c507a90aae1dd82ab0d820f52238c1dd001a1e240f687770bae11c423b82ef15ce08562f5821488ef077405f855115221e3441b84b70676137c18e83db0d7a2a2c2158cb30f0d11c6006829707e32e943c6429d83da0f3c00687890eee0fc414e8775059e32ec237c1ef154a0d265858786853b1e2c39a877d053a0bbc44281ef0d2a1a5c34e81690846146c2e4890d12de1b8c237825f848e097a14ec78b09ea09440ee829d0f1a0d24150859504ee10fc58843498f16146c1a4444d8672019c053834486930d2414ec273058a0a721a4c78b09ea09440ee878d0b3610fc65184af097e134c0da86eb06921bf4540443f8e6a1df43c0833b067e1e1c65986c905550fc60f683cf001a1ddc1f885b30ee90fc60f683cf001a1e243bb85d703ba0fc417781ef15ce2a942f48415953a1e1a1f8c3f10542165413c827713aa1bfa1f8c25103ba15440d881a90dfe09e414e82c50f1a20dc19d83030d2a)) (q (ReplayFast.packedGroup 6 0x212e3e087c70deb03d437a47dd858e0f2c0e18859039a150a1d0c55101ce02341d0824d06061a5434c890d120616ac4ac812509f213cc3d285c90f561f743d443a18aa2023408487fd0f5e09441818697114220bc073800f090e04243e582c30332010c43840e78212212c0738488864708fc1d0424984920c8a172c1a705c90ba603282e890d7168c43548998b462cfa043c27b010d21a62d1886889c70b2c585439f88ea0e7a186c30d09c507ae0e681ea892b0b1c24a4893872623e2172c27d05c90ba656f82e88ebb180c3ae47318c061cc22c5c2c70b150f2e16183ca911f168c64d488b801631d2444c5a3192521ae0058bdc810f2f8404345678c06159a329c2cd0ca521a613e892c867b05bc50e404980920cf2433c0631021218e1668bf690af09f4614480b809a2cd20edc48703b5126e2308c66874b09ec65042b38b4631f20fbc52f181102361d282430212003c04680e703ee13cc24d80c9056518c616389fd11190ace163827b079a09344428ccf0d2e202c4e488a105f20bdc5f08291012623a40c5805f17be0acc089449b8f7a0b1c13d800f079a25642d6880b13920be417b8be1012623a402f811301ea33443e040e782121e44279849b107d02360848489011a13e427987ab0f52039c3ca80c9049a221466786950d2e103c48688a10f4a0a2c07a857d1445039e16183ce811b1ebc12883030d2e228407387cb05de0232244c79109f21dd21d2c24310960e9408487d703ef0b1c244865303ed122617781f78f960324442824d0d2e2284148828b033e07dc4e143a58486215c084824d0c620c0c34c89030b56023652f80d1011a0bdc161896b074a09ec3b78cab1132060c556848890af0bbc318c109049a0c0c34c89030b561ebc31887ca909704243eb879085cf1d0c00785ab12b222243f088630fb504962d589590fe62c1c3fc408d84f617441778bd10586297c173896b184a0e94068817f06d6049404688988c8b118c322464788a601c409b44e38716191c145424389c621f4121884b0f9a1e4c084887f108a20943b8800f10f2215c3f3862f12b2219c430462f8e161c5c46488bb0cfe1c8418288bd0c5e27b2433c7730e9e21cc431c06513a60cfc1a681cb081207ba42bc10910fe21e43c98cb50b5625642798861141e21ca425c24309c621f43c982cd021221fc3b9800f1096103c430806510f20cfc1a684090762024c4a081cb09d5212e084887f107f1ef42d644e39996182c27187c9103a20f43b485bd0e3a1c9c48688bb0cfe17e41818305044602740a0861f141a30341c544e38c16138c3c7480f8b7a1c2c48685f90e1a234c38b88bb001e121c41f83030446203a271c5bd09c623aa41fca3b088211442de840f0b5a1c2c38b890d117628042fc830308f6088c1d044e384860b34084860b10f61c9c39188bb120616b4207885d09c6019412f8831987a07f2411c8410eda20842de871d0e4e24342dc85f903ef21c443b853d03ed0e760af839d0955206e38e8727121a22ec2fc85590605182e126860a88e30b34238480b881e0f3413d89c909360b1c41982b7039a216a24dc78d14522922121c1090936090c3d88771104a211443f887d09f2185e68085aa8487126c121883d103a1eb43b489e88487185c12147dd81ea288a304c8210eda21044f4449b8212126c43f87b1159a21f224dc49b10ea1eb430484b70b7a23ac084887b0b7a1c744868afb0bf2103c29e8a5110b91826084887b0b7a265457a85aa8937042424d87af0f2a1dd43d5860915f60dd620787a515160b0c1ba46098b7a1ea43a584f31151126e12885bd0c120c0a084c80b02110b2620c8324821304241648793107621e2164c00f02120b2440d809107521f7424d83f0903706143f0883b0ef1205e2ad898085930b24405c00f02121fd430080208feb180453045ef85de0e942f785f1182e334c295845b00311f7616982cf0eed1d7e3af88bc8f8716f428b89810e3a243456087270e6a1df42dc44af8b7a145c4c0871d121a2b043938765103216e21d4c77710761f1a164c3a9059101ce33a869500e50b2608484af05a60b243c9877701221de2257c4af08dd16e645d867f00e512be5d285bd02121f1c5068263030a1f821d5cbaf13010ea608482cf079a12bc1f84377939a21e2084c377001e042430089350f550dde084800f0c0224d42dc878d05a218c43e34043832e091427a851b14ba1a5c34c869b12de198c31f8247043607a42b2806f06ee010c1d583a88f4324d43e340db81b60a823aec5ef0be2305c295845b190d1cc62e882ef0bde17c460b852b0c8b116c646463181920e0a2a7c2511831093e46f8675119213bc0de8c190bf617e4127814714cd0426084800f0a9e181449a887885ab181449a4109821218c42a78645001e1dd43028ba0821318c4007854f079a04240078a530b7a1cc416a87490efa1f74165871d0fa2098c55f47318f020b2c3674109875e294c30285b10d922fb42c3834d17fe042458684ab084a11aa16ac00f14a60a141e687a105aa1f0c02887dd0eba1c9c33f87308fbb0ebc30289811476143421c85770ade2c3411788e88f870ebc5298345069a04245d18a2516191e863028ba10e6a27a23afca050ce91b3e1c886ce8ebb1d844f4475784c62bcc2c146318a9e003c49187950c621b265f68b468c63) (ReplayFast.packedGroup 6 0x4e414280710042214c06a876f037621c44f88b3d19cd008609c8199004e00340e180d510761d9c5f383e300ca0454250802083871eac2cd829a804f04e40cc81dd0386009c06a846f0b6a162449441c383ba04e401381390332035452981c3174a1d9c43a89f104a206c40d483030da2147c34b8be311d9070e529860b10de06ee1228c3483330a1403883b6831b21ec30187470bd9057606b80cf0dfd05262cf8aac82730fc43c841378b7a09cc1e688eb15f61c7420789c9121a27ec09b813919de16443d24139819603442fc853d15ee0c5c369844d0d6904de0e187aa8263049c491887915a61dcc139840f01ce04c4430413589ee2b2a099ca990e4d04c6677898901ee2ecc21f412784861cd43c0877d0f1a1e4c2d189fb024e1dd40e6829d1492203c2d641278b7a168c00788eb15f61c8c52489030b560ebc07b833f164a13dc15983450dfe26cc64683350f15047e1a0856d042a0ba2074c5a50681028605e8589114901c608487cb01421f94074887f0212003c035887b0ace0bbc3fe826b08d22104410876d090e01c408bc0c70d2a1124182830302c208fc310807f0db61be432f81170e661a2434880b6822f17e42fd847d06b6140c280832512b60eec31d40c784d62324345890d1316256c2fc82270a0602dc23e86610df101c6135806b14ba1a5434b88c90d16243432b893b1316207c4ad82e30bf217ec0a381bb0a06046c08e847d06ba1bcc37c845300e2186431080c702ca04e2074c0e90ffa042405087e510821db413585bd00d60da4475816102ca1c7439388c90d16243445d898b12b617e4181822114d103a608480a10fca2104410876d05be00ae2de800f090e01ac1b4845511d605840b2871d0e4e1c8c48688bb0c561b042fc85fb0606088c31c807f0c6a1b5432786f708fa0d6c280832507761c0c1378b19023e031c1ec802b026d028608487910f9603a405082c304e601ac084887b001e168c08b8b21056e055c07682ff04722bdc65586e500b60a7c01e8b26822f0b0c3b781d103a632ac23b40e982121f2c035887b001e03a443f82ef0acd03a608487910f960b0c3b7806b10f6003c1e6811705f20bdc47480e9033231e423b8745164e034419c8363070a121452640e982121f2c0848791001e16f403580e8822f16f416182730212003c03580e901c21ebc0cc8245186a21c2074c8eb01d21c9c54c87ae81d30b0c20a40e790c203d43c940e185820aaa061c2c10b462f62050c10910ed0256008801b158d023609f81410afa0aa2035c06b011a025405088850d2a1a64464868b121a240c4ac874f01c21fcc3fb87f90186168425b8a07067e1ed42368a3c81c309ac2e4893b157602dc561865f0c3a0b8c05980e881871dec3cc87f30fee1fe42a1820b149e013c07040b784d61724383898a81432b340464095811a1ef405b408d80d6023408487e50ffa1db4410884104d6172404a80a10d2a1a5c464868b121a195c4c5893b05c20b8c55d85f902f602cc281811d037e196c32e86130ce62e040378453018e04e2050c1090aa2221a04ac06b0ffa1724084808d0fca09ac42088210eda094418186950d2e1a6c464868b121a25bc4c5893b05c20b8c2fc81bb158602cc281811d012a031c0958127174e002435983a3014214840f08246812b042404687e500d61ff42e4825106061a5448685f904d61a2c171811705c2140c0ff88c9127602cc4c58a750f220bec00780c30b921a5448685f90a7a17ec2368ac301be06e434b88b903ba2104410876f0eda154412d884704760fbc474815d012602545d38a3f07420c841ed40c3801e121c021406b8aa2090c084800f110a1a5434b869911922434450890300d616b44ac85ab09f213cc05b80c311c61ddc39f87c50f821e543e389d30416293c070c1c71911030e27984f90ba2154413a82ef01862924244878d0f1606b425b8a9512e22942061c3cd01860384319837481c31ea442c82cd04b9030e3d58633111902de2d584f9011a1544173406b910a1a5c450808d02121f944718551110a1a544648109011a1f9412187cb05de039c1a9887704a209d4410876d121a11d434d863f0d32198c34b861b12de195c2e8800f00d608640b081350292217c05b80bf0186031c150818b01c221c427a8249068e07a2070c5a1096e318467340b790421db433185d10aa204c405b81330c8e01bc21c84430be614344b880e109ea29fa0a4c47b01ca0522070c18d14ee157a05bc26f077e038405b4135921a23240a2814312920aa2035c2ef04ea17440b2806b026202fc150818b048e085c28681ff0be60bac21c8117026904c62e88139026210e408b85f305d61434557421990421db43f28695121a11d4464863518f61a54486876d10420e8443b82ef0f22194c3f286971172086427a887119ba217c1dd86bb096e0bbc00384df0fd6048c67342198d32198c0c6821886a709442a081bd13860a9a10cc8210eda1a5448684750d2e25bc16f848700fe19ac1038695121a0e7c0ef420786a61484038820704310e7e34a890d08ea187c350869711720e7c23c841707790e862218453073d0b9e3bc82e70f2d04963d387b281cf1ebc3c886530f9502360738551021202341d088850d2a1a5c34c890d1142240c09287fd08e220bc3e541258b56256409284f30b9217ec23687dd105e))))) (q (q (q (ReplayFast.packedGroup 6 0x166c49a84b7137a001c0c5809f08b2117c24e8ad5069e141401a81b302fa13a204fc3e9017e29c2039c25103762e144aa80730a1a027c4c086c3172d06ee21c81998606235451d409f8d9e09443b288190fc20ddc63b83030a22147423c809f0d2d01ce128807310b501be300806e8183118430080c10b61009e3b4881d107a009a0b5c33307c105563ca800d0f8e166c49a8b290c0230743e487cd00e716f418186950d32243433185f90a7a273428685530d7901be594858515b900860378043001a00844398601126a21b2037c0210086003403782d31076255c43c406f8006010c03880730042055403787b10f2e1eac44a87ad1442040e624888480df05ac006806f0ffa0664302893510f211840cd8985115e1a64122830102be2c32037c19b001a06643028bed126a21e441c88190fc21744081826311be22cc42d86750cf6143446486810e42091c12280e5043601bc63f419990fa209c43a416b801a094460c87e1104e1f9a0aac00d17420b2c300846e8043010c010883b10da000c0218073001a0084602883b095e21d2084c0d300390086001804300e201cc00680210f5221b408482d510dd042641a88150ec2094408487df18ee066418189cd122a216434b84fd0a3a11e404fc8a1013d042641a88150ec2138c42c8915154614fc34a8697121a22844698a01130211e428e809f831e1aba010c003008601cc00680210c0a24d45d087ab0fc21d9441c809e804301cc010879f0e721e6c3d6874b130216e4393402180e6066c010883d0ed2027c5c187e2804f16f401340738f8a003403987cd0c021e82081c6010b3a24c458e8103123501ce1d481bb0f2901c60218071001a042403987d902aa21543008935109d0556084800d02aa1e8c602860b10a105562de8109101220a43aa8c7715e6213c39387330b36260451d85f9165213f41bd841b10a21abc5518965031d027e2de88df123a2bcc33a87270e6623245c4824f0e4101ce08482cb076d01c600180710f7d010e001877700861dd40aa8793030a1de4039809f0f0e1e342cd8895126a1e3c300824d110a1e24328869508e606e44868c6f120103062c48890813f04243c2859d0b622e14196846508ba17944d18c8c80e7000c3bb80430eea05543c5809f0f261e3408487850b3616c4300878908e622543c781850ef21e043be8735124a00a406083e302d601ca060c7810efa1cd42328c8d097a05a42dc836f0e6606e455c85fc813f000c0aa879300861dd43bb81090f0a06143c6859b0b6218043c4878707821de43be873502d22b3c1b786970182027a0aac0430eea1ddc08487850b7a05543c581850ef2070c464890d09de17e43c681b90a7a166c48041c384c616f433a871d13da2e7c4c0818b182106662ce81e082ab1ddc02181090f0a06643bc81c30f1a166c0f0878702aa306c2068733147622ec0f341e18b7a0f040f08a0508722f1a0f3c491060907862de83c1132602fc3af41c38f121f0c3c7860514c106663ba8c010f1905563bb87810efa1cd43bc81551836039439988bb0cfe1a2417e40438eee010c3c9819909e21de20ccc1090f0a06640e1846508ba32340ecc52d17e5070e0cc81090f0a1fd43c4878d02d2167c440878f04a226f4196818b165906663fa87890b3e077408487850f1629043c688950f1e0944653877b04f6070c232845d191a2dac0b483dd0331070e3c581dd14821e3444a878f09ea09443fa878902121e143c0877d0e6a05a45df830b0ce21bbc34b80bf11420fa4144831d1775058e10d812f0601010e3bb87810efa1cd402189e10f1103f625c852911f9010e084878501fa010c3c68955172e14344a141398a1a2552021c1dd0f162904010804281fb16f43c0877d0e6a009e21c86550bb900862de84f51626145c2bf86ec80070a140388021004e214c3c880d505860b3449e800d000621ec0c6887f027221c442980d50fca0034001887b031a21fc0e1843908b2117c50f84fb0b7a208452e86950d2e232448688d3140217e42ef88ff0a4e0a9c15481bd01be21dc1ae816301f9070e42980d50ede23b41f1881307d219bc673859707860cdc19982a1063214a454a82f304121304285823703b1063601484610c061d1c40988b282730a140388021004e1e440dd893c800703543b78877000602ac4384003801a035448e887f08c20fa418e84f5032e146c0018a5c804f0b443c280270f2604e40c6878f0bfe23142978b5a831b04e416880270f260b3c16285510f1a20dc25b805101560a5c4d0413985a2009c3c981390f1e22543c6413985a21e2c1688139031a1e2416787750f1a09440b4819986121a5c30d84f5032e146c0cc868d09b104e6168818d0f12009c3c982cf0eea057414a81c30f1e17fc09c846508ba29645c88c8c838705a4128878d061212fc0ccc69b0c7e1a6433184f504a2065c24b806903cd063616880270f2618042308139052a24a42c485b0827317c42fa858f14b20e1c1f0402785a2009c46b8788804f0b441678775004e010e364878e804f1b143c64021850a01c409c802110a61dbc06a800d090e009c43f8461005223b41f188130b2e2f9c14f87af19ce21c4021818c804f04e414280710042214c013800d01aa1dbc3d78be707c610e42de8065022a17740af84a1093e1c9c45d8307047a2eac1a4887a804f) (q (ReplayFast.packedGroup 6 0x292c12741278c0616ac2d684f714921e344e48775039a2c9419f89b309da323445f858d100d03de035878f0c06000c398877b0b9203dc2d5870b0e2e243445d85f9060614f411e8bb681ef13dc3c68775010b0b0404240e18b4a2c944c480f7067e165c2c783c7117e0acc563832b002101be09380030486003c03788730b7a0da457d88eb02be103c38e872710b2243445d85a501ea0ebc2fc85fb060614f4236823d149a10142b983c7071211aa037c00300de038406e80c904ca086455589cf108a20943b8815f081e08ec07387b102630b1c51340e1800603843e687b50b7a2bec14d8b0281c3000c1218273058604c409b88790f62030c44780ed10c61c02037c24304f6038410c8773108a20943b8823b0f620554037423b8476000a070c00301c21f342de8afb11d60a6e207871d121a17ec236884a81c309ec0018243058604c409b87730f6221e40aa80e0824f049c3c542978026002c37f41278f26049c10c8776852b01ac3f180030192093c38b85ab0b5a13dc20787e10f2e0a1e3ed80650ab9090612086f484df03245b4425b867e2c94322818c849f19fc5b4424987ae16044e7424795f6000a007c00d001e1e12120c0f509020cfc1d28c79069904c600182c3026108662de800311d611540648218847713dc30b423584f601ba10dc5bd0a4a01d4454872309ee240c3f087970b5a0194207824112b9086650687270e46160433f86c112060a441ec84cf0b55085e2928075033e1c9c391867f0dd6240c47282910b5a15fc1e884d6824f1e4c2de80030a4a22a409384f705821dd20ffc2730586276a0f4c57f09ad079e2e882ef0be5029e19681ad09be2c5c2c3858d09763262033cb6507c20c9c62c4035867e21e2019c32d06960d140538067006a00cc58b41e18b2612fc01141c1833e27b20dec24d0f5906361d7818c8377260451d850d087225520c6c867110505ae0cf8ca5110905262c785cd0b9e05aa083c98114760dec20d8b008207149c28a86b281d314c426d402582be2422011cb651795008625c8c0a8007008c0c580210f22000c3e580250ede03a4036c32d134201b458b40e9833e21c2011c0210f220034012876f01d211844768149028e0194372802310f6180c0c6895102da041c0c74023800600843e5802302061f920a4c021004a03a40a48871189621da0a4c0210f22009400187cb001a03a423087af00461f94131814910f6180c0c68951017e057c12282868293000c010854f0f95008e07481490045063e12a84a2829300843c88065004a003423088ed028e0b1c0c3876f029221dc24a8b8b1111061e0b68a56829300843c88025001a118447681470dca07145fa82c70ede061c43b814904c22fc40ab8087078623a41d88b50804700843c8802500061f2c00680e908c21ebc011832d07d202fc1c14023800600843e580250f2200340748461004621ec1d7860312a212940af846d128d008e15280210f5e21c427a825100061f2c3c88025001a03a423088ed028e1b940ba876d10422a8c34b86991142198c148828916fe07a413489c3044e07040118ac4828f034c62741398c062b72060c337018103a600180210f9621043b6882110fe16f407481390fc903a6010887f004a1e44006814700ca03a41968b270c1621ea074c0210f220b1c032800d004a1dbc07483af12ba01c41a7803d031e08d41a0858b0fd1063e0108791001a1dbc0aa818e81d3008443f800301d21f2a0c7c0210f220b1c13d82ab10ed051e00180210f5e21fc3e588410eda208404f413984c627b433c8675115e111422b88c9121a1a6439184ef0e4228042fc83051302089c0a384fd0271055616382f905ee0954474809300be280c089413982ca24ba074c87b183e208c4c040c181a60fa204fc5bd177e1c9c39989810bba1afc2fc837b09fa1abc537818e80e712dc54a84db0566009e01e8314804b00843c8800d10a601ac43d8027004a21fc039818b084501ce010802510fe009c429806b10f6000c3e58791001a180c29788b70ede1c6c33a867d121a18a41d784db0aee15bc18e822f0a7a23a44a884ab087211b4064898707b101c6032895d058e102c1158340804b00843c880030f960034429806b10f6009c034876f01221f9401287af058e01944ae80530dca03b444c80e9091d01be163806510660aac270406980b60cc459340278042214c035887b0f2200343b7887700d21ebc0378603075e009c2b785750e8e095422d816d12a101be010885300d621ec03487af10e2000c3e58791104221fc03887e5033e01ba038c8770ede162c2c8406f8b7a01ac13189ed0cf219d4457844108a2232448686990e4613bc2fc8303171208841ae4069804221dc438885300d621ec00187cb0f2200340cd802510fe180c38d88af0d320ebc013856f0e8e116c4a8804382be2d82013c6030ede15142a488e918a212b2012c00300421f2c30488528043010c0388021004e0b4c0128c02804f00840388003008605540068b83004e1e5c3d58935096e18043d885bd0386232448684ef00d217e2013c155001a009c2a8860511ee24d442d88190fc201cc43c846100dd01ce2de8c7703862bcc23c88c9121a1c9c27785f9130217740de84fd08ae0d72013c00d01820554039887d0fc6009c579872702722602039c155001a0944196807310f2) (ReplayFast.packedGroup 6 0x19f40af890d0c5212ac1ec846d130d00d601a80530f62000c56980530006103c430803500a61dcc12180710056003c43c85a1067e2c940708bb51366321445f40538006090c01a800f048e103c1d785bd090e332c1b481610e3a1c9c0af8165121a22ec23a8a010bf20c0c52e846d0a7a088c11e873900dd00d604880030486003c038806512ba014c3f380b9081e00d443040b980e2000c015806501221dc441288450b5a18bc57287cd047a0b340d681fc80a7014c12140b581920c341244091801e000c0388243048e103c05a802b00ca25740288155012202e43ac81870e7902e600784870006090c1238071017200ac0328b270652103c665836902c21c74393815f02ca243445d812682ab003c029824700e201944ae80510006103c01587cf0fb605543d98187859a06b411541558b7a2c12029c0710056003c163806900ca25740c3805300a209544cd81fb01da122a05ac0b5017316f45608c6b0e5902d6001800f090e01c4121802b0172091c2078065164e0ca405a8ccb06d2058438e872702be0594464890d11762ba4093ca01060611b411f8a4d0c4211ac36d82c8816b01944ae8003081e02d43ed40b9846a01940aa805112b901c6035878f000600ac0078071024e1dd409b8ac9017104de2e7845b0271049e038802b00d61e3c00786030a5e16cc211877703161c6c4578699060608f44bd41258b7a1c9c3998981070217e208fc1a7063102e62d68a490f1a12dc5928bff191901c6035878f00061e4c57d800f075e332c39388bb0e3a243420785bd0f021cd42438369140217e4181844902be0584236853d047a08fc037c621094e15cc36d8389059211aa015c02b0f0a003c037884d00e21e8c00188090eaa20a408b885101721efc0cf811f0e2e16b44278065024a07cc62487d8824b0b1c4e489fb030e320a08fc8bb0cfe0c0c182838b047e2e0205cc84d00e2045c42887a30dbe0bbc3f885c901721f640f980c70d2902e63d182cd022e214413983cb10c602e408f4117800603de27987d6817309cc061888f01da1c22038c7a310aa16f442680750e3a1c9c48688bb140217e4236853d00e230d418283af00ca08f40af8b270ae629341c388b080e3215400180750e3a2434500846d0e4a18fc29285bd0b4e181c42884f3138209341ce856480df000c0158135109900ae035802b10de01bc3ef878b001e01c43d480b910e603dc3e288e3115e1a640f940f78056003c3c5806f0fbe01c43d480b910e601ac43788350ec2121c07b81170fed03de2e882ef0eb902e6035886f0ec6000c2de836915f608040af840f0f8a216416680650456044c0d581a501de1b2a038c06b005621bc03787df0f16000c0078a5d10da1a5434b8699119224344698903199616b4439840f0c060ebc42c833f041622fc1a6858f00b616da015c125005602e4037807101ee000c0078127075e01941a6813703e61a5c34c88a1120616b4207826f03d71f1c19f87c0826f0ebc032834d00a2180c0018487059a135419f81370d2a1a64464890d12062ba423a85ad022e103c3f985d10bdd04de1d78065069a014430183030a3208f409b411780d617241358116824f180c00183af0f56049c3d2840f0b5a1c5c45d8303060a08f40af813783d62542093c3af0c061684592833f081226cc1a68ab718f214cc2a4856e824b01bc038806b0f5a02e407b8003001e21d409287c904c6032459588bd139e037c33a840f1192217427781b912d10496032800300d60b3412e885d081e16b438b88bb06060c1411e815f03fa0454065825e805702e4037807101ee003c1218127000600ac131821701921ec443c8125139d049e00186970d32234c4818ccb0b5a1ec443c8125881e01942ae88608057121c2248303060a08f411f816100561ec443c87cd075e0194166895d03f607f459384e5035631c2015c00315f6332c207871d119224345748475140218e401586d506b20c9205cc06f00e203dc007879700d61f8c00181270fce0a5409287cf0b9202e42fc872f120616b420782870fc102e609387e7052a1ecc166806b0fc6180c3a1853d0fc20ebc03280b90ade2c9c0d58bce824f01ac3f1821b000503de3bc8071001e03dc3ba806b0f1e000c0938717043204dc3bb4219800601ac3c7877501ee049c38587310ef6172406341278c0616b4524825b0f1903de3c0877d0e6a1e4c015c5bd00d623ac38e80c7005501c609a800280df000c00780f700e201ac43781270f52086438b867f11761c2c4868835102a1d8403787c501921c6c1458303060a15f42fc8223181a2e02037c003001e01bc07b807100d621bc09387a904321c5c45d82c70ec60c0c11e84d504e60b1c65e80c30202227210cc2c70ec616b420788590b4a03d41e580e10456267c584856c824f01ac437800315921d8c2d6840f10da038442c407181ee01bc001806b001e01c40938717117607ce3018303060a08f40af8951075e07ae22d8998824f000c007806b00de03dc03887170cfe22ec093806b04de1f22093c06b04e60b0c52e87ad060608f443a81cd197a030c065810104be07ca038c5ab0b5a13dc20789c9024e01c439d87ab01c21e92038c603058e27ec1d7806500e2061c0f58b9a824f169c618888d10ba18c40e6833f184503de037800300d6003c3c5878f01ee1ddc0938717026f))) (q (q (ReplayFast.packedGroup 6 0x4643bb811f087217743938723177e240c3ba85ab039a03f208fc025000601c407c811f048e07343c981190eee169c3c0877d0e6a06343c584f3049e1e3c1248c8d042a106439387230cfe1bac129819f04bb0a4414480bf0afe2f4a129c4cd0a26148c1c586ae842b01c43c98003023e091c5e4818d80e21cdc05d411f8f2604643bb800300e21e043be87350b561c5c386867f023e2e5c3c5411f91a6067c35141198b7a1e043be8735023217e4399872d1176234c18183050d7e28ec0b0845706450466001807101f21df407d85ab0b7a00943c087350a7a2bdc0ae81070872116422f85dd191a1c9c40d84fb11760c0c1828223013a058453341078e6e0f8c12382c117cd03ee2de870b0e2e1c3448688bb11a628042fc8303130215540834025804a1de43c0877d0e6a03ec317877681f701c4012870d11a6047c3c580fb00ea1e4a07dc0250e2e01c407c811f0f1622ec0388461060a045c0af878f0c062542063c5a10782166413b8022804b1de400185ab01f61ddc0128793031a1e2c27b874f0b7a01c4063815d038610e408c89c683870f8c1f483c5065e1bfa08cc78f0b7a03e403887810e6a10e422c845f0bba323438e8727164a232445d8787060a0fbc0e181f5055a09b464a8b80818f1e3c3ba85bd00e203e40e381a5178a2804236811908720a0c2ee84c10e3a031c3bd411981f20ebc08c84a6831b01c408fc737015626f40d4815c804b01c407c80030e6e1184123802501761e2a012c00300e203e4230824703ba1d3c3c787310c061dec4a885c9018e009207dc0030b561de407c8071050a03ec3c3811f031902ee25b89bd112226ec0d380ba831b098c3c9818d0387232448682a907de28020c6c79304c601c433a871d03860a244c084cd0f15047e39b8461048e06342c983c504161e3c279878b137a26ec08f420b88c20ebc301895102ab12940a88154831b118444883e30f161d3c051878e81f703e42d0833f00e20f043bc891b169223bc06f8b1d08da1c84516879281f3000c2d38071042a1ddc12980f90ef206342d6820b0b420f0448d8b4911de056424180fb084a00a400b880b0f2616f4539418d8f021df439a862e81f3094c001878900e203e40e6818d09d61e1c29e862308e62aa438540f98b46094c00182150eee169c03887810efa1cd43ba825d041623bc1e080f9084a2e1411d878a84bb000c10a87770f021df439a861084b711cc1fb425380061e242d3833b067e1e1c10586230e1610ac4868b5c842b000c2d380710e6e085410585a107820cfc04d88ef02b2120c21784250046078413b8598842b000c2d6871711762b3c3c4418d8b461e0a051c3af042a180c23080d912a2220c0c680170152028c45584e518d1093e038800309e61e3c07e8285064e0fa410a87d301b109265dc85450b12168c27583e316ca0f8416c80d90686005c4f140fd80e2000c21c845908c2117c3c98c8d0b7a1774393867f01fa1e2c279878f1772168c0e0877881fb01c407e881b0f1d091e3ba85a709ee12243c5878f096e23f4294853111220f0c646414585c605142fd407180e21e12120cb410e2d08fe2d38002846b1afc181830502c2094a117c27305821ba20c1ccc5000500f6001818b0f1a00f42d3877705b20b742d181b717d614f40c1877b130a17243944183863a062c3c581e90f26060c39b803d163600ac2d18beb0a7a0c9c48283c3191a15143c7851b09e618b424b41e98a4a01d439387230cfe1bac0f48288845717442f8404987ea0fcc0728048843f14944e240ff81fe044210dc04d172908660d881a9063106f612281bc842f26f40d481b1062d082e3dc879084031c2c38b870d0d1622ec46988e0830305f40c082b683fb05bc00641f5847e0c0a0f9c3c3012907c64fc88d5159d03a619980e883df069c0fa418788722e120aac42d090904de1d98576824f14cc2d440e195b629ec295886e812b0dc400c8094816b20b405a40b994322dd205ac80d0eb224ba048c5270bbd01be2e083d480d32b042de884480a709c4479400f80a6077401a8071000601ac015800f0b4e01a403787fb0b92000c0358a5d0d2a1a6448689030bf216b429e840f10ea29f442e406f80d6000c2d3800f005601c401a805303ba01a456481dd0b5a103c43a8aff10ba337419f804f03a610240f7824080d314bc3018137075e01a445b86270aee15bc44f84db045e0964040808302de018419e8951069a12142f183fb07fe0ff408681130b320a6458d82d680a700d4038806b0056003c02987ad00de1fec032806b107a1da424380030122103c42e80b50f9206b42a182cd079606e40fe87e3047a233205ac5c904ca032446e8aab0cea22bc0b281610d16243434c82e312b617ec181811d043e0c7a048c00300d616b404887170f9222ec0d682cd106101be038806b001e00ac01a80530f5a019403787c900d601c4001802b001e0244207885d016a1f8c4718675119213bc0dc8afe816b0b1c41980f50b4a27ec17b83d2812301ac41e8769000616b44f98ccf0e2e1c340b28161047e19fc45c80b50c3d01be16683ce80a714bc30183af116e15bc2bb862709ba136c29e822f063a014c17885b305260a6439d825911d23242029c18b047a0ebc30180030ba20bbc2f684390cce014c3ca87c10e7e01940f884b080a7032438d86710cea) (ReplayFast.packedGroup 6 0x7e6025804d009e05ac06a810d02be04e4674873a82d7013c05187490ea2010439f816b03df18bc2d5404f802a002c009804f0e1107a61e081978136005a0b5c05100960d2c196895d0ec613cc3b5404f809e0134207875b028725a400b413981aa0b3410d40a38e86027c051412d8b921c2c38b867f11761a2c132820e8147028c16f874301160224027804d05fe0afc139873f002a004c005800313f61d243a880410dfe0034163813881471d0c0458089010225dc051804d009e000c42187490ea20104096800d16420b1c39f81398e76340439d80510096284c4ae876a825b005414b4129802a002c0098127801e1c22051c743013f168c00b401f833e07a200bc223002e1f1c00f8879107220643b2860b01461a5c469807514762604436809f0872143409389ab0f55049e3c680c111da1b42051c01f10f21e3418281290605007e0a18865002e1f1c00185a7024e180c43a801f10da22340968c2c803f049c111814310ca11843c688ed003e174406086d1050212ec448832d0786028c0bf88fd0bce2cca093c223003e17440938875022e21b40a18865116614b4230809503dd049e00f814310ca174445980170f8e11843c6883910321d9c3b28127027214ac4368c5504760f0c3d583e100ca0924270401f82d6005c3e380030ff21e340a188650c06007c1118a8718a61eac1a08c0282d7005c0a1886502d60bc411184610be905ae0cb816b10e9007e00b87c710da223400f82f482d7005c3e387f902862194111816b08c221b429a852d03df2d5462a4197802e1f1c3fc814310ca14ac297853318aa21b422d82f5033e19d448685c919b212a42fd419594261c5c33f81f882771d3c096c7170e1a19fc30d88e5033e146c35641198cfe0bd207bc195137d02ce02c8bd6814f07140f740359146188a00bc223016600d443c82ef002e08ac05388650c0621d408b8252814f05a4059803510f2005c0f3823f10ee03dc2998535014d03de01a88790166005c0f380f70402174413a803c802f02cc01a88790ba20bbc13a845d08ca315400b80d7019e2ccc10486d081ef00d443c823f10ee14b429580a790da091c43a4017816600d443c8cbb002e0b343c64017806a21e40598cbb08c208fc00b800d05b500d63c680a701aa00d2053c0a70f5609144e6850d047e21dc05387ab042a2c5401a40a7814e00d62eb8035109d029e05388750286219405982750f1a03541668065015a25746478340814f08fc43b80b304ea20e440c87670eca1544035884f02321eac07b85ab014e223208cc23f10ee20e440c8765142603de38688d30e2e22ec08c40b3800604ec3fc812d10ea02cc035884e81671e3400b87e1016621e412780f710d904b600b87e10ff202cc43c8603032e14343c6822311660354395812c832f1fe40a188650446005c3f080b310f2065c129c86d0f1a093e23080d516f9065e10080170fc202cc43c878d08c223b41f183e90b2e0c7405687ab09ee16ac386861b032e1362112c27912d9075e1d78c3e825b173c2e68c54802f075c0a18865047e21dc3c6801700562b7c47687ab08c204b200bc1d70f1a032c11780170b122cec11141d783ae088e007884e83af075c100c0d50f19075e11f887704e61e34161829f15be33843d5813510d905ee18e84d88287121c09d4017858609cc00b80ed03ae0ae2096c21510f104a6006848702c205940af85bd10ca20e43b3876510ea04a438e890d140217e423682230c421b6c37c847d09f60d6c19283eb06820ebc526834508b2041a094c1610b7a20e440c87650d7e17742ed837b064502ce41c88190eca000600085c304d60802000c5c304d616ac09e87270bba000434188c90c861a5463640018b8616ac09e87270bb617741bd826b05520a9c12786950d3a1a2c17182e1028602cc20f822502f613fc45a8673125e07c4094812d0cb61ae400081bf142607941d38636849f09ac15485c30bb617741bd8303060a04fc35f8322827b09ac45d86890d220c0c18282a705c204f4110809d03ca132c37e403f84d61c2c38b88c90d1622ec33f813d13da00fc14542498c0618f423f81070b9a14ac4594247849a25e209dc00d0f19028e1f08ae102760f0c05142358a5214c4008421590da13dc10a8525032e18944e24215872a21b2105c8a70bbd07e627c819503f102e620780b883f3147c144857d1151070e03281f8831b019416385a501ea2c7c4cf868f022106264d9800c82ab099455a411f879203bc2034025804a1e3208cc39b0469041e197832718ad03f60368c031376069c18b40a38a6a021204ac461100e19b41d683e116e20552042c3710036004400c831506320f8201ec02907c6162404a4025800602142d587171176009452e8774804b000c03880f9010a16ac38b867f01fa118439b80bb0f1600940e180bf02ba2da43bb40258e6e01c407c80fd08c202ec3c58025039a000c04285ab0e2618fc38b867f0b4609f425f8beb056614f419f89a510d21ddc01e80bf11ba1dec130820b092e1e3a01ec07100520fa4193803d191a14240c4408580e203e407e8461004a000c12381cd010a028c3bb408588c2091c0e685a3010a09cc08382c10e220cfc54f40a3800601c407c8461048e169c142818d0f1613cc127878f04923234051802881fb009400180f90f021df439a87930b7a)) (q (ReplayFast.packedGroup 6 0x64a0adc00502b50e860028af8872300145df4179800a05e21c7c005125d0e3600286b286b30014310407f800a01fa1abc0050d5d0d56002861e86a3022c14b41498292173c2e684c30a6a29ec0358718868b003c3d18acd10a10cce4618a12829317342e783330b1a052426d42a58032006c0088126829317840a442178036316a0efc42d118102e621984350b3102d60b58344815b06b415140ab86e2024c63c837706990016002835880d302240b58223084e041a002c00500d21cb44698845130214341a08075106902161ba838d02d6088c083834480fb085c19681d701560d2c1a281ad03620354485407b878202240b5840080f30dd41ca400586ae0d541a8807d00f601e400180ad0f76021400283cd01721e0405a808902d60c840c4802b00d6130c15280e100e502b605680030b120224416847501721cbc41489030f0203541f1862306bd02b61c8882d0742000c1c78829015620d43c08029015a0f8c1f2899d06be041c5528b87053102b62cb83c5015a1e7c27b81df0b550e861c7882901aa1e021c8c38f105205ac1e0840711de05643c080d5132600a41cd835e871f000c1ab835506a201f403d8079079a01ac015883d01721e04020889f041e02d40d48321004d0dfe1a6834b06fe004205cc391071e02e20a2c5c9028903a61b180e882e7121c0b9439f890e119a1cec4870c190e6e243848283db129c0f64395894a07b21c9c4ad03d905be0b781ec82db05b40f6438d88fe07b21c3c45b03d90e1622c81ec870712740f64381876a07b21bbc3b103d90dd61d781ec86e312040f6436f88be07b21b6c46303d90da61d681ec86bf11840f640398c0607b2009c129136d00164148013106a01041b58004802720a4042879f048a08fc42080850f3e13dc2d5870b121a0d7c1c683930e2618fc009883d001a00e438b88bb06d2243c24d403989ee16ac386861b033600e21b4c38d072608fc42080850f3e13dc2d587130c7e004c41e870b121a0d7c025852b06d217b4006c6030019004e128801286d714b447e436988c207b421c823f108202143cf84f7033616ac38b87150cfe1b8c4c28aed0fda10443c0882d01120a741ad824f07820984587435f87220e4c2dd85f6807317b428684b309a50016042879f047e2104142836103ae0cb41af818b0d8e083c2e783c3017e00e441e81b309f20c6400287d486c314d41004085801a02141ac846100150d7e00d801900221a4a042c0850019077e385890d08e902163c08835005611840428589013e0f8c3ea80bf04c626a423a4085890e0254230814711da1a4c11f884110020d4403d80790e9a0e441428085087613cc2d5870b121a077a04ac58f0b9a173c0334085857e118404a88b30be2141404283c304c20bc21adc08902d6013a1acc00f10510d4e16788fc81f30934428400d801a03e21a4c70d11a61c5c33f8348859f0cb4167434983361a8a1a3c08902d62d221a1c27f18850d0602088fc867f03ec2d6433d8a1a23f219cc4b315410cd60c5806c865716f450085f90b7e28ec4c0841b06f60d72194c0410b31085e10b80cf01550c860b5811e863f230c3a7431b8a5a001a033c49b00cd0c6604d809f04fa166218ac0bf0d8d097633f861b04b90c360b0830485570b1c155430b858e022c0e1430981e2024a183ca2b03f10c0606a89928347068c2d6401788ca117456c400b8016005a10cc00b0431031e00580c6820f002c08340278016009a07ec00b01f9078600581e080db002c036418f8016063a039c00b00e5008e00580228157002c05542fd80162f9a149c00b05250a06005828085f7002c64c42eb80162f9211dc00b04750956005825485d3002c3bf42e780160c5216ec00b06350b6e005836a85b3002c4cd42d780160db216ac00b06310b4e005836085a3002c378428d80160a32167c00b1299024e00580928457111c209871e8417113c1058622824f002c37f836106d60db40068085024d02ee177822a810b121c24d8084802f02ec00b42cb86be005a07cc0f9002d031e0638016842f085c00b42c9950a005a0f0c1e1002d0b164da801680e701cc00b42bf97d6005a061c0c3002d0aae1558016815702ac00b426184c2005a15ecc23002d0ade4b180168567328c00b42a599ba005a14ecbb1002d0a6e5d9801685332dac00b42979202005a14acc47002d0a4e6418016850f293c00b428390d6005a140c899002d09e642b801684e323ec00b426d9312005a12fc2bd002d094e5398016849f294400b4249951a005a003c007002d08ee3f4801684472c9400b421b9772005a10aca95002d083e5fe80168413102c00b42019562005a0fccaf7002d075e4de801683a7274c00b41cf839e005a0e8c1d3002d072e0e58016838f071c00b41cd83a2005a0b5c33f002d04e62a480168253151400b40a38a96005a04dc4bf002d022e0e680168113168400b408189d6005a028c4e9002d013e2768016809b139c00b404b897a005a020c4b7002d002e00180a30016012c39f85ad0e921d44020862e809702040458089009e254c39b80d50096013408681390e76002c2d687171176010a027c3cd025100561e6800e802713cc2b1400b802a002c0268013009e014438284110eb60f0404d86d080a3005400580130dfe013c028816b02721cec0fc85ab142613dc3b581d70ec5) (ReplayFast.packedGroup 6 0x130c1d382cf01c223f2025c78f002a2144002887d000e0d7c025899304a5012e00b826514da1da400a8851017e042446e81750cea22bc4648699054e0c341818449044201fc32f81be802f0054428800510fa001c1af881d0ed2005c0258263019229b40f7885d0f1e1eb4077899313560422025c7fb0fc609ec002887d000e174400a8851002e0d7c2f9804b017e0f8c1f4878f0b120f1418e80670e2e1c3433f82270c360b1c05580c105ca0072055c2c710de02ac31882ab05a2290a033c01510a2001443e800706be169c2d58b7d18620194163863105560b4408a404b8fc60054428800510fa001c1af80170f1e051c02587170b560d4c02ec5a710de30c45b48631115e08f45a2404b8cfe089c5b4828710dd005e002887d002a2144003801710de0e9c07040178a1a001443e801510a2001c1af82850b4e130c0cf80090b5630c400b87e3013e022c025853706c60da4193806707d20d3c1e2805d00ca0362025c04b0a0a0142031c36306d20c9c1c98395016a2d2a00bc4c3002a2144002887d000e0d7c286819f001216ac077825280131c5c12e870c800f005c38b867f0012001443e801510a20cb426181d70636001c0c58a7b062a0a4200bc009002a2144002887d0c4621743c783c1170a267400b82cf06d5002600a885100c621bc38b867f03821f8c472826904ce15fc5b4819f0e1a186c45d8015103a1da44878227018a08f4004878f0d4e18c432580aa80c716ac311885d0782018a002c0050f1d06ee1b78890830f05bc0b1c16d0125001600a8851030e1f8c0b1828b03760012145c28700ea21ba143c06502f100163d6881d0ed2169c4378c31000a16aa0b1c18702c61f8a104c3c505a9058e39386590cfe22ec1138065058e022c0bc820903f621bc50a818b047a058c5b44227917629743d64187802a21440c387270cfe089a0c3c01510a2094c03a8a3b030e21ba129c0c910b9093e1e2832f05a903be03183c10055018e2d38c31050205ac044819708020564015825306b6093c11b809300c60d2c197801d01de1e3a129c04b04a6202a140c09b038e0d6a12dc1b90a7a022414b425386ba05ac5128ad882130334084422784c6096a064c2630ed21e3c11380bf01922144129825b83820a2419a886e84a7098c53687ad0f1e19d445788c90d321c8418280df02be0194086422784c6273c3ce828b01ca0fbc33a88af1192243434c84ef0bf617f422485c5044e2f320d7c3750725059e1af88ec81af1c2c215825a813306bc4ea4049993e11cc20888c90856243404c85fd129215ec1538227009211cc208890d013216b438a86e30b8e232457483eb08560c3c2fe85c5112e03944a482a7044e224c0b38498819f033c06b82d2801b00341ce42118a4a177a0edc375069d072e50d80f503fa229209ec1fd012501de0e58076806300c40178290815b0b3405640ab833e2ef201fc35f0bd9000616587f1000221443f887bf068a17243aa88090f0a00ac09e80ab0b5a019401f81790fb104f63aa88090b5607bc38587d9121a047651581d4815700ac3c2811d0b921d5403280ab109205e43ec813d0e6617ec1f788cb110905e614080ed056d02ae0208089015605ac12987d8823b1d5440481790b5a188c0ed8849023a00aa000c2cb0f7e1d54404800102f216ac2d68623024a076c424802b0f460476044804106b60c8414381c706621c22000c11d10aa170c16587bf0eaa20240d987a300021f6410885f90a7a0754015421184ca1ccc39688bb0d22234c181895b042222b208ec5d706a204741dac37500250db6044816b04910b2e01587850596214c1b6839f808206b416689d503860a8c0e3870886db06cc3d14325809604a404f808b00a104761c3836d0e3102de13585c9016e0b8c32f84210d520c9208dc11b023a0e921aec08902d6109a1a8c855005609c60a48adc84b30e4467d421d86ea0d320eac09f06a106ce0928aca82670e1c1b682a4824b01c42d381dd184e13e4428804117fe06cc1ba81d510aa04cc51d843913020dec1388719083216f4404821d1532049210ec23d06061a5448685f90bf613f4236835d03da08740b7825884e313e442885a703ba309c0208bff03660dd40ea88550b7a202427d8223025214a44248573047a09c421c8785026626041bd83030d2a24342fc85fb08da11e40f6835d02da05bc10e809284e313e442885a703ba309c0208bff03660dd40ea8855026628ea0eac14900722b7400983870e3106ce2d381dd184e010427c885117fe09c442a852f113e001c19881b30f7e0754013839f0fe229742e48695121a2a5c2fc88490a7a093a1cfc7bf05de079c091839e8367010444f87551012077414281b302fa074c1c888490e2e188a138c5bd0b4e0774613804117fe202412280fb0c4621241118719078e2cdc13843b187221c5a1d7c041025200844d385290ba6142c57e817f004d02ae07a81d302d6100c0e880aa875b010419683a703ae01f45ff89a7042d0ea60108974874f0f0c1c28890810b0f04044816b010a10021aac273013e166202bc0570d4a0d5a063c1e1018d00d601a8984840318641aa4149829217342e7820105490d2600787be800b00141a44001800a00020f7c00503dd04f6002813c807f001401f4103800a040a1d2c00511690e8e00285b8864700141914193800a)))) (q (q (ReplayFast.packedGroup 6 0x3cc4ce86d90182013463c81cf06b501363bc84110fb6022419080c10ef210443ed84130fb205843cb83c1032e03cc044816b06960d34026804f063a0cb411b87df012613dc0cd83b30fc61d3c38b8ca90e190586044832102d6019414086ab05b1056e2e28aee82b3164c4ce82ce82a70dd401c835f01aa06bc1ca802902da12120a7c2cb0f7d00c60cf8030829306c44ea4141800604b42d64025800600240128cc4817714ac29982a48123000c04885ac8013000c0048793004a1cd43be85ad0e2e1c3445d88d3011f07d4182816100dd01c612b83810ae50026038809500e20d7c004878b011e1e3c0018025107d023e01c8adc801301c41af808f0f1e00e401f850d00121ddc05d877b0b92000c0128375072a11b43f7400980060094038819f001216b2047c24d004a000c279808e827b333c00140d786be17ca04dc3b300c20d3a040c003010213dc04d81e50056035c024843906be066443940d7800613dc04d802b132a07940f181b90282035c09e83e307d2162410d81068283192409e8b4f0f8904f606a878a81af13c43e2409b800613e406b85d7013604e412188508273001403e87c881af020400184f9013621f406b811e826300143e4411f801e214206bc04111fa2b6c02483a68137020400181dd00920eb400781b28103000c27c81b90102035c0e98861052a0172040c4f7132a1e2c42c812101120d6c040811f0286026c09c86cb01e6016c408809281af079402080d7139a0cf402e412189ee05ac42c411b8036004400c83168207253c4c240d78b7a079412d89368183026c16e406f8606092c2df83590d7e040c1cc838c801701bc39388bb110a08fc3e580d700de1c8c48185ad081e1efc39e87b702161c74486811b00160dbc1c28a7909f61c9c45d81f5119216f42fc8b79089202345e6400b80161f241ba8b791402057c060400b847e002c3e5406f847e1f2c06b806f0b5a103c3df811b1301002e3a78a130f8a002c3ca411b8a1a14941a087c480df28ec0378457023501be21c806f083a1efc2ed850d0a4a25543e2411b8e2e22ec0fa85bf0e7a1edc182816102ca0e3a06bc7c101ae1c344698a3b0872260429287c5170a0d22089c70d11a61c5c45d870b121a16f46108a01060628ec18281410a4e106c19140d7847e1f2c3e085ab0eee022408987c90f6e1cf419081eb023630bc14080ab0dae035c35587be8237088c0208bff069229e42138b84822708fc3e587770e9e284c3e287950082026414083210dad04462a38a0081af08ac33b84130a4e145438b80d71176064a085c4110c46024606b87170e1a22ec46981f502b6112c04841058006003c082805c80a717241718053023504260a4809f008209245b981f30651041602487d8820317440a487f681eb0f041a380ef8052034a06cc35d01a5035e2e0843d1411034e04480a481a303541f440cd81aa0b3452140c9860a057c0d740c38082137a060c46d03d902961e080a6810f0b1c04f808b0686021c12f80a480630a245de8b9d04ce09a40188378817b0f041e2858904e60b04175829f01aa172c17d402386be008c12783e8816b073404d835a80f311b4239835f007201e2053c16b032e23bc0ac839a814311744d74097858609cc676408381e20b0c1398097010603c416180a101a20354007829b0e1102860a780f10586043a04bc09f0571020e16180f104e6032c08780830296028202cc287005602d403282c7014e034c06686d700b203c40e28097050e1f1404f81850526026c02887cb0f9214f4279851b092e1bec30d837703860d3c0c5817a816b016407880a701a6033436b81c50126027c04d80b504f1029e0328097058e053408a816f014e024a05ac23900a102ae032821c812f0a1c003823f0f96104404b80f101be0b1c3e280ab0126017c04f808b052607ec3e482bd13fe0cec06b40ab80ca029e0e482c7128207ec116809f00a2165415540978692016604b82c7132e016436b827f019a252c0538c630296290a053c05f03fa042a02cc2c700b2034c0884097812e0ac40e483490156025c0e281c9058e1b5c053805901a60be409e810a812f0b1c04b8349016a0a6c36b40b5858e019438740ab819a252c0a9809305fe07f440240a7858e0bfc0a78a26812f0b1c445402184e6030a003c007058e008404b8cef020a16940e540218042001c07a82c70562222c66d4097800e03d40984021800e169407a82c713b6165c0108cdb080a2ea41b8816f18c50086003818d0042019e261802a8043000c003818d058e276c2ca81ff19b602645234007800e1f040108adf0055008611780d500b9001e003828710b1001e001880d0eb2001c00284f30b560e8c38b400780ba0b1c0108065017e001c3f98aab02be295c149402180ca08ea003c00701e20b1c06a81010f82000c1498179000a045c42c4007858e025c0108007132e0be4049805f03fa044a010c2c7012e0084088810f00be058a010c2c70222043c02f802102e6335c3698007040501760078848804309fc04b8021012602f417c85890571012e2e48ad08043048404b8092802f0b1c13e81c5034e1b9c053822904aa03c415a82f900420832003c0cd01a61b4a002c00510fa001c00a88510f1e059c02587e3002e0d7c0a3801d04fa02ac43782f511421c342d58067017e0172055c35f028e) (q (ReplayFast.packedGroup 6 0x4040ee86770b5e213420888590f160f0418080d5133a117415081b5118e05fc599406b84d60c0c34a86991192240c15482a70cee037c040884d0b5e10440f4885880c321cc00d8761102a015e08985aa809f01840b781148073147c5228980806b12ec0d489a0806703840fb887c8037000c27b84f9006600e400d886f0ec2205401a87c5009e21cc00c83b10c45013e00188150ec2042c01a87c5102a1d84437804386ea077451085bd07221c9c3998b990b7e176c51d86bf06f60d5c2fd838b08da22bc0f68699008500d601a8873105621bc1ba802b0b7a07740128a9300c500d6139802b10de027c01a83c30b9e11740c9403580060064208802b00f200d4162829906760ee41f98caf0d9900d605d801900560a9423281e7154a1fda00dc039000613e4020801b00ae00d4098887d02920d841b58108806b00e400d8057008200d41a0832d03ae05240fb81a9041205741aa842907cd00d601980390036015c0018041013e0d040eb852f03ee062c3e683c3074e00d403487fe8037000c00d8003006613e40ee804e80d309ec2ea404f800604e41a0850d0006260439189030c460eb201cc033000613e401c8041009e1f8c3a087d100d2015c1a08bff0a522a6c08583a680d3000c27c87e30fce083c196801a809f00cc01c804f00fa015a027c003009213e400d8003026207741d640398066000c27c84f710de1f7c0408049003221cc01c8a93140100e60018049003221cc40a88f1055a0fbc19f4033800613e427b80330072020402e808900d200ac43783c1032e01ec04280a701be11b41ae82ad11ea1a143fb872f140221cc07a8261009d01a6020803300ba02240ee805702d60acc0eb405d800613e427b885900ba010414a88fd10c2143461d4033800613e427b803310ba2164020806910c2017419688fd0a1a09144d3853118be249c1d34069800613dc019885909f20a5400d4033800613dc019802b078209b43c5403383ba015c1e0816b04da00ca02bc01b000500fe04f816b016a0c8413682d5078e08d40394039800613dc0ee87db0fbe02240b580410566268400dc00f0249006601c8019070e006c1ba81af072a057c23683050d2a243463785748037006c01c8019070e06ba00dc03900320e1c2e785f1015200e400c838704e2006c0b8814b02a210dc015401b803200e41c3801b04e200ac06a864880370b4400d818704520bc401c8019070e173c02b82ed086200fa02bc2710b2e0ba45b2802a803700e400c83870b9e006c0a8803f872a15ac2f6401b815205c200cc0390176006c015803904e20064099401b812a00fa00cc0390769004600d80110032323455b8317015500060008852807b08fc3e5400b8f66002c3e6402f8fb201ac3f14015800600bc3cc82ef0f6200543d1879b0eea00f4227806912ce015c02d87a880d3035402d87a909e608440b287231206188c3d283c1060201a41f2405b81aa016a01ec0150f461dd406a803d00261ea402dcb3b030a01b201ec02f0f320bbc3d880150f461e6c2d5870d007a015e46986bf0b7e186c2928211043e176c22b81a10af2015c268403d80fa1ea2017c02f002a1e8c02d819906be2ce440983e900de00e401f8807007901be0b281bd02f62df43d4405b85be0bca017c183002a1e8c02d87b1005e10443ba87a501aa03ba017c05b0f6200543d1835f00de1dd406a8b7d0f52045c017406f802a1e8c02d87b106be0c043ba405b85be0e5a017c15302c9004e00987b100de027c279816506ea130c03a802b0b7a1c74393890d0cfe1dd40318795003e0bd4017831d0f3204a410d809b069e07e40e8805b05ae03ac0494063813e035404b8367060e03b40da802700b60d3a017c3cd0e7200dc0cf801f0522099c134831d005e02fc26283e906e60e1455b401380de13cc0b28375098600e4009802b026602540318395054a10b4050831901e60b9c0b3877480df13cc0b283750f2e01bc01c8013014a1e540e088af0d3204cc064406f8f621e5c04685250d2a1a5c34c88c911a6240c2ed85ad0afa0a9c15481b900dd02363d884c30e7207d4182830302be027411e824d037a01d438e88c9121a0dd42de85f91402023429e846d06b215cc0f686f9071211f427d853a80df037c39c879b02861e941f780e5046207d4088806e811f1a0c46488d30d2a023a052c4f302ca00e41ba80130f2e130c052818d0596066c571803e833700a40ccc0d50ee9029611f87af098600ac2e78585012a029402487a4832707841aa418d879a00aa0bcc065044602240b5810f03120dfa07ec32d0c2a03f2087c08902f1017e0c38115021e017c184403d8a5600f20c2c3c50431057606a815c82f70c7c181417980ca0a0419082d882db03941544165800a1eb201dc3df00761b82079c32f06be0f8200ec8c7054500163c780050f92007443e82cd02ca090c42880d501e6019408a8a1502be2de200ec16505de0072002c23f000a21ea0b2c165047e21ec08f8cc508221e3c0b0885c82cb08fc43d80050f9205943c7801d859a200c00e4165847e21ec00287c902ca0b343c74165823e1e3c11f887b000a1f2406a82fd07c60d7c179416385fa0f8a00ec98d12d60072079c1ad04ea0a7a027c3c116e223b45b282e6806316ac38b870d0cfe186c018404d88261f6420887db07821de404481970642) (ReplayFast.packedGroup 6 0xb245d687e6801b000c0028015003204c401d804b0fae000c00c800d132a1ea401480bf00a100a6015835f004a051c0b381270006006400689950f52071c126802907c60fa42c48107057e1304051818b00be2d3c3ef40518006003401282af117a0a443ef818b0615012e0018019009604c201dc003003204c401d804b822e1f1201dc02b06be000c00680250ec21fdc0b3814702822a1c09388850f5205d434a8697021e1a2c48688a110b2012c52a815b130a237405883ed033a023c0aa4015804a00ac0018005002a05a401d805100a61f0402486230f661c5c02c805c80a7014c015405d91762d843ca405387822674069807b0102022417480c103bd01460b480510782014c033829d0e820172033c26d0fa10176001816900a2014c02685ad0e2e0e440b0879680a72eb406f81e880a3014402987db159e1a5c45081c080a7014440687590006001c01183b10f4900ee01d885900a3338c001403b807600aa00ac02b0006001400a8761102a1f143fb814104ca1724208885902d22b3c1e08aab19b21a5445d80bf018a1a2c486899307ca012c1708a5508720c740958205042612341be8052802b00ac0018015195a2d6431187a50077034c0b580890311008e5ac862300430a743d2401580060054003805908e6188c385890d14aa037200ac003002a1ecc3e7804d02810056001804902d20c1434b88a102c21fcc17a87c0800b008400a80230056000c01d80050fbe012442c816101e900160018025059a0354066806500a20bf41f1815f029a17a42f58173048e021c0024051931a24640ae86b7024d00ee0158adf0049008e015835f012a0784011808506a9008e015809506be031c01282cd01aa01940b380fe802b0084012800300560354011803b05de00540b48b610d2a1a64486890316b201843fb8273058633bc54b88588077008c01d802b01aa000c52f8797142e1f7a011c02b01aa00a41af80d1008a2ce43378107004600640018015132a297434f8002807700ac06a8029000600ec00c835f037a03440228b390cde041c1818023002a265434f40238046025406b82a10a0a05f4028403b8056035401480030092034c00187a500ba2b2a010c003004200ec56587b080770084015800301323172010c00310e600ac2d384f309ee01cc3d8809900060c1434c890300ce00ec3f3862301ce008204cc15f019a1e4a033c03b009221840b08792807701dc3c9403380ce006411f887f00661ec40098aca806700641b7838515aa04a419287e7006608f41818697114207043e68077004900ce00b8571070615ca00bc025002e006400180990aa200cc439802b026a1ec41ba838915aa01941a7803b00ca006403b83250f9a1f9c0e08675115e232434c8721051e0c1200bc09b000610e404c83890a1a16f42ec8723120616ac38e890d11921c9c05281dd00de00642a88011064a0094032807703b6002c18e8017003e205402b87de80ef019416680cd00ee061a052c06f06ea16f40528079014e13dc03080630049029605280a780261ea2052c4f70ec220541c8409b81320e2400c846a80c301843ef4099870a003a04bc04106a9023e18984b480bf0b1c02f401389ee004a046c0410291021e12b81368067130c01940858b1e02f2040c089064101e611f8c2e80e700146184047819e1d4a022c58916ed00be0ac80fc80370d940744017808a011c4fa8740801f003c000400d89e604ea000c02b004a00bc00085bd001a047c00d87a30eaa20240a780570fb201cc45d82c7002e0c0c182823d02be02cc38480ed144d01ce399811c80af00b43938733011e16f42fc826319be0caa016c8bb0cfe1a241818305117a27b439084ef013a02bc016813f044205dc100402f80060004404875500ad003600085bd0006143c00085bd001215642ad83aa801316f418189cd0d2a154c52d4001800620243aa885500021fc400487a300e601e400c811f01f200bc3df80250056021c3ec865103de0c0c0dc85570d2a04f402088c9121a0d6c390800d0bf901e600487a300021fc442a8025005601e4001802b010200243d18025121e1a644818695121a01cc3df85ad0c46123400388490fb2194412d85fc80e701cc015808180121e8c42a80010fe203e400c8025010e05e4082407985de09d43194073805600243d1885500021fc403985350a5a1c64020809905d201e43df82ef035a0e7c09180da80f300043f888550ba200243d180730a5e14b429a8719023e010404c82e900f21f641b6884908321434404875506062d3c34a86970d3606740c888c9121a25bc31f872102b6158407183a50a821864334820680f301040ea809f0a9a02e411982f705d901ce00487a305961efc10a818b169e1f641438024805f215400487a300021fc417786df004900361f788488013002408f825100060ccc181400990aa00640b4801b1a0e000a000c0030b4e0b7c0008855001a000c42a8019001207741a240098006169c16f8001128a19343d1802b0006169c16f8001001200644a285c90bf617e455d853d03aa0934017830304d61a54464868b1276262c0a281b9016e0fbc0a085430f7d01be1d3832d06ea30fc4d3811b01d2164c0dd406d9662176a035c06503561b2c0658c8e80c301840358019159a21ba035c01b048a01ac07b87c504821fdc13a806105de))) (q (q (ReplayFast.packedGroup 5 0x6001800700021f243bb800900321f3403a87231206005c2d540018012001c00180050b7a009c0b28009005201d4393867f0b7a009c0cf801f04de0a4418e8001017e0fa41b783850021001e0018007005a0012003c003000a00240cf8b7b0e4e19fc4f687231206124c02680250a4a082c26480070046000200bc079002e002a016c5bd001214942eb87b70e7a002c04888a908221ddc0038078804f13dc19c4017858e027c1858065002e06dc14980f10505007613b82e6802f071413e8157031d00562d3800909e601ca004c01510e6005c5bd87231206007400480030c461f7c003878a803b1ea400b801d0f8a00544f24017802e009c015878b058e019401680ab03b60cbc04f808b05262dcc07882ba805b0054439860b10dd005e3d4801510e600743e288150ec2000c00b80431329009e3ef8009802a21cc00e87c5102a1d8400180fb0b5600b402b80090e4e205a00ec003005600c400e878b01aa0b340b1401d8f161ea403080050bae00c406a82c30106297c00e82f3006603541b382c301a2009c022818080670b0c00282f711ae013c0494031887200c41af88730f1616f451d871d0e4e1c8c48688bb120616ac01987a900c226541ba806280670354166806513620452018c78b00621ea400282cd01aa20543b0810b03e221643fb8275053e0694035403182d22d84030869904e6240c3c580d5058633bc3118858805300a438b8005181e1d8440a8031005a1f7a018c8150ec219fc45d832507421ea2014c003000a16ac2d6802500522d6401980250006088c3d28031064a01341318036806700a400285ab0c4600c6009806503b60c7400f4029800a16ac2a88761102a015c3ef809f064a0b143d481210c46010a00ac5d70009003627c87b109e621cc3c9802f001d00160158005001a21cc3e680030ee200541e68030802f096400140158f9a1e4c00184f70f62019400a80170e6500563e6800309ee1ec43c98065002a1c5c00bc8bb0cfe0c0c11e82c903821f9a00ac7cd000613dc3d884f302621e4c0bc886100ca005c3ff87710b5a188c1ba80ab067600a4182830302be08f404e82c90fce00cc2fc85fb0a7a00542b9403384c6000c098857b0b8a00ec34186871142190445e80bf006604340f680df08da0fe201dc16d05521b741f7807f14ca17f2014c6950d2e232445080290afa2392014c7930bf217ec29e83ef002a15cc390807104aa1f9c17c827b013e0a3200bc7cd0f26000c2e48265028204b42d58b5909e61ec4098806502f22184208837502321ccc52a85f907da005429e85830ae6131c11e8b4c802b005c3c9846d07de0e540f6856902be) (ReplayFast.packedGroup 4 0x14340c581030e3e00443074009805e0092000c02500161edc0004005801a0c4418987d1104a16f4004879b000a1d5c3db4009904a16f41898311004a00243db826300aa01b433a850d13da062c0144019842e00f2009c033042e00da006c001050a000c00c87e70ee207bc00681310082012400988608033000446b80230316000c2de8285008204c428f8bab049a00e409786b0802f00342d5401381b2007a003c51f034500060038013002e00ec01a803f0412000402385070a71005e0058027002e006c139809f002a00d40168209191a000405c82db08522f6c1124017802e006400e4001812e000200dc01b000101060378000806b00d4000402f805e000201fc08d000100f6061800080770d04000403787520002019c3af000100c60ec8000805b269c000402b86c20002014c2150001009e02080008047075c000401f970a000200ec4df000100660d88000802f0cdc0004015865a0002009c0070f9a1ddc00080590f2a00f4566813100de000401e873d0122104401f87c080230f0c034400b80b60002004c00101aa01044dd82cd035a02b426f801d053d001e005800580fa000600280010aa2001a000c0050002001e0018015002100060048005000e000c012800100260042000c001000e01dc01540118cca0022003c8d70009)) (q (ReplayFast.packedGroup 2 0x2c0048001002a008c01580310142085a000c027000a027c0018001050a002400387b10ee2209454387ff0022003409883b1002d0036013801b0025001e0008285000e01043058130800f00040048285004a00340988195000e1044010400d804e006c0048285013e009400a829d0076008c227802d0032) (ReplayFast.packedGroup 0 0xf004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331718 : (runProg 6 (evenMask 217) (s2331718,get4 s2331718 0) p2331718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  intro h12 h14 h22 h28 h31 h32 h51 h58 h59 h63 h64 h100 h108 h116 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4081,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u22 Z1025 22),(R Z2217 u108 108),Z3302⟩,⟨(R u71 Z319 71),(R u121 Z1279 121),Z2415,Z3572⟩,⟨Z574,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u37 Z2712 37),Z3830⟩,⟨(R u65 Z845 65),(R u101 Z1933 101),(R u57 Z2928 57),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4097,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1135 7),(R u37 Z2291 37),Z3328⟩,⟨Z360,(R Z1339 u122 122),Z2477,Z3620⟩,⟨Z637,Z1730,(R u22 Z2769 22),Z3875⟩,⟨(R u22 Z883 22),Z2026,(R u121 Z3039 121),Z3989⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u32 Z1187 32),Z2335,Z3397⟩,⟨(R u14 Z446 14),Z1422,(R u121 Z2532 121),Z3710⟩,⟨(R u7 Z714 7),Z1817,(R u63 Z2815 63),Z3905⟩,⟨(R Z943 u51 51),(R u121 Z2093 121),(R u57 Z3111 57),Z4026⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4145,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1235,Z2367,Z3506⟩,⟨Z505,(R (R Z1469 u30 30) u31 31),(R Z2592 u122 122),Z3760⟩,⟨(R u32 (R u14 Z761 14) 32),(R u101 Z1890 101),(R Z2883 u64 64),Z3927⟩,⟨Z973,(R (R Z2164 u108 108) u122 122),Z3192,(R Z4045 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,(R Z2221 u108 108),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u71 Z327 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2436,Z3579⟩,⟨Z589,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u101 Z2742 101),Z3854⟩,⟨Z859,(R u101 Z1939 101),(R u121 Z2937 121),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1158 71),(R u101 Z2310 101),Z3337⟩,⟨(R u71 Z368 71),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2484 u108 108),Z3645⟩,⟨(R u14 Z656 14),(R u100 Z1750 100),Z2780,Z3880⟩,⟨Z899,(R Z2033 u36 36),(R (R (R Z3073 u58 58) u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4132,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u22 Z1195 22),(R u14 Z2342 14),Z3428⟩,⟨(R u14 Z459 14),Z1429,Z2547,Z3719⟩,⟨(R Z728 u31 31),(R (R u100 Z1867 100) u116 116),Z2839,Z3913⟩,⟨Z948,(R u121 Z2106 121),(R u63 (R u57 Z3118 57) 63),Z4030⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4150,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u57 Z1245 57),(R Z2379 u78 78),Z3521⟩,⟨(R Z515 u12 12),Z1496,(R Z2642 u116 116),Z3776⟩,⟨(R u32 (R u14 Z774 14) 32),(R u101 Z1896 101),Z2900,Z3931⟩,⟨(R Z996 u28 28),(R (R Z2169 u108 108) u122 122),Z3200,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4089,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u22 Z1080 22),Z2229,Z3318⟩,⟨(R u71 Z332 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2448,Z3596⟩,⟨(R Z596 u108 108),(R u37 (R u1 Z1677 1) 37),Z2755,Z3861⟩,⟨(R u22 Z869 22),(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121),(R Z3957 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),(R u101 Z2317 101),Z3359⟩,⟨(R u1 Z392 1),Z1378,(R u57 Z2493 57),Z3666⟩,⟨(R (R u14 Z673 14) u30 30),(R u100 Z1754 100),Z2791,Z3885⟩,⟨Z910,(R u100 Z2055 100),(R (R (R Z3099 u108 108) u116 116) u122 122),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4136,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 Z1200 32),Z2346,Z3452⟩,⟨Z480,Z1436,(R Z2562 u58 58),Z3727⟩,⟨(R u71 Z740 71),(R u37 Z1873 37),Z2859,Z3919⟩,⟨Z958,Z2132,(R u121 Z3138 121),Z4036⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),Z4155,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,(R u57 Z1253 57),(R u63 Z2385 63),Z3531⟩,⟨Z525,(R (R (R Z1547 u78 78) u86 86) u96 96),Z2646,Z3820⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 (R Z1904 u69 69) 101),(R Z2907 u116 116),Z3935⟩,⟨Z1007,Z2183,(R Z3207 u122 122),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4093 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u22 Z1100 22) u30 30),Z2276,Z3322⟩,⟨(R u7 Z340 7),Z1331,(R Z2460 u64 64),Z3616⟩,⟨(R u14 Z602 14),(R u101 (R u65 Z1703 65) 101),Z2765,Z3866⟩,⟨Z878,(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4122 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1175 71),Z2329,Z3386⟩,⟨(R u65 Z415 65),Z1390,(R u121 Z2519 121),Z3690⟩,⟨(R (R u14 Z678 14) u30 30),Z1763,(R Z2803 u86 86),Z3899⟩,⟨Z917,Z2064,(R (R (R Z3104 u108 108) u116 116) u122 122),Z4021⟩⟩,⟨⟨⟨Z181,Z4141,Z181,Z181⟩,(R (R Z1229 u86 86) u96 96),Z2356,Z3460⟩,⟨(R Z487 u78 78),(R Z1443 u96 96),(R Z2567 u58 58),Z3756⟩,⟨(R u71 Z749 71),(R u37 Z1882 37),Z2866,Z3923⟩,⟨Z968,(R Z2142 u58 58),(R (R Z3179 u58 58) u64 64),Z4041⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4160 u51 51),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 Z1271 121),(R u63 Z2394 63),Z3566⟩,⟨Z538,Z1591,Z2665,Z3825⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),(R u57 Z2923 57),(R Z3943 u12 12)⟩,⟨(R Z1020 u116 116),(R Z2196 u59 59),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R Z4060 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u22 Z1028 22),(R Z2218 u108 108),Z3304⟩,⟨(R u71 Z320 71),(R u121 Z1280 121),(R Z2432 u127 127),Z3574⟩,⟨Z575,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R u37 Z2716 37),Z3833⟩,⟨(R u65 Z847 65),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4098,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1139 7),Z2299,Z3331⟩,⟨(R u71 Z365 71),(R Z1340 u122 122),Z2481,Z3632⟩,⟨Z644,Z1732,Z2770,Z3876⟩,⟨Z884,Z2027,(R u121 Z3040 121),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4127,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1191 32),(R u14 Z2336 14),Z3405⟩,⟨(R u14 Z447 14),Z1423,Z2541,Z3713⟩,⟨(R u7 Z716 7),(R u100 Z1848 100),(R Z2829 u51 51),Z3906⟩,⟨Z944,(R u121 Z2096 121),(R u57 Z3112 57),Z4027⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4147,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 Z1239 57),Z2369,Z3510⟩,⟨Z509,(R (R Z1470 u30 30) u31 31),(R (R Z2593 u116 116) u122 122),Z3762⟩,⟨(R u32 Z768 32),(R u101 Z1891 101),(R Z2884 u64 64),Z3928⟩,⟨Z974,(R (R Z2166 u108 108) u122 122),Z3194,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1072 u69 69) u86 86),Z2222,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u71 Z328 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2439,Z3589⟩,⟨Z593,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2748,Z3858⟩,⟨Z864,Z1958,(R u121 Z2938 121),(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4115,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1161 71),(R u101 Z2311 101),Z3339⟩,⟨(R u71 Z369 71),(R (R Z1365 u28 28) u59 59),(R Z2486 u108 108),Z3661⟩,⟨(R u14 Z657 14),(R u100 Z1751 100),Z2781,Z3881⟩,⟨Z904,(R Z2034 u36 36),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3994 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4133,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 (R u22 Z1196 22) 32),Z2343,Z3443⟩,⟨Z469,Z1430,Z2548,Z3722⟩,⟨(R u71 Z733 71),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2845,Z3914⟩,⟨Z950,Z2112,(R u57 Z3124 57),Z4031⟩⟩,⟨⟨⟨(R u22 (R u14 Z261 14) 22),Z4151,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R u57 Z1248 57),(R Z2380 u78 78),Z3524⟩,⟨Z520,Z1498,(R Z2643 u116 116),Z3778⟩,⟨(R u32 Z778 32),(R u101 Z1898 101),Z2901,Z3932⟩,⟨Z997,Z2170,Z3204,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1083 22),Z2235,Z3319⟩,⟨(R u71 (R Z333 u69 69) 71),Z1325,(R Z2456 u64 64),Z3613⟩,⟨(R Z597 u108 108),(R u37 (R u1 Z1678 1) 37),Z2758,Z3862⟩,⟨Z873,(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121),(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),(R u101 Z2320 101),Z3382⟩,⟨(R u1 Z398 1),Z1384,(R u57 Z2497 57),Z3670⟩,⟨(R (R u14 Z675 14) u30 30),Z1755,Z2793,Z3886⟩,⟨(R Z911 u86 86),(R u100 Z2056 100),(R (R Z3100 u116 116) u122 122),Z4017⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,(R u32 Z1202 32),(R u14 Z2347 14),Z3454⟩,⟨Z481,Z1440,(R Z2563 u58 58),Z3733⟩,⟨(R u71 Z745 71),(R u37 Z1876 37),Z2860,Z3920⟩,⟨Z961,(R Z2138 u58 58),(R u121 Z3149 121),Z4037⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u78 78) u86 86),Z4156,(R (R (R Z297 u69 69) u78 78) u86 86),(R (R (R Z297 u69 69) u78 78) u86 86)⟩,(R u121 Z1265 121),(R u63 Z2388 63),Z3534⟩,⟨Z526,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2658,Z3821⟩,⟨(R (R Z808 u78 78) u96 96),Z1905,(R Z2908 u116 116),Z3936⟩,⟨Z1017,(R Z2191 u59 59),(R Z3209 u122 122),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4094 u51 51),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u22 Z1102 22) u30 30),(R u37 Z2278 37),Z3324⟩,⟨(R u7 Z341 7),(R Z1336 u122 122),(R Z2461 u64 64),Z3617⟩,⟨(R u14 Z605 14),(R u101 (R u65 Z1704 65) 101),(R u22 Z2766 22),Z3868⟩,⟨Z879,(R u101 (R u71 Z2000 71) 101),(R u121 Z3027 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4123 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1177,Z2330,Z3388⟩,⟨(R u65 Z418 65),Z1391,(R u121 Z2523 121),Z3696⟩,⟨Z705,Z1765,(R Z2804 u86 86),Z3900⟩,⟨Z919,(R u57 Z2067 57),Z3105,Z4023⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4142 u51 51),(R u100 Z182 100),(R u100 Z182 100)⟩,(R (R Z1230 u86 86) u96 96),Z2358,Z3500⟩,⟨(R Z488 u78 78),(R Z1445 u96 96),(R (R Z2588 u116 116) u122 122),Z3757⟩,⟨(R u71 Z751 71),(R u37 Z1885 37),Z2872,Z3924⟩,⟨Z969,(R Z2143 u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4042⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4162,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 Z1274 121),(R u63 Z2401 63),Z3568⟩,⟨Z540,(R (R Z1601 u96 96) u127 127),Z2700,Z3827⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),(R u57 Z2924 57),(R Z3944 u12 12)⟩,⟨(R Z1021 u116 116),Z2207,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4083,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u22 Z1032 22),(R Z2219 u108 108),Z3307⟩,⟨(R u71 Z321 71),Z1288,(R Z2434 u127 127),Z3575⟩,⟨Z583,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R u101 Z2729 101),Z3837⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),(R u121 Z2935 121),(R Z3951 u12 12)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1141 7),(R u101 Z2304 101),Z3333⟩,⟨(R u71 Z366 71),Z1341,(R Z2482 u108 108),Z3635⟩,⟨(R (R Z647 u69 69) u78 78),(R Z1734 u36 36),(R u22 Z2771 22),Z3877⟩,⟨Z892,Z2031,(R u121 Z3041 121),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 (R u22 Z1193 22) 32),(R u14 Z2339 14),Z3424⟩,⟨(R u14 Z457 14),Z1424,Z2542,Z3715⟩,⟨(R u7 Z720 7),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2833,Z3907⟩,⟨Z945,(R u121 Z2100 121),(R u63 (R u57 Z3116 57) 63),Z4028⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4148 u51 51),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u57 Z1242 57),Z2372,Z3515⟩,⟨Z512,Z1475,Z2639,Z3763⟩,⟨(R u32 (R u14 Z772 14) 32),(R u101 Z1892 101),(R Z2885 u64 64),(R Z3929 u51 51)⟩,⟨Z977,(R (R Z2167 u108 108) u122 122),Z3198,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4087,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1073 u69 69) u86 86),Z2224,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u71 Z330 71),(R (R Z1312 u28 28) u58 58),Z2440,Z3591⟩,⟨(R Z594 u108 108),(R u37 (R u1 Z1666 1) 37),Z2753,Z3859⟩,⟨(R u22 Z865 22),(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121),(R (R Z3955 u12 12) u51 51)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),(R u101 Z2313 101),Z3341⟩,⟨(R u71 Z370 71),(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2487 u108 108),Z3663⟩,⟨(R u14 Z661 14),(R u100 Z1752 100),Z2784,Z3882⟩,⟨Z905,(R u100 Z2048 100),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4134,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 (R u22 Z1197 22) 32),(R u14 Z2344 14),Z3445⟩,⟨Z470,Z1434,Z2554,Z3724⟩,⟨(R u71 Z736 71),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2856 u127 127),Z3917⟩,⟨Z952,Z2117,(R u121 Z3136 121),Z4032⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4153 u51 51),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u57 Z1250 57),Z2382,Z3528⟩,⟨Z522,Z1499,(R Z2644 u116 116),Z3780⟩,⟨Z791,(R u101 Z1899 101),Z2905,Z3933⟩,⟨Z998,Z2171,(R Z3205 u122 122),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1089 22),(R (R Z2247 u12 12) u36 36),Z3320⟩,⟨Z334,Z1326,(R Z2458 u64 64),Z3614⟩,⟨(R Z598 u108 108),(R u101 (R u65 Z1692 65) 101),(R u22 Z2762 22),Z3863⟩,⟨(R u22 Z875 22),(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121),Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),(R u101 Z2322 101),Z3384⟩,⟨(R u1 Z401 1),Z1388,(R Z2511 u51 51),Z3679⟩,⟨(R (R u14 Z676 14) u30 30),Z1757,Z2796,(R Z3895 u12 12)⟩,⟨(R Z913 u86 86),Z2057,(R (R Z3101 u108 108) u122 122),Z4018⟩⟩,⟨⟨⟨Z153,Z4138,Z153,Z153⟩,Z1215,(R u14 Z2348 14),Z3455⟩,⟨Z482,(R Z1441 u96 96),(R Z2565 u58 58),Z3754⟩,⟨(R u71 Z746 71),(R u37 Z1879 37),Z2863,Z3921⟩,⟨Z964,(R Z2140 u58 58),(R u121 Z3150 121),Z4039⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4158 u51 51),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1268 121),Z2389,Z3563⟩,⟨Z529,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2660,Z3823⟩,⟨Z811,(R u37 Z1907 37),(R Z2910 u116 116),(R Z3940 u12 12)⟩,⟨(R Z1018 u116 116),(R Z2193 u59 59),(R Z3210 u122 122),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4095,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u37 Z2284 37),Z3326⟩,⟨(R u7 Z342 7),(R Z1337 u122 122),Z2475,Z3618⟩,⟨(R u14 Z609 14),Z1712,Z2767,Z3873⟩,⟨(R u22 Z881 22),Z2011,(R u121 Z3028 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2332,Z3390⟩,⟨Z436,Z1392,(R u121 Z2525 121),Z3707⟩,⟨(R u7 Z707 7),(R (R Z1788 u36 36) u51 51),Z2806,Z3903⟩,⟨Z922,(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),Z4024⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4143,(R u100 Z183 100),(R u100 Z183 100)⟩,(R (R Z1232 u86 86) u96 96),Z2361,Z3501⟩,⟨(R Z491 u78 78),(R Z1446 u96 96),(R (R Z2589 u116 116) u122 122),Z3758⟩,⟨Z754,(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64),Z3925⟩,⟨Z970,Z2150,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4043⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1276 121),Z2404,Z3569⟩,⟨Z541,(R (R Z1602 u96 96) u127 127),(R u37 Z2703 37),Z3828⟩,⟨(R u65 Z840 65),Z1931,(R u57 Z2925 57),(R Z3946 u12 12)⟩,⟨(R Z1022 u116 116),Z2213,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1049 u5 5),(R Z2220 u108 108),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u71 Z322 71),(R (R Z1309 u28 28) u30 30),Z2435,Z3578⟩,⟨Z584,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R u101 Z2734 101),Z3841⟩,⟨(R u65 Z853 65),(R u101 Z1937 101),(R u121 Z2936 121),(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1148 7),(R u101 Z2307 101),Z3335⟩,⟨(R u71 Z367 71),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2483 u108 108),Z3641⟩,⟨(R u14 Z653 14),(R u100 Z1749 100),(R u22 Z2773 22),Z3879⟩,⟨Z894,(R Z2032 u36 36),Z3052,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4129,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u22 Z1194 22),Z2341,Z3427⟩,⟨(R u14 Z458 14),Z1428,Z2545,Z3716⟩,⟨(R u7 Z723 7),(R (R u100 Z1866 100) u108 108),Z2836,Z3908⟩,⟨Z947,(R u121 Z2102 121),(R u63 (R u57 Z3117 57) 63),(R Z4029 u51 51)⟩⟩,⟨⟨⟨Z188,Z4149,Z188,Z188⟩,(R u57 Z1244 57),(R Z2377 u78 78),Z3519⟩,⟨(R Z514 u12 12),Z1495,(R Z2641 u116 116),Z3774⟩,⟨(R u14 Z773 14),(R u101 Z1895 101),Z2899,(R Z3930 u51 51)⟩,⟨(R Z992 u28 28),(R Z2168 u122 122),Z3199,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z1077 22),Z2226,Z3317⟩,⟨(R u71 Z331 71),(R (R Z1313 u30 30) u58 58),Z2442,Z3593⟩,⟨(R Z595 u108 108),(R u37 (R u1 Z1672 1) 37),Z2754,Z3860⟩,⟨Z866,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1165 71),(R u101 Z2316 101),Z3352⟩,⟨(R u1 Z389 1),Z1375,Z2488,Z3665⟩,⟨(R u14 Z663 14),(R u100 Z1753 100),Z2790,Z3883⟩,⟨Z906,(R u100 Z2054 100),(R (R (R Z3078 u28 28) u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4135 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 Z1199 32),(R u14 Z2345 14),Z3446⟩,⟨Z476,Z1435,Z2557,Z3726⟩,⟨(R u71 Z739 71),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2858 u127 127),Z3918⟩,⟨Z956,Z2130,(R u121 Z3137 121),Z4034⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),Z4154,(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,(R u57 Z1251 57),Z2383,Z3530⟩,⟨Z523,Z1533,(R Z2645 u116 116),Z3783⟩,⟨Z802,(R u101 Z1901 101),(R Z2906 u116 116),Z3934⟩,⟨Z1004,Z2177,(R Z3206 u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4092,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u22 Z1097 22) u30 30),(R (R Z2248 u12 12) u36 36),Z3321⟩,⟨(R u7 Z339 7),Z1328,(R Z2459 u64 64),Z3615⟩,⟨Z599,(R u101 (R u65 Z1698 65) 101),Z2764,Z3864⟩,⟨(R u22 Z877 22),(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121),Z3982⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2325,Z3385⟩,⟨Z410,Z1389,(R u121 Z2516 121),Z3689⟩,⟨(R (R u14 Z677 14) u30 30),Z1758,(R Z2802 u86 86),(R Z3896 u12 12)⟩,⟨(R Z915 u86 86),Z2061,(R (R (R Z3102 u108 108) u116 116) u122 122),Z4020⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4140,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1227,(R u14 Z2349 14),Z3458⟩,⟨Z486,(R Z1442 u96 96),(R Z2566 u58 58),Z3755⟩,⟨(R u71 Z748 71),(R u37 Z1880 37),Z2865,Z3922⟩,⟨Z966,(R Z2141 u58 58),Z3158,Z4040⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4159 u51 51),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u121 Z1270 121),(R u63 Z2392 63),Z3564⟩,⟨Z535,Z1590,Z2662,Z3824⟩,⟨(R u1 Z814 1),(R u37 Z1909 37),(R Z2911 u116 116),(R Z3942 u12 12)⟩,⟨(R Z1019 u116 116),(R Z2195 u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨Z35,Z4096,Z35,Z35⟩,(R u7 Z1132 7),(R u37 Z2285 37),Z3327⟩,⟨(R u7 Z344 7),(R Z1338 u122 122),Z2476,Z3619⟩,⟨(R Z625 u5 5),Z1729,(R u22 Z2768 22),Z3874⟩,⟨(R u22 Z882 22),Z2025,(R u121 Z3029 121),Z3988⟩⟩,⟨⟨⟨Z87,Z4125,Z87,Z87⟩,(R u32 (R u22 Z1184 22) 32),(R u14 Z2333 14),Z3395⟩,⟨Z440,Z1393,(R u121 Z2529 121),Z3708⟩,⟨(R u7 Z710 7),(R u100 Z1799 100),(R u63 Z2808 63),Z3904⟩,⟨(R Z940 u51 51),(R u57 Z2074 57),(R u57 Z3110 57),Z4025⟩⟩,⟨⟨⟨Z184,Z4144,Z184,Z184⟩,(R (R Z1234 u86 86) u96 96),Z2366,Z3505⟩,⟨Z493,Z1447,(R (R Z2591 u116 116) u122 122),Z3759⟩,⟨Z758,(R u101 Z1889 101),(R Z2881 u64 64),Z3926⟩,⟨Z971,Z2161,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4044⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4165,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1277 121),Z2409,Z3570⟩,⟨Z545,(R (R Z1603 u96 96) u127 127),(R u37 Z2710 37),Z3829⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R u57 Z2927 57),(R Z3947 u12 12)⟩,⟨Z1023,Z2214,Z3301,Z4063⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331718 ok2331718)
