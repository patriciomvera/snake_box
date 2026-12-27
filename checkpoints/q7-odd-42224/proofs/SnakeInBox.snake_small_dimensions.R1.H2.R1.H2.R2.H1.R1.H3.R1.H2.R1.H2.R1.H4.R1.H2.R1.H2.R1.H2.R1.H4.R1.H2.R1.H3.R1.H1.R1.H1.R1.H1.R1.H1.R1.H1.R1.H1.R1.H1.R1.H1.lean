import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 57349) (lf 57349)) (node (lf 56628540137507) (lf 12482895930) (lf 56628540137507) (lf 56628540137507)) (lf 98530627489893313900199942) (lf 13134568224772871192612)) (node (node (lf 139271) (lf 3359067) (lf 139271) (lf 139271)) (node (lf 90673421238059478307602444) (lf 15301640271) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 663631) (lf 15906726059)) (node (node (lf 84023517438318590189256710) (lf 11275395112) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 972895731106496662) (lf 1085498367650955440)) (node (node (lf 35736342700049) (lf 14228357204) (lf 35736342700049) (lf 35736342700049)) (lf 106115691405471) (lf 69825498701915) (lf 140203773386943))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 119311039013063) (lf 13208364209916567142438)) (node (node (lf 1695919) (lf 3391845) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 16107864148) (lf 4228259887) (lf 4228259887)) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 10805780631) (lf 14227767303) (lf 10805780631) (lf 10805780631)) (lf 34638307581975) (lf 136904298930377) (lf 16712007896)) (node (node (lf 123708011454617) (lf 11274936360) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588483047582) (lf 123710025162911) (lf 3449251))) (node (node (node (lf 188423) (lf 3211591) (lf 188423) (lf 188423)) (node (lf 1044931881915957412) (lf 14362894422) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 876635) (lf 1621353597059760200)) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 139653010145376) (lf 16040583343) (lf 16040583343)) (lf 5839151123) (lf 9298226494919463764140)) (node (node (lf 10805813403) (lf 17046683655) (lf 10805813403) (lf 10805813403)) (lf 94905178124557991190806554) (lf 16846151899) (lf 16980599003)) (node (node (lf 12013854883) (lf 109962706092076) (lf 12013854883) (lf 12013854883)) (lf 12953452704) (lf 123710025212121) (lf 3358995))) (node (node (node (lf 92918464454789) (lf 3457357) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167022243) (lf 13893173320) (lf 129205167022243) (lf 129205167022243)) (lf 6241755205) (lf 128108474212521)) (node (node (lf 1286297) (lf 3441021) (lf 1286297) (lf 1286297)) (lf 132504104607919) (lf 14564368581) (lf 8855513644349823500462)) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 139103053766869) (lf 139105000063196)) (node (node (lf 125905692565667) (lf 109963377180726) (lf 125905692565667) (lf 125905692565667)) (lf 55531042086981) (lf 6913024035) (lf 3178785)))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 100616656707747) (lf 123157785346106) (lf 100616656707747) (lf 100616656707747)) (lf 7896134315035445444742) (lf 130307766132901)) (node (node (lf 385031) (lf 3244383) (lf 385031) (lf 385031)) (node (lf 130303739125901) (lf 1966159) (lf 130303739125901) (lf 130303739125901)) (lf 1712335) (lf 9224444023324234498218)) (node (node (lf 118209782145171) (lf 12214919222) (lf 118209782145171) (lf 118209782145171)) (lf 1499315) (lf 119311441764553) (lf 1007667)) (node (node (lf 10625756950164884619280) (lf 15436316774) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 140200686117047) (lf 69825498701855) (lf 140203706269886))) (node (node (node (lf 4630814725) (lf 3277119) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 126456722931776) (lf 57727649128487) (lf 57727649128487)) (lf 7969930299079227113608) (lf 131407277777095)) (node (node (lf 2214731785) (lf 3539301) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (lf 123709085524113) (lf 132507057823949)) (node (node (lf 14563942553) (lf 15033171975) (lf 14563942553) (lf 14563942553)) (lf 1396149973036613654) (lf 8265118743802991411352) (lf 16712007896)) (node (node (lf 8265006124671624773784) (lf 123156577386536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356260897) (lf 140202699579551) (lf 3547567))) (node (node (node (lf 1237127) (lf 3408201) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 15302418532) (lf 1400875) (lf 1400875)) (lf 1794253) (lf 128108608659657)) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 138553766936676) (lf 35737416622121) (lf 35737416622121)) (lf 14430134419) (lf 61030076833839)) (node (node (lf 14832378013) (lf 94568200896536) (lf 14832378013) (lf 14832378013)) (lf 1126004372998078618) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 8338730055520019054755) (lf 117659287601196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 680003) (lf 123709622460577) (lf 3326231))) (node (node (node (lf 6198790635083801870468) (lf 3375445) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416811) (lf 125357748158536) (lf 59926672416811) (lf 59926672416811)) (lf 100344827939109294114897932) (lf 136904835670185)) (node (node (lf 1286277) (lf 3359103) (lf 1286277) (lf 1286277)) (lf 106114751766673) (lf 1540282755446358086) (lf 132507192107217)) (node (node (lf 12819112095) (lf 138548666662936) (lf 12819112095) (lf 12819112095)) (lf 69823350956079) (lf 123709890928797) (lf 16980476124)) (node (node (lf 15369314469) (lf 117659958689846) (lf 15369314469) (lf 15369314469)) (lf 117111747322053) (lf 15369789603) (lf 3506467)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 16644522042) (lf 127005338427555) (lf 127005338427555)) (lf 44535120453701) (lf 1062975421309026468)) (node (node (lf 1187975) (lf 3375457) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 16912449615) (lf 792728653582860428) (lf 792728653582860428)) (lf 1712209) (lf 68726792429645)) (node (node (lf 1253401) (lf 1597447) (lf 1253401) (lf 1253401)) (lf 12550856883) (lf 123709622509721) (lf 1666398938913718322)) (node (node (lf 106113677910169) (lf 17046929534) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309471) (lf 105784551419033653416149022) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128457) (lf 139650862661696) (lf 57727649128457) (lf 57727649128457)) (lf 8560262142083443753096) (lf 1044962122311188646)) (node (node (lf 5436088337) (lf 3457383) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 16644751446) (lf 11879702695) (lf 11879702695)) (lf 8265082710607389065360) (lf 132507057627309)) (node (node (lf 1270064574955216914) (lf 15435874311) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 104465887019158) (lf 6376104027) (lf 8389615707)) (node (node (lf 2617548835) (lf 16644374568) (lf 2617548835) (lf 2617548835)) (lf 1441187619047702560) (lf 1843297) (lf 3195149))) (node (node (node (lf 22541666164741) (lf 3539273) (lf 22541666164741) (lf 22541666164741)) (node (lf 58827831877675) (lf 1966275) (lf 58827831877675) (lf 58827831877675)) (lf 1794243) (lf 132506789404841)) (node (node (lf 1237139) (lf 3539315) (lf 1237139) (lf 1237139)) (node (lf 35737416572945) (lf 138553901154406) (lf 35737416572945) (lf 35737416572945)) (lf 1531274456545771588) (lf 13503584176538449985582)) (node (node (lf 2214846491) (lf 10201096216) (lf 2214846491) (lf 2214846491)) (lf 68723839311931) (lf 68725718605909) (lf 2072701)) (node (node (lf 55528357404707) (lf 16107536428) (lf 55528357404707) (lf 55528357404707)) (lf 1728707) (lf 1013431976714698912) (lf 3473689))) (node (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 138551887888456) (lf 33538393350157) (lf 33538393350157)) (lf 14027432077) (lf 7449976939)) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 122610110882003) (lf 132507057856721)) (node (node (lf 14966579355) (lf 12215091254) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 139103053717709) (lf 1720444884832075870)) (node (node (lf 15369281669) (lf 16107618358) (lf 15369281669) (lf 15369281669)) (lf 117111478853765) (lf 8634112179769926238370) (lf 3375401)))) (node (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 13087801408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12101532530700077023300) (lf 61029808136231)) (node (node (lf 1302663) (lf 3490145) (lf 1302663) (lf 1302663)) (node (lf 1062946280693858444) (lf 117661971955796) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12396576851988690042896) (lf 13429788191944845393964)) (node (node (lf 153933775577110) (lf 13422878792) (lf 153933775577110) (lf 153933775577110)) (lf 12550824083) (lf 123709622493385) (lf 1859795)) (node (node (lf 106113677893777) (lf 105564391079976) (lf 106113677893777) (lf 106113677893777)) (lf 140200551833775) (lf 123710025195735) (lf 3326211))) (node (node (node (lf 1613957) (lf 3522881) (lf 1613957) (lf 1613957)) (node (lf 10920940888539839889416) (lf 1695939) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 876621) (lf 57731273498697)) (node (node (lf 14026940557) (lf 3309933) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (lf 5839167571) (lf 139104127393965)) (node (node (lf 120409073885339) (lf 2031623) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 14967087323) (lf 8523833403)) (node (node (lf 11476967587) (lf 102266124582956) (lf 11476967587) (lf 11476967587)) (lf 12953567408) (lf 1585320401457348688) (lf 3244303))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082665643) (lf 16913031292) (lf 102816082665643) (lf 102816082665643)) (lf 1679437) (lf 132506789388489)) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 17047617662) (lf 106114751783085) (lf 106114751783085)) (lf 186923151433796) (lf 132507192058031)) (node (node (lf 2080595991) (lf 13892780056) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 68725718556749) (lf 1711436586065559612)) (node (node (lf 95119098552483) (lf 102266795671606) (lf 95119098552483) (lf 95119098552483)) (lf 55530505183301) (lf 6913040483) (lf 3244315))) (node (node (node (lf 112710479126669) (lf 3424599) (lf 112710479126669) (lf 112710479126669)) (node (lf 90671650296583557193433100) (lf 14362001487) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 15906611405) (lf 7449960491)) (node (node (lf 47830836387863) (lf 10201653272) (lf 47830836387863) (lf 47830836387863)) (lf 8855234388183685070992) (lf 122610110881943) (lf 1085498367919587536)) (node (node (lf 1318945) (lf 1597596) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 8265136760400524181660) (lf 14093884496544365527102)) (node (node (lf 56627600613411) (lf 105565599039546) (lf 56627600613411) (lf 56627600613411)) (lf 7822338331541218279556) (lf 59930162274341) (lf 3506473))))) (node (node (node (node (node (lf 155655) (lf 3391789) (lf 155655) (lf 155655)) (node (lf 56628540203047) (lf 13893058618) (lf 56628540203047) (lf 56628540203047)) (lf 98531217785703672605851654) (lf 13134568226422339960868)) (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 15302516836) (lf 97318390292645) (lf 97318390292645)) (lf 647239) (lf 16846282987)) (node (node (lf 84023517546408279781031942) (lf 11543085063) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691405331) (lf 999917878962077846) (lf 1085497268139327664)) (node (node (lf 53328528744465) (lf 14362574934) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117051) (lf 53332690034719) (lf 140204511707358))) (node (node (node (lf 4630585349) (lf 3195197) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 117660629778496) (lf 22542605918217) (lf 22542605918217)) (lf 128107132035271) (lf 13208364209366475784230)) (node (node (lf 927837191354318982) (lf 3424613) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 16644735060) (lf 7449485359) (lf 7449485359)) (lf 123709085556881) (lf 130307900350637)) (node (node (lf 14563877015) (lf 14228185172) (lf 14563877015) (lf 14563877015)) (lf 1396149973036711974) (lf 123709622395033) (lf 2040040)) (node (node (lf 123708011454609) (lf 13892911144) (lf 123708011454609) (lf 123708011454609)) (lf 9371806279240076607646) (lf 140202833862815) (lf 3482023))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (node (lf 1044928033423917192) (lf 15033172035) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12175328519692063703106) (lf 1621353596925313064)) (node (node (lf 14027071633) (lf 3309935) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 14430150867) (lf 9298240007367613317292)) (node (node (lf 10537361549) (lf 17046757502) (lf 10537361549) (lf 10537361549)) (lf 105015911211163) (lf 14967070875) (lf 16980598971)) (node (node (lf 15235080355) (lf 11543371820) (lf 15235080355) (lf 15235080355)) (lf 1597507) (lf 123710025179297) (lf 3211543))) (node (node (node (lf 110512261111941) (lf 3178833) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053937981860438178) (lf 116561655005256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7315497029) (lf 136905372803273)) (node (node (lf 14295474329) (lf 3473789) (lf 14295474329) (lf 14295474329)) (lf 106114751766697) (lf 990910679573217476) (lf 9372026984762365821102)) (node (node (lf 86441664369572614550798358) (lf 126454038577176) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211759) (lf 139103053766813) (lf 16980590828)) (node (node (lf 15369281699) (lf 12214460470) (lf 15369281699) (lf 15369281699)) (lf 46734412128261) (lf 7181459491) (lf 3359011)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 125356808634426) (lf 100617059377319) (lf 100617059377319)) (lf 8486430125394151096454) (lf 1062977070778040516)) (node (node (lf 647199) (lf 3277151) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 1966287) (lf 130304007577765) (lf 130304007577765)) (lf 1695943) (lf 1941613)) (node (node (lf 118209782210711) (lf 12482723847) (lf 118209782210711) (lf 118209782210711)) (lf 1532083) (lf 136903762043093) (lf 811091)) (node (node (lf 10625756967207516225552) (lf 1966236) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 140200686117039) (lf 69825364451415) (lf 1148555359906676926))) (node (node (node (lf 9592613182895642705925) (lf 3326271) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 57727112241161) (lf 16107700288) (lf 57727112241161) (lf 57727112241161)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 3288473609) (lf 3359079) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 125358687682646) (lf 7449468967) (lf 7449468967)) (lf 132505178546321) (lf 132507057823917)) (node (node (lf 972865490711134344) (lf 15033491552) (lf 972865490711134344) (lf 972865490711134344)) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 2056315)) (node (node (lf 8265006124671624741008) (lf 125355600674856) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356162593) (lf 8265145767599913156766) (lf 3383707))) (node (node (node (lf 1368199) (lf 3424585) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 15435874371) (lf 32438747504683) (lf 32438747504683)) (lf 1925325) (lf 128108608659625)) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 139653278580836) (lf 35737416605737) (lf 35737416605737)) (lf 14698569875) (lf 69826438324271)) (node (node (lf 14832345229) (lf 100065759117336) (lf 14832345229) (lf 14832345229)) (lf 1126004372998013082) (lf 1810525) (lf 16846250171)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (lf 811075) (lf 1013431976714764496) (lf 3375385))) (node (node (node (lf 7379382255801213173892) (lf 3391829) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 126457259802696) (lf 59926403964965) (lf 59926403964965)) (lf 14027432133) (lf 8855486620552901755048)) (node (node (lf 1745053) (lf 3383707) (lf 1745053) (lf 1745053)) (lf 132504104607917) (lf 1540282755446358038) (lf 132507192074449)) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (lf 69823350956063) (lf 139103322218701) (lf 2089087)) (node (node (lf 11611185285) (lf 123157516910646) (lf 11611185285) (lf 11611185285)) (lf 125907840344261) (lf 15772475619) (lf 3522851)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 138550948364346) (lf 127005875298467) (lf 127005875298467)) (lf 40136939708425) (lf 1062977070777794724)) (node (node (lf 1302673) (lf 3408225) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 16913129596) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 18143619768329) (lf 1105987) (lf 18143619768329) (lf 18143619768329)) (lf 12282388643) (lf 136903762043081) (lf 2056419)) (node (node (lf 123705863954585) (lf 94569274638376) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866551) (lf 105785658228184424664121374) (lf 3227907))) (node (node (node (lf 1155205) (lf 3440961) (lf 1155205) (lf 1155205)) (node (lf 10920688686960707141640) (lf 13422362691) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 647245) (lf 1071984270166769830)) (node (node (lf 5436219409) (lf 3506535) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 138552827412566) (lf 12819243183) (lf 12819243183)) (lf 8855378520966094717072) (lf 139104127590605)) (node (node (lf 102815008792731) (lf 15436144742) (lf 102815008792731) (lf 102815008792731)) (lf 100617260679318) (lf 6241869851) (lf 8389615675)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 1441187619047604256) (lf 53332690051153) (lf 3326221))) (node (node (node (lf 40133852209157) (lf 3162443) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994736874783114616866) (lf 2031683) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1925315) (lf 136904835915977)) (node (node (lf 1269907) (lf 3252619) (lf 1269907) (lf 1269907)) (node (lf 11215841098488869093392) (lf 139653412798566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 186923151433810) (lf 132507192090855)) (node (node (lf 2214846487) (lf 13087473688) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 53332555767885) (lf 68726792364093)) (node (node (lf 24741763391493) (lf 16644407340) (lf 24741763391493) (lf 24741763391493)) (lf 1859779) (lf 1013431976446263456) (lf 3490073))) (node (node (node (lf 24740152582149) (lf 3539285) (lf 24740152582149) (lf 24740152582149)) (node (lf 59927477755949) (lf 139651399532616) (lf 59927477755949) (lf 59927477755949)) (lf 14832738501) (lf 7315742819)) (node (node (lf 30238247673875) (lf 3506559) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 119311441748167) (lf 132507057856689)) (node (node (lf 12819095703) (lf 12483526714) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 121510330736797) (lf 1720444884832075838)) (node (node (lf 8412490009117514285188) (lf 16644489270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907571875973) (lf 1876069) (lf 3408169)))) (node (node (node (node (lf 873787397950718084) (lf 3359035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 109964048269376) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12101532526851584983048) (lf 13208364209916567371846)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 12396644407632502292496) (lf 132507057873125)) (node (node (lf 153933305790472) (lf 1695751) (lf 153933305790472) (lf 153933305790472)) (lf 1458340) (lf 136904298930389) (lf 1859763)) (node (node (lf 123705863938193) (lf 11274838056) (lf 123705863938193) (lf 123705863938193)) (lf 140200551833759) (lf 140202833862875) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 10920940892388331929608) (lf 14227767363) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 745551) (lf 57731273498665)) (node (node (lf 10805715081) (lf 3342701) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 16107962464) (lf 16040452267) (lf 16040452267)) (lf 6107603027) (lf 9298240007368016167084)) (node (node (lf 120409073868947) (lf 2031751) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665770) (lf 14832853203) (lf 8255266875)) (node (node (lf 12013838499) (lf 105564659515436) (lf 12013838499) (lf 12013838499)) (lf 12953567392) (lf 1585320401457348640) (lf 3260687))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431523) (lf 17046683715) (lf 102815948431523) (lf 102815948431523)) (lf 5436448837) (lf 132506789388457)) (node (node (lf 1253523) (lf 3375485) (lf 1253523) (lf 1253523)) (node (lf 132503030849709) (lf 16913465468) (lf 132503030849709) (lf 132503030849709)) (lf 119311307530437) (lf 140203907735727)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 35738356244535) (lf 123709890978005) (lf 14020088513050138345532)) (node (node (lf 11342749859) (lf 105565330604086) (lf 11342749859) (lf 11342749859)) (lf 55531042054213) (lf 7181475939) (lf 3277083))) (node (node (node (lf 95118293049477) (lf 3473751) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 14362992726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15906480269) (lf 7181459499)) (node (node (lf 47832447000599) (lf 1277959) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497287824) (lf 119311441649815) (lf 1085498367919587504)) (node (node (lf 35736342749209) (lf 13423050824) (lf 35736342749209) (lf 35736342749209)) (lf 96114251522628260181950494) (lf 9298154428528259072156) (lf 140204578824415)) (node (node (lf 30239724216359) (lf 12482797626) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172895966150788) (lf 13134568226422340206660) (lf 3522857))))) (node (node (node (node (node (lf 286727) (lf 3457325) (lf 286727) (lf 286727)) (node (lf 88858040197222780681601030) (lf 116560715481146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 98531217821735768159698950) (lf 130307766132963)) (node (node (lf 385041) (lf 3162463) (lf 385041) (lf 385041)) (node (lf 130304007577771) (lf 15435874383) (lf 130304007577771) (lf 130304007577771)) (lf 778319) (lf 16040943787)) (node (node (lf 118209782161559) (lf 11543830572) (lf 118209782161559) (lf 118209782161559)) (lf 3959840803) (lf 999917328870719638) (lf 1007715)) (node (node (lf 53330676293657) (lf 15033663584) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372719) (lf 69825498701911) (lf 140204511707326))) (node (node (node (lf 2483134469) (lf 3277117) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 123158187999296) (lf 57727112241189) (lf 57727112241189)) (lf 128107668906183) (lf 131407277777123)) (node (node (lf 1187857) (lf 3457381) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 132505178579089) (lf 139104127639725)) (node (node (lf 119307817394327) (lf 14362001415) (lf 119307817394327) (lf 119307817394327)) (lf 1396149973036711958) (lf 136904298930329) (lf 2040024)) (node (node (lf 7084274890716363292816) (lf 116559507521576) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1581121) (lf 140202699612375) (lf 3514795))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (node (lf 1044931881915957384) (lf 15033983072) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1695949) (lf 132506789404901)) (node (node (lf 14027202705) (lf 3342703) (lf 14027202705) (lf 14027202705)) (node (lf 26941189365801) (lf 16107995236) (lf 26941189365801) (lf 26941189365801)) (lf 14295916691) (lf 1957999)) (node (node (lf 14832345243) (lf 10470227992) (lf 14832345243) (lf 14832345243)) (lf 855786745484361882) (lf 14698569883) (lf 17114816747)) (node (node (lf 12013887651) (lf 13892943916) (lf 12013887651) (lf 12013887651)) (lf 565315) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 110511187435657) (lf 3211601) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944579064422562) (lf 117661166649416) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5167947789) (lf 136905372803241)) (node (node (lf 1253509) (lf 3506557) (lf 1253509) (lf 1253509)) (lf 97318390276241) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 10805829787) (lf 16107372568) (lf 10805829787) (lf 10805829787)) (lf 35738356211743) (lf 123709890928845) (lf 16980590812)) (node (node (lf 11611218085) (lf 13893025846) (lf 11611218085) (lf 11611218085)) (lf 55531042021381) (lf 15504023779) (lf 3391779)))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 126456320278586) (lf 127005338443943) (lf 127005338443943)) (lf 8486466157489704943750) (lf 1062977070778040484)) (node (node (lf 647215) (lf 3318163) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 2031695) (lf 130304007577741) (lf 130304007577741)) (lf 1827023) (lf 68726792478821)) (node (node (lf 6715326495144419672198) (lf 12483354682) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466531) (lf 123709622509769) (lf 811059)) (node (node (lf 106113677910173) (lf 2031772) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117023) (lf 52232909938719) (lf 3187075))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 16644571200) (lf 26940786647049) (lf 26940786647049)) (lf 8560262138234951729288) (lf 1071984270166999238)) (node (node (lf 5435957257) (lf 3408231) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 126458199326806) (lf 7449600047) (lf 7449600047)) (lf 132506252353681) (lf 139104396091597)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 9150593986187708924056) (lf 8523849851)) (node (node (lf 8265006124671490523280) (lf 126455112319016) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11806208975238779502624) (lf 9371954918371161129118) (lf 3178761))) (node (node (node (lf 1630343) (lf 3457353) (lf 1630343) (lf 1630343)) (node (lf 32438613270563) (lf 15436636262) (lf 32438613270563) (lf 32438613270563)) (lf 1794255) (lf 136905372803303)) (node (node (lf 3422740499) (lf 3424627) (lf 3422740499) (lf 3422740499)) (node (lf 26941055115281) (lf 16108011622) (lf 26941055115281) (lf 26941055115281)) (lf 8043744303020015894674) (lf 69826438291503)) (node (node (lf 990879889489084556) (lf 102264782405656) (lf 990879889489084556) (lf 990879889489084556)) (lf 1126002723126591642) (lf 53332555817045) (lf 16846119099)) (node (node (lf 24741763391523) (lf 125355869110316) (lf 24741763391523) (lf 24741763391523)) (lf 1614019) (lf 8302034753247350751392) (lf 3408153))) (node (node (node (lf 7379454313395251101828) (lf 3424597) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538393350181) (lf 16107765832) (lf 33538393350181) (lf 33538393350181)) (lf 14832771277) (lf 9150634525732254580904)) (node (node (lf 1745029) (lf 3408255) (lf 1745029) (lf 1745029)) (lf 132503030833297) (lf 1540278906820018198) (lf 132507192074417)) (node (node (lf 10671579287) (lf 11275567144) (lf 10671579287) (lf 10671579287)) (lf 34638576148527) (lf 123709890863261) (lf 69827243663455)) (node (node (lf 15369347237) (lf 125356540198966) (lf 15369347237) (lf 15369347237)) (lf 112713432342661) (lf 15504007331) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 139650460008506) (lf 127005875364007) (lf 127005875364007)) (lf 57729796874309) (lf 1892455)) (node (node (lf 1433745) (lf 3440993) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 17046683727) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53331750395921) (lf 68726792233005)) (node (node (lf 1261025489527685128) (lf 1597575) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12282388627) (lf 119311441666201) (lf 2056403)) (node (node (lf 123708011454623) (lf 100066832859176) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866543) (lf 105785658228184424395685918) (lf 3252619))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 13423370312) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 630851) (lf 1071983720075411622)) (node (node (lf 10805715085) (lf 3539303) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (lf 8855446076609906966672) (lf 139104127590573)) (node (node (lf 120407194837147) (lf 1966087) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 6376087579) (lf 8523833451)) (node (node (lf 87650737709102135901454371) (lf 139649252048936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441187618913386528) (lf 53332689952801) (lf 3162383))) (node (node (node (lf 40134925950981) (lf 3195211) (lf 40134925950981) (lf 40134925950981)) (node (lf 10994736881380318609451) (lf 2031811) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1925339) (lf 136904835915945)) (node (node (lf 1728659) (lf 3449251) (lf 1728659) (lf 1728659)) (node (lf 11215908654132681342992) (lf 2031856) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 186922681647172) (lf 140203907735787)) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 68725987057749) (lf 1711436586065690716)) (node (node (lf 55528357437477) (lf 138550008840236) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 1013430876934635680) (lf 3522841))) (node (node (node (lf 1207006482650996740) (lf 3359063) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 59926672416781) (lf 14227767375) (lf 59926672416781) (lf 59926672416781)) (lf 15906480325) (lf 7315742763)) (node (node (lf 47830433718291) (lf 3539327) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 119311441748119) (lf 132507057660081)) (node (node (lf 14966579351) (lf 12886179904) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 139103053717661) (lf 1720444884831944766)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 57731139264581) (lf 3424553)))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 12885549120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12101532530700077023240) (lf 13208364209916567371814)) (node (node (lf 1433759) (lf 3539297) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 123709085556937) (lf 139104396091627)) (node (node (lf 1261025489527685128) (lf 1105999) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1499191) (lf 136903762026697) (lf 1728691)) (node (node (lf 123708011454621) (lf 13087604776) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 123710025195679) (lf 3391749))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331913224) (lf 14228676692) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 876623) (lf 57731273269289)) (node (node (lf 11879456905) (lf 3211631) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 16644833376) (lf 12819226791) (lf 12819226791)) (lf 5704933395) (lf 8855504637150434525356)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 16846135515) (lf 17114833147)) (node (node (lf 15235063971) (lf 11543273516) (lf 15235063971) (lf 15235063971)) (lf 106115624206496) (lf 1585320401457250336) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 17047249022) (lf 129205167038635) (lf 129205167038635)) (lf 6241787981) (lf 136904835899593)) (node (node (lf 1286291) (lf 3391869) (lf 1286291) (lf 1286291)) (node (lf 106114751783081) (lf 17047683198) (lf 106114751783081) (lf 106114751783081)) (lf 14564368595) (lf 140203773485287)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 139103322218715) (lf 1711436585126035516)) (node (node (lf 125905424130211) (lf 12214362166) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692805) (lf 6778806307) (lf 3326235))) (node (node (node (lf 112711552966797) (lf 3490135) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 15033172047) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8707854109071898083468) (lf 16040960235)) (node (node (lf 47832446984211) (lf 1278087) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 999917878962176198) (lf 8892402629997261095088)) (node (node (lf 53328528793625) (lf 1278031) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405495) (lf 1826911) (lf 140204578824383)) (node (node (lf 56628003282983) (lf 13087752250) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 13134568226422340206628) (lf 3195179))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 117660227125306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023060679) (lf 128108474425509)) (node (node (lf 647185) (lf 3211615) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 15436734566) (lf 130303739125925) (lf 130303739125925)) (lf 909391) (lf 15772442795)) (node (node (lf 118208171532435) (lf 12214255623) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 123709622509781) (lf 1007699)) (node (node (lf 53330676293649) (lf 15302099044) (lf 53330676293649) (lf 53330676293649)) (lf 106115691372703) (lf 53332690001951) (lf 140204511576254))) (node (node (node (lf 4630618117) (lf 3326269) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 125357211287616) (lf 26940786663433) (lf 26940786663433)) (lf 8560262142083443769540) (lf 128108608643239)) (node (node (lf 1140957193) (lf 3506533) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 10805780617) (lf 14362402902) (lf 10805780617) (lf 10805780617)) (lf 1396146124410372118) (lf 136903761928345) (lf 16712007896)) (node (node (lf 8264866511433774596240) (lf 117659019165736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356260913) (lf 140202699612319) (lf 3522821))) (node (node (node (lf 1122439) (lf 3375433) (lf 1122439) (lf 1122439)) (node (lf 1044931881915941000) (lf 15301640259) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1679555) (lf 136904835916005)) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 16644866148) (lf 35737416622125) (lf 35737416622125)) (lf 14698602707) (lf 69826438324327)) (node (node (lf 10805813389) (lf 92369177608216) (lf 10805813389) (lf 10805813389)) (lf 1126004372998078634) (lf 16846119067) (lf 17114816731)) (node (node (lf 15235113123) (lf 116559775957036) (lf 15235113123) (lf 15235113123)) (lf 581699) (lf 123709890961569) (lf 3277079))) (node (node (node (lf 110512261177481) (lf 3342673) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 123158724870216) (lf 1417261) (lf 1417261)) (lf 7315628109) (lf 132506789159081)) (node (node (lf 1745049) (lf 3539325) (lf 1745049) (lf 1745049)) (lf 132503030833321) (lf 52232641372183) (lf 132507192107241)) (node (node (lf 10805829783) (lf 16644243480) (lf 10805829783) (lf 10805829783)) (lf 69823350956087) (lf 139103322218709) (lf 139105000063196)) (node (node (lf 11342749829) (lf 116560447045686) (lf 11342749829) (lf 11342749829)) (lf 97926681079912863791333380) (lf 15772459235) (lf 3424547)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 16107651130) (lf 127005875314855) (lf 127005875314855)) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 9961593105864873607174) (lf 3342687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 130303739076749) (lf 2031823) (lf 130303739076749) (lf 130303739076749)) (lf 1958095) (lf 68726792478765)) (node (node (lf 7895918115861830975622) (lf 12886007872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466515) (lf 136904298930391) (lf 679987)) (node (node (lf 123705863954589) (lf 16912711804) (lf 123705863954589) (lf 123705863954589)) (lf 105015911309487) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 138551351017536) (lf 57727112224777) (lf 57727112224777)) (lf 8560262142083443769480) (lf 1071984270166999206)) (node (node (lf 3288604689) (lf 3424615) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169894) (lf 16107880534) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8855446076609906966728) (lf 139104396091565)) (node (node (lf 1270046982769172498) (lf 15301927012) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 104465887019174) (lf 1794139) (lf 8389615723)) (node (node (lf 1335331) (lf 16107503656) (lf 1335331) (lf 1335331)) (lf 1441187619047702576) (lf 9371950412022486253726) (lf 3178765))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 58826892337187) (lf 1966147) (lf 58826892337187) (lf 58826892337187)) (lf 1925327) (lf 132506789404873)) (node (node (lf 10109185075051814371347) (lf 3473779) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 35737416605713) (lf 16644882534) (lf 35737416605713) (lf 35737416605713)) (lf 1744981) (lf 13503516619794991923246)) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (lf 35738222026797) (lf 68725987057755) (lf 9372081034554964132026)) (node (node (lf 55528088969251) (lf 126455380754476) (lf 55528088969251) (lf 55528088969251)) (lf 1630403) (lf 1013431976714764448) (lf 3424537))) (node (node (node (lf 7379454317793297612932) (lf 3473749) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416805) (lf 16644636744) (lf 59926672416805) (lf 59926672416805)) (lf 15906513101) (lf 1925227)) (node (node (lf 954848893111255172) (lf 3441023) (lf 954848893111255172) (lf 954848893111255172)) (lf 106114751733905) (lf 1540282755446259734) (lf 132507191877809)) (node (node (lf 12819095707) (lf 11544002604) (lf 12819095707) (lf 12819095707)) (lf 34638576148511) (lf 139103322218653) (lf 69826438225983)) (node (node (lf 125905692565637) (lf 126456051843126) (lf 125905692565637) (lf 125905692565637)) (lf 125908377215173) (lf 15772442787) (lf 3326247)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 12885450816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 44535120437257) (lf 61029942616103)) (node (node (lf 1695889) (lf 3473761) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 17047347326) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750363153) (lf 13429720636300764741676)) (node (node (lf 1261025489527685128) (lf 13422362631) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550824099) (lf 136903762043033) (lf 2056371)) (node (node (lf 106113677893785) (lf 102265856147496) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 105785658223678075989245982) (lf 3285391))) (node (node (node (lf 1351813) (lf 3506497) (lf 1351813) (lf 1351813)) (node (lf 89464347790445215167578120) (lf 1597519) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 745549) (lf 1908841)) (node (node (lf 11879456909) (lf 3228009) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (lf 1728595) (lf 130307497500845)) (node (node (lf 102814874558611) (lf 1966215) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 8523833435)) (node (node (lf 11208532131) (lf 100067101294636) (lf 11208532131) (lf 11208532131)) (lf 106115624206496) (lf 53332555735073) (lf 3211535))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380318601250) (lf 16912449603) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1053962173398220994) (lf 136905372803301)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 16913399932) (lf 97318524526761) (lf 97318524526761)) (lf 1531274456545771588) (lf 140203907735783)) (node (node (lf 6375612447) (lf 10201194520) (lf 6375612447) (lf 6375612447)) (lf 1423205656064114732) (lf 68725987057741) (lf 1711436586065690684)) (node (node (lf 55528088969221) (lf 139649520484396) (lf 55528088969221) (lf 55528088969221)) (lf 46734412161093) (lf 1859683) (lf 3195163))) (node (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723173) (lf 14228774996) (lf 59927477723173) (lf 59927477723173)) (lf 13758931085) (lf 7449960547)) (node (node (lf 30238650343447) (lf 10200743943) (lf 30238650343447) (lf 30238650343447)) (lf 7084346957107568115856) (lf 122610110881991) (lf 132506789224625)) (node (node (lf 14966841503) (lf 1278019) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 139103053652125) (lf 1720444884026638398)) (node (node (lf 30239321546787) (lf 139650191573046) (lf 30239321546787) (lf 30239321546787)) (lf 125908377182341) (lf 59930430971973) (lf 3457321)))) (node (node (node (node (lf 872488965) (lf 3440955) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 13893107776) (lf 1384489) (lf 1384489)) (lf 12101532530700077006856) (lf 13208337187768711561254)) (node (node (lf 1695903) (lf 3375461) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 132505178579145) (lf 132507057873069)) (node (node (lf 153933775577096) (lf 1695879) (lf 153933775577096) (lf 153933775577096)) (lf 34638307680279) (lf 136903762026649) (lf 137454121795762)) (node (node (lf 106113677861009) (lf 109962437656616) (lf 106113677861009) (lf 106113677861009)) (lf 9371810785588751483038) (lf 140202833862871) (lf 3416479))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 792726454291169416) (lf 14362001475) (lf 792726454291169416) (lf 792726454291169416)) (lf 876611) (lf 57731139051561)) (node (node (lf 14026940553) (lf 3260783) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 138553498501216) (lf 16040452263) (lf 16040452263)) (lf 6107619411) (lf 9298240007368015970476)) (node (node (lf 981886983952621714) (lf 16912539772) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550600218) (lf 14832853147) (lf 16980599019)) (node (node (lf 11476983971) (lf 13087637548) (lf 11476983971) (lf 11476983971)) (lf 106115624206496) (lf 1585320401323032608) (lf 3326223))) (node (node (node (lf 79791760605864921497911300) (lf 3391821) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082649251) (lf 13422420040) (lf 102816082649251) (lf 102816082649251)) (lf 7315529805) (lf 136904835899561)) (node (node (lf 1745043) (lf 3416479) (lf 1745043) (lf 1745043)) (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (lf 14832836821) (lf 140203773452463)) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 123709890977949) (lf 139105067180253)) (node (node (lf 11611185315) (lf 13087719478) (lf 11611185315) (lf 11611185315)) (lf 55530236715013) (lf 7181492323) (lf 3522847))) (node (node (node (lf 918828891648401540) (lf 3539287) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238057828838834188) (lf 15034081376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1695823) (lf 15906726115)) (node (node (lf 47832447049751) (lf 11274616839) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 999917878962176150) (lf 1085498367919390896)) (node (node (lf 53330676293663) (lf 1695900) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405487) (lf 53332690034775) (lf 140204578693311)) (node (node (lf 56628540153895) (lf 109963645616186) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 13134550210374361710628) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fc31e8238978b2f0c3b184731789307e32b8722983b06145ab875690eb23ac43a4c1b81a614fc09e4c1986160c6a60bc08f06f630563dd88c11051304e0b580c1014530462cc84c709f9303e1b383ae981b2c4446d42df85be028a605c5e70c1530263898784974b1cf45d24c0785ea0b840514c058956028a429c0c1056a028a3c6c78d10a6110a601c72d0ead2f0e3b487650d3a1ab45e141ad880e2e8c38c8630835306a404981ac980302ac05483b297ff19c433b85fa97fb05c42a185ac97f712e42754bf9883602b420c4bf78bb218725fac73906752fce384877497e32384436c8d510d92fbe1b8832497bf1c243ac439197be028c099839106912f7e12c8bde97db12ec2a884d697d7101c2824be992b62f9e075894497cb15bc3b24be38bd218325f0c85508852f7e1c7834697bb0d3c5094bdb957e0d544e54bd9872a0e5c0514bd78b3e1e1a5eac71509fd2f4e12d834c97a31d0c3a48ade8f371f24221879b10b92e4e1bf8b92979f16143ba42d785ae028a5e6c39306612f2e3348bb89793198c3904bc7893a17525e2c73f17871d0422b4bc18eea2efe5a888da977b0e2c1c680a29777096c1494bb98a4e1ca25dbc5e50c152ed60f686b50c192ece0ef831a97631a2c37e4baf8bca183a5d6c6a70c192eae1cd8330975307a418d4ba78e7a1d825d2c6d70f092e8e203850097431cb43498756973f1c1c3ac4b8b85022e2c3ab4b9d918e238a5cdc3ef0c1d2e660d0852502552e5e1c48784972b0f341e7842c97270e040514b91914a231c4374b8f856605a40514b8d8912122c2174b8b91c62016463880497130b740514b8791be22825c2c1db06352e0e186831a97031abc3b14b7f885e10b423583fa8f431e8444a4b7d897213523ebc8d90fad200e46f880296a72d4c4354b7b85c6079411f4b798d6a1d8a3fec8d90ff92dde3348728947b28f400d4b75924629dc05148a391aa228a4fec9fd121a006a5b9c2f104892dc6178870096df191c3904b1586b62c525b6cb5111212dae58887f096d305c409e4b678a161c92407c80f11d61f2a5b2c08f08861edc5b1c8d910a92d86197833302e6043a26dc71909b6183a5afc6570e412d762ba876496b71cf43b14b598c8e1c8a5abcb2d07692d5641b88999136226246ec5bb11ba2d4e46f8892967b130c28048e98ee62cf447448af91aa22ba40cc7a910312d4647588e8969f22bc46a88ee969b0c241984b4b8e861c7a455c8ab0c392d260b680d702192d1e477881391aa204a5a2c8ef1687235443c4b418d161d8a59fc18507652cf6475882e9673130c27e4b2391be1f32464c7110eb2232447588da894b129431b872314dd1eb64648710894b1294537405f811e017c3da88d70f592bfe42287bf811e1e6c3df479f85d60ef23c8c1950346028a252c79113c22bfc53887830dae29ac48c8a61146a102c36a86db0d8a1e1c1ac84a514360e0c4ff82ff0f3d21c632b8b228f3f2c24391899f0cae07fc53485d90c3a22c43d18815064512961ac891914c221c44aa8b09133e07fc59c87ab10d2129432b8a690bb2187445887a3102a0c8c194870f05fe03c407d89ff14ca0e5c281850b0f3d12961ac887112aa2c244cf8b390f56236c434882f0fe207fc39084a5102a1e8c458861d0bae1c2c2ec8a69165627041aa82cb165208d453381cb0a36183c5318b3b87aa1352595c6ab03da1832252c3590e4224645308a3506460ca438482ff01e203ec4ff8a65072e1414285850f0146131c5318a671656115c0c284a50eaa0ecc34582c30e052ce640788ab15d121c6438872296471aac306487186b2246453086570cca29a44cf85d903fe187445588b10f561e8c434881506461c3c17f89ff072e2c943cfc0a314c62cac269479195fe29c43c186d714d6246453086d50db61b143c3835907120e4c1cd8a1b13fe028c399835114de1e444388a670eb223743cf883116462ca60c283b090e324645308b2914c228d459c84570abe25ea3d2c7a510e12ce62b6897a966f2c244cf4b3585320a540dc8264966306145984b33965a0ec2598c3b1165f1d64596c831164f237c46e4791964e2cac53180a506a21ccc1d8882f106220dc3d5879f0f4a22ac46e889914be28cc48b872316121c9432b899f0a36142c5348a6714ca17642a785570eae187434681fd0886214c42a878d0f22218c3db8499011e161c2de4b2b8a962464530855514ce2ca64bd8af1163d2c9e2a58179163e299c0c2855512aa298c592c51f0e492c8e4aa8b2181c225ea58fc4ad0ba12c76075897a95ff1e0c3b286d514c228d457f4b1b8bb207540ff85fd0c3a2c6644f8b1791d622aa58ac2cb03fe0eb41918b13905e2c46475880e961f006c10c80d106652c36005801503e52c2e0de85f0961319943914b0791aa20ca582c007011e1e3c46c87b68f2b001c3c9c7950f252c0e46388a49603131c28248398f5220e257fcae512f52bf646f886a95f7024c04a839c95f315743b24af7800e110c3c988d310ad15ee22a857a95eb12b417987008f33001c3cd87989017203c19242d3811e0b4c3da88d710152bce0f2831a86870d0c14a4af18336063c0514aef8ca2083c1224aed93fe282c5028aeb87b61342229c45300352ba60ff861d0e1a0c8a573c0fb09d92b962b1857708ad2b8e07f858706ca2b86275870f0649) (ReplayFast.packedGroup 6 0x234c3e2484391a6210a42fc8d917c1001e46c80069047236441147b191b21ec23dac8d70f6920ee46b8884836b20ec0da41639076058a015c83b00551fee41d87fa900f20ec40347e991aa1fa23dec8d50f79212e46a884a8fcf237c3f347e391be1f8a3dcc8df0f711e7646f879c903b237c40e47e591361f9242dc89b10f9213e44d884e88d3231c234484d918e22c2404c8c7109914de4758536855f23ac15747c191d61f02067c8eb019d1c4646787108fd7234438847e9919a1c423f3c8cb0e2114de44085368fcb220c29b446990c211a23f1c85f08d1110e42d8442855f202415741b58fd606d23efc7e903691f063f181b48f7b1f9c0da47b98fca06d20b1c7df02c5033e3e080ce811f1ef404747b58f6a023a3d3c7b9011d00ae3d3802a8f3b1e740154cd599d633da648ccd519b12c3e00b8b0e978b0104648439186220e4242ac48710a92e561e68bc4962b0d3c58a4b7f972a2dfa58dc63b1635017e01f805e99d70bac67541ad8a2606b25f7c2ff17dd08160218204840f010c10346d1890e1b4224cc48109310f9e1e283e68d9f121c3674597890a165a2c8c4850b21164e2428592880b01142024403808a100a200c0450801126e240849a8b2b12142ca41038082040a080c0410201331e2478cc698130e4c6044853891e214a609c48d1825345e1868bb287f30f341fc406d808e01b2034c04700d101ae023806a8967122425944b1891212c225ac489096912be24484ae821f0124087410d8092043210dc04b0435086602582188dc3123c37042178096085a10ec04b043916b624685ac899b0f4426646e3891e1b8a585c3d3161517c61e985f08b5f12342d745ab891a16aa206c3cf081910261e784088dcb123c372440b879e102a037c04700dd331615d8cc4824f011c0934c1b828a306a5fec48d17f92d260248b489a2b0e241df4d1399261d62688c59f0b9d343e203862c9a1b12e407d84ea8f771eec0474c098e921e2a5b1cc0906f11e3e2c8844316c6221a003c78f000d342e1ed841a9a1307fc11c48219076208240dc8eb10352e3e0608b8e8f5b042419842ed91d61eb216dc2ed05b6028a683c25b068d1f663a583468f2704c400387930fb1215622186cf10aa236445e4d058afa13f2681c10b0661340638b878699ff14f429c87869917322c3ac4cfd9996028c188832d8092012c1964ccb9406332a236c46d08f21bfa67dc6ab0c2533de67b8cea9143237c450860299f3163c2c58b6499ef1d241c182e1180e04cc1a28349062e33143c24cf599ea023a208c5b9082213a267ac7b511ae1f82679c09501260e8a678c6dd0f0933be24684890ba5305639687589813305404747bb91821eea1a5c6d7181232e21a2c34b0e2e0d12676c53d0a7e0d22670ca09142a16145034cd999b233821fdc3cd07f533ae1c183bc99d3193c36b8700915723ac4554ce7902a1b1446388b10c39339636a869f0dfd2f562cf850d17aa1e1a671c4b909a53386380870308f219f422b4cdf8a7614e427e4cdd88e611b42134cdb870e0e140514cd9879a0f3c2134b8985de2e2266bc3990736028a2bdc44b0af5335624784890e01334e3ac870709a1334625c84ec999f1a4c5624ccd8cb2182a665c90d01453326078857d09fd331e2f285e70dc9331634282629987076412d82908aff12fc2bf84e8998323843aa4cbf8e5a1dd241fc8d3107d32f607884ec997703cc08d4cb98dae18b265bc5ed0e3d32d620c84e9196721d442348798b761e863d0887899631ab43b04127817600b4093806a995f1994394485d90ba110a589cb13076132b60fa83369957047461883b49953176431d8c2318be17f2653c4970839329634286fc97e332745f88758994722542df4ca1914a17f264fc4b907b613545c885fa993b15542694c9b86b60bfc1d68c999626320a64bc663192b14843944c938e0e134a648c0f701e62c12614c351185121ae435841b11be2122647c1f5066531661ed8c58991b1d6c645cbf109a532262878724990f07e430f4c8584122d82641c0fb064932061ff861e98ff0ba416c80a2973b1d54452cb9d11491f3e46a87ce8fab047c3d4c7a90fa91ede3db808e978703ac4c84ae58e7a297454b873f13222b945e1480b82e204fa3d5c7ab01f6202a63ec6530e411fde03e82968f471e8c3fb4c7b841e0cba63cc1b716c12c3e38b801501a22c3c19982bd06612f0e5e18ad898ef11bc236876898eb2c1c11e47f591aa1fd2639c6450c1931c617f835b03fe30ac5b5823a98df0ecc583cb070fe931b6583884a98d717fc634cb9109a9319e084833290af215c2214c6581c22642631c7f7118e1f42591cb2310d531863018c5f970e1fca62ec4b909a1316e0e5831a98b317642fd4c57830a046261bc0d7186d31562ff870b09a9314e1ed8b7c98a30f6c26c4c4f820a0cc2626c5170e49312e2908c498cba1c82623c05d023d31162928724988704b40bc814c9883192c3064c3f84120cba61ec1d3047921661a783ae8f2f110c3cb8858987701f414c4c39856e06fc1324c3782da04fa3e9c89b0fa530d61f9860e98670ccc19780f106b204641d68c31960e1f3a617c309066530b62f284070c9218c20d6c653035930ae0ff832297832f043ab4c298e660d6c3ab8b2d075d309e0208043064d30963828756984718ec0ff82349843)) (q (ReplayFast.packedGroup 6 0x2fbc07b8c2b19060b441148d3317c2342a6a7c8090fa134f640988ef06b61ce43ba8773162220bc40b87d31022207417f8969152224f40c285890b020ecc16882c9011e1eec3ff87db1a7a0d0433c8253035e2c5606e88d28f272c543c94d2d940623a46964d4d81ba22026a5cd171a85352668b80dd11a9351e68b8d4581ba231a6a1c0dd003534f609880f30231342e08f83dd0fa2202420d4c9b8c7e342a58ac765149b1da439f87410d721abc54588e91516005c00c801a91d31d943b4873f0e821ae4007479391d203a43c9487d86b621644178b5110362c443b2887d15c91e4e4b988e9003a25144b78a4d0f262b943b0835b05fe21644178b111856320c3908c9b162a0d6c42c88330f9e26140c28c9f988e25ea64dc5d50b9e1bc456c859f155d1e4e1ad8859105e2d4440d8b1105fe2c3c5f78c2701e603dc4bb879291d3326c4748445012e027c226807f17fb053406e813e91d323a43b287690e7e1d0469586ad141d23a6474894912a223dc1ad8859105e2d4440d8b11069e0bfc3b287690e562b943458bfd17de327c065815903a61e4a474cd3d11d135063268722947b0614623487d86b628f417f8c2b0e722fbc3b9877501e603dc43e4d3d86b61d943b487130e561cfc3a08ae51a7a2c4441788591a7e1ab469d4d3f802e00644424d3d86b60bfc6418c2b17de0c8c07980f703ea07ec69e89c9139e143c4e581851a82144c69d8d3f1381350632686ad0c62005c00c83ce9a7f20cc3e78c469a7b2164417881b16a21dcc43e877491d334f44748905121a0b2c1a782ff06b60ebc4178b11185624cc52489369a7b25244a682cb069e0bfc1ad83af105e2c4461589630eca1da45b7872b0d1625840ea8c9e90fb1ce41a78bfd17ea14d412881310fb621f43674d3b90b2274269bcc5f0479327e165834f17fa0ebc0968831029a200c038828097fb0b2c1a783af067a207441848e991d234da5e3cb11185523a618e87650ed21c4c38a872b0e7a1cfc3a08ae50e420d9c31b8bc711d227fc02e8bfd140e03ec64f8d39902e1f4c08d4c9f81f61da43458c8306521c340ff8a0d16de327c5054bfd9a7234ec0ba80dd02192f1e62486630ca61af423a846f178e11ec0a680dd186e04fc5fe84ff01261034034842891d30d9c18e88e91622204c41788ef0eea15f42e78d3b1a7a16144e588598596216269ec9c915520b2c59f4d3b8ed213fc27e8b49081605345248b6f08f61af2474c2ff06ce320c6158bef064603c40fa8d391392102455682cb069e18d41d786c511d134e63b4850109fe102c5248b6f0d7a11bc23d85d517fa053269bca05138e0bfc1a7835b05961d941d787150e562b944178b1116a2320c5f7877519922a6264dc31d193534d60ff8c2b16d608d2699c37105fe2fbc68f83229a63006400b88d09a5f101c2144d2d8eca1da439f87410d7234ae00c801713f934a600c8017116d346e3b287690e7e1d0435c88fd803223f264dc96d12de25c468d89451936349c4c64d1f83f6347a693c98f148a25d2692c05d1a31348e1b68a3c99372634526c2cb161e2934290851312e626144c18185193529361658b0f12e60bfc1ad83af105e2c4464189830a1e26140c28a4c8f270bfc39c8bf5067a1dd412685350f25348600c8017119d347e0fb8bc49a3b07546544d1b8e4a263268cc11b101e2fba67bc3dd09b133ae40b885b09d9328e3e78ca299b307dc0e6823897c3120c57f8404962b194c4c44b0f92de0d3c4b94a5d8c8e179452cc60f0c1a11d41fc4a4d949a0d6c4dc89ff0596295602e83b514a330c408f4a4d876220bc4198b110f9e046408f805100ba015c5198a5f13fe28f417f8bc503ee0c8a524c64d0e4129163b487650e460eec1e0873d0de60acc1d182f981260be2520c1d5047928f617f81fb064528e64d0899b160928de1e1882d160928d612d87d9003128663a6854893bf179c38f49bf86320c5c22849118e9a24441a4499d86220e4c4bcc749068d248e16c82e91245254e2ee82ec92472e4c05181330689244e29f874d1226245618b834c92271d34228891106320d32488c13b08a123f600b88c691d7161465f48df802e232a46cc011161d235e17f8b14803724dc00d48d592562352469c93f11a5234647c88d0919f24ec46748cd92122332465c90f1195231e4918a3c9183249c46348bf9266230245bc8fd117d22c649788b69137250c458488d9202226a442c9051119220648c888488af247c22b482d923a220201ec03d10590f3e02683ce8787244c1e1440d89161032204c48b0811102e245840a9107247c441440589061012201c483080510062418400880b0f1c2024403878e100a200c3c70801115e48a84568033006422b400f801e115a00bc01708ad006e528801a91ab291400d48d394b2006a468c9530035233e52a801a919b277c00d48cb9432006a463ca4100352306526801a917f25e400d48b79492006a458ca5d0035226e4ce801a911b26fc00d4885946a006a441ca390035220651b801a905b244400d445188a2006a1e7c3cf00350f0e1e1801a87a30f4400d4447888e006a1e6c3cd00350f4e1e9801a905720b44154827905a209a406c82d10191fbe41687ee8fbb20b43ee47c9905a1f223d9c82d0f65110e4468442811f2234047487d918222fa430c8d3116d1fb646987ec8f8b) (ReplayFast.packedGroup 6 0x295c49e818507b6017408f87cd0fa21f4c57e8b87101220dc26a8d6d083e0ed41d884bd039e075c24b82c906be2c126e5c6630e4516de49f8a930e46307c39286370cc619345648a7115a2360c1ed805d0bb217fc45488a70f52213c3d2841f083613641ff8ab30a1e2afc2db811701e22d341e08dc9870e301a6e3c05d1b5537162908c7c9b870d3c6c089d5131e2c560f581df1629370657e8b871ad935ae0db803716290a2e1458d6a9b7f12ec2a684d286e70dcc3ba4ccd87d633326dec3d508f936ee0f18a509a37027404982fa91fb1cfc3508766907729444c6428b8f2620ec14589e6906b003c47e428b92b6281439186371a36271c55086630cae298c54e805d03aa0a2c68d89c705960d3c11e87a3106a0ebc1b088de9b730f041dd838718fd36ce0fa80f1066d34a60078d289b3b12843814d8d808200fc08d4d4b9b1a140263cc36906d61e9a41dc79310760a2c63c4d3b87b630de20d85ff18672e1c424490d90de2c0c2ff428b8e460a2c3b487651b0230dc379869d0d5a1d043048037078207cc50f8018907720ec6d98c330e4618dc39287690eca3604486873f0e822b940e58609006e0d8469d85211b3a36e41658d570d5e352c35c8a8b002e03ba6dcc309075e20cc3fa823d046a01740fa897b123203745b04d9d869e355c3578d9c9a7714a433186531a7536de3e68db595fa3142619c7250a1e1c8c18487690eca360439e873f0e82182401b8c331406312650786ad1a5530ce1d28c490d5e1ab46ab81f305960d3c0db80191866061453f4db393e21da43b2869d0d5a1d046cf4db18ff61ea46d54c378e460c243b487651b021cfc3a08609006e1af40f9847b002a06dc0778333186e053263cc9db05162912486c72306122434696876918f236026d7c73906c22f3a6d6c1d50bf936ae184823b03ea0ccc078811a9b5319f43704da7865e0ccc0b98da581a2043a6d1c1851309367e4f28019001e005c4664c4994562b641b08d9f14da342c6248d3b959a34ec5624da183ea30ca69dc5d90c762aec1b08739126a2a245278d81039600dc69d882f106220cc5a88afd170e1f3c3ba877318aa17f46af86c70d9a118c6b04d9f957606146c08037188e1f4c41b8d3b9a7636766a5898a9b3722642dd4d998972315c2758d9790ea1f2a6cacafd09b1364e19982bd1b2306dc10c4d8f843206dc6c04d8d821616b427e4d8b81ba232a6c4c2bd0431361e39c8bce9b0b1794323860c9a9326140748d489b07072c6c0c309063535fe0f6831a9afb18b431882bf0dc535ee3b88b4509d135e615a86e09a7b0f6c2ff4c5b8a9a154c42e483b9296253441d8c5a98f300dc30481f3002a31e262dc95d09721c8c31b8725061234f44af852112aa2594326865712c625841ff83db0bb2316c2ff889f114e21d442784e9083235c62be84910ba134f639187250b6214a4331896490771c8c31b87250612143c289895f12aa2594326865712c625841ed85d918b617fc44f88a716a2213c3d2883b129e1da437983c0907718dc4ab88f712a2237c39c83610eea1dcc36686c71076349e24b84931ac120ee1ed841f00b635c23c9c7931a7a2a944b48d2715b51f8607d84b91022205c57e87d310b6134c08d81191a1a14c402b81570316164c41d87e088071e9c42184029aef07fc6bac5d90c3d35ce1518bc49893144c6244d6d8c7e0f6c62a4d27945e35b456f893f15260c741e083bb177a0e3417480b71a4e053407480dd11a604fc18687470a8a0c6c6b7c1bd0e3d35b650983710e720bfc5488a57127a35b455f8ad71ade204440b881315fa1f4c4778d5f0eea1dcc3918c1f0c9a198c5648ad114e21b343638d7198a2154c6b04d6f985635045684d6d8e4a143c2908ab314e203ec6924d2b801e34aa69ecd3d1ad72b546b4ca8f0ed21a743568d211acf1d043b24d658d5e1da2690c00f1a41358e04787bb0ffe1f6c1298131068135862c0858916c9357e02b8183023d34f63c98d3c9abb09342f087c09ab7014411c4d59897a03cc0674d1b94ee23a468d4d57938a27443568d3f801e34fa6a9c0171161354625e84d29a7b0a2c18e8a4510f9237e572876490fb287c3b487650e7e1d0451586ad0032005c00788ca85171da43b2871710fa0f04145831a90fb1d943a087690d721a9450f88e90032237a3c9c7931422259c56d8d3d10fa274a69ec793131a345c528c0e901ba233a3c9c793142629444ea896906b60bfc42c882f1622320c55988330f9e34f4289850f14e228f455f4d3d86b60bfc42c882f1622354a528ca51131d342e3298baf8a261c82528c0e9154a0d6c17f89691522295c49e8d3d1aa2320c6158ab315a2144c2878a71157e01740c28a5115be2ebc56b864d01ba311c46987d10bda20245958cb915920ff431f841a851b01dc03e84b10e020a3437c4baf87aa0f6c564864703da2eba528c18500ba0d6c6858a51076535464b488170fa6354455f850f0a422acc53880fb00ba046a6aac7390ee60d041548679011e230c3674d51902e1f4c4b481851aa203ec62b4d518fa62acc2898d509a7b099c1ad82ff1a7a354e6158ad10e42193456b4d3d92d2205c3e9885b1a7a2b7c3908d53157e173c2be859f1a1a2aca6a9c18515ae198c6a8cc4714e134f640988ef06b61ce469e8775157e15f42e74d0b80ba0bfc1ad832303f6))) (q (q (ReplayFast.packedGroup 6 0x1c4c3054f1390b622ca788cd8916993c3e41983ac9e1b15ac3b44f0b8ace1d92784c23d18c60472783c23d0ff21fd43e98833023a0eb407880fb06b22d344ec4f059012225a764cec90f0507be0f081ef08a53c0e50186a10d6634aa583cb0704753c062f2863098eb31d41da4eff8ae234aa77ec9d90e6627d277dc3651df305fc1d84e0586a2381277bcb1106452ce62858b389deb0af415f8784908312e425e861f000e21042004ef387b618fc6288b910c050bce15b82f29de33bbc4698d07862e341a777c319026e0d22750cc831d423432179c1bf04c50b7e17982de9ddb1c84326866308153bae0f28c189dd300dc0774d7189720ffc671841d09d2152c6b84aff8c3a186c0fe8aff0801364e6c98b4c9dcf059c0864431894e10c2772c84d10293b8e25085d49dc31c243b9458d89da13bc26087950b193b7e18983150799163642b858d0f4d3b7607c80f516093b6e1808303000d3b6631e8ed90e1a1c2c6158ea109d13b660ff861f116a22cc40c885b18561c3c2744ed790f2343276acb570eb93b4e05b8bfc9da303ec7574e0b83fe18743628e0b064532ce659841c9d9f1f3c44a4e0586aa26e44b98e0510193b366c08e0583be3812765c63d07fe106c20e83d50922182c37c85d71d931b1430d4d479a8e3602763cdad0d262c0c47187569d8b16143b84ec3839608ca760c4d91b7e0f5c5b24ebf8aaa1d644708ebd90da314275dc05d0c7a07fc6108cd9064e08ec0e982cd17893ae617583c09b5b1a4c6d64eb791c221b47494eb58c6218b4759c2bf042d3ac628787209d5f1354591811a99f707b467d4ead8bf61c2c2684eab8bd22caa6a4cd4913953aa629085d49d4f0cf40658ea586760cf433a81310fba2172751c4bb0aa23a043ac4d118a1e3442750c85b102d3a7e55c8c891559181e18486471b0207c430380ef11b21c7a74ec9c91912272a73ec98901d239f274dc97101d2233274cc0e911012e8e08484c917453a1e2aa8e870ea93a5e404886e9d2b0c3c18688ce9d2712e464e4e9186e20bfc6c38b4719053a362aa875511c221b44518e8c9d1f212c4704d8b9b0200dc0ef8d8a9d1b36040e585fd0e1632726a1c38907752cc66c081eb03be350a1b7c55516610db61b7836d0f4d3a2e265830f0e3d3a2659387589d0f238443684d89d0b037444d4e8395fa2df2740c8e110da134273fc68f16c9396e53e8e5a983b0b2c60e4e7d9312037445f4e7b8bca2caa73cc57d197d39de1dd83c105d22ef273ac15302be16ea0a8c35f02a20ec26a2c0e91a8939ce18285dd0fcd39c618384bd0fcd39be15582a3046905460a8833c9cdb054c08d4e6b85462152734c5db0bf5388e17f80f71c45399e385861e9ccb1b543a28782905b0374074882c9cc7215c2ee87949c77167c71d4e6199261d52701c2cb18ab06141da48b985920da41d747fd8ffa1eda406c31b061e0c347014697970e2bf41f281d718a90b5634b8089888622e2040c85d101a1e6401f80430102022416a823a9cbf1b2c3b94e5d926a293c5b24e5b9252290c5b24e5985a206041da4e5782fa03dc08e4e5587120cc2729c159067939464c28e4f81ba03a446a4e4d8636392e0f881ed03c6392644280dd12dd391e24084850b71391618788cc9c870f241e284d09c0f17747034e418bca19243064e3f9b1a37945b249c39386240c4de8b649c7b2a04523892d16c938ee28685ce9c73131c38f4e359c6a1da271bc7690eca38d6356869d1c671d042db4dc9878237241dd4e2f9c5e38c63ca8c3d80a230f2717c1cd03ee08d268fc3231a3e0c92716c1810f4d38ae32c83f89c5301440eb823c9c4f03a44694e25847a06c411d4db39b6608ea711c36f064938861848389065d387e25e84d49c3b2a4c00c800f002e234a70dc57d0ee9351e0f58d46906b29dc41a4d318e821cfc4ac800f1a61354e7098d529c330b3411e4e178942174270ac6af0d723842709c6a70d6638465458019001e005c00d4d53958a2a0c3568019001e354a4a9c6af12a5383e4e886a71399383616183bc9c170d643c24e0986ee0dd43db4e07839e17f2702c0dd1c0703a44fe4cad86b232b2700c0570302047a698c9590e7e1d046984dff83be30ec00c4dfd846a008411d4dfb81ba03a44684df986c221626fbc2a30ee537d62a685ba9be7010401f811c9be3117422d84d892a71ad4562483d87a20f4c38f478d90ba1e343cc883d060a254c1f34def890212142de4ded90be1186269846109a937ae06581030f861f5c0984de9985635526f3c0371a8537961e483c509a9378e3e9811e9bc305ec1af83b09bbf05ec0af81189bbb12ec29884d28a6f12ec2a685810a6d376e0aa81570ee9062e67a818a9bb3121c242877086e71ce42c4837285170a2c4d987690eca1cfc3a085b70d5a26ba2dbc9a30b6d375e362862e9bab23c4426861a9ba72fbc6e8c80f18ad1e4e4c98d170f260c3c6e7c0e911191e4e18d81eb0f25366607d85851b31373639186570ed236043b286af0d3a1ab43a08037003207ca6b6c34f1b02264c4b6803701ba345c446479381ba22322dbc00f0032005c446428b8f260a2c4fa8aa512d2284c56d8ad70b6e28bc6e18dcb14e2017439187250c6e195c3268ac915a20f6c2ec8d6d157e143c55983ff0836211c4288849162e36c45c3861f044308842ff4d6d9522) (ReplayFast.packedGroup 6 0x1c9a65ac8ad15fa13421bcc94d06f23134503437986f228365068d41141d20a61688187076913061ed8cb486f31c942928a090a3e28144508a130c7a103c04089d903fe0ffc2aa83790982282a3d0cb2710ed161e2c385b88983307c50743798be61764791861f109a21ba040c7230e4a283c5848663183e19344cb89ff1416283426089f90102253459285170a4a0de45028a0709720ffc1118cd109d203c46708389169902063918a0f0c9a283460f8a0b0cc627fc58489970e4a18dc02e80811412322428d8a07140a0ffc1ed841b1d2e3d92040ca0f183e282c391864d141a176433189ff1612265c31b87251142284c0408a070a1628141ed855518a221bc5818d830bfd02062d881110bb227fc18484e507fe0204294861f115a2e1c6d68f1a8983283c39288a1142638142608a05164a146c4a68f070f4102060fa808101e20cca260c8a1142638145078c1f14161c8c3268a0d0bb2198c4ff8b09132e1c9431b83db1ede253428b8525140e282425c83ff0aaa13041118ebf105221a4274872b162e3b262be8ec89edf283c60f8a0b0e46198c4ff83db0e4a3dbc4398f649edf283c58489970e46198c4ff805d0c6e36c416587a09e3726e46c081df1e353db628e8bc89ed70e2460386ed17572e5c3c4871702ea2eaa7b4c7890e8e16aa680c16702d63402651cca3023d3d9e32f87229ecb22845098b7d09b2281c2aa850f14113d8e1b4836b16c9237646e87589ec32d4465f4f5f87623d36618811c9d9b19543194bf1896e134a08bc0f1022d2bb674b841e9403144c5bb49fb969e1882485c4b90aaa2fc2414ca07097228242aa8a1519c21cb43ac88db11c2239443a886d1132104426847a19d9a26e22c3c7a109d1130659287230cae2bb21bccc1f14162c947a6417d9ec232fa040ca1103fa161c4fc805d03fe276431e83ff0b621394040841d108e214443a87a909de047467081791a8502064508a1303fe27640fe858700ba18f41ff890b1402125c5078c1f14161764040811d02fa16d43df87bb09de2314414887710f62d0c1bc8b87109a23bc7af861b197e19c4368408183fe27640fe8587141e307c50585d909262284509805d03f218f41ff89fb14021f2c3e687d110ea2c5c5c387a3101215fc276861b1b5a3d7c20d84c10ce20f7c040458780ba18f41ff890b13f628040c2811d0f961f343e88875162e2c9c404857f09da13bc20e87070e16161c2d98493092e284430d8b65114219c43aa8a129ec32d142774b3398060d9c5994f5f9b0617f2680cd0106613d7657e8c9c9eb70d541d74f139e2613ba7acc7670e2618327aac5011eaa13f27abc47307f53d560ba80d102193ce640b881310b623bc79c4b5596aa16f27a9c40d0a26102a7a8cd851e633cc43054f4f8f6a1ebc03a4b5396a61342647c2fd191d3d361ed8a049e9712e42744f498832186c7a3cb17108d3b3676689729e8b130c2714f438f6e208c1ab4f1d81e2140a781c70b0c3534de2f5871e989303ec641870f09d52286624894d114227e45078723161218dc32b86630c9a265c4b98a0b13fe28342ec805d1e063c7440689b90d16072c1658d370bf93c0e50786af1e053c1e5048b67140e06143928b090e4614744cb86370cae27fc02e82cb141607547834f418e16180279fc5d9162e186a79ec6570c1611ac79dc7030df20ad43724baf8cc62eba663c7030df20ad46634f3989d61c1c5e74f3795ca1d8a79ac70f1a3d31265078c4913fe3cce3318bb89893283c6248d41141931266248b25140931265078c49183e282a798c03b07f131261ed86390bb217cc624840f141e1c8c3928b090a2e265c50383ff0972088c274857d19c21cf43c186c50dce186c3b08b170a9621a479142238c7217641114f2f8cd21c8a784c6550e4531f628e8c7c96472c8c62b4d2d9a5a26e2781cf1d12e522864508a0e9dff03ec784823d02f21fc43f983bb16222e1c1ac85fd0e1a320a450c8a118923c0c39186631dfe3c5e29487249dff280c78b869d0d5a3bfc6b38d2a9e4b0e2c3704f039e4a282c78189729e4b1c8c79287250a3e281429389ff07b617cc79589971142281c25c87230c6e0ffc2ec8f2f09d2088e43b887b170e202442685ff0836088c30f4f2f9e561c9429387230c2a19ac4508a0713fe0ffc28f8a05097218dc624857d19c21cf43c186c50dce186c3b088ad0a962bf45764f2b9e561c8a796c61b116622bc42d88ef09d21c1c76248a1914231344a648a18e4622844cb8f2b8cca283a78eca030ed21d8c2b185771e3937360cc82ef0781228645089d90e4a144c28589ff140a087c50189731b023cac6e68a0e9e073cb43b287690e823c0a796ca030ac615dc7818d2b148b1cfc3b148a1863a1c945b38513140a27fc4b9821f0e4618dc40681cb1e5634b4522876902f21a2c3048c4714161f341ed88a09e57072c3918a030a96158c2bb8d2b0e7e1d8c34586091de6282a69ccd39064d3ca657e88769e4b28343268a0e9e3f01747574b9197221342624cf251e3e280c3b287410e7e3122793c4d316460462792c56f12e53c8e25c84cf15d93c863318a0e9e3f280c3b187690e821cfc2b58d2a9e3b1cfc6954f1b81be03b44fe4f198a361c9278bc7630ed21cfc77f4d9789d6365c08c4eff9406158477f4f158e7a1c7a76cc3ff1db12e563538763172a)) (q (ReplayFast.packedGroup 6 0x1ac47ce4f998c923e62776c04d1dd93a8e3988ea29abb0c146ae4d598606356246cc00b11b104ee3a6813a98b318e462c4fa19f7a2e32639c5e518e514de39b8536999b1aa46664dc386a2370a5f0c04517c1355e7098d569c2b193c7d04d4581d635126fdc0e11bf5384e3528e149c1f1a84709495392a6383a69fc9c51a7d34ae5018d2a9a432a3c6904f53809a3d4a206c04d0819102e026840a94230204508503f952e003c81f5057837e086282ac11d18c608ca829cc8320a320643f54c6b8972176431c83db18d5413e3fd82349a9f353c08e504d84ba0d32825c6a50ec504ae399835b02554126452875aa08f30c408c504583be226a821c1ff20852c1602a8b04a08718f477250418f7e223c2c9503f952e006400b889a9e4f12e407d8f26a07b20cc1d9457b81d2226a0cdc6e1081612a42e985cb033615ea7ecc5d90c7217f21bfc37f069a06e413149118b0a3a8208bc309022e0cca09dc13b06320054005845512223f641a64f0390ea2c5c78184eca0770c54467503985de3eda818c93b00ce01842059031119d37361be8311065d1096282842509fd302e3308c0a85bb0b746e68cdaa06f1a843b14f518a9631425b0d00716c135f62f2862d1afa112c33e8f5088130134204503599b6340c051438f8622082c1c7832e95db2bb426850338aee1da216ec3b907760b747cd4fbf9f7e23b26bac6391ae9321600a8c8480d73cb403550318992042428244fb89f61c9a817c497030e16fa640c6390bb23202816c497083d40ae5c385fea0530f641ef8af6a02b176431c83db1ee240542ff424387fe0f6c31c85d9205101ae0358242a053187c74188aca04f05dc28247718e5a1dc2258c6fb0e0211bc06184b0a04b261c0748ff0a04703b445b502185fe1764100824d03a2187c3dc88aca03f0f041dc838b1f35407639e878720371e0c16086e10cfa1d8a80cc4cd0e3d405e0ba8da4a02b216c453501387fe03ec789861a9d5b1d6c470886d11463ab2808ccb90dae1024807c4f70f0540360bb85aaa01715548048c5899a72bf45938cd2a01322943ae50078092012c199500581d6261a801c0eb131500be120802f048932161898c84987f0c4c61f500181a20cc2733ce6709d905b6107833281af035c0b64fff86d21b343b94ffd983238127fdc0e912e932563348c949ff335144c04ff781ba03a44608b85861a2e127face27131d1e2e662878a9a8f351c4c04ff39302351c4e34ff1916203744c34fef8e8634a27f6c97101ba3fa47f5c30d1d353fa64b880dd0636076c74d4fe79bf625125d6c1e917593f962a587649fc70d545d04fe190c612627efc68d0d2221727eec4e301be0f327edc6871fb30ae41314c8d8d2632327ebc90b11813f56023804b04893f4e1be83b89fa30e2c36d87849f9f38243db85890ee93f3606e89809f97006c7e4c0dd13153f1e399890a9f8b123c24687829f8728847e0c0eb12e93efe5938ba09d6f27a44f589f513ce1cb42aa8eb70ea90cae17f837106553ef62228489091600c42134fbb81d625c27dccea518053ede03382468e771eec3ed8b6502621cec19e416d82da043a606c59b0e8e1e1a095c2ff06a230ac606875880db01b40954fb5805a04aa018c03107f53cb612080bd0485319e18a8c6689f7083c32a8ecd0c5e13ec38d83329a530c2c1a4497f92fe34a26bdc3ff0b0a3cb4382870b1af51ace54786a10d6634827d9ca8f0d5a1a746904fb185720af40e44faf813e02841d14e398e8e38e27d6c1e317053eae22888c1079e0124580451188ae005c00c83d1079e23042cf850509fa14440864fa987120ee2731c72f0d1a1d5a2edc5db1cc532866508ba08dbf1b7c1c587849f4f0a842df85bb016605843d34fa585460a7c30e4e7b8c8a39ea658c57719613e8e14c82910d3e09927cdc1991f353e8636985eb1a1d3e7e36985eb0c5d3e761738c3a9f3706340514f998bca30b47598d0e980b33a47ca8c0490a70e241dd83b91a02214a792c53919fe3c943c14f978b3e1e0a7cac6d70f0605dc3c24f939cce13a274bc7091905087639186691e120b8c73b81e506360ee418681270716087411f4bbf977e1dca040c0811d2d3e4616182449f1f1cbc34787569edf222c2cb406b805a01aa5cfcb2715fa15545cf8c9c9e4306741e04a0d9ede21fa4ffc09500d525ce3638b6491431f2c08d480d83f607dc5824081810228321bcc3db1d5d02060408f210e4502063928a0f010227641bc81ff13fe18f47728a070a16143c504837900ba307c45089730fe608e40e5880c9f1b0f7426a4ee581f60ffc7c684ed0e1e1c2c1938ee50c3d3e3643f887b10322134193870d0c3d3e2e3268f7e9f13167c27e85030e2a132408681730f0d3e1e6df859695cf12e45734f85830a3e0e2aa85ba9f0306145e7811d0f5223d27bfc6d7069632e431985ed1efb0af410b4f7b8e1e13b25b6c77516da16ea7bcc4c30a163d527bbc05d0f9a047a450c8a1142628142aa8db514153dd634681cf15ed3dce3b98b4706513dc607d83ff19a13dbe3d4811a9ecb08ec5b583289e5715445b24f2386ca0d8c40c87fb047208ec0eb81cf05a22f143db8edb064d3c6e2cf850f0a053c1e02b8114929b194c5dc4379929a0de44ff8f33141d0de61bc8e979e56265a619c5fb186610623d0c7310afe1e843ac4ce18caa) (ReplayFast.packedGroup 6 0x23644414f4d826e220a604c44d089e1234222848f0e661cb46958c09152d3aa61c48788996f32dc4d14d2f859e2d92661c789152d32de5458b09151d099639e8fc4838b1134050844f04ca384c0e28262946b313453d4265889e111413286c1089e02847d68262937f303c5968c0284cb0a1c60c826492470c0c079832684cb02842278265038b07140dc831a922b152c2e546e3903a20422f7c5770ac6006216bc5210a1e1022159c3550aaa3b5214ac3551eb62cb45d0428f8ca6343a0ecc317176507260708964817b02f40ef8d80817b004c12d828f124602f4009825b051e07241598295171e17bc0ec82d7052e04cc37145ef851e096c05e81c9135e1ac484b429584b6330c14a86b1135d0ace0e4801304b60a3c1a2813305ae425416d89ae8393096c18b821f0bde07241598d070e26426a2f7c25b051e4252159c0e1002602f484980eb04b60a3c84b8b8f05860d6410f868b08f21ac42378aa114562b344f88d1b12ca0acc56a85ef157634447548aaf0d13410c53645ef8aaa427217dc57d1a19086e7a683b283930ac410d40bd84b60a3c84b80bd002600344df80190d3e0a3c12d8923145502f6009800d137e006434f8ad5002600344df80190d3e0a3c12d8013001a26fc00c891502660b5c4d78689074a28d41ac874b0bde03ac1fd8317002a077c598829103920bec7d8908f04360b0c05e80c5171e07d460d80e1196e2594266909f1a5e422284fcad50e3e13346888d2f157629b4637c18500ba31ba2e0c5c10f05427659f8e6110610bee14881c905620bea84dc1df0391426615582a3046d1b8e23c814c856b0ad43714d2f8a2634ba849c013001a26fc84c90931e4a2b5a84cc25b051e425e0ef82969247248c84ac1df05210b9607d8590851f004c00689bf00fa0a3c51a42d78026330c17282d6a11b1d0c5ae468983c20a5c1c8c6a321190a3e12d8013001a26fc18b807d00ee00645c98bd90bde24543a5816f07220e847d882c1051e1a22849c6b90d4a00620bec9a9133e269c4d98995135a251c2c283ff01f605f2846c6b700310ace159908ca12326bc562863b1599423e12d831700263ec4148908d92460e82844cac50c7e29b283fc73d194f1d8c23c876480b7016c653507986e20c8a5e9c009002622024dfc1390e9a26fc5e94149829227c24bcc38312f141de2b788de97e32fc438f4feb9fd60c6a0a4c90913ca05240bc819d033227ac83f835917262ef44ec89f70e7242244fa89f301ba03ac4f3855516da16144f4907706a641e44db88cd1c8a2eca83bcb67183e1c8c4f389ed0cc641da845c07d052941fe0a489e51212063460383b8a0fb1d247e84b8b8e0211bc37d4343881614120a4cb8b0f3e41f45c582eb029224244f28b9300ee05341a181390d621a7c6cf402d818e00b4037507d97160bac48489e5211641e483e83b719e605bc051814320fe0ae4148508b971605240a680331c8a41fc18d4b8b97160bd41e0508982921da484186ad1b3e1d0483950878d5a367a842c1390299331e2aa84d89717052448489e5171627645c99085076e05341a282e1006601fc2258263037230625c5c3c113ca242483e89f70e7226dc0a482c305e2301c4ca83bb02de0534038803300fe11dc23d8471206627d41a98b8b13da331c4f94b8b8d2607545c54cc78cae331c3055085972604cc60383b6a1071a743b4507da03e3bf40c68c06a0ef3afc4f04e45861a3912783c1831e0d3fa604788c29dfb0f041dd82f517793ade34983db1d59398657e8b271cc138ae17883c0991b184430684731c55052683e89b70292152c07480eb01ba233483b89f313ea0c344f3890913ca3eb418d8fe907820eec4f681cb132a301c1c08693071a276477e89f706a6323477989e1175e3ada646cc891f5a27a44f684b9191941de2b1857720ed24563a58914a1031a6c306507f81ba077c466507d82923ae283dc74d02720d223ecc6810fb141e6006800b1d3541de6cf873f20e541d62b18764a0e71d943b18cb10ac61a746cf50718d3a1d8a837c5f7047941b6056811ea0d71eec3e38102a0d32b2c1b389ec9ec32ca47b0882ea0cf2f2455050658e5a398c60187590d22153c5b24cf5907a114c228874e8dbf18cc31687130bda2e5c36f8216831333d40c45063836e234a787c7f51e1d418606e8b851c4d417e1bc8ac8a0bb0d641ad878720b71d2450848af8bb207fc31d861f116a22bc40c88ef20b32fcc6154a418c7e2902407c11d101e0ca2637cc6f04753c8e0ff805d1e463f860ff805d10321fec6158329184208ec18081d705a20b245e24f3d90e613526ebc1f51bad3c96358869f1c393b162928cae943304e450c419b812a066a420c3c910811b0e3548f3c8cab1d1c79244fb8caa13ea09dc011027510463a487450e8e34aa156c04b009a18ca058c5550e5a1d6446d8b511d8a21d425c858511c221b426888e5113210445e782ad17f6057424380410b7616e4058845b0f6a3f8235dc6bb08961b0a3c6c3c50f193b067218ec0833701340cd48418e162102303c65f0c0d3e9e6f78fa6a0530f148144d27890a349a805c63920153c9622a8f24901b010c4064f3587923cd276ec0411db933e62428cf8946f00f451b4d61890a358272eca891cb93ef610f828a947323fc51c4a35862e28d2642c013190934061cd8d009f3b)))) (q (q (q (ReplayFast.packedGroup 6 0x6dc10b4c098dae18ba603c67505a92d565aa899f0c7226b25aac63f0c7629aa2f7c18516aa0ec204bc0970bdd02f604b80bc9713025c5c44391812e0e42602c097203d2f6604b8efc977b025c8494511812e14425cec09720690b7604b82dc843b025c10e4b95812e30125c9c0971ed52e3e04b8f9a9617025c6dc4af1812e39da54bc09717290b7e04b82de9527025c6ff4a8f812e3722474c09711d12a2e04b8c7e8033025c00c4a87812e336a541c097171d29fe04b8cd694f7025c5ec4a77812e2ef2530c09719a928d604b8cfc85b7025c16d4a1f812e301a3c8c0970f21286604b8b928147025c0514a03812e2bc200bc5630d4a40fa007c09719da005c00784571079279601c84e2938b1cfc3a08d209347131c50c49598cae3ac248fcc5f0bfd220e56d8abf0a1e2aca2eec7db0261123e5678ab114de30b4563445d8b7611742de448d8aea15842b8897e89171ea441c8333065e03c41ac811d0766013c7c8448986220cca23fc5851e71113e0fa891a889b0ffc27444458a2e140a0d8c1b1064d1046074897e874311745b2437f86fe0d22132c7c918b5071606e897e834b2cfc4178b1110ea31220cbc6350a2619aa07cc5dd0f81027e0df8216812f2a3c04b8a1f013e29fc07c89590a4a104207cca8b151e123c24481a5012e287c37c866314c21934543809f14fe322453d83ff0cca268c65b8a830dfe0bac4e281d50bb218dc02e8f191a7629da04fca8b151e123c24481a5012e287c37c8665134632dc54186ff05d627140ea864d150e17643318a61058618dc245848d013e256402e80f914f62ce453b83db0bfe227c45488a716a21fec4278237083607d40ff861913ca247c1848dcd152e0cbc50183590e721dca07cc09f12b22a2c04b8a1f091206942478a8f0dfe0bac4e286f90cc629843268a870cca268c31b8cb71506410c4f2891f152e03e40cb8a9281f3161482189e507fe01740ea85d91b5a302444f88a9114e3b1c6bd887516a21fec4278353213213bc5e7805b01f211fa0cbc4e5013e2a2c547848f0912069437c86630b621c9429484df0ed1027e5478a8b091e12240d286f90c9a2a1c04f8a9304ca2a5c3318a610cca268c65b8a83164a1c9453b85170389027e5458a8f091e12240d28097143e1be433289a3196e2a0c37f82eb138a193454385d90cc6298431b8dad113e2c5c04f89e503fe187c1ff8a34813f32dc5418a8f1516123c24481a5012e287c37c864d150e176437f82eb138a19944d18637032e30247634097951e06945458489091e025c33286f8812f0e9454781a515161224247809715261be4326809f19de27920e2ca7b01430f6c25c858507fe088c274409f95162a3c2478489034a1be43268a870cc629844d181c513462a3c545848f0912069404b8a930df2193454381ff173a198c53086ff058618dc1328a97196e2a0c04f8a7b0e4a145c6378958813f16141ff88ae812f220c4f289a3074a2a3c0d28a8b0142025c244848f0df21bfc326866305ee2a1c530809f038b29fc6228c8912b2410c53d409f951e2794545848f0912069437c866314c2193454386ff074a32dc541844d0142027c22784450e4a3aa454b83a10e5a071453b8ebf1c0a3ff4585897e838b122c2468b39038a29ea754c0a1013e123424787891f8a1d241ce4e8d81e213ba441ca8f074a069454580a1012e12242478e8d0c9a1bf444182f69d1b32dc54189a3150e18ec2ec8c0919862714441c309089a113c222888312fd33be0d28a8b0142025c244848f0dfe0bdc7d8876299870d547634cb7834a2a2c244848f151e195c37c4bb986ce3d8259dc04f167610aa5d9c7430ec52e76246848f06b20d9c661488381ba03a45d98882971b05e42e84b6383fe0ca2585c28303be07ac7a6834492370bfc83c447f923611fc5b1437d9dd236020cbc44d089e11141a9897f1a56065c1be83ba834b0694547491f891a123c7544411834233ba0d2ca8b034a307c54141c58a3e14744ac904314c1069665b81c50d162a2c04f844f088a17cc0d286c10e461bcc3268663150e298413284110612247c39283090be6087c24580a1013e12346c0803703e606dc1978333073e048c1e089591b4a05e402e8b39022e29dc3e68b8718b1247e3a1891e882319345438b0b138a104416583b9143d2c2e132809f1f5e1d0c185891f8eca306c1a6441193ca34744e241a5996e2a2c2268e131e4a06946a08a86834b1a2c31d84110e5a17cc10f8ef7143e069453086631772325c4ac8a7f030a247c53b8fa11d1a155428989e514f6161476b491f8916025c244851d084e2e341f88068834b104477b8a1f0c2a1cb42f9821f091612345ce8a77167229ec1ff81a514fe161448f89e506ce22ba48fc91f089e36041848fb1161607ac0ef80df07a21c7a0d2c09f012e12242468c450a36172c677856903492e7631d8489091a31641ed8b9d114e228c53f884f11c231143aa89590a9601742e5841b0a1e0ffc53d4ef7882211342278489088a123c1758eb90e02198c5308ef714fe3c844bf4ef78e5a027c04b85b1173a29dc59280eb034d2e762aa85fd973a3162208c5fd08222a1a2feca971f8a1c4c245848f0c9a18b2208ca97088a3f142088717091a123c3c48359043e185431d85d91f6227940ff82ff0636072c2fe8ef7113d3ec66c081eb03be) (ReplayFast.packedGroup 6 0x160486f87748ffb1ff46325163a07e158c4c851618d262cca8afd1190ee51a862f386a0975b19445d651279e822382080c555182a239444c90c911c221b41b388db16a2239c41c8b11224e061c080915d8e1e32727a0c8a310da3d04268515b81ca036c469515981c225ba8abcadb13a62ac41aa80b0a26b038445b4bad8bca2eb2080c32302020c92864c589219143be1d985bf054644d20c3c187076602cc2df47fda1de1ff2080d15509a61c1c08087730f8e0aac3dd46b58d6a1da47d8873f16f1455624384850eed454e47988f11f27216c426863d07fe3e4a8a3c347228e0d328a8cb8113e112563678855118a12543df514fa24237e450949b993aa0d444dc514d86062032044c45f0111452e1f9861295d712dc5754101897212f4080514990d213425a9cb6d0b761c1c5a9514782de04f23fed0c70ffa1c928a2c30b0636036c072914383be22da8a0c73912362d1c3ba513f8eca329c3b185630d3a20d289ecac51702273289dc40914b9413618c8137209a07125fbc1ff17ed44e66918be0a26f07fc48d513581660b4a5ddc1df177544ce0c382cf076544560eb9114a263078c0f888cea25f03844b8512d815a16fa044c0890d3144ae0ff8c808ffb03843fe8984a2532aec76cc657152d1ff6070897501c225b407087fd218e149c28b8971130625ec1b385851db226246a0898aa24f01040218328a24b0b2c14a47538ea6134252ec64714b9448e567863d14dd44861658f5aa23f18c431681b71d65447630487629bfb0c2c5a547c3962e2c441b381ff185641645b18ae906020c0c0af86cd02021f0c3e38dfd000d446e3b28ca70ec6158c34e85b694bb179475a8631001a06dc52e51198d8a07d4319511790aa0a6c10b511587ca17fa82ccb1116a24162889c1f103c622324ecc36706c227626fec7bb05a237f282bc25920ad4446424841aa2132fec884510f828a0d32886c3ef0cc210b2885c7650ec61f647d8510989de0ffc531439f8092012c04c809b1a7612241cf47fda18e1ff4392510786122d3419780f103ea3c4a763cab30e5a2acc4d38aad155627242ec8ec6a20b03844c55103869e3a367258d80996f21d47468cb69e2732041ff8f12a203151426650ff8d8a1dda87ec5d90c7636b287dc0f11b11436624689809beb0c4486c481f8b0237d23f4c7e9103d43e635782989e8f3d1c20d50f785be091a65bcb51196d43d60ed81e7118d43ce07089888ffb1ff4877c0e1170a435a65bc875162e13a4383870b0eea32dc30f4e1b896e1c1c70d8504a1ab1dcc7ff86c71ac11ff663287fd218303844ba4b918bb20f6c5c885fe8ffb1ff485fc0e113091ff685f90c70a3e43c43fe90f301c243041848dc30636284409190ef1b111ff629380e10ffa28448798daf11e6216c86e90d4a1e7038428b8982a1e303844c050ef836e30ba760c6c71d8143b607089828ffb0c2418d8123185e06dc3fe50eb97021abc39f87410ed215dc79c50e98ec61d946538abb0d3a158c79c50e787b6088a872c6ab21c70b6c14c4d89862212246c483308b731cb42c28c1511ba1e84472817f030e22645b284930b713a0634e8e80a1c30c441a3832f056e415a86fc3a90b750f261e383c9147e161427450d9a1b6436286ec98907fe25ea032c04700c9436e19b81bf068d436619b8347056e086286bc0db01ca22da3fec309200e1d0c06d80e51079094e3fe825288bb16ec22e854d10bd3be61b58ef8a1ab16147a544038906100a869c00911814346020804519a22492867c7a718f20b241d950cd956636bc50950cb939236bc4dc50c982fe16ea863c0e11319431606d80e5119d430e0758aa2a18302c44c750bf81c2036c0728123185e084c45b50bd914a180a6bec6471af942ee38a84c721733ecc3b34ea783b6079c4674e539ca63a9a854cb8521520c6a85bc73f1a6d424e2f69092a16b037c076883ca16700e430750998822006484c50b18e8a1d1c00c50af895633a2856c3bf143e42ae2d4878899e31d1467850a9806e233a853c7491ddd42960cf81910145428e5c983bea1431e0c27b862ca13f274c358869f1a414276354869b1a41426e3a385a50f0542660e288d0a12f10440e28019116114462088510a12b1cf43c25093842618c2847c3590d8a15f43c4406580ca028a7b5c68b1ed53a062b1903e995b0ebc6568232802f1d9465387631322005c4eb4dc99d0230523d6cdc90f5a233a83cc73d0f0540ee36e85eb0c69214e39e8852a06b058460b501f8ac615dc6cf4fc582b237aa7d8c5630aee3482350c6a10c213ebe1c98311066d3e86264871e9f37071400d4f978a0e0fd47a24f91898e15227b5c3d5176d3d3620881c50032230279cc1c50822006446a43f7893216e21fac3f707ea3c8622b8efd838a00641e64ef78bd21c7a648c2f509563242774c6d71f2d2f361888bcc9d5333946904e778dae193c37c4dcd8e9237326ffc01911013736188871e9b930c4c81d4501809201342804db9881613f20cdc19b0145214e4298b969a77012469d4d4387121e1c27c8331066a0c4c77a8218973b0e246a183b9018236e438b9007065e0ac45ce4db987122e5c3c3885309f234ee025833499fb2b945ae4cef953615bc4c04cdb86b21e1a66bc7630eca1b9c34e8d570a721e0a66ac15d023932de0fa8359066931fe2d28b0098df)) (q (ReplayFast.packedGroup 6 0x1db62df881f105e20c44198b5115fa1f3c0f74737808200fc021880e8e6b06141d9882f106220cc41b8b5115fa1f3c44c90c90b7e41b42df881f03dd1bf68aa86b50f6d07be6f99155023e13646f883c503dd1ad635086430d4f264c5c089ae8d4345444db46439db6347a00fc01f1e9d052e0a5836106ce0d644f98a1106121d0c885898c88d30c2c1a344398eca1d0c696441786122bca138cc790f8a1ad20a5c14b131907be20b882282972b540f791810296152c13889d3087223d441c8b29069e4594508443983de052c2a5827108d2274c7ac8ac714a62a342a685532302061449c87fd087229bc3ba8bcf0ee615f42c48ab10c8620bc4188833106e206c40187cf1132117404282cf0d4228441a786a70ce2316c42a87c90bb239c475282ff0d6b040c62b46a78502029c08f46438afa2ca4899834f104a190c50844698e561ce43b38a111f660c2c09d90a88873274c2a58f59158e061420783db0a5a10e43ba8bcf0afa2ac485d84ff08d220cc594834f14221a863a18643934642e2234c0f10f9e046221ccf59158e1cac38287070ece1a2c634860084e307943b28f9d1389052e8c08185127207bc13888f511da23cc41c8afd11322ca41d981871bde43242dd85bf058610e40a589d3058e1ed44318df1093110e62c28ab114a615f435386a113a509c68c08185127207bc10f9155087211a4448889d11262c5c41c8afd16520ecc1618a6f0cce052c4e99133069e09c413982c714221d0c65886b50e6a15f42c485850f4e2ac44218861134610047d98d211c2a2b3c32187730d8a1bf424887e307aa0f846058ac68c871c14383876d09a2186c1f086428e6b1dd438384608d6b294c0c2893919262db45e7857d1ac22ac433789a31a41052e0f286af0532052c6b44469830a207c86485bf08d220c44198afd0f9e37c45299155030a24e4836882288d306142df84910b7616142be90c9103e455449c8b290766061c1618a5314de2ac4411866708b211a41a78a110e860c2c4d18fb31a421d9c652910e88d30ecc16185bf092243248aa821f13a643bc0f286af0ee60a4c3958ca51f621d9221cd181030a24e40f78439113a224c44b883915fa2ca41d986a713a609c41399133069e28446498b6d0d6a124c1eb8468887345548c08185127207bc10f881f219216ec2df902f0926294c21c882f106220cc40d8afd0d4e274c35a8a110e720d3c86a8acf175a2b1c6a883db09a23d043878ea48d6b16145588a530afa1d0c18589a31962348464990d5159e2eb485b8aeb158d1a9e35a8c51158d10e60c285bb0b0a2ac452985bf092615f48aa875116520ecc21c86a1869e0b1c5088d270e86268c3378cb11a4107be0f789b086af0d5c6fb82d28873432487783570ee507be8c081850ea224e421c8891113a224c5a8883915fa455459483b305960b241688a530faa29bc0f7854b0aa61d941ab88250ee907be53789d30d5e46040c289390ffa1cd40f7857d0b0a1a9c8b68ac683df116449d87750e561ce45a9876714220f541f08fb10ac6413456381ef0d411cd64e986af14a645543a8835716da20946b087670cde3ec21abc7390e6a1cdc1ab882710b91f568c084390faa227221cd181030a24e421c882f10662d443e78a3d11fa152c2a98d5f08bb29bc529845d0eca20962c28ab114a61c4c395877321aa1b144128ace88bb37bc2de877509321cd422e88649527116c22f8f4091fb460421c8833030a16fc864882f16a21f3c51e8a5310622bf440f8def127237c46af882389322194431885f0f6a1cd472f46a794de19644e988231656179c7d844958596290221cd181030a24e43fe8b2907660b0c16582c905a210e42a58553092a1a9c52989d31ac21abc3b2866f0e822a4c52848258c9e343a411c76511fa1c4c38a8741104619646668b2b1a7d208e29689c114ca39ec6dc46a79bde1d442de849910ca218c41187b506ae053c19c8fbd0356025405a8a5313a61174357866f166912568c084390aa6152c0c283b305a20b2449c8495104a36542c485850b661a9c3b98a53158e358486a863f07b619c433b8be1186536563538775104b23d43eac7a914791a9e2a5872b0ec912563538768887306141d982d105920b2c594881f1bde24e43a890c90b7616fc3dd87b50922209443183570e721f5424c84350872116c22f8d951e2212543b988ef1e822b1a788cac70c76180c45387a509b1365616186a714de196437e86c50ee6365447647d58e7206141d9849100ba124c78887d514a61ce43b986c50926017449c82d1059212442c282cb058643545f089d30d5e1bf431b8ac707b636d48884f11830a0ecc16882c30d4e3c440c287d58faa23d2788c9390ee61b1437e864514a643545674ca58d3a32924d1c5631345319e0688f1118cd460e63380eea3031ff44b2917f928a459c698857722fb1ab43b44f598d4e07a432d8f58a2f70d641b3894b061245e65a6832f063603440db803711a1244e4a28b851bf50a1e3a180110ec61d9465382870d4a244c0e243f78f7e358443383f6a2ef03cc3cc4d2f9f1e34ba8bac6cb10ad45ce028811ea27f1d0c89f5171897612f4098516f8eca329c8b750e98e8643a28b7cced0af145b61f084d8a2d715dc2b19098a2cf32c43b287630ac6459a8b4c5e70c19459e34e9098a2cb1d0c3b250df8e6e) (ReplayFast.packedGroup 6 0x22648aa881f14a62b6c56a872d0aaa1dcc3aa8d510b7e1b14338868b0922117c37f86f90886217416a82c30c6e230c7148e6f046a1b3c0fc87988fb7263459487db1c0a2b6a3edc9d30f8b076452841ab929207646fd405181020c243a18fef06e60d1a011c7c5004626140d5805105172e1472741ab86b20d9c1b089eb01020c243a18eef03560d1a028c0230f8a46043fe87c90fb627ac4d482cb130a24a45218a7d0ea201440bc818102f62034504828b0e720d3c42c82ff0a96158c2bb882f10623ce4588881b16a22bf43378d231a660cf43ba84d90f7e14d41f1885c901b43a44c247e3941a3342028c3b310661f3c3fa880d00ae01443f1480d823a08f411980f101f607d40ff8aa9157206b4533863f22522ada3f1c82f1622290c53e8d3321d202023edc9850612360472881b7037a0ccc07889a9059643a4504885910622bf43a887d502f20a2c2a580970e7e2fc23ead04707651f264c289cb21d62aea3e2c023157910d65c28e5084cb076472841db83ce076c00d414b81ba2d82011c14b2302008c132835906ce0d84040874306163fbc1a3868706e7034c0d54265830a1f140408739069e0ec44178831106620dc40d8b5115fa1f3c44c915506e6361c40f8435063a0c246c0811901e237ac199833d067e06dc387830704a20f0c2698265020510d60c2834f076220dc44c881f10661f3c6f98739105e2d443b98d8706e6455440d8b110d0e0bfc5f7891b17ea0cf4155825101e604c408f87db0fba1eec21a835700b2316c4cd8a3f140228ca343c45b13e21d0439f90870d0d1f163a1830b0f9217741ab87c48f930c6c01b876c8f8b06143a182cb07663f943b3476d970a2c247e54767906e22640c286fd0ed91a9e8aa8d1f0c861c247e745dd935e446c4b6445b93e241cc4b840238296008c1ac836706c202041858743068e3fbc06981ab136e0d066838e9a835736041cf8037037220f2011c14b23021ff401181ab06ae0d047f2871715e610e658489d086af06146af82d10f9e40f20d5c7fd2302052c011854d0aa6152c0c2875108721ce40d5821f170a10fc1e18fed05fe374c39b80f701e60d5c4178b1110362d4448d91550ee61dd415590d50f7617746aa4357830a1cdc59483b306ae23d447988191132246c6f7829f05a50d5e8aa835683571ce419c81850ea21ff414581a90282116c417883316a21f3c6c38df30ece03040d5809d1a36359417b445b8ffa0d0439c8339030a2ca41d982c30d4e116c74887370ece23d43d48819023e089c48d47678eea15f43e28a4d0ece2e047098f91155d1f163b986c50eea26f44e890cb21aa273c5d7864d09611a9e881839f0d4e1d0439f8d570ed10f0e4bb80dd01d20f0a21cc54b08711cd64e886b583b21a8606e80e900351a664b6899303b203746e74023830a008c21a8c010fc6061a21ac833106e1f3c44c912d023d0d064b68993135e2e0435787690e821cfc2bb85b68047008c48188fb1a2e02ae06e80e90079008e0558081030a1cd41d9873916da16142c484850682224444e889316222d443d48afd0ee6047c08c84d90546008c1e287a70f8a10d41698d3308b71a843a0873f1aae1a1a21ac31d1aa2040a1a0c0ab0102061439a83b30e722db42c484850682087c21f84351fd910fe5c28d81082e00dc7244341830a16fc05580810e6a0ecc39c8b6d0b12121435a8341132a10d616982a3053e1dcc5a3891a8683061439a83b30e722db42c48581090a1d4416487bf0f76219c45d87db06821c5c3a0873f1aae1a1c17f8dd301e604c421f87c9086910fe3ea831a886b061439c8b6d08b610d421f8a4709321a6477943418b1212140c283b305921eec3ed85810d420bfc6e980f302620d043e4c051023e1f2c588881b16a237a235ac1850e6a0ecc594873916da16142c48581090a0c746b6839f22060b2486787bb0f8a1f6c35387410e7e355c3e4810318ae1f2c3e68b5115fa13646f883c510460f7435a47c99b0200dc06484bd01de1f240ef8b311fe223046a08723175e39f431b8b9111011f260f980970ed11ad63e285850b1216042428739020604c43ca8c57060a1f2c3e6881b16a22bf46aa8df121a91a9e6c083090d4e00540db81bd16c20ccc38f84f50e491a9e01b81f3107a2e047e4445b85fe162424287391a662044409881d170e23bc6aa90d508b2116c22f90970c76180a1a0c6a70d6a06141d986a1058616242c084850592433c3dd87b70fb604c41a046b5937a2e04527434190860bfc2c28589090a1ce435a880d0f2a204440a8813103a21344778d55068243542f082490926100430f863b227a254c76c87d50526274239ac73916da162441b88990ed91a1e4b8901f0ed102ae0c287350dfa1f2434380b30156328a3f1cecf023d1f263a18903170224d237ec58921922db44498afd19251a1e39a830b0e860ce434386fd170a3bac18d8037110a034c06a8fef069a3f6c6fe46fd830a1f24448889d11262c445a887a915fa047c26c8c93078a1bf23e4c1851bde1db459487c90d4d1bf6011877305461bf23eaced903da2742343c73506161d0c6c0839f006e1f545c28af3107a034406980d509120d346fe868705e51f563f18891113a224c5a8883915fa45545948c930ee61f5415182d28fc71d0c0c28def0eda2ca435387d586721f263a882c91e85))) (q (q (ReplayFast.packedGroup 6 0x2c244c5401d80c2122427d8081030a0f5c097800103960c6c38b871d061e0c347f583c31ba6366439b86a701e23fd400e80e9079e2304282857d1fca16ea00ec1850e6e1a9c6f78357025e00041d2876b0ffa133c0d480ef1f7a00742a58d3304e2378c40b44fb9b060002244c00103960e943b587fd06360c347f3406180c200021ebc36114220004097835907ae2b6c7f78743131a05143b24443913237ba1ebc36100c202021d3c6ab0cae184c61d8299006b00d41fc42a9936e0a8e4b881ab81ba076474d412f8002072c0d5812e84e30d5c1168767167d06ae39681aa825f04bc1d2876b0ffa259a123c355117504be3968001039604bc0d5c1ab1ffa0dba0d5c36118322842097c55500021dac1d287fd11ee25440d580b1182a257446d818716a22554030808106c232fc2aa8c1511b62d4439683610ee616044728899205e2384436881b193a136438783d717ea4354154867910a901860e58c1880031dac1d284cf0046000403080ad936641844c740618ed60e943fe84cf0046091c000896900c2263c05689d5025e07ba056c081015a061442c882f10662d443e790cd023e061c02e8a7083df2c5418d412f81ba0c3471341018636037401b81df19e901863b583a5099e008c00087fd12d202b40c28a9114ae24f418581010a9a154c4c7806101ba0c6c01b88d306ae2ef44ea82cb167e1f5454980f1091227d2080c76b074a133c011830b00021ff44b480ad030a2a4452b893d0202224444e88930d4e2d4441c87a915fa0ecc16882cb05920c6c4ea803703be234c37e8c57192603245e7800482031dac1d284cf0046091c00087fd12d202b40c2881f219216fc2dd85851566061c538810113aa0b2c0f78b3e82030c2c6bf8ac91b6a3dda056c35906c20d9c50989f506160cbc4c78061861635ac18d403d806e418a002c04120d5000e1aa8e0506361a6401b800280031dac1d287fd00020d641b0836714220c2c0029179129500163b583a5099e091c000836114220dac1b383590aaa1cb40c2812f1f0a16fc2c28005016602b4817803d05460404030403d807a01841aa8759165a3962030c9c9030e270201ec30b063600dc0f681df007a047c3e687d115fa39843d1906f09b100167c285850aaa06146f7836b06ce1cb400283550eb2239c47087a910da37cc6a88270800b3e142c2836114220c2c1b38359000a0a8c4c989c9136e340c8038331071e30fc0848a35110a27440f380610cca43da151c30b1dd60c6c4d38995006e077c1988109111900167c28585030a0d84508830b06ce0d642aa872d000a27244db8331065e03c40fa81871382017408e90550f9a0e9c74441878a261c92002c36114220c2c18d81df07861dac1b08a1106160c6c01b81ed03be00f40c28def06d60da400283a7104a2e7c3e68d8c807b0d648349001116100161b08a1106160c6c0ef81ed006e06146f7836b06d20d64002833101a200f441288b0825f0c2c2aa872d112222744498b510f522bf45938dd91c86354460a875506aa0c6c01b8e4b1b7e338c62b84d91722040c231868d0f3504061aa8759165a3152002c555030a16fc40f836713c62774483836b06d200144db836114220d9c48489e313ba241c0c2830b06d60da41ac876b104a27c483486571d562cac67d8713007220f40698d28800b0acc22f8e7e80031554396876b074a133c12387fd000223dc4e28957035602c43ac895d11b6239c47088e514022d4441c886d113204044aa8773030e0ebc77c894b0d8a0a8c27d8ec112c500062aa872d030a0dbc2218b6d06a212142c48a1106160c6c01b8e4b17222eb4001869906ae00043b3889d167e1ea41648d8d025d000e7758b851c9100062aa81850b7e110c3968bad006e2db42c08589090a0d5c0f78b3f059220940008003000a240c47d81df01ba28da5d6c9bd03be0f0a5c8c9cd03b23fc25abc29f05463dca5a9c1d907852d1e0ec9024968b195c4f64af3968a2fca353c185112222745888b5110721ea459f91730d4d2a4e417883315261f3c8b946a785a20b243534aeb83b22cac07480dd07a52a4e5a88b111a3e1a9c384830306021dcc3ca917483df20cc3e7883115fa20bc5a8818506ae07ba4e2c7fd128e45ec4e24a4d928a36040db8dfa835706ac4a249c580461ff44b48945138a252c08081ab86aa06ac70249c586120c6c6fd81df03c625248928960912f132408484fe8fb71cb4417883116a22c9c3b987550d8a2ec216ac89713a5091e3fe802305aa1f6c1ac836706c20dac1b489c504ce259c0c2893915b61cb42aa8355182a23744f98a8d14a6455c50888e711ca15f41848d03107222641c78331065e30fc51a83b50212083c052903105862b547538825048e196c56349c586c2274c7758a10934730fc41d495383b223f606e8e268fb723f43ed896691fb259c56d872d06de22ee1a88866912f1f144c642d58ffa008c16a8967112e26c40c282cb15b615541aa8b571829225e1b08867931a14de4e987c5142104be2aa872d0f6e1f5c412889111262bf45938d510eaa04bc348868d0a6e2d92412c7bf10ce1554396881f0b7e20945b284990d1a21961ed8827a24e1d52412c69115263302406c1ab12890b563fe802312ce0b543edcadb08871cb41aa836e85ab26c40c289390fb620bc4188833106e2d4457e8b270fea) (ReplayFast.packedGroup 6 0x23de3b583a5073e1c8c31b83090e5a23dc53585d91986270408081d9149b037474c48f789720004644876b074a0e7c391863706121cb402e83db104a293408089cf07fe439c20d88f719a1293618481111b02369c0db90fb1d5d062625c898912f6261c86e818900ba0f6c20d88f781e2271442348f186121dac7638983020222be06e81d9101b03a446047c386c202041ac811100022d34644879b81ae0c4419790e1068a1d2c82b82f2831312e44c4897b21ba439c2764157817a307c05e8d41017a000464b815706aa0d440408c011019055e05e879b11e2000464481890a4a1ca431b90ed01c225c44c380010b62262447d897d12ee43743e18156831300042d8896311ee25444ab894b12c225544ae863b0f860ffc0abc3af076222e445782d102ae06223cdc001188a0c244b1879b01e2293419948f186ce23c46a08359000231145a6896301e21e6a5dec17b1c5902f605e8ad691fb23f44c7495392a62752321c7cf0fea36aa05ec0bd135e2ef4321835506a227440408c078d6a262a321c61500021dac2678ca513e2301c1b3898b149e2a2449a872d158a180466786910d1a274435a80810a9a328c3ac882f0aa222e472c8de11cb918061b3872d0eae2ccc4df88db11c205ec0c082c916222d4445187bf0f6e190c3b988c507ca075c36786770c0132963b584cf180e37145628a6d21120f6c4128b1499470bfc3968b1110362d44691833d0ee632fc29a885483670cec0d98206968f2d1c4e64c0b9b0207ac0ef8ff0835706ac4db4c0796de312c16b8d7c980303848a2896e91e344bc4a5478f80ba08ea172c1ff06ce1cb400085b10f1e22e41d88e5902f61efc422888f179e0b9446d8c030eb215645b286710ce61dcc47a88f1103221345b18ae90c4603ec5f8c63d08010b96588905905ca2d8a5e7c5510976322a3c7c72d105e20c45888b5120b22c9c5b187730eb203ec07b86c70ab215443c740bd95ae02f44d747938f2625b205ecbcf1512293c56689f106ce07fc4c580bd0be62fc4040891b02560bfc4088b110ab2154440e8b27105e4484702872d0676301c6014bf18616302c18d40bd86ce2b345de898b03fe293c54489350e5a2b145f885d913a202f4040891b02560bfc2a68811162215642a8881d1ce220bc702872d1806054475240bd81ba0c2c05e8c0106351f0e1b3882f10662c4458b90590fea2d8c6bb84e70f85323e5618fad1cf931e605e8e7c98d30c2c6bf4bcf979e26ba619c18100b232aa5e7cacd177a000456b872d179e02041b0898b16622744165885917e220cc62587cf0fea29b431e8dc6979f04442678bcf13a22fc44c58d8118173eb46f34c01806e006a5f8d091158a2f8e2ec8cc2979f2cc46c0803703be03bc0688d88977b44144b24bb1946a2b52120c1e91b0108260f4865b0222103c104806a8417199c16f8bb1041609025d8c66705be3edc0514bad8f321b1c2c5885c8413082441d47ad987e1eb259fc68b091220ea596c35505a92c564e88a939662262a3b0c56b0ec128de8638966946b35a42b5855d1a423ecc5224a09896e3412500cfe30d2623844518c58938b2c5c2ec8d75191e0bb2469c55919f122ee6e28880913b07ac0ef88ce904b3f8c34981d52179208e31e89b0903f1d5c47088a318b22b1a3fec0e1130d1f462ac885e889b12e422647538ea631623e4c5510eb11e6e64b8c89183e25544ae896107fe439c66847679d4e26c239bc1e922251bf60db88b680471cb440e8b2717ea09a43ab40018002008c22ec43513510f5e0c087b68047000455e8001004611740ea8ab7039a074c0e58d8113d60f5c8948abe8aa7216441784fb96222d4448d8dd70ee50f5e16583d7074a1dac3fe800112be290c4948a7d06aa3d6c4df882f10621a2c347869516222d445938d85197e305455c853116c645dc42e445d800211743e48abe88bb000472883a50ed61ff4000895f07ae1cb44e58023039636044f58a43125229f40ec808106a20bfc2a6855280471dac1d284cf00020f5c0118abf0e5a117404083510dfa453c16584fa8dfb000437e8e508a9b236c2a68b1103ee246a37ec00113961dac1d284cf00462afc22e808106a21ff44af83d70e5a290c4948a7d035e077c6c089eb05fe15342a9cc150eae15642a885530d4f20bc588881b1ca62fba2a9c68b06a2290c4948a7d075e378445c8e5905862aec5b282930d1a071c4388ab68a9b0bfc1a8872d11b6239c588881b16a220e45f78d231c462fd419e8cbf0ee6396406586790a6a358a22ec3a50ed600041eb84cf00462afc396845d059644841aa84fb852a20c455b8b270eae1a2c55d86571ca212260f18be288bb000413289ca87af00041b08a0906160d9c4f58359003b36045a6832f006e03440db88d4800300740008271936209b64c6812f970a2942000c76b074a133c000812f07ae007424487fd15b6061449c835704e2152c2a984fb1f7a06a40a3826d105e20cc41b8b510f9e2264623845d15a909b60e58b29167e0b0c13689d321f22b5227dc00107ae0074244812f15b609c42a5916484e30d5c0c2893904e21bf43b3811f16522cfc3e587cd0f9e09b45a88afd112a455486f8c9309b216fc2dd83c51be2208c4e98ad521aa0f6c5678e7b158d007600081cb003a0c6c187830d09f603a43b6888c89f700741e1c96d00c3)) (q (ReplayFast.packedGroup 6 0x206c5a8891b17ea1dcc155867903661b3c3f788c49baf1a442fd412f825e26c26e9cb1116a23b8464140518ed60e941ac836100a1036606c91009b9f104400c883c94b342cc52c415382a6376c384832483670bfc39c81b312350f8e1f184d882b32d44588815b02b22fcc1924d2f827644c23f2c4bb0fc9335e1638d2e807f1cf466b401f807e007a1fbce4707ed34be1aa8d2e9b8f18fc791437386120dca3d0c54f0f411d4e31c87528113120404440a786e2450200fc0a7003d36fe18990da8bb70f2c2ed4db9a11a44fa00ec30900392fde31d8bf6880701142014db58e7a1d9216bc6af1e490ade16b8eec813f0adc04f4dab86123912085c0490216028a6d0cddf1bba38fa35ac6b5131536665968a109b2b02f44b380bd218d1ad61aa83510d6a27426c4ce591e5630526c3c0bd15a91ad635a8a0e9afb156434887549aef450c4b74d6d949a25ea035c65f03d201aa6b5c6a1131532f687989628be319fc2f84c0b8d1631625abc4b918a61fb44344b4386ce1cb44e2882f10622c445a88b2719a60ca43b98e630ab2302a4e2c3670e5a303c1d88b571685081e349820702f62cca05ec0bd1ad51fb61ff8875197a271205ecb0901790f5e0bd83d6840b1fb41024d6b817a358e4c58c23970a1a8205ecc23000202f46b1896d0ade38d45f24d63935e308e61180010a421c9267dc6bd0d020c2c1a680d3228d308e00080bd1846307c4c5856f17ca1da4630c7411c1d308e6118001017a33ec630897b0ade2f943b490830e821ab46aac1c5082237fa46cc3091a8236046448da7006e06dc0f980ef11b22e02694c723061218dc6d0823498c3000463080bc9a3b37043f94c61899e04446b180811ad63184694873f0e82354c786909698c30bfc1b0805d0c7e0f6c68e856f17ca1da48418c609a3b35b44b78b811a3a35526b6c63f00ba0b2c48f8a4113121fc45248b110a1e320c4c14d6b822235ac4f683091a8232246948d8111b2369c01b81b7116135ae02e81110c7e0f6c34383091b0235046448da7039607d40db82391cfa1fcc2ec902a9ac71d0c68d87650ec6329c2ae869d038a10440774cfb94da42246118ac519f602f269fcb0f1a3a35543b28d3f0ec5355639f874112fd34762b586b90ed133ee1ed805d0002262c2b78be50ed21cfc630c7410d16355c16581d518c229024ecc35913b21d0c1858fef068e1d943b18ca70a7e1a046cf4c2399f6308a5a0c2cb16823472694c7630eca329c34e855d212d308e05e917f1a51247e2ec82cb03aa247c6114d3f8d4a34ce2ae897e9a5b44ec2878b6e9a53000462289649a3715bc8b24157a0862b4205ec001017a055c44184b909ca33ec4b489b3099e325c538805d1a0a27d482180fb15a244ec82f4d058e46341432b8ac8910716c444187249a0b0f6c31f805d0b6235041848ad10e4a263c44181ef07fe275420d82cb1b62214267dcc45000133d60ff82428d87112c3614b4383020b4a469c87311ce2df47b58c0282af02f40008157192e33d44cf420781f60d9c39682951fc62d5c16788db0f4e2c443f68c8306520c0410340af86ce1cb47b8887f10ee2d0c41c8b2711de0ebc1d88c03182a32fc3b98fff015e19c44694cf59a821c8c4d68657135628043c94157817a35040ab4cc382f62d92273c85111ea106c2738cbe998321fc5a1881911de457c1944ca58d221a347354c3d8f323f7a605c2ab10a9055e00080bd192e02f460f815697a7270457580dd17a52b864c189c915d63aac06e90d2941324244b88aeb136d23c607d805d059644844df8f65186620bc34a868f03f62c4443a8cf915c11f9e0f683a683571fec1658c3d03551f0e3458c02835720e43d487fb1cb2389476e811a82af055c3e1800111e21f9c758863703562a044968a47158627b4172835506a22d1c04041ab8002143c205811103560d541a8808118f20aa4504897b138207647aa84c91d31282602e83db19820f1c2418fe111ea3cf45048cbe8357102c65283db104a3a8c0d58931150a292c4f786010d221a3463c8081175b328c1d041ab87b62094000850f175a330c4f1890713ba06ac605808099870f6c02e8cc1008a0f1c24182e499833d1c6bb4bad92e223ec4be897705c91f9e3f38ac314d22aac47bd04313d91f9e39684cf16aa23dc1aa8351010231e42ec8cc114be2784519891714ca07fc07d84b90652204440a881710321a5c3f3884d10b63cf4180830317ee44241f08bac998301743a98cc098f3262463c89ce99830f6c02e8aad14f227a44928a3f0bb23f8442888a91e7a107c62c91150bfe12ec25e845f1ee923de47b8ca594d6297c4f08a33122e0b9247bcca5097201741ed88f71da227ba47bc3db104a017425c872d20860ffc4f189dd136e439c20d82a319a2211c428884901022d4441c86971ce63ffc47b4ca5955a29e44f48925147e0b92478c76b06ce276483489ef13c2280415447c382ae1f0c478475387b612e41ff841b10922bf45c3875298170f6c751805d0c760e845a88cbf0afa3c7460543a180ba20bc42388db1cb2378445c841f182a398c1d04c0b96a232fc2be84fd096e3aba47bce591db923c608880010ed60e9439183090c6e0e7c6448c0b11ee260c4788ffd01ba03a46d381b7118123de39186370e5a23dc0c44c0b94d2302c02e89cd05964484600c6431065) (q (ReplayFast.packedGroup 6 0xc441ac8c7b159e18e42ec83ff1dd6274c7f188db162e1dbc65b454f94020b52111c0031362000c5378ac704461506551850181d62632270c3d90d22106c747875689b71cb43ba82d489371ed4431849a889f0c443cd8330844718fc56d83db104a0b5202cc0bd1549000e00180bd04462a92001c0030cf216343f480590b7a284470284db16ce0d840888c3d16523d844178585162227a4227806a89b704443b583a516ce0e7c642865f0e4e07a427080ed01be0f4c307405980b21c92245cb6f0815084e1b089eb1352154c4e5417d8986140459e8b391a96042429c85411e8a27941e68edf1ded047626185010622102c59e8b391a96034429c874d1e8a279438f85e9079901663f4858d000619e4285805914220f141a88361187a0614594882f10662d443e78daf188e299202cc50b081201641098111023a122c0be42138c8e1794316911f1d6a183430784db062e084a245c0590e5a153c285848a886b299c55489eb20862ae208ec50b086a10241b3836b06d226544f089dd120e27a44f5830b00ba061408e89ef0c8e1794316911f1b0a136c30782138cfa1c7c3a683f4823b16141ff863d042604746bd8493092e25ca02cc3110a16044402c48f3898630444ef8f96808303ec02046fd8dfa29b23f4c58d0fd2000a43cc0eb12dd1fa628d8b5f20050106588887500811bf602e86428b7b07a460c458d8006307c4fd4443817a269221ac72d1bb229f4479818508850436693847f1d2d000e001810d044703ac4c740038006401408640419ef6320a001c04106a22844111830b0005088e02083511422043433c843516ce088a2c0c9e51fb9088e39682230916153e07584be844f349c23f81a5044e0ca225fc97112f6261402e8d2684470d542458fbb163a410c1118c78886b010408683551b020f2607580df01da35da109c57f0a9e21e208ec5bd1e0a107202ccd8101d6037c5b080ed0df9014e06f90228083043433c80410426014c0888f790816142c67083c480a7084c020810d0cf2014c02c811d1352269c4ca8585177101661e2851b19c2155a029c05900a604744cf40538cf2014c08ec679023a122c60e8434823b0d9c7dd40539352061402940598a360f14657900280a7176431c811d11fe266c4d3899501f60ffc1b38b331dca3d7c1d886910d1a0804101805300b220bc43a858c842704345b38b1d0082043410985571e120f16075896c842719e478c8c3d0916161488383591ec101060868b1d008219e4086811100ba084c1e2850b09863de41e48fbb06ce30f40c28f6119923d7a1e4c2b720050f1602e872d0812160425f83c503ae073c1e48fbb1a4e30f225fca3f13ba349c52143c580ba18fc49887e90c9a1cb41e28fbb06ce03ec6938d951ebe3304494882f11b605ec0c088b90eae398c3488e5b19f212fc27547e993e22aec5278a89126a1fa2498c931150a292c55c87e913dd16062ab82238446400a2abc0eb13110f264f48a79124a160455443c593d229e449287e91551084e1098b670219084e020810d0cf2044418480ed01be03ac6d388b704262622111c51b14910476243848514f2404c4f14041821a2c740868b670cf2043431d8f19023a122c61e83ff0b0a3d840208557078a088c1e440418082010c7894c3d81d6261260ec5851ec1122e0758982823b121c53c8d7b14f9043660e810d0cf202f44fd8a63154a2a7454d8185023a279c4c08413138e07946a2441386aa458208ec6650cf202f47f9821f0612000c05e86931fc6236c47388e1162e20e43d4848b11460ec40fa820f06b22a7c5a685d90c7235d407885fb0826047260ec679021a02f44908a751476298c5528a9d134a2a6c02e872d183a271c6a389e71302328c63a81d7039e31b42c0c367030a3d7c7b08b3301e6160461e4c7595360174552872d183a271c4c0863f147629d449087e918db0d446368a048fd30d9c0c2872d0fd23d845998c750ee616046524d4586360c346a24d2786ce03ec7c04ca386ce061405e8a630c7e1cb402e8a3b14ea248430a8dc7208607fc2058851116a23d454c880f17ee32fc7ff80f101e61b1c2c08e1b1a4e2f8c20f8301205130761aa8693183904360868ca1961227ea450c693194104366ed867913f6044405e892114ea28ec5318aa5153a269415b805d19461cb40eb863f13ce0d9c4508a49153e371c82181ff11ea2a6465f8fff0afa140c27e80f1096e13247b28be3021a0b4476d814f0f6d22864f38367114226926edc67913f602f45318aa5153a269415b8ca313ce0d9c6ed805d14922a7c61090430fe22a64588905916c615f478e4ddb86ce228602e82b70a1e2a6407d9043153e19344508d9581f62c446e991190651328e05e89a50e5a350454f87751fe531b60ec8d4493f702f455045e78bce4202414c5e50c8a31cc3059093007700ec1e6476f8ede186a3d0c3f509c516e64fd877284a70b2c1688252840b081442b455786d218f41ff8d7b0f421b1c2ab85b88f430ffc6bd87a10d8e3d8c02d8c6d10512f8e2ec9051185523b63568d308fd323d44768839164e20a477d88b920c919e633c80e70fd11fbe1d789bf105e1a443468ca28fd3365487886788eeb18ec5f146799b2a2fa2022c0450086187a157c24b03fa1b3415746778ee61dd436784410cf219dc2c88bf509721fa20d9c2ff1622) (ReplayFast.packedGroup 6 0x1d0c08e8f0b074a1dac088830b04121a1c55d89af155e017407d810c841336041cf8da7036e42d208ec1110ed60e9408e80bd134a2a644f38a6320862a7c104852914922a82104c74317ca260208ec30b0e8636041cf8da7006e06dc41e828703e5029e2058f7880a3130c285874306222d2c2f2840b023a159c479402f80060d9c02889d88007000c0178209014e274c2a08d87131a196c057ceab14a1029e00180a713e600bc05784e50412150456d8d870447196c33c8367131a091c546893914a607a42f3822304960e3e4188b2718061a2c2448a5084971cb41b783b1075e05ec0c082c70f761efc44580cd0b222f02111c52f1d4634841ea86a90c2508260178003014e27cc4d8820913a6150433c8adb048e2a3449c8a5305ca361c73d8ace8413000c53786791362017405389f306ce2b6c123872d151a24e452982cb224220bc418883316a22c9c3fa8cbf0ee60824180830317be300c7c784670a62215c71787951046074c42a81fb0465082600180a713e60d9c56d872d16a21dcc3628b11005e30ac1918acf03ea1794317864515a908164f9836715b61cb433c89b1224220bc5a887730d8a20c45938247151a24e452982e51b0e300c60a8f8f159e191434586950aa217943178489222d02be00180a713e600bc5378ab1081208142a0867915b6294c1b3824703d224e46c380af0cb62b3c6ca8c7311b61f0a102c67915b6294c4f98247127226c48218acf131a08144e981ed1cf6361c6a2420586ce44844178d950c6e23c20c7cfff05a505b61888ba8814f000c01780a714de063c0b68aa2831f19e41048d86814f05b40018adb014e28441a883610cf226c4017872d14de2a3449c8a5315460dbc56a898d157a0814272822313a61aac49d81ed14a203a42f48c8d0c220fe423b846b21ca16840c785d084471cb41b0835106de37e441788311066206c5a88b270f9e300c60a8f8f08ce154442f8887188e05ec1eb859104962fcc19d4205800619e44d88a6f1546263456a805d005e0444558852b040a274c35584b9136229bc0f68e7b159e448c52883ff0bd218441ea886b09a90816001867915b61cb40538a1106c226c41a8836f157a29bc6fc882f106220cc5a88b270f9e32fc60a857d0a96311c0bc85ce814f05b405341b38eba033634a868f10b9029e0668003136200bc56d8a6f1546029c272867915aa0ce402e872d151a24e4529886706aa0b2c890836f105e20c44198b51164e1f3c3fa8c03182a3e3c34584670aa2217c4438c4702f60f5c2c88fff0eee2b3c1558ec318e5029e0018adb019a29bc0178ab1081226c44c683390e5a2a34529886706aa0b2c890882f10622d445938cbf0ee6300c60a8f8f0b161a2c233885f15aa24ec54689390cf2029c1eb86cd01ba20a456740cd819a05b60018500819b000c537867915462b6c1ac8311067226c402e802f0e5a2a3449c8a53165a263443382cb014e060406e8a51226217a452c8637179e03344738f8f18061a547b140cd8f521fec6d9811a814f29544d8402f800600bc0008540805f000c56385b1040a28440668541043e000c56d835106c21cb45378a8d1272294c33c83db1d4600bc4f9816d041e05ec0c080a7137e303c348868d105e2d945a88fff0365029e1a883610e5a0e840d988db174235f473182d30f2e0a7c4458591014d083e17f835106c21cb459983b10d221a9a0b6c35107b63a8c07d80af02be081c6f08b42805f088c272830900062b6c537867907b60d447518ad5043e0d84546893902220e3c6f083b1075e060416183a1159e083c328816d15de00bc4ff43a18e5a176431c8a0105a63ffc5a78fa4871f1cb45468a530cf220bc418883316a22c9c3e78cbf1afa398c3cb888b1bbe1642111c30900062b6c537867907b60d4410f8361151a24e40888ab102be37841d883af03020f64396863914020ffc16986cd053e16e20afce83106103360018a6f15b6081450889b10cf2294c49c8a8d158e03344f9854106a218fc1b083db05ca180475186910d1a2eb2066c31d00061504001820514220d845638adb0cf229bc02e863f06a216c43968a8d1272294c1ed8ea30742206c5a8815f04461394066817b03021cb465f87730b22222444588430f76101436584e10f2d03361a883b11ebe20c47e28b270d2e0cf46be8e63019a0c1457b42238cf2000c5378adb06a22a3431f83db1272294c75183a116a2133c02e83610e5a0444558852b097232fc3b98dc90afa163c2a58559044605e42e68491083e21444248839170e2c9c45c8bff1b11088e1a8836107623d7c41c84e682bf0f6c751805d0c7e1cb440f8fff197e1a44346885f110e0f5c1d88f5f1072139c0af8590840b000c5378223040a27cc10f85b115b62b1c16a83670cf21cb4546893906aa3f8c209829511b605ec0c082c716a2263404787bb197e1dcc461888b071e081c36784410b210e3e50090c2840b088c0018ac700062b6c5378553040a15041c7831115aa05b42a78ace82db087c0b6820f0ca2042408587671e590816188831d043e000c56d872d14de2a34529867902222ac477589d30d263f8c46d88e1162e2d444518cbf0ee6162c10283d9959e083c6d342058bb218e47ff8c811fb21b1c2fd81d107b208122a9c31100062b6c537835918f62b3c2a98ab10f5a153c0768aa28aa7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294c0c78a1105fe079c4d88023105e20c4588881b164e2fbc19e8c15180614cc2ac8e52804701640af89f3031e284417f8679023a091c56a8c0f00462044641822283cf016456d8aa301ea057c10f8204831f01644c6830b1b760c6a0afc059131a000c56a865902be02be05789d282bf01640af82411361057e0af8a11023a0164123800315aa1964890882f10622d445938c030d16063c28681a51cf2225a0d2c4892262452c467418fa24220bc5a88059197e19e4558824710622c9c60a85591f1e20cc3e78afd10720b2c0018ad50cb22a344698e011b420abc567415f80b204744c6824700062b5432c82d502da26c41c79120823b016456a800306b20d841b38a1113e60c444c6907b14a219642f481e3199a179c69040f580b22a8c000805915462b5400184a7158e2b6c07a84e50a1a057c08e89f3131a06944d881e713a60b540f28a111f3a063c56784071c2a3044690418f85fe0d4402c89b115aa274c17380030cce19e43968a8d14a617640c7882f10621f6c588881b164e39c42a885591c463ee20c7c2ff06a219e43968059151a24e460783b11bc206040c782d311ea0a74410833a83cf19e43968059151a24e4529835508262e8414a82c702f606041eb88db11ce23843df8b51107221b44628773049611042a884bb0d9e176446481e71db5069633c805913e61cb4546893914a6449416a8a1106a215341728d7d182a398c3f7855105920b44661820e823b057c001850d09ca01645518ad5094e2b1c08e8acf131a069409741e787ca2fb20d2c5d90b6201643968a8d1272294c001840f224a18ec16a8a1106a206944178831162e2e1c5938e71222a35f460a8e630aa2215c42187950802321a0d2c3510c76176433c8e5911720ebc6f081e711b6398c0d241e78006103c02c8939151a1efc4228401111e0d44396881b162e2d4457f861f197e1b1c0fc859104a614d419f415f8006143402c8ad5094e2b1c49d835906c20d9c50889f306160474567815f13621eb468181e70415057e02c84da823b101c5d1864f2126109c21788cf07da00c207ac05915b616c408e80590cf227cc1b38ab101f62a3449c80f5043e057c16a8a1106a20bfc5f78ea11622163c41789c482bf19e407d836700b22a3449c83551742081c46d8b111ba6010430c832881eb01644f98367131a26c489280f50a6d047602c8271023a01642d8912505aa284407ac35100b22ac43968a53042603d4417883110662d4459387f5197e1dcc6be8c031cc6162c0af88550bee17e473740f580b22ac43968a8d1272294c001840f0cf2396445c8de10f7e1e9c201888f118a03d46be8e631b1103d646d88e110ea2d444368cd10cee03d4182879507ca2df2109c0590cf22ac425c872d151a24e45298003081e084c72c88b91bc21efc64585510ab2217473186c7177d084e2ec863b09721cb4417883110722d4459386971ce23cf465f8d7d1cc6162c3c641a58e5a0164546893914a619e46be8d88823b0c2402c8ab10cf21cb4001840f06c20dac1b48a11165a0b5416587751742075446d88e710ea20e43fd8e59076a100c66880f1022632b205ec0fb0239016600180bd0a3a2ddc02c411d8b0a084a05ec0bd023a01620a5c3090295016602c83b3000502fe28e80be80b3000c02c8513017a419a086c01518cd016633c8059088611fc1cf810d017a2a644f3858506ce3a440d28a1105961d0c4fd8b81138d11fe02c8003192e27ec29085671e161c5439f8741080b279427183e91e410166001818700b10f1600d81df13a1016600180590767147439240bf8cba0fbc2168427017e03b403442279b4e0e846c840598cf2016439683b3017a2a644d289e706ce03ec1e2839f0b0a089a1e2c003192e27ea1d9c679021b04446c083091b4e06dc08643a18612369c04e82bd02fb36945a6402f83aa180a001c17d005e000c0008aa2842711fc6418af31891000e001802f176105f6280802f805e2c248018ca1005d04764c080e901ba2e14463410d817a3fe2028c681069900be086811d00060e842858b5f0cf200bc088876b01d60ecc0288a110e7205f47bc840b0c8e17945da8213161e2ca441784fb13e105f6285848b02f9014626180511bfa3de42f2840a8767142c2b383b30ec90e8608e80031db227ea10dcfad0d4104761e2810d16ce0e8408e802f000619e42028a110436017405e8a9d1536061425f89c71aca2e0429e873f106a15dc4c044bf869e0822202c7430ec61a743b280bd1b7243621d0cc89021b000c1d0810c878b02f41e289a487671c5439f87410f410e8676c811da00627ea086c02f000619e40868a11023a2c7408e8739074210141d989a7135206142c28daf16da23d42a588391aca264c1a783b0876703ac02e8739076612fc4c143b39b461c8c31b83b3059625bc39284df1ac91016801811c876730041d943d993da08244db43a19e320472143c98312e2410c4c4411d8222086c08e8529050d0e7e05e8a9a850f1ce44fd8a49017a269454c8a9b153e01742c28daf1d223e048a989e701e207d4617421b817a298a104c2cb1e1e290208ec9fb017a26045f2856f0e7e1d043b486ad1069043608e84cf0e8604443b583a506163c2c1048687021a36e465387630eca368c34e8561038a10442db80191e9a355c440805d01f60b2c10d410d94da) (ReplayFast.packedGroup 6 0x99c0148b9f09ca2c9c125835900020e9408880cf06ca343407d859319a2221c44583c710be1564157402980420ed44188b27049620dc44c80ab04ce0d6400083a5022200a40b6806b00e715547c182af02c23dba035c30b06920d1c027801d17ae033a014c021076a20c4593824b106e22640008365005215547c182af1edd00a61b28363000202ac01083b510622c9c7c7824b15fa200c419882f04ce0c2c1ac838f04a60dac0da8349068e04b41248d59004e06bc0358ed50eb206cc34a870715ee01cc26b802904f101ae1858359071e0d1c133836b004e097c00983490f9e152c03580a5014604cc0b28985130634444c6402786160e3c1d98346804302ac133835900020e9408882cb0042009c27280cf86160e3c1a4834701ae013c1d981bf1f5e2e144ca404f86e627da013c02101560b2c15082cf0586099c19c8001004e013c067836902c208ba067c8e711ca1ea444c8df3206a3e0a027c30b06720d642678111071e094c1b5801d06920d1c60b814f02ba306c06983b3001a004c12f826101de028c09c81430282006425180c7009e04543e68afd164e1d643ae87070d1636f426b402785420ce41ac854b0aaa15442ac838f04a60dac0da8c17029e0574190801d1f1e0c2c1a480d3068e092409682c304ce133c08881190f961f344018afd004e1a2c13782750f0a331415d8685001a004c0d780a301de41ec0a181410032128c23e80c707aa013c26a879d097a2bda00ec01d13d5009e7c787570e121c1c06784d5073e009c014827e873f21743d98af700ea06bc13f8d831d350c8619088e6804302ac16582a1059e00041b2839f06d223844368ce311ca2264470886d11ce1ea40108df31f060fb63df888f1f0d0da6125836907c71a543ae41b386b2094c01081b50f7e092c0d9402191ca0c2c1ac838f04a606d43df8349111e04b42ca80f9019a0dac1858359071e0d1c0da825311c221b4473802107c6236c1858359071e0d240968d59068e094c3db81b504ce001c0d783b3998a1e12010c7bf100e1ea4133802110b90e7e1b280ab05960a8416780010aaa15442ac836911b6239c43a87a9100e01ac6868df3208101ae2aa838f06b2094c035438f8e920dae4da828b95b207465848adc80d71efc2ac85510aaa099c1858359036a0d1c42e80cd004319bc179802080bf0a2c4d440218492099c0888119023e007c13f8021178a017c0d781d1081e33143c289b515ba01ac565436985960b3c7c78e5d06c2335c1b3c939161223fa1b0ca531612266a19fcab11612269a190c7a9023105b639587490eae26d44fb869302da2b2a0daca43036a296a18fc9cb17ae272214dc3050d3102ae185835901560a6c1508363076a20c441987cf060a1a6416a8b9f188e0c7c5a68d81065e00740688037036e22ec10c431f936e25c44f589e103b2325c35042c7976e122473e40ab86b20c14055836502ba058411782d50002044408c87cb10ea2fec14a8c070462077c72887231912193422789e884633604151422f973e224c7c1422d8496398c5b285590d221d720dacbd7147d03e639885510fc902ae00083050d320ce417280f9182e240c47d81d9015503e6000835901f237cc4a087cb0f9a21d45cf905d05f6094a07cc00106b20c1434c82e506721eec04787b50f7e222c3ff8863108a0cfc0da88db11ce238458b88390f5221b445183b50232047c8b98c471bca0c8407d831f045a08c45e28401052a06bc07c9025045e1c1438585e304ab2f3c2308b64845f06bc18587bd0c3e092473e83471cf61d2456c41b580020d64182869905ca1eec44587b510c60cfc16a87bf108a092c2c98255076a20bc418883310ea2c5c57e87cf1a1a379408c811f22e6311c14a8321063e2f142008361035e398c39781b50bc640943ab81cb045e1a2c6c2861f1cf909563dd888b0496164c16a87bf108a0d6418286990586095408c87cb0f9a21d458b8afd1a1a379414a83611cc61cbc3ab868b177640940f68d851cfa07fc16342558586092c16a87bf108a0d64182869906720c8407d831f052a09543e587cd162e2bf46f282c706c32d942ac8d12858f398c39787570d1619cc3388bbb204a07b46c28e7d0c462fc430e425581f6092c3df8845011e1ffc08f9173188e08b41638401178a06d412a8b650ab21d643828c930f4a1f7a0dac1af1cc61cbc2f190250eae07b434586710cea36140da8e7d116a188a19fc2e5000215545cf87cd112604646238f850b7e03ec2cb8437093103e6116823101f2381c3468254860b0b54775843885cf3924074896e85cb38046188e58858f294c51f8a4f175e28ca129c9411252094c49242af964e092c57e87590eba334c721872f08c61e5a14ac9d713962724129c74917ad092e39887c8823b1d0c3b18765194e346c08e42418e820712028c74b00a1088e06980ee84272fb42ed85ff1eea17ea03dc00900f607ac871420f93720d545ee420b82f2311a01ac4770069081e6ce82059e621832100c90112da265c575899283cf12246fd418f8e7e425a0afc76511da1da208ec69d1a6503d6008800911a102be1848c4e80470c8c192820304022f12001c1b71b4d000602c850100b22a8c56a8003146a0002001c0590a020164551800100b203d44c6800315aa196405780f500b22b6c551811d02be27cc123872d151a)) (q (ReplayFast.packedGroup 6 0x45658489f0811f2634508873306a201e455e8083830a155404788dc80f32b543c38785181a168c03c40258e660d443ab88e110da239c403818107ae1ec407c827d0106009207cc73304a2095203cc93b0db61b5450180a31a4215b403c8bfc80430d64010897d01f229f40008a950e92247421e843b08660234045808706163bbc08a89c31a0e01d208ac185090a0d5411740f980022a543a484cf17ae25f43a4830b010a341c41640ab850e25ea014c54316d10086000802106aa00a43a489d7132201f60ec806b81d23a12014c02106aa0d64000806b06160d64010834906aa133c088802912de01f411881eb044501f6185835900520d24069807c811f15f43c3407d86160d641a4807d027a150c82e407d82e24172014c35900fa02ac185835900420d2418e834700fa096412e8d071dde00a41aa83a9060a027c14d8111063a2d242aa830b01d21f1441e80470f0a023c79388c0811f03a41e784cf18d22e4404788811b6e28f2047c513035a2dfc33186e080fb0c2c1ac8021068e0d5403e89b7011e06e46c0408f9dde03e203ec30b06b200841a481331dde04b41a3802906aa0ea41b1836500fa03e44818013035e071c05180a50f6e26f4481830b05361c7c25b8c9d10d221cc6ac87a922e6001a03ec30b1dde0d1c1aa825f01f100a6010835506b20004014874900fa250c56089d71322280c12c8141068900a6010835506b20004035830b06b200841a481110052023c4b8898517ae035c5e6408f9dde0c2c1aa80010222023c1858349052a139406b811480530d6401083a9005203ec25c905d028715f46cb402986aa000401441159dde26dc6df80f981d22212055c30b1dde023e683807b9d360cb403a4073947e24945b240278ab20f8a010c021030a05e4185835900020e94088802700fa0d240278073136e034c1a0407380020d640108179030a009c03e806b099e0d640108027000205e40c2807d005213940478d071ca200040108179030a009c03e83590616133c01484e5011e0b541a4807306c60a6c0c0817b181a41743c2857d02e2343443f881900f6034c09e407b9a0e3bbc055868b180e325c36b807b18f2033e82188808157092c3ab875d0e121cbc2ac8c2716a62d92047c30b010a25ba027c30b068e0d2418e801d009e2f5c06b8b4c80fb1d243a5874d1582275c4c8903f03b215b403e814d01a615ea014c02900d7275c4c88d071dde15ea014c31f1a0e00a44c18eef101900a66838bd71ca1009e010818500020e940138111005213941ac806b04ce0c2c2678349068e035c0278b4d010a25c2041c55908ca1342014c359005201ae185874913ee264419780dd1b0200dc0db889a8053099c185835906920d1c00e804f02ba0cbc0148784804f009c1338021075606140c0817b02f20c2c19c83590002133c1b1806b09ca01cc04188fb128202163a4907b1dde1e141a384cd198a071c38f40839f1e092c07d87bb011e1ed444587ff0f5e164c686887f10ee1ea440c880715fa020c34a8e3e81073e3c3ab875d0e121564193802503ee095a035c2530f761e9c3df87b71116165403587490e961d34560899115ba2ad481f850f0ada3b8c56c406b84a60c2c0da8349068e04b412480ab010a0c040e681f704f6200440287c111c63092013c267004206141ac8001074a04441c7802700d501d6074883c804b09f413d802500e901ce2728363030a06040bd800111b621d468690d10f76222c2c984370882033a013c35900420eac1b1802701f61394000838f030205ec185807306920d1c096824901061a54349868f019e092c5b28e3d12723d9c47f40cf86c6060446d88e711c221d43d4886d1b423432041c073030205ec041824b1f1e1d742ac8b6506ce3972041c8db11ce2c4443a880721a209f413d8bbd07ae00940418edb0361009e0008185030205ec1298bbd07ae094c3df87bb11161654129826706160e3c039836b06920d1c013812d049206bc04280ab819a092c07c88e4810b020c1258f8f0fa21d72041c8db11ce3564403879504fa009413d407386c2293a014c68505e500860558021022a0ed44188b271f1e092c41b889910661fd43e78afd005237cc8b980730aaa0acc2df8d511c86334c34980cd0f32215c41f83e700ba1054712407380e6139401480ab004204541da8831164e3e3c12588330f9e2bf4401830b06b20004067808520f6020c389872b0e921d2c3ab8ad915ba40fc3498d410d862b2a08ac5590d2a3b52042c98b130a263464b8c9e81070c2c19c835902220d241a380d70492050c42e811510560214041837a82872d344ee41159be6217408a8856819f0ed441987cf1be620bc43a800106c60d9468680fb0b2632ac44580570f7501ce01083b510622c9c125883711320004039802900420ed441987f510622c9c055830b06b200041d2814306920d1c067801d009e05740b08d81039634a20b0cbd7156105765eb89e8822b20fc3d9917300ea09f413c8693039a311c3ca83e71c3d033e1ac8001015600841da8831164e050c0da825300523e3c125836306ca045476a8695019d045600080ab00420ed44188b2702860d6412980291f1e092c2ac811482871cac3a48757156a2b0456c8add0d262564565411586ca0d8c1ac8001036a033e1728b64805302ac01083b510622c9c7c7882f10ea) (ReplayFast.packedGroup 6 0xd6401e809713d208bc5574231969a405c3c3422f861200041968ae5045e260a04bc03d001e0d641ad8096845f32c46da878519fe1b540e6c1c51b9d025e0008ae5012e050456a87870b4a3ecc3b14109839a07e46ae409780022b944f890950f0e1b542d2907f1b3d00f60078021156600841ad89f5061200841ac8b4d065e042401e8d80801f0d64010822f045a003c04b8ad7155e095c5074097804208b41ac82610462050404b4231845a284c3c387850b4a1b546538d2a812f0c44010822d06b2133c12a8252801f0d64010822f045a133c1188ad713e22abc507830b068e425483f905d0eca1a1400785a5012d08c61ac8021045e08b4267826104ba020412f87850daa1b5c36287870b4a0c2c1188b09030a09bc83f87650032003a137cbaf0e4a29c456889b309e2311c0ff863d0e3e1f2c2eb88aa84bb0d64010825d04c109563c387850eca329c12a4261845a2acc503830b1b6a329c3b18ced0d3a3d3212ec021045a0974508425f93ea1e1c3c28db5194e169436a901f0af109761ac825304af3fbc3c387650b52306a12ac5a50daa003c04bc0970af1094e0108ada84632afc3c38785194e169436a8f38845f08b45eb8ab3155e329c3b18db50d3a15747a6422d8e7a1d24509408f890a023a0d6c7450e8e2b54558898d035a3482080cc531e521132041c64d197101ce53c8072804b0b7c33287028043000401080830e56009450a835d06be0d6c4fb8add000228541a8810100022b6409ecc971a82307c5398ad3191204f456542238e8a1d1c20890b11f3506fe2d1877b05b61bfa0d6c59f0f1206cc36b8049035906d610f81111b3e24244f88c97056e27847c5805d13de05744f481ab089a15f44b881b3894215b40df41ab87fe21ec8738809109a27b4354816d8cae3b2a0aec50f1f1104564f88b091329042e31d90fd03aa413c4544025804a057408a802114220d44041872b0e2e0d64267811102160cbc0d5816d0e46198c3928529169a1c8c39284f90f120afc3158d8e835726a44d785550e46307c3ac86631356238475e899e821700940ae802114220d44041872b14a624e455e89b1030a15543ac88e711c2239441c87a910da226462a91731aa23e9c3ca81af107500960ae808306b204540108a1106be0d740858717065a28441a8872b004a2d3407887230e4a18dc29081b3036a24d45278a89155e29b44c5805d1662274416581ab1866239c3df824b004e3e3c42e41b58e4a148439186370e2e0cbc5a687450e8e04446a08c1f036a05f485881c504320274087417d894215b40be81be836b1cac0c48982836726bc4d3899f1a82307c4d68b571355009638b832d0e8a1d1c0888d2113622b54250898d0ada06fc2d180251b4a0cda089c2c305961bfc35889d2804b168c508898d0e8e1d1469083510e5607d461c81b3004a092c0da8756804b1d1c3a28d21156212e44c6856d09422a3449c8a5306a2133c08888e710720ed40bc85d50a56044c6748e7705b61a2c01289d28227044c56741bf8f12174436d8a02836b1a2c3a387451a421284546893914a6168c3bd86ff05b60ac44e980a3019a02943df411389422ac438984cf0222236c473887510721fec1da81790ba217542be852b17f633340898ac70c7608ea0d9c2c30596274c358908a8217045404183591912167c38b832d0e8a1d1c6908ad50f121b5c36d81ad021626340d8ca030ada2c7a0d6c59f0e2a2f541a1415d81061c5c1ac8115004228441a88c3f066203c40ae8e51173e1f3462b415d86b204540ae808282fb168c6d2415d8e2e31ec39589a3161232546448acd155e3d9c5368b57158904560108a1106b60d7c1ae835101061d143a3872b13e6367c4f1890708b205744f581850aaa1d6447388e5107222641da85bf0586124405987b510c604544ca8e0313e212644db8ebf0d6227b432b8702822b0d6c08a415d81061d141ad87471b3e0d7c1ae83510e56044408a815d13d225c42b6817d02f206044ca85b108b2241c4f189f10936325c15b84a113c23e2c2e8805d13de15f431e83ff196611320bec9950b62116448389e313e2325c15b84a113c23e2c4f7863d07fe05f43ab868b14aa241c4ee89e305860b44381822d168905f602e88e711c220e44258e59093610720aec50f1f120adc4f8408f89063d2c53c408380420d64508835d06be0d6c041808e827b2d5c55a408f80022b74508873306a2023c080cac1030a15543ac88dd11c2239443688990202242c55a41019582155454a894109ca061c539902f07d9023e00089f706122b745a680f1128628443a88c89156a264408089d7011e26d416584b90002296c54a894106a21c8c39286370a4229cc02e8c33195606ac3df802511ce092c066408f82ba27da041c02114220d6c1ae8359011e04f4041416d95261ccc1a88abb13a215545978e02827b0c24047832f169a284409e873306a2050400e8d8101a200dc0db8fd682bb03740ae416586120cbc5a687870f0a1c8c3928ef502ea18ac29485ab0cc61154370415d861230fc03d4141969a1e1c27c872481070d64010835d06b604f43998351010627aa09ec11117ae1e1c3c28c0d0afa168c0be89e912e204f44db89f112121b6c36a82db0146367c03b86b1166904f61a88115132a27c44ee89e3192e1b5c4f089ef00ba18f422681ab10fd))) (q (q (ReplayFast.packedGroup 6 0x9240e583a70526302c55541ad924e02043a4830b115e272404282cb02160e5453d8aab140612b408986570b361e0437c869b0d523d320cdc2cb160e448202fc05f0786008208aca1100f71ccc03d40a584aa261202fc0210222017c05284e5022905ee4e789c116ae273208acd8101ba052c07481b7111a2c240ed40a5801e066c64481b308b9017e01080a500bd01ee25c80fb05fe0c947509053102212141e5807a814b0294007817b14221ccc4d784b91e121c8c5c280e90cbe045406e88bf119a22c417e85d920a505ee052830b135e04567848723170a03a432f866901ba0c6c45f88cd116222040e59014814b2c2408a80f91352045407d8b0909ca003c26782b7192e3e2c4cf89ad1ee221fc43b87a910322bf4641832905fa0c0c17f830104060204052808504ce0a6a052cb09192e267c48084b914f6029408c817b1f1a28e202fc19b001e06b402f81b3830a06c61d88b9f106106b6644802083373fdc4d341618e922f5c758850f0b3e05741cb83950f060134314819a825f1aa432c86f88043008456d411384ba157c58f40d78ada088a03cc0dd1019009e1848749133a3bbc042825b00e90086013898d001e133c088802102c2139406b8ad514221ccc097893b061201e41cd839914fe280c0d684ad0b361e040898831164e1d5c3ac868b0a963b4c37f4113875e448416181131d52274a03ccc0d14221ccc49d80790e261d1469081b3094215f43bd8113075e20bc4188875164e1d5c34581bf0df2274c3498ac7199a1914537844d159d035e097821f06121d244ce83930f8a0d2406b80d9066e37d46e685eb05e500860078abd030a0ec4010883082c3009c558859f131a24ec1848161073229fc56a81ad9276280c58f81b10abe34843a2825c82c32ac40d68bd6804f009c56d407b903a2bf419e833b0a6a056c33d85931bda221a013c07b0972003c5468a53127227cc013873305fe320c829881116222074593882f0676092c3ac83b1075e378414e867b0ab206045b2402781f22af40138a1081f3003c0c2836f07621c2464c4027931a24e45298a8d1276003c07c8d0d0afa05841ca8a7b14060b541298709190620445888b27105e0ec41d7817b004d094e052857d0b6224e454682530eb2152c58f8ad484a703ec007800111b6239c588883906520ec41d7817b053e1efc4478bcf0b2505863a4878681f324e45298a8d001e21fc43b8839164e0ec41d7817b004e0b5203dcadb00f6003c399836f157a01ec07c87470e8a094c3be877f13e6003c17f87331276263469081610eae1a2c56a825f84ae128454186fe82c315b44738161107211c45c683b084a706b407c416191b6239c40d8839067a310c1d840f980f605844f98339074a2ac42cf878305820e740a78173131a24ec501893914a62a3417f8733001e094c0c0826104be1a2c3ab88db11c22c4440d886d067a0cec14e87b70fae45c407c8ad512722a3477482d318562b3a130c2ff0e660ebc614882f10622c4440d8b270676092c3ac86750ab22d9472982a50651097e2cf8783131a1ccc007825f0eb2152c56a8e3b1dd21b5412b840b1602348212fc2c3131a24e45298a8d0e66236c470881b10da0cf419d8249053a1edc3eb917101f2274c14980dd1139094e399800f076220bc418883310362c9c3e7824b0eae1d642338e53023101ee82d8a1104a601ea12ac00f00020952129c25313e509763c186d50286095e2b68e1684a70e541cb8adb127629ec546800f0002094c55e8255830a15541b783b10e121cc44178831106e2c441578899064a222c7c280f70b2d094e558898d1276167c3c18ad514062c7c2af81b10daa144203dc00f00f606141298ab0804f009c1258cd684a72f5c55e407b876220dc44c8adb15622f5c3c38abd0afa3e0a010cadb173e2af2007c25309ca0004010800f13222b7c572835900f62b7c572894306b2133c4fb835b142a3bbc7f7830b01b20d1c6fe81c701d20f4a03dc31d0612360419780dd036e01ea129c001001e008456f8ae506b2094c1848ab515ba1c943918b4d09ea0cbc38f86270386095430285f0802f0d3c00b42558002003c0108f3715bd094e000800f13ee0d6c50a802115be2b941ac84cf04aa0c2c7f7916f0272329c129876284ab000400789f706b628540108adf1a362642129c7d9207d047656a80979ad21d8c2b18fb2807b0c2c1a390a7069241ec04b84cd02661c7c2d581c70f15003e007811d007908c63568577174d08be39286690a5107363c2876519fe05f665387630cfa050e22b81cc823b000457284e506b20444118817d09ca000408e822f1b46000457284b906b2050c3c3422f95ca0d64267822f13e20d6c3b287631422158c709830b010908be5d28cb11b6a1e143b185630d8a1b543458fb31aa6355c2088d9f038a006458488bf1636223208ec00120ee25c44c5835b023a28420bec00115ca03ec22d41658386005480c403d8042003c272835915b600f40b287470e8a387456b8111169a24fc26787230e4a198c4c7817d0a5105960108adb15ae00841ac84cf02222c2439189b302ca198c116cd0514e100f601089f5007a2b5a04bc0e91de100f6010835b14260c2c116893f09ca0d642678b0913661e1c3c2857d0d8a1b5c6868ad110f6410c4268a7117ee198c4c78ac915d60212007c00f06b6) (ReplayFast.packedGroup 6 0x4010907701562632056c00120ee02ae4c5800120ee133c0888b090106307c46c4083961225b415b811102ba02aa03ac5a70f0d00f615b8f8b0cca1b5c04182ad06963b3457a8713041a29ec7ca839c804f03e40df4021801e0084013898f007a0c2403a81ef1426275405682cb02062afc0c283ad10661f3c08f805d14e2372c56b4115801e1f52081c2cb001e1c9439185210c6e29c402e86431066216201ec027007a2b5a042c0fb19062b8c1948f07229900f605680270042263c0428abf13ea003c01e8a1305fe035c5d78ab301f6374464140d79426087c55f8185099e0e9408880d71492193436b8f8b0a52426c27b81db0f121c4c3a28afb0c5e30e470e82bd1716085c17b81b7051a0b5c14b40d794e201744fa82ff14ae2a4449e800f099e2b440ff863d11ae30ac4078c7113aa205440b80f701e60b0c16882c90fce1e8c3e987b7159230848b981cf000d00f601080ad043e009c4c78085157e06144fa893f0002003c2678bd101ae2ebc559803d072a040c7c58b9507fa0b0c020882f0759040e55980fb030a003c5688b1316c5035e000802717a20084056821f131e021455f8185001e133c0888a7101ae29240ed852881af01744c789f515a207fc31e80d70596254a06bcb07075902b601380ac810b418456b805f936627d444182b7192e3e2c0ab8a70804f0084007805f010a009c06b89851b4606c206bc02719121c94290898b12f61c8c31b89830972350460f898921ba261c0c490e709da1ccc0788bcd0101009e007802701ae01d4508873306de2aea03ac309200e1d241c983471dde36040dc807481af003c26781110e46307c32687250c6e198c294802f14221ccc1b78ab71572299c02e81031a9100be3a483930281009e1849007099e322439287230a4218dc0138a11005e035c5ac8b3114da2744562805d0596333c1ed81d51b6222a430140d7822a1c8c31b87250a42087c088866b01ae04ac41986fd05963a32095c00f14da2b344e8805d059636c41d6885110e621fc095402f801e045439987230c6e1c94290821f0222350460f80d702f60b2c01783ad106220cc5c3864300ba29ac87e8a68805f0b2c25c8733005e28cc52f891714d629a42ec90fd0216227c45481f903fa0bb43fd8bbd060e38c2017c05d1b622144439887f115204ac56183db0d2600ba095c1791ae1045655787250a42299402e87230c6e087c0888d41183e2ab455580d71392040e16590fd1b6222a206bcd810296077c052c3a10431009e1c98026810b017c01080a509ca02144b880f9130a262c055c21f056e325c7c580aa810b029402f8021010a035c4f880f91575035e00780d7036627aa06bc4e5043e000400784cf022203e403d892b01021d2406b8a490c9a1b5c7c58f950a5210843c187850e0216ac53d8a83016e14e484240d78e9224ac07d84e5001e10d42068ab90cc62d8c408881715fa1f4c42d8d0d0afa1e1c53d84ab023612e459d4085814a017c010808513e202142d8800f000201ec04080d71b8a000400785b100f60204536805d0205044e1bc8ac4820703ec007810310661f3c08d4103a2421cd206bc0fb159a410c5b18811170e1cd453690fd18962b12042c21f001e133c1d282b7192e3e2c042890913c227bc02e83ff0c7a040c06b81130e8e1d146cf81b504ae1df40bc825f0d621aa41ec411393c224243c187870d8a1b5436d8afb1406028c12b816f1b3e157c2a485d10e32124437586ef0dd2107410388471e7e27b206bc7490616035a081c21f056e3e2c4f783ff0afa166c7a5887b0356439c404884d1b3e27b434d816c810b16c40078001022a03ec00787490616021448c8a6b16c6205c42d8d0d0afa035e3c187870db629ec5018112810b0c2c3a480fb09ca133c821805d18f224cc1338085072a29ec50181130afa283468640a58042044406b897d12e2260c052815d056e262a06bc05f0042035c095810313e206fc55d412b94f227a412a8aa88207087c00783a5175e040c508873306de299c0958a490c9a1b5c7bf81db213613dc38987450f1218bc61c8f3915f60af410b8b8b036e0bdc35887f68257003c399836f13d60bfc4948a7d14862ae40958161185615442ac82d105922044588881d164e20bc0a8873b0eae2d943398e7082c318f40ff805d001e08ec7b287f10fe61fd40798b11162e2bf44198c2b15d20eb438783010302134c26a84610aa20f745e286c915ed040e10f874903b62ebc007816113c627ac4f081850aaa01741d88f5f106220dc57e82af113235443e38e75020505865d781610335076e524864d0dae403c7bf419b833606fc5218a7d1252299c5a38ab907b618fc2ec8dc71e7a21cc45488e70e0e12f488a8d7d042505863a4800f0cae2d7c0df81ad02c21b5c2f290a0837f003c12a8481090a17ba0d6c9cb12562baa0cdc00f224220dc44c8161030a37bc12a416194ce2ae402e81ff0c7a066a06bc05f004206b4557802100be133c08881611422133c10f811102ba06fc1fe8eb10c6e167c28789f1158a076c685862914da1e0c02e83db0e2a035c27f8d1101e205e46a7841a83b7087c3358acd0846245409541bf989634b420541ad843e003c2678111056e325c0ae8f8b14ca27a4556805d03fe18f40d6873305fe31c461582c30596204440a89c9103a2e1c3d1833b1842)) (q (ReplayFast.packedGroup 6 0x28bc4dd835313f102b68588d6e8157059c08740a78e8a34da044c1b703760cba042c309065d020e0aa8cd480d7121c7f486d080c31aa4381405f8d4645a2027c7331421009e184801516c2070c26e8f1480430084013896c807f3db401ec50b1492029a013c02700420182013c98d0043003c010800f01ba351407590f4804303ac4d2401780d62642007c001001e00840138a1506a22b7c5728016804f003c00089910002003c0138ae515b232c43b28e810ec5009e007800100422b7c1aa8026805b15b42af8456801f00b402f8001001e2b940108b0f1702262a016c05f0002003c572803d0eca41fc267830b039a0e54016803f0af2115429d853f1bfa0d340e382631702017c4c5403f86161d8c3b2907f192e312c2ae8cfb0d4a050a016c001001e2b9401e830b039a017c3b1876520fe013c26783a5022200b401f85790a5214e429d87210f0637f430286e70c4a19aa01fc00f015a00f2016c393072a0c2c3b1876520fe139404181a90af2115429c853f1c720d3401f81c714f6098c5c08289050a12bc0164083815605840ab405f801e000457280210eca158c3b1805f14220d3c03ece131aae1a744e8405f801e000457287650ac61d8c83f830b02860514028404f801e00f401084cf0222013c02f807d0e4634fc117407d9e5e000457284cf02223bac3b1876520fe2c247b387250d7a14a433e85c080bf000457280210ec641fc02f8b0f17021a94784897f0b4a407202fc00115ca1d8c3b2907f099e2e147848f67061632242f88e390af1013e01e80e90ed900f64c6800f00022b9408e402f8d163982007c02f001e2b5a017c00f0d6a0082007c021099e044401e804f15b6003c6e1816d005e2842007c03d009e2afc0c28adb004201f44d98085001e27d402f8a1105fe263c06b8baf156603ec64188170fa6046202fc9b300be27d44c789531566045455f405f8e9227d449e89b314ae2a445d781db14e22b445aa805d07b6371c48f8851115222d479e841f18b22fdc25d86710111013e01e8021099e04441a88a11048e013c017816c809f008403e824706a228443a48355007a02142f9804f00be198c39086990106033c36b82ad1f163e543c184210b561c0473b844908aa0b6c36040cf8aaa00841a88a1106aa0aa40c28749001e04f40ae8989019e260a0aec1ab115d04f64e489cf019f03ec76b8b630afa20543c1884d0d8a2fda041c26517b5017e0888021048e0d44508874906aa133c2948721149218dc34c843500be27a44f089ef00ba1d4a02fc555030a003c0b78a6b14ca17640ff8ed701f615f45b18ce70f05013e010807d048e0d445088355007a2ebc34c804f054606240ec80e904ca05bc6a6404f80420d545ed89b702de270201ec02100fa00f456d89b3192e08b402f403d8b62008400083a502220d541a88a110e92091c01e8393009d00f60888c97056e0aa4041803d02ba31e409e81d901d222bc06e80cf0d3104f64e489c12086264a042c0850279045616580fb030a0452042c021010a01f41aa835114222d1c010835114220d546cc86571d1a28240cd855503022ebc57081ab81f62c8c671418180420d5432b8e8d14120d440c08200833706b44c24181830206264c2816f12f506060108355035a2f4c0b7c555030a003c1ab8c470f961f343e78b1115fa225464e84d91bde0f7479a408580fa021409ecadb0207307c5644085874a0d541a88a11168e366462589590cae3a3401e8ae104020aa40418c7920862f4a03ecb09048e2b6a013c07d13ad0086010800115b200840008add004e0214267811102d9009e000802115ba040c4da8027000200840428ac1030a003c5d78c1f14e62b2c02e82091322275c6c080e901ba4112081c00100420742042c027004200046a08723027a325c5848c89183e2b4c31b870514e626d455a8acb07fe01741ed841b108e21444248b171b622e1c1108c80804f000401089f714b62a54007816f158206140138adf15ca2c245c089b513ae0b2c1d6882f10662c4443a87cf0fea45cc0428ab5175e29cc02e8a411322040c565416f800200844fb84cf192e29cc58489b500ba05bc55a84b901f6410c5698d2d02f70de4565416f8002325c539805d056e296c4a18a951282003c2878eb112b2292431b8acb15a60f6c6e381ff123e214445488b513ae107c62c8bf709221a2c36286ff05860b6c7b285a11e3905b63928dcb0a5105862cf815d1d6218a483c41578b3e406c5eb4151896e14120a0c505084a102a055c0ab0b3e39945eb84e5072e2be428840ab8d5a1d8204bc47b1a4100fe008800900263eac22b40218156025c0078da3131a00844c58b090e4625b460f8dcb130e25ec02e8209007d04ae79c869d157503e67078d530d3a2b1204bc0210156025c184800115ca1d943b18ca7039a158c1cd814302fa1a7433f87830e3e16ac278872515a9025e055802100022b9404b87650ec6329c2b180f90256308c0a085f313e226bc7098a6d13a21af45a0867d0cfe2b3484a8783051e40320a0c00f157626bc709818500ba08244e8412b80022b943b285630a96329c3b1800f02062adc84b81850cfa0ec43c188370afa366a081c00115ca1d942b18e0f0ec503e60008ae515aa025e04b9073046236d43b18b090ac61a742db84111aa6071400c8d57168222fc1e78f8a8157) (q (ReplayFast.packedGroup 6 0x7fc2248099009a012479d86ff0cae0bac497890503e617641ed824303aa306449385ff13fa322444f82ff0e7216b40a882ec8337112c331819a8477004c0048011226a004c00480110476091c48c823912020804026893b063a3e2c09180f52086249c01f88c70496094e60f892e849708040098009002206b445b81cb03aa22141758c3a848f08e44808201009a24ec18e8f8b024607fc023801300120044331849f0e0610ac16182eb07d62414497810b116e08c449f42459276080418e804d002603d47bc9043124d08ee00980110012232c026893b04020c7411c8f8b0246240404d80990122307c497823b0cc6246412280f52086003c493803f16e909161008013002200240ff893b164a231c39285170486249a11dc723127508e6584893a835324ec332804b008e2dca020c0410afa06a211bc93b009a011c331842e845f24ec1009043188a23e20d4c93b035229240918b5f125e08b449380130012004478c8c97195e231c48c8901089a0ffc87341a9845a249c49d82010096011c00980090022146c2928521118e03d448c800f121e06a4091904312020bc43328244835324ec100831d009a2c247c54041894224ec225801300120044020851b0a4a231c07a800f121e06a42e8819d116d06a60098011001200b601688b6808308041168927094224ec0238013001200445af8a490b9624bc091854b0aca11cc46381a9097224641ff83db09a221a458b8041225623e47628900845b24ec02680491e35089e0098009116d08863b2874104421da2111c69b0df108863568456841f11c4259420d802600240088209916e004c6fd420780ba3422101c0e711f1080648480091b56401a0fec0eb0026002400888b683f325944d78aaf0d1227c20f7c79115160f020a7c0d3029d00a63a487850f0e07bc6628347068a0c6401441ef802a0c5c014834883b70f041dd82e9143106ce0e78199171e28640d941cf87760f0417a8a1883870c2c4bc41238246323a0c1c31b0e362962091cacd159e060c55c81231e322a7a091ccbd159e060c55c8c9714d63a7c09189ef07b612e407d8b091e3e26b20c1cacd0306273c5678cbd024627bc3918725161218dc33189ad14d6075402e81c309ca2d9c54f8dc10f9a1fcc4248e57148208e464d82cd053e2f820e1c5b10222155c2944051861630641c08c1b00a20dfa0d9c2e10771048e56781b30e4a048c3918309063624cc4c48e7d05ba03740448fad036e2a1c5b081990a262a3c33541b3838628a2091c3090636036c01b8123117e2e140d941c3931203ac0708a9f001e258a0c1cd171cf902ce0c180570b7e02cc11e400597c207fc00241bf8bca31020a7c543101504a60e790fc824b0f041dc819f1431038e0df80e301ce049460f8a9c824b350454f81250e4a04a41e0412585ea0b845ba8191029e026417589c7058626940928aa71e66298c54783bb13ce28640b98a05038601b67da806c83871ce40ff85d903aa18fc4908a3b14ea149428b8a9b153207342c283ff22560cac0e19021116a22cc07e86cd0ff6213c11b805b160904967998a630e4a311439185170c9a2a6454f812513ce44ac4568b8703b63ae41e089c705ea0b8437690fd16ea2a941c6909483b706440cf8b750716076a092c72507122d3469d81252145076e7e886db1ed1076632686d70dbd07467df88ea839f1a4c82440e381c62a820e6c585102a3e4c40b41bf81ce06fa071c0e3131506fe5508bcb037d071e6408b191fb106fe17886651d8a3f540df41c39baa1de20dfc3b90782429416084b0824304840688ee683770fc41f48efc82db17640ff816c836b0ffc61b41b38612364a0d8c03d145906b602e81ab9a3a30820cdc49f1e75062631e878e82db1fac40c8326807b00f450d8dcb1455035e4868c52807b00f40d58a26807b06b47e0803d145643040b6403d9f8228841ed803d0be606b45128ffb145631343918b090c6e1934514810d0bb203bc6c580d7031217fc51788a70f4a3d4443e403d807a288c0cd8fc2807b43042078a2b007a28840d98a3114562c244cc84e52182253c4ed81ad144a3fec4ba80dd119606c4628854b0aaa21f451741b1835e0f6c02e863f143a285c434887310de06c45a887a9101228a46238d5f1cae107c20d864d0bda16d41fe8be10c5a0dd487f41b3a182253c5158b091332017431f81ad144a276c7fd8a1d142e00fc51083db12ea037446581af0366314443781b1101228a420d864d07fa3dfa0d9c54b0aaa36d451741b183fe1764434887310de2c5c3d487fb16062fdc6af811b047644546b9404181f621d40208f03211e13ba0d6d0c1035a322451141ad9e3228840d58a27145613940cd8d411612360418482268357307c51541a98a42198c218419ba182253c4ed83db097203ec6298eaf10d2017443a89991ee23c2451441899376155433286570cc6266451380d714361a4c779418587aa3a1a0c0c585097234347ae887682df229487e4161a0763df4678415d8e5e1a343aa40ad8616038406d831b006e02b40dc88b6815b0c2c18d803701b603843a4834d228e11242a280ad116d055e2558700828b410c54c41438d262192052c309014a369a09fc001154e003c4b5413d8892115435e411d8a163d1208ac44908aa1b02087c7430e8204fa06bca27137607544cc40cf841e) (ReplayFast.packedGroup 6 0x3d2216ec4850906120402e863d083a211c43a8b1709d21c2c158c483090e186a087c37105b9030608780910182053200ec01d157904ae17183b880eb1d1c03a4029a0fa04ac014419f84320cba0b0c2f70772067c0fe4147856231ba095c2ed028d00761a1801d069e2ada00ecd49187a2a6c0078a2508ba0d6c095801d21fa228c470898502c22e820e1c2ff1a463aea0b0c12b06a628440d98aba803b04ac61e8a9b001e2894560828308ba0d6c31d8929148629f40dc8081003a0d641c489eb05fe2f8c61584b9097a20445548afd170e1a5c0c38a6707b631643488212803b04ac00e83b9077607fc161810b13960bac16c809b0f0e1e243a28160837330641c181c30e9206e2141c72b0e66284460c8383038606e61dc878503720a0c662435b85762aea1abc21f00410d2e18d8037161a07cc1be81b716ce2d82095cabf069626142bb85631e7204ac5224337866e0d460c880a286972afc1a587650ed21d04095434f9f5a39421a5d17d15750d0e85f895e868308ec3c1407583fa01d4048433981320d2219bc28d07720e14182432d87d61974305432190ea2c5c733431f87760ac40b380c101210c661fe827d15ce2aba004ca2b00122aea18bc0e501b6006a0f7c2670d75002600481ee83b700240ed41b3801206ca0e7c009039d06ee00481ba8077002401d412580120492012c00900490c460048580860f0024429430580124292181c00921590c060048b8885fb002460242f780122f62156c00905590876004821c85e700245c942ed80122e3a16dc00916150afe0048af0851b0024547423980122a2a11bc009079908be0048450845b0024229422780120f42110c009088d08260048a868403002454141fd801229da0a3c00914c1047600482da8147002450f409b8012304a04cc0091431024600480a2809b0ac410b404b88f2158c708404981d2037435083c51705011e4ed8041829225c2016c50909f9004e45b88d1001e03ac46340118db60e2c3c44009847207f400980110012082400480130022223402388c1127600b460f801a805b004c00880090122026c04c8b75001e232c100893b008222c41fd802d110222dc00d82bb035a072c0ea8c19110a3ae417581471f4500b649d85130059011e009800900220124440893b0e46047449d402d805a24ec0208091009a011c39484290cc612d2024c4e5022200b449d840f1e2d00b649d820101360264048801300120044016850f0a36148429288c116ea220446880fb097208e4446822100ba0de4458402d8472004c00480110096004c0048011005a24ec00d8c97110201240238b9911a2223410090430519012e11388c0805b00240098011111a00b4440801b094e08da016c0130022002446582ed081e010404884b30002226c11688c1009a012c11782bf08ae166c01685ca85db004c00880091196000444d822d118224ec117828c847308e449b41618c2a35e2091c16102450ba64a68122837f06fc09140a58c2a02920ecc1d90245029e053812285cb302409142df8c2a36a20a0c6150281043630a810c850f185414342dd89f6048a16bd11f02450b4e89d812285a318545aa42cfa15e048a164c6151a850afe81d81228577350409142b7a126048a157cbeb02450ab68088122855339ec09142a58c2a1952151c6151ea50a866878122853f342c091429d9f32048a14dce1502450a5e7cf8122852b31f4091428f9e12048a146ca4902450a267208122850b30b4091427f96de048a108c2110245085610a812284fb101c09142798db2048a13ac6dd024509be369812284cb17b409142638c2a19aa130c6470245097e325812284bb1854336425b8ca6048a12bc6490245095632781228433185410c42538c6a048a125c6330245091e3178122848b18c409142438c5a048a11dc6d7024508362f5812283531794091419b8c2a102a0a8c645024503d63268122817b2d6409140418026002400880bd041a246449b82391202066c07a804102a206a207ac013017a24ec29280f50022002428d88c70a1e249c25c820101f6083448c805d04420de44974227991224ea0a8c011017a054423784790baa0674113420d817a05442378475127601340238521085102f60a8846f08ea24ec0268047017a2464215811d8cc624da05ec937040224ec048809b013208ec5ba815108f211d408e8927041a0444009800900222354225831d009a012c11c86b11202091413189331f1619344a18631017a3a44389871b06b20d1c665423b8026002400888d502a21a2c49b82390d5a1aa43588901127e24bc48281d50aaa3bca110c40f1276080418e804d043e410c52e893282a3054449b420387061d243c24151889624ec100804d008e004c004801102a218dc11c89010336246424f82370a26149c215851d0a42249c07a8473118e235400781b1048e250c0c08221127d06a646580011285066e31b804d009618f431f89331e0224ba0a8c93b0402026c04c80910476250c000890f035224040a88b750486048c0cd891916ce249c82182028487350449d4151927605446a0893282a324ec11d8943000218540cd8919121e112404c8151094216b412981a9120208040ff893b009a0124121824b124e111447c4151847624ec00880130012250c000861503362464487809b08961b940d489010402))))) (q (q (q (ReplayFast.packedGroup 6 0x195c54e8665134a18dc15d8025154e0b0c17580a3138e07540a2828d01850516161820102ce2d34061c39b13cd01ce391866314c619944d28657057630640d981cf039600dc03982eb01462c340c880ee80e705e40928fd312b6279c6238c63040d00963918657153a19944d280c3138e07543318a6301ea0514012830501c60d641df86ed05e60c0c84a89e715322a940ff8693038d0096331802512b601cc108c4010e4901ce07a8665134a198c5318657153a030c4e3814500e601740ea85d90c6e08444f381ff18421fc45888b170c3a382c36282ff04062812108c14501ea19944d2866314c6195c54e80c3138e01cc164872480e728ec3a4873d140a2a9487e889f11522c443fd898100e60bb44f382f31a29051606189c70cae2a743318a630cca269407a80251476027436d801107163f4483e90950e2e1d1c5028aa50e4a0fb487e84f90a2e227c4548e5512b62c443fd807313cd030e3318a630cca269407a82eb02c20f047d483b912b6279c1c181fd0716410c06180b51532339459a83430535009601287470e8a20d41c781450e460b744e382eb04221bfc0d1877d077d051601287470536271c16e8722804b3f44012814507320a6c4e382dd06dd05167e880250f060e9c37482b9130100961d9878706820d640fe838d0712038c17a81a30756279c4ad8703003a00943318367028a26921d9c39d014602440d183ab07661bfa1b7cfd104ce0dbc1d3839d014602440d183ab0e020ece3c083be874f1e1c732878303fa20d437481a308f20f9a1b7c36f183e04520a2c14514c50dbe5ad86ad0d3a20d41e88db485bb0b74552873d16b61b9c356869d0f060e6441a42dd8cae2a743318a630cca269407a90fd113e2c5c2098a99190244ac0fa8e2113cd0ae60ce83d307cd08460fe82110f3d0a6e358869f10690846175819501221b6c00883990752339437f86b11069064e15c8090820b0d7c1b3840881170dbc3b2408787a220d2032c06507660414142827d0a060854043406584aa0ecc1d0829b04fa022c142829d085e0fac108801900ca337c0c982dc837706741464031874209541da827d02aa022c1ec842f19ba00c20aac1a3032a0552016c4c304fa00b412a81ba86b72b943b28763194e1a748b1422384de088a0e1c1a305ea0ef20c5c3690e4902a6054818a80b30d740f483a715ca016401e835d03c6070c0f681f1074e31841ad873d0e821cfc38a80bd183e1c940cd8e110442103406d80d1080214141f8817705f20cb60b583b683870e9c630835d0e821cfc389865d0386182c0e2803a83870e9c6308713065901ce03981c2842701cc10940cd80e60332220c07315ed008e0398022803f01cc00f443d80e6316a21dc0731db90db6039836c831701cc0c5443780e6347a21ac0731c1110ce039885e886301cc3df442980e61eda212c07310ad108e03987a6884301cc5e2441d836e08621f4c1a304110e9e1ae81e310750e6e17f83711a690be604e82f886bb1c5c18d435b8e2e0c6c39f835b0c1212343b4435b8e7e1d041fa87130be6354c305434f8e821cfc7084337866e0a3216ec39b07d10a3e14781b0856315142a3871e851f038404780e1001e03a406e8d1711a1023e4a4800f137501ce0398a8c811b0e9c0d1801c811709f41da8426810f14541cf809100ca0e9c21740738e4618dc1ad8a5f084229d41588a910906120414789a100e615547238891112a21d4425808f083a313402e895680e70d6c52f828f134210f421d8433011a022c043834f06ba0d6c52f843d087610cc046808b010e1c9416e836700e50d3e391863706b6297c21e843b086602340458087069e104c039435d817a38f21adc7230cc62a221a7c42106ba29d2147c42114ea0a3c7b3835a85bb108453a82b115220b744ab834f0e491086075897c83770e841b183d704fa0a6c0dd8426882b1cfc838441386ce1c92206c37d0ed10d0e373909a85632a24546840d05622ebc52f8c1f16ce2a041a18a7485632a245468ed9151a104c2068a791502176415888b310b6105453a84210cc6199452f89a105ba2c944ab44218e462a3220ac48509063d2a209ca8d081a2a242098a810c762c244d0441395123b64546435d890a120c240835c881b2a3415d8a8882ab024405182790e0100162418004804f147c013415382aa054a103c63d040d00a61c1802888170d54701412f893e04ba1b7c36f19dd101e2d8852c834f16c40d344038b6215e2200c5b10a510fee2d884b487e316c42d643ed8b6216aa00ec5d300390fa62e6801c87cf174400e43e38b9e00721ecc5d50039068e0d1801c8327064c00e4195832a00721ebc59900390f4e2af801c87a3157400e43cd8ab600721e5c5c7003906860d0801c878f170c00e43c38a0e00721dac50d00390ece291801c8763172400e43ad894600721d5c4ad00390ea62e2801c874f12a400e43a1894e00721cfc5a100390e762d1801c8737167400e43998b3600721c9c59f00390e3e250801c870315b400e437d8ad600721bdc49d00390de62b4801c86e715bc00e436f8ace00721b4c52500390d9e287801c86cb146c00e419d833a00721b1c51900390d8613e824486bf148400e435d897213021a7c4850906120428b8525069d0d6e1a18a80869f29e400e85550972161a1a1c487090612042ec863907b6) (ReplayFast.packedGroup 6 0x2b7409d84bb00d607fc0d4863703ea03242538b1117de1cb40008a2d06a60b72064c2e515ba0dc417f813b09761cb4035852f089207fc0d485f3000228b45298229044a18dc0fa88011656023c1a982dd17de2044409881d11de2fd419e8251025a032409882810d161a54244841d084a44c443084cb0c82103c10283cd062104c60008a2d068a06744c640c985ca2b7425d872d05fe0dc40ff81a90c6e2cac0478353067a04b45fa8251027601ac2978001145a08a411281fb01920a041a283b102a903263968a530c6e1a2c0668695083a1f7442a91310ef203240ad8130868b01c44c683d302990b7622481a901e20d145588285098e0f5c12384ff04f20f0c0d382050d161ba416e875a868b03ec51b413b85ca2b7425d872d00d607fc0d486371656023c09d8a1106a626341a2810f11b61d742aa90c2868b18dc59f413b835204ec898841d0c1e1a2c1ea8e870a8101ae31b81ff03ea0fd456a81ff05ca2b7425b8aa3097618dc84e806b0302259c24480db058e00ec20e406ba13a07fc1728add096e2a8c25d85550e5a1d440d485f314a618dc0fa8043063a2ac42478285074e091c14b8b2b0912023c163841d198a00ec26483eb01b61d3c4b3840700d62d443b887730afa0d6427f8b49068912ee31b8adb152e2b5225bc2e515ba07fc25b81a9000228b431b8ad5213a12ec6908ccd071e1c0c0518155058e11cc1f383d9073e14ac24490c4897706a422582230742081225bc63703fe07d41facad5213a0b1c14b83f4896b003c51b429b8536023a259c00f12c907860f0808e879f006420881c5079d12c63f18aa285cb07fc31b81f5095a2b5417284af84ca20ea256c6370e4512a60078960894f2cac04744a592ba003c54c44a385762aba250ca630aaa29c213bc2770946023c25284a1142112962528a690cae29b2252c3530c6e07544508a6d0bb203d2251c0dd1a2e3a62250c001143606cc5364277933e1994536427380b22de2010c021128d00161ed863f1022212448d8d23193640b4002406b80ba1fc443488db19ee1d543ac868b0d1e1a541398277058e08cc1ea81f700d512762aa8754893718fc1ed8afd170e1a5c24d421380ba18fc1ed8aed083e212457e8b870d2e084a24dc21309a111de1ff8875162e3b24226407380e6395221dc78908ee1e12196c38d065a1e2221bc0a30dda42aa1efc3df087510ce175808e819f12e41ed863f0bb20ffc0674175812606440ba806c82871cb42aa81d502850aae1b2872480d7134425e84bb088101162ec80451aea186c1558d610da201ac45e858308650c8636a84371cc907760ee8320880b147420244998e860164505448b8f061e141c683ec886b001c21a44878352183c30881510d7d10de3c2817707d9084e38584bd1bae084a21ac435086d120605183bc88ff01643b24195877606541dc431f863e0ee20cac1950145114e0ce837908a510e600881a707cd0e6e3bd839d01461bfa190c5e90735023e23f81110642133c4e8848113a6023c24382e78cc60842047c32113a2274c23f8111011e0aec21c8993175e270460f89cd091626dc18484cf05ce0c6c249c28d091b059c044448b88fe01740d581cb12de037418d80e9061a221221cc43913a5121602c911d1b010d2e184834a8903120474e89d2890327442428993090225bc169c19d1c5509fe10f84e5081e410c13f836505a512164e88481090e12144db81bb12dd121e39189d2890b11fc4e980f50cc6410c4e044839a2a0bcc391448188fe0444047832190f2271a067d0e7089a15f43c186c51e92186c2d98cb4815b02b406740558c7a0ffc0ff84b909a221a44378875162e0c84404857f0c3e03f420c841b0bc2177c2498055088111fe8ac894885db0bb44c6447d87122e5c3c484778e8e0fb2238c1a7077d0f2e1e583be88cf15f400e446580023192231c781094911861be83d10389117679484ea88b7176431c8d3c88b314e41f64227898a089a16fc2c105bd0e9e0fa86370d8a185c1d3445787ce0f8c1d0852a88a70d8c1d083d888a311241c783e702ee16ba227c15507cd111e1d086f8888b03ac19a4443a2ca2ecc67680f8883b06a430643b7860a0eda08cc1a1077d014e68b805281530464054811a882f0a1c4b643f183aa43f462f820687d70c3c7d041d783ae356a1d9c0db01ca345c44d43a78352091a1cdc66117350dbe349875c8683016481b4335810e2a82189c2611b023eb430381f1014a132407743038c1611ac37c40879546307c04342dd8a960f9a10cc3990681021e55190f10432271c55080251442000458489a5153a256c16e830314c6017424a87f30ff22e1c3e990fd154a2b944d2895b147a021a181cdcb15410b7615d8aa085730ee41dd819506010a6e0f68288852706540d1823903fa0ee210ec3891a0208e41dc4193882e08720b4c299052602d40b481928433345c7e688c703d635144c041c784fa337a08ec11d0dfd069e0ca81a3012105165728b78810f2a843b18765194e1a7404340c383fe0174103818919b2074c16282cd084101ce19a8313043100960398a050e46198c5318665134a009415d80c307720f041ac816901c6256c0b389e719e6410c0a28a990396104c6a281a682cf0e141048d810e4a0bb40d18037083a460c200414583fe0bfc1038b6b0645030e0398a050e46)) (q (ReplayFast.packedGroup 6 0xb7c3c1403995ae262c0e4800593161a842678ad50e461dac0648725131602244f88d63135e01f410d8ac503aa09ac06e830d063606dc0de80050e2a1334279817d032d001656a830d063606f43928d63135e2b1438f8dfd0e56283c17f83710072244412d8a6d00ba370469280f301ee0012044c0dd04b20c2407087251b021a8404481b7037a08241c283870666052c0cc84f507821c7c05b875f018104f6133813c8527099c24340ad84ce02b2047c293011d087610e808e823b047404741938326023a0a2c145011d014e029808e857f0ecc047402984ce00a20b4c169011d0abe13382f88553099c1a5412b8256023a028c26700a10a96825808e83b7076c047411584ce045214fc2671619017e02f808e853321c404742918722023a139c26706fd08e616d808e844b0afc047421591d2023a109c239011d082e5bd808e80ef01dc047420785b2023a0f9c2670d7d07b6352808e83d7099c36041e584ce1af20efc2e3011d01fe133807e83131adc047416f8d72023a089c299011d043634f808e820f1abc04740f183be023a068c1eb011d01260f2808e80372a8456b800900362b640c48ad51ac62b1402489f101e21c8c53680d104b6023c1398d171b0207ac052810d078903c66b189af02862c52024cac515aa1cb42aa8d63135e03c45088049020e2594139808f0286032c1a98a6d155e04a414f41078aaa358c4d78a4f126a060455787270a2629b424d821300ba20443e68849092e326c72b9137227103c6078804981a20122078cc19006e012418e8ac50e5a15546b189af04ce050c66781f314da1d540de88db11c221d445190fd05ae0ba418c8964809301244c540d1958a1cb42aa8d63135e050c6678a6d0eaa05bc12d401b95422b5c004855515aa0344391828300362b14103808f02260d4c0dc8a108073358c4d78ac504c6144c55784b901f605b200dc00915422b54391865d14da02f40cd8d63135e08544f881ff0c6e155452781b9020e3eb4508896503f20bfc02e8d3901e231fc105808f1afe07b4112871b061e184401c801a841708ac06183590ff20eec3e9820a842b0c241c48e21063e3952089c6371ac626bc0948eb704b629b2068ca2b13162a8400781c880132b54550800913e2358c4d7872508260da41af8aaf12ca29b425c80fb00ba09fc089400995aa2a840c58965001e28ac56a872506d20c2439184131ac6360401b8da7036e006c35080a501a20c4c10a8331161a0e1c004427381b6039468b801a84df01f44c5405780ae3862103cd171ad5074e10a81a683133eb46b5408383fe017410380c3031233640e98b63059a0b143ca8083084505763b282a503ed01f6135807d04b101161ff84b90aaa0f6c31c84d110d221bc4368875162e202458188e1089a2fe420c8c5902ba117c022426b8e8241d2134c273011d0966819834f0ec5094612c808e84970a440474235851e25d2115c3530e660bfc0ff8c2b1022205440e8b270f460cec3ad826b04d208d2114ceb9011d089635186b71c21064617b83050322004422c8db4826304c450541fb834e3f4400883a9073507de3b28ca7080507c64b381f1057625920f8c1f103ee34c43569033128907de0f891671289009e2008027014907c60fb896108fe0d040f841f792ce1c9439189130be6098c289830900070c6c00180a482c717640fb415f92ca058c0af4155874209540aa416386fa058c698907083ef316423b889e83e345ac4a2416387a2058a0e8c6a90605058e1be909882b707c412b8c3482b3345c04741539aca023a09dc6ab011d04c6564830b088504b65a88b110b120ddc73a815902a6058a087c2a9011d041e7d6831681bf009455040c995b2000401e409795960004513400b895a002a015c3590771002e0158ac715aa0b9456e8001145a025c04782eb0c7e29bc31b81ff03ea0c7410f82d50192036c4b3800b156209f4264824b04f2037c1de83a3020e409a06fc00105da28b2005c00b15ba284439c837105fe000451682eb063a0444641881311de037c12586c50ef215f42c283a102aa00741de83e706c633cc7ab80690855037e1fe810f01be2a8a064c097011e032468b88ce821f12e407d8ceb1905033607d8d18819303a44c6409780562b1c31f8a6f15aa0b94115863703fe07d4064809681970dc41a981d0812f26340658add01c2033404b84af06c1025e558875104ce2b1c0008a2d12ce03ec087809714220dc41a98bef03a2205c0ce845308ae216c17d8aa2812f0c2c19c834d05ea12ac0cc8703029a04543408096821f0004516812d021e06cc508410f8e5a0bfc1b8835317de1b8c19e40cd8e2603841b0824512ce2ac41fe80fb01d612c2065cd6915b503260158ac70c7e29bc56a82e50c6e07fc4c680c915b610547d840c995ba03241b880cb142103262a580cb01922842065c001036628b2064cac7000228b41a9804311b62c445f780c908a600c455880e101f6259a064cb1117de03c45a883530e5a074465f810f156215f438c82ae80d709bc69040438e5a1a4c3ad402b95aa01ac0ff81a90c6e00ac2538a111832099c697402b82760b9456e84bb0e5a01ac29781ff0352294c1158229044a18dc0fb804305fe0dc406488db11ce2c4440d880717de2cac0478353067a04b4065813105021a2c06682c70f320f5401540c985ca) (ReplayFast.packedGroup 6 0xbda00bc0d50e7a00140148a110e460aec60f8b09081e01bc05580ed16ce0094044804f1356005c21b40ed8156030e39282bb1612103c00a840101d6030a063caab11ee2582055c0d50e7a01bc002802914220aec60f8b09081e2c9407080250112261a037c2bb183e00145848ac9136607540378b25189a00946358ab280df2c244d982bb081e25a40378015016d01be0028c1f15922c244d981d505761c945b38025035a2e744fa401181aa1d1439e80050052284439182bb0e4a307c584840f0dce1bcc37881eb009e0bf423680db00222d9c0128089131d004639280d50e461bcc37886e7000a307c39e874503d611b406d832d05fa0fb4008806f060a02aa037c7230dce1bcc19687250de2001460f873d0e8a07ac23680db087607f41ac847b05fa013c0148a1105762c2420780c700de02244b68ab301cb0754635406f81be038c076806e81b710e43bf83c7077d035639182bb0e4a2c2406a86e70de62e5c17e80db09160da406140db983e1c8c06a86f30dce2e5c584807300810356002802914220aec60f8b09081e2d6c0678b970f0a0e340fe80a3009e1bfc1d5848b16ce01cc06a40cf96b63f44002802914221c8c15d8725183e2c2420786ed009e02740678b6706ce01cc16480d5804a02244fa40cf85fa0aec58480ab08e20e24061c417128902ae15d8b09081e0054064896c813b0bf460f804f000a00a450882bb1612103c592818b189a0094044896d019e2aca039cc4d009e0c7401f8025000a2ebc20982bb0e4600a4508808905fa01cc4c7408985a20014141855506a604a475b899e80e71cf45ad834303ed013e1dc804f161226aa027c1fd02c2087c00b823b01ea0b3c0278b8b2136425c3a2820d055a1c9200bc38913da0e0c50882ff06b2258461588170fa620543d18a470ed6005c6e5872314d218dc02e80c30235014e1db8119013a1b6c626843a809f07641678408805f115402740159b960e24204802f03b21b6c00a80530156120a029c38900e5005600a8315033d013e3a28320805f0e245d5847c8033358c4d740138032004a002c159000a37ec86b81591fce00160448053002e00146e581591ada013c017815900a60cd404480d506361c5c0728c5101b621bc15d843304522c0c62c83b90d1605a2072c54b0aaa1d9447e40db802e02240298005800a0cd206ac053066a005c04481cb01aa0016002801a81ab00bc029833507b602240ac82bb08b6229c3d28c51198e152c0a988fc805f05648128053183e09a400d401782b2005c06a872302b200bc1309024805f02240888053009e1c9419a81590e46036c06a8225043a03942008121037228440bc80f101ee392c72681450e3a23f40a0857d0b5216ec1098893077200bc0b440f794d226ac4f6826300ba0bfc219811f07721f2c1ac8bc681cb197481240d581ca0224029833502b203c406d80d481e3152c2aa88df11f90396027815900a6022400b822501ca0bf40c6821281cb04443928401002e1c8c12d866300362b940ae40db809e064c14540d5830e05646b6879300a60cd462888730f52013c0ac8c4702f2089400b404f80a60cd4147897500a60cd4007828f128a000406a804f131d035e39587ec81ab0afc06d80e500a602240ac907f1b6a08bc201404f80a60cd40448555001e251407280db189a22dc4c180f109723ff460c804f191503364ed89e7001e252a053c0a71539014e1e484cf1a8a014a009c1c50822004a010c0c9004102de4fa80b712d103264bd82871289030625c85d907b611dc8a440b79566410c538408f87b601743f987f915fa2e1c24d86970fa62fb47038e690ab232ec22040898e4a0da41558089066a0a3c0478944814f12a4513408f801e25d2044c079011e089203cc72506ca0cd41b4835f014e035c0ac8413016e17cc39180cd00f2030406a895d134e2acc251805d0112098c0d588c10866041c0e5803302250306391835f00f2056453880c90112220410a83d106fa1042044c0c906d20d9406e8461018101e6044836506d20d7c0ac841300f2035413b897a80f301e44c1408981120d7c39240f386be2f22053c72508260d941af8369014e27a406a89e0814f035c209843f014d035e03e803c816f01f401e80b706be2f24394865d158902de2098089019a035c55589ab14d2062c15580b70e49035e1348e4b1c9a1c6c14c82ab0035035619a807d046a022405b8793019b012415c81df0782069c09382bd047d032639f82a4818308543b4876501de05bc0f68240816f05647f38367043e029c02e80b7061628440668040816f0c6c0e58e4d066a1c8c31b80c1208627b42ec80b681831c8c31b831b006e072c726805d043e05640828335057603040ed83c11422051c06689ed119a02dc06a85d70e3e094c34182b481831c8c31b831b039639340828335033a069c10383b9057a0b0412985d7130e02de1ed80d6814f0564053408980fa0a2c51889b514e60aac3928413154e0da455a815912d60224053c309047202940e98da68113017425c89f704fe03ec0bd407d85561c941b4813e80970a443064039899e2b5456b8d63135e00e456c8ae5220a25940078a2b16b61c941838db50d1627c4137807d04360bf4135804b158a0b0c33e81d509161e0c65484f709e2048c18680a680fb36d483f8763080604f429c8cff017a))) (q (q (ReplayFast.packedGroup 6 0xc539897b0366284401f800501ba0aec5d088e1114643f44cf80e9170a2202010c2ab0049004e008803d0006004c079802114e2104c4bd819d06e609ac0ca908308a23552010c725002200f4009836501be0d9c01080f3000e00dc0278051016e0aea028c011007a004c010804f000e057c15d8041000a07540d6404f843e17cc003800503760aa201bc011007a004c01b8b0912da0dcc71b4037931e0b4c4d94021983e00dc56440138026008476c8037930e09ac07c87632066063a014c011007a206489b802e8043040c009c013004200a4008803d004a2c2401b85711c6d00de01b873f1c6500de5ae896c8053004c014402180260084014cb09136500865848013099e17cc0038e370bba001438b873f0e821d7c18d85b7053e00dc81980ee8027001c009917f12d1004e009802100522d9c5d78011007a25ec0d98a110576245c06f821f000e001402780411b020a342468a4c809f075439c863b0bb207fc89b837105fe204440a8be30d2e2134420824d0f7100a6010800700520b9c3914029899e11147b6897a8043087c2f98007081e001415d8021005203ac15480c88053103c0038210804300140ea8011007a0aec02e840f043e2d9c01281ad08b6010445487a90041009e2498d808043004401e82bb000e0a340bc8167022e0c7c5a6401587fe0c2431f805d043e02946d381af03ea320478988b3109e106c02d83de8027000c0094011800600041b5801100060004003896b0042005420580048043000c03e401580060004009c35b15bd004600183a5183e025c0008007027e3db4539896b10661fd400889b500ba12540024011800600041454007983e2c2479980110006062c00a8007004e2844014801314e200844d98adf06e2038c05082ba802700fc0028c4d00260aea014cacb15920dc40718029007f0d4c00240298162313455540138e661a4c00983710196038c8058a648027000c53989b500260f6c31f85551d59009e00a8027024a0bd404c400781ce004400a82bb189a062c00180df00522b2c534892d148e26ac555863d03fe16141ff81cd089a21ec404884d00b6187c31085e10bbe1b3401f832b01fe03f42148431000e10f41ee8054807f00143a88081093204c48b28051176500be4c381b3010100a600a818b0576037c62680030052269c4da803f133d00a606f8b21000a313401482ba802b0044001803d012e00044da8003007a00045398015164a2a9a00ac03d0c7e0f6c002891f05750046001801106d23ccc00a8caf0e5203d4017811906b2038c027820913da27844ca8079082603944f4404f80220da47998015034232bc394802f0232013c00183ab003a0f6429c8c4d0b5d013e049817300d900be0d080a30dee05d400e401580060052008c2bb000600440178f33066e27dc4f689e1132a32bc28f851701be27a401fc585020100be0088003007a00041b5402787760d44092401588ca00f2009cb25004900460018725164a11942938517066a00f4008833713c100460018465007a004419b89e88023000c232803d000a039419b89ec8007000c60f87fd0006005439285170576001400984cf1b960044013803f005e02b42508a7121fa1a4c804402f805e1cf44bd823120ea355201fc0050053075463590ec804f000c391863705761c9428b8b090026372c00a833f133e31ac0e5835d0182058c2a585550d162e9c4d94021989a2aca009c003164a0cd2001c003066a004401e8015004e000c01580210aaa003c0028013007e1d743498028807f004401e8027000600ac0108b09001e251c15d80050026238445190fd00532514053865703cd00861aa800480271a2c5848011007a003c4a38021004e000c01580150aaa0aec6e58029007e402c3ae82cb014e239c354869b1072004c1d787470b4a336a01fc68b0276402c05340218006256c4a882bb002200f400a80270056372c0148401094a2d7c02280a68007008458482bb06122d9c001402181d600fc6e58011007a2f9c1ab80210575009e008803d009e07c40078335009e2c246e5801505762d9c0138724809f1dac027803f1b96004401e8b09057633f4010404f802200f4043800f22fd00ae4b4800f154900560798014805325540078a62802f195c33289aa802b004401e8b09000a062c00b8015183e0aec39187250556029c31b8367010e1a4c1ed800f18b2251c4ae889f123e12e40b180d701990056014818b002200f400a89688053062c008803d0e7a057c007808a802f062c008803d12aa005600782ab0669004600880150e561cf43a48b091422001460f8dcb057629a44cf8a710bb243f41a98b03025200a400b841305560bfc532802509721c42014cb1d0941005e00a87470e8a00440798d5513c21c8c1c783890e4a0bcc1e580da802b005c00a86ed0e45005600880151b962cda00acdcb043e005c11d86c5002200a460f804f00de299400a89e103fe2fdc45a80531032255407d802b0651014e00b801108c6014a00ac38900a60052037cc1f002201cc7d489e080533f4401440179fa2005c014c1a705ed005e3c2838d01460d641018a110f062e5c0088b09183e0bf415d8dcb009e27844cf807308b21d9453880c90112038a008c0110e8e3f4403a82f5002e1e0c84d83990186064404e401780221d1c39186e7019d0046008801703f6) (ReplayFast.packedGroup 6 0x58e037876882c32b940afc06f0ec9054e0a98ac682470f9c01f86fe8207048c01e8480812b0c2c04a81030426024409a83bc82bb04d4048415b807a0eea0a9c0031589040e075810302a5025607581050129054e0918348814b03c4086814d0149042e01f81ee81f302b408d40f5835210740f9810701da03661218043081102960788118810b03d4042409584a20d1a007c00f0669013608b81130145010e0568014807f010c01f8003154600bc0ab4043814a01cc0018adb02a6013402180f902ba26c4563809713e607fc03480d9021600f470640438742054c04a86590e020bd40518201021a05dc00e83b5008502560a980f9009a000c04b8095136218ec563409586b20254219811e812b00a40a980f9009a01cc001854b012a27ca026c04d014b0294379811e809b054c23c8073074203e412a87010866057401681eb012e010c0268296814b055401f833502a6152c03980030052056c380843305ea05740ca810d15b61cb44d88ac714de022c052415d80d2035a0adc6f5023d055e00180c7001e28b20a9c4790cfa054a0aac2f1023f00f41e0410d820203fc04840f98cce0e845b8404f829a013c07c404580b608b2021c09700520e940178479000601a4021810d1a41010e23c854b00e6000c03480471a421a6c56d8ac714222ac404580c700860dc417f8044812b2b6c508822b1361024e04a8093023e070a0a9c00300d234820a6c71301de03b407cc3cf0485013607880a3009a04041328119022e090c07780ed01f20f3c204849f08f21be20a5c0ef025303b4690408b81162b6a03ac2e100e9014602884150006348435681290ed1052612a8156828f003c03e4145945601cc517407780ee005a0a0c255088d019e216842700ce0fea09fc05d1cda311a05bc0b70e3d04e61068107002a094c056840881e703cc08c4017829a005a09bc381002d01de03b8016826b066400b41338aea005a098c573002d04a62bb8016824f04e400b4125826a005a091c133002d048609b8016823f1dac1d1411d8ed616ba00ac7830029046e3c3801482331e1400a41178f120052089c39d0029041e13a8014820b0e5400a4103872e0052080c38d002903fe1c5801481fb169400a40f98b52005207bc383002903d61c4801481e71b6c00a40f184760052077c747002903b63a2801481d71d2400a40a99b1a02a2074c00f0fc100c60e08164805b00b4018409d80060272025c1e1009503966b181f88157012405540e38352056a070c1510445037e100816881bb001416a40db87a2359a06cc003213d035e001909c81ab000c7d940cf8172083a066ca6f000629b2065c939000624d2064c3990029031e4b3800312c9030e5298003149d02161848085063e0cc2060c47503e502de06c83488163000c55040ad87260052055c1df0495029e2aa873306a617cc53780a581123ada03cc01515aa01e484f40a195aa024c00a83ab023a1c0c12e823a813b155400b8adb082a3ec46b44099831a005a04bc28d07d20652045c35314210226844800314de18fc563406987a6005a032c3a102aa09f41da8065085e0f6403481c71921021e2b180168107082c0ef8c3904950206229801680fb00dc19a402b805628ba03cc747043101d613c86fa80e701cc028c74100a101ce20a80031f661034690406f86e6005a036c0011459018602989b080b703a400b405581ba005a029c0030031014683a8016809f086400a40458f56236a01fc379002d00f60ce8016802b005456c403781d6005a017c0e1002d00a60278194804f0d541b7402580ba32ec041402185461c9a00bc98d0006262a00ac00315b9004e1ec83e701460e7c295401187b20f9c1eb852a800f0e3c0304003802e104c00a8007002200f400b8c1f12c22d9c06f8013000600dc48989470286001200bc007002a254401b840f0026257400b8021099e1004394865701ea01144b04021800e00545f44017802a001c00b82ab12b5005e00a80071612251c4ae801300061cb401b82bb002e307c4b0401799ea2d5c4a54015802200f4013802501d60084008803d004e00945b38037002e0aec31c8003000e260c2c28d7b0d9a0054584896c802b25dc4c1840f002a0322013c2bb0026005c00180210e5a00dc2aa80050d2617f200bc2bb006e103c008803d000e00a460f8017043e00bc5558b67004e4092017c011007a307c00180130042261c0d98a11007e03ac05880de805300a400bc0170e4500a600180130042004401e805116ce307c06f89ed0aaa00a44738c15007e00ba028c037000e031c0108037081e001c32b8729080203ac0644021802200f40108723006e004401e80070cae199407a80511356104c06381bb130d014601b83db01ea199431b8013002200f400284130d26316444f88a710ea213c02889a712da3dc40dd814880a301741f8841b00820ffc0dd8982809f02640d181ce800700dc008803d000e000c4b58c1f1596013c15580df07b61c8c31b866501ea26d42ec805d000a104c0ea81b51569013e3918013002200f40278b6701be15540018c1f159600dc33289b5000a1a4c0ea8ef2809f000c008803d009e2f0c012404f80062ad401b800712d6004c60f8acb081e133c2aa83db097210042688caf0e5221bc4da80f5101201741ff8c9a806f372c01b8c1f14d100de0098011007a)) (q (ReplayFast.packedGroup 6 0x1a2c0c280868033006456a4091816a03c40a480ab05ea029203fc07f0122049400b40cb805a032a05dc0c3016a09f416b80ba8047041405a802281eb030c1228eb30485000607a800080cb01940004007800e000206bc0d70001040e72580008097012c00040e381c60002080c485000103ce149800081db0774000405980b20002073c1d100010386070800081bf0a6c00040bd817a000206ac25f0001032e0df8000818706a400040bf8306000205dc289000102d612b800081670a7400040b1850a0002057c151000102ae097800080bf017c00040a9840a0002053c0bf0001028e0d2800081432964000409da262000204dc737000102662448000812f4434000400b8016123a047cfad0001023635980008113333400040878c1e0002042c1e30001020e32c800081030fcc000407383120002037c60b000101ae308800080c3184c000405d894e000202bc13b0001014e32f8000805b07a4000402787de0002012c65d000100660878000801717cc000400580a22b52000c001000a00040ac883a8013089c20240018002002c01b80088003000c2a0815300160004029806f0032033408884cf004a0f6c06580c300061a4c04b803d02aa009c03081d501120174301808f1482227c45488a700ae0b1443a87a9109e107c64d8491005a1394686852b08cd00b609f8be0804b032c06186930c72316444f88a9012e055458887a90ff6009c01280608033002c037800300320204551401980160e8403780530006000400c8153012e00f4013815500c201cc12a802d156203ec035844f0afa343443f88770f5220645c3808302ea0c92041c3a506ea0ddc054406b8016000c0008751021604dc034806b028101ce0a981d500160e8403780010d261d4400c8b1b19521b1416186ff077a048c01f811502ee05bc1ec406f800601b400c4053800628da000c00b003200040a2807900e62b54209800b00e6358c06d8019007a01bc08f8765055e1cfc08e80a08017002c02980718ea200dc00d4053807201f2005c0030a8201c400c80530e5a054c3498003093a050c4708a6f10da228c87e8e9304aa2ac413e800b004e0adc41d400b8032054c03880530d261cb424e88e1114621b401780c711b6239444c809d1aa2239c3fd8b1103aa209c1f280cb018645740058e07016610d2005c1530d260064396849d11b600bc06388e51132239c09687a903aa209c1f283e111c2050c06580c3001617d45888323064e0dd46af83f70842093c3de407180c2000c136405380a201e2026c2fb1561007e07780fd0235006600c800515aa007c219808c809301240ef812b078203dc08680df016a02ec05586810105008e1068107048d00660a9805303aa006400f802f018e021c3a8869300462b5400d8723052a2d9c31b80cd155e0174046808505863bfc4f84023810e007c00c800302a60134029854101e2008c50887330ea2000c045869303aa0274053875b04aa052447382c301460bd41708807050204040528071022e127c0b8809b0df211e400b4087803e013403c8ae50ec601440768119002a04f456a803902021c94058850b07d901e656d800315ad014e00f807900c1008e07581688033014c0118019043e021c00d4079811a0bbc180810d01320eea011c053005e007c0a98003018e2b6c34980af21fa227c45487fb162218ec0ea80cb0186021401381ff1952015c49181d7058601e450881090f2a008a057c01f015e0182011c2ff06da008a057c2f1011b0f041dc81350219021e56a87230e4a1474131404580aa011203cc0eb01ee03cc1de811b02d6057200fc01f1ac600bc0ab401f803e014e0268ae50ea21d943b1808702660354015c0390669007e00f81470361007e00f8be701ce007a013c9f3000627c200fc01f00a609c200fc07903620cd40268153005605e40ea82cb061215543498355004e006c06382b311ce2384001817f1072201c3fd886d1eb60a0413d8359054e02bc1978ab103ea317411983e1003d01e60d8808d1362054c19a804d005627cc2aa817905960754349802706aa30a44738839100e3d6c13d8359049201e4508402b805e00aa076c763194e19f40f240a180e601bc0b183e718ee0792026c161009a056c09c404d809a04e40808301023d02560768107023101e60758468809b00dc09c804d010a0102026c079027200f40a98335011a26c456d802f12ce025400e8ab101f612e456a80a11422022c17f873300f605b41ac80f1009a0ef2050c0eb01ee0c2c0818348812b054c56d869303aa24e4529813914de022402e83db07e2023c301823d114e0b0c42783bd15aa107c1ac80f701e21244508808b024601ec0568ab0811b000c00d4079806e04e403c8005010a27ca03cc179027200f4002833515b6025450882ff0e6601e4056801d15aa10cc1de810d0756028401f83e6803b02b401e83b5011a00741f1810d06f601a4094811a80f326c409c803d02a62ac407d84b902da044c56a8079086602840b34113807a05ec1ac83bd0426044c08d80ef01da348409b837b07cd05ee0748c82812b03dc04a4179800a28da0bac3290e1a002c6d64139805e04e40abc15700f904e601781b1096601f2082c0ed027103ce075810501e5052612a8149171602920b9c0f7068d05be1da811c82d303dc08c4167821a0ef20b2c10d0235) (q (ReplayFast.packedGroup 5 0x1c4b38271001601040ff8037154600a450882ff001a007455880fb01d20c9a006c001001601040148a11010609c401b8aa3007a44dc40b885b001a00fc01d400d87420f641f383b50099001e0178ad500fa2b6c0038967001a2844045801311b62c4400840138e66020c2aa875b0d1600ea008c0010016010417f808304e207fc89b8327064603ec1ac8ab1003e035c01d400d820a3062003c05515aa040c02b8083013201840038236800302f4000800b820a3602003c08101a20182000c019001600dc5518085005e259c00c8007000200dc0088013001a04dc0a58d21020e008c04a8043006203fc10b400d8032001c024803d009e00dc00680ad0a560f64067814f002d00360618019000e004401e804f07ce0034067814b002e11bc23580d3013a01aa009c019000e0124508803d000227cc56d8037154600740168ab1011601ec1ac83ba802300f407780c900d2046c1f3810d018a047a006c0070032005408d83e7020e04341d68d20800f006402f80068017016406d808d0ec5001e017806d0026001c00c8ad50026030c2248037015e02a4034805d00da002c136803d0022024c37a86e9077a091c22482bd042e003403f4013806602d44f9800b14220dc417f826d12ce01b401b8aa300322b5403283a115623a842be8069089d001e00c803701862b5405780d7015201bc03a838f000e11cc0d38012801701cc005806d003200f456a8037018602bc06b80a1013200d2039c00b006500ee02a80a2806700640618ad5074202240708d20801701b44b3826d0e9a1154224830b006e2a8c4f98019007a01a406e8127002e0ce41a68273006602e404f80f307f20f5420783e70076002a02fc05902bd012e047915a809300dc06180eb061603dc07c80b6805b02d401e80c3005a0c3402582b101de0324034807702c900b606f8073016a030c081808700be038c07a8237079e03bc745400181960354061802d010e11d40278049000240e405281f2807712e407d857d08ba2df201ac037018601bc054803b006a04dc0908016809f030c07880af01220e8405580e1009d019605a8064814b043404a40658166003403240918122030c07880e70299024606180f101b10066002803715460064042c4b514590066052801915aa00dc06180f1015e090c0738409029a02a400a80fd01ad006601b8aa304da029456d80190122021455880e31d2a02c4508808b1f8d021605a80c301660a8405d8085020e030404340b1806e030c07580f702e602dc04f80b0814b09b456d80a515aa00dc06180af01420416042883a814b28dc05a872d13e600dc55180c303022ac405980bb010a) (ReplayFast.packedGroup 3 0x178001006e003c06340018362000400280030e46040403c4003800a000c03840058016000600380010096014488240018002001c002819b00f201440728ad5082600e47bc8334800f00bc0008007001218f43a8800503360e9402381ff018e3b94006800300363de4557400d811e20ea004c00500aa023c04d803700b6011405f888d044208bc0298d20800f0334002c0070ea2001400180250e521474015835e800b0014003c02f000e0094004835f0e5100260008007004a000c010801b004a000c013851d014e025c03380ed00c6112422581310011001e0178ad50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h56 h58 h59 h60 h64 h74 h90 h92 h94 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z4054,Z932,Z932⟩,Z1787,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z303 7),Z3733,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1102,Z4120,Z1102,Z1102⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2736 101)⟩,⟨⟨Z515,Z3900,Z515,Z515⟩,(R u57 Z1250 57),(R Z2220 u123 123),(R Z2910 u128 128)⟩,⟨⟨Z775,(R Z3971 u14 14),Z775,Z775⟩,Z1582,Z2385,Z3257⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z4070,Z971,Z971⟩,Z1849,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z332 71),Z3776,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z4136 u56 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2051,Z2784⟩,⟨⟨(R u74 Z573 74),Z3921,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1358,Z2266,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z803,Z3988,Z803,Z803⟩,Z1604,Z2415,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3644,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1018 u92 92),Z4088,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u37 Z1885 37),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z4152,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u57 Z2080 57),Z2804⟩,⟨⟨(R u74 Z679 74),Z3937,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1473,(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z851 65),Z4005,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2462,Z3401⟩⟩,⟨⟨⟨Z179,Z3675,Z179,Z179⟩,⟨Z1067,Z4104,Z1067,Z1067⟩,(R u37 Z1910 37),Z2689⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3876,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1217,(R u74 Z2158 74),Z2855⟩,⟨⟨(R u7 Z725 7),Z3954,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1557,Z2361,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z897,Z4038,Z897,Z897⟩,Z1729,(R u57 Z2503 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z945,Z4058,Z945,Z945⟩,Z1813,Z2580⟩,⟨⟨(R u7 Z312 7),Z3753,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1112,(R Z4124 u56 56),Z1112,Z1112⟩,(R u101 (R u71 Z1988 71) 101),Z2748⟩,⟨⟨Z535,Z3906,Z535,Z535⟩,(R u121 (R u90 Z1265 90) 121),Z2251,(R u57 Z2925 57)⟩,⟨⟨(R Z780 u14 14),(R Z3975 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,Z1586,Z2392,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,Z4074,Z977,Z977⟩,Z1866,Z2626⟩,⟨⟨(R u7 Z339 7),Z3783,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z4140,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2055,Z2791⟩,⟨⟨(R u74 Z585 74),Z3925,(R u74 Z585 74),(R u74 Z585 74)⟩,(R (R Z1366 u28 28) u59 59),Z2271,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z807,Z3992,Z807,Z807⟩,Z1609,Z2427,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3653,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,Z4092,Z1023,Z1023⟩,(R u101 Z1891 101),Z2676⟩,⟨⟨Z387,Z3833,Z387,Z387⟩,⟨Z1187,Z4156,Z1187,Z1187⟩,(R u121 Z2106 121),Z2819⟩,⟨⟨(R u74 Z691 74),Z3941,(R u74 Z691 74),(R u74 Z691 74)⟩,(R Z1496 u94 94),Z2325,(R u121 Z3144 121)⟩,⟨⟨Z859,Z4009,Z859,Z859⟩,(R u37 (R u1 Z1677 1) 37),Z2479,Z3430⟩⟩,⟨⟨⟨Z188,Z3707,Z188,Z188⟩,⟨Z1080,Z4108,Z1080,Z1080⟩,Z1931,Z2693⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3880,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1222,(R (R Z2191 u44 44) u59 59),Z2888⟩,⟨⟨(R u71 Z739 71),Z3958,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1562,Z2368,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u90 Z905 90),Z4042,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1749,(R u121 Z2523 121),Z3485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R Z4062 u60 60),Z956,Z956⟩,Z1819,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z319 71),Z3758,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1123 u94 94),Z4128,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2011,Z2770⟩,⟨⟨Z546,Z3912,Z546,Z546⟩,(R u121 Z1274 121),Z2256,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z790,(R Z3979 u14 14),Z790,Z790⟩,Z1591,Z2404,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4078,Z989,Z989⟩,Z1870,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z343 7),Z3789,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z4144 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2059,Z2795⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z3929,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R Z1390 u92 92) u123 123),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z814 1),(R Z3996 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1629 u28 28) u64 64),Z2435,Z3373⟩⟩,⟨⟨⟨Z155,Z3660,Z155,Z155⟩,⟨Z1032,(R Z4096 u56 56),Z1032,Z1032⟩,(R u101 Z1898 101),Z2680⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3841,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1199,Z4160,Z1199,Z1199⟩,(R (R Z2138 u44 44) u58 58),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z707 7),Z3946,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1504,Z2335,Z3158⟩,⟨⟨Z871,(R Z4013 u56 56),Z871,Z871⟩,(R u101 (R u65 Z1703 65) 101),(R Z2485 u128 128),Z3436⟩⟩,⟨⟨⟨Z247,Z3713,Z247,Z247⟩,⟨Z1090,Z4112,Z1090,Z1090⟩,(R u101 Z1935 101),(R u37 Z2703 37)⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,Z1226,Z2197,Z2897⟩,⟨⟨(R u71 Z746 71),(R Z3963 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1566,Z2372,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u90 Z910 90),(R Z4046 u56 56),(R u90 Z910 90),(R u90 Z910 90)⟩,Z1753,Z2537,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z966,Z4066,Z966,Z966⟩,(R Z1839 u44 44),Z2613⟩,⟨⟨(R u71 Z327 71),Z3762,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1128 u94 94),Z4132,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2034 u56 56),(R Z2777 u56 56)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z3916,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u121 Z1280 121),Z2260,(R u121 Z2942 121)⟩,⟨⟨Z798,Z3984,Z798,Z798⟩,Z1597,Z2409,Z3327⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3619,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z994 u28 28),Z4084,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1876 37),Z2650⟩,⟨⟨(R u71 Z364 71),Z3816,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z4148,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u57 Z2067 57),Z2799⟩,⟨⟨Z635,(R Z3933 u60 60),Z635,Z635⟩,Z1447,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z843 65),Z4001,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2456 u44 44) u64 64),Z3385⟩⟩,⟨⟨⟨Z159,Z3666,Z159,Z159⟩,⟨Z1051,Z4100,Z1051,Z1051⟩,Z1905,Z2685⟩,⟨⟨(R u65 Z431 65),Z3868,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z4164 u56 56),Z1210,Z1210⟩,(R (R (R Z2143 u10 10) u44 44) u58 58),Z2839⟩,⟨⟨(R u7 Z716 7),Z3950,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1553,Z2346,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z891,Z4034,Z891,Z891⟩,Z1724,(R u57 Z2490 57),Z3445⟩⟩,⟨⟨⟨Z288,Z3719,Z288,Z288⟩,⟨Z1097,Z4116,Z1097,Z1097⟩,(R u101 Z1939 101),(R u37 Z2716 37)⟩,⟨⟨Z500,Z3896,Z500,Z500⟩,Z1231,Z2203,(R Z2906 u128 128)⟩,⟨⟨Z758,(R Z3967 u14 14),Z758,Z758⟩,Z1574,Z2377,(R Z3237 u59 59)⟩,⟨⟨Z921,Z4050,Z921,Z921⟩,Z1760,Z2560,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3528,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z4055,Z935,Z935⟩,Z1788,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z304 7),Z3739,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,Z4121,Z1103,Z1103⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2740 101)⟩,⟨⟨Z519,Z3901,Z519,Z519⟩,(R u57 Z1251 57),(R Z2221 u123 123),(R Z2911 u128 128)⟩,⟨⟨Z776,(R Z3972 u14 14),Z776,Z776⟩,Z1583,Z2386,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3599,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z4071,Z973,Z973⟩,Z1850,(R Z2620 u59 59)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3778,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),(R Z4137 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2052,Z2786⟩,⟨⟨(R u74 Z576 74),Z3922,(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R Z1363 u28 28) u59 59),Z2267,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z804,Z3989,Z804,Z804⟩,Z1605,Z2418,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1020 u92 92),Z4089,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u37 (R Z1888 u5 5) 37),(R (R Z2673 u56 56) u60 60)⟩,⟨⟨(R u71 Z369 71),Z3824,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,Z4153,Z1182,Z1182⟩,(R u121 Z2093 121),Z2805⟩,⟨⟨(R u74 Z683 74),Z3938,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1487,(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z853 65),Z4006,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1659,Z2468,Z3424⟩⟩,⟨⟨⟨Z183,Z3689,Z183,Z183⟩,⟨(R Z1072 u69 69),Z4105,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u37 Z1911 37),Z2690⟩,⟨⟨(R u74 Z479 74),Z3877,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1219,(R Z2164 u122 122),Z2856⟩,⟨⟨Z728,Z3955,Z728,Z728⟩,Z1558,Z2365,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u90 Z899 90),Z4039,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1730,(R u57 Z2506 57),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z4059,Z948,Z948⟩,Z1814,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z315 7),Z3754,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,(R Z4125 u56 56),Z1115,Z1115⟩,(R u101 (R u71 Z1997 71) 101),Z2753⟩,⟨⟨Z538,Z3907,Z538,Z538⟩,(R u121 (R u90 Z1268 90) 121),Z2252,(R u57 Z2926 57)⟩,⟨⟨(R Z782 u14 14),(R (R Z3976 u14 14) u56 56),(R Z782 u14 14),(R Z782 u14 14)⟩,Z1588,Z2394,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3612,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z980,(R Z4075 u56 56),Z980,Z980⟩,Z1867,Z2627⟩,⟨⟨(R u7 Z340 7),Z3784,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z4141,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2056,Z2792⟩,⟨⟨(R Z597 u92 92),Z3926,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1367 u59 59),Z2273,Z3105⟩,⟨⟨Z809,Z3993,Z809,Z809⟩,Z1614,Z2430,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,Z4093,Z1025,Z1025⟩,(R u101 Z1892 101),Z2677⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,Z4157,Z1193,Z1193⟩,(R u121 Z2109 121),Z2821⟩,⟨⟨(R u74 Z696 74),Z3943,(R u74 Z696 74),(R u74 Z696 74)⟩,(R Z1497 u94 94),Z2329,(R u121 Z3149 121)⟩,⟨⟨Z864,Z4010,Z864,Z864⟩,(R u37 (R u1 Z1678 1) 37),(R Z2482 u128 128),Z3432⟩⟩,⟨⟨⟨Z189,Z3708,Z189,Z189⟩,⟨Z1083,Z4109,Z1083,Z1083⟩,(R u101 Z1932 101),Z2696⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3881,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1223,(R (R Z2193 u44 44) u59 59),Z2891⟩,⟨⟨(R u71 Z740 71),Z3959,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1563,Z2369,Z3211⟩,⟨⟨(R u90 Z907 90),Z4043,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1750,(R u121 Z2525 121),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z4063,Z958,Z958⟩,Z1822,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3759,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z4129,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2022,Z2771⟩,⟨⟨Z551,Z3913,Z551,Z551⟩,(R u121 Z1276 121),Z2257,(R u121 Z2939 121)⟩,⟨⟨Z791,Z3980,Z791,Z791⟩,Z1592,Z2406,Z3321⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3616,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z991 u28 28),Z4079,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1873 37),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z344 7),Z3791,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z4145,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2060,Z2796⟩,⟨⟨Z628,Z3930,Z628,Z628⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2285 37),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z823 1),Z3997,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1631 u28 28) u64 64),Z2437,Z3380⟩⟩,⟨⟨⟨Z156,Z3661,Z156,Z156⟩,⟨(R Z1046 u5 5),(R Z4097 u60 60),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1899 101),Z2681⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3854,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1205 u56 56),Z4161,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R (R Z2140 u10 10) u44 44) u58 58),Z2833⟩,⟨⟨(R u7 Z710 7),Z3947,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1509,Z2340,Z3178⟩,⟨⟨Z876,(R Z4014 u60 60),Z876,Z876⟩,(R u101 (R u65 Z1704 65) 101),(R Z2486 u128 128),Z3437⟩⟩,⟨⟨⟨Z259,Z3715,Z259,Z259⟩,⟨Z1091,Z4113,Z1091,Z1091⟩,(R u101 Z1936 101),(R u37 Z2706 37)⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,Z1227,Z2198,Z2898⟩,⟨⟨(R u71 Z748 71),(R Z3964 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,Z2373,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z913,(R Z4047 u60 60),Z913,Z913⟩,Z1754,Z2541,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3589,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z968,Z4067,Z968,Z968⟩,(R Z1842 u44 44),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z328 71),Z3763,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,Z4133,Z1129,Z1129⟩,(R Z2035 u56 56),Z2780⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z3918,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2261,(R u121 Z2943 121)⟩,⟨⟨Z799,Z3985,Z799,Z799⟩,Z1598,Z2411,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z995 u28 28),Z4085,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1879 37),Z2651⟩,⟨⟨(R u71 Z365 71),Z3817,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z4149 u56 56),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2070 57),Z2801⟩,⟨⟨Z644,(R Z3934 u60 60),Z644,Z644⟩,Z1469,(R u101 Z2307 101),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z845 65),Z4002,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2458 u44 44) u64 64),Z3386⟩⟩,⟨⟨⟨Z160,Z3668,Z160,Z160⟩,⟨Z1054,Z4101,Z1054,Z1054⟩,(R u37 Z1906 37),Z2686⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3873,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨Z1212,(R Z4165 u60 60),Z1212,Z1212⟩,Z2145,Z2841⟩,⟨⟨(R u7 Z720 7),Z3951,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1554,Z2356,(R Z3183 u58 58)⟩,⟨⟨(R u90 Z892 90),Z4035,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1726,(R u57 Z2493 57),Z3446⟩⟩,⟨⟨⟨Z290,Z3721,Z290,Z290⟩,⟨Z1098,Z4117,Z1098,Z1098⟩,(R u101 Z1941 101),(R u37 Z2719 37)⟩,⟨⟨Z503,(R Z3897 u14 14),Z503,Z503⟩,Z1233,Z2205,(R Z2907 u128 128)⟩,⟨⟨Z764,(R Z3968 u14 14),Z764,Z764⟩,Z1579,Z2380,Z3251⟩,⟨⟨Z922,Z4051,Z922,Z922⟩,Z1763,(R Z2562 u58 58),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z938,Z4056,Z938,Z938⟩,Z1791,Z2568⟩,⟨⟨(R u7 Z305 7),Z3750,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1106,Z4122,Z1106,Z1106⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2742 101)⟩,⟨⟨Z529,Z3902,Z529,Z529⟩,(R u57 Z1253 57),(R Z2222 u123 123),(R u57 Z2923 57)⟩,⟨⟨Z777,(R Z3973 u14 14),Z777,Z777⟩,Z1584,Z2388,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3602,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,Z4072,Z974,Z974⟩,Z1852,Z2621⟩,⟨⟨Z334,Z3780,Z334,Z334⟩,⟨(R u7 Z1141 7),Z4138,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2053,Z2788⟩,⟨⟨Z579,Z3923,Z579,Z579⟩,(R (R Z1364 u28 28) u59 59),Z2268,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z805,Z3990,Z805,Z805⟩,Z1606,Z2420,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1021 u92 92),Z4090,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u101 Z1889 101),Z2674⟩,⟨⟨(R u71 Z370 71),Z3825,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1183,(R Z4154 u56 56),Z1183,Z1183⟩,(R u121 Z2100 121),Z2806⟩,⟨⟨(R u74 Z685 74),(R Z3939 u14 14),(R u74 Z685 74),(R u74 Z685 74)⟩,(R Z1494 u94 94),(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨⟨(R u65 Z854 65),Z4007,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u37 (R u1 Z1666 1) 37),Z2470,Z3425⟩⟩,⟨⟨⟨Z185,Z3690,Z185,Z185⟩,⟨(R Z1075 u69 69),Z4106,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u37 Z1912 37),Z2691⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3878,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1220,Z2170,Z2858⟩,⟨⟨(R u71 Z733 71),(R Z3956 u56 56),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1559,Z2366,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u90 Z901 90),Z4040,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1732,(R u121 Z2516 121),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z4060,Z950,Z950⟩,Z1817,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z316 7),Z3756,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R Z4126 u60 60),Z1118,Z1118⟩,(R u101 (R u71 Z1999 71) 101),Z2758⟩,⟨⟨Z540,Z3908,Z540,Z540⟩,(R u121 (R u90 Z1270 90) 121),Z2254,(R u57 Z2927 57)⟩,⟨⟨Z787,(R (R Z3977 u14 14) u60 60),Z787,Z787⟩,Z1589,Z2395,Z3318⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3613,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z982,(R Z4076 u60 60),Z982,Z982⟩,Z1868,(R Z2641 u123 123)⟩,⟨⟨(R u7 Z341 7),Z3786,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z4142,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2057,Z2793⟩,⟨⟨Z599,Z3927,Z599,Z599⟩,(R Z1388 u92 92),Z2275,(R u57 Z3106 57)⟩,⟨⟨Z810,Z3994,Z810,Z810⟩,(R Z1627 u28 28),Z2432,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3656,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1028,Z4094,Z1028,Z1028⟩,(R u101 Z1895 101),Z2678⟩,⟨⟨(R u1 Z401 1),Z3837,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1194,(R Z4158 u56 56),Z1194,Z1194⟩,Z2112,Z2824⟩,⟨⟨(R Z702 u94 94),Z3944,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1498 u94 94),Z2330,(R u121 Z3150 121)⟩,⟨⟨Z865,Z4011,Z865,Z865⟩,(R u101 (R u65 Z1692 65) 101),Z2483,Z3433⟩⟩,⟨⟨⟨Z190,Z3710,Z190,Z190⟩,⟨Z1087,(R Z4110 u56 56),Z1087,Z1087⟩,(R u101 Z1933 101),Z2697⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3882,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1224,(R (R Z2194 u44 44) u59 59),Z2892⟩,⟨⟨(R u71 Z742 71),(R Z3960 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1564,Z2370,Z3225⟩,⟨⟨(R u90 Z908 90),Z4044,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1751,(R u121 Z2529 121),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,Z4064,Z961,Z961⟩,Z1830,Z2594⟩,⟨⟨(R u71 Z321 71),Z3760,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z4130,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2026,Z2773⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3914,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R u121 Z1277 121),Z2258,(R u121 Z2940 121)⟩,⟨⟨Z794,Z3982,Z794,Z794⟩,Z1594,Z2407,Z3322⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u28 28),Z4080,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1874 37),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3792,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z4146,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2061,Z2797⟩,⟨⟨Z629,(R Z3931 u56 56),Z629,Z629⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2291 37),(R u57 Z3116 57)⟩,⟨⟨Z833,Z3998,Z833,Z833⟩,(R (R Z1632 u28 28) u64 64),Z2444,Z3382⟩⟩,⟨⟨⟨Z157,Z3663,Z157,Z157⟩,⟨(R Z1047 u5 5),(R Z4098 u60 60),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u101 Z1901 101),Z2682⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3861,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1206 u56 56),(R (R Z4162 u56 56) u60 60),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R (R Z2141 u10 10) u44 44) u58 58),Z2834⟩,⟨⟨(R u7 Z713 7),Z3948,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1515,Z2341,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z877,Z4015,Z877,Z877⟩,Z1712,(R Z2487 u128 128),Z3439⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3716,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨Z1092,Z4114,Z1092,Z1092⟩,(R u101 Z1937 101),(R u37 Z2710 37)⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,Z1228,Z2200,Z2901⟩,⟨⟨(R u71 Z749 71),(R Z3965 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,Z2374,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z917,Z4048,Z917,Z917⟩,Z1755,Z2544,Z3510⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z969,Z4068,Z969,Z969⟩,(R Z1843 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z330 71),Z3764,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z4134,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2048,Z2781⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3919,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1341,Z2263,(R u121 Z2944 121)⟩,⟨⟨Z800,Z3986,Z800,Z800⟩,Z1600,Z2412,Z3330⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R Z996 u28 28),Z4086,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1880 37),Z2657⟩,⟨⟨(R u71 Z366 71),Z3820,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R Z4150 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2074 57),Z2802⟩,⟨⟨(R Z647 u69 69),Z3935,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1470,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z847 65),Z4003,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1656 u94 94) u128 128),(R (R Z2460 u44 44) u64 64),Z3388⟩⟩,⟨⟨⟨Z161,Z3670,Z161,Z161⟩,⟨Z1058,Z4102,Z1058,Z1058⟩,(R u37 Z1907 37),Z2687⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3874,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1213,(R Z4166 u60 60),Z1213,Z1213⟩,(R u74 Z2147 74),Z2843⟩,⟨⟨(R u7 Z722 7),Z3952,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1555,Z2358,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,Z1727,(R u57 Z2497 57),Z3449⟩⟩,⟨⟨⟨Z293,Z3722,Z293,Z293⟩,⟨Z1100,Z4118,Z1100,Z1100⟩,Z1957,(R u101 Z2729 101)⟩,⟨⟨Z509,(R Z3898 u14 14),Z509,Z509⟩,Z1235,(R Z2217 u123 123),Z2908⟩,⟨⟨Z765,(R Z3969 u14 14),Z765,Z765⟩,Z1580,Z2382,Z3252⟩,⟨⟨Z924,Z4052,Z924,Z924⟩,Z1765,(R Z2563 u58 58),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3534,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z940,Z4057,Z940,Z940⟩,Z1799,Z2571⟩,⟨⟨(R u7 Z306 7),Z3752,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,Z4123,Z1109,Z1109⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2745 101)⟩,⟨⟨Z532,Z3905,Z532,Z532⟩,(R u57 Z1254 57),Z2250,(R u57 Z2924 57)⟩,⟨⟨Z778,(R Z3974 u14 14),Z778,Z778⟩,Z1585,Z2389,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3604,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,Z4073,Z976,Z976⟩,Z1865,Z2624⟩,⟨⟨(R u7 Z335 7),Z3782,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z4139,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2054,Z2790⟩,⟨⟨(R u74 Z583 74),Z3924,(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R Z1365 u28 28) u59 59),Z2269,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z806,Z3991,Z806,Z806⟩,Z1608,Z2424,Z3338⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3652,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1022 u92 92),Z4091,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u101 Z1890 101),Z2675⟩,⟨⟨Z386,Z3830,Z386,Z386⟩,⟨Z1184,(R Z4155 u60 60),Z1184,Z1184⟩,(R u121 Z2102 121),Z2817⟩,⟨⟨(R u74 Z689 74),Z3940,(R u74 Z689 74),(R u74 Z689 74)⟩,(R Z1495 u94 94),(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z856 65),Z4008,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 (R u1 Z1672 1) 37),Z2474,Z3427⟩⟩,⟨⟨⟨Z186,Z3696,Z186,Z186⟩,⟨Z1076,Z4107,Z1076,Z1076⟩,(R u37 Z1913 37),Z2692⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3879,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1221,Z2188,Z2886⟩,⟨⟨(R u71 Z736 71),(R Z3957 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1560,Z2367,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u90 Z904 90),Z4041,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1735,(R u121 Z2519 121),Z3481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,(R Z4061 u56 56),Z952,Z952⟩,Z1818,(R Z2591 u122 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3757,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1121,(R Z4127 u60 60),Z1121,Z1121⟩,(R u101 (R u71 Z2000 71) 101),Z2762⟩,⟨⟨Z541,Z3910,Z541,Z541⟩,(R u121 (R u90 Z1271 90) 121),Z2255,(R u57 Z2928 57)⟩,⟨⟨Z788,(R Z3978 u14 14),Z788,Z788⟩,Z1590,Z2401,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z4077,Z986,Z986⟩,Z1869,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z342 7),Z3787,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1151,(R Z4143 u56 56),Z1151,Z1151⟩,Z2058,Z2794⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z3928,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R (R Z1389 u92 92) u123 123),Z2276,(R u57 Z3110 57)⟩,⟨⟨Z811,(R Z3995 u56 56),Z811,Z811⟩,(R (R Z1628 u28 28) u64 64),Z2434,Z3372⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨Z1030,(R Z4095 u56 56),Z1030,Z1030⟩,(R u101 Z1896 101),Z2679⟩,⟨⟨(R Z410 u10 10),Z3839,(R Z410 u10 10),(R Z410 u10 10)⟩,⟨Z1196,(R Z4159 u60 60),Z1196,Z1196⟩,Z2117,(R Z2829 u56 56)⟩,⟨⟨Z705,Z3945,Z705,Z705⟩,Z1502,Z2332,Z3155⟩,⟨⟨Z868,Z4012,Z868,Z868⟩,(R u101 (R u65 Z1698 65) 101),(R Z2484 u128 128),Z3434⟩⟩,⟨⟨⟨Z191,Z3712,Z191,Z191⟩,⟨Z1089,(R Z4111 u60 60),Z1089,Z1089⟩,(R u101 Z1934 101),Z2700⟩,⟨⟨(R u74 Z488 74),Z3883,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1225,(R (R Z2195 u44 44) u59 59),Z2895⟩,⟨⟨(R u71 Z745 71),(R Z3961 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1565,Z2371,Z3231⟩,⟨⟨Z909,Z4045,Z909,Z909⟩,Z1752,(R u121 Z2532 121),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z964,Z4065,Z964,Z964⟩,Z1831,Z2601⟩,⟨⟨(R u71 Z322 71),Z3761,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),Z4131,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2029,(R Z2776 u56 56)⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z3915,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R u121 Z1279 121),Z2259,(R u121 Z2941 121)⟩,⟨⟨Z796,Z3983,Z796,Z796⟩,Z1595,Z2408,Z3324⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3618,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z993,Z4083,Z993,Z993⟩,(R u37 Z1875 37),Z2647⟩,⟨⟨(R u71 Z363 71),Z3795,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z4147,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2064,Z2798⟩,⟨⟨Z631,(R Z3932 u56 56),Z631,Z631⟩,(R Z1393 u123 123),Z2299,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z840 65),Z4000,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1653 u92 92) u94 94),Z2450,Z3384⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,⟨(R Z1049 u5 5),Z4099,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 (R Z1904 u69 69) 101),Z2684⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,(R Z4163 u56 56),Z1209,Z1209⟩,(R (R Z2142 u10 10) u58 58),Z2837⟩,⟨⟨(R u7 Z714 7),Z3949,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1525 u14 14) u26 26),Z2343,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z880,Z4016,Z880,Z880⟩,Z1723,Z2488,Z3443⟩⟩,⟨⟨⟨Z287,Z3718,Z287,Z287⟩,⟨Z1094,Z4115,Z1094,Z1094⟩,(R u101 Z1938 101),(R u37 Z2712 37)⟩,⟨⟨Z499,Z3895,Z499,Z499⟩,Z1229,Z2201,Z2904⟩,⟨⟨(R u71 Z751 71),(R Z3966 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1572,Z2375,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z919,Z4049,Z919,Z919⟩,Z1758,Z2553,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3593,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,Z4069,Z970,Z970⟩,(R Z1844 u44 44),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z331 71),Z3775,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z4135,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2049,Z2783⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z3920,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1353,Z2265,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z801,Z3987,Z801,Z801⟩,Z1603,Z2414,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1017 u92 92),Z4087,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u37 Z1883 37),Z2663⟩,⟨⟨(R u71 Z367 71),Z3822,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z4151,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2076 57),Z2803⟩,⟨⟨(R Z651 u69 69),Z3936,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1471,(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z849 65),Z4004,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1657 u92 92) u128 128),(R (R Z2461 u44 44) u64 64),Z3390⟩⟩,⟨⟨⟨Z164,Z3672,Z164,Z164⟩,⟨Z1060,Z4103,Z1060,Z1060⟩,(R u37 Z1908 37),Z2688⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3875,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1215,Z4167,Z1215,Z1215⟩,(R u74 Z2156 74),Z2850⟩,⟨⟨(R u7 Z723 7),Z3953,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1556,Z2359,Z3192⟩,⟨⟨(R u90 Z895 90),Z4037,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1728,(R u57 Z2499 57),Z3467⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3724,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1101,Z4119,Z1101,Z1101⟩,Z1958,(R u101 Z2732 101)⟩,⟨⟨Z512,Z3899,Z512,Z512⟩,(R u57 Z1248 57),(R Z2219 u123 123),(R Z2909 u128 128)⟩,⟨⟨Z768,(R Z3970 u14 14),Z768,Z768⟩,Z1581,Z2383,Z3253⟩,⟨⟨Z926,Z4053,Z926,Z926⟩,Z1773,(R Z2565 u58 58),Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
