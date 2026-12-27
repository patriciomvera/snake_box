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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 33538393350157) (lf 16107880534) (lf 33538393350157) (lf 33538393350157)) (lf 1695943) (lf 132507057873125)) (node (node (lf 1695919) (lf 15301640199) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 136903762043081) (lf 16712007896)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405471) (lf 105784551419033653416149022) (lf 3244301)) (node (node (lf 24741763391523) (lf 16644571200) (lf 24741763391523) (lf 24741763391523)) (lf 8486466157489704943750) (lf 129757943210180) (lf 3375425))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 129753983303820) (lf 16644882534) (lf 129753983303820) (lf 129753983303820)) (lf 132506252353681) (lf 9298240007368016167084)) (node (node (lf 14027071633) (lf 102264782405656) (lf 14027071633) (lf 14027071633)) (lf 1499289) (lf 104576584825608357357961242) (lf 17114816699)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (lf 35738356162593) (lf 1843297) (lf 3473689)) (node (node (lf 127005338443943) (lf 1966147) (lf 127005338443943) (lf 127005338443943)) (lf 8560226109437932765320) (lf 1071984270166769830) (lf 3539273))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 1744981) (lf 140203907735727)) (node (node (lf 1745053) (lf 11275567144) (lf 1745053) (lf 1745053)) (lf 94905178124557991190806554) (lf 68725987057749) (lf 69827243663455)) (node (node (lf 14966579351) (lf 125356540198966) (lf 14966579351) (lf 14966579351)) (lf 1630403) (lf 1013430876934635680) (lf 3326247)) (node (node (lf 57727649128457) (lf 16644636744) (lf 57727649128457) (lf 57727649128457)) (lf 1925325) (lf 136905372803301) (lf 3490133))) (node (node (node (lf 112711552835717) (lf 12483354682) (lf 112711552835717) (lf 112711552835717)) (lf 106114751783085) (lf 1540282755446259734) (lf 8892402629997261095088)) (node (node (lf 6715326495144419672198) (lf 2031772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356244527) (lf 139103053652125) (lf 3187075)) (node (node (lf 106113677893777) (lf 126456320278586) (lf 106113677893777) (lf 106113677893777)) (lf 125908377215173) (lf 57731139264581) (lf 3359031)) (node (node (lf 96218878664867) (lf 2031823) (lf 96218878664867) (lf 96218878664867)) (lf 14027432133) (lf 7181459499) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 125359358771296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 2214731785) (lf 1966087) (lf 2214731785) (lf 2214731785)) (lf 34638307680279) (lf 136904298930389) (lf 8389615707)) (node (node (lf 10805813403) (lf 139649252048936) (lf 10805813403) (lf 10805813403)) (lf 105015911309487) (lf 123710025195735) (lf 3244303)) (node (node (lf 55528088969221) (lf 13423370312) (lf 55528088969221) (lf 55528088969221)) (lf 57729796874309) (lf 13208364209916567371814) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 16913399932) (lf 3288719399) (lf 3288719399)) (lf 1728595) (lf 9298240007367613317292)) (node (node (lf 3422740499) (lf 109961363914776) (lf 3422740499) (lf 3422740499)) (lf 1581209) (lf 14832853147) (lf 68726792364093)) (node (node (lf 4228112407) (lf 138550008840236) (lf 4228112407) (lf 4228112407)) (lf 1441187619047702560) (lf 1585320401457348640) (lf 3244315)) (node (node (lf 6715398561535624495238) (lf 16912449603) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 647245) (lf 57731273498665) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 186922681647172) (lf 9372026984762365821102)) (node (node (lf 30238247673875) (lf 12886179904) (lf 30238247673875) (lf 30238247673875)) (lf 137451705688234) (lf 123709890977949) (lf 1720444884831944766)) (node (node (lf 53328528793625) (lf 138550679928886) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 6778806307) (lf 3457321)) (node (node (lf 10920940892388331929608) (lf 14228774996) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1925315) (lf 128108474212521) (lf 3424599))) (node (node (node (lf 253969) (lf 1105987) (lf 253969) (lf 253969)) (lf 97318390276241) (lf 122609976533143) (lf 1007715)) (node (node (lf 1261025489527685128) (lf 100066832859176) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356211743) (lf 9298167940976811278492) (lf 3285391)) (node (node (lf 7084274890716363292816) (lf 139650460008506) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377182341) (lf 59930162274341) (lf 3506487)) (node (node (lf 129205167038635) (lf 17047347326) (lf 129205167038635) (lf 129205167038635)) (lf 14832738501) (lf 16846266603) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 138553498501216) (lf 97318390292621) (lf 97318390292621)) (lf 12396644407632502292496) (lf 132507057823917)) (node (node (lf 5436088337) (lf 16912449543) (lf 5436088337) (lf 5436088337)) (lf 1396149973036711958) (lf 123709622395033) (lf 8523833403)) (node (node (lf 121506572230797) (lf 11543273516) (lf 121506572230797) (lf 121506572230797)) (lf 140200551866527) (lf 123710025162911) (lf 3358995)) (node (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (lf 12101532530700077023240) (lf 131407277777123) (lf 3211591))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 139654889193596) (lf 4228243499) (lf 4228243499)) (lf 6107619411) (lf 69826438324271)) (node (node (lf 10403111059) (lf 117657945423896) (lf 10403111059) (lf 10403111059)) (lf 16711688345) (lf 14698569883) (lf 14020088513050138345532)) (node (node (lf 10805829787) (lf 12214362166) (lf 10805829787) (lf 10805829787)) (lf 12953575585) (lf 123709890961617) (lf 3178785)) (node (node (lf 26940786663461) (lf 13422420040) (lf 26940786663461) (lf 26940786663461)) (lf 745551) (lf 132506789404901) (lf 3457357))) (node (node (node (lf 6198790635083801870468) (lf 1278087) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 14832804051) (lf 132507192107185)) (node (node (lf 47832447000599) (lf 1278031) (lf 47832447000599) (lf 47832447000599)) (lf 35738222026797) (lf 139103322218709) (lf 140204578824383)) (node (node (lf 53330676293657) (lf 13087752250) (lf 53330676293657) (lf 53330676293657)) (lf 55530236715013) (lf 15772459235) (lf 3309867)) (node (node (lf 32438747504683) (lf 15034081376) (lf 32438747504683) (lf 32438747504683)) (lf 5436448837) (lf 8855486620552901755048) (lf 3359067))) (node (node (node (lf 647215) (lf 1105999) (lf 647215) (lf 647215)) (lf 132503030833297) (lf 999917878962077846) (lf 811059)) (node (node (lf 153933775577096) (lf 13087604776) (lf 153933775577096) (lf 153933775577096)) (lf 34638576148527) (lf 53332690034775) (lf 3449251)) (node (node (lf 1335331) (lf 12885549120) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 13134568224772871192612) (lf 3440955)) (node (node (lf 1053937981860438178) (lf 126458065109076) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14832738445) (lf 1941613) (lf 3391845)))) (node (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 96768634470540) (lf 16644866148) (lf 96768634470540) (lf 96768634470540)) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 14026940557) (lf 10470227992) (lf 14026940557) (lf 14026940557)) (lf 12819292327) (lf 9150593986187708924056) (lf 16980599003)) (node (node (lf 990879889489084556) (lf 13892943916) (lf 990879889489084556) (lf 990879889489084556)) (lf 9371810785588483047582) (lf 140202699579551) (lf 3326231)) (node (node (lf 56628540203047) (lf 15301640259) (lf 56628540203047) (lf 56628540203047)) (lf 128107132035271) (lf 127008828350631) (lf 3408201))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (lf 7449600047) (lf 14698602707) (lf 132507192090855)) (node (node (lf 1745043) (lf 16107372568) (lf 1745043) (lf 1745043)) (lf 34638710399019) (lf 53332555817045) (lf 16980590812)) (node (node (lf 10671579287) (lf 13893025846) (lf 10671579287) (lf 10671579287)) (lf 581699) (lf 8302034753247350751392) (lf 3506467)) (node (node (lf 57727649128487) (lf 123158724870216) (lf 57727649128487) (lf 57727649128487)) (lf 12175328519692063703106) (lf 132506789404873) (lf 3375445))) (node (node (node (lf 1207006482650996740) (lf 11543830572) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 35737416572945) (lf 52232641372183) (lf 132507057856721)) (node (node (lf 118209782161559) (lf 15033663584) (lf 118209782161559) (lf 118209782161559)) (lf 1423172670715281452) (lf 139103322218653) (lf 140204511707326)) (node (node (lf 106113677910173) (lf 116560715481146) (lf 106113677910173) (lf 106113677910173)) (lf 97926681079912863791333380) (lf 15772442787) (lf 3457325)) (node (node (lf 32438747488291) (lf 15436734566) (lf 32438747488291) (lf 32438747488291)) (lf 7315497029) (lf 7315742819) (lf 3244383))) (node (node (node (lf 1433745) (lf 14362001415) (lf 1433745) (lf 1433745)) (lf 7084346957107568115856) (lf 136903762043093) (lf 2056403)) (node (node (lf 1270064574955216914) (lf 116559507521576) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 69823216672815) (lf 53332690001951) (lf 3547567)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 98531217821735768159698950) (lf 1062977070778040516) (lf 3326269)) (node (node (lf 59926672416811) (lf 139652204838996) (lf 59926672416811) (lf 59926672416811)) (lf 647239) (lf 68726792429613) (lf 3539301))))) (node (node (node (node (node (lf 1106053) (lf 3506535) (lf 1106053) (lf 1106053)) (node (lf 59927477755949) (lf 16644751446) (lf 59927477755949) (lf 59927477755949)) (lf 1827023) (lf 139104396091627)) (node (node (lf 927837191354318982) (lf 15301927012) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 119311441666201) (lf 2056315)) (node (node (lf 837756402579759250) (lf 16107503656) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200686117051) (lf 105785658228184424664121374) (lf 3326221)) (node (node (lf 55528088969251) (lf 138551351017536) (lf 55528088969251) (lf 55528088969251)) (lf 1646665) (lf 1892455) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 129754184654988) (lf 138553901154406) (lf 129754184654988) (lf 129754184654988)) (lf 8855446076609906966728) (lf 8855504637150434525356)) (node (node (lf 14027202705) (lf 105563317338136) (lf 14027202705) (lf 14027202705)) (lf 2039991) (lf 14967087323) (lf 16846250171)) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (lf 35738221944865) (lf 53332690051153) (lf 3490073)) (node (node (lf 127005338427555) (lf 1966275) (lf 127005338427555) (lf 127005338427555)) (lf 8560262138234951729288) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 51132995625029) (lf 140203773485287)) (node (node (lf 1745029) (lf 11544002604) (lf 1745029) (lf 1745029)) (lf 105015911211163) (lf 68725718556749) (lf 69826438225983)) (node (node (lf 14966841503) (lf 126456051843126) (lf 14966841503) (lf 14966841503)) (lf 1728707) (lf 1859683) (lf 3375401)) (node (node (lf 10920688686960707141640) (lf 138551887888456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1794255) (lf 132506789388489) (lf 3539285))) (node (node (node (lf 112711552966797) (lf 12885426183) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849709) (lf 122610110882003) (lf 1085498367919390896)) (node (node (lf 7895918115861830975622) (lf 16912711804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356244511) (lf 9298167940976811344076) (lf 3195139)) (node (node (lf 123705863938193) (lf 16107651130) (lf 123705863938193) (lf 123705863938193)) (lf 117111478853765) (lf 59930162520133) (lf 3408183)) (node (node (lf 102816082665643) (lf 16912449615) (lf 102816082665643) (lf 102816082665643)) (lf 14832771277) (lf 109412288176133265261609002) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 126458870415456) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53331750395921) (lf 139104127639725)) (node (node (lf 3288473609) (lf 1966215) (lf 3288473609) (lf 3288473609)) (lf 30239992635415) (lf 123709622493337) (lf 8389615675)) (node (node (lf 121506840682651) (lf 100067101294636) (lf 121506840682651) (lf 121506840682651)) (lf 105015911309471) (lf 140202833862875) (lf 3260687)) (node (node (lf 1368103) (lf 1597519) (lf 1368103) (lf 1368103)) (lf 44535120437257) (lf 13208337187768711561254) (lf 3547567))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (node (lf 4228259887) (lf 17047617662) (lf 4228259887) (lf 4228259887)) (lf 5839167571) (lf 1957999)) (node (node (lf 10109185075051814371347) (lf 10201194520) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 2040001) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 6375596055) (lf 139649520484396) (lf 6375596055) (lf 6375596055)) (lf 1441187619047604256) (lf 1585320401457250336) (lf 3277083)) (node (node (lf 8486285992611741450374) (lf 16913031292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 630851) (lf 57731273269289) (lf 3293515))) (node (node (node (lf 40134926082057) (lf 10200743943) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 1531274456545771588) (lf 9372022478413690945710)) (node (node (lf 47830433718291) (lf 1278019) (lf 47830433718291) (lf 47830433718291)) (lf 137451705688218) (lf 139103053766869) (lf 1720444884026638398)) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (lf 55530505183301) (lf 6913024035) (lf 3506473)) (node (node (lf 10920940892388331913224) (lf 14362001487) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1925339) (lf 136905372803273) (lf 3473751))) (node (node (node (lf 385041) (lf 1597575) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 999917878962176198) (lf 1007699)) (node (node (lf 153933775577110) (lf 102265856147496) (lf 153933775577110) (lf 153933775577110)) (lf 69823350956087) (lf 9298154428528259072156) (lf 3326211)) (node (node (lf 8265006124671624773784) (lf 12885450816) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 7822338331541218279556) (lf 13134568226422340206660) (lf 3522871)) (node (node (lf 102816082649251) (lf 117661971955796) (lf 102816082649251) (lf 102816082649251)) (lf 15906480325) (lf 15906726059) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3260783) (lf 1597603) (lf 1597603)) (node (lf 130304007577771) (lf 139653010145376) (lf 130304007577771) (lf 130304007577771)) (lf 123709085556937) (lf 139104396091597)) (node (node (lf 5436219409) (lf 16912539772) (lf 5436219409) (lf 5436219409)) (lf 1396146124410372118) (lf 136903761928345) (lf 8255266875)) (node (node (lf 10805813389) (lf 13087637548) (lf 10805813389) (lf 10805813389)) (lf 140200551833775) (lf 140202833862815) (lf 3211543)) (node (node (lf 56628003282983) (lf 14362894422) (lf 56628003282983) (lf 56628003282983)) (lf 12101532530700077006856) (lf 128108608643239) (lf 3227975))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (lf 7449468971) (lf 14430150867) (lf 69826438291503)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 16711491737) (lf 16846119067) (lf 1711436585126035516)) (node (node (lf 10805829783) (lf 13087719478) (lf 10805829783) (lf 10805829783)) (lf 106115624206496) (lf 123709890961569) (lf 3359011)) (node (node (lf 22542605918217) (lf 13893173320) (lf 22542605918217) (lf 22542605918217)) (lf 876623) (lf 136904835916005) (lf 3178833))) (node (node (node (lf 7379454317793297612932) (lf 11274616839) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737416605737) (lf 14832836821) (lf 132507192074449)) (node (node (lf 47832447049751) (lf 1695900) (lf 47832447049751) (lf 47832447049751)) (lf 68723839311931) (lf 123709890928797) (lf 140204578693311)) (node (node (lf 53330676293649) (lf 109963645616186) (lf 53330676293649) (lf 53330676293649)) (lf 55531042086981) (lf 15369789603) (lf 3375405)) (node (node (lf 32438613270563) (lf 15301640271) (lf 32438613270563) (lf 32438613270563)) (lf 6241787981) (lf 9150634525732254580904) (lf 3490139))) (node (node (node (lf 9961593105864873607174) (lf 1695879) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 999917328870719638) (lf 679987)) (node (node (lf 10805780631) (lf 109962437656616) (lf 10805780631) (lf 10805780631)) (lf 34638576148511) (lf 69825498701915) (lf 3482023)) (node (node (lf 2617548835) (lf 13893107776) (lf 2617548835) (lf 2617548835)) (lf 56630687899719) (lf 13134568226422339960868) (lf 3522875)) (node (node (lf 1053944579064422562) (lf 16107864148) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15906480269) (lf 68726792478821) (lf 3424613)))) (node (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 129754184655018) (lf 138553766936676) (lf 129754184655018) (lf 129754184655018)) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 10805715081) (lf 92369177608216) (lf 10805715081) (lf 10805715081)) (lf 104465886920854) (lf 1794139) (lf 16980598971)) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (lf 9371806279240076607646) (lf 8265145767599913156766) (lf 3375385)) (node (node (lf 88858040197222780681601030) (lf 15302418532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 128107668906121) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 14430134419) (lf 140203907735787)) (node (node (lf 1286297) (lf 16644243480) (lf 1286297) (lf 1286297)) (lf 94905178124558541550665770) (lf 68725987057755) (lf 139105000063196)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (lf 680003) (lf 1013431976714764448) (lf 3522851)) (node (node (lf 57727112241161) (lf 125357748158536) (lf 57727112241161) (lf 57727112241161)) (lf 1695949) (lf 132506789404841) (lf 3391829))) (node (node (node (lf 95118293082253) (lf 12214255623) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 1540282755446358086) (lf 132507057660081)) (node (node (lf 118208171532435) (lf 15302099044) (lf 118208171532435) (lf 118208171532435)) (lf 1423205656064114732) (lf 139103053717709) (lf 140204511576254)) (node (node (lf 123705863954589) (lf 117660227125306) (lf 123705863954589) (lf 123705863954589)) (lf 117111747322053) (lf 8634112179769926238370) (lf 3522861)) (node (node (lf 10994736874783114616866) (lf 1966159) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167947789) (lf 7315742763) (lf 3277151))) (node (node (node (lf 1695889) (lf 14362402902) (lf 1695889) (lf 1695889)) (lf 8855301943827497287824) (lf 123709622509769) (lf 1859795)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672799) (lf 69825498701855) (lf 3383707)) (node (node (lf 15235080355) (lf 125357211287616) (lf 15235080355) (lf 15235080355)) (lf 127008023060679) (lf 129757943210210) (lf 3277119)) (node (node (lf 59926403964965) (lf 123159664394326) (lf 59926403964965) (lf 59926403964965)) (lf 778319) (lf 68726792233005) (lf 3359079))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 59926672416781) (lf 138552827412566) (lf 59926672416781) (lf 59926672416781)) (lf 1958095) (lf 132507057873069)) (node (node (lf 1187857) (lf 15435874311) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 136903762043033) (lf 8523849851)) (node (node (lf 981871590655615122) (lf 16644374568) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117039) (lf 105785658228184424395685918) (lf 3162383)) (node (node (lf 24741763391493) (lf 139650862661696) (lf 24741763391493) (lf 24741763391493)) (lf 44535120453701) (lf 61029808136231) (lf 3440961))) (node (node (node (lf 9592613182895642705925) (lf 3539315) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 8265082710607389065360) (lf 9298240007368015970476)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711688375) (lf 14832853203) (lf 16846119099)) (node (node (lf 2080595991) (lf 16107536428) (lf 2080595991) (lf 2080595991)) (lf 11806208975238779502624) (lf 53332689952801) (lf 3522841)) (node (node (lf 127005875298467) (lf 2031683) (lf 127005875298467) (lf 127005875298467)) (lf 8560262142083443769480) (lf 1908841) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 3473791) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 1531274456545771588) (lf 140203773452463)) (node (node (lf 954848893111255172) (lf 12215091254) (lf 954848893111255172) (lf 954848893111255172)) (lf 138001528610971) (lf 123709890978005) (lf 1720444884832075870)) (node (node (lf 1318945) (lf 16107618358) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 6913040483) (lf 3408169)) (node (node (lf 10920940892388331929636) (lf 139651399532616) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1925327) (lf 132506789388457) (lf 3359063))) (node (node (node (lf 918828891648401540) (lf 12886007872) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849705) (lf 122610110881991) (lf 1085498367650955440)) (node (node (lf 1253401) (lf 17046929534) (lf 1253401) (lf 1253401)) (lf 69823350956091) (lf 8265136760400524181660) (lf 3227907)) (node (node (lf 123708011454621) (lf 16644522042) (lf 123708011454621) (lf 123708011454621)) (lf 125907571875973) (lf 59930430971973) (lf 3424567)) (node (node (lf 102815948431523) (lf 16913129596) (lf 102815948431523) (lf 102815948431523)) (lf 15906513101) (lf 16040960235) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 16107962464) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53331750363153) (lf 139104396091621)) (node (node (lf 5435957257) (lf 2031623) (lf 5435957257) (lf 5435957257)) (lf 34638307581975) (lf 136903762026697) (lf 8523833451)) (node (node (lf 10537361549) (lf 102266124582956) (lf 10537361549) (lf 10537361549)) (lf 140200551866551) (lf 123710025195679) (lf 3293455)) (node (node (lf 30239321546787) (lf 14227767363) (lf 30239321546787) (lf 30239321546787)) (lf 12101532530700077023300) (lf 13208364209916567142438) (lf 3178821))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 16913465468) (lf 7449485359) (lf 7449485359)) (lf 6107603027) (lf 69826438324327)) (node (node (lf 1237139) (lf 13892780056) (lf 1237139) (lf 1237139)) (lf 2039977) (lf 16846151899) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (lf 1441187618913386528) (lf 1585320401323032608) (lf 3326235)) (node (node (lf 8486322024707362447494) (lf 17046683715) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 745549) (lf 57731139051561) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 10201653272) (lf 110511187435657) (lf 110511187435657)) (lf 26941189365801) (lf 186923151433796) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 1597596) (lf 30238650343447) (lf 30238650343447)) (lf 137451504222362) (lf 121510733455517) (lf 14093884496544365527102)) (node (node (lf 35736342700049) (lf 105565599039546) (lf 35736342700049) (lf 35736342700049)) (lf 55531042054213) (lf 7181459491) (lf 3522857)) (node (node (lf 11879653543) (lf 14362992726) (lf 11879653543) (lf 11879653543)) (lf 1053962173398220994) (lf 136905372803241) (lf 3490135))) (node (node (node (lf 647185) (lf 13422362631) (lf 647185) (lf 647185)) (lf 106114751766673) (lf 999917878962176150) (lf 1007667)) (node (node (lf 153933305790472) (lf 105564391079976) (lf 153933305790472) (lf 153933305790472)) (lf 69823350956079) (lf 9298167940976408625308) (lf 3350935)) (node (node (lf 8265006124671624741008) (lf 13087801408) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8412634141899923931268) (lf 13134568226422340206628) (lf 3359035)) (node (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (lf 13758931085) (lf 16040943787) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130303739125901) (lf 126459138850916) (lf 130303739125901) (lf 130303739125901)) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 10805715085) (lf 17046683655) (lf 10805715085) (lf 10805715085)) (lf 1396149973036613654) (lf 8265118743802991411352) (lf 17114833147)) (node (node (lf 14832378013) (lf 109962706092076) (lf 14832378013) (lf 14832378013)) (lf 140200551833759) (lf 140202699612375) (lf 3227927)) (node (node (lf 56628540153895) (lf 15033172035) (lf 56628540153895) (lf 56628540153895)) (lf 119310502125765) (lf 131407277777095) (lf 3342663))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (lf 4228243495) (lf 14698586323) (lf 13503516619794991923246)) (node (node (lf 1253523) (lf 125354526933016) (lf 1253523) (lf 1253523)) (lf 1116998272919339160) (lf 9224371956933029675162) (lf 139105000063196)) (node (node (lf 12819112095) (lf 109963377180726) (lf 12819112095) (lf 12819112095)) (lf 1597507) (lf 123709890896033) (lf 3391779)) (node (node (lf 57727112241189) (lf 116561655005256) (lf 57727112241189) (lf 57727112241189)) (lf 876611) (lf 128108608659657) (lf 3211601))) (node (node (node (lf 1155085) (lf 11275395112) (lf 1155085) (lf 1155085)) (lf 26941055115281) (lf 990910679573217476) (lf 132507192074417)) (node (node (lf 84023517438318590189256710) (lf 14228357204) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723570860077) (lf 139103322218701) (lf 140203773386943)) (node (node (lf 10625756950164884619280) (lf 12482895930) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 46734412128261) (lf 15772475619) (lf 3391789)) (node (node (lf 58826892337187) (lf 15302516836) (lf 58826892337187) (lf 58826892337187)) (lf 7315529805) (lf 1925227) (lf 3162463))) (node (node (node (lf 1187975) (lf 14227767303) (lf 1187975) (lf 1187975)) (lf 132503030800529) (lf 123709622509781) (lf 1666398938913718322)) (node (node (lf 1269787) (lf 11274936360) (lf 1269787) (lf 1269787)) (lf 69823216705591) (lf 53332690034719) (lf 3514795)) (node (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (lf 98530627489893313900199942) (lf 130307766132963) (lf 3195197)) (node (node (lf 1417261) (lf 16644735060) (lf 1417261) (lf 1417261)) (lf 8707854109071898083468) (lf 68726792478765) (lf 3457381)))) (node (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 139653278580836) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709085524113) (lf 130307497500845)) (node (node (lf 11879456905) (lf 94568200896536) (lf 11879456905) (lf 11879456905)) (lf 1581239) (lf 6376104027) (lf 17114816747)) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (lf 1581121) (lf 9371954918371161129118) (lf 3408153)) (node (node (lf 88859811084653856798556166) (lf 15435874371) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8560262142083443769540) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 14698569875) (lf 140203907735783)) (node (node (lf 1745049) (lf 138548666662936) (lf 1745049) (lf 1745049)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 16980476124)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 811075) (lf 1013431976714698912) (lf 3211559)) (node (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (lf 1679555) (lf 136904835915977) (lf 3424597))) (node (node (node (lf 112710479126669) (lf 12214919222) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 1540282755446358038) (lf 1085498367919587536)) (node (node (lf 118209782145171) (lf 15436316774) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 121510330736797) (lf 140203706269886)) (node (node (lf 123705863954585) (lf 123157785346106) (lf 123705863954585) (lf 123705863954585)) (lf 125907840344261) (lf 1876069) (lf 3178801)) (node (node (lf 10994736881380318609451) (lf 1966287) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7315628109) (lf 7449960547) (lf 3318163))) (node (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 136904298930391) (lf 16779067602)) (node (node (lf 120407194837147) (lf 123156577386536) (lf 120407194837147) (lf 120407194837147)) (lf 96114251522628260181950494) (lf 69825364451415) (lf 3178765)) (node (node (lf 15235113123) (lf 126456722931776) (lf 15235113123) (lf 15235113123)) (lf 7896134315035445444742) (lf 127558718603460) (lf 3326271)) (node (node (lf 33538393350181) (lf 125358687682646) (lf 33538393350181) (lf 33538393350181)) (lf 909391) (lf 13429720636300764741676) (lf 3408231))))) (node (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 139652339056726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1712209) (lf 139104127639781)) (node (node (lf 1140957193) (lf 15436144742) (lf 1140957193) (lf 1140957193)) (lf 1499191) (lf 123709622493385) (lf 8389615723)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200686117023) (lf 105785658223678075989245982) (lf 3211535)) (node (node (lf 55528357437477) (lf 13422362691) (lf 55528357437477) (lf 55528357437477)) (lf 57729259987013) (lf 13208364209916567371846) (lf 3506497))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 3288719403) (lf 2031856) (lf 3288719403) (lf 3288719403)) (lf 8855378520966094717072) (lf 9298226494919463764140)) (node (node (lf 1812127763) (lf 13087473688) (lf 1812127763) (lf 1812127763)) (lf 1581225) (lf 16846135515) (lf 2072701)) (node (node (lf 6375596059) (lf 16644407340) (lf 6375596059) (lf 6375596059)) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3195163)) (node (node (lf 127005875364007) (lf 2031811) (lf 127005875364007) (lf 127005875364007)) (lf 8560262142083443753096) (lf 57731273498697) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 16040452263) (lf 186923151433810) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 12483526714) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 139103322218715) (lf 1720444884832075838)) (node (node (lf 35736342749209) (lf 16644489270) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 7181475939) (lf 3424553)) (node (node (lf 10920940888539839889416) (lf 14227767375) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1794243) (lf 136904835899593) (lf 3408215))) (node (node (node (lf 918828892453707908) (lf 1597447) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607919) (lf 122610110881943) (lf 1085497268139327664)) (node (node (lf 18143619768329) (lf 94569274638376) (lf 18143619768329) (lf 18143619768329)) (lf 35738356211759) (lf 9298167940976811344028) (lf 3252619)) (node (node (lf 123708011454609) (lf 138550948364346) (lf 123708011454609) (lf 123708011454609)) (lf 125908377247941) (lf 57731139018789) (lf 3473719)) (node (node (lf 129204227498147) (lf 17046683727) (lf 129204227498147) (lf 129204227498147)) (lf 14027432077) (lf 15906726115) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 16644833376) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 12396576851988690042896) (lf 132507057823949)) (node (node (lf 3288604689) (lf 2031751) (lf 3288604689) (lf 3288604689)) (lf 1396149973036711974) (lf 136904298930377) (lf 8523833435)) (node (node (lf 14832345243) (lf 105564659515436) (lf 14832345243) (lf 14832345243)) (lf 140200551866543) (lf 140202833862871) (lf 3326223)) (node (node (lf 56627600613411) (lf 14228676692) (lf 56627600613411) (lf 56627600613411)) (lf 12101532526851584983048) (lf 13208364209366475784230) (lf 3227973))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 17047683198) (lf 3154468903) (lf 3154468903)) (lf 5704933395) (lf 61030076833839)) (node (node (lf 1269907) (lf 116558433779736) (lf 1269907) (lf 1269907)) (lf 2039961) (lf 14967070875) (lf 1711436586065559612)) (node (node (lf 86441664369572614550798358) (lf 105565330604086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953575601) (lf 123710025212113) (lf 3522847)) (node (node (lf 1384489) (lf 17047249022) (lf 1384489) (lf 1384489)) (lf 876621) (lf 1621353596925313064) (lf 3391821))) (node (node (node (lf 110512261177481) (lf 1277959) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622125) (lf 119311307530437) (lf 132507192107217)) (node (node (lf 47830836387863) (lf 13423050824) (lf 47830836387863) (lf 47830836387863)) (lf 1126004372998013082) (lf 139103053766813) (lf 140204578824415)) (node (node (lf 53328528744465) (lf 12482797626) (lf 53328528744465) (lf 53328528744465)) (lf 46734143692805) (lf 15504023779) (lf 3195179)) (node (node (lf 1400875) (lf 15033172047) (lf 1400875) (lf 1400875)) (lf 1679437) (lf 132506789159081) (lf 3539287))) (node (node (node (lf 647199) (lf 13422878792) (lf 647199) (lf 647199)) (lf 132504104607917) (lf 972895731106496662) (lf 811091)) (node (node (lf 1261025489527685128) (lf 11274838056) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 69823350956063) (lf 1826911) (lf 3391749)) (node (node (lf 8265006124671490523280) (lf 109964048269376) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8412670172895966150788) (lf 13134550210374361710628) (lf 3391803)) (node (node (lf 129205167022243) (lf 125358553464916) (lf 129205167022243) (lf 129205167022243)) (lf 15906611405) (lf 9224444023324234498218) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 16107995236) (lf 130304007577741) (lf 130304007577741)) (lf 132506252353741) (lf 132507057627309)) (node (node (lf 11879456909) (lf 17046757502) (lf 11879456909) (lf 11879456909)) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 16980599019)) (node (node (lf 14832345229) (lf 11543371820) (lf 14832345229) (lf 14832345229)) (lf 7084410014100092207262) (lf 140202699612319) (lf 3277079)) (node (node (lf 56628540137507) (lf 15033983072) (lf 56628540137507) (lf 56628540137507)) (lf 119311039013063) (lf 131407143526567) (lf 3375433))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (lf 7449468967) (lf 14295916691) (lf 13503584176538449985582)) (node (node (lf 1286291) (lf 126454038577176) (lf 1286291) (lf 1286291)) (lf 1531963) (lf 1810525) (lf 16980590828)) (node (node (lf 14966595743) (lf 12214460470) (lf 14966595743) (lf 14966595743)) (lf 565315) (lf 1013431976714764496) (lf 3424547)) (node (node (lf 26940786663433) (lf 117661166649416) (lf 26940786663433) (lf 26940786663433)) (lf 876635) (lf 136905372803303) (lf 3342673))) (node (node (node (lf 24740152582149) (lf 11543085063) (lf 24740152582149) (lf 24740152582149)) (lf 35737416605713) (lf 1761367) (lf 132507191877809)) (node (node (lf 84023517546408279781031942) (lf 14362574934) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723839311917) (lf 123709890863261) (lf 140204511707358)) (node (node (lf 10625756967207516225552) (lf 13893058618) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 55531042021381) (lf 15504007331) (lf 3440941)) (node (node (lf 58827831877675) (lf 15435874383) (lf 58827831877675) (lf 58827831877675)) (lf 6241755205) (lf 7449976939) (lf 3211615))) (node (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (lf 132504104607889) (lf 119311441764553) (lf 2056419)) (node (node (lf 1270046982769172498) (lf 13892911144) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 69823216705567) (lf 69825498701911) (lf 3522821)) (node (node (lf 87650737709102135901454371) (lf 117660629778496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 98531217785703672605851654) (lf 130307497681093) (lf 3277117)) (node (node (lf 26941055131685) (lf 138552693194836) (lf 26941055131685) (lf 26941055131685)) (lf 663631) (lf 68726792429645) (lf 3506533)))) (node (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 16108011622) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132505178546321) (lf 139104127393965)) (node (node (lf 11879587985) (lf 100065759117336) (lf 11879587985) (lf 11879587985)) (lf 1499305) (lf 6376087579) (lf 17114816731)) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (lf 35738356260897) (lf 9371950412022486253726) (lf 3424537)) (node (node (lf 127004935774371) (lf 15436636262) (lf 127004935774371) (lf 127004935774371)) (lf 7969930299079227113608) (lf 1044962122311188646) (lf 3490121))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 8043744303020015894674) (lf 132507192058031)) (node (node (lf 1286277) (lf 139648178307096) (lf 1286277) (lf 1286277)) (lf 94905178124558541550600218) (lf 53332555767885) (lf 2089087)) (node (node (lf 12819095703) (lf 123157516910646) (lf 12819095703) (lf 12819095703)) (lf 1614019) (lf 1013431976446263456) (lf 3227943)) (node (node (lf 57727112224777) (lf 16107765832) (lf 57727112224777) (lf 57727112224777)) (lf 1794253) (lf 136904835915945) (lf 3473749))) (node (node (node (lf 95118293049477) (lf 12482723847) (lf 95118293049477) (lf 95118293049477)) (lf 97318524526761) (lf 1540278906820018198) (lf 1085498367919587504)) (node (node (lf 118209782210711) (lf 1966236) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244535) (lf 139103053717661) (lf 1148555359906676926)) (node (node (lf 123708011454623) (lf 125356808634426) (lf 123708011454623) (lf 123708011454623)) (lf 112713432342661) (lf 59930430972003) (lf 3309873)) (node (node (lf 10994736881380318601250) (lf 2031695) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 100344827939109294114897932) (lf 7449960491) (lf 3342687))) (node (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 123709622509721) (lf 16712016089)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 106115691405487) (lf 69825364418591) (lf 3195149)) (node (node (lf 124256223805603) (lf 16107700288) (lf 124256223805603) (lf 124256223805603)) (lf 8486430125394151096454) (lf 129757741859012) (lf 3350935)) (node (node (lf 59926672416805) (lf 126458199326806) (lf 59926672416805) (lf 59926672416805)) (lf 1712335) (lf 13429788191944845393964) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199433383ef0bca0f325ebc62b0d8d2f5625284a308d52f4e1f483e307392f4619f834107392f3e1898315010513ae1e084ea979b10141ff866497971abc3358444979310ac22f4bc78bf2285a276c5c30af1139e27683bf09cd29062a78bb492a31a844a88a40978b031c277846c9787153c2a8864a978317b40f84bbf83ca08625dec1e502fd13c621884f108b52eee41a86aa97731a14364478f904e1e3a5dbc0c901d92ed631e859a9767155c33e47c98f8a1e5a378c5290de21f225d8c6130d691eb63d683b8975f2e445d6ca5b06512eae0c5829a975303bc5a6832c974f15142d48b3f16de15b25d2c5ed0cc12c465cf8b110d5d2e8e3f2852c974310ac1a68449157e15aa5cfc4c1088d2e7616f827d064a2e6e52d8b90973319ac2234b97819a032452a4b4585a62d123ddc7bb071e20cc3cc4b6d869a2db25cacb11088d2e4e0c7858a972303441484b8f86e6162a5c6c26d04c2020a561c6ab0feb2b0c3fa471f90521c7a392c0f10df31be439247078e0e01ca570c0c111c928d634a89af13d21a5c4728a3515c12e2e09e81068df71bec068875c971316f4340474980c60882379c6f30e912e1e03987b310561c12570cae114552e161f283e30d792e0e52b81ca8e8f20a43a34b818b6215ea5bfc27d05be06545a38aa703912df61958a5794ae1d1a5bdcabf08911e9e3d383b896f302ec4724b7781e22dd63a4881b0e412dce0788a7994f21eea5b8c57316df1fc43a24b6d8a8a15aa5b5c15101d52d460588b5096d315bc5b3c66f08912d961a6844c96c70d1c2264b61891e2d7e2e3868096bb012c0784b5b81ea051408c4b59830a072a3d4c2d1064d1ba61dc86e90f512d5e031822296ab19e41ad847708a92d4e11f817903e52d4609c81068e471fac3914a4d8cee154452686b4969f0d942be4b4d94ae1c7a5a5c6b10cd215b25a4c54f06f616d42cf416f8b7a05ba5a3c195051d2b7e56f86ac968b1a2c16f86ad14d20c9a5a1c035006e0a4a5a0c6690d592cfe2d4819503892cf60ca85ab038d2b8e57086b707d22b8a59dc15115321ab23e2c83f0f892ce605784a902091dee03982fd0e1620543bd4b37826e027c0414b358c76180c32e4b338a1210e42354b3185d60c9a597ca59105d09961328082965b15442bc4b2b8cee1b62594c60d0d6d2b3634a8acc964f09dc13380828f47107c04146e18dc21e8c1dc4b25859612bc36f4b238d0a1ab2324c5e50c92092412182c895c31af435c86030c262b820b7c37b159619ec2cf416b82d601dc0b74b21811602241954b1f8bae17742b54b1d827a12bc28e4b1b8856117258cc38f011a0e3258bc5450b112c5634882ba962719b43644b11906a1ef641487bc961f0bd41484b0d8cda1aba184c309010603ec18582ca8613078c1844b0b81762302584c42d160f12f42254b058bb615c2581c37b08e52c064578aff8182226257ec4d90d712bee2a9857a95f31e941dc430986120b2257bc2d112cd2bd650882d7123d2bce187831101052bc628786da95df19e42364aed83ca0b32575c69b0d4228c2560c2ff15812ba627b86c884bf097c0414ae78b961a02572c4130a812b8e34b8ae18d320f3256fc6c915bb2a444174adb83ca086a56cc54f0af12b5e30d857a95ab17c43304ad38a9e15f2568c60d0af52b3e34a86b4959b18f436c42cf8d420b3a565c37b08dd2b2634285f90d592b1e34586ae958b19ac3574ac3903620da1d1c33f06820e8a560c30101052afe3fa881b0f7d2af611e813501052aee1ff840107491d6640d87588fe320cc3f84ab98c2a1ada55bc3a507460f841b746f18de21f9255ac42b08912ace13588b88e4f20b4393475590661d5254aca950f752ac630d86b68e9f20b43a7498f931e00523f9c8290fe52abe4a8886100292ab62498483140509ce1398664955716cc3404a5d85be2972554ca910fc12a9e52c8742954b04f408247618ec220fc38d4aa380e60ee43838aa1905a1e92227c67b089e15f254fc5c10d012a7626f86b895371a5435b4a9994d20cb254bc7870fd31fac3f448318a5220c454ac8330fc52a4e219846e94fb1b1c41eca7d10791ffe41487fe8ed71be43b54a91907e20f2547c7ff1052210a546c69b0cf91fee3fd8588951704e405880e09513210c3b2c8290ec92a1e4218a8590521f22541c4350cf92a062f886b694ff05441954a7d907e1e0253dc43308d529e6419871c903b19d4357881d107e20ba53bc81d0ce91c3e3ca86ed80e61bb43874a758b8229c2539c347089129c6308857a94df12144db47c182a20ca237ac6f50f8129ae0a88a6a94db29a41944a6b86521abc534c78314cf20cc4184a65884214f2531c0c1119d29862a28187032a15b42c487ef14bf20fc3fd4a5d84a60654192828f14b71e0452cc83f0ec1295e414878494ab000403986e3105a1c1a373c0010dcb1b9c3724a5390361fd2528c43908e51e2637c8788949f20cc3dd4a4d898e13541e64a4b80ee01e418b4a49898e1ae2523c00107721b9441387a689d70f2c2754a458d161ab2521c42104ea1992375c0010dda1baa3aec7610521096e039825b0e0a20ac3ae4a418d3a1a7c1e64a3f82c6056c0414a3d869a11121e4c3c9002928ee0ca8589147319c41474a3781a2117a51ac4cf09c20f32069c0d309f20ba4519c45d0ce60a421b0c36108a9) (ReplayFast.packedGroup 6 0x2aac31183e507e6150458e8118983f256448d827d05a20b7c12986b9064e19e43418a350f0229645488b91161e1b245e289ea93270a1c4c94c1d8d721af434b86990c3e303a60dc2f504fa2c3c5e8828e98331ae435e86970d32187c60bc0130022208a60ac37b073d304e35c86bd0d2e1a6430f8b9d802600445574a5d802600444034833802620ca4c9c8c1118623144c98899173a29725e8c19117a130463a6884890ef0bc443b4b9d91c223c6129899711e2123c24088c711b2235c0a88b9c91e3094c4cb88c704fa0b7c193878114b22e4446b847d11b2054447846e584fa1a4458a82bd0d92074c24f86e49327264c52e4c0f802600444104bd1831a2c925d1c187174d297652e88e095f303b43b08b0e94bb0aac46449af8ed21ebc22f49ab8e3e2e8a4d3c2ab12fd268e0c68181038d267e1fc870f06f1264e4c988c4933716f446e499791860b4446349939186231c47088c104a609f416882df064e1e0452c8b47131f237446688de931716cc2a789898afa15ec4b6c3eb06d523c647882df121a254c129893380960cb4489cb4d01e123c619487810f0a296438f80eb01e201140258047130e26c44a9887704fa2c940c6828e919b16dc34048a7818e062c0b74883830e072a43bc27d03220a3a439c8f511de2952435c1e50e52004a434c6a50969219e2a8867c859f0c34167430b81f60c2c163484d861a09b635082c884c30984136884c90a31524138484d9582020c07d82c6907f12a435282cc9067004440a482d89ee2ee2415c6110c0a004c400482984fa297200ac88b0029209e43f8826904b224c4124823909a208a410c88f1041207e42e881e9037219440d481590ee263a409c87b102920264438812900f214440448019106201a3f5c89710011f7642a87ea8fab21643ee47d390de1f521e6c87307991dfe43887d2806300c43bf434180820d0219ac86906690e06200838086fb10041be437f88020dfa1bcc3f906f10dde1fc837686eb0fe41ba437986720de21bbc33906ed0dd619c8374879b21ac1e6401380260f32004c0090799004600883cc802b268c00a4827932e0052412c9ab0029208e45380149043269c00a481f9266005240dc96d002920564c980149027267c00a4809919a0052403c99b002920064d780148fd723c400a47dd922600523eac98900291f4e4c580148eff219c00a43c7878e00521a0c34100290cd619a801486870d0c00a43bd877a005219fc33f00290d161a280148efb1dfc3be47798efe1de23a0c77f0e811cb63bf872c8e331dfc38c47038efe1c0a1dcc7dd077101ce3ee80728fa3205440947cd904e201a39fc8270e7d1c5641387148f27209c3c947b1905a2be2000c82d00011dd641687748dff20b437f470590561c123c5c82b0fa905de3c58176825f1e2c09740258f1600923a6c78b0e991d6e3c5875a8e7320a439c470d90521c323cdc8290f351cde41987368e6720cc399470990661c22377c8330ddd1dbe419876e8e6b1fac39a47af8fd61f323cfc7eb0f3d0f7e40d83de8f57206c400479d90361e722f1c83f0bc5128641f84a08e2320fc38840ab907e02aa33ac8230ce91cee41286748e73208433a4737903e19d22f1c8090bc512863e884a08e6b1f4c25043df8f620f7a399c7af07bd0ee63d583b882ef1cec0bb472f8e7205da388c73302ed1c3639b81768e131cd40bb412f8e5e04ba055c711015501ce38680728e0b1c1403946f78e1201ca012c6f700491bbe3778024972f2f345e84b25806a2e5a3d2c3fd0f492b8e19f8ae28c9310143244ab78d4a2c9252ec2d114b90e8e1d18ab694c316a45304a4d868a29320b7c48102dd2c3e13e8b0e833700dc0cd419d806e067231bc3fd0c6d103e1fb840e86b30cdc1ac463587fa18d2283c3fb0a0d14061fd85008a070fec281437980720de21bbc03906ed0dd601c837488230fdc208450587f6141206bc03501ad035601a80d4978710145e14aa1861a2a8259bc403166d0dae19f836a80a300ec028442787fe109a212c3ff0849108e1ff842281c700f407140e1807a03820d6c03f035906ae01f81aa8c8f101432341a9807e06a228ec4030a3910fe1a1843e86db0cfc1b6455b868a156a28fc4030a3d146e201851a87030d041c0437d86820df2325c4050c950dfe1a0837e80a700ec0294bc184862f0259cc10f16712c762018b1c951700f45454c0d97321aba605c50f0a7530261bd859a980f10ac068845c8e171c2c0394aa18d421b7a371c50107722a843eb40018dc60002602c34d071d300e0ca81c6980318ac2c447738f161dca3b6c83f0ed92af604f8abc94ef154c0bf4271907e29da131c27104c6020a5ffc1e505911ca635182c88dcb03e400086e50e511e961dc86350f4a20b44084bfd89de11aa5fdc4a709461b6a5fcc03d007e0a6a5cacb950d5d2fde31d86d887c70f8c1f7866297eb18442c04bf389fe13f45514bf197e201ca1c2c527070a116a5f8c70510561cc25f7c07900ee0c6a3aec83f0eb92fb620183ff0a7d2fae34286ae97d3062c1474be786f611c2385c8150e152cae31e8b2b17692f962f886aa97c7129c25482ca97b325744b484f712b52f465e88bd886df0cfc1b74be18b7218f433247fb907e1fea5efc7670c56206c400858897bb18ec302866295df143c23d8aef0db52f6e215844697b3)) (q (ReplayFast.packedGroup 6 0x2d1c1194c9f86760cdc2244c9d828e0b8c1944c9b84b205341954c99828e04ac0754c97885a127422344a1885a12e427984a0992b048409186c882af2fc40ab4c9387fa0fec36242f78d2213ec17b4017802e241c35e86b90d2e1a6462086131205310647b8c40992318ac2ce4c8f961e32363b08b6a991702fc3ee4c418012004c00887dc802f005c6208c89929231a61518a2c911705444458328988331a46204c87880e14aa642c42d0972111a17bc2f70d9113b61ae84ec99070d1c1fa4c8180fa01dc13d4c7f8d2e181c35d4c7d90b2238263dc2a3127520ce004883298f3062c063829a94bb002452e4c77806a00cc076451d8a3a11ba63ac3710c56166a639c2ed05de1bda634c01718d131c63f8879898d30a8c6344c6f8e3a31b65278b6498d7258c3098b9c98d3251435e86b90c06184c34c8c5c98cf1a441728ae898cb061c2b64c63815a038a630c34d0725317e0a888d898bb24e400980090022207a62dc7e90a5131663e2871a98af293c226451d81be14742354c558d222ba2629c54f0b6615ea628c6c5150e116a622c34d0add30a625c84bf0f591e2e20684091871005e00b8c29188a28b2398c0d108561d8c3b48a4f0e461ebc22380ed01d6301c24e80470246055c281878b0e61313e37b879306ed31360ca85a91891312e0ca8c498a8a162a623c22d16492d7e2408b5e988b0aac4c14b9d80122e72621c5bd0b3930a66148c41944e30fe4f086bd0c06184c6078c3d8d321ae260ec6150d79303e0048c0e8dcb27843728c1c987701cc38587510e56076c07c82c0987313cc27d8aa2986f011c0a780f0986b03c40758047164930a600b8c2883a7074c2a58710986701140e34c31885e03240554c2f923224943098a7d801229f2616c011100130ae217844698530aac6114c27946a1ae2611c9730d7a1ae434b869912fe184c00980110012206a00bc017050e308618e82b490b302fc05b8820802f005c4b38859125222f416f827d0f521e0452c8b91140a1e1438f8c21090211f44e18b511421308616f827d0f521e0452c8c2290b321644714ad38b7a264e240868090b302fc4fb82df04fa22f44f189a9112221646108b91168e2814511848108fa270c508804b02a2264c5188ad3145216dc05b8b5d104a1c842ab879d14e22ed450d83710b5a0e3a10bc05b00c6109433282170cb92b4e1a3834d143616cc569499382a2012c16f899312260caa610c8bd0ed21c8c6108a1108fa123c50289c301a2012c0764c258cee1b5a119c6910d8e0b0411985df00e6205c31a4c218ed21c8c45e8151184203445b54c218e4628142408c2090b307d416f827d10b2308e5a38a230d0216dc5144859917a1da439187af10b228c43408c23142214ec277850f180e2812611c1511452172c610cb5d138521663b2884305be1a4442c86c9142213bc29d4993809609f416f828f03222c3c0668b47172209640dc8c1b133e264a4cdc79d0e4121663b2884305be1a4436486c714b21e043b487230ec61dbc13e88bd13c622440a884fb09e60cac12c825100e61c2c3a8872b13360b042ef81db02e202dc412401790b2005a609c9570dca304a60cc8ad0dca3062602c0b70fa52c7605b8814933703e406480ea932703c41a787210f3a0e3a478c5ad1809216635c87d18d7a1a5c34c861f0c2a277437289dd0022004c00a46e58d721af434b86990c3e002200bc7d1017e231c3e880171132230c47886e5146a1ad416f827d0f521e0452c8b4717221a0442c899b05be1ea43c2871f11b205445ae88ce90b3150429d86591456143c50046e585be1ea43c08a910eda296413e8997161e2d0c06480cd11961b923e8c9930fa20eec03d807f07860194083c119016e041a3e8c7d110b12b964538bd91625216635c86bd0d2e1a645ce861312c51f463e8889d114a212c16f87a90f022a443b68a5905a209f435c86bd0d0628d42f88ae5161e2c740538125030a1b923e8c7d110b12d460a88b5c8fa30b7c35c86bd0cee1a0c34b8699146a1f4452c87810f5229f43098b5094fb004400987d48fa30b7c13e8b91168e2c3c14780c9019a062c0c887d1123a248c23e891f02a229f42408b511116245253ec5b70c26167c00880130681222e3c2871f16b91f463d487810eda2a4436387d10d9121666108a7d10b2218412982d104fa0b7c193878114b22d1c44388cd1115308644e88a104a60b4413e82df064e1e0452c8b47116e1ae435e8aab0d0617c445a81871639307e33d846a914f2e441478291114e256a3e8c69105a22b9458a849f03ae03e439587d10c692d463d48924963b094c1688ae5064e03d43c181190eaa01541074ae584a60b4419382bd0ede1e0a53ecc1f050e1ae435e86770cf21a0c34a86970d3228d434082eb0b4a2b9453e895300962c744ad80d116a22e863b4872301d92d4606886bd0be22e4414a8671032a25845558ba112bd2c766108c23028202dc0704ae596be172c2de862307d60f9457283f3023202dc5a88107163a11b403b838100a20e7a53ec2eb050e29f452c87650f02210c36484ef0a76308c61284f7123e1ea612987a8984b24744fd825314fd308e35e846d08d62a2c1bf8119119a2aac1f9862294fb09f41758b91168e2c3c14780c70316308448e837d13fe094c16885a3064e18ac53e4c218d7a11bc236837f119a) (ReplayFast.packedGroup 6 0x31ae0688c61972219cc22e4247855a091a61ac66f0ae1091e1518246970b151452f858695cb172c4c9483d88ba19ac574424791d636bc4af892d055625344b182470b6e25846cb85f10c2a366a123c92d055e22844b182ab129a31ac4ae8957048e2b9434186990d2e28d45ce82eb0c262e1432e86670c56092c363883d14fd2b964b182ab129a255c35b86b90c06184c30a8b9d099e265a123cdaf12be24b4155894d18d6257415788a102a2258c4ab8c610be2180c3098615173a243434c8253030e2e9c4b08ae512d218f436c86d705ba050c2778515064a0c5c4ad8781048e03443e285a106e21182572c95d05d61f043c0878514b22a4438f874704a6061c5d3896112ba05444a789550d7e30d42d6895313262b9261ac187038a339c66d8191186931863408daf12be0abc450896305562534635895d1b661adc3418a350f821e043c28a910f362ba4363895b0c56120423c865d12a62564203804b0b5a31826d9c2ab129a0bac51a86b69b6319cc6724daf92c6255c2e08ae29803300436c4da78b4e15146d34dad89de1b5a6d5c48d171129e653c8b6a9827304c4864d979b2e231a6d4ca4f17b5369e3e387cb0fe21e743d5856f071e06cc2c548038b0e200c3ff87af1086116c33586c49b2f255c35e86b7099e13846cb4da58d2e1ada6d1cba10525368652787c69b3f25842db89629b3724346ccc253174531ae6cd8d9912ae1ae434c869718d536762238a7901d5366e26c88c69b33255c35b86bd0d321a5c26a8b9c9b2f1a5c5ce4d95955e231a6c9c37312b5316622e8c5901d5364624786809b1f1a5433e4d8d92b2362e06088c69acf0dcc6b34ae38c1a1adc57186770af1296e5a38a5b065536263c283249b0f135435e4d8589a21ae25bac1cb16ea03ba6c1c79d0fcd360652b81c897072e0c1964d7f85d2052c1944d7d88f229ea123c245048e1b626bdc42b085e162c000879106e92afe1a685ad16ca2afc2b94d77847e35da6bcc0ff17fe209207fc0ff059525b65c8896d180d35de0bc81f084cb09d4132470f8d0216dc2e5837e832716242c381930e1d35d639187e901d62f14294470f8e1e0dd2099c13301c135ce0ca8b470b1a35c63d587669adf1154017836c9adb105c2a04d6b8cda1b1a067c0cf019629526b4c27f050200026b3c5ab1ace19c43378b4712da116a6b3c1950b162014401876b0f5e2d1c339845a9acb1bc46034d6395321aca6b0c097020d357e0688d4e8f931f241c84d5d8e3e1f926adc5ab06e60e3c1c88347080e15e432e85430c56161a6accc650bf2294c41b86ac8d8b13dc3624c758f8a2a4422d8c750d89355e26086af106a1ef45b24c658bf231926aac59f0b36354e12381a89aa311f43404d4f889229e40764d3f8c7a34fc23286dc9a9b15ac33784449a97154c5384d498836351e24785409a8b0af40538d4385760af42ed80f90e5a1eb26a0c42d097a34b43574d3f8b661912605c47d181525b63d787688c8b153c2cf859b0c8a06a40038c5312da15f269ec429173d34a646e80bf1a5134ee46280bf103d2b2e05f87d281bb037421d8aca9a67130469986aa9a731e743df4d3788562e7a69ac2f504fa31545448b9096cf1e6c41a4a6b96ce15aa179c4c114d50bc617982f10ded10f621e867c9a6720d43de844c9a6302dc3f54d2f949e2ad2696c8350f7a1112695c5f5154533fe4e78cfe9677094c59d4d2991ba02dc4044d278a9e29c2692c151098214b422283d1081d348e08f812b0a51346e1718d1b06512c7605f8b1c9a430a0c2a487369a3f0a1421787369a3b08dc11681c49a37047415e4d19823e03b268bc22d0f4934562a3856a99ab09f40668cd49a2718ec34e86d68eff02dc05f877e9a231e9c2a486e699df143c6774d0f97321aaa686c2531a1705441964d0984a20bb4193474f8e9e1c1a683c04b06b12da63f88a4f06ae06245b44d0584fa2d1a3afc2f50d8d09763af825c8bfb17f4406c3b91019340e31886c69a0322244d08aa299ff21f44ca8aa299fb09640a6832c8293052406680ee99f7049415e4cf991b202dc05f882699ef0fdc1fd852699eb0cec19b84448adb15242b64b638be21aa45b1857e99e7153c2da857a99e331dc64f8aa2922f245c42b8911154533be23d853a99db10e433e4ceb8d7a184c3018699188133a667386e716b301145ac4ce7830206340e24ce5851e2f441484ce3829a1bda670c5530689337e2a9857e99bb170c1b54cdb808a06240e54cd9817e209266bc1cb02e6072263ccc7903913356179829099a710bc22449e593ca004c00480111049334627786c8999f1a64419c9c91065305e34c8697115a002460b4c2d999230b2666c2550395332e20b853c998f185430f8cc69993183430c8cc793ba004c0048011002930b650b89d50c26004c0048c2c995718546554cc5924a18344904cc391be183446d4cc184960cca65fc2dd0db132f617d82f90e0d15b60c1856c955f02dc05f8aae97570b745d54cbb808e05340784c17915a1a5c34c8c1699732d5c0094cb7838a006c0e44cb5816e02fc4114cb385ca1ea2658c4b90a5132be01a803301dd32b61e983d1089932ae30d8a1690a30d0c1a2867c8f1b1eb437086eb0f1a0a0c428835899530fdc1fd852a994f1ec41ebc44707ae1122652c0f1008a306a651c0a701ae1c4c39380f89943))) (q (q (ReplayFast.packedGroup 6 0x25740a882e905ce091c4b3885f12aa1da439188a7008e03bc06889619326256a453c6ed0f6e054426087690fd214b43b18a67149e3494207866b07aa1aaa430c32312a6321c6f082a3125a091c4b3885f129e25545c383711b16256443089690d0a36444ae8aaf02a21304179895b15520b5c1bd84fb12c2370c64d832b04a21c1c37687b716e6229c3b1876914ce1fa4355852d07aa103a5b9c6731ad201145b98b9e9b870a8c4968195048e259c3428aa909e6253c4aa87810f061e1c52c8a5f1522299c3f488a70d8e1aac29686710c5a0f542c585a90bf921864b18d8b12b221845c383710646254c6438de1054624b46c8895d0d0212046dc839712b62f84068824b1b862f22453cde1054624b45a388a712c1370e53f87890f9d35260a88bd0970f2e1c4ad8c870646264c4a94c61886636ea5e8c4c10a512e1e1918953190e3784151892d048e259c42f895517a21d8c3b48a59149e1ebc3f48781193636444ae8a7f04a2258c6ed89590856301c69284f9170d2f465e88969054624b46f080d1190e0a540c5819512c2168431e896297b335a43834bd19bc20c8c4a98c87035e039455789630137123c20d839d074a00a4028809b013a352429f84a3172d2abe12389670d0a1afc151892d1bc2034422b895d17b2257e5748849108e1dac3d78c608c8b054457480ef0df22122191c24712ce321c322825112c62abc4ad838310c20df46f68df312d21a14151892d1bc203443408dcf12c20c8c2cd859f0c56062c4a8432385463784643892d070619144b18aaf04a2256c430837d1bda1a046e7896117a2257c2d6824712ce37cc4b4868501a2012c2a183230b4218ac363884910821dac3f882950362231c6e1856e8647092c0c58597052a197c3b187690be2299c3918b23064603ba6f9c1af05461a046e789611be318f45958bb50b42155c12281a89b9f3784151892d01a206546e7829512ba1da424487af1b3e25626f6cde1054624b4068896300960b74175832112d203bc38d8b2b14b21f144b0819506e60a4c6eec67308bd2abe6c58aae95531b2455485289a7f10cc23c8dba955f1914129890d12c6321c6f08d5112ba05444638ddd1a7e352c5574ddd80961c740784d3f848e259c4ac84c118da257a489c5f30306291a322cde100960e0c64381af0c8a16ac2d6896312c2257c5e88d5112ba05446ee8913054624b416e82eb12d234fc3404ddd990e0e0c32289630b5625842d6895f1be22f462a78de1054624b4123896710c2256c1be80d11482167c2cd8969031618ac34282eb12a31b1c54482948c8b0e0c6438de1054624b4430896317a20b7417382eb12d21a0432284790912256c1be895d01a22cac6ee4645835e0a8c4968bd105d625a46438de112c61a0416e804b0706091c4b3886112b237b43d087cf0fda25444af864512c20dfc0ca81c90e961c8c6cf895b1aa225740a884c101de14a406384ef08e619e436d4d9f81a20dcc5e446458c8a34fc1be4951854624b41758969190e378416e804b12a20d344b0838f06e22caa5e8c9631bc2012c1c18c87054624b4123896710c22f444ad837d01a237640c5819512c21684315863d12d21a143638def10912f466f0804b190e0a8c496824712ce253c4aa8df112b235444ae8151098229fc3c187850f0e293c38f87470f361fa46cf80ef039214b42068bd09be3321c23c86809227244c53f4def8df203b26ecc1c9154e0a526cfcde1069e03b41c784491bb22ad40638371085211bc4ad4c87990e367a6f6c6f90e9a072414680ec9b2712f45514c878b4a3784151892d10be253c4aa819512c6172c2e0895312be012c4a88c870f121dac3a68c9b051e0a540e381c904fe0a04066818904a22952643c5a512c6172c4a985c112be25442a28de10096160c430837f054624b40ca824712ce253c4aa87a10fda1fe4402884918ca16242c5890d0c560dcc4ad8c8712d22ee431984ef1afa25641a68b6d0ade0e4c2f881890306101c6c981c90496198a6c9c7430e8e29643c2829519362c92643cde1190e1b5c33c867f08d5321e4ab8515190e181430b8b9c92a315146f0804b054624b40ca824712ce255c42f894f12aa0b7417589691bd61fb43fc880518ca16242c5890d0c561b6436e89510c2e364c643c4ef12ae2184287851912ba098c0a88c870cc537ae17482e70ed61d340e381c90312060c12c8b250e0e37a66b482929bcf011c0744de58d660d1c6964de3855a23aa638c56b18e20e326f0c2af1141377e12c8153065937766e789609bb7123457349ab935603c26ecc24712ce2ad4226895b098211f44ae4dd785da0bbc551483190621aba6eaca911771374e1948dd1969a03ba2dfc5bf0b4134e669c8392962310ac2608b109b9b37345dc4dcf809616ac1b9885f129e25540a880ef0e361c7439087c514be299c3ce84f108be11841c8866b0cde13e42918409081a25942c38aa3048e175c35589669b9b2a1c2304dcb8b9636426e4cb2305d629b26e3ca4f173d371616b83269b870d3406089589b831aec33b857a9b7711bc6dd846a9b7f2a445eb4dbd87d20dba6ddc141015a038241ec7690eca1ebc421883c952f2a5c2954db9870212041bf4db78e0a1bf402c4a95952a11126dac42b08b536ce52f87969b5f10cc22a4d9b8e0e1dd416d4d97818e11c2673c5550cf9) (ReplayFast.packedGroup 6 0x19e4240819b05ae231448580bf016e35d440f883903ca1aac2f887488337120417582e5125a1a6c4a486a30d4a317472f8151079e24dc42d893105de0bb435f86830cf21abc418882f107620e427784f30d86297c3c487e908d614b41b8837b1cb215142c385a90336024c6854e5f896e13045aa893a9cbb1c2c38b80d69cb7281c175893c9cb3289417589429caf287417589409bab1f046ea87809cab2b9c4f94e538d0a37bc59186af0bee12ec5514bf18c1e18044f2415597e205526c4c7471b1139464a68a1a9c9f0b7416f86db1bd71a844b247ff8a8a06542d4858b100a1ffc3b588431b472c4c5a34bbd8aae2ef2441c5ad11053006077876105292df65be81c89017278c44889a91802031c34085a50b9617042db85cd13860dfc50d8a23120e151415582af0546260c45e89490096065463089f7069a35ec3d087f9100a0e4c2b78b6d0b120f540c381890306175c2ff880b0dce0a046d14d7b832a012c6f58e4c98032b9c4e18d7b152611bc4fb84290cf21a042e085b70b9a286c511890718020abc45e4c01869a16944f189a900960aac151898318022522726c19500963932600c1951802384c726c76b0e9a2d1c14a8b3d039209fc71dc18904b209445924e138f861122600c1950a8a278c44889a905ba0bac6f58a31100a30026bdc8cd06fd32460c58c9090d3185c30289e48c530404434446780f2119a19dc33b1af51886350869d0d3e255a01fc03f008216821c2c401080a1682048c4c10d0a1abc4178a910d8a1f1421584f7106a1ef422288390fd20e145748239163604a41fe80350a52149c04883d10e0a384a1e0c621078218a23c6c3370f19119e02084669af719bc6bd4ded995237b25ecc03317b1389619b8e3a8f170fec3c54dcf8b4e38924a9c03712a536c619d8db0819f00d40674bf387f62fca61cc3fb18710a5e34882969a03276c6804da9835e005a415c617105521ce42988729b1b185c6d44d418b6a363204dc5cb01351c3e020870e99931a246a041d38506074a618c28118612db62d38b6c87770eec55d4b818a9e2e02250c68f094113b630784ec933f00e44cf4c2f998a30ba663c5b91b9d2c760608b1c996b02ec65a4cc58c16331a655c60719912e766558cc494fb246453e495792ae2e72607c9e1181d36e60208db8870301041c0437f80820dfa4b2c24712c91fae4f480090fd5392e0bc81aa97b3011c0228bd89c932e44723c76b0e7539163a681c49337266c0774e438c161ada52ec68b05be2972720cb4d01d521860ca85ab10c138fe37687df0a051fae4f4801300221faa6cec42b01a23672275c785065511a605f87ea88cf191c1bf841d0a7e14dc0b184ea873f11a4233839e965b13dc4b645c98b922cb21bec04106f934e669c84449bff37fc4204c498b4e312271ec40d02a614b25c7c5a70a8a2e3a71dc34b06a2291a3fec373069a169c2a2858b1a5e1ff271cc14308e538de32f866507ca02842124e3591b602fc70d4e338d420c3436c4e3188be1ebc33a4e2f8dae092432385e50d6d38b621f867c9b5b18ac6d64d4d8d6220d43de87f31a9938ae23286d69c5302e406188229c4f050c28d4e25898238945b64bcb949e299c5e54e258fea1aca2f1c0c111b5038e06088de816302c4071419b8a8a297c3428aa30dee17cc31685e30e7e163c0ba819a9c470bb431986c69c430fac3334e1f817e232270ecbc10dbd386e40080b711b5386634d82ca9c2f12dc35c4e1585ae2b22709c7b3081d38461f5836e9c1f17cc2fb87ac9c1b115405c833e9c1702dc4644e098c821b62703ccbd0e0e13ec364429781a20bd414b8a8915d12c463458b109c0b101420186d69c0725d4700c0c1119137fe5338ac8852f09f417a829687770eec1ff840100520e726fec93b1bf7030446246939a862c8a09cc70b0e562a8c07c86930579038e09c80e298a3142c34f86da965f155431c85a294bb09f41698b47165e1aba014c02906dd234e4698a5c90070dcc27b88030cd219bc6284d6f886611d42688d6e9bf327843038619181d37de4f086130c06303a6fac241048a05fa676c69f19d937ce1e38813068200f4528447f879a004400983430682204c287847308d611fc0704def8d0e17cc3564d118a8e34426f6c22b0a5a14a4049812d0ded378e11682290b11349e2d88d26976313845d84de18446086430281f29b2305846c84dcf8c7215546044dc38c7215542ce4da984d62d5a6c8c159010536362a78b491aa630223d1cbe11a4a1e8a520c5b11481362e28786d69a4b18f436b81430db1326e3368b90990f2b743634247848e378a5c3c6870bea1ab25b9c7db0a0d2b165338a4f09822b145cf4a559bde1f3a4c9c62d154525863eb850292ab1c6c07649538322063452a494f828203824a6c34d1a9d091e12382ab1299229e1a7844890c303441b9886108be19cc33782931ae2162a430c7cf0f961dac3d582930ce2162a42fc5b71be10c8e287846b08e219e421d80e1027e1b6a123cd8d10be2554151892d10c20ba417389930dda1e544a7824712ce3784643832312a636444ae81510e0e2dcc45384c112c20344149819506ee2f246d08bda955f321428349939bc2011c12389670546321c1918953125a36444ae84c102a21a04240895b01a203bc6d4871c914f37841518c870646254c49688611b22)) (q (ReplayFast.packedGroup 6 0x1ec10f4b2780f63a32579c07b1d1511fe03d847e8f4701ec3d14ae380f63642561c07b15c5099603d8264958301ec65c4abd80f62e32009c07b00252aee03d8abc94d701ec5e74a4d80f62bca131c07b04c528fe03d8b2693d301ec52649e180f62b02041c07b0105277603d8a3e8023133c30587ea801301ec5f1801100120f3442849d9805e1152256c4ad0cf9275634b8699181d18a621c862893a31a5c72149cd8b8235424e4cb6f0add26ce5168a1108fa28124b9cb9d1252184451449398d361aea26eca21140627045a48a1887a714a41e9852a899b27dc47184dd099a279226dc4df0996136c469483d89ee20f248cc37308b505ce0b9829291ef02fc469440587a62a8a201c0b711a5100653f878114b21f1463543ff8a921c4203fc179035101ee4f08bbd13c201ec4ee83ff080a19742e685b70b9623dc4ec89b300fe27344308bbe80ff278433f80e5080201fc201846b08e210ec15180e0915b0b5c6ac43c585d637521e1c04314e60e821ddcc1f0b450e160a2853c854b065414a408184fa39f203dc9e11ba206bc2f889dd07860f141c289d5185a18445f885c112320a9449c807b077627a203dc08100f60ffc20184050dba19941978278877725cc12982d718290a962e081af010201ec1528d46870b37442f889dd070a0eec15185b713b22464456825312e70aac4b948ad92722e8c48c43bb835e020403d8bcc870b37440d789dd08020f0c0408405198a21a41dd89d90b6e166c1c2855714d50eee2f88e050aba06bc1558973158626cc2e582af1b9622b44e88151157627241dd82a30982120449c89cd09ee359255dc40100f60ffc246839d15760d8c0284ac39c0a0aac4b986850802100c56189c91afa27341b98bed13a213dc151893905d61ffa5f6c07f00f60ffc20182af091214dc5f684d302d12b0e2d483ff08062db41a68ac30fee1fcc4e8879f106a0abc35588ad096e012c29b838f08fa0dcc4e64ac389822b0c5b64e0593d238143508403080a1b74040807f05460aac18b4dd19ba223da730c2571545351e1ff84051a8d2f365e682ab04f1374615689e09a8f09e43324c15966229a45914bbf854624e25dec2af11592bb614080c9052529ae15181a890d712dc29b482b8ede1d8a2dec4e1099e004a1d3c48f08fa0df2185c2d70982358a134c2d71b8a29a4564425f8b7a30220cfc1e504d221ac10f819f1cc221ac7498617177a25fc10f886b1d26185c74c894504be0abc0f282690432087c2ab819f177a21ac4158e930c2e3a6c04e817f0316092c1f2800715da3a3c0608e110be23a544f988b906163a0c53589be861722e44f98c15074e280450680d109822dac687871c84bf087c74c8bbd033e02ec15a421f801a0794134886b04be0c2c5df82630c2e087a5dfc25f04c30a8c513425f801a0794134826110d600340f282691ba22efc55e8d4704be088407d8e969a8f09a40f2886b1a8e39864818617044137466a3800d03ca09a416380fb04be086413189029a8f07940d78dd1035a351c5ff867702fd37460f282690431351e05d800d10d63a5406081e504d2088455e824b05ba06bc2f883ef0c2e0f944f9897f143e251464088b91d0a289c6e88a0d1816351c5008861137d37d65d3889e9ba3130474e4bb389de301a5becdd1065506b611d81ac90d70794134822110d6003457680130c0a09a40f2826112fd21ae57680130c0a289c57680130c0a09a40f2800d000e2bb40098e6101f6097c4818e8f063a21ac16e86a30ab203041b7800f054608640bf8e9b1bea3a1c0d6824b013a028c55e818b167202ec5d988b9087e2df460a8e8296fb289c33e843f1816305450689bf02a2012c5be4e9d94fe343c3c14e9b843205fc11d827a94d7012c1a681c90e8a293c3f88a6a9057001c57681e504d23a3c00782211056285a1d3c48f0b7a0e9a74cc1e50aae06940bf4e9787de046260ac48118293a565768e931d1a21a45144e9383ca09a41104bbd801a0794134826184c20862184c0d10a0109a65768063061221aa0cfc19f1779097e0068bbf04d2097a748c69b15393a3e1108e8b8c123a2a184c1e5001a2bb4031805b00262b0457985591cc21a8c09d83091bea0c62746c61f0c16004a6e6c8fd11e623ec48388e91202226c27b837301a23732745c61d00253a1611e8e849d13240c50b85a9143d3a1e0f2800d1bea0864742c26106313a0e50b85ad137d1216242849306f93a0634a8e7f8d6e0fbc35c4e7d85ea0a3a73dc003001a1f4a73cc4cb09b63172576c1010d4a2bb230cc69b18fe1aec30c8c5c84db0c0c1364c2789b2309a73bc063043d39d633283e50cbd39ce1bf84729ce304341114027814a009c0294e6f83de3982736c61318b939ae08081189cd313042264e678c061af26f3c14f1bcd399603988169cc71a8c0f6c2ff03da0b226a6c5f9069a35325fbc69d17ed343e5278a671a1d33762bf857b07d23372730c6a30599397e300857a9cb70aac4a34e598d4a040416547298bd61ca26fec4cf0d7135d635c86b71762133c3018c5c903f180c35b419b85d60b94496869b1292207c175819b09ee054429487e3149e23145ed80c11275207e2608dfc83370bac35f8e5b033625045af894683370bac35f8e5b0336251a361c08d01e1066e17582e5125a1a6c4a486a30d4a317472f81510d06) (ReplayFast.packedGroup 6 0x148e4e085c3124e1c9453885511d1d102e1298882812b3d040a8888d1de61f04195824b04a6094412c840b096e12fc2918095134a249c61c86150d72175434c8ac110b11dde2dc8c088e4b1ae463f86770cf21a6439285c309da29c453e4725893224544db8d27183d025665486a70a56103c3da87b30eea1c1416d811b056e36a40b680951b66249a291cf41081612fc25b815106560964128888d0e4a3d147a384fb09ee148c3bb86c7134a286461c8ed30b5a0d342eb85dd133e31c27a3c7770d923d164248ee18df22d423bbc4b70d061ae2392c60d0d79102e0a8832b04b2094412987c1196232a444686a7029614a4296870b0e0a101c3bb87b305b61a44392840f07560ebc1e883d51dc23d1420586c7108630d450c4f45943216a42b98f438fee1bd42264ee1849618344e085c30cc218ac3638c5710811c9634881510656101c02584091e861c944d286910d8e18ac204804b111a0964128840709ee094c1258ed3133e249c30a86610b4a28641a68c6d1dc13d0e0a8832b04b2092c3068f4302a21c9639288489e872234363862b0cc216c44d28ed314412e963018ba48c53133c3144f419de63cfe45c8f2b91323cac60b84e11e7b184c35e4dc18c1a17146e045278dda30e43db85269e7703243754e61970e398279cc6310f4d3cde02280f09e0f1a6c7834f35885a10bc07c4f318d7239fc7984ec98d363b22799c4cf1cd53cc65f184e49e5f0d4c2264f2b97621ae435b84cf1e553cb62a8857a9e57180c74e4f2989c2187c35d4f278d1a2964548828f0d8e18b40ce4f258d361ae2760c68f09e61b22670c68f09e63b0436445c78b8e16042bd836519c13c8e2fc8dc89e433b9436346078aa2181a568c5bb15a13c7e61a88349de3092c19340d589822fac41c87e9029620d43de82eb105e2a4441d878914b23bc40a980d51e3b19cc5cf4c358fe61ef461a84449df702ec4614ad18a9e2b4206ac28f01aa0a420a5c4fb02952ac6195852d045a3bea0a9c1530656024c29640d58d96111c33580d50d8e1c5c11b870a8c37186c35e8e8f0d2e2ac2365c3fd07f61b2a78dcd090f493c665868b469e170b2478582cc9e2f2ae44a24f1594b2368c5e282a4881718d43d2881908161bb2789ca5915220a445e28bb89e2332dc6598966921b24a4169890c9e1f0a044a9480d87aa2032786c3650b0128f62148a3c81ab10ac21780d4952b2aa4294866b15293c2e09d81049e131a440408a890d913c1e35c8e7f0d6e133c782c60310653c0e50b8ab912413c061be898a962f065458b4eff832a020277ec229045a35ac1474efb8126096a771c15304ae0caa5f3c1891dc50eee5488a5906f62f9c06382950522062c3368b130d8e13bc31583ba9df302ec462408d811a14b2406c80d0bfd2e3e0ca8b8e9def283477ac5c115853bce1578eb69de300d401b82949ddf00b41b64eed84a609a2354c6a90889262e2d9898a826b04d418c4eeb94423ba62d589c0996f094c6e2471394be29641758195168e368c1528a3b04fe0a04095863301aa1c4c38b8cb700013b9e35c8e7f0d6e133c3018c409317153c6aa800713153b96315818b0b413b8e1ab856e9b4729645488da2925b0bac172892c996f1c2c12c8cb69dc31e641c744619636118276fc10f05993b7635c86b70e523a3a230c46106e626d276dc0bb11bd3b66258843e9daf18ac3654ed58a8a16a463244db89b62352658c4f319611ce639c87709b6718541114cd19b660e3a239c4290cd633442394ed38d8e388c3168c389da302ec4644ecf81762362766c0bb11a93b2e55c86150d2e1a6435e84e1104d3b2635b86b91cfe283430184cf104d369e1a68da69d8f1844762c26304453a663018e989c9708fc7254ec3864e0ca412c81549d830c7c29441ab8e9e06aa026c03b00993afe30685c30af51d3e14d8179059106ae14d82c9047e06aa0edc74f03b50f4e29483d309721ec2627c3f9189d3af600188129d7700d401c8bc910f131ce37b8c7304a20caa75cc91d18ce24320a5c14b0a513ade05d88e09d6b03044fa47f58fea15ca759c7a51a12295c68e4eb18cf210e46a2cdf70d7533ee67d8d4499cf1a5c67341a58aae0692757c0b901862142756c02f0af93a7647b80131d393aae34e869f00253aa673a8c0e9d4f1a8407f4ea58dae11942cd4ea3924e185c3028c0e9d43183c3008c0e9d3f1a7c28a86d69d3b100c411480191ee100c009880088ff23dc23f4e9b8d2a1b62051c65d0146197a0d2c1a50b3d013602680829d33133c3f54bab864e2eac0e140118d7239fc35b88e5002224aa696cd2d17d53a5e34a86d69d2b04b43bd4e93899e138462e4ca3824a328a747c4cf09c2303a303c6070afd3a36186829a9d17100c00a4e8788ea0d9c6d74e85887212d273ec8f70806004c4094827880623dc00988268a4f103c293436786d20d9c721c3cd1c0b100c009833e9ba3154c33e4b9784ee107c5cb4d8b8c7a362a5eecbdd181d364631e85b90cb93566350867c9a8f004c3e94cb9807a01042374c1f86fe11aa233c46701052a7651a8a9c97e327b426c88d497db1ae430584cf10652f3e16e86da979b04a40774bbf8c7a16725decbbd11e6169c4804bbd8b5a16a44de4a9782a22a5c1944b8d965618f414c85a0929f1a5454e45bd929e11aa03dc07b0b79067e03d819e843f)))) (q (q (q (ReplayFast.packedGroup 6 0x2b942db8e36866b232c05b80bf0669090625b8240875724941c5c19f002b02dc05f801484672304473819f016e322a00ec151003a023459086e502a502363c287870e3e1fa404680f08117230447389031572185435e86990d2e1384620401d82a2007431482a310b500c605b80bf00610076045824702a2181c1958691155213dc27d83fb04661f843f687e314b22a4437c8a4f0d8e03c4075844d045a007419b86f70e2a0e2c12d8c1b06930d2434c8697185e16ba1c5c2871856035a119c2ad02a214b404582470c0e0cac3488aa909f60fec151823311d2096c11682290d8e2a24040423382a2181c1958691155213dc27d84f307f613bc35382510dda1c2c3db880f0e560e2c33b86790d321a5c61785af04fa323c06380c901f20eac1ef823287573bd42bd8a010cfe11b2119c1510d222aa411983ab076a266420785ff157d0e2e27d83fb02a20cac128870b0e5613cc1a4827d191e032407c838b07bf0114078871b14b21db45488ca0846709f427d83fb0d22306c3b187650ede1fc442182331da60f3c1e883d5100216a42b9438b8716152c0a8832b0692092c27d84f307f60944639870b0e0e1cac07c83de8a97244455c89a087bf1e4c13e84f709f60fec34883df12a61b9c3b187670eca1dbc3d5884304660b04769854b039e10241ba858b0b523c0c5ce8ef504362492303c691155213ec3c387e90d1d16be4628e930d79022e0a8860702961b0c2d78093011626aa372cd5d01e11b0e34d8857157222220a5c4fb02962aa43f18a4f173116be303869b056e0a8c15681510d861f843f687e314b22a4437c8a4f01e211345cc83370b5d1b0e0a88ca90d1e1f04361838a8b5f0074363822d0b5d1b0e35386c184a2366a347c52d19621e043c187851522293c38f82008c5300d401980371801186e0a884fb0296033455487e10cda1d72303c151065617263c087830f0a1e1c5488a4f0e3e1fa40a5852d0d8614b465882008b5f1b2c1ef8706840332bc36580f1089a32b419b820087bf0d2418c838b91ce2ae448143499e2e242a18ccd6919c9006600c8db6812b025417282dd12ca0b6e34d8edd11c1090635c869b1825080e37687b704b6012c2074095812a2382100c38b0e49025604a8a26826b1b944e88e8e812b02547a08201096e080c493813510921e243e082d11e4a259209ac095040212dc1018135124e370450c89a513be12e425f8f4102a2223477982db13821b2457486c709de13ec50182410f021e0c3c287870eda1d5438f87e907a601ac12b852312ca0b4418c85d718521e9438c85451a3e350c13e80d716d50c66107808701e1090627787c11dc60b443bb83df12c904d6341869117621aec4b28df702023864166829f048202fc18c813500ee019479942db924e12dc6e08a1902a20e0c1a6849905b61b2457484ef14063ac423683490f0a1f0416889650a471a6c1efc6291a890d26063871f01d50b6e6e08a190d0619a433586bb0be22dec2b842038d7236344ea42019e8205444468201109221044238789149e1fa43e0832b02a632a40a585290a5a092c10183df124e093c38287b3195a103a101c4f71406269427786070a46249a100cf4102a2223404a81af0d960b6c1a487e10fda1f8c52f8789149e1f04195824b1382173c1ef89271dc60b441008203049e259434d8bb10c361a3c27784fb09ee1bdc50187930f9a18a41ba8df7181e331c51085af0d8e18ac33084070e660d1c1a985c9143116be334866b0d8211142c383530b5d1a3e364866b07ad186e4d28151111a2e645548ae909de30e450185d50c52303a1efc6150446045c61f434982a232c40a5852d06921e0c3c28a4f0e3e32b44d286cb02a2223436187248693054429684070a5213dc277814b19621b2c44687c10656054c12589a51382280c39285cf079e0d2416889650d3618a46fb8c0f0d762e9476f43498656092c296840702961b2c0d7892715621854363821b0d062e9474786b885b73d040a8888d012a0b6c3f687e30fce1e2452787c10656181c493820104063b8c168896517322aa430d840906920f7a16dc6cb1e8205444468095035e32c40a585290a5a38f420489a505b61e043c187850eda293c30389270c36259434882d11da628845688a1918560d342228c350ce6350a30dc4f714062694277869b0c522ec46078b991da628845688ce7147a2862303c61b16ca286216dc1510a5213dc50189a50a5a102427786cb0d4e1f0419582db0a470b4412789650f161a6c31485d51762303a04ac09512090b6e0a58ab105b61b1a04acf4102a21a9c44680950fc21fb43f18a910f12293c36587c10656094c1288259134a1ed44e08523096e12fc35c82db0eee1b22291c9c1124e18547a08151111a3bcc347860709de13dc2918f2f1431181e3648683152a1aec1a383531d1e181c50c468f924e18544d286cb0d4e0b6c554877718721aec2ea8e8e85b71a44346868f05b61de43d647b59e82025477087ec812b3d040a8888d012a1e043c28a910e3e2d4453e84b7097e30dc1e9c9c1134a0f4c35c877789ee280c4d286770d061b1c769862b0eee28821e9cca90a561b24207868d07a61ed2560c3d107aa30d253ecf41012a1e140a8852d02961e04548871f16a226943c18a4f196232a44468cad186e1c9620787b50f661ec4382868d1a05) (ReplayFast.packedGroup 6 0x544172896505ba130434284411a9214b427784f7080e24f41d78945005e021471e89350902066c030890b05ae1abc5348d0a80c321741658bff05922a2c0f181e908da11c404180b3096203ec1a08c5d09ce018430b835f07e900be26081510a5a32c417589371262216c17782ed0cc2242c172896505d6217449b893110b6054417782ed05ba1afc3da89451cae17046a58a7117ea19dc0178851015e0b2a330c30b07aa34aa1d7c4c102a214b420382eb054624dc498885b055a23a4172896505de0bb435f824b04b2094c48587b5128a395c2e0866081f31afc18e844101f22a52116c8db1242067c70d40f98d7e0c7422083b90d0a0bcc16989650eba0ab407c8232840708a4116895081f3054435f831d08820ee415680f90c52130410187e30582293c67a420384061a1417982d312ca1d741d588de84071a1417982d312ca1d74101891111960cd60cf8334840713040a8852d080e1afc18e844107720ab407c86290d0a2aa427d83fb0eba2a64125825904a20ebc38287b504061ecc20786c10b8216dc50a8b3d18223b4a360c6850cca199c31585f1101e1b1a2a3c19f1c690ebe34283d507a234ca07cc1510d0a130455484fb07f60bcc16982a311d2216c49880f90fc21fb43f18a910f12299c3638a7f0d5618ac125825904a217c44a280f70cbe08062e0894081f32514462875d12162174498885b0d0a0bcc169824701f225040a9c5c1158103e60a8868509822aa427d83fb05e60b4c07c8a7f02a6094407b40f989821a140a8852d155213ec2798200802f0ee400e8a951de60ebc47184b7054625240a889a91122241c1608cb10a8e094c12c8929147a091c07c80168a8f241c25f894902a226a444882c11962278c55f43af920e28a40a889a911220a8c4a482c10a5a110c5028cb113c62b944058a99138619fc12c8409075e152436087c0888713dc5968c0705ef2a1c58942c182a21f843f68a5915221e2437c8a7f1e6e0ed207cc2c111c624a425f827d0d22278c44889a902a22b442a48a7f0496094407c8a1b12e6044c11142c199aa2a2417b40f98fe21dbc3858aa30e56151c68f873701f2110c58282c08a931e043c28ab10e3e3cda1d7c8e304fa1a440a88cb113c622444d4852d0c362a64129825904a224a456883af1436352c5fa80b7005e20921d7c7f1149e1dbc38287b3185631b420783af07aa0f4461d85490ae12b463b1871d19490ed612c8251076919863088a710cc2086c0f18bc29583067c53880bf016e0d1255fc32b0f021e1438f8f3700fa2ac65488a5919ca0ed4336828104fe1b1c3738f388d83186c54c825304b21b0254cc61b02a214b4658832b04031e1438f8783149e1e04548815100fa080254ac01d01aa0ee253ec2d314f903561518ef3113e22f444c80d505ae0b4c44e8a7d8baa091a4aec6850f021e0c5488a670d8e1aac3158ad48eef257449343b99de600741dc877705d60a7c4a34a3d833e274605b8cd88eef27443bb88ba93a322ec516868505e626ae16987b692bb1ccc470480f95ba1aaa1dccef3003a0ee445d87e7120a05441298a2d09820b5c54c8bea8fcf0b943dbc8e10943249c399896481ef130434287070e4e1ed43f087e3149e299c61586ab01ee17dc2f984a115451ed637687b709821a14658852d0f6a2a8c20785f30fa30d343e6cf1f0d551ed62fb8ac117751a3e347889887733bcc00e88bb07721dde516875d8d0a0b5c17943b9920a0544446875d0f021e0c3c287871522293c53387470fd21b2c65889a5145a289c34284c10d8e1aac615852d0c56175c2f8840707aa198c32e83b90f5a17f412585a5102e336c68e81c50c6a063c375475d91c21f043ae8a2d05a625923aec9270e67067c42c472d9132228416b868f913a17560cf8cb4803b1a3c00e8715055a175238ac2eb054624fa2eac01d0d1e3d0477986c3054624fc47e825311b221f44ca89cf0d4e1c540a2814d028e1cb44ae80170d220b443d4827d096e133c27087810f06209c52c876d1522293c2ea887718360af4364844d0dda127c1aa87ac8e5b3b2446c471994aa2f2238ac32b0f0a1c7c3a38719008e011438a471981de072c0e180c701a2062c0ca89fb141605bc4dc85ad1dee282238ac78114b226544e78c1b1d92091a372ce4106551b0e46c891f1d962832347c01d141d181e46c8095833e33e2046c07b1e7a004a00ec0951e82007404685ff85d613ae151854a811b13ac12382a302a20b4419487870fd232c43c2871f195e1a443c08a910d8e0bdc365876d14b2152c13e8b0f01022c5415e823703ae032407c872b0e5a1c2c046807d185216be15688ee8a9705b44a286990d2e39b42d744eb8d360ab4120807d02a21a6c129832b1c2e0f7e3c387e902a2052c34743b58d96339418c866d1c0d09064818ee7118105b64a28d751189007604a801d05ba0bac1728247013f1a6c70c80af0546242c045cbff1a75007604a8f41003a01f4156808a80fb054461b82590e3e13aa00ecf41012a007425f84b704820ab434882b702a21a9c779801702d604241a487810f0a2a4438f8c55195e0ed404f816d00fa320460e82788693022c34882b702a20cac12582a3069234d431483b510921be43b580f1036e02021dac6c909de0ed43e886bb157233147428a00876b1b1c31586c91222249475c8ed31246)) (q (ReplayFast.packedGroup 6 0x24a210fc21f120617f439582d705a6249412387618716237a395c583054625143b0872b11be0bac4ed88890d0a1ab460a8253124a04d41c582468ec30bac46f89a113b622243428a170ae22f1c2fb85f3124a0e2c12381350e7a1abc3c084bd1a1233f464e8d008ae30bac34286ad1b9230544178835028e05341288a5915221fcc376870706321b1c40c8357031218d42ee85708ebb20bc41d8a910f121a345dc473d84fa1a1452c876d152221dc15e86c71772127c3d246cb85ae1b2a0bac2bb02ea0672395c5f118a5151e46d854712411c96048890a8e273be444f421f843e28a2371c04b0391087e10f89028d970b4c354c233048d087e50f89a113b6222415782a31172251446f830905ae0b4c4928247043e0052184c19505d61a1400b85210d5234241948cfd028e1bb43ca87df0d820c244178b230d5e130c55185d70bb21b1c42488450ed61eac1528a3b0b1e0344361c5ab06e90c2652c8da306120a92360c4bd085a2e52354c6850f021e0c52c8a911b46299c15286c70d5e0344066862d098612f4371468d9a120ca40918ec28cc30bac3c0878514b2297c6d18747054a312c22c87128c53087c6944049829a01245d446198a8a22b22fecedb117117262218a268a931bac31684fd0f59148e16b8776897f135435a44b99d6e22ea221cc3f09aa131c6078df71b490f7e2148bfc87a738542fc88350fe62db21e8c4c317e50ee670a85f9030e1fd21dac5ab12090d262fb8bf2866f1ab441a87f316da2862195c4c30f610b06215891884831aa45b6401d897a1aba00bc017141e005c00e81fd855a23f2046c14d0e0d007600b801d141d01860878e6e803b005c00e808d030e28240c08185054624fc0308ef71421052e3d48781013f2964548808119221b1a030c25300c23bcc00b88b3132a21f44e782d71b8a30543c087830be217d42fd8a591522299c6298bb917d6282c24e82a51e761eb2046c017011a1b0c508408d802e33e477980171166018446c8685123e0a8c49f899510fa273c0cf824705a609f409a814a803b1afc18e8441002e018400e8a110d0a023412382d303fa3c44129809e83fb005c0fe8cf8826b20bc09a8a59031a02020fec017123e1afc18e8441003a2844046824705a63bcc45980610d0a265443e89cf02e20a8c49f827d026a052e5f586ad098612f40a581b38f0229643b68cfb161d052e2f882d3132a21f44e78327193a342467e824b141a2a8c10d85f302fa29d4504413584fa0b4c342882f107629643b68a910f122c3c43b8cd5162a0af45dc86c719fa029c2ef849f1875023618e86bf002e0184220801d14221a140468253196e0b5c04fc2690f06282453386ad0be228342e08afb19f1023600b88d9012a247a030c01705d600d649f82a3141d005e00b8035013e02341dc8061145a054444689a513be2414470885902e20a7c4a38443140604d4493814b0f021e140d98a910e3e12dc25c84bf01d603c4064801b00021b9c39e87a70d1a1b2436384ef0c62289c793852304fa25920d9c1510b91052e0a887c103fa0caa030c31d0882005c01a809f011a0ee47798a2d02a2223403e8061096e12fc0a58da902d6044c0d987810f0a1e1c548871f0fd22d741e98a2683671f0453f824b03fa249c6d98a268297005c04f808d077200d45168061096e3c92030c07d02a22234030814b07be03c43e08a7f0e361c7438f81fd1522293c3f286cb19c22e64226852d0a520cdc6568725124e289c769834d1442349c50c408d83660ab44608035120e02dc05f87dd1182090448186970d3202320d9c3b907a2091c160815105460ab404f8035002e0c7477984410a960ed425b84bf1b5205ac08483490f021e1452c871f010206cc078434980fa1ea41a443d185820ee404f80170d360f4470b83b582a218a403083b501e20cdc273cc570e390f4627582c187720a8c04f8035002e22444d489e312920f441238151058232c403e83b5097e152453f81bd036203c43b0808087a300d41dc809f054625240a889a911220b0465889e3002e01f41da84bf11c6152451e87c114fe07f449443b580fa054403083df01e229fc38d871d14b22a4452783b5004611320f3c117099e01ec59381e704410ee677980351e7e22f216dc2ad1181027e1728965002e00d416e809f05b628b21d7c7e91951027e17582e50d7e091c15682a3129223a446282dd1c320404087809f0c32061c72b41538c2217042c08b5704460356016836a806b1a1400b80d502a600d4179875d135500d600b80d502a600d416b87e6806b0bbc17682eb02a6251c4ef829f006a24120a9c15109821a1415682a302a60bcc3ae8aa905a60fec279824704660184078871b0e3a1c7c5488a4f1a1e1f943638cf5089a14b42eb856907a217f20a9c2eb05da0bbc496893711d200d416b80f9921603de4628091816e067c69d403582a213040488beb107620d43c486f90f7a33f46858c2b037a00d407740d59de622ec35380d480c301f40de83df14fd00be16b89aa802f1afc18e8441003a0ee401782ad0546005c1758948806b00d472e402f8d7e0c742208a950d7e0c7422083b901f2007477982eb055a0a8c474802f0fda1f8c37c8a67186e0bac2608beb05ae242c17588c510ba24dc498885b02a20b944b282ef05da1afc4a280f702a6395a017c2eb0546) (ReplayFast.packedGroup 6 0x3c041ef88ff180e13fc0ce8233048e09f45878e490eca150c4218bd70b35067606882eb0d0a09a470a820304ae20bc37b8a590e7e2e4414a827f0339026e17586851b3e1f3c3e38a850f12299c421832706522c8c5f58bb90d8e388c04785d707a101263428b0b113623cc15188e905d623d447785b70b8224041bf88ff069a15141e98cc90cfe012447d8233048e09f404d84291c2609c440e876b0ee61fbc2618b0f19f62db204dc46b08de13bc0638bb915122c3a024c5450856392413e86a8808b087c04d8045009106c60a38aa281231e84424838f08b22ee2022c5b70b061a1400b84410546372c6a8837d1e02024416b82d3048e151c07c82eb036208944c3886d136e245421580d1033e35542a18e4907be2f241bb87911ad201141ab8d4e87bf1f3c542876b10863c8414a422585d60b4c12382d7009616b41a6875d139621e44c8891d033e35542a182250192157c709876b0e9a0f7c13f828b038e38ec0e443df8d0a19d414786f5160e0f7a2afc5830d0a19cc21683df051e1d8c3b387650fe21bcc421856b03921b1c22fc5f70be6345a1efc685031606342d0862b0d8e21043f88b690ad60a163758e0e844b2e8414886731a9d06c646b875d119d02462208f010b061a141ef8713036202442d689b1130e21b449a89b70ae210ac06885f70be6157c2b28cc90f4e1e4c1bb845f0f9e1e2437c822501d906c64dd894113fa012c068854715f2091a048c58308823c041ef87e70e260df404889b1130e21b449a89b7122a15c421580d10bee17cc1428cc903621e9c1238793161e0ddc4d742858ae217cc2fb842b0d0a0d5c2b18569050a1e043e28a91180e1b1c27e8eb2850b034467e83291a12051c62787071ad238c2112c04701a20ca46848147189e2f6471840918b06012c1a6880f01221fd411241b18d0a067c6aa85431c261e243b58327052a06c40c5856f0b4236fc3f74225869a33240258685139621e44c885710bee17cc3d3879306f20e3c3cb87a115221e2478d86c681230d34664804b0d0a24dc42d8931127a10ac0488247080a2a445dc86c709fe18ac2d0859b031605ec2a181a91c2609c411287890e9a0a141418cfd038e1bdc0c486e6901f0d34025890b123a1fd62158d5e8fcf235c46288cf11b61d7621580d100962532389c68504a632dc13487810f0626644a089fd14b21f145488a67182a034451986c7170e17ec14a84fd0dc308dc3d243df8d7e0bac4968e57126a16b41a683b901f1012600b821f1b96026c10f83df0546005c2e08d5100920b5c16982470c5219843468861119e1a3e48a8ac1016e39ea346c8d7123a2b046a580b71d79198642e88c51582242a024c0170b823544370868f0cc222144ce89bd12860344346892304a632dc60a80490f0217ec2fa8a590f8a0a54519819117e51a366a58d288cc3110433087130b82012c430868d0f1232dc193890b0496054a347c2eb05da24b44a1893710ba24c449a88c50b56012c560868d1216033e3a6825316b2033a346c7a1100a20ec6ad84618be22c8a067c7890df21d3467e8cd7019e03b21efc09b0546005c34784611aa216941ef89d31102266450a894106120b5c1698547048d0f7e00b847d06fe039434682d705a6091c31480f907be233c48a819f1b7610ec56543f98ed6031c15243df80960d343f3833907f239344248e1307be2ee2346c37f0eba0d341dc8cc90d1a22144eb899d128615c42fb85f30c52091c392c73d08091a361a683b9002e11f433087f5126e216c49887250d1a091a3fac34d00961f9c01c833907f20c223f3ccd118951986462884f11a2232c184446188c228544dd89fd0a9321844a044618d0a11045de866105ae0b4c12386290a8a1f9c4d88935130e21b44db819501a210ac14a87630ece1da43b58b690e6e1eac3d78e1304fe0a0458b846106a615223f3c04b04821f9a314c8dd0c52248a3f3c34d009627fc4e5893d10f226442a28e4d0f421fe4709839316da2f9c2b7842d085e0f5448946618cc21d764de8713936224d44c3886d06111986370842b00960d343308d5f128519861a683b9009610ac342886106e624dc498890b1b4e0e3c07b8bc90f2e1e843cc824715221e245b48d211c461982370c9ff139624f443c899106111a3e35f82eb125a395c4a1893507a603e2120c34d08560dcc1c78799149e1fc4120468d869a332402585a9080a2a445dc84ef1b2e1a32202c04b0f021e5c4178cfd193a34241c98beb1bde1012346ca91177213bc23584291a9d198667e80ce8bab02dc0cf8155817e204a04dc017043e11040aa85c11aa2026c1518b611e01026e10f81550b82005c6a883810e260a8c3f382af0cc2026c2ea46618b820b5c44e88991a9632d22eac0170a4222dc42588ab115222c40ca85ab06e6359c346878114b2297c51c858a82ab087c38981550546005c1578dcb116a22a42d6834d0772226444e8a7d0b5a0d341dc889d1132227c45588a51096160c00b852119921d745918def0bee1b843d985d511421cf43c08797064e1a3412c8f09082206dc1c9415582aa0b5c1698247055e1a3a0aac2a30e26005c29082af116e212c45288ab113e22d42d48661064e0ca468482590d1a05545dc811f10921dac15247e7855e227a389c2eb05461c4a3dac14719c5087e10f8a288f532744471472b947a))) (q (q (ReplayFast.packedGroup 6 0x1a1430d8aa90e0e13bc23680c701de1c6c3908a590f3a0d4418c487593b23832145c2eb14fe1e043c28f130e3e1d1c077828b03910f7e07283df1a7d13c634284f10aa221b6060852a8de3191441e8401036e0a52295c8c5119e2364025864489e30b5c2a88dfb14c621844aa862888bf13c425d86f0886314ac6c18390850b0a142188472878b23f447d88e909ee0f12218c2ad06930304460428588e6298c1a486c908e6039402582a3050a11e42198d3f07be37ec175872d02a237545e28dd287bf0e9c071428580961a141be887508620f7c0c48183050a37ec322872c88632644498864513290f7e02585ad110a117c2db868510da37ec17580d10c8a26246e983df10fa1e044178147029a34243568def0bee33fc5f9843108b9117e4a28a0d1342276c444845e910b22144eb899d1416117c4a1487590ea25563c580e290eb030446e4285927a272c43c828513f521b649e89cb10f2117c4fd478b891223321a4c6c90d0a11cc072858306fe0a8c69f878b130e21b449a89b705d60344152876314b21d94533878110861ab46f78cfd1a120d245dc478b8d9215444308dfa8e5b030446c45518182235a239c2ad08e513ce16b8f2288e71b244aa804510ea271c4c689b513ee27bc47c89ed00961a144cc891b054624ec46a84730e5a06240c18551050b0bac0a88dd31baa372406484f305091cb64f6804b13ee1a144cc891b11aa16b44c689c710ea117c2a8c2d30aa225621a8c351071d117e17581510d0a1cb46ea8dc917061b1c279845e8c8b0bac068864488e70bac0a88045136a16b4342804b131a271c43a858311de21840ca837f0f42201442489eb180221145dc8e23018e032431684f308e61e2c39e839304fe38924ccc2d70bf22cea4aac2ad13321b241b680e5008a21d44e3898d136a27dc4f788f9074e012c1518685031216b449d82eb12aa23344f888ef10c2065442489eb1772388c277847108d6031c214843b1bb21cf407082591ad2046c383495592760bac4aa88f893331b241b68045136a23e41d382a312760bac4cc804b119a27c459e88610e8627ac52c8da3054a13bc6cb499985d6255602583a708fa27ac068886113e216dc4aa898981a229644908ee5052925ce46a8551833e2c721b6c04513e508fe2a88e5e843b08fc1b683eb04391d061b3845483b7094c12c81da8e7b15147238b468e73184c60b472d909221043c48a671bbe35fc6848e528d931b2405e872c8e6f0c9c60a87810bee17cc39e472d8e6e3b3436446198b521862364c737160100e601c80370b15177e169872c8bbb1b1c3648635076e177c2ee8501162a10ac39c417584fa29643b68a9101022c5436382370bbe05d431a8741103125462fb856a924329645488d6b172102ce0598ed8923323dc009885091ff3ab44c4411f823e3254336829082eb09f4348817501010d561aa844c824b2a4452c8127024a2c4c1484735885a1cd2019c24f11fd006601980188a4f33dc29348ff85ae3982477c5ad1af509062d382408e2b1c54509480d87ee2032043c2f51e110066043801891a70cf468848699d223c1a422c5a9162d209601c8c4e8e1f1a5435c46158c2a21a21d3c3a70e1d08fe1f68eee80ff08fc03f40df807a037c04147fd9932325c678438b8716237a3f3c52312c91cde02288bb008a3ada1c5c2d705a60e2c492471399fa364c5f546e1808a289a1c5c38b12c51b2e26185f70d5517f62478b8889d7179c2ad439f8be22db2101c2eb0d0a01243c0878314b22a445338bcb052a1b1c6f784c30dc10126175868516620ca41018048833b17e40ce81471b9102360a3808c808b0ab41cf8017008a13ac46084d919d62bf2275c903073f005c2758b61008a005c275848f171217f40728dcb1d121104365824705ca1a4400b848f17120e0c50b82a31112287c4a2854504fa06545a387630ece1fc439b86f30f562f9c214842b0676312c50081830ada0dc4237856f038e17c4235834700861af4297839e8d971a6c1e886b90d6e39fc26386a90c1621122fec01709d6372c2fe46a98c4617ac16680af1e1513ae00b804509d61b2c46f84d915fa1af434c8caa89d71aa400b80450ffa13ac46784d915fa1af473386990c26100c47b8d4689d7005c022844101ca220412384eb0fce1c4c34b8699185a361c40047e784fa0b9402585ad069a209426c8afd0d7a399c3f3482591a6230c55c880f1049234e2d6804b04a619d444188dd0e86233452c847d115b2e4446b48818d360f4435c86b71cfe131c3018845880623dc06247fd937e3a0c3548a170ffa0112412c6970d32234a407c4d50c3e1af23fec34d0096005c46f84d915fa1af434b87e78d3217c46178253030e2dc4441475d85ba24b434d8e1905921ae435b8e7f095217ac62e46a9855e1aa239fc25315022e8a389c6b70d7239fc30184c710011b2e2e0860d13d215ea354c0451e56116233ac54504a6061c4e48b3e8ac7131c469455f9e0211f45554459855e22e21e8c4d91e49087e4308a22808b005c10f804506ee10ac22b82af117a241c2208dcb1386012c151894910c203445118f011ca10dde29089b310162812138c1950ff90896125865e8093053412d4045843e005c0228dcb0d96005c3428b0b113623d44778853088223cc15188e905d601246a888fb06fa10ac068809b1202) (ReplayFast.packedGroup 6 0x28b437085c50d920bac470802f13be22344d2823f066e0d2c3c18a67164617c457d885886971a141798329064e051c0a6824f0e161bb43ed81750a022b7a19bc49b1992303c1a381918c1e16020adc087043a02444a3890502b6249c23986c9145a00bc4ef888d134a0c243708d271441056e10e89c10d9224140258091128e0bac516802f0d0a277c44689a504a632dc3c087830f0a2a44533874717721b1c0ad827f05022c345918b8707ba12743d38ce90dce0ed40c287a50322070a0adc21d0122251c1758a2d0d0a2a44363862b14b2021c5a3828f1442062c2a7859d0b62289a04dc21d0122251c04389c114060df40ad84730d9228b44d282eb005e2234370809b0b8a28844c48b81105e11820adc6c901ca3082095ce2304b5024614f812b043a28b4048896505a60b943648905010e1a144e089df111a26944fa82f3144e2384507833708ae0d2c4938611111e216405f855319ba15fc1b583ed07c23b1c288815b0a790d2e34282e505a60bcc65987810f061e143b68a9114ce1c7c5918beb170e0f7425e87b10fae2d740a3808d0a02074458982ba866f08743648905138227d44708a270096021c0728a03092e0cdc4938611085624144e08d2714423bac42c83730aa615fc1a387bb08910cde10e86c9145a1a14048896505ca241416982f3141e270465987810f061e145488a670e3e2ee45f584ef096e2d740a2853a812304ac04842038d6605d62fd85f50f590246048821d120a021c51689c113ea1b2451382b70d0a277c44689a50f6e0b5c65b87810f061e145488a670e3e2c8c5f58b870be20f7425e87b116ba02347118b8114410246048812b843a10c2048c21d13821b244fa8a2d05ba0adc482804b010e1a144ef888d134a148c47087b704a602440a688590aa623fc2d286c1025620ec5c38b230bf6375a095c6f90e9a31e4076409192662412043c21d010e005c2394087843a286429083b912ca024423981af043a28b416982e50d0a27044ef888d134a1b241a68cc9053e251c10181b3028e05340438c15166217dc2f9878115462a447118174810f0b4c1728685025605d44178ac90d9637bc12d86e904521f6c2808086836709f416982e50d0a372419485f70365080e169834d1992034404d80a9033a3274101412b8d0a15142d383d304b6388c5478de2815334bc3c14091843a270451683b912ca241436489a5111a277c50c8091128e11cc16985ad05ca0d341848571199217dc2f9872481230a1c10e8473043a0ee44b282e5143228b436489c1009616b416985210d0a277c44689a5069a3324202876d152204ac04884570152051c0a6868517721b1c28087d90fb61e4c38583790c620d2c37440a985a60ca46e987831946299c5b482bd0d9637bc0548283148d0246364821d138228b416989df0b5a0d3444689a519921014548844100960b9434280e51406125c2158bb90d8e34b427784ff096e130c04881450a72101c1c987a10f321e243f88a671a122c7c389409185a60b941948dd30f120242095c34d1992012c2d68685066e388c5dc85f70be61ec43eb808d0652374c3c48091025614021dcc21d13820ee428e8947035e14845168a190eee0bac364868513be223416b8e1509e609a44178147029a093c54888e100e61c2c5dc86c7102e1f6c30d819d0c6a0edc280461b87a63ad228ec29f07730874482821d138228641dc847393ea10c606088e086970d2c2fb838f16ce1ab2208c6850c321dda204c7050f6610421dcc5ad145a0d341dc8776878b01144fb421d843a0d9e022828b13ed0876156821c86a313dc4af421d8c3611cc10e86c901ca10c41a8896505460d9c69f8aab06fd052e172893f11fa052c48f436785a60f14555880286a303941518351086634fc1bf85b30a9e19f435186a506ce15f21a8c2a3155603941a88dcd08be1a142a884f715d23754424884705ae1dac3d78c6b128a1704330435186a20bac17782ed11d224d4498885b127a24fc4a1804b02a21022227c43319720dfc5498d7d0a3a02b425186a51b5e276433e8553067d10c630d8473043a1b2423c8431089e2592401c2d305ca117c3e08dd50f0213dc52c893d1a0a27fa227c34905a60b9439681510f821e043c28a910e3e319c5ae89b6886311e41be82a3086203942278dcd05461a1443684790aa1117e4dc89fb127e2184505444f88f20d441be82eb05de0bb447489351262216c49e893f009605442048943086316cc2a7859b18a6113c2be85e50cfa1a941b3440989ee0dcc2d5845f0862200c204840d1325219e2198b3310ce3a1a142c0d1050922162448a9e8c3711cc30d821c8e430304461461b89122a7c071428594b21f141424473855a11cc10e86c90c3601144da89ed11f20db42e0888b05ae246c46a8d4b1639186e175804518f511ce10e86c9055a0a8c23984f1808a23e2239c36d139a157c02289b5127627ac43089f087bf25cc48d43af8f020ca21a8c6851926273c4238151075d0c66322883d1935087610e847305170304471421d843a178c23942859bba2e4210ec28505a6259410e82d7055a08ca10ec28505a6259416b84730d920a8c27883df0182039469f837108f210cc65c88c5119e317c46c884f1196230c468804b0b5a0a2c1258319096e36bc4ec887503ca087218cc04b0b5a0a2c12c825105d6)) (q (ReplayFast.packedGroup 6 0x1b1c1a583b7097a10b431a8545103a064c6b441358d9201144a3868513be22344d28eed0eee2594169813506121b2c5f58def0e6e12f41288259036206ca054c0dd010e11ec22b804513ea289c20d8a19015228840ad81b683270d5c584415b8a8a1484022868513be22344d2808707063bb42d4877712ca0b4c0ad87810f06297c3f88a671a3e2f9c3658beb1bde12f43d387930dce0dd45c9415b85a616a42a286c919fa34241938c9d02b620bc6f7819a82b7021c1c18045111a277c376879506ea1f7c16986850eda297c54881930b162ee4316818f0a02076c24f82be81bb021c23d8045144e106c50c82e505d625944a380a9144206dc022841081530dec06e85b9034a0e741d2882106be00a2024c045145a14840ad80450d92251c1758a0301a2277c44680a9035e06743bb896505a609f4587896d14b213fc3c08048833b1b2406882eb008a277c44682d7159206744178a5912420a142c28294815301144a382eb11c2241477680a90941056e022815b036f0a7c482415b82b601142908eed0eee2594054c2d3008a280c34289a5036e0a0c3c087830f0a2a44533874717721b1c3658b231bde13f405487a50aca15a468e4283808a280c34289df111a269404383830d9233f46848c9d0dda1bdc41287df10320a0c3658def0e250a0e41788350f8a2a443de8bc90bba032c14186e706ae2ad20dbc0450d92280c215868513be22344d28087070606dc67e8d09193a1bb45ca84bd09861eb46f7862d190d06de2a285a908561a143c087830f122a445338b691a3e384c5dc86cb1bde13f43c6419b8d0a01144ef888d134a1b24365871282b7011450186c90d0a021c1c182e505de0bb44b285230eee094c30c8ac9030e20bc41d87c50f121d3467e832d104a2f2406380e71755024606884f705ed011615680450692021c0488b5f0d920114043848d01222b9415180e51a7e0dec1b88433066e285c4a283b5143d02460438045091a056c36482a306320d4446680910336251450084f701a206da0cdc6c9010e011424682a302b60c641a888cd14190246022815b0122021c36486bf05ba0bac38a892d03362174164807f06ce39e42aa85ed18850d9e24688cd077224e43248c42863323f447d88e909ee0c621a8c045010e376c02280c10d920a8c0ad8a0d06a225145008a1f01a220f4152435185d6231219bc09105d61d72022c087066e12040228e54866f1b2404884f102b61014151804513d624ec27b82eb1a6a10044b282530d360db455c891a82b702440438dcb06da123c2688d850cf21a5c34c80e393b211541ad8e4281230d9c0718087066e0a8c0ad8b5f06a20b4c16b89650466021c36480e51a7e0dec1b884330902030446d88c511ba02441dac7ff189a13bc40283f908d90d4604383370d92039424080e30546056c69f837b08660ed41a888c0876b03040ad43518d92317c46288dd05d60d42048c0870d920b74175892d127e02440cd8bff0cfa0b240f4855a82b7056c169896505ae01141ef415b8d92021c19b848101c60a8c342804511f2271c4c689ed1276054417583291baa1e043c284ef09f62964548871f07761b1c4f88633168e2f6407840e3810e372c071815a86a33c541d743378d920cdc1da82a306a228444838a051292034427b82eb036f20f414a8291036e19b432243518d921a142a88dfb05d603441a8872c836f06dc20043b98cf6155c43a43b5866e021c6e580e2866f1b241e28685054601144f588f912760bac068815b080a13dc378415b810e372c1b640918d0a2664461408782b60244043801713e90c6617580d105ef20f45c882f718d5021e04380910b91056e2188091855a02420a5c5eb0599024618c8337010e0ed423c8a9f0d92024407286bf01820ee40ad89650d220a8c69f837f0b66153c56b814b132e1f043c0809f1289056e219815b151a34fc2a7837e877311e4268844f0d710ed619b80871dea0db219bc49d066e0c6436480e5076a11e446682a304390ed61da83370122021c364851d12ca0ee4025804513de27b40a8852b1236307455c84a70d2e20cc27088d48a570b441bc451d8d361adc30186b9008a21a426d43b5810e0c646a885a5066e11f446686c901ca14741518045076a26d444089f11276246c025896504a62dfa28ec4331ade134422a83eb0d791276022834911f1113e33c86970d321d0219bc0e306d90c6604880870d920c644b2833714c60cdc348844f093a147447d88fd02a213dc6338aa9109212dc3c48c1d11ce0b44194451d81821a44151852b11ad1276071833688c325041bc890a889f0cdc06082a31182237c3c583d391ae231443088dc866f0cdc1e94405808a27b21e9c04513d627b469a8c7a877301144da43b5901e2ae434b8cce86f3094c6c48882866f0db402288d515fa136434b86990d7a184c4194319866e110434d8d850546152c18c88691cfe1adc35c8c5f0c06132c20188f71882004c73e8c2f0fa6012c068825316f90c664df869b066e3614151854b141a240c500804b01a20c6219bc0e50546011447c89eb127626d443089f1066e125446689f2866f1a6c57e88d4843b0dfc69f415b886611e434d8a8d0a9e0dfc22784d110cd02462ff8087843a021c0ad8091124e11cc37088e10b8a026e6a58858812308740488947010e026c22b815b08e6) (ReplayFast.packedGroup 6 0x2dca011c0ab006a2bc4074401b80320cb43c18a67003a1e1c3f4801705d2006c2608bd103622dca00dc2e905ce005c00a8019065a1e0c5338b87003a293c3aa87850f0207d416e80f103360bb40d982cb059203d40e78c31004205c400d8d630d5e080c2fd866b148e015c2258023040d006e16e80f1059207d4176802103d60034165871f096e006c042808301f604c446c88d718162382010c0f105ee0b2200cc01503ea0b7400b80e504a60064010845701d303c416582c9016202ac17b81791d1a251c062c2ad11d102ae4a58043854628ba010c019002a094c1158257049607d415b80170042010c05582eb025a0702055c83b10721be43f48caf1d2a2f42021c2b705ba110407280f103360bb401a82cb05921dec08d8129167202bc17b8007001a07ac0f780c501060404086810900261064052804301d21c745278a670d5e1acc33585f11906112a010c22b056e0b7425b84c1097a130c078819b05da06cc3bd811b02520a2401a8b87059602bc16481cf01ea092c0fa844101ca03ac38d871d0eaa293c01085f103fe081436c8bc1048617b4003800d02e2020c0628e59021a0424009841907ea02941a3804308921bbc2178a4680432e1c356866d0cd602ac22482ef0042008c10642ef948e05c469d82a318f90a26144883a80330054129822b04ae005c17482ef05d620d43de8bdb10721fa441a87bd10761be400c8caf17a21bb43ef8aae85d7007417583098bf61aca101c2dd033600640d986ed003a080a00cc83905ba03c40cd81b30dda0b2c3ef80f50a0a05dc0ba82ed05ba03c416481b3106a1ef441d801906aa20bc16e80f1059603d461882c903361c1c0d981f5000205c417bcbc10db100663ad86f900310bbe174801504a608ac12b8017098212f426182eb105e20ec3e286f90eb6006c6038caf1c7d006e26080f105ba066c00d40f18d420bb200dc6ed098612f426082dd03660b240ba8019839e07d407580f10032083400d8b2502e22f0436c82ed92120ab451742eb84a60afc01982e5911a0ab442942bf8b5e2692146ca03055a23ea144c6f901d50a0e3508909053e252a0d9c995036626b2135c91f15e22472018c24f04650056018822b05ce0cb43c187850e3e093c1198777158a2d74151890b118a24fc49a819f1b960052134cad915f634a2018c2dd00620ba4094812d03821ddc00b80eb0e361f1458d819d03bb0a8c07b41c1958a1f8c5e841bd803a37bc55184c30bee1aca0d9caf1132105de34484bd0e6900c600b824f04660adc0ed81770ef6215c427819f006105de00b82dd02ee32bc44a871b0e3a1f145628e4f1766066a0bbc01705ba093c11981db056e1c2c03987050dda1f6c3a887b30f2a09ac0bb882f107620d452f87890df21ef43f9832d01d603c479b8b5d193e0a340688289037a07045928375033a05c41348e35036619a4337854d037f1b041eb8aa2836705c4386858b039e34a41648d270d4228aa0bbc017049e08cc0ed870b0fb61c143d9826b0eee1bb43ca801d0a0606cc19687810f061e143e28a5f149e1c7c6038c9f01d603c479b8b5d051a0a245928375050605c46f7868702ee153471a86ad037e17c4629858b1a5106ce38587db003a140c3bb86ed0f2a0b741278233049606cc075871b0e3a1f1452f8a4f180e327c0ce82831bde1a1c35685f115b638d46298d29032a07720d9c24b003a1ddc376879505ba093c11982b7051a0344144819d03661c6c38e8a5f149e327c0ee82839546130c60641dd9bde1a1c35685f10bb2175c56d8e3518a634a42c786c30b1106ce068801d0dda1e54039875101e23cdc5ae81bd03660dd4592817703ba2a8c26186af0cd22e6437a872e82ef05c46f786870a9a38d435685f10bae176c62981771a5220142c7426b83b6005c2608ac50e3a1f8c0758b5d1a9214b40688507075a103a134c1bd03820ffc2b685f303b9093e156877683b732ec5a68cfc836726944c889a115ca261a0cdc89510fa066c43c41b194ce007452786af0d662f2c67a868707b21ba20cec92b123e24740cdc6a115e10076344801c810f1a6c35b86b91cfe0f44043414b8d46052a0cbcb0911a615bc489856a80bf000c02f8ec48327064c6a587a905a636520c9c90d03230b5c57b40d587da03520adc855118223ac56088e6826b177c45e40dd86ba0642054cafb1969026e35c87390d79021e301856280933b344574045851e0a440cc81971649005e0228431008a27d451380490886005a024c0450862011402488e1010e289c2e1809b0092011451689f5008a037436488e1005e021c51385c30d0a277c44689a510b2154c57d80a90afa17c424d83470d5a20ec41a87890f7a2ad41a5409b8136249a095cafb1e1a208206ec045144e021c16e82e512ca238472c88590153170c2a984ed047e303a024c04513ea005c02289f5144e021c20d8a19145a012422b847b01ba02a44a388e1026a24140ad89270eee25946c6812b14420dec6638b33181d04ae13e82d3008a2414513892704d6021c2e786c90d0a277c4d2854502561e043c1895d14b21db45338d1f097a130c66a8692825709f416986c90d0a01144ef888d16620ca464e814d0256096c42482270ee60aea0adc6c90d0a01144ef888d134a0b5c2798ac904d2093c0a3814d011a20bc41d88350dda2a443c487bd1032))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174083401585ba0054468803b139e005c4f386a110e20ecc1d883a900e201bc03680ff00be245c5ff806a80bf05441fd82d7038100ee00b89e70d42110457888d10d4201a45ff877e80470f4c467401b895e2a9200ac017002a0b5c00d86a112562394010c19f017e34c200dc01505ae0b7400b8023002a0b5c00d88c300420774470402185ba006c16580af004100d627786da80430b741658021020a12bc7274021827a393a00dc2dd0042017c16e801505960a1c164802103c607a45ff80ff1cb2006c16b831f049e01fc018824f01ca0a1c54584c1017e1ccc428803b00ea0f3436c80351b3a204a01ac0bf0682110401a822d01161f4c6378b50811712040b783a30b96191a01ac0bf063a1874738827b0caa2b945fa87d3068e139c5a84021802a0b5c010890b0546249a010c2dd002a0b2c07d80ff01ea0b2400d82d7063e0b9c17480210116215c006817102fa020c04287071222215c018867d08522e7c3dc87c318621be479b8000804303fc16482d703d6022a00dc01505ae0b7400b801b0d4200d444b8a13125623944ee81e302120b1a00dc01505ae0b7400b802305ba005416482cb0882039400d8021118a236457880b101663a3414f8e4b025202bc074402181fe0b5c00b80e500420b2c0ce84570162032a00dc2dd002a0c7c00d80d10856393c096c4ef18b1006e16b8017003504a62cb8d5881d32a8455b8aa4819703fc485874f011702fc3ea405f81fe00865ff8d3b17f201aa00cc4c30611005600a8151028a0b7400b8019006a0b2c02b8021121602bc0454021802e0b7400a814502a2006401a802308820b7400a8019002e05140a880350036115c0658bff19f2005c00a814502a2006401a82dd0882006c22b80cb0eee0b2c01082e7006205340a38c511c9e1b64277813d180e1f3c3b5805f015e041202fcbff01fe03a42f887611b9618f402f862901e321843e940e9803a1ab4359866d0d0e130c5a183351545032e03488c280af0a8c3bb40358d421a8c3528a13125623943f5819f09ae018c08c80af08d1006e00d8023925623945ff80ff08d1006e1358bff0036235c07f815480372ffc5788cf8803300541908151029a051c00b801b0046039401a845705ba076c0d781f508820b2c05880ab003217c42fc8057054601a44624057928e289c50c8b810355006616e845703b604b415b844103ea03a43bd8231046a10ac02b801d170e1acc26187b10f4e00643eb878f0ea61d5c28187c50e8e1ef422e845b01ce2ad40e481c30ace0e1c0c2835880af10ac41d88350df21d6c3de820b0412061c0c2818100ae016626183db0889015e02c87010f1e1b9c0658ab51a0e03b201ac1db05ba00d2011c01b03ea00541908151029a051c0a282b705ba005c22082e70046115c010805701d3213c44a80698d42396407f86d9059210fc5e0817d0cf9015e5c3801d01a21c2c03987050fb61d4437e8503180e1f3c3e386f90ed61d6c52780570bf633c202bcb870d5a1acc33684c30526007c0c681de8047066c38586f70dda1c1c3ed850500461a8435186a5142623945178a070fd611f426b8d6d1455008e0cd81b305960b2407a81cf00d2015c13f8181031a08243a987590e2220dc5a0401b83ea00540a882dd002e0394078801b004501ae05f8850803f082c104801f00b1008622b82e702a205340a38017105e1f146038ebb0e161f6c28183ad076e03a200dc2dd002a0c84173802101a2115c00b80f1029a051c15f82cb059203d40e7801b0bf617d4074801d00d503a6173814d105e20ec41a87c50df21ef43fe8c0680370afc0a68147003600745c386b3098601ae1728aa2803720bc41d8a590f8a1d6c75d820b04121ed4046801f003635a40b94021802e05440a6814703361ed4046819b0dda1c2c3ed8505033607d407882bf05da0b2c164802101ea073c0b8805700d305d400e81771071015e00d801d170e0cac359401b905e20ec618875b0dce082c00f820880330adc16e82c9039e04b410582090f5a007c381877d00d2016200ac015003204a4196878314ce2e1c00e87870fd21e143a3871f149e006c6578f3700ae1304185852d185633d45e585f902ea1bac3d3878f06b2012c1c48cd680af015c00d8015003204a4196878314ce2e1c00e87850e3e293c3aa801701d201ac0edc6a1015504a626185fb1ac501ae15b82dd0592073c09687ad02521df4034c06b00d20bf2096c9a5054624c2094ccaf0f5a04a43d340e9865a1e1438f8caf0f021f1400b82e705d2301c068850317521f6c023870a80af0064196878314ce00743c387e9002e015c00c832d0f06299c00a82dd002e04b40748035806a02ac0ed82a303ff2bc450141db95e224f2094c78f0e063cdc02c820b040e17e40c08b5d0dce0d6466940e985ba005c00a8019065a1e0c533812d0366066c00d8b87003a0b9c17481291ac617ec0744129802e005400c832d0f06299c09682dd0336006c5c3801d098604a2096c6830d421ab45038a13145628bc2fc89cd143904a617482e705ba005c0d980e983b62a8a00dc01500320cb43c18a67170e1e043e281f500362b1422b8a67003a0b7400b80e501d20ba460380d10a062f243eb87db06721ec426181b080370064196878314ce00743c387e9002a07d416e801701ca006c141802300af13045e881b1025a) (ReplayFast.packedGroup 6 0x37ac4b280430065042600480170211010e0218946825b1b5c31d80e90253135c6654043861e0c44516888f149a277c00480170086283c084c15109820bcc194866d0d121e043c1878714b206c43f482910fb6352406685068087280c470888f0a1e1b5c51389dd14ca1324036863b08fd00ce004804302a20424501401980320074019410995e2283a021c3290f0e1fa45168a0315e21b6c50784ef17a100565168ac5141d002600b800900860052008c2d10021005600b800912960b7c4b48015146228d416e84410252386479881011cfe042435b4129802e00244a582df12d2005451883d111c9042639487ea819f289c043cc3f0d6e133c6fb407b85923a9c1658e59019e10fc07d867d0a3605f470e40098012021c03d41078c26138456741058db21ae45fd8e7f0d6e179407440ff8bda090c32340e9879a03a2043c2dd010e098400b8bf9146a0a8c07f88e0810f041422b8017010e041c62f8017146a10ac16e812d0db5041e51a82dd0882041c4a282df0d721adc4b284cf198a01a2083cacd17621c3c36c86b7099e18ac31d85f11bee30b461788f718ba100c00982ad101229843ee4087802e309c46288df05be021c4b24105802e28d4068816c81bf05ec0078e2c80f700540048a2d00f60054634407b802a252403d8a28819f02fc6bc407b802a0b7c4b380cf1126115c16e8441055a241c36d86d909de18ac31e8c0714461f2c43087ab138621142e588e314362b04034400980120b7c16e807b01be24f4500801717f228d407f88d681bf01ec00482dd05be037a07fcbb10e1e1b645fd863b01d3100c48c40df802e28d406f82a3144e1b6c28a8df70d6d039e0c0818f03a5037e00b8a35128a3a6c36d863b0a2a3a0462e407b8012005416f8c8880130b7400a80df019e002403d8a29140204144b1407b802a0b7409480e7054601ea073c0cf12ce1b6c36c85150c7639fc4ab407b802a033c16e844101fe03a2004c2dd002a037c067844101ce28a44a28a0112c60b2474d8e811c9e1ae42f680090a2a01ea073c2dd002a037c06784410252041c12381090db218ec31e862b0db6145407382ad02a2055474086b9002600220aacae51016270c511890708c62d740ca85ab0cfa1c6c2a187fa820f0b7400a8107025103fe36d86d90d7239fc07f4129819e28144ad870f1cfe1adc5f186031cf9041e00a80cf020e2592084c9490db61b643878e7f0a2a18ec74984e4820f0b7407481059c321b6c35c8519167103fe28a863b001201ee03d84e481d3005451640e794221b6c36c8e7f0a2a18ec41340df819e2bc45028a011cfe1adc3878603098e39f2067c6950d42259a01ec69d0d3e289c50188e1007a303a065c5b7176902ae4d2888d13be303c1e78aa2803f09942e68666802b005c00a801f12d20b7c055408d8d3a1a7c47b8eab1d1501ae28986cf04c6198a01ec50f0dba01d431e803d00d5022e0d780e518ba21744a28dcb074e24d442f804b1286016449e806f058213bc4628075882e135c046406f86e61f2c6d3879d0f562504307805f8b82356a02cc47d064500d62d48ed5030e39143fc401f80b20a8c00f805f002a259416980350d0626944468a0f120a054426086af107620d441c87890df21ef43f48d0b1e6e30ac6f686e702e231f200fc05f006a0b7402c801512ca0b8c170806f05462fe434e869f01ca303c4828a27082e238426b808d0a26007c631829a80e3092c12986630c2e249a00fc51312ca238434f869d181e0b4c341818b16a601c400f801d01161ab200fc69f0d3a303c501842b11c2135c20b89df111a2694169844101ca20ec3c4832d028a150424b807517c2364413185f1003e249a03ac0751441023636e853d0c822772045c5f10d3e1a74607841713be22344d285130d9e198c131823b124e020c0ba80850dd901d620b8a030cee1104072882f10761f143c4874d065a051429e854109de125c58d84ed01ce28642d481c880e3092c12989270c2e39da037c059006a0b74151850f17f21a7434f8c0f144e1b7431e864100d6037c470806d93ba135c532406b8a1e19e45778e7280bf0a7c02cc01512ca0b7c17182e105a600d434e869f0d06251c62e893710b60f3c02c893f02a21304357883b10721e243f4832d0a5a092c20380930e0a1ecc15688e91a1a2514207890b1aae185c4a085c10ccd016601a869d05be1a7c62e82e305c20b4c34180e5055a016449e88c509ae017c0a2814d11d214841e7885b126e25142048dcb074e105c49a885f0a7a012c4a184ef0b560dcc3e482c080bf23a429083cf10b624dc4a28dcb074e105c49a885f128616ac1b9805f0d5a17c4499885b126224dc12582590cce06f4100405f809620ec41a87890f3633f4204839080b311f419183a7128900d600a896505be00d400b80aa806b00544b282dd00b200d41518058806b0b7417082df00be1a2c1698035127d017e57886db0db231442778513054624f4462805f1216251442e86410c76098c0418c5d00b6185c111405f85a60ab44748945126224dc6e5863d126a250c02585ab0582033c3e7405991c2259434582d30076283c01ac151098200d4418403b944e1b6c36c8c510a2600ea00fc68b05a61ab441a87bd10761d6c0a6808d0dfe01741058059003d017634581d7037d00ee44786410c7627740418c0f09ae)) (q (ReplayFast.packedGroup 6 0x301c27786db149a107c076842b078500ce00c8031002a00cc4a280330a42002400b801d048e01042fe80170012148400e8247137e012c068800900ba1e1438f80ec80bb32dc1d5404181a2287c43082a50ec61fc41d589bf1daa2d8450b4033835e002418e83a71b96217c020885d126a250c02583730b560174019805f0d3e1a7462e808b02521b440a281550c2e183c230405f926a217436b86db0c5618ec3208a4b13ba020c094813b18ba132425a853d0cf6101c329864f072215ec3cb8b85128100ce350803280bb06bc1d3885f12860dcc277850b1b6a1f2c0378da70f3a1eac62e89410c02017a020c5210012005c03580d100121a84020886f137a0a943b487af180e13bc019c6d70db6190452689dd0065010635080d108ae1104430804b0c52221c0fa8069061e29344ee803309de29546034019802a039400c88d1118a235c02e8059074e237a00cc031002a00640368041128a02c4506406d939624f408489fa808306bc004831d15ca01044b2868b05e626e403688cd0b6e18f46f880c51d3e119433b869d0dba16745a988271496091473a82790c2e1d22036c0090d160bcc49f827d10fa273c4ca8a0b14ba01b45a384bd09860964128876314b21dbc53387811a3604e43568aa30bb2347a036c5ab032a012c00481c91bb21d0c3a287470192296452f8a4f0f0a2d1c51d83250ce609fc0a6844708920f5c25e834f164a18bc5234041835e1a840628ae50012010449b893f126a0544260804b0652374c3c18787149e06c43f48c2b0e2e348c06b404195ca010403640c5919a16dc31e8e2b1be101b603680b1132a273c43e89b90a8e282c1a685ad0a8a23bc70987c30ff220ec335842f17ce1b2c0cb40418d4200242e08a9f016201d4020863d0a9e3a92058c00902120fdc1fd8a9680eb247c43f8ac080db002465b87870fd201040a88ca9021101064dc8a0b009606542d5806c803300c400a807514020054018844101ca010400c8964811b2d1c6b88c4c803311040d780e500b202341b88d510b4a143c23e8945142e02c45698595137e1b5c025834d0cf200642368c0b018e05144cd838e816306bc2e88a1f073221ac52e408d96c2157c1bf4075835e002422080e5074e372c02c885f136e24f44ff804b032a16ac03a868b04fa2dfc5a3824b04a61d8c48e876f0fe20aec0e7815304360e7c4fe407590f6091c35085d5123a01a41298035061e29344fe89dd084200cc2e0850b0daa1974300860f1cf901b61298d81196d00c601882db002901ae4b2801d8d16007202ec10911b100c600a82a3002a00c402e401d8856034413e829112da39243b183fb067a0072018c06b055a031402188fd018a03441568457001211041d38dcb10be23cc4808d9f0f9e1f1c37c876b149e2e4414a828104fa09fc0cc824700da01a40fa803080db0ab46e588f310aa10ac526808501d6051c453887280bb005402e806c80e305441948ac50f0501b600a806b855a240a020c6a115e2354423e850f00b20c4418786d700821654233405d81ca0ab414680c511ea04240fe83a700b100f630785c30cb900ee53686ac802b00545164033825a1324532401989ae023200ac01911c2002422080e5002a00cc22b805d144e259434581b7111e00ec18a831314d6277401e84210a161b54035878314ce1ab435785f1096e3584331406b864e32dc125807117ba249a01dcc5112ca1a2c447803b0cee1a746078075082e13bc3678071064e1e043c187c514ce1ab42f8806b0cba249c2fc8a1909da16c44e082c1144101760db81af0d4221341868733059602c4059829b035635642aa8d76802b00245078151065200543c140338032280c28788e1111e00cc1898a6b144e00f644789dd14ca01b42648c0f0d3a04b2019ca03007a2bc200cc019145900763b78a4f057a0aec24f81270bc2140c65387d6803300cc215800913be2694446894700321a2c13e8b911c921d8c52c876f14ce1e0415d801d0d5e0ca41938c9d044e1784261814d154500660218a0f00322592021c00902a20bcc194866d17350066470888d134a277c44780090086301c277805d061e29344ee8777023619b45c8876314b2299c3c08329064e051c00c411b810a13bc290888d13be046c35784b714ca289a08dc0d10012005c417883b14b21e2414a8329064e051c11486ed0fbe1b04281405d8d421b6a021c88d134a277c00487cf0f8e1e245338329064e051c00c8776806728b401980090d160bcc507803300861a7c34e811b0da21b4c4a3800904fa1a2c44788e1181e017435685f1144e055609484171576198a02ec4d7107601743c483e7070a0ca208dc03d00850176417883b0eda1e2415e8b5b0651010e01981ff128e0adc18e8a030a1e1b5c1248317023604fc470888f13ba22344d289df04fa1a2c0048043029a05b40aa85f10d5a20bc41a8a590eda1ef415e82bb044e1c1c3938f3500ba289c44689df1b16096c5a38a2082db09f43458327168a1e043c18a590eda299c15d801d0d5e176c2618aa319f608bc14a41558a1e1b5c470868b0012055435784b7144e33bc6c5863b02520dfc5288c0e82ab092c44689a513be1a2c41788350eda1ef415e82bb039e089c38387271e6a017410d892680871a2c00483290f021e0c3c2876d14ce1c7c00e86ad0d5e0f7467d80ea8067) (ReplayFast.packedGroup 6 0x5c51a80150d72133c35b803312ca0b446628c2f0c062492019c009002e28d435c84cf0d6e3a04074810f029500c6156802f91c2002400b8a35019d008e6b88844804310e428a846c801300840048a28804300241c58014801300bc51682a3004600bc5088151145a00540108907008200244a4803112ca09f4471805f15ca28140688b910ed21c8c0754031920e00c44a488e30e5628140198a1080631a844a48891120e26a44f18ae5018a270c5118bbd00960d3447786750f421fe44028e1307262db4422842d0bae2032017c015005e0a8c00a8021005e0b4c4b286a105ae008c020855d0062010c2e586810466015c02c863d007e217c69286d7072e146c3328d91077e0f2c131862680b3130400a82d312ca0b5c07c81510d42002403a807b11ba016446b407b8236175203ac91d124601660688d65054a13bc3b386d70f5618ac42240578c0e2bd2021c0e5002a00bc16989650d420b5c22084950d0223342d2823308be010c49e89351286012c120404389820544004807b137a26dc2a281951aca034427782a517be1b5a018c015004200bc169896505ae008c5728233006203dc084819f017e025403d8c048063005416b8af5121601ec48a4023802a00840188015063a0b5c1698965005e015c0728dcb074e03e4011804300b218a403a819f017e175405b80f1046501d648e891510c2239a020c0150082008403a8a2d120e284450d85c10546252403e8ae5140a224c00a88e303262b04494803384a603440a8803280fb28b454f8a1102a20054010844101ca270c24a890700960a8c4a485c111260054471819315821a8449480c504a6288c2d5819516ee072203ac0150082008416b82d312ca151c00a82d312ca0b5c3f385c10546198403a84c100fa2b94346811b81a229e45ed407d802a0b5c2e082a30cc20b4c03e815a80eb01d446c407d80fa042646c807b119d01f600a82d700ea1a3c03dc4c102a2002403e8b5d0e361c7438f8a59149e1f945cf844d19520d3c6d8404180420104018ca2d054600c2020c31d05ae0b4c4b285470fce2d844e685c10546010c346815b01f2008c31488610d1d0086156802f14590066010892a802b005400b8a2b002e005451782a3002e00544a589ad13ce00240848a1302a200645188a35055a2ae4484892b04a60c943c0878514b21f1438f87471e6e01045038ae5138a012c44188e500f62872084c017002a252c2208dcb138a0ab4484804b0212281c21580d110c228942af894d1439042600b8dcb138a012c1d389ad112e279c44a800908fa35444e688cd0b4a2874512834d11de065433a87a10ff22014495839316da211420385f10c56198c12582631bb214446cb41079c4200a206bc083149a3822034c069119a017431e846505321b72064c5b7119a017431e80c5039a3a7c7528e750aaa03a2058c50f00b235442ca8e96812f143c7178af08117022c2878d1315e2115c1888a4908fd022e30984be810f15dc708800709d501c61f98c0e80df002c001800d1be60f32035c4ef12d90056035806f11c20a8c47088c5002e005451a844111be0ab446086b70d7239fc55c8cc309ca230c251873f0dae18f446e406f802a01bc00b8a350d721adc73f84cf01d2180c130406f80d6005400b8a3500de1ae435b8e7f099e01c404382ad011615744a28903198a26fc49286230e7e17942f38a1f1d361b5c12f8e26811700245068903198a054402583791249021e00b8a350d72133c25b8e7f0d6e002403d8a09100205442f283290dae1e1c2778c5a80f7005c51a86b9099e32ac35b4071802e28d4513806f810e35d4083870f0d6e0ab42678603188223dc6168403002630bc39f88090682217a035c017002a309c03588e080db005c613806b91be005c61382a300470ab446083a701ca016401140698b6e2e3202ec8cd0b6e18f42d0859d08ca3092021c3a710be173431e80cb007e2cac2df8a430cee06845268d25062d006602180b0802b00541518018806700243724019803200cc514404181a22e4406982951bce3c3a019c04100320054471803314222524004805d12ce09f402f8ae5140a03446468b9080bf259c0d78a1102a2110418e80e500be23342db863d10be125474f8465018a1b7433b869d149616745a989e5048a39d413c82170c2a088202fc9c30096252413e89a913c622440048441144606542d58829168e30045bf89290ece1da406680c90496096412881530de61c8c3838a1b167a3cdc0c1800080bb005402081af0032238c0198a1102a22524449801700121104575805d15ca281403d830f00be217c3d1837104960a143c0832480bf281406881510012288c5d682a480bb005c00c8aeb002a01040d7803314220544004844101ca270c02e88cd018a125202ec04b11c6252451181950b560174129872a80bb3604192404180320054156890680670ab45148031920e25241bb83a71b96217c10f89c2803300541518031002a006422b8033118a010c46c88df004706bc1d38dcb10be008a019c019006200540198041128a010c506404180120104038893e8083115c0d78017001211040728043003a21fc12386a1008223342db863d10be349424a83970dae1b64332851b149a2aec04b84a31cd50106350887f01a2115c004845f0702282c2e582a50ec61da452787230f5e))) (q (q (ReplayFast.packedGroup 6 0x7e001801e856f000c43a429f80063aba14dc00315c50a660018abc851b000c19f428980060d12141c003078d0a0600183c884d7000c1a1426580060ef2131c003157509860018a6a84bf000c526425b8006098a12cc003147d095e0018b3684a3000c4f040838006020a11dc23b0351076e0c981db0af905be72d892e82ab13ec64a8528828b11dc235400d88f2003209cc807104600240608814801b16f4237400b84fa0b7c52d400382720034005800302de055207fc58301fd042608481448117160c045424f977e0512043c583010d017602e814480d301a40a240c981920512121c58307a5027e04f814484832e240a242399b22051211acb8d028906960d28144835b160c0d642338b063a22118cb03028908be5978144845b349c0a2422b8b0636e2114cc090289089e6f88144843f35040a2421d998e051210bcdc3028908566d58144842734940a2420d90be0512105c8cd0289081e5208144840b33cc0a2420397c20512100cb49028907fe55581448347068c0a241a7834e05120fec37b028907c631f814483df190c0a241e98c7205120efc557028907762ca814483b716cc0a241d38b7605120e6c5830ba5070e2da8144838316e40a241bf8b06191a0dec5a3028906de2d08144836716740a241b18b3e05120d5c59b0289068631e8144833b16640a2419b8b2605120ccc5550289064e2a78144831f160c1c041818b06192a0bdc58306fd05de2d8814482e716dc0a2416f801a002c001881500122194155888e829f00240a7416d8c0219720adc3e7084d0556403800d1969054e0258c02829f2c74403413981820034001800b100d02be0578138828f1304563414591ba051c0a2414d8d1212ec3554147855628820a2c145017622da0a2c97d001203044f8413b8fe2299c5a54093829e011c2968093039504e62578b8a805b00b41f6836e82670dcc04640f39bfe20b2056c0f3015a04ca096c36306b63812071c67b0ab2038a094c3cd002623dc201833f06861152093c6910ebd023e2a28195011d042631e8e3281f311941be40f7805e2602065c5ab0dc5023e39d876b052500be4bf802f12de172c340802f12de12344ba848112ee10ac24789790926228c4bf85cb10ca0a8c49780d1011e25ec065897d01f213dc4c282ad11da065477a80f713062e7c3dc87bd1192296441a80b70526171c3368be481f310ac58d87c7149e2e7c56189828197023c4bd802f12de12344ba848112ee10ac247897912fe172c2a7857d1d7e0e544c180cb173e26143dc84f70d0a31d2047c02f12de12044bb8493114625fc151892f01a212344ba842b091e25e44b8896b011e1ee43e18a590f8a297c37c8c07146e03b427b84f9130a0ab447680cd06e2217c4be40cd832a0a94422829304722f62047c42b173e2f6c4c184b7184500be700897f005e25ec2e083831c3e382c084402f854600bc4bb81271c0500be768838312fe00bc4ba80f9130a25fc15688ed08ae3b44451892f011e25e470f88c9016e206c0668b65096e13046118982819b05c41a6804b0b5a25c44b587b90f861efc0668a910df21e744be8b5d186e05241c9838f0b6e155c2928371133e166c17c8ed681f33b44451897f055a23b402585ad011e25e44978e1f12e225ac0188975069a232405b881b02e203dc5b287bf019a1e744be838f0b6e0dc46f840f7896e13043878982819b06542a287b90f861efc52f86f90e9a294c4228c3701da07245f38c46811f3b444bf83a7114603e44ba80f712f60d34290886312e204a44bb847d0546354415688cd125e36ec2d288ed12fa10a40ca804b0a8a11246a78e130f721efc06686f90e9a297c3ce8a5316ba07241c9856b011e378c1ea8408825303e44ba80f712f60a8c09340f9854625fc24483a7125e34fc4bb82ad01f103de4bf80f7110a25d207bc2ad088225fc4e68977074e0e0c4768ed10546228c497898b01ed049e76888a3125e0d3421580d11a9e012c15688ec82370d1c699410f89ee10ac6038dc70f8d042640d855311fd04163ba82d881f323b44518dcb119a25bc07bc86112f903c634385f30d55033e5278a671819031620f8664816321844f540978bf21f4204ac9e10e51022e1678e4b1d1901f60f782c880f7005c4fc8009117d01d623c837c80df11e46d7406d877e0f2c313405f85be341202cc69f0969015e0908bcc80870ff47328636808323547948bed0d6d00fe3c2879b072100ce3048f2c80330b7c13e83290f02296445640118022006446040319bb600be23c88cd0439006615688e10023002400882ad018223e200ac0c113e5004675a8009802e002400a801912d20b4c5188a3500210066004801711ca005c0048019146a28ac5d886b91d321ada00cc009002e005451882d70031009e16988c68013009c0198017001228d400a89971572237a013c033002e002451a802f0d723a042208105061e009c01884e5079612942548a8d059a05f40f88ab90066237a018c6b70d723a046e58b61098e1aa430580e8804f005c0048a35005e041401986b70d723a040188441063a0394013803f09ca125425184a50d021b5c54685750c9a16442e8403f801201b40174027861a0c3c35b86b91d02115c01f816b09ca0f2c25184a919da0b34037817d149a07c455c82150426108c013403f811602c404b40338012) (ReplayFast.packedGroup 6 0x4b6130821306fd033616a8a44807f3b34011891b055625d400b82ad11f227bc457803f019a26d4025840b0e8a1d2c3f887231daa27dc51a88f9115e2d4409640cd93e60aac4ba82ad11f227bc457803f0b52008c48d8253030e263457285cb13d60a8c340893b05de2cfc06881510e862dd452c87c514be034c066403f93e60aac4ba801713f20ab447c8023123605cc10582a3046a24ec1b8815d044a2b9401f89eb05da0b7416f82e30d422562176c2850f020e444fb834f0e1e133c46a422593e6082c1558975002e27e41568173046a057447c89ef0046246c06480f913ee0984341899880830df40d5403f8342070417680a30d3e1a74419402393ea008c2f8897312b227cc1558975002e27e454d82ad13ee23e434582d3054624ec13e82df008208b40b9820b0342083415789ef0cba0dc40ae8397115e101c4da87c10b5a012c01f4041855a23e41d982ab12ea2d1c52c8781002e27e43e080b10d022a7c4f7867f0b9605cc4da817b0e7a218421489eb00770ca4235402393ea008c4fc80170075008e4fa802300770aac4ba402393e625cc4ac803b12760b7c13e802313ea2a6c4fb82d30d160ab447c86ad105e20ec52c8789168e0c9c0b981a10449008e01189f70c3e182c02088328047008c30889f28047008c4f943b5837e1b5a011c023034724ec01dc2a313e9008e0d1897312b20ec447c827d13de27d41558975002e0b7c4fc869f00760cac13086d7168e18ac011403b93ea0aac4ba82df05a61a2c01d815107670abc45743b1855a27d21c7c1fd17a9010634c804082cf096c331415f82be059c04143618d3e0b2c25786da869f184c782412d93e61adc35c8e7f0c0604b210ec1950096054c06589a3030a093412a81ac81630bbc18480b0834f065413e8153154e0a3a058c0b11369068e30b8605106505e6300860f10650576177830906f904c61c786b8825b0d7c41940d982620d3c06c820103fa11c40d3812c826307041a7833d043a07f40988201043e0e941ae81a3002601345ea815d02f100a619e81c106a207f4090813106da0e945e980288243059c0af8120828b10d41ad8360814310cc0fe8145038202820b6c19f1651055e0f4816c8207059c13b8332811302240ab40cd820603320cbc103032d05d60818174875b040c5234045820601121d5c10311a50e8e0818bd886f7040c4a9436f820636c2178c10305e1055e0818156867f040c67242b7820632f215ac1030f6109ee08187ac80e7040c039426d82061e9a108c1030ded079e0818c1a835b040c592419f8d3219dc0d682ab1bf2067c4ea41ad946a005c07b419f8afe0fa435e4179865a0dea031c06301ed045e25584ac821b12c4259867c80c702ec0f580b7017e00244118063117a079c60c406380c602ec00480bf016e208c0cf88a1002e09b408682a31175043644d868b05a617c445f889f056a043408b876314ce1ab208bc89f04fa0b7c5a381df17d205fa031c0bb00120cfc5598063001202ec45d4063867e02fc05b80bb0012208c00b88bf0546018c45e869503ce1ae2031c009033e228444f82df1136005c45f810d0442045c031410d8d160b4c13e82df039e05e40be82b680c7067c450868b113e09f444d8211021a018c02d8eab035a05fc53b867b03be156445a873d002610ac02c8515116106b60d681a304f6084c041433f8176002405f80b71046067c4508017117e086c1118b57039e05e40be81171d561aec45e82d30d1609b444d88bb0546227c16f827d056f0aec3b88765168e22e40b9824e84db002415688ba83d72274004890e8207040c4ef4169867e059c168413183fa0d441ce412d89060cdc041804d067e0e92081c103138e0aac15783a28207030446840a1867a0bdc1b381fd043a04b41ce400f8d3e10d41ad8377056e028425a800f017a0304098810302d2020c0f5826c81430ddc050836e87531a5c40f43a786421af21d1c971001222aa064c2ad0d2a03240b982a306fa089a1cfc3290dad0486041825903e21992064c0690191047e090811e82a716ac0a9439185ae343201ec41500790e3e1858bf08717148424c43898a4213a21c3c52109c50e16290849487031484212416b8a4205aa1bfc5210a350b4629f82d086f714e416843798a7a0b421bbc53b05a10dbe29b82d086db1504168416782ce0b420aec15d05a1057e0af82d086cf1424168436389920b421afc4c705a10d6e26282d086b314cc168435588ea0b421a8c47b05a10d3e24882d0869714d416843498a620b421a2c41905a10d0e21082d0867f1074168433d88360b4219cc52f05a10cde28882d0866b144c168432d8a1a0b42195c50b05a10ca628782d08647135c168432189aa0b4218fc41305a10c6626982d082c7058c168431389b20b42186c48b05a10c2e26882d0861311f416842fd89120b420b2c16505a10bde24382d085e707f40d842ef891e0b4203ac21500ea1a0204fc2f5013d08d611a822685db105411c42d185a2283a175c7450fe23b52174c55305110b960bb8193049d0b8e0d086d885a30b4439689ed00120aac4bc42e183be2a0c16342db835e0042168cecf116509860d086d681471b6436b865f0146050c12f823d04c20c5a167c25105950b1e00781e5033e3c2a15fc1f507810256219867c8007000c04a412d800604b206bc00301ad)) (q (ReplayFast.packedGroup 6 0x1c45014091885603444d78b9080e32594517801713020aa445d80d115f1019e05f88e080c3009450c85ad1382289c03a81bb0b4a06540c5806111c2019c51780bb012201c411e82f280e3280c35381f51432005c4c088bb01a2027c038896505ea0b5458780f30ed205941d883b30f5e2ecc4fa4071859e0b3413b841f02c2199c08c806d0bd601c204fc017130203d404f896501f6096408080a7053607c40f68ea8814f03ec12c8333058631f40ef817e813f1a1413e82f505aa2c3c41582bc812319dc05d82f3036222ec501837101a2030418b4067987e28b2030c025143216b44e08a2700ea16940ca88e100c228b41d48e8e80c328bc50c818b050e17e403382dd05ea25943428017130212dc03086ab105e2a4404882cb0cee06cc179862b0d8a280a048c10b01f60f12033ca190bf212dc033809f12c9019e34284b7002e260414382a9117601843558091105e280c54881fd01d61b1a030c3b106c60c8c0148067181e17a40f481ed00c1027e50c801713020b5401b882f14b22c3c04f83b10052280c05d80d11175027e52c8b0f018e2a4416a868501e62ee404f8a0309de19ec1184067867a0d8c191865d00a707a460740378d0a17e43584025944e08540ca819300ea06ec2d2818b035e093c01283bb12ca28bc00b89810b4a07d4076803713ea064c2ae857d068e0aa447f88bb07061fd426e40378326051401b83690af900de1ad86a5077e02541be80c1036e019c0f886510c9e057c1b68379061a0cb402982ec804b093c03a8a2f04821a1410a849b032a064c4d281bb037206d42d2818d006e09f417a8285105e20ec52c876d0eb62c3c53881eb05aa0af407a80a705ca083c2f8817504d21bac1a38024850b01d4517824f048208540ca81930b4a062c1f983bb14b22c3c342801713020b5414243f380ea28bc17a827d049e09043428215032a064c00b8981037206d42d2818b0ea629c40f582d5050a2c3c3b1876f057a03d417283f3041d0b9600b898105ca059447043f38be203b2172c05511c20d8c08c428583260b945018367036607c40af857b0be2193c14286b085cb034425c424f80ea28bc1208685032a16940c980ed0afa17c41a38d3308e509062d28a2d1586289a10ac1950b4a289c75080ec80eb06540c5821500ea09020ffc009097101d60ca8215031616940c981b1049e0b940ff8075009212141dcc0091171093e12783b7855600ba1a0c01311ee100c1a043178e3227d2127c18b042a0654120c2e5144d08560ca85a503160854513824f047b077c63e4215835e0a1c0c581950b4a0fb42d683f3014608f410a802e847b0c744d34215842a0abc1db40a3849e08340d080a315ca2b9c33b82410db21b5c1cb8213025a0ee4332832f04b608f40368f25062d0fce4df83f304190fb650c83ed055625ea1f9c05d06f908560d7821507863a0a1f6ca190bc627bc00482af11690fa600488b48147093c33b80a2877729c40f5438983be0a22110c383077612340f2c8b1001227aa094c0c30172114c09481e5107e0e241f783f104410046008889a87cf0b4c26643df9bb6251200cc15100310f76060838887b709f417a8b1487b3130435543d785f60adc1bd8de8872b16b41a68a4f0fe22da41ca43c9809616b41a68d3907261e6452787f116d20f221cac3c90889081e52c8a5f0b1a162c3158cbf1471076e103839503b50f3613781ea85d70bac205435584a600d2185c7810f0629645338f18846f1904332823d0db105362608a4f0fe2299c615814d0615025e34284c1030e025a021c35514f500e62a280391892161c11b8c390c6e010c40884f505690f1e31d83cd1a25028e10981a10cbe0964051407d8d4601f21bfc13d06fd000600083c6828b0bdc0a243d381e21aac2fb827a87a3064c2be857f02ee18921e7c6d7079b1b640a1837e879319bc2178951032d0f1e15b833e878b096419943b182ca0c641d843c382e601d411a41eb924e0aac1e180e503d61c8448d40b1886602c21e1cefb11390906177824087830a6c47043bd89de0b42141c01716f10a066d0845c84cb15142d38c4482530a041418265071204a21ddcaad14de27021dcc4a306fd00ee1aa8433007509ae21b826a876f22e400489f280c30a9c030837d067a1974332832f0e5101860db806103510ece1bc8377067a125a1d8c2f7067a0db21d5c12106f10e8e19e865c81db064c2bd40eb8c5606da044c0eb011203b21c8c1871daa2dbc0a9434f8dce0eac0c1827f031a1c22185c0f10ada1aac334856b17ce0d4c1d642ed814a020a0c4c18918650b9e1578ae100f5068e2fc86b282f30b7c13e8bae81a70c2c35a40b186520c24235404993e6008e01181a2807f15e41f0865c804700fc02489eb004627d42e083090d01008e02489eb13ea2b944da80b113ee0bb44ba81790046246c15682af11f222bc12981950722295c06540b182da00fa024c04902f20bb44ba803f0046246c4c680d113ea00442e086810162094c0ca815102da27dc16b839117521e0452c87c505260a5406982e707450bb615589f4850b12dc1bc4225865609820bcc049076200fc0bb8179158627da0bcc8f901ca00fc011891b13ea0aac0ff82a312ea24ec03d820703420dc40ae83910f0208940bc869f1d3e0b8c4f582dd0509089601f819302ee15ea01fc03f13e9) (ReplayFast.packedGroup 6 0x124c2e58ddb013a080c33286670be2013c30780750c1a006c0268091054600640118071001222f409a84c106163712027c62b0926376c155802f001e013415182ab00322984005404d80ee01e4026804f002100ee037803a80bf22a400489b4807702b401d82af00160ab4155802f05460044129809b0046006400480b10cfe05741848227116216ac0ca837304e2018c03081c50e862964103805f0d42091a030c009047e018433b869f0afa15ec1f58e9c80c308fc0c2842b06e606542d580091096229412982d7040e1ee40308e9d0c1e29cc2c040618b560dcc0ca82070f021afc24d832b1c9e359c0308325024635a44b040b1855600bc0118009055a0abc008800b153e003c0c381f881370aac017801104a60f0c17e8031153e018c0c382eb0bf2012c6fa403b81360abc15682ab005e241c45e800900920f0c17e817b0546318401d409b855e0aac01786950136002409840ad855e002c15682ab005e23cc4548253001201241e182fd05462a7c49a89bb032a061c5d383550be2270c34a80d280df0bbc573406393fa152445a402787961a741e34021802a240a00dc01301c5002e155800b0092018c464800b0092018c005804900120abc44c4019925e24ec004889e801f07d44f7400d801213040d7828705be0b4c0a3868b14ba20ec6ab820d041606840b9878911520e5c778866480170aac70081eb0036036c05680b1001e0abc0058433001a008415180c100b2376c00c40218cf2030c0f1826a801b0abc16d8afe8017006c33e8021015a0abc05880c1055a0a8c008800b0062009a005c0b9055e030c09c82ad00223aac15180c10d422594058800f003200340bd8b5507e22bfc092815107be092c0054021855e006c06d80ad001e008407083eb023e01bc076867d0d4203a2076c00f015a006c06d82af01c2047c01083eb00de19e414f81e301d30a8c060801881c3038434e8eab01c7100c47b813881c319f407484330bca0f3a010c01b01b60fbc01040db8d3e2a0a010c0ad07ba003a00dc2af0cf619dc0588441001e02e4060829f0aa6156415182ad0022038400d8031004200341198aff02520dc40bd815112ca0f7c16f83e7032a081c1d7401b8cee0a7c07082af055a0044151817d0ab2030405c80b1001e006c013cddb004d006e00c80db059a0c3c00d83b481c32a6c38784cb03c1016601380108077252401d88bc804f233c1218898804311e433d800d02f6038c28a80211516016200cc8e312ca009c45c8019118902c6151800f0162038406088c5017a22640a881e912ca03b446b803111bd03b6169817881c3038405e8e2881c3030c05c814e81630a2c056c4411536253c387817f09b5029e004889880c316ac053403b940a21844e1400f80c207ec02482fd001e00ec4b286a103c60a7a007c32b001d00ee0fd804901820bf44c780ed00760ab415781fb00920bf406082a3118a0044340827d05be02b40588ae711bd02c643088ce815b22e42e08ddb116a04cc454403b80c207ec02480c101c20a8c056817b0076235a056c2fd0d02235c058832908660e6416880ad08d9038603081fb00920bf434080c1055e0a8c46b80b103ba0ca421986dd08da04fc05c80e083d31a840f441fb83f60aac00488c90556018a108c34d00961d143a58a4f0fe20e545b48723161215b468a84c3176e0eb20fdc2af0556018c44c41f995ce082c45482650fde296452f805f171e21144b288b10c561a841cf41f587d225ea030c2af00c203b615581f512ea0aac07641f5855638020f5c01705cd06fe0df857a81ff03fc5134129825207aa0f6c1f507a1059e0b381ea83d30b840f541e3858e07aa036c1f500d900ce01981ea83c32c9c0f541bf95e607aa0ddcde103d506e614c81ea836f096c0f5405b80b607aa0dac1e103d506360fa862482ff182c0f5417583ea189a032c1f500c9054e0fa8278828b18740f5412f843607aa092c22303d5048630281ea823f185c0f5410b944e27cc07fc2ab12fe002422c40f1949e39a2023c0471999015e0ca804b02a6087406589a3030a0a9412a824d0dce015c10840bb849206fa00ac8df054e25fc05d88b90012005201cc373085613041a685a7088a1ee43df87bd0f8a297c3ce8a53106a0b0458c838d16da03c41ea803881eb078c0f540f3843207aa076c063119103ae16a868b04fa06545a387630ece1dbc53386f305761ac40fd81f9038901ce039825c81b70b2c16480ff156e0dfc36f40a786e6359c6d68d72813722e4053809a818f0cf40e08120814f0c840538c17103d029e1af80a6816b05dc01fc60f007d029e1908e9c813f070c5a740918496094c33380758c2207aa038c2dd05be0d844b240679522296427d82fb1a46049408f812e804b08b40f54005800a0aac012800500ea00bc072806180f6005c5704025800a01d4012802f002e0abc45f4025855600160128a19144e01d45178017130201840f5826f0b5a27042d2819503160a1c0d7877700ce02d445d8005140607f421d81b703e201c4199831b01b638e2038c01707822602002c005145e259434882f504fa005c4c0826f050e03945c88765108601c40db862b0d9a13bc27b833d02420b44199837905ee2fbc6de8051074101c61b88091017227d2033c075032a16940dd8025143216b44e080610eee062c033838905e6)))) (q (q (q (ReplayFast.packedGroup 6 0x24141e480c6831b00bc1c3413b80ae048c09d813307c619940cd8159003204e42518339035206341c3419b8cee047c084818f868206aa099c12304b208ec0a081df02b2055c0d5811f021204cc1a0837d082a0fbc32e413b8246062c02b800d0b4a05dc0c783e3079a09640a08159020e027412584b7145a286448285f9030e04ec3a281c4831f00340c78197823e06460848c0e831f066c0e081770b4a048c03f8057001a056400c81310272128c0d480130bde04840c6818f013b0274516418f8092003425b8a2d143227044b2868b1a990636228816b83be19f202bc05707520034607861302d61af2062c1c1018906160048070830325fc031898282ff016c00f417983820e8a0b1c04b1a322d72059c0b30cf904b60cc8151003206f405c837c8177006405d815a8123058c0484119825a056200fc119003d058e0b1801e82e70c8c00f405b80b6007a089c113003d045608a801e82c3058400f416d89be007a0b5c4e1003d0406080801e8223044400f40fd81fa007a07dc0fb003d059e35f831a82cb1afc0c0415d8d7e147a00cc6d70031056e36d801882b31b6400c41578dba00620a9c335003105460f78018829f0c3c00c4147862200620a0c307003104e61828018826b145400c41338a320062098c303003104b63208018825318ec00c41238342006208fc69f0031042634e8018820f1a8400c408998ee0222082c0090e6103e62d5821c81430be477e4029814200a2054c00d0151027e0c9809e81db05dc0ab40e980161dda071c35f187903860068ea281bb170c06e40db801a3a8206cc00d1bed035e04c815a81a7270400689be819b2234006888881930cac00c40c79176003445c40c3934a00344d040c187d60632059c0b3059502fe00589f481730ca400c40b789821a2c16a855d138202d604d8d4c80df0064513806f1d4502c6513807700320d0c0b38667039a0682056c37b038902a6260801f145a0ea47478c3e814f056400f40a386a20d9c168409d85aa259204dce83001a27042d68a1881230de4045c363003d014619e80c703fa0d4406c83a506da01441c78b96810f133c00f407b8762007a038c02f0091013e027898280df1a7c1124069801a199c33181cd03e1018e03180578d32015a031c3a9001a37dc1d38c0e80c30c4c00f405f802e2602010c0211209017605f801e80b302dc00f4021801a008202bcdfd003d0136112801880771bec41740398632007a018c165003d006600c8a2a805f030400f402d85ae068a013c77904f5008e0258bb700ad007e470800d11bd006e08282b68033003451740118fe2293c5b48bb7032d003e1b6837906ce125a006c00d055600bc00b88e5055600bc006800f018201ea007c00d05620a0c017400d855e006402482ab005e00ec0088019009e006c26080090016003400f86b30bf2003a00fc2ab005e004400c804f00360ab4004889b003e002c00688350fe63b54007c899001e1704054401b85ae002a006c5f1055a0aac01780091136008c0088019009e00ec260801f001a017c0138dcf0d66094c007883b0c1e18043c4801b064e1a7c28a8bce804f17c403a8dcf001d008e00c88af114a007c155802f00760044027800d00be0e140f28a9f0072003a00fc2ad003e1a84130810902e6003410680f90d01007e0d082ab005e00ec0088019009e00344b2820b070a01a402e8e9f055a083407c819d0016344c02680b50035006615180c100620034155802f15fe0b6c02c83c280230a8c35f801100620034155802f055a032454e805880230aac017802300123caa006c0191bb60abc155800d005e1054008869500762b94013801b004637f40534019855e003420a841f055600bc123862104be007a008c2ab005e00ec6ed82af009e172c156800b00460a8c0088681009a130400c8a5d03b5007e5fb86d90db6006c32085170105003615782ad055600bc01d8ddb003e013c005800d03222594008802d0f06299c0a38048809b004400785f9019a20ec3c4802d996e0b7c1518018801b002c00685cb1bb60aac01786a104be035c5fb82e30db21b6c3158141027a145c026801b005a199c2f8860f001e0ab4045801914c20042016c00d0d420aac2e58237005a002a026c6a1001a097c17180d70db614640c785cb046e002c6ed82ab0566124c0a98a9f074a041c1ce401f801600342e58695046e020c340849305562cd46ed801f0cce00b61568152803f1a5410982ab005e17c43068613001e006c28b86db062a00646cc82ad002100362e58ddb00760aac0178ae709261204013804d003e003434a80610c26006c031820304560e8401680a51bfa05aa031c2ab005e00ec5738481004e124c00680610c26006c2e586951bb6007c02682750ca21b5c2558063046a363c0ce82a30145018e11583a1010e363a030ca9b001b0034005404f917a00244fb400d9bb62b9c24982ab003e003c240803b005e0ab401182a30012006445e889b0bf200341298187048e2e9c350823900da04b200fc04d00762b9c2408027092601dc2e58ddb055600bc0278239003e199c1158011036e0e841ae801b00460a8c004801900e205b445e813509820c2c65b404f8c1a17c40268ae7055600bc24082210926172c6ed803b0046076c004842b045622f409a83a109823792026cae7055600bc240803b004e) (ReplayFast.packedGroup 6 0x2964147829305f230dc29381ad03aa1c3202dc015002e036407b404580ae023a020cbb3140500e60748964805b047c09a815a802b00b40058473005a002c5138015053a013c0818045079a039c01c83ed00820ccc05381610106002c63e8113036a03ca020c0a500b60b74020896504fa1a2c1e6800b111a31f407880f302e203840be811f0222048c08b8018822306545a3873d0ec61d9c05d8b690f560cea078c3cd024a016c089813a81770d340784045805a00541f6809b0b52011205bc19902a206ca02ac4a30175011609183cd018900b600a80b101ce0054016800d07da00e40818473024601144b2868b0d4e003404e85f9030e02a405b86b10382031441d824b04b209dc133875b041e0504021805502ae105409e82570cba0fbc00f40e7802a02f604780570161023e516800d14510116083813e805b02f40478ef3002a0fb400680c7145a17e40818ed50fde1fe43a68a590b52061c06680c3053a013c0ca8ba7008e2bb40c4824b005a259407386e70089040e00a80d9854e0082022c27d05e2011205ec01501630c741db8a26805b041c09881190666056c09b8110802b00b400a8ef3020500b6016808f946a021e35c86b7010e05b406c810a805b00b40c280f6805b00b457f80bd0059013e4a3800d128900b601682a1018d00b607b80b1120a0fb40248039009e251c260816504a6061c2fc802d05ae2d1441d87890eb6371410482dd039e023c4b2404f9de6013a035c06b140500e608a814f054e00e2084c10902a20562047c107059101be0838120807300bc0a78039053a396a01cc06f029e00c41f68049016224145168ef3117605a40a98a0301a210ac513816b12ca027413e868b003a023c16e812300720cca0b5c107026203d4165416987da28b42fc8187111a26940a789c10136012c1a68391042215cc0e587f704961e7c1998a2707260b740988123080e259404e80fb003a02e450140b1801a042a037c02f029e01bc005829d128d01be0b2814f0062002c0248a2d0082259413e868b00de02e40a98a27079a0ccc05283430162000c1bc4153817200c41a8816905a20ddc052831f011606440ad406f920a053c01883ed14060344215808f02a6289c03783cd016204ea0a9c03102d60b7419981b902a6056c08f8109181e05cc18f837882d704145c84041826201020b2c00b0971057e14a8671000a3192094c109025200d20a7cef3029e040e0818070829f3bcc07b83b900e104b6084812c8233041c0a78118818b07040628e750085052e09882c8828f0d440ae413f8262056209dc0a5066504ce052815a824304c40ad4115946a018603086b881f70de4001866281430dec03981c8803730dc5cf81e700360dba039c0a100e503d607d80310789010602080f50372020c0b083328223058404140f5820e051c07a4041820e053c02040f581f60b2a021c123014a066c021409580060afa03cc0b902b501360d5803506f9010e0918158808303d416440098012012201cc15702a6096201ac0b90031004e05c80428007000c01c800d13ea3bcc081400380fa018c0068a2d012a0104001804d0222241450c829d128e065404580e1006a00c4660400380720cf404a80130b86199413b825904c602940a182d106a2000a009c095009a01040068013120a16a450c401385ba0cbc19881150262029409c8095053a013402083ef00c601e4090808b0026016c0dd4079801a12dc03c411585520a7401c800d012a013419e8041063a17c40318003120a028c08a816f134a031c0708a19032a29845d18ed50c6609543f787f914b21d341478295031209fc0d64115801a28b203cc079128d01f603e8039009101f608880410be212dc0068a1913822db41a68f4280830c742f884b700c6003401c804900fa01042d2817703a60454090829d055205bc51689a5111a031c4828a191382061c10883950096071c3cc818b11e20dc4117407d807202541f78063067a01340e08665079a04440148175053a000c099821680830a9c04a83ef053a01f43008193035606cc1a084a7094a05ac020407d85520a9c01c8049012a12dc031800d00fa19942038a2d016b00340ce407d812a0fbc03183cd065e05d42f48159001a018c01c8049054e0f3414e83ef145a05d42f385e9065e025425b81b3008201f434289051432270404e80b48223022c06d404184760102081c00d018e00244c0409587de179404a40a5828204e4041404d8b9e0cf4139403b833601340c7403782ca1992001c037022a0f2c73187290006057c180834302ba0294168403785520a7418e83ef001a022c01b8121181d00de1f784b700c60034045816f181e18045168a1912ca280c04e80c7006e0bd413e803a80f328b44b280eb120901de03c807702ce040a052c2a9001a125c1a48359022a1794394800302960cbc08886650736029208ac3ef012b00340458c0e8083199409d80950946129408a833d06960d0c1a4833304a209140b381a9027e077c2368040822b02542528665022a0e0403c816b0351045618e816f094a128c09d80c5022a062c0068251048a059c09f82a9046225945018297018d045608a8332812b02540d4824500ae1994017838706960cca04ac665080e197c25b8057001a077c00981ab0c02063419e837d012a01241548a2d033b26944468a191382)) (q (ReplayFast.packedGroup 6 0x324045815b06f2029404c810d003d006600280150032056c1bc8151014a0d146074005802a01440024007814e038c03486b6800b3bcc0318015144e00ac050802f011a0204045802100be00140308031001e01dc32d864f066606cc1df82450352001c032402b8056025c4a3800512ca0bd413e80611176017c01789f5002a289c026833d140625b4277808b0755018e0508a27011a02d40404005818a0014015403d80b201ea015c0150142289c19e80630146303a002c05f1176018435283cb077e00bc4fa8947002a00c404580e90202007c16782cd0056026403f80ad06d60d1c1c18379007a0012030c2a700bd01460538060807f00bc0508107026201e4059403980ce033a019c0970062028401980b1021a047c064808b02fe04ca019c09b0072025c050805b0066027c06d828d0682047c21e403d885603442778281156900ee0508123011a00fc19e803d014600ea026c097012a001c028403f809a0284091803f03350136050812300990056008802f13ea0054021c1ff130100560418015144e0284091808d035600fc1be819b0102006409a80b4802b00bc4fa82a7010628b400a80430182280c0498965013a2c42060c097014208a404d81510182016a049c02f0142041c098814b016601fc0494083945a020c062ca27005e028404680728107025c342802f13ea028404d85f10236016a00ac015144d010e04b8123018a00f413b804280cb019404180fd003d037606a8124816f04b404b80b681b702840d88d53035500061748000817f0374000405180a2000205dcdd1000102d606d8000816306fc000409f813e0002056c1ed0001029e0cf8000807f00fc00040a381da0002050c1930001026e1028000812f070c0004095843e0002049c201000102360bb8000807b00f4000408999be0002019c033000102062bd800080f704ac0004075847e0002039c8ff000101b657d8000800b001426e406b99ba0002034cdf90001019e5b1800080c713b4000405b8afa0002029c5c30001011e1b280008073051400040298afe0002013c581000100962a9800080430eec000401b80ea000200bc35d000100560128000800b1574000c02f009200040058005145a004602b8a26800b00040058015002e260414e801109820054342801b0d5e20bc52c89a500b6223477988bb128e009c0028020804f004426080150d0a0fb4357883b105e20e43f4805b00ce20d43de8c2b0df22a4452c8a67002e2e5461b844d0ce60d5c19f802905f20f5c0c181ac80370a7400880151de622ec44689a500b6130400b800107da251c00d85ad0176012c1e4840d0ec61c743a2884102922edc0398cdb0141006e008888d134a3bcc45d894700b613041f6801b000a00843b18a4f1a1e159422640218002005404080388037016c0088015002e00041f6802700421f843f687e314b21be400d402780b6004400a801700020fb442488410df21dac00dca4f16d2006a010c3ed004217dc2f9805b002a004408784c10d0a005c0008155004e293c5338b6918562e7c64283d30ce60ad413683ad0ef21e441a782d906ea0ae40ec8127011a1e92013c015002200043b1871d186e149c43b82f905b23b0401340298e8a1d8c00a80110002024c03980ac8043016c00883ed029a1d8c38e8011002a1a141ec88350f7a016c00b800107da34cc1ab801a8023000401780bf1de600040058011128e005400b829d01ed004600080e91176005400b80f7006200044b282f504fa0114010800301c2004419e8379014601aa008c0450002008407080030052018c00a802f002e03dc018800f080e0042010c9650052005400b80f700020fb41e68047067a0084333880503821dac77f4047802a005c07b803100020f341998029035e0a1c0318011080e198c3338047039a05cc0458052808f00bc00a800f06f2011c0a1815c802322ec4e0804b07da0d3404d81af111a269405a839309861e843cc86f90021011e00a801701ee00041e6837900d20cdc0b34029802a005c07b82a71209008619e86630cce18ac42281c080030114006847307da000404b80a7016200a406980e5088201b41a680cd018600342fc829d00620a9c0278021030e026c02585730422220c3f787f90fee011c12687c50df21e7c1c988f1080e01ec22b8c07092e0ef203dc163133d01b606680c30bf2169c5b687ef0ff20a741538a590df21d340278023004100a600080b1001a00a403d89f48053000419e80b1014e003404b801507da0a74018804f054e008403681c10052280c0688095075613bc60387cf0f8e1be43b587f10112057c1484089863a0be417d8088812b000400680970d4e02540b9808b00a605e2036c3ed030e000419e80b1012e17e4353801514c22e9c315824b0cc60ccc07d800300da050c0a3836c8163003402f8014814f003425c40978002018e00a80170302023c03180b080030004022c0ff00e10006006847300b60054022868507da17e400683d9012e20d44e087bd0fe63b5469b81c1140607f4000804f034a31f2000c01507da016c02285f90d0a0f6441a87f30f7a3bcc063882f10721fa40548c2b10761d3452c81870f9a0d5c06680c31e3a029c2b680930001029e1f685f9002a1a141ec882f1de6031c41c87e91076019c37c81870f9a0d5c1a98835012e033406180050ac2) (ReplayFast.packedGroup 4 0x6600285ab0ec61c743a28022802b00140ca8965013a3bfc17a87630ece069c3b786f307b607dc065400b8006002c00a8a27005e006c1e68018803b000c069401981ba00a200bc17306f1000e1558002802300141e58054800f029c043400380220aac7798a27000a001c45d80d9053a396c0ca802f13ea005c4b2827d0006054c50180d1020a0a4a001c005053a396c00b896500a6036401789f500623bfc3b487af0032000c01e4019867a0db41bc83510081001e7798a2700e228b400388bb002e259404e801d105e296400c401d8d16014c26086b10be200f200cc005053a396c13e805301b2065477f8293051e034416e8a03005a02d401e4017800a014c03a80bf181e1a9408082cb059e04c417f832f083e00da003c059000e289a00ac059004a017414440078036014c0368027000e0a32002c005001a0112002c02f13ea010c14e8004800f011c0134005802a001c01789f500863bcc45d8015000a0a9c01780a10042005c00c8173032e303c0a880b7021200d406f81390351006600a8005007e00c401d802f003202e424b836d01ae02bc00f401981420054002802100620de400c819707ca0f840144017814200540028021007e25941538947145a00bc4fa809702a600cc501809d003a0b740848c0f002e016a010c031023e))) (q (q (ReplayFast.packedGroup 3 0x12406c8001000605ec08580c3019a031c00688610716280c00a8019149e34f46dd4015803603c2007c00500961d9c3b486f30e4603e4077400b80360f340978125000a000c0bd801302520354044802903e619dc09c8078800302f477980d900421a9c00180d3009e031c00582ab002a031c005800301a60334061802f0216012400c8a4f005e000c02c805d0002003c03e806a801f000c018802f00b201740008073001a31f400f80890cb2003c05a401f806200bc001834701aa112400f842901ea0b1405d40219de6007406c831d02de031c06680c300160aac513802f13ea02a400c8a4f00b2017400080391a1d) (ReplayFast.packedGroup 2 0xc4e080d9111a2694000817b10c2280c0098049001600643b786a7017201bc04e812912ca1a2c13e8ee9032a0b7405280eb051e0aec15e80850686024425e800f03ae074408e80aa801702e4037800a800f0034003401180020042003c007011d004651680a700ae1adc35c801100d10036002801d005e)) (q (ReplayFast.packedGroup 1 0x607b829d1de6396c00082ab0021000615580071176289c00280010006270406c8861140602e40188129001600b41998157181e195c00b400b800a) (ReplayFast.packedGroup 0 0x1de600040178009018d))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1090,(R Z4143 u56 56),Z1090,Z1090⟩,(R u101 (R u71 Z1997 71) 101),Z2780⟩,⟨⟨(R u71 Z332 71),Z3927,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1251 57),Z2257,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z635,Z3994,Z635,Z635⟩,Z1582,Z2404,Z3375⟩,⟨⟨Z865,(R Z4076 u60 60),Z865,Z865⟩,Z1817,(R (R Z2593 u82 82) u122 122),Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4159 u60 60),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,Z2057,Z2801⟩,⟨⟨(R u71 Z369 71),Z3944,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 (R u90 Z1423 90) 92),Z2299,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z713 7),Z4011,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1614,Z2435,Z3436⟩,⟨⟨Z950,(R Z4095 u56 56),Z950,Z950⟩,Z1867,(R Z2645 u123 123),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2117,Z2841⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z3960 u14 14),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1473,Z2341,Z3225⟩,⟨⟨(R u71 Z749 71),Z4044,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2487 u128 128),Z3506⟩,⟨⟨Z989,(R Z4111 u60 60),Z989,Z989⟩,(R u101 Z1892 101),Z2684,Z3713⟩⟩,⟨⟨⟨Z292,Z3908,Z292,Z292⟩,Z1210,(R (R Z2195 u44 44) u59 59),Z2908⟩,⟨⟨Z540,(R (R Z3977 u14 14) u60 60),Z540,Z540⟩,Z1555,Z2375,Z3318⟩,⟨⟨Z798,Z4060,Z798,Z798⟩,Z1752,Z2544,Z3572⟩,⟨⟨Z1050,(R Z4127 u60 60),Z1050,Z1050⟩,(R u101 Z1932 101),(R u37 Z2719 37),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,Z4147,Z1098,Z1098⟩,Z2022,Z2786⟩,⟨⟨(R u7 Z339 7),(R Z3931 u56 56),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1353,Z2261,(R u57 Z3111 57)⟩,⟨⟨(R u74 Z679 74),Z3998,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1590,Z2409,Z3385⟩,⟨⟨Z880,Z4080,Z880,Z880⟩,Z1830,(R Z2616 u59 59),Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z4163 u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2064,Z2805⟩,⟨⟨(R u1 Z401 1),Z3948,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u92 (R u90 Z1432 90) 92),(R u101 Z2311 101),Z3178⟩,⟨⟨(R u7 Z722 7),Z4015,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3445⟩,⟨⟨Z964,Z4099,Z964,Z964⟩,(R u37 Z1873 37),Z2651,Z3666⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,(R u71 Z1175 71),(R (R (R Z2141 u10 10) u44 44) u58 58),Z2856⟩,⟨⟨Z496,(R Z3965 u14 14),Z496,Z496⟩,(R (R Z1495 u89 89) u94 94),Z2359,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z765,Z4048,Z765,Z765⟩,Z1723,(R u57 Z2497 57),Z3512⟩,⟨⟨(R Z995 u28 28),Z4115,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1899 101),Z2689,Z3719⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3913,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1220,Z2214,(R u57 Z2923 57)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z3982,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1559,Z2379,Z3324⟩,⟨⟨Z805,Z4064,Z805,Z805⟩,Z1758,Z2560,Z3578⟩,⟨⟨Z1058,Z4131,Z1058,Z1058⟩,(R u101 Z1936 101),(R u101 Z2734 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z4151,Z1105,Z1105⟩,(R Z2035 u56 56),Z2792⟩,⟨⟨(R u7 Z343 7),Z3935,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1364 u28 28) u59 59),Z2267,(R u57 Z3118 57)⟩,⟨⟨Z687,Z4003,Z687,Z687⟩,Z1595,Z2415,Z3401⟩,⟨⟨Z922,Z4087,Z922,Z922⟩,(R Z1843 u44 44),Z2621,Z3644⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u7 Z1143 7),Z4167,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2076 57),Z2821⟩,⟨⟨(R u65 Z424 65),Z3952,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1439 92),(R u101 Z2320 101),(R Z3183 u58 58)⟩,⟨⟨(R u71 Z733 71),Z4036,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u92 Z1638 92),Z2472,Z3469⟩,⟨⟨Z971,Z4103,Z971,Z971⟩,(R u37 Z1879 37),Z2674,Z3675⟩⟩,⟨⟨⟨Z188,(R Z3898 u14 14),Z188,Z188⟩,Z1187,(R u74 Z2150 74),Z2889⟩,⟨⟨Z503,(R Z3969 u14 14),Z503,Z503⟩,Z1502,Z2367,Z3252⟩,⟨⟨Z777,Z4052,Z777,Z777⟩,Z1728,(R u121 Z2519 121),Z3524⟩,⟨⟨Z1025,Z4119,Z1025,Z1025⟩,(R u37 Z1906 37),Z2696,Z3733⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3919,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1224,(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z3986,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1564,Z2383,Z3333⟩,⟨⟨Z811,Z4068,Z811,Z811⟩,Z1765,(R Z2566 u58 58),Z3593⟩,⟨⟨(R Z1072 u69 69),Z4135,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1940 101),Z2753,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4155 u60 60),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,Z2052,Z2796⟩,⟨⟨(R u71 Z364 71),(R Z3939 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1372 92),Z2275,(R u121 Z3137 121)⟩,⟨⟨(R Z702 u94 94),Z4007,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1604,Z2427,Z3430⟩,⟨⟨Z935,Z4091,Z935,Z935⟩,Z1850,Z2636,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1149 7),(R u121 Z2102 121),Z2833⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z3956 u56 56),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1449,Z2330,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z742 71),Z4040,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2483,Z3485⟩,⟨⟨Z977,Z4107,Z977,Z977⟩,(R u37 (R Z1888 u5 5) 37),Z2679,Z3707⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3902,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1199,Z2188,Z2897⟩,⟨⟨Z529,(R Z3973 u14 14),Z529,Z529⟩,(R (R Z1521 u14 14) u26 26),Z2371,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z787,Z4056,Z787,Z787⟩,Z1735,(R u121 Z2532 121),Z3531⟩,⟨⟨Z1034,Z4123,Z1034,Z1034⟩,(R u37 Z1911 37),(R u37 Z2706 37),Z3753⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3923,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1229,Z2252,(R u121 Z2940 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z3990,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1571,Z2389,Z3339⟩,⟨⟨(R u65 Z849 65),Z4072,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1791,(R Z2588 u122 122),Z3604⟩,⟨⟨Z1080,Z4139,Z1080,Z1080⟩,(R u37 (R u7 Z1971 7) 37),Z2771,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3791,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,(R Z4144 u60 60),Z1091,Z1091⟩,(R u101 (R u71 Z1999 71) 101),Z2781⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3928,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1253 57),Z2258,Z3105⟩,⟨⟨(R Z646 u69 69),(R Z3995 u56 56),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1583,Z2406,Z3380⟩,⟨⟨Z868,Z4077,Z868,Z868⟩,Z1818,Z2594,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z4160,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2058,Z2802⟩,⟨⟨(R u71 Z370 71),Z3945,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 (R u90 Z1424 90) 92),(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z714 7),Z4012,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1620,Z2437,Z3437⟩,⟨⟨Z956,(R Z4096 u56 56),Z956,Z956⟩,Z1868,(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u71 Z1171 71),Z2122,Z2843⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z3961 u14 14),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1487,Z2346,Z3231⟩,⟨⟨(R u71 Z751 71),Z4045,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2488,Z3508⟩,⟨⟨(R Z991 u28 28),Z4112,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1895 101),Z2685,Z3715⟩⟩,⟨⟨⟨Z293,Z3909,Z293,Z293⟩,Z1212,Z2197,(R Z2909 u128 128)⟩,⟨⟨Z541,(R Z3978 u14 14),Z541,Z541⟩,Z1556,Z2376,Z3319⟩,⟨⟨Z799,(R Z4061 u56 56),Z799,Z799⟩,Z1753,Z2547,Z3574⟩,⟨⟨Z1051,Z4128,Z1051,Z1051⟩,(R u101 Z1933 101),Z2722,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z4148,Z1100,Z1100⟩,Z2026,Z2788⟩,⟨⟨(R u7 Z340 7),(R Z3932 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1355,Z2262,(R u57 Z3112 57)⟩,⟨⟨Z682,Z4000,Z682,Z682⟩,Z1591,Z2411,Z3386⟩,⟨⟨Z917,Z4083,Z917,Z917⟩,Z1831,(R Z2618 u59 59),Z3620⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3866,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1137 7),(R Z4164 u56 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2067 57),Z2806⟩,⟨⟨(R Z410 u10 10),Z3949,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u92 (R u90 Z1433 90) 92),(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4016,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3446⟩,⟨⟨Z966,Z4100,Z966,Z966⟩,(R u37 Z1874 37),Z2657,Z3668⟩⟩,⟨⟨⟨Z161,Z3895,Z161,Z161⟩,Z1182,(R (R Z2142 u10 10) u58 58),Z2858⟩,⟨⟨Z497,(R Z3966 u14 14),Z497,Z497⟩,(R (R Z1496 u89 89) u94 94),Z2361,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z768,Z4049,Z768,Z768⟩,Z1724,(R u57 Z2503 57),Z3514⟩,⟨⟨(R Z996 u28 28),Z4116,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1901 101),Z2690,Z3721⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3914,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1221,(R Z2217 u123 123),(R u57 Z2924 57)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z3983,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1560,Z2380,Z3327⟩,⟨⟨Z807,Z4065,Z807,Z807⟩,Z1760,(R Z2562 u58 58),Z3579⟩,⟨⟨Z1060,Z4132,Z1060,Z1060⟩,(R u101 Z1937 101),(R u101 Z2736 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3822,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1106,Z4152,Z1106,Z1106⟩,Z2048,Z2793⟩,⟨⟨(R u7 Z344 7),Z3936,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1365 u28 28) u59 59),Z2269,(R u57 Z3123 57)⟩,⟨⟨(R u74 Z689 74),Z4004,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1597,Z2418,Z3424⟩,⟨⟨Z924,Z4088,Z924,Z924⟩,(R Z1844 u44 44),Z2624,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1145 7),(R u121 Z2093 121),Z2824⟩,⟨⟨(R u65 Z431 65),Z3953,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 Z1440 92),(R u101 Z2322 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z736 71),Z4037,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1656 u94 94) u128 128),Z2474,Z3477⟩,⟨⟨Z973,Z4104,Z973,Z973⟩,(R u37 Z1880 37),Z2675,Z3689⟩⟩,⟨⟨⟨Z191,Z3899,Z191,Z191⟩,Z1193,(R u74 Z2156 74),Z2891⟩,⟨⟨Z512,(R Z3970 u14 14),Z512,Z512⟩,Z1504,Z2368,Z3253⟩,⟨⟨Z778,Z4053,Z778,Z778⟩,Z1729,(R u121 Z2523 121),Z3527⟩,⟨⟨Z1028,Z4120,Z1028,Z1028⟩,(R u37 Z1907 37),Z2697,Z3739⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3920,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1226,(R Z2222 u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u74 Z573 74),Z3987,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1565,Z2385,Z3335⟩,⟨⟨(R u1 Z814 1),Z4069,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1773,(R Z2567 u58 58),Z3596⟩,⟨⟨(R Z1075 u69 69),(R Z4136 u56 56),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1941 101),Z2758,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4156,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2054,Z2797⟩,⟨⟨(R u71 Z365 71),Z3940,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1393 u89 89) u123 123),Z2276,(R u121 Z3138 121)⟩,⟨⟨Z705,Z4008,Z705,Z705⟩,Z1605,Z2430,Z3432⟩,⟨⟨Z938,Z4092,Z938,Z938⟩,Z1864,(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),(R u121 Z2106 121),Z2834⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z3957 u60 60),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1469,Z2332,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u71 Z745 71),Z4041,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2484 u128 128),Z3486⟩,⟨⟨Z980,Z4108,Z980,Z980⟩,(R u101 Z1889 101),Z2680,Z3708⟩⟩,⟨⟨⟨Z287,Z3905,Z287,Z287⟩,(R Z1205 u56 56),(R (R Z2191 u44 44) u59 59),Z2901⟩,⟨⟨Z532,(R Z3974 u14 14),Z532,Z532⟩,(R (R Z1525 u14 14) u26 26),Z2372,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z788,Z4057,Z788,Z788⟩,Z1749,Z2537,Z3534⟩,⟨⟨(R Z1046 u5 5),(R Z4124 u56 56),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1912 37),(R u37 Z2710 37),Z3754⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3924,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1233,Z2254,(R u121 Z2942 121)⟩,⟨⟨Z628,Z3991,Z628,Z628⟩,Z1572,Z2392,Z3341⟩,⟨⟨(R u65 Z853 65),Z4073,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1799,(R (R Z2589 u82 82) u122 122),Z3610⟩,⟨⟨Z1083,Z4140,Z1083,Z1083⟩,(R u37 (R u7 Z1973 7) 37),Z2773,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1092,Z4145,Z1092,Z1092⟩,(R u101 (R u71 Z2000 71) 101),Z2783⟩,⟨⟨Z334,Z3929,Z334,Z334⟩,(R u57 Z1254 57),Z2259,(R u57 Z3106 57)⟩,⟨⟨(R Z647 u69 69),(R Z3996 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1588,Z2407,Z3382⟩,⟨⟨Z876,Z4078,Z876,Z876⟩,Z1819,Z2613,Z3616⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3841,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z1129,Z4161,Z1129,Z1129⟩,Z2059,Z2803⟩,⟨⟨Z386,Z3946,Z386,Z386⟩,(R u92 Z1427 92),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z716 7),(R Z4013 u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1627 u28 28),Z2444,Z3439⟩,⟨⟨Z958,(R Z4097 u60 60),Z958,Z958⟩,Z1869,Z2647,Z3663⟩⟩,⟨⟨⟨Z155,Z3884,Z155,Z155⟩,(R u71 Z1172 71),(R (R Z2138 u44 44) u58 58),Z2850⟩,⟨⟨(R u74 Z488 74),(R Z3963 u14 14),(R u74 Z488 74),(R u74 Z488 74)⟩,Z1489,Z2356,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z758,(R Z4046 u56 56),Z758,Z758⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3509⟩,⟨⟨(R Z992 u28 28),Z4113,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 Z1896 101),Z2686,Z3716⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3910,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1215,Z2201,(R Z2910 u128 128)⟩,⟨⟨Z546,(R Z3979 u14 14),Z546,Z546⟩,Z1557,Z2377,Z3321⟩,⟨⟨Z800,(R Z4062 u60 60),Z800,Z800⟩,Z1754,Z2553,Z3575⟩,⟨⟨Z1054,Z4129,Z1054,Z1054⟩,(R u101 Z1934 101),(R u101 Z2729 101),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z4149 u56 56),Z1101,Z1101⟩,Z2029,Z2790⟩,⟨⟨(R u7 Z341 7),(R Z3933 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1358,Z2263,(R u57 Z3116 57)⟩,⟨⟨(R u74 Z683 74),Z4001,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1592,Z2412,Z3388⟩,⟨⟨Z919,Z4085,Z919,Z919⟩,(R Z1839 u44 44),(R Z2619 u59 59),Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z4165 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2070 57),Z2817⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3950,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u92 (R u90 Z1435 90) 92),(R u101 Z2316 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4034,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3449⟩,⟨⟨Z968,Z4101,Z968,Z968⟩,(R u37 Z1875 37),Z2663,Z3670⟩⟩,⟨⟨⟨Z185,Z3896,Z185,Z185⟩,Z1183,(R (R (R Z2143 u10 10) u44 44) u58 58),Z2886⟩,⟨⟨Z499,(R Z3967 u14 14),Z499,Z499⟩,(R (R Z1498 u89 89) u94 94),Z2362,(R Z3237 u59 59)⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,Z1726,(R u57 Z2506 57),Z3515⟩,⟨⟨(R u92 Z1001 92),Z4117,(R u92 Z1001 92),(R u92 Z1001 92)⟩,(R u101 (R Z1904 u69 69) 101),Z2691,Z3722⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3915,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1222,(R Z2219 u123 123),(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z3984,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1562,Z2381,Z3328⟩,⟨⟨Z809,Z4066,Z809,Z809⟩,Z1761,(R Z2563 u58 58),Z3589⟩,⟨⟨Z1064,Z4133,Z1064,Z1064⟩,(R u101 Z1938 101),(R u101 Z2742 101),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1112,Z4153,Z1112,Z1112⟩,Z2049,Z2794⟩,⟨⟨(R u71 Z362 71),Z3937,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1366 u28 28) u59 59),Z2271,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z691 74),Z4005,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1598,Z2420,Z3425⟩,⟨⟨Z926,Z4089,Z926,Z926⟩,Z1846,Z2626,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1146 7),(R u121 Z2096 121),(R Z2829 u56 56)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3954,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u92 Z1445 92),Z2325,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u71 Z739 71),Z4038,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1659,Z2476,Z3479⟩,⟨⟨Z974,Z4105,Z974,Z974⟩,(R u37 Z1883 37),Z2676,Z3690⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,Z1194,(R Z2164 u122 122),Z2892⟩,⟨⟨Z515,(R Z3971 u14 14),Z515,Z515⟩,Z1509,Z2369,Z3257⟩,⟨⟨(R Z780 u14 14),Z4054,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1730,(R u121 Z2525 121),Z3528⟩,⟨⟨Z1030,Z4121,Z1030,Z1030⟩,(R u37 Z1908 37),Z2700,Z3750⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3921,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1227,Z2250,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z599,Z3988,Z599,Z599⟩,Z1566,Z2386,Z3337⟩,⟨⟨(R u1 Z823 1),Z4070,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1787,Z2568,Z3599⟩,⟨⟨Z1076,(R Z4137 u60 60),Z1076,Z1076⟩,Z1957,Z2762,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1125 u82 82),Z4157,(R Z1125 u82 82),(R Z1125 u82 82)⟩,Z2055,Z2798⟩,⟨⟨(R u71 Z366 71),Z3941,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 (R u90 Z1421 90) 92),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z707 7),Z4009,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1606,Z2432,Z3433⟩,⟨⟨Z940,Z4093,Z940,Z940⟩,Z1865,(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),(R u121 Z2109 121),Z2837⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3958,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1470,Z2335,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4042,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2485 u128 128),Z3500⟩,⟨⟨Z982,Z4109,Z982,Z982⟩,(R u101 Z1890 101),Z2681,Z3710⟩⟩,⟨⟨⟨Z288,Z3906,Z288,Z288⟩,(R Z1206 u56 56),(R (R Z2193 u44 44) u59 59),(R Z2906 u128 128)⟩,⟨⟨Z535,(R Z3975 u14 14),Z535,Z535⟩,Z1553,Z2373,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z791,Z4058,Z791,Z791⟩,Z1750,Z2541,Z3545⟩,⟨⟨(R Z1047 u5 5),(R Z4125 u56 56),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u37 Z1913 37),(R u37 Z2712 37),Z3756⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3925,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),Z2255,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z629,Z3992,Z629,Z629⟩,Z1579,Z2394,Z3372⟩,⟨⟨(R u65 Z856 65),Z4074,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1813,(R (R Z2591 u82 82) u122 122),Z3612⟩,⟨⟨Z1087,Z4141,Z1087,Z1087⟩,(R u37 (R u7 Z1974 7) 37),(R Z2776 u56 56),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1097,Z4146,Z1097,Z1097⟩,Z2011,Z2784⟩,⟨⟨(R u7 Z335 7),Z3930,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1341,Z2260,(R u57 Z3110 57)⟩,⟨⟨(R Z651 u69 69),Z3997,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1589,Z2408,Z3384⟩,⟨⟨Z877,Z4079,Z877,Z877⟩,Z1821,(R Z2615 u59 59),Z3618⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3854,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1132 7),(R (R Z4162 u56 56) u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2060,Z2804⟩,⟨⟨(R u1 Z398 1),Z3947,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u90 Z1431 90) 92),(R u101 Z2310 101),Z3158⟩,⟨⟨(R u7 Z720 7),(R Z4014 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨⟨Z961,(R Z4098 u60 60),Z961,Z961⟩,Z1870,Z2650,Z3665⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,(R u71 Z1174 71),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2855⟩,⟨⟨Z493,(R Z3964 u14 14),Z493,Z493⟩,(R (R Z1494 u89 89) u94 94),Z2358,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z764,(R Z4047 u60 60),Z764,Z764⟩,Z1712,(R u57 Z2493 57),Z3510⟩,⟨⟨(R Z994 u28 28),Z4114,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u101 Z1898 101),Z2687,Z3718⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3912,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1217,Z2203,(R Z2911 u128 128)⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,Z1558,Z2378,Z3322⟩,⟨⟨Z804,Z4063,Z804,Z804⟩,Z1755,Z2557,Z3577⟩,⟨⟨Z1056,Z4130,Z1056,Z1056⟩,(R u101 Z1935 101),(R u101 Z2732 101),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R Z4150 u60 60),Z1102,Z1102⟩,(R Z2034 u56 56),Z2791⟩,⟨⟨(R u7 Z342 7),(R Z3934 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1363 u28 28) u59 59),Z2266,(R u57 Z3117 57)⟩,⟨⟨(R u74 Z685 74),Z4002,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1594,Z2414,Z3390⟩,⟨⟨Z921,Z4086,Z921,Z921⟩,(R Z1842 u44 44),(R Z2620 u59 59),Z3635⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3873,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1141 7),(R Z4166 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2074 57),Z2819⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3951,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u92 (R u90 Z1436 90) 92),(R u101 Z2317 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z728,Z4035,Z728,Z728⟩,(R u92 Z1637 92),Z2463,Z3467⟩,⟨⟨Z970,Z4102,Z970,Z970⟩,(R u37 Z1876 37),(R (R Z2673 u56 56) u60 60),Z3672⟩⟩,⟨⟨⟨Z186,(R Z3897 u14 14),Z186,Z186⟩,Z1184,Z2145,Z2888⟩,⟨⟨Z500,(R Z3968 u14 14),Z500,Z500⟩,(R Z1499 u89 89),Z2365,Z3251⟩,⟨⟨Z776,Z4051,Z776,Z776⟩,Z1727,(R u121 Z2516 121),Z3519⟩,⟨⟨Z1023,Z4118,Z1023,Z1023⟩,Z1905,Z2692,Z3724⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3916,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1223,(R Z2220 u123 123),(R u57 Z2926 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3985,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1563,Z2382,Z3330⟩,⟨⟨Z810,Z4067,Z810,Z810⟩,Z1763,(R Z2565 u58 58),Z3591⟩,⟨⟨Z1067,Z4134,Z1067,Z1067⟩,(R u101 Z1939 101),Z2748,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨Z1118,(R Z4154 u56 56),Z1118,Z1118⟩,Z2051,Z2795⟩,⟨⟨(R u71 Z363 71),Z3938,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1367 u59 59),Z2273,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z696 74),Z4006,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1600,Z2424,Z3427⟩,⟨⟨Z932,Z4090,Z932,Z932⟩,Z1849,Z2633,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1148 7),(R u121 Z2100 121),(R Z2830 u56 56)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3955,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1447,Z2329,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4039,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2482 u128 128),Z3481⟩,⟨⟨Z976,Z4106,Z976,Z976⟩,(R u37 Z1885 37),Z2678,Z3696⟩⟩,⟨⟨⟨Z259,Z3901,Z259,Z259⟩,Z1196,Z2170,Z2895⟩,⟨⟨Z519,(R Z3972 u14 14),Z519,Z519⟩,Z1515,Z2370,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z782 u14 14),Z4055,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1732,(R u121 Z2529 121),Z3530⟩,⟨⟨Z1032,Z4122,Z1032,Z1032⟩,(R u37 Z1910 37),(R u37 Z2703 37),Z3752⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3922,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1228,Z2251,(R u121 Z2939 121)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z3989,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1569,Z2388,Z3338⟩,⟨⟨Z833,Z4071,Z833,Z833⟩,Z1788,Z2573,Z3602⟩,⟨⟨Z1077,Z4138,Z1077,Z1077⟩,(R u37 (R u7 Z1962 7) 37),Z2770,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),(R Z4158 u56 56),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2056,Z2799⟩,⟨⟨(R u71 Z368 71),Z3943,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u90 Z1422 90) 92),(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z710 7),Z4010,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1609,Z2434,Z3434⟩,⟨⟨Z947,Z4094,Z947,Z947⟩,Z1866,(R Z2644 u123 123),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2112,Z2839⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3959,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1471,Z2340,Z3211⟩,⟨⟨(R u71 Z748 71),Z4043,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2486 u128 128),Z3501⟩,⟨⟨Z986,(R Z4110 u56 56),Z986,Z986⟩,(R u101 Z1891 101),Z2682,Z3712⟩⟩,⟨⟨⟨Z290,Z3907,Z290,Z290⟩,Z1209,(R (R Z2194 u44 44) u59 59),(R Z2907 u128 128)⟩,⟨⟨Z538,(R (R Z3976 u14 14) u56 56),Z538,Z538⟩,Z1554,Z2374,(R Z3263 u123 123)⟩,⟨⟨Z794,Z4059,Z794,Z794⟩,Z1751,Z2542,Z3550⟩,⟨⟨(R Z1049 u5 5),(R Z4126 u60 60),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1931,(R u37 Z2716 37),Z3757⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3926,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1250 57),Z2256,(R u92 Z3098 92)⟩,⟨⟨Z631,Z3993,Z631,Z631⟩,Z1581,Z2401,Z3373⟩,⟨⟨(R (R Z859 u82 82) u89 89),(R Z4075 u56 56),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,Z1814,(R (R Z2592 u82 82) u122 122),Z3613⟩,⟨⟨Z1089,Z4142,Z1089,Z1089⟩,(R u101 (R u71 Z1988 71) 101),(R Z2777 u56 56),Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
