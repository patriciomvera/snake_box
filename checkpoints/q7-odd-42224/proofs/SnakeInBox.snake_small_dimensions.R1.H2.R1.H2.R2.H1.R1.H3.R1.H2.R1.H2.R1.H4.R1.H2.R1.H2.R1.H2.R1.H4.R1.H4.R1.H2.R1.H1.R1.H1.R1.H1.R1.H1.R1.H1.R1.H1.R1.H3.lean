import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (lf 95119098552483) (lf 1026937276696404100) (lf 7449960547)) (node (node (lf 3288473609) (lf 1376296) (lf 3288473609) (lf 3288473609)) (lf 130304007577765) (lf 48933972369429) (lf 1684415537855905846)) (node (lf 48930482233365) (lf 20669939732) (lf 9224371956933029675162) (lf 3293443)) (node (lf 14966579351) (lf 69823350956063) (lf 1013431976714764496) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 128106595147913) (lf 59930162339885)) (node (node (lf 5570256915) (lf 109963377180726) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 972894631594852500) (lf 8255266875)) (node (lf 50031738740763) (lf 855785096552530086) (lf 68725718556701) (lf 3211535)) (node (lf 53330676293657) (lf 140200686117039) (lf 15772442787) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (lf 26940786647049) (lf 7315497029) (lf 1957999)) (node (node (lf 46730922074117) (lf 126456722931776) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 53332287234073) (lf 1711436586065690716)) (node (lf 88521223397517) (lf 11584834533905444192282) (lf 139103053717709) (lf 3195163)) (node (lf 7084274890716363292816) (lf 1441187619047604256) (lf 1892455) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 1513262256791060496) (lf 1007715)) (node (node (lf 954846693886673028) (lf 125359358771296) (lf 954846693886673028) (lf 954846693886673028)) (lf 1466419) (lf 15101272217) (lf 14093884496544902398014)) (node (lf 4228128799) (lf 139100906021037) (lf 15101321375) (lf 3457321)) (node (lf 8338730055520019054755) (lf 46734143692805) (lf 57731273269289) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 21878325319) (lf 16846266603)) (node (node (lf 82209907429036952849055752) (lf 102266124582956) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8707655931444491223180) (lf 48933972254741) (lf 1769656)) (node (lf 10330573015638421454856) (lf 1499191) (lf 53332555816989) (lf 3449251)) (node (lf 18144022470681) (lf 69823216705583) (lf 1013430876934635680) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 876621) (lf 139104127639781)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 14967054535) (lf 16980599003)) (node (lf 102815008792731) (lf 855784546461073558) (lf 123709890978005) (lf 3326223)) (node (lf 106113677910173) (lf 140200551866551) (lf 59930162520101) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 94568200896536) (lf 84122371432581) (lf 84122371432581)) (lf 10920940888539839889416) (lf 14027432133) (lf 1648386740300103726)) (node (node (lf 5704491029) (lf 123158724870216) (lf 5704491029) (lf 5704491029)) (lf 35737416572945) (lf 14564368537) (lf 139105000063196)) (node (lf 103914654638229) (lf 105015911211163) (lf 9298167940976811344076) (lf 3375389)) (node (lf 1335331) (lf 106115691389089) (lf 108203214755541699262988326) (lf 3260753))) (node (node (node (lf 385041) (lf 125354795368476) (lf 385041) (lf 385041)) (lf 1053944579064422562) (lf 114912656949392) (lf 811059)) (node (node (lf 30238650343447) (lf 139653010145376) (lf 30238650343447) (lf 30238650343447)) (lf 417811) (lf 6241869907) (lf 140204578824383)) (node (lf 6375596059) (lf 139101174472861) (lf 1144037465621479582) (lf 3260715)) (node (lf 55528088969251) (lf 11953868503918762827780) (lf 128108608659657) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (lf 1026913085091496068) (lf 40136939708425) (lf 15772442795)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 1433647) (lf 12544182333624451366932) (lf 2056315)) (node (lf 101715094446217) (lf 11437260579116744491030) (lf 53332555767885) (lf 3547567)) (node (lf 53330676293663) (lf 96114251522628260181950494) (lf 7181492323) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (lf 819750800968704162) (lf 1925325) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 122060287918230) (lf 17114816699)) (node (lf 120409073901723) (lf 12416639145) (lf 121510733455517) (lf 3227927)) (node (lf 88521223381137) (lf 140200551833759) (lf 13134568224772871192612) (lf 3408201))) (node (node (node (lf 900812294115631236) (lf 116558433779736) (lf 900812294115631236) (lf 900812294115631236)) (lf 32438747504683) (lf 15906480325) (lf 139654017663206)) (node (node (lf 117108257235091) (lf 138551887888456) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783085) (lf 1777817) (lf 139104060407996)) (node (lf 6936696433977169445004) (lf 9224227824150620029082) (lf 1826911) (lf 3178785)) (node (lf 87650737709102135901454371) (lf 869299194305118384) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 1433745) (lf 94569274638376) (lf 1433745) (lf 1433745)) (lf 11068262641749675245580) (lf 5704933395) (lf 2056403)) (node (node (lf 10268893331) (lf 139653278580836) (lf 10268893331) (lf 10268893331)) (lf 12550856883) (lf 8255135771) (lf 140203706269886)) (node (lf 10805829787) (lf 35738356244535) (lf 53332689952801) (lf 3457327)) (node (lf 55528357437477) (lf 125908377215173) (lf 15638241481) (lf 3195235)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 99135754527527676485877768) (lf 59930565189677)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 121510599237829) (lf 8389615675)) (node (lf 1269787) (lf 11437512784544503480342) (lf 53332555702301) (lf 3195149)) (node (lf 35736342732817) (lf 140200686117051) (lf 15772459235) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 22541666164741) (lf 22541666164741)) (lf 22542605918217) (lf 5436448837) (lf 1135037413930598572)) (node (node (lf 5704425491) (lf 109964048269376) (lf 5704425491) (lf 5704425491)) (lf 8781505959783715651750) (lf 1777753) (lf 2072701)) (node (lf 1286173) (lf 12416524441) (lf 123709890928797) (lf 3408153)) (node (lf 123705863938193) (lf 1581121) (lf 1062977070778040516) (lf 3195211))) (node (node (node (lf 9887797112474236461060) (lf 138548666662936) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318609451) (lf 8707854109071898083468) (lf 1007735)) (node (node (lf 117108257235077) (lf 126458065109076) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766673) (lf 14564368585) (lf 69826975096895)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 1576329145188302878) (lf 3227943)) (node (lf 15235063971) (lf 869298094524989600) (lf 1071983720075411622) (lf 3539285))) (node (node (node (lf 1140957193) (lf 116559507521576) (lf 1140957193) (lf 1140957193)) (lf 97318390292621) (lf 14295916691) (lf 137454121795762)) (node (node (lf 12282159251) (lf 2080894) (lf 12282159251) (lf 12282159251)) (lf 12550824083) (lf 16846135515) (lf 3227907)) (node (lf 10671579287) (lf 35738356211759) (lf 12986944728738600517664) (lf 3424565)) (node (lf 3020201989) (lf 125908377182341) (lf 1925227) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 125905424130211) (lf 1026937276964839556) (lf 7449960491)) (node (node (lf 5435957257) (lf 138549740404776) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 51132995624981) (lf 15638143161)) (node (lf 10330320810210796666888) (lf 169328146415636) (lf 1810525) (lf 3326211)) (node (lf 14966841503) (lf 34638576148527) (lf 1013431976714764448) (lf 3408183))) (node (node (node (lf 78582687194285503361908741) (lf 3162487) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10847144912193109418018) (lf 128107132035269) (lf 68726792233005)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 990909030104334484) (lf 8255135803)) (node (lf 10404224882845128286226) (lf 855785096552530070) (lf 68725718491165) (lf 3244303)) (node (lf 53330676293649) (lf 140200686117023) (lf 1053968771944571042) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128457) (lf 5167947789) (lf 69826438324327)) (node (node (lf 5704458261) (lf 1572928) (lf 5704458261) (lf 5704458261)) (lf 35737416605737) (lf 15101272277) (lf 208915598770268)) (node (lf 121506840682651) (lf 11585104751532957909034) (lf 121510330736797) (lf 3244315)) (node (lf 8265006124671624773784) (lf 175926222913568) (lf 57731273252903) (lf 3178833))) (node (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 123709085556881) (lf 1007699)) (node (node (lf 954848893111279748) (lf 126458870415456) (lf 954848893111279748) (lf 954848893111279748)) (lf 450611) (lf 14564270233) (lf 14093884496544365527102)) (node (lf 6375612447) (lf 139100906021021) (lf 140202833862815) (lf 3522857)) (node (lf 1351717) (lf 55530236715013) (lf 57731139051561) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 15503794375) (lf 15906726059)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488486540) (lf 51132995510293) (lf 15571026104)) (node (lf 10330573015638421438472) (lf 34638307581975) (lf 68725718605909) (lf 3457285)) (node (lf 35736342749213) (lf 69823216705567) (lf 6913040483) (lf 3522871))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 127005338427555) (lf 876635) (lf 130307900350637)) (node (node (lf 12013723795) (lf 1490998) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 14967054487) (lf 16980598971)) (node (lf 102814874558611) (lf 106115288719529) (lf 139103322218715) (lf 3457297)) (node (lf 123705863954589) (lf 140200551866543) (lf 13134568226422340206660) (lf 3211591))) (node (node (node (lf 92918464454789) (lf 100065759117336) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331913224) (lf 14832771277) (lf 140203773485287)) (node (node (lf 5704425477) (lf 125357748158536) (lf 5704425477) (lf 5704425477)) (lf 11215841098488869093392) (lf 15101272265) (lf 139105000063164)) (node (lf 121506840682637) (lf 138001528610971) (lf 8265136760400524181660) (lf 3440925)) (node (lf 2617548835) (lf 106115557171361) (lf 131407277777123) (lf 3227987))) (node (node (node (lf 385055) (lf 126454307012636) (lf 385055) (lf 385055)) (lf 1417261) (lf 123159329734800) (lf 679987)) (node (node (lf 1252017190694215698) (lf 126459138850916) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3959873587) (lf 6241869851) (lf 140204511707358)) (node (lf 4228112407) (lf 139100905906333) (lf 1843297) (lf 3309867)) (node (lf 3020202019) (lf 11953940561512800755716) (lf 128108608659625) (lf 3490145)))) (node (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 99135754527527676485877828) (lf 9224444023324234498218)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 3288719399) (lf 12544200348022960848916) (lf 8523849851)) (node (lf 7969714099905612644488) (lf 11437512784544503578662) (lf 68725987057749) (lf 3383707)) (node (lf 18143888220177) (lf 106115691405495) (lf 6913024035) (lf 3522875))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (lf 1035923583082487970) (lf 1925339) (lf 130307497500845)) (node (node (lf 1220629) (lf 125356808634426) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 118761350283414) (lf 16846250171)) (node (lf 120409073868947) (lf 12416639129) (lf 139103053766813) (lf 3277079)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 13134568226422339960868) (lf 3424585))) (node (node (node (lf 24740957921293) (lf 125354526933016) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 13758931085) (lf 131407344877742)) (node (node (lf 117108525670547) (lf 139651399532616) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 123709622493385) (lf 2089087)) (node (lf 8117288054694580748428) (lf 9224227824150619963546) (lf 69825498701915) (lf 3244321)) (node (lf 11208532131) (lf 869299194305118368) (lf 1071984270166999238) (lf 3424597))) (node (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 11068532859376786292772) (lf 1522266157712302098) (lf 2056371)) (node (node (lf 100615985504407) (lf 1884262) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 104576584825608357357961242) (lf 3162371)) (node (lf 10805829783) (lf 35738356244527) (lf 53332555735073) (lf 3309873)) (node (lf 2751766533) (lf 117111478853765) (lf 15638241449) (lf 3228003)))) (node (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (lf 56628003282983) (lf 99135754527527676485861384) (lf 68726792478765)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 119311307415701) (lf 8523833451)) (node (lf 32437673631771) (lf 105015777091751) (lf 68725987057693) (lf 3244301)) (node (lf 53330676293661) (lf 106115691372719) (lf 15369789603) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 3359103) (lf 40133852209157) (lf 40133852209157)) (lf 57727112241189) (lf 6241787981) (lf 1067481769849749676)) (node (node (lf 1946361877) (lf 116561118134336) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 53332287332425) (lf 1711436586065690716)) (node (lf 10478164982626875818004) (lf 864792845495894168) (lf 139103322218701) (lf 3424537)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3244363))) (node (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380184383522) (lf 53331750395977) (lf 974947)) (node (node (lf 117108525670533) (lf 1736788) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 14564368537) (lf 69826438225983)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 15101321435) (lf 3375401)) (node (lf 11476983971) (lf 1613893) (lf 1908841) (lf 3359067))) (node (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (lf 130304007577771) (lf 1794259) (lf 8523800679)) (node (node (lf 12282224791) (lf 139654889193596) (lf 12282224791) (lf 12282224791)) (lf 837769598262853778) (lf 14832853147) (lf 3252619)) (node (lf 12819095707) (lf 35738356211743) (lf 12986944728738600452128) (lf 3473717)) (node (lf 6778363941) (lf 1026937276964864197) (lf 7449976939) (lf 3457381))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (lf 125905692565667) (lf 1630279) (lf 16040960235)) (node (node (lf 3288604689) (lf 139649252048936) (lf 3288604689) (lf 3288604689)) (lf 6936768500368374268044) (lf 46734814781461) (lf 1900760)) (node (lf 10330573015638421454868) (lf 169328146415636) (lf 53332555817045) (lf 3350935)) (node (lf 8191210140627843104918) (lf 34638576148511) (lf 1013431976714698912) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 7969930299079227113608) (lf 13429720636300764741676)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122169894) (lf 990910679573102740) (lf 17114833147)) (node (lf 10404368998033204142098) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 87046200935750735069642768) (lf 105015911309487) (lf 1876069) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 10920688686960707141640) (lf 7315628109) (lf 69826438291503)) (node (node (lf 1946329093) (lf 138551351017536) (lf 1946329093) (lf 1946329093)) (lf 26941055115281) (lf 14564368585) (lf 139105067180221)) (node (lf 121506572230805) (lf 11585104751532957909018) (lf 139103053717661) (lf 3277083)) (node (lf 8265006124671624741008) (lf 106115691421881) (lf 108203214782563847118798918) (lf 3211601))) (node (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 123709085524113) (lf 1007667)) (node (node (lf 1237015) (lf 1835104) (lf 1237015) (lf 1237015)) (lf 483379) (lf 1794139) (lf 14093884494345342271550)) (node (lf 2080595991) (lf 106115557073053) (lf 17114587355) (lf 3195179)) (node (lf 24741763391523) (lf 55531042086981) (lf 1621353597059760200) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 125905692565637) (lf 15436677319) (lf 16040943843)) (node (node (lf 10805715081) (lf 109962706092076) (lf 10805715081) (lf 10805715081)) (lf 8707709974640019669132) (lf 12544200349672429731908) (lf 15571026104)) (node (lf 101715094462613) (lf 65425170161687) (lf 51133398294557) (lf 3482023)) (node (lf 35736342749209) (lf 69823216672815) (lf 7181475939) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 181426532859980) (lf 139104127639725)) (node (node (lf 12013756563) (lf 138550679928886) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 14564253847) (lf 17114816747)) (node (lf 120407060603027) (lf 106115288719513) (lf 123709890977949) (lf 3178773)) (node (lf 123705863954585) (lf 140200551866527) (lf 13134568226422340206628) (lf 3227975))) (node (node (node (lf 110511187435657) (lf 105563317338136) (lf 110511187435657) (lf 110511187435657)) (lf 101716168335525) (lf 15906513101) (lf 140203773485231)) (node (node (lf 83418980732527781374738436) (lf 126457259802696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11215908654132681342992) (lf 1843417) (lf 139104999932092)) (node (lf 121508719763613) (lf 7010609527555859234970) (lf 9298167940976811278492) (lf 3490077)) (node (lf 2885984291) (lf 106115288670369) (lf 128108608643271) (lf 3277139))) (node (node (node (lf 148437157003280) (lf 1277980) (lf 148437157003280) (lf 148437157003280)) (lf 26941055131661) (lf 1728595) (lf 13651140118577370775602)) (node (node (lf 1252030385236402194) (lf 1867876) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 3691405331) (lf 6376087579) (lf 140204511707326)) (node (lf 6375596055) (lf 864795044787617948) (lf 53332690051153) (lf 3457325)) (node (lf 6778298403) (lf 117111747322053) (lf 15638257865) (lf 3514795)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 99135164195684672269221896) (lf 1941613)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 4228259887) (lf 12544200349672429617172) (lf 8389615723)) (node (lf 7969822190145161576596) (lf 11437512784544503578646) (lf 53332555767837) (lf 3227913)) (node (lf 35736342732825) (lf 106115691405487) (lf 13060772241828668530722) (lf 3277119))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 15705260236) (lf 139104127393965)) (node (node (lf 1677893651) (lf 1523770) (lf 1677893651) (lf 1677893651)) (lf 16040452263) (lf 122060287819926) (lf 16846119099)) (node (lf 981871590655615122) (lf 12953526441) (lf 123709890928845) (lf 3326231)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 128108474425541) (lf 3490121))) (node (node (node (lf 24740957888517) (lf 126454038577176) (lf 24740957888517) (lf 24740957888517)) (lf 58827831877675) (lf 15906611405) (lf 139654017663150)) (node (node (lf 86321931657349) (lf 123159530176596) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766697) (lf 15101272277) (lf 69827243663455)) (node (lf 8117414157133615939732) (lf 9224218816401005428890) (lf 69825498701855) (lf 3359011)) (node (lf 11476967587) (lf 869299194305052832) (lf 1071984270166999206) (lf 3473749))) (node (node (node (lf 11678236816) (lf 105564391079976) (lf 11678236816) (lf 11678236816)) (lf 11068532857727317475340) (lf 1745107) (lf 1859795)) (node (node (lf 10671562903) (lf 138553901154406) (lf 10671562903) (lf 10671562903)) (lf 12282388627) (lf 14967087323) (lf 3187075)) (node (lf 12819112095) (lf 35738356244511) (lf 12986944728738600517712) (lf 3375413)) (node (lf 6778331173) (lf 125908377247941) (lf 15638012073) (lf 3375461)))) (node (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 110514274869385) (lf 68726792429645)) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 990910679573217476) (lf 8523833435)) (node (lf 32437539397651) (lf 105015777091735) (lf 68725718556749) (lf 3326221)) (node (lf 35736342700049) (lf 106115691372703) (lf 15772475619) (lf 3440961))) (node (node (node (lf 40134925950981) (lf 3383707) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663433) (lf 5436448781) (lf 1135037413930401964)) (node (node (lf 46731190542357) (lf 123158187999296) (lf 46731190542357) (lf 46731190542357)) (lf 26941189365801) (lf 53332287332377) (lf 208915598884972)) (node (lf 10478164982626875768844) (lf 1531963) (lf 123709890863261) (lf 3490073)) (node (lf 123705863905425) (lf 175926223028272) (lf 1044961022799544484) (lf 3260747))) (node (node (node (lf 9887797121271134814221) (lf 94568469331996) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 10994736881380318601250) (lf 53331750363153) (lf 974931)) (node (node (lf 702645114753925252) (lf 138552693194836) (lf 702645114753925252) (lf 702645114753925252)) (lf 797232803100295312) (lf 15101272265) (lf 14093884496544902529118)) (node (lf 2214846491) (lf 139101174472891) (lf 140202833862875) (lf 3408169)) (node (lf 12013887651) (lf 55530505183301) (lf 57731273498697) (lf 3277149))) (node (node (node (lf 3288473613) (lf 125355600674856) (lf 3288473613) (lf 3288473613)) (lf 130303739125925) (lf 1728659) (lf 8523800631)) (node (lf 819742003801809042) (lf 169328146415636) (lf 16846151899) (lf 3260675)) (node (lf 14966579355) (lf 69823350956087) (lf 12986944728738332016672) (lf 3506485)) (node (lf 6778298373) (lf 954875284611965060) (lf 7315742819) (lf 3506533))))) (node (node (node (node (node (lf 141839281831940) (lf 3539303) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552453) (lf 21878079559) (lf 15906726115)) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486564) (lf 51133264076869) (lf 1900728)) (node (lf 10330573011789929414664) (lf 20669825044) (lf 68725987057755) (lf 3416479)) (node (lf 1318945) (lf 69823216705591) (lf 1013431976446263456) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 8560262138234951729288) (lf 13429788191944845393964)) (node (node (lf 12013707411) (lf 125356540198966) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 14564352199) (lf 16980599019)) (node (lf 10404369013426501148690) (lf 855785096552431766) (lf 105181121531399715726917660) (lf 3293455)) (node (lf 87046201075363972919820304) (lf 105015911309471) (lf 59930162520133) (lf 3178821))) (node (node (node (lf 9740205143287027277828) (lf 92369177608216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10920940892388331929636) (lf 7315496973) (lf 1648378493627318318)) (node (node (lf 46731190509573) (lf 116561655005256) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605713) (lf 1777877) (lf 139105067049149)) (node (lf 121508719730843) (lf 11585104749883086422042) (lf 139103053652125) (lf 3326235)) (node (lf 8265006124671490523280) (lf 106115691389105) (lf 108203214782563847118798886) (lf 3244369))) (node (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 123159329734856) (lf 811091)) (node (node (lf 30238247673875) (lf 138553498501216) (lf 30238247673875) (lf 30238247673875)) (lf 417827) (lf 6376104027) (lf 115457101795695841518534718)) (node (lf 4228112411) (lf 139101174472877) (lf 17114587295) (lf 3244331)) (node (lf 2751766563) (lf 55531042021381) (lf 15638257893) (lf 3342687)))) (node (node (node (node (lf 10872832132) (lf 3211631) (lf 10872832132) (lf 10872832132)) (lf 774711505958748292) (lf 1646665) (lf 16040943787)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488437388) (lf 12544200349672429731860) (lf 15571026104)) (node (lf 101715631349911) (lf 65424633159703) (lf 68725718605853) (lf 3514795)) (node (lf 53328528793625) (lf 69823216672799) (lf 6778806307) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 1794253) (lf 139104127590605)) (node (node (lf 14161240211) (lf 109963645616186) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 122060287918278) (lf 17114816731)) (node (lf 120409073885339) (lf 12953526455) (lf 139103053766869) (lf 3211543)) (node (lf 123708011454623) (lf 140200551833775) (lf 13134550210374361710628) (lf 3342663))) (node (node (node (lf 756688309946753156) (lf 109961363914776) (lf 756688309946753156) (lf 756688309946753156)) (lf 128104984289447) (lf 14832738501) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 1638472) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 1777865) (lf 1139548160517701820)) (node (lf 103914386137229) (lf 9224227824150620029098) (lf 9298154428528259072156) (lf 3522845)) (node (lf 2886000675) (lf 7121298999747529801888) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 1302673) (lf 138548935098396) (lf 1302673) (lf 1302673)) (lf 59926672416811) (lf 6107603027) (lf 2056419)) (node (node (lf 100615582834835) (lf 138553766936676) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 6107586587) (lf 140204511576254)) (node (lf 6375858207) (lf 1564735) (lf 53332690051105) (lf 3522861)) (node (lf 3020234789) (lf 125907840344261) (lf 15638257833) (lf 3539297)))) (node (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 99135754527523827993837576) (lf 68726792478821)) (node (node (lf 7674638256168252833928) (lf 1409068) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449485359) (lf 121510330785989) (lf 8389615707)) (node (lf 7969822190145161560200) (lf 11437512780695877238806) (lf 68725987057741) (lf 3178765)) (node (lf 53328528777241) (lf 106115691405471) (lf 15504023779) (lf 3350935))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 1679437) (lf 1135037413930598604)) (node (node (lf 1946329107) (lf 138550948364346) (lf 1946329107) (lf 1946329107)) (lf 16040583343) (lf 122059885166742) (lf 9372081034554964132026)) (node (lf 981886983952621714) (lf 12953526425) (lf 139103322218709) (lf 3375385)) (node (lf 106113677893777) (lf 9371810785588483047582) (lf 130307766132933) (lf 3162443))) (node (node (node (lf 42334217805837) (lf 1245208) (lf 42334217805837) (lf 42334217805837)) (lf 10994736874783114616866) (lf 14832738445) (lf 139654017630382)) (node (node (lf 117108525703317) (lf 125358553464916) (lf 117108525703317) (lf 117108525703317)) (lf 97318390276241) (lf 123709622493337) (lf 69826975227999)) (node (lf 8117414157133615939724) (lf 9224227823600260169882) (lf 1576312652513886238) (lf 3178789)) (node (lf 12013838499) (lf 869299194036617376) (lf 1044962122311188646) (lf 3490133))) (node (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 11068532859376786243596) (lf 14698586323) (lf 1728691)) (node (node (lf 12282175639) (lf 2064508) (lf 12282175639) (lf 12282175639)) (lf 12550824099) (lf 14832853203) (lf 3195139)) (node (lf 14966595743) (lf 69823350956091) (lf 106389051217826615441096736) (lf 3391797)) (node (lf 55528088969221) (lf 117111747289221) (lf 1049465172316979368) (lf 3391845)))) (node (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 128107132035271) (lf 68726792429613)) (node (node (lf 3422773267) (lf 105565330604086) (lf 3422773267) (lf 3422773267)) (lf 4228243495) (lf 990910679573217428) (lf 8523833403)) (node (lf 50031738724379) (lf 101717107859607) (lf 51132995575837) (lf 3162383)) (node (lf 53328528744465) (lf 140200686117047) (lf 15504007331) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241161) (lf 6241755205) (lf 1135037413527748780)) (node (node (lf 1677893637) (lf 125357211287616) (lf 1677893637) (lf 1677893637)) (lf 35737416622125) (lf 48933972287513) (lf 208915598884956)) (node (lf 88521223397525) (lf 34638576050203) (lf 139103322218653) (lf 3522841)) (node (lf 123708011454609) (lf 175926223028256) (lf 1062975421309026468) (lf 3293515))) (node (node (node (lf 9887797121271134789636) (lf 100066027552796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 102816082665643) (lf 1513254010118275088) (lf 974899)) (node (node (lf 954848893111279762) (lf 139652204838996) (lf 954848893111279762) (lf 954848893111279762)) (lf 864788446912512144) (lf 123709622395033) (lf 14093884496544902529086)) (node (lf 2214846487) (lf 103916399599773) (lf 17114603743) (lf 3424553)) (node (lf 15235113123) (lf 55531042054213) (lf 57731273498665) (lf 3211615))) (node (node (node (lf 2214731785) (lf 126455112319016) (lf 2214731785) (lf 2214731785)) (lf 130303739125901) (lf 1744981) (lf 7986798647)) (node (lf 1253401) (lf 20669939748) (lf 14967070875) (lf 3285391)) (node (lf 12819095703) (lf 69823350956079) (lf 12986944727638820388896) (lf 3522869)) (node (lf 88255274378863047984037892) (lf 1026932878649892996) (lf 7315742763) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f063e0842c95570c044b08102955312f40618aa694eb162c2ef8a2d14ea16b2553c10b12c20c02552c6150d9d2a8e17183169543199433486c10ff616b254fc513091d2a7626e868c9537198c2474a9981d2039c48f4a9783ea2a56171830294e70f7c5394a93860626ce335848e8ec326cc3b047d38d821f4c2474a91899a1a22547c7f90b5526fe16c82d100e91fee4df87fa949f1354344473f8982293a39dc8270e751c46388873e8e431c840364a8d92c2042a3c0c4c70d091c4e3c087130f320efa545c33712552a261b783d6950f19c42c4844909392a162f686849507019c1464a8189c61a22386c70d0ec129fe114832094fb17d434349278ce600340518927064a0acc1914a7b8ebe092a492c0bd149d1d7e492875e94f3140c24a47bb8f7610b253bc195077d0ed603883b494eb1fdc3ae4a738b1616aa538c213048d29be0618a6d897a06840824a6b867213443454a698192299e28a8a5e94cb16bc333849094c7133c3424a5f8976297a530c4cd11d1297e1ef849494bb0cdc52dc4d10d11293e0cb8a4e94b313343424a5789ba29562f8868494a71a9447c4a51897e293e022810a949b0ccc270868894970d9c3684a4981861242523c62f0b751ef63ee86ff885a1bfc3de4a4580ce0a3a521c21907060c4a39ec7ed0e792906492873a947f13444ca4a3d86c209941464a3b85ca252a4adc1ad12b528e607b8324946f165c20585e90bad071e2f681c6946b19fc10e83129467176c2d585b30b1607ec0fa88950bde21c2518c5ad145f198435e4a2d8bbe087412349778cca197c4bb4a2b843a1784124497d834225f435e479581860c1a1c8c06d07221c9440a8794945305dc396c09100e9033600380cd0de620a43964a27841a08140074a258b2e0fc42f485bc9447082c1fc85bc9443156c23d84ae943f24fc50a4a1d88ee127241dc83b107a1dd250dc0d909411ede04882ab00e91bd637a87b7085928662c585ac942f20ac37b4a158d261af2509c827106528463028655056e0ac41a741c78816272433a85d68387070c03781c6941f05f427f85688dcb030c25f83010cd61242371c6e50cb21b8a506c69f0685282e32f86650dc128263308665138716bc3ebc91b05fd1c2638483050cca19ac35f84930fa720cc387c8270fa51c263bc877d0e121c3c41987d71385281e33e83870629281633286be94070e9403a8129074e0d421d2c25f074928063a587090ef20c1a4ffc3f10b7127f630a827693f71ee421643a5874a0d3a3a6c70f0e990eb61d583ad00e927e62af86ee93ef09841aa49f581ae27ce2a28475093d26de1ca89b693e305c44f7c35106aa27660ba89d8859f0b3c03a49ed86c61b324f5c3a90645097613882770bfe09724f4c6a50d99279e35389e58d5210d24f1c54506d21b324f0c3a1074601d24efc95f092127764af830493b70be417b800e93b30abc03a49d78b5e1fec386877b060d27562cb85b892f70f0c3bbc999060d1c1e3bb870712f5274e2c0858902ee07024e8c451089e1b224e7c8f711f21a9431886c8939b1a9436449cb8d620d5a4e4c40b0965271e349861f0d79271634c86be9387124c33186be9383136434549b184ee26c435e49bf903620d24dec39f0dd926ee18189b9923616ba4dbc39700e9089e113839b064d26d6154817500e926ce386877a8d1f138c347474f8e221d3a4d8c8350edb206c3b649af85a601d23fbc8310fed26b61cc8350935711dc24f49a98a3604f24d3c4e3133d269629086c0934717bc46649a18e5e1d064158740933f0cdc347499d912e0b54461499b8c621b2a17ec3bb05fa2666481879a8ecb20ac3b247f9904e1fe23b4c745102a1da24cbc6a50dd525de4bb83bc932b179c342499392521d6a4c8c5a10cf1263e0be8134931b1e0441e8736931701b4216872110561ee22a6c4330a9926261ed84a0930f14e424f498189aa26024c2c5450d99260e35286ca930314dc24f497f8bce1a1a4bec93107851fae3f687ea92f71e6c1e1497988ea12ca4bbc6df12cb259441d4803904e200a4bac3f909451e2e388878a92e714540cd857892e320f441d496f8d5619e24b6c5450d9d25ae4208785904e1e124b4c4770cf1259e10e85c692cb20f43cc477f8e221dfa4b1c475095d25863bb88310e71207633686bf103a20f4416495f927a1df24aec5210d7d256e0de807492b30cdc3434957903a19b24aac1e30b75254e28186ba92a3018c14747298f5e1c1603687050e51253e0318074929b146c2bc494b83de0bfa4a4c1fb05fd251e172894583ea0bfa4a1c1a1077d250617286c1060224fe4838832927b1c3c3eb493b85ca0c0249cc28f05160754134493792620efa49ac1a1077e24ce35f89318f3620be418882e925f131c344492d866624ae26d8688900320f44004929907a1e02493c00f0466028c1924925904e1e72491c13d0276248602a811d0236247e003806d0dee20ac39046fb800e1be637d86f8923b16b448dc77b1233206c3fd491785ca0bfa48ac2e305fd244e23d84b692230b8c18047a38e221e8a487c52f0a8210d23e8c8310fa1243603780710765242e003842d0df220943dd49098a6e1b222a7c4330a9d241e3848778920b1a6435e490390621dda1a4c35f06920a2a0d5c1b9035601d2480c36503760f5247fc5330a8e10d247ec3f10939) (q (ReplayFast.packedGroup 6 0x24862678a548f6b178c1ef8a64806f00dc45a43418bda175219fc8230605015e01f819f021500de59a8857006e236c1c38a530d9a0dbc1758b3d0efa1fac461836706d2015c136833f068223922c9c2530b2607421a0c4cd16490cfe0f782eb167a1df449e874d0e7a1dd43c680c3097a065c28a8aa9020a04ec2478039007e0c2c1a0833f0cce0742136c36910d9015e44d885d0dde15444fc8891097a065c28a8578806f230c3da88db14a61b2430a86cd06d20d9c17580c3167a1dd43be877b12521e3439e893d0eda00dc0f789fb10da015c592826d0cb220943ab82151242014e162805304ed248607480e71656015448f426d8eda0d141a1811b023a094c49082c504da2cae266891f0072008c1f084cf11912c9659588e49243185413b80531241015e59e80c3032e145402b4b15899a2caa01bc89b10ba00dc44888e9899a2c5201bca35112a12f44928197111a133c2f680368f6b236c34f867d05d62c9459e87750efa24a43c689710e7a24f437086df112e19f43ab8219140e03a407382eb146a1a7c3698a0d068a095432387b509da1f8c3a28557024a12f42b5819711d12796316863513ca1b325a1c4cf11712d0631a89238c5a10d202bc77d0e9a1dd43c6813b027a046c08f805300ae1c1449187c104a61a841a14b2586ce2c9259ac8f7166a22d259fca5313f12cd61718371166a2cfc5a08b3d1296223a5a0c37112061e6c5698896967f212459dcad30f36240c4a54b3585c6215c59a8b3b167a219405d8300967b030c1804b3b86e2240c3cd8a7794ee21b23b4c1250ed2095a59cc5ed14c52cde03688170c8d2cd61b58b249667180c598c007165f1dac12b4b2d84aa242a595c5830abe23e2594c125134203aa569c2c30779109e1c3867d05d6281c5918312884b102c21240378816042c082803701ca109c4e483db08da1242474c0bd0216041401c803f11d214545918ad3062523a64748b2314052c9e19d8688964b1b3436886a70d5218d421a4b238432085454c438387c212521a0ca9907060d02590c72908112c7e30a85ac8a3f179c2cb85bd0b7613c622883fc8683039c05e82eb0e062a641288341068613c433186a1091e147c3e04b1d83e2092a501c67d062527ee175821904a20c4c32c83429397146c0cd813a935b0d7c031828492a319c424f483d86be2542418c64b0b3a184a196c39306b20cb41e789bf01e62c6a415c3f9006618dc147482984c21d0c21a482788ca025a412c2e30f7e0c04411c9030f05208635a8500903f166433c481b85e20ea44e5427d84fe09f401a481585ce0ba437d481388aa114425143a782520e9c1a6480585e20ea43f9c6b1069d1fc635889ac8fdb0d6416882d90fcb26dc03a812906991f6e17b83548f9b19c425047cb8cee128a3e4c85b03ea21a23dfc2e306291d5e1718312826704cc00741ff8de61bec3ab87bb0c3a07fa3cbc35f14051c0e3cb87028e8f1e5c3a347358f2e1cd238ec7970e3910b63f2842c80db1f9403640078fca001a37ec8150df91ed640a88128f6720543e44595904a1652239c82508e51d6641287588e63209439847ad904a1eb2391c82b0e451e9641589fa8def20ac37b471990561c62340c8290d011c2e414870a8ec71e943b1476f8f4a1dba3c7c8270f651c9e41887268ee320c43c747558fda1ed2152c81b0549022640d80888047206c011472b90362012279c83d09e5074641e81d08d03208c340466d904219b2393c81f0cd916563f985948e471fc42ca44f38fb613ca239c7cb08e51c7e3e68472885b1efc21642a58ee20a920e8c75503a10226395808880db1c9c036470b8e3e01b2380c72300d9008e3858022800f1c0400346fd8dfa001a381c703000d280e1788a02924b12ec4924a878a6a2a1a58dc2f10645071e26781c6947b18b451e43a585e20e92503c2eb140d2b261588ac89633119403a4b178b16171a58ac55f0b050d4e1a9806c942f03ac397c007142e1cba566c52115992c4e17482e703e61bea37bc6f7000d2c4610e8248961f03942594b0d84c60a1a585c9190b651e4e3d287928f1b20f43c649b5812226d2584c6b506a1255e41e8956960f04941a34b0584c20d3a3a1c6b3069d1be609280070df21d0a3dcc42d0c8e1ee4415880e960703ec1914b018ce61bba57fc4f909ea1bba4d9c9b30601115e22a845705152bf649f830695f703dc25a4af985e22bd61af8af495ef0bc457ac6b304ca0d3a579c1f511d92bc635986050dd92bbe242848c8ea301b438f88290ea12bb632586ec959b03245664aeb8d261afa392c40b09690d4e40a8724869b0d4c339834c95d307d44494ae785c628d2572c4f909f60d42571c30315c31d8412344858cce12142d747798d261de256fc6410dbd2b7627b84f5095d0e6e1ce839b00e92b6e0fd81ef10f92b66171894a935f0b6c4d74ad7875e0ec403a454f8862153a56ac6bf0cc61232569c65d091d2b4630f88ec959f197c32e8ab2959b1de41804a1381ca12c23bcc77914261afa565c0e50aa212c2564c60f04cd2b1e100826105092b1613081e095870b941824ac18d261b8255fc0630362056a379c8290de6001a3d4c8250f511c564128714957b167c33c42278656089a55dc47b0ad12ae616a83d0956f13342584ab5898e12c2559c3011563257c2474aaf8a361afa556c0bb154d) (ReplayFast.packedGroup 6 0x1cfa61ac77f060d038e1d0865281bf037c00480e285b706dc16d83d8931b0c5c4c681069867179c52c4c3189ba2a12617c4d50d0930b60618824985707ec1834c2988ea1272585cb0b0ef529c63868a708ffb030c3fe4c278dbe198c5244c2592ae1dd2611c4930cce16ba610c5f314b1307e2f885b8983b11d433c4c1b8d4a19e260cc5370d99305e3148b98982b165c2eb4a7b94f60f0a609c677093d30461bd8c0f83220efa606c31706261bf40b5873301d5302e4af8300981306845544c0792621af2602c4c712c5300615982b50dd9277e1568c00802f02fc00b810b0e72240c3e883030042292200bc0170032277a582c2f71609300e17c812b06a130060ed826697ff0cbc3444bfd85c60df418a46e592061f4437247fd83ea1ff4334866713bf277c1814bfb827604f40b3805b0e321c825fcc4070f5a1eea3fec1f50ff91ca62e385c504361ca25fbc73d0fd6041456585788e531ca42034bf5893a127c5f9c03107fd2c662c185890ac62c623e6c7cd089e25425e5c61917952fc617982f5001d193632686ec97df252c0f7877b0e1a28aa5f6cbe30c3e2fae48c88350d792fa649f82fe97cf2ddc5f2c93f13892f8e30f8b5a97c3175c2e982b5046116ae2d5866709192f7e1a2809d17bb0d0c1a285ff024a1d1c3e04bdb817a065452844f18bce13c25ecc5f1153913c62cb85d70ba6193c118800b03a62d3427885bc97af03e423e89c88313046c0c4813a97ab0cbc1cf83d297a712f454f49358a2624d25e8c40b11912f3e161897c979b11c42484bc397662f0a5e5c58d16b52f260af816d0af105761ba815d077d0a861508297048d05760ae8344978f057c0834bc5852e1ee2521c2eb14850e1617580e907092c1e3358471160d132e2af84ca97872f044c5818d07020efa5e0c2c106fe0ef25dfc7650e412ef62cf822d0ba92eee1a2829b04ad2ee60768108976f0bac51a42cd8ee60b325dac625085a202a5d9c2c9033a0f0a5d8c18f01d204223dec3cf160626fa292c7bd0a492ebe0b28344975b011420c41e98b1e07a2265c4cb0b052eae23d867896470c4c5918314975306743804ba7880e17225d2c03903ee092a5d1c18d077d0e161c28314974315443704b9f8d4e1aa45cecb9911d90b16162824a973700fc0c9810a973318bc21a438d871e0e343904b97902a1eea0f4c1e90b592e5617382e903e61bec5b04b93807e06740854b9183360efa5c7c37715a51f7631888ec887f123c21f84908a4f1bfc3ee8526971b06341ba83be971703b40834b8985820dcc1de4b878c621b3a5c2c7df0aad2e0e238872f8e5e03b25c0c16102c61b820d3c751034d286634f855514312dfe01b888096fb030c4f24b7b8c2a1b225bcc36910b500de01b88f694cb13745324b7785ca2cf23acc5f1099e1a2a111c75904452d962378505091d28661c586e0911301cc03782de806f00dc46d470793320bfa15ec0bb032a1c1a01bc03710ae222450c8b6511860af45bac1ef112d0af615e88b48ffb16bc3ff87fd0efe24f4181866b14910af615e88ab065e234e2678688857b0b9459e87750f1a1df439e877b0e1a0af448c893d0186233c46988ec857b0b942ed80c30be2179c4558897119e23cc1978045097e29441258249020e021415d82bd0426085c072815f07b20f5c192872106d20dbc1cf82f505e621b447c800f0d3e00441a2811d0ded2dce13b827300b209545b8c6f50e2d2d9646188af1155286646183671156255619788b187b20f4c1ce89be915f0cbc3434889911222bc45882c3112d234e25f87b49163030c4588ae90f2a240c3cd8b65077a06841b788d306ee22d2469cae90f2a1dec38685db0496011448c8a530d92185446985ed11da286447948d395d21e543bd870d11a627e45b848b18bb617c445a8897119e24ec16181ef008a1d82457c0c3115e22c44aa86c914a6279445a4b158f2a258452849e592760ddc5b549558bb6030c30a88b511da24ec0fa877d0ef61cf448c8a510b5a233c2c588b38bda23ca457c0c30be218c445a88cf0da20b9402284bf06d62a9c0ca886c9113030c4aa88af058622cc4448ae9112624ec3be877b0d0a24f448c84b90f6a133c44648b3916222d4061893b0efa1cf45288685099e233a458c195116229dc36848b194ee2792457c95501862d940d08195162a22cc45881f50d0a13743ca88af0ef601142f1870d04952c56061893b0ef6240c386879b077a0ddc52986cd14ee1a142678b1516e12ba60f78ae896e3224447088c903de01142f1824a94ef0dac436495592aa0b0c44b86310d9219bc2dd81e30f2a240c3cd88b50c621b44364836b14a60ddc53b4955818625540d08b7114b222c25b8c0c31276240c3cd83bd06de0ddc5b7ca5316db23944fc88f896cb1c1c45981f512f51d863b0824a92ab1c1c5b286310d9225ec33789548e0f1c1c49d4b6b93320efa5a9cb5309652da62e28b678e561dea5b2c88916c707bc4bd4b6186fe0e043804b5f8b16177c2d64b5d88be1bd43e14b5b83e216b25acc0e5020d2d5e302865296ab06840ca886696a703ec2b484ae96a312f405e8515091d2d3e1598232969b165c2f385ba9697174c2eb82b50ca92d261ed85ae968f02e4065890a968b0f7c2d74b358a0a14443e04b2b899e29962f6868a806f00dc47b49fb8cfe08742ef858b0b91))) (q (ReplayFast.packedGroup 6 0xb946794d4d8dc20a8c36e4d4b833e00fc0844d4980da205a6a3c61f07be16aa549c7d115251f6e35987da9a8b0be40074d43927e1b026a0c6b5025e0d423a1c60b0e8534fe0db806102b534f629986cc91fb136447e4d3b86a61ccc07648f191e20df44534d3990a623bc43e81010d7d00e6178847512f230145a98a0f0d6a25a427a835703be3412000c001007202fc07681029a6f1dfc6374d358c3a34ce28b86c29a631a4c6658a150d7e1874283898a9a5f240c417830705fe31b467c4d2d83e6079c37d47518ea20692695c6730cee1bac2e784ae9a530dbc1b886ef0d6222d2401c58b0cfa08742ef85c9100e200c3c58841141628d2562c2f70b3e08045624d2799de127a58ec5e31639349623a896318aa0604675800901f92d9e2ef8b6697fb19f45fe4b678b1619fc10e8a9716ce1722691c12f02b13486359860b06ad347e09788209a3b294c683c52f0d912c1e0388d06930311bc583482b87ee20aa071c6af01c518fe23a89808c7318e4218863e97df0b8c5f74b078cc62c1a415c02d1055038e21980e29a0b19d46824c578016315a3f2c35b0fc920a617b88288b270bbc2c949278012249a586c62b161929ce2ee8a7299130cc46444d1b9682225a4f8c06f13e11f763ee889690631ab44184cd18d663342586c205161934660ad815500ca04ac0074d1783461c02413c063104d34560ed8232867f0b8c061833f062d344e4ab87f4931302cc4c44d1184ca0d52687c62d0d951c4e38987569a1b1fec3604d0b927e1b0a684c3e303fa16ba683c653081a11942c385810372153a55dc58b0bba16b20c1c183157530561c982f106412fe62a98bf88bd717ac60a426984d20a22581c39b160601d2682c49d093e00c4051800e9a070da42a386d095730d9c55c4d01980a2d4c21784f517e90b4e1e883d305a632f267fc0bd14cd33f615f86a0896f11f407c84b6968b17742c58b4488bb11740d1857e99f70d7c095815899f3332c6404cf78d620ea43764cf587b20f441d08cbc8b571b04419870f0ff216aa679c1fb060933c632c86bc95ab1f444178ad499df150c676c531086933ae250849f089e0ffa306c60d0cf133a6307835699cf18542dc446b889a11aa672c6991169338e28186cc880711442014ce1879e0ae465e4cdf8c3a1f0266ec39307a11a861a9874513160494350834499b706846694cd9817e00ec0854b6b81ae32e25a5cb6b060d1ff625f85e30ff90846004800d0421174e06480bb10a1082e3498aae8407082c101800e815f0bc42cb85e70bae2d2c2e9822d0d6618143078679169a16e41ab80af19af00cc0074cd588ea130c29b8bf48e5b05c43964cd3808a13040854cd18d6a10d2159c2af056607824c1c63113052eae3578baa999f221c0f78872999b2a6c35d4ccb8d2a185c35e44c981ee13244bc4c838a1e320a664c64f07421bb24ebc49f093a02cc1ed89d682df0a542bf8579010e05bc3804cc78abe12ba14bc2970526171a662c0b70601330e17f86690b5d33060f686fa997f07d42d94cbd836e06a403a4173873e0f4c1e881730f6d038e27a8aff01c61baa65dc4c70d1532e623a84c7093d32de34a861b0d7932d60d083c299671a14658c5ef0bea1032657c1bb07b132b628984bd156132ae3fd8a14995302fc05a86f692cb2b044b28942994f17d43424ca58a0e145c3d24ca38432085448f4ca183ce0bfa64fc18101f9327635d893f152d31c61808c710d7d326e4948801062e17240728405096505fe2af84af096a19c423e80fd02fe1bba64cc1a1097a144c2bc4c9788ea131c602897918aa060424f8c9589ea15a2649c50b131532460598102991f31fc41c86be991b08741be867d0d260b8c3ab8c7f0f0620e442189030d7a1afc36f8ac11876252c222864309ce2ed263fc2e30f461dfc3c58c7f0779322e2f9868a991317bc3454c878672319a642c50719071a5c35f4c818d7e1af422285070f7531fe189823705fd31f633e869305c631fc189823705fe1dd44838971106631f263fc6930f061e14417884118fb1afc2b78ac098f713443424c79877a0f0c60883790346262a63bc5e70d1531d616481a3078531ce05d8195151b2a341834c718166140c24f4c6f860e0bfc636c0bf102931ae39087010dee205405a830096030cbc497417382e605dc5804c698662319e2f9868698cb0cc46204ab181862ac441c88330efe1c3c4d94ab18186281435f8b3d0cc62ac23fec3df0ff9318e0fa85b314122faa630c0b3060d317e1bf8381131531764b88ac097ef1dfc17f4a41877e2904084483797ee20da35bc42f0862167c35b867896270c04589830698b71e6c332890305fd2e064178a14820320b441c89710f461dfc5d98bc118ba07cc0f381010602197c40a870116c22e041df4101816a040437d8c5a98bb0c1c17f80bf0202205462dcb61077d2c06580832298b3162c5f64c578b3616f42dd862f07f9315625984af0302028c07e4adf92e22b7a61ecc3d1285314e267840c98a3165c2188629169a310e62185b8989f1c2c38b8058989b1a6c34e898a989714bc24f496181762582624c6670b612c560618b14988f02ec39f4c458c2a2d7e0fa8b5e968f14142888b46988700cc1fe4c418bde1a1a61fc4e314a930f64cc830098770b8c4a24c398d5214bc3664c3789b22a124b0c30712c2) (q (ReplayFast.packedGroup 6 0x764005800d19c20ae43f28cbd012e056c08880e0840308ac1af826105060aa41558311136a0cb410082cf051a04a46c2432d8552220218cc99912210c46563888085570aa41af826105060d340948310855336041af82ab05522c143588d76855708d46c081d906be002c4fb8261050635c414582850c2a078c6b6834b11d90aa611a835f001627dc13082831ae20aec154828d0c2a23b447988ab1afa29d2154c2bb06de0d7c00589f704c20a0c6b881e3065908ae1af800b13ee09841418d71086a20a42d086b306de0aac146828b0c26078c15d82a9063208ac32b8805065b23cc455893311d908ae155826106be002c4fb84350fb604a41158d8a863309841af800b13ee10d43ed812905060c4616788808557002c4fb843506be0a0c13087db02520b3c44082ab1b0235c4476861503b2013c6b688f306962d7c40287f91a9e23e2155c00b13ee10d41af828304c21f6c09482cf1ae235f2140c1f511d5089618c865f062106c614281e1054e0b7a027c22b009e167c6c0835f001627dc13082831ae20bdc19681b103c607d414688bf114e18541718225050106c61af800b13ee09841418d71036223b2112c36f11e21ac458241b185ee0d7c130800b13ee0a0c6b881d91b02013c1158225065a0aac30a834b0bb635ac46d88ab1876241c41986bd0d86285434885030a2623e41a788e5153a0eac26e81b116310d2e6b78c63068230ec183848b11450d063bd8907123220cc51842ab850609841af828d03a60aaa196c22511010a0614281e10576084c1de87990f3624a44178cf1062508ae1af826104560bdc2cf822d03c20a0400589f7050635c41128881055623b2115c32d0456061c130828306be002c4fb82f7045a07646b88a3911b6089413082f70b3e08b40f081e311022b144298b1511950cb62cf822d12ed08ae130828306be0a2c116859f1b021ae40ec800b13ee08ac22b8403086a1acc3028797177a17641968421104d0cb617b8225045a07641158a39065a0d0443c80c3108d0d06141835f001627dc1308d7103b20bdc1168457051610d43028340865b08941af800b13ee09841418d71051608ac22b84350c0a0bdc2cf822d03c207646c0850303c60cb41a0c8ed1b1a236a196c87d10f221dc1ef870884570d7c00582f7045a0a0c0ec800d02b628e4070404f83b20a0c130800b13ee0d7c00687ed009e08ac1c9832d1052038422b815a84570bdc130828306be002c0ec8d81044a1fb4142846b0a92013c0f1828b0c2a003464e822b10e632bc19b8a9501c2241c0ad883312a508ae64e82f704c20a0c1af800b13ee35c40ec8d810fda0a142358549009e078c145861504561fcc2cf800d195e240419b80e102b60544281834b14220d046a18a951aa2229a6c4c7fd11413276130835f03b21fb423588db0186327442b454986be1fcc2a44c9d866e32ba235c35f04c20bdc3f98d8108d6152634988f888d7013c0ec800b001a09841af82830fda27dc6c086b90806056c070832d016608946b8828b0c2a22ac47688db110223942898c9c8807115c2a4404f86be002c4fb82610fda08941418d7103b20a2c20181bb036606dc235804f11da236c44088570ffa109446749778bda102c2eb42ab83b20d7c130828303c60a2c3f68d8904c2201415d82f711b6230c47c8d8d0c820aac57b836f077a25dc3834d8d977a17b44678a390ffa215a6c4c26105060d7c14587ed05760bdc46188ab1b121ac41a7836f1ac5362e130828306be0a2c00589f7086a20a441887cc9b13230c45588f906fa358a56fcadf0ee9360600589f71b022d0447b4d87865e30526c2c45502ad36066c088f69b0724a44b88bfd0cab2b2c37042ab855619526c0c35f0d561b2a562c8570ffa233a212c4cf084928e61998a38926728b44c98ae685af23e4349893307790a0e00589f706be019c1418828844b089456242cf958e0b5c1674d7f85160a1430a81e30b5935f657988809af7150c22c4d798d5626120d8c3ad075206c419d4d7791f2230c6bac8f31ae732344554d71840a0acc1464d6f8d8620e43bf82ff05c62a8445343b785c622aa0ecc475098e0762159c62b1add0a0e130800b13ee0d7c17b806700c610d44db83ad0b421f6c359817b0f2e0edc15982b70506184a6b7c6330869076600589f705ee07644d684350b421acc33c47cd85521f326b6c88111da35a62ef88f28f9b1fb41db4145893a051425041d984c2002c4fb835f05ee1f340ec82050b360acc6b483f5086a18ac3ed828d02f6253a6b4c59b040a12742df85430c5610d20ecc7cd04c2002c4fb835f19d6076424e8543028a1f6c21a41d984c20d7c17b800b07fe1144227845315060a2c0ec89b502ae0d2c33c47cd84c2002c4fb835f160a20a43e6854300ce02cc06b849d08a20fd4541828b03c6080415d88811ad235ae47685e3119d35a642b88cf008a1d8418349ad87da150c24e422b83a6076c11589ad0fc9359e1f980db0941359605d819512f5358e1de8999187535863528d5f8d9611543664ca99a96041c65487209abb0e1c5014b7990f6220c28a8b789ab7240c4178a0506011536218854c9ab3031440a49f786be04bc35a89db13ed355e061848e8fe70e643f94395872a0d326aac0b319712f9e2898be69aa7241c41989c69aa3212c45087fd1145353e4198a1499e7) (ReplayFast.packedGroup 6 0x11d46b389791976003c18f859f0bad001e00388f6815f102c63b8a37063602ba003c0070cf60ed447945d18166030c19643b5876a00042008c29132a23b433d82390af5100626688e4876b000432e865f07b60ed425c84cd098e235452483fb8fb21dfc59e43b580020ee411a867d01fe0ed4452833b15210ed600083b511ca11fc59c899507f611244e885890d56061c5be88b4876b000407f83b511ca2ce44ca88db0c7e3354018845113a22a1c06e81490da10ed600083b90da603fc472847d01f212cc5eb84b105ea00242b08a59132a17442e6840107fe0ca433c863f08921aac06983b513a5001e00384b90a06000432e865f099a131c46a80c3156500e626688e6800f001c47b85030a6e19ec01c857b8d0a0a96479825b8bda233a01cc039132a23b411cc7fd11b500e646c80c3097e2b3a003c8e50003001c25e88db0472001c25e84c1097215ac33e867b0da600e42818001054a11d412d42a5886614bc3f2425b92660a942a288f504b62342000c1a10cbe02ec61e86d900020c041bf81ef03e61df4483874d0fd61e7409e857b176610f45fd40018cbe02ec61e86d90702001c26081a10cfa0c0c429877d05860b2439e874d0fd604f42bd843d08be1f1c3e287310e32000402d42a5926621ac431825b88162d4a01cc67b0cfa15ac00384b9098208e40d080ff0cb611d424f80390166228446688d113ca22d417886ab0cf2165c4658d6b03ea275a01cc67b0da623f424e849f07b60fb405989e5116a334412d89c908162cac64b831d0071096e32d865f050223d447583030ef624645bd85b08473001c25e84c1097206842b5867d0cf61b4c07f823904b6140c28b8507054a241c3ce88330e122ecc5e08943116a0dbc1c086d70e2b332c4c546fd99721bce06980db001d1b5e45388eb11ae232c2058038854b197c17f830103ea0a9212dc6b9046a196432f86bf1a7220e40fa8bf68473001c25e84c10cf6196411c88d9119a040423a8aeb0a0623f211cc00709722652003c1a10cf603fc32c865f1052078c0fa80070472096c36b897d078618543cd8903060202cc1528b4d06591b5e11c8007105207bc0fa81a10cf61b5c47a8895065a02cc4f288b506c21c5236bc829046a35f40f781f503c62d34214c7dd11ed096e41480070472090412d80b31972236a196ccb911b10a960598cb90659096e0d0865f154d08e6414865f0472090460442398cbe32d43cd89031679001e28180071052068432f80bb0471001e28188290342197c0038239954e0c041208900800f20a40f981e712a6068433e80b5000e250c1e183810db209042bc87ef0e221cbc084400783ce07cc0f7867d0f361e743cf87a112061cec3f5857f0af21bcc00386fd0db21b5c2aa87c30ed61ccc0768d4b021231ac02282390482117c152842904b5254e0d086590cbe27941bb8709016a1e643d0878d0fd60d142bc84ed0dfa15543a28124905306844148852926722b4451854510bd24063be89070fd61e742bc86d90781214e32f87078e0e0f0a414c8290342197c17f877d120e1fac3ce89430db210ee2bc843b0af920a616482c1034219f432f82ff0efa241c39e87eb0f3a250c1c086d916c21c2c2be87310f86117c6698045016a2ee2413c6ab0d9d1f9646e8cef10dd1f6e35586cc8e2b1aac3ee86ce8e130ddc1df465785e20c92328c59f0cea102c26289c912c62d4c27a8d048bb30f7c524454986621a2a245c35d0d95093e1ae8d8707261a1c12783d088d702d405f870288af140c55244219ab20c1a118c50315d507462c781d083b7076c118440383de0c1a023c0470e2a1c021d3c2c319690d2e0d18704844b087411242db85d63572169c1f504910b3e04c831685570b8c1be8a0285530bb4073831685070cbc66e422b83ea2d7c48d8916839307d43eb8b5e83630d6c16d89b705a504461de8931138d0416027804c81c305ac082404d9b020d7c130804d100a0a0c11583a70862194408882ab05520dbc5828691001627dc6b882cf086e076417b80e1039214f422a828d03a60c84199831081c309841af800b0506013440283a7059e08ac15581d90862194408882a906de2c1433782f7001a078c14681b108aa02440ad80e1066603dc58d41c9857635b444088c3039223b446d88f906fe0e041a5840312f60f0c53d80b3002a02e43cd815b0df620bc0da8cf911c9100e0c3815b01660c1c3bd890706821c34419861704961afc03f8c928697002c00680e10696061c0ad434b918625ec1e1879b12061fdc41782ff0d7e19a419685af0916236a196c8d70186214a155c35f04c20a0c115804d074e0aa41b78431100a19446c081d905ee0a1422b81d306420ca415c80750556056c55f81ab0623236c42b82d7995a2392155c00b001a043407042a986be0a0c130804d074e0b3c402822b086e10c46c081d9001627dc6b8865102220d7c6be82a90c2a0a2c15d88c311da236c16b86170a161eec1de879b12060bfc18380cb10290aa644088ed11e623e4100ccab16bd04461c98110809b08ac21881d906be002c4fb8261050635c417b800d04021fb43f98ac705160a1422b8615089a078c328811106de26dc0db809702b602cc070804d115622046b688ed152e1dd43bd892912322b9c2d988d907be2332088c26106be0a0c3f6828503a608ac145844d08ae)))) (q (q (ReplayFast.packedGroup 6 0x2afc59e877d127a29241ed85b90446197c59e890710660bf630a8cf084470cbc18488c30b2e1a0c32e84b90cbe2cf43be893d14920f6c2dc86150b7a078c061843f0ef61db4386873d0b8216945c982fd08520b0c1398277003a233c0228bdb048a016414c81cf04461c6a17ec0c30cbe2cf43be84b90c2a197449e843f14921dec3b685c10b4a00042078429058609dc00e83eb0d021e9a07dc1090cba197c34280fb05fa21e44398b3d0cfe1df443f893d0ba2052c31242fd81fe03ec19d83b9154a03ec07f833b05fa1a14084859885fb0ee4084880d01fe197432f8a55132a103453a817f008a05340618b3d097e1df4559873d127a140c08380e5096611ec0e0828117a628e433f88e2850323d433f88ac8383305c4e6414d914619fc46c40fb8d0a042419780fb117621d40a688bf0ffa22e42f68aa4829b197c084832f11762cf43be893d0e7a030c184880d01fe29544ca840d14ea2abc52886510dae061c0cb85030a2600dc43088c50d6227b207dc0fb1101052e25f85d881f71a14084880d01fe197c50182fd0d722b1446d8cad167a1dec48c80fb081a2abc14088e081f71ae419785db0cb623b41888be30abe225c557841f0b02161c56386710d5a2adc07d831d0de2194c3db8b07056207040a6814b1afd2b1e2af89f90dd62c1c56b4ac581fe197c52a840d0622236c46780c3167a157c02284bf0efa12d439e8b58955f157c25784b50ce20c744fc42fd8d0a280c2ed880d155e2afc32f8b3d0ef624643be893d0e9a030c32e865b11e623dc4768d7d03921a942d7861507ca27342818d57097a23942af89f90a7e1bac1b783a9075e21b445a8653032a0bf409d81890bf20b24160811f13152afe08488da955f0424406865d0cbe295446d88cf018612fc5598045154e140c604818711d22392556c36b1335280e08485e70b3317b4080410981fe042419884c714050426263859902112aae19788aa82130424552c985065e230a54ec8eb0cfe229a53ac8b9119a0cbc33f88a08b331a142ed8109101a03fc32d865f0bce17b446188ed1afa2204467832f05fe011445589f70efa1dec23a831f0b9e1cf4386891905a616bc18783db094202cc08384c111ca157c29a85290b321baa508c5370f891b5e45e832f1149042626381090662273a2ccc6ad0869042608486850bb6166432c865f11da22046be82ff120e20cc35f85030dad04263428599101a17cc52a899511021034467804508ea25e425780e50abe23940d084c102121ce432c865f120620bc63845998b320cc426389cf8d0a17bc4c2c8ab0cfe23ca2ccc8f70b32131c40686a50cbe1a144e789850d4a1a144e785db0ef6246432d88e511da35f458f8908939f239429b89090b6e30a22ccc4c70b31261618082ff017628422ccc3b901fe0cec406865f0d0a261418082ff016602ec0f185991421261600086850bb6203435281a10efa1dec483874d0fd624643ce83c3077e0dbc14a86ef0aa2273c44082c317661a9432d88ed1afa225c2d685af130a1854220886d0d9202ec2818bfb003a04f24e7c1a114aa220446782c30982225c2bc8503139d28e60bf88a4942327744c287c894071a142f985ef0bea10344fbc4751a4a12ca4c2c6a506d626124eecadb15d221c22ccc6a513ba243c31489f70b32207c2df82f305ea0fe400749f78cea125c2df49dd894a26d62db86c89343315465c4977993e12ba4b1c31111ed254e6be82fe92670d8c18680e901ce22d467e83ba923b1964557490188ea23f2473c91d05fd230644f867f1181225642f867f10d5214e50784b09053036c1fb84a4901b000447c47ef95ca10d23f2c3631af11f1e24e8031093d1f1624e849f13a22fca000c67d115619ec4798c65000222023bcc4bd097e232236cc65f01862774328c65d097e355a312c5ef0bce21f22e8c5ef0bda21da248c77905fd0c7e26384750cb6197c65c849d01660f6c4dd42398ca2102c18f40018472000433e88c3160222aa18fc979063e175a1dac28111dd0cb623d8d1e8473000411c88c28637030c2898ace847319ec33e8238850307d432e865f01861ff418188d111921df449e8bd2847323cc59c88ab065e25fc080c8ed0472233a003c09d024a26840764001800e000433e867b0cbe0c6c2078045076a11fc24888a911c610342668475144225e407280f90502169408085d1065a30a41808aab00620fd40078907033a06345f8859b086a1e7441986790bf21acc5e08a1515d622d43828445171e203431241018cf6000424888e3076a0c6c02280070cb2197c28185390d7e21ac080819515590a0633d84750cb6197c14088eb05fe178c48389d7106608c2248c0010922179c47283b509aa197c36c890715e60bfa36cc31b081e35ac1da800710662bac28188ed0daf196c0fa84e588ea275a248c781076b0c6c0038001076a139446a87fd09222382272c6d709c912462cb85e709211b5e11c831a89cb133447689950769124632e865f01862cf425f877d120e24f44198491142a0f6c67343b58cf623ca18dc67b11e6000418d83b5099a30c44ca88ca876b232447084cf13290c6e00380010cfa1b4c32f81f505fe241c3ce8833142a2bac665861d063622944648bd11786133c272850b16a611d446a431b899a2bac33e88ab119e2f0c5eb85ed0816142c64188db10da) (q (ReplayFast.packedGroup 6 0x306a340c3610d95070642d81c110e119461fa89850ca20ed232ec91d0d7e21b4281851316d6236a328c5ed18f5189635286ec8bd732c434645d986661a222e8c81f044d16661998a5a89e3196c32f89c2822f0354024c049022d130e1fa88f90cfa22aa214c4e106621a221fdc5fb17890fd61fa868909a20ed21fac333076b000442b431b8aca1bba186c18d18d5001e0b2800685fb315425042a788ea13144d64281898630a4113c3f50869088e2a0862f1399080e2cd867882e7150c414414d85e227aa084c34105fd038e1b58b86815b1334663401791da052c46740018002005c3448203015a042453084c7061a2a4445e88e30cfe22941138c6705f902b605681090406005c34484b90cba197c071892f02e6088c0a6822718ce236c0618acf167a144c3be88ef127a052a113c39f085219cc3568323064212ac37882b50ca50536140831b0299088e462831b117505ce00088fb0636237a071c4b9098e133c468831b118d02b6084856b002e1a24000865d14a620340568c6701c60a9c49782230efa24f40b98369044e05340a58a9c844f0e7c4de86ef09561594113865308620c3e302854b139905ce0008a530972197436681730a06355c0a642a781c62034056801718ce080c32e88bf125e22ec187822281c7203405680170d0e17d408482030d1212e445c84c7054d02b61da880d0002294c08480170d1212e41fd80ad01c60da4214814d112a030c28a8ace88530e7c37784ab06460c9c1798c0104650fee1da880d0212005c34484b9098e133c153c8cd118e19fc0618acf11421454153836910c50ed60008a530d72080c00b8689097203fc32f8875125e133c45d88b901862b3c02285030a2a2aa43668861030e0d8c01b42a7873e2f541e8809102e619cc19082a7160505ce0b989bc81c7038c20780170bee1a1a071c00114a61b342818d5f0d96005c633899b0c520ed40718434876b000444288df113607bc36c430f92be052a17ec65d0cbe23541fd82fc8407005c344820308010c3626784cd11910bf646a814b11c1093646a853f10c9080e07f856b015a258c10180170d0e17d405688cf101a319c32e82230efa24f4476814b11b5088e352865f167a0c0417f88d7017607ec432888f06d61b2c6b081c10d99080e08480170d0e080c11185f684870efc697879a8447005c46942038342005c343865f0be224bc44088db119e011455441c18a66248a084c0170d0e17bc4bf85ed015a040444040ad802e24ba01cc5ef11e5005e07f865d0cbe203400b8331157e030c59e877d127a00e45e980fb015a005c1988abf0cba030c32f8b3d0efa24f401c8bd301f6241c4198685097229241ed8a59114a232433f814b11c623842cb82fd0b7100e632f8abf167a1df449e80170662203407f865d038203ec01c80ad8d0617cc2f78a9d081a052c51c867f119900e600b8331038203ec32f8abf167a1df449e80c30212203432e868509722acc524850307b6296401c88a51192273433f814b11c623842cb8c510b7a093410185eb08fa12a405641c1802e0cc40e08683139d070600b8331101a0cd432f8abf0cba030c25e8ab30a0603ec34281c118a60a0435289cd0d9a230432e865f167a1df449e8b51112a0dac06184bd16ca10fc39e89070f3a1dd43c68a6f03420394111814b153a18a431784350aca244a0e0c109002e203419a865f157e2cf432e877d127a2d4406184bd1566140c07d8a4907b60704462886111721a944e6814b117e165c628862f0b7a10d4101856508f604b428041c18d0a005c198880d0cbe2afc59e865d0efa24f45a880c3097a2acc28180fb14920f6c5b2843f0e7a29bc0d08c090382090c477814b11a1090e32f8b3d120e1e743be893d0eea1e3432e86a50d9a29dc111814b0082229c449893310d1088e32f88a110c62234074830d01ce0d8c1dd88b5057e0b1c35041c18b2e16f42dc824d040617ac2ea847d0952192c47b80ad8d4a18bc60d8435015a140207dc5f514c5005e084880d01fe197432f80fb09721a0c00b833b038221e452c80c3156621ec281851311062de44f441c181f612e432e865f0486030c59e877d127a070454f830e8383090c0e080fb0d06133c52c8222861f090c06180fb0972197c59e877d127a19745598503038203fc00b833b0d0620342b58b5114c60ed4352826d0d99090e0e0801701f61a0c25c81091146235c0fa8c3b0efa1dec52c8a630e7a1c3446a88c7008a178c5d8824904320c3c10a8ca8838303fc00b833b01f61a0c25c8109101a197432f8243029a030c5598a590a060704140851307d7238c33f88a483830fac2b281c0848703ec34184b90cba197c2cb8abf167a1df4483893d106629241ed85b90c2a33c407d865d157e12e432f80c31566140c07f801706760424406824309e212a447b83eb8d4a1b341e286ee8487133c07d422391c21ff446440179102088c19780fb157e005c45f87fd1685005e07d82230212005c07f831109ba040200bcabf01f6088c40684010186197c59e877d0e7a12e45c9865d127a10fc3bd89190eda2acc28181a118122d445b280170cb623b447b8d7d10da1a944e686cd0c2a0dac1b185ad112e22d41218b728447220411180fb154a197c55f8b3d0efa1cf4061868314b2298c4678cdb11c9088e440859701f61a0c25c865d0cbe) (ReplayFast.packedGroup 6 0xcc46a8265051a0a1430382bb111219e42b4841912521e641de441d85c610743cc879b00a2240c349894b1131107656983bd077e31f444c4151869e05441aa41138d3e1954503405186fa360a013c59909a2021c45589f510da0df423a819b077e1e643cd892912062ff448880e5016612cc2588cb9094213d42b4806f02ee044c013841d00a10c662cf83188827264400743c18406003a18cc2f712dd096e0cd851b0ca1021e4618881010e1e2446d837d03360c620a8c17b0269021e436878906fa021c12d88dd0d26054456086df0aa623741be8c8d18fe20e450a8aeb0bf6145c2b787a50e26203c10c864682a30df40a8425b810e1e2412d88f681eb03d425a425b86fa10e20d1c783120630ea0c1c37d18fe210c560408791b6021c2aa85530f120df407f82e3030622d434f8c7f10861b7c0d18a0705b6290c51a821504b619b42388b290cbd096e3008647102220642ca834b03ea20320d1c69f06fa0b8c59d87831252240c3b88799127624541a28343178202e40f386030ed1060e26885990d560d8c1be82e31676154407887b911da060c20781a311e6096c2058897095e041433a8be0834707d4171821d15ce177c2c587830f0e240c3fb872b152e1b5424287268307233c0fa84bb07be178c0c187830fee1d7c22b85b28307178c1ef84bb06fa060c2aa8bfd0eae0864429879b0f621fa441f83c10825060e17185510b820874573840d0f061e1c257872b08da177c2c586d50e4d021e3c4837d010e22d434f86e102a331fc42140878f1213442cc8086821f0be40958d110869021e1be87a70d560d8c0788841010e12ec44b8105119e35f400788ed0876043a043c0f110821aac1b1837d010e041424488cf1afa003c47681a3021f03544798b2b0306043c03286ab06c6056c0a885470a66283c09484350c5a09942ce828b0c261f34320834f0dc625ac20c448986fa103c6b588ed07be214c3cd87830f621fa441f8ae717fa1d5c37086e304321a6c34e848908251ee63dc88969083021c3dcc105001e1aac1b18b870a66151c032820d147a10d2043c37d010d1e262cc88aa8f0b11c45594773843a2c5a322c21d05b50b2e036877305950c660648319077d07de0fb891c88330b8433b8a1306290f062b7856d07820b2411e8418891314443dc443b8bbe2b9c2c5878312061fdc54b84890b5d068e1be821d0bbe2b9c2c587830f0e1e2449487850fa21fdc39587eb0f3221045af85af0b92171c0d185fb07ca2fe20c1c7251392283c33b818281e3033c07841a38dc21b8c331869b0d3a191421d8191034524ce0648910869706441a54651926e2baa2bac227094515c601683fe88b7179c49940f185f203c432844398d26144c647441388ba2f245908417082608f422d83c1189a15c437041a383461c146268b350aea10e424649338b2e2f842eb800b03a6147a495c6310d01021e3d38896810b0214043491d87ce16ba489c37d06ee2272328c47d0ca123ee6758033094123d66528720819b0b9c17480cc91df1a6445e48e7922e1dd4483878d0f3a225203dc6930586271c30f89b1022220e41c0837f0f460f0c03d875091bf14840cc883915d522f617288bc91b3199433088e690d323bc430886891ab19c43598d26919b205467c476f8efe3184250457d833220e200dc1ef058622140d187210eca006c41c8cb7138e15f200dc0030efe1dbc00d8306918f07bc3bb8ad2918b23d4430c1991072082a0ccc77f0f4606620c1c18306a106660cc842188420ba46624199978206641df88610785230628d8d5a90ab162c2ef8be28037006c12e457d90aa2f043498aeb0d7a145c2838bb51316068c4424087810e15f245fc2c90e01203640687088dab198436a85c6917b309448b465785e2195c5a783228d031aac34048b992061f444d947a785861e9a453c2f1069e0c841568d1491370ef41df82c90ea101fe03f8750912b1a7c1728709171205743a88377010a0ef221dc3c1087615f41648b5c910b0b0c1e1487f977e095a43ac099019921861648b608333062c0cc8700884334b421045058af210ec28287a490ab0e04607442188420bfa429c3df0fee1f440fa85af0ebe1ed42c6858f168d1d7e1ef87f70fa22bbc52f42a18f722f043af82a0906335343dc86dc9053210c41f877f0fee330a406c999122d1e9e1de87990f3625c44818a0b12951e460f785e317da187c33481088db30b0c5b1468383de1a0a36bc35f11691a0e48b8999171d197e34f82e506ee0d143c8878d0ee2241c3cc883f05fe2f041df8a191a5a345a32ec9171169196e5d78bde85eb0bd423e80f910a602c2328c12b01610fd61fa86ee8b970d9c4cd44f187f2286a20ccb2108310c6e357831a89871ab457643f58ace01d218fc58703bb107c20640d197d616b2000c3f5000203440ee831f076b0ce452d431f909619fc42a41dd81a217bc53583b4821b0ce462040d187ea261432884c307ea22041da8a3f01a213444678d6b1afa23b447284f10abe0f6c1ef88db08ea24ac250810d156d03461da80d1147e23dc1da865f03ba241c4a941dd9066196432e40d1876a134432d86a50d0a28fc2ed85cb1102096c4558d7d11da30ec278877b07b60f7c48c88db0b5a11d418f85410c2a128406c80d1001e10d455e81dd1061172e34286a50aca11ec69586eb0b96))) (q (ReplayFast.packedGroup 6 0x199c2c7858d12521e3448c8bfd055632fc10c86150086225c34088b506860d1412b8165013a1d9c39880ea8087086461d89070f3a1dec386877d127a0f7c1618621163a0eec01e804302be328c3a8898b01721434249416398761dd449482ab04320df46b186e10dbe0b240b68b36824714fc0444027804e1dd208bc69309221afc33488330ff216ba067ca590f4d02be3c580e50449013602688f680f706345d4404d809a1e9c440807b015e1b5459e879505ce078c6be81f3169a185450a88390f460b7a057c0c311021b4c1bb837d06fe0e040b188b51156147428580cf0bce045c3ec8839142a18545a689d503c60f6c3ca877d120e1cf43ce84cd015e2ecc4678b61097e0114398843b1715045e3d18122819f22044768d7d0f2a241c3ce883317661c5203dc8810d261e9c2b5885709c2237c43681b5022e0c3450a86bf0c2a140c0278b4d0f9a078c19988ab030624544cc80ce809f21b444088ed1afa01ec44b87d111ce22d41af804f1a310c36416883912e21e8c0678ac0822f0dbc1bb837d116a22ac178833306420c8c117822d01e603bc03a8117001d027e5bb88b4809b23dc440804d11e63234455833310ae030c04f86d5118e2cf43ca82e703e61cbc16fc3bf17822ecc186409f8d261e9c2b5837f0702058c28e850b013e0b245b08c5f0e0a190c2c887e70cae030c34984f2813f058c285851d07020dfc349809f05be06745b08c5f0e0a16443f386550caf07cc0f38d2d102a31ac2388c248cab030c34987a70ad613ce183877512e21d7a16fc1630a160e0406186930f4e15ac1e1897b0f321e6c0f9897112061b7459e88150fc2155a04fc1630a3a190c36d809e82c7030c34986bf1ab620e43cd81238efe2ecc59e8b950f29027e1c0837f06ee030c46f869302c6067462f87210a1611bc3a086bf105a20e4279877f0246027c59e4163878625ec3cd81f30cd9045612f82de821f043c3598434809b23dc440804d1ae9033e5e083bf02c6226a026c88111e6033c3d388f7022a16945ec88cf0bc2013445a8b7706ee1b52026c4bf1562142c28e804511be21b4061869305e2204444b804d0cae039408387370e721cec4b88903105e1b943ce8301142a0f845d98bb5102a195208ac0c30d2635b44768d7d060e241c1a086d50f3a20cc30b861d06fe0e045d98c930d7d0356498895c819f220447b88f30f4e215c27088df0d1621b42ed81b5022a237c43688570f4e15ac05980d5019e003c1798811112e1f4408288b512760ddc3ba872f0f1a2252408c2c3118e07bc1b78307064229c43bd411581ee04523e8c86d10ae02cc06a80cf060e003c3ba8907020a1e343ce889511691f362708c768f73142c35f47b18b16177c5ad47a78da611fc1dc802087fb00b41fe479f88fa03e4258448d87be123435d47898fa22a6a3c2c013189d0cb6299832c8b8f0a7c2e340218042230a044c6ab13d9008601088da80bf1a4c0d08c6f060e1c6c5b080bf17660b2401f87990f361e7c4be8971105e2bac6408517196e17ec02f86dd0ada02223bbc907106634c23b4c1f503de2ed2010c02111c91d7e2ab86dc8e5f1a4c3cc879b12e220bc6ad86df142a142c28e8643176a07f433646d58d261dd448389710f3a20cc36f83bf17822ecc50a8aeb031a1c8422285fb0a161e92010c0210daa1c9e65688f68cdb240c6ad83010a162e5a010c02111b5155616181ef0eee0eea2a4c46f08e20492010c02111c905be2fa854880431b5406184bd03422df445a802106fa0e040b783630cda1e6c39c83c314da042c0408b610e621554436466d897a030c45c851510d905be010838106fa1b540d08b7d116a1aac25e80c319c622e43cd87390fd20f0c0b78a6c8aab145433640218daa068425e80c3077e30f43cc879b0f3a199433582e305ce0ba44b889030fa21cec3708a490f2a29b42aa80210e5d1b8e1f284948dab006c42b46cf8a8e1a7631a86ce8d37240c549416f82de1cc4336c0ed08af0ba422b465f89ce1b8232acb610bf61b7a2bac6710d6a1acc2ba46518582262a00dc01b11f1180e4dc89148c03010c65145eb8f461dfc1e18421117d16566a989488adf11dc62545538bd611d453e8c0512f2322c0c08569085e14bc5fa401b876a006a278c3390d11123641987f90e1e3124246448994fa233a22bc0b90f0910ee05c8bcc88730ce4645401b8036239220ec93f1221076665c84a107e2103460284b303023252043c6150b65006e00d88c2804f24a44b886550f7d006e2cc801b10e60df40138883010e096c42d40878036009c04380d711061a4c2cc887309a211d465c850300a2033641686be8037009c2cc801b03b20df42cc802700360764043847f09a203fc06687990f3624a44818bfd055630ec10a8ae710d210744ca88c4819b2e44066886e83b322b4430885e82e707641af86770ce211dc23c800f069e05cc1328434883b0b8c17f891103e621d2066c3bd18fa0efa00dc08701ae04e4013847f09a2166407f84751972140c20e836f06fa0ddc1c0837f122622b467780f10d261afc35988390f461dfc00d835f03b20994007834f09e20b844a288f08037221c667894b00360334183441d810e035c65c85310a86140c2688475004e1664455841d087222d434f8051105a271447b443981ae11d425080f106be07640078065086a) (q (ReplayFast.packedGroup 6 0x1fa465a82c710e20b2c082845d0a061bf2163c9c7058e20e469b870087bb02ec28d8837041507fe39884c708ea045c0fd87570e7602ec0ca84c708ea045c0fd837f07021704206897901ca07fc3cd87390786040c02082ca83ff07b40fe81fb03fd045e39d858b0bba275c281811715d60f6c3b7883880bf1a4c01e81f500be0f7429287671191149602f83dd007a131c23a804511ca105e00084c10af90f7646784c7007a07d42f183dd0ad61c44349800108fe1dcc26488b505ca012424881090b1a169c29288290cbd017e0fa84c70d2600f400086d307020dfc3c284e9080a105c4648d2f10c21e6c02f8bb30eed105e1bf8381098e11d40fa85e3008a23940d0841714f620cc1648d308f0b0ddc45a803d119e178c1ee81f50ee602ec18383410c2e0e923b9c6930f2206aa3b3cd2f0f36250a3afc87b11c60cc453f47318e6221da3abc4d503551d460f681fd03f6065405d83bf0f3607fe481882f060228546658c8305d207fa39dc4d51102322447941ab912e21b429c81aa8e630cc4527472f8bb61a121d2cd6503320b2441c8c8318bd06ae1af81050c0219c423c83a5001e036c03281aa8e23065405d8b4a8c03180424f46cf8b16275a20bc4c1008a1cec3c78cdb1312105a089c9711252044a2bec1a10af91ade29c89870c031f1c069800e8b6b131c593457d92ca2b2c52043ff88ea14e44c38c290f8e034c00783ff17e2041435b44f1898e27da274c4c708ea3402272c6930dca2bac1ed883909421c4464840cd991a0332264c66b0212124430b84e90a490f762f183dd0c3a318a21cc61f179d10a63498001033220e44218a150d7e320c36f84450bf61eec21089070f3a2b4c5da40498d3e1b3a01ec85709a200f421c803d10ae0124190c4d105432654479404990ae195c01e80010da60ee400d84d1054224b444085a511560df4573878312060122150c8f71102215c32b803d1ae6170400086d30772006c1998bd9081a1322117c6930e6103ce24e85b50cf103be33886b30d6a013e113849c807b00f4476404985c614dc4a589110fba02cc397403d90ae134427888570cae0124027892d1102134400086d30772006c07988b512261a7c17281f5122e1dd43c68343068a0004494877b0e1a23dc45588f30a6e0c3421d8a43186e085404e8165119e35ac077858d007a092c16182c910fd00f601e860081e7000436983b9003623dc47985370d5630dc23a87c4809f215c32b892d009e2202077c6cf08da275a027c04f02da22aa027c37d1155012642b86570092134402780d9804e22aa027c0010da60ee4214801a809323b442b865709ca220400086d30772006c26888f3019a22ac1998a651ad6012406c886d0a72013a06cc1f50d2600040cc88391086285464186df0c3a332c150404f8ad621b40da804e80930dbc1bb88b505e20c8c19080f301de08b4117800f12b601d406c804889cb215c32b84d1125a1394013887289cb162c2ef8c8d03ea215c32b80010da60ee400d892d09a2139434985030a721afc2be885e8e6f176445547318a0614e435f857d10d9195e00081638086236a066c69306fa000461d86570eea20e442189291996058c21d405188ea18fc52c8cb118a9009e3498475004e014428180cc804f1a4c0008475197202cc013472f92a22422389c5430a62043a381c44517b91b962ef858b0b5e1fec35f46dd8bbe316201bc187006d06ae0d5815a8db70d8c1b0885c8dab0004477458f8cfe163a028c00100a108e626282388d9f000445e466d80021c4a32bc00118fd154e26385528cab01e43c24627800220922c7c5df0ee5070622a81c0867f000419f45718bce3142279c0011859124e1b586ce821f0d7c087448b86ce260a21dc0010f7d0c36000875685bf1aac24542ad88a615c20edc2ad03b508963338492817302e4086c2e90601033e09a8ce88087010c08685f3019d043647680430f4e08940868a590bea268a086c7a700860aac08684cd14b232c42f782df1151043602188f3021a215a155cc6511e508963d38043044a29642fa88ce844b17043d3840f081a089415588ab099a0b7e1ef86e50f06030c4888bfd0efa039449e84b308da052a155c7a700860cc454842258f4e010c42b84e109e1009e1be8027122105be26e816e83470b8c59e404d88da12ca021c8810f4e010c52b87a7008601340d184dd150a1ae46b68225116a1a7c1bb82e516ee23b43ba877b03ea1e3448c8a0d11e607242c585ff117a07dc2d7846f08e20f943e0842d0e06202c1298626844b1e9c02681a30186010c26e8a85024623b44798d7d10da1e540ca877b12322d7c30a86810db2225a0d1c7a70086295c02687a70086137454281a3116a0ddc17288ed03ea245c42b88f30eea29344948a351155068e09188ed034621b40fa80c9060e1dec48c889711e6311434041a390da07bc06483070ef61c340f782c310ae23cc5268a2d1155010e46780430f4e01340c6c045097e030c07f86b908fe06340d188b505ca2a9c0c3819510da14fc5bf41a3824624ac4368045097e2dd4639418d88fe04020c1c923111905b60d18ae680871e9c02680430b4a30cc42b8a4d115623cc1be82e315ce1e0c4818911129603243ee889710da14fc1b586d08087233c42b8a4d1ad615ac45588ed1afa0df417183df1876180c50487750ef6) (ReplayFast.packedGroup 6 0x3664908020815f00f401b8b55077203fc010805111a60cec23a8693099e066405788670f9206ac12140af80a211d401084cf004e00f436980d904b60dbc1bb88b505e202bc202818c833321a4470418d81b2082c28d882d107220043d18cb5118a19ec2ef858b0b92084c11b823d0652039427240d991c606640fa85df0b160632057c2f108ea30145a98a0f1611010e40189fb0aa2201c05784b0806f008432b8921186e008432b8475099e35b44408001006e23b46be822f0d9d00de349803d11da35f401b88b506ee0f044a38bb317822e343ba890700da25c441988170dbe332c3234027804203ec0108921004e010c06c803d042200f40d0888106c20d8c44b85a710d9036602188e4804f008407d802101b2009c118c4d914a9009e47b86d3007a008402180d901fe0ee401388d30676053e2f68238804f010c01e80d908fe009c0a7887d0462250c0ec81110782216c36b8870846300f40d0837707020dfc03d88b510e20d7c42d820b017605bc41c81fd03da1e8c3bf874f18d632d403e89a8829f00f40d08693000208c443488eb04d2053c4a14269807a0ddc1ff88b510720d7c57588930a06355436c4231807a1a4c0fa876706fe0e0434981f51a5e0ffc3cd8839176634c20d5c1f510d6162c2ef83ff031b275c41c823082df082c05d8afc804f1a4c01e887b11c2238c01381f50b1608042ef86dd0e221874448886709920d7c36a88b482c72664442402783ea00f41bb807b07fe22d4448883906be2854665802710cd036602180518da60ee420b40438042295c01084dd194e008426e8051150a0004021803d1ada35f444088db11da23cc29b858b13ae11b43388049121222d430a836316be21b43ff80bb18690336059891080a323dc010865700a205bc01084dd01b1014632b802100a223dc440822f12010146010803d0cae137447b888111da35f43498037116a0ddc17283c1128e12445d98bc1171a1dd448387050f1a20cc1a28a15199613ac66f4037819a22ac01b8711022206aa01bc0cd11560ffc03d88390356285466580278c3a0e92010c027007a03fc3698021006e131c02885530662325c051840c80a3131c548833100a1028e2f78684806f0084274867d02c5008644080370042009c01e80ff0da60ee432b84c708ea063413480a3116a10c446482e5050230f443180b313e510c634f8045000223940d084c10e1229043cc80e512e22e842584269898e0cec22e418d898e296429b8c29009e26d201bc881007a009c01b818d042315f445a418d81fe1b4c1dc84e7020100de013803d01fe0ee42668461116a00dc23a863f19aa14dc3e287c7093a10c45438451055a1124368814901ba274c1b6800d042201c40488268806f15ac01b818d119d013e33886a70d52013a01bc6b901fe235c14081f5049a00dc406457d91ca35f40d0880c863302ec5464021804e00f407f86d306ee0df445a857d004217cc2748a5908ea028c64b840d0b2e0c645118d4512dd008601e802706ee22d42be80ff0da60ee401084c701460cec548845d98ee103464b40a388ea131c35582f112de165c20680a30a6e1172010c00100861b4c1dc88790042048c4958865111e06542d3c0bb0db115f6355837d0da6118427484c708ea28442a98331115513a636983b9000200840218a910662228a230c0ff0da60ee423084e78d56131c23a8a11125e1a1419d82f109d225bc2e6840c88c30004021810110f10fee50a8aeb088a139c1fd44298a0e0b1e311861b0f810a26359881e8223271c0fd811110720afc16387a3174507663a8871080f70dfc1c089c703f620e416387a30efe0f0c637807a81df1c2c3e18460804f23dc013865701de17cc3c040ef81de195c013803d01fe0ee41448b270da607644ca840c87830a042d341d988ea25e46028b5301f213d427e87c7001e2fc410140a388ea0bc420681d912f230145a980a309ea1ad43e383c08513131c32b414f8f321e6c4b88903105e1b7c1ee8643190103be0138c210cae1354013803d01fe0ee407788b50afa0a041bb800109aa1a4c0a785e7110221b4117847519721adc0598bbd15be24ea140c195017627920a7c4d506ee169420688810d06225c117842910da169c1de82bb08ea288465c86b7050208141598263161a053c14445a785ca0ddc00086930f321e6c3c68971120620bc1a28ac1127628544e2816909da02d438140ef8cae1354013803d01fe0ee4077857d867631dc6ba888081df13544ca84d505e21034440822f01de117623a8a21103e0a0220bc00100410ffe3d1877f17662d841eecc6f1a5a02d45894027804e23da08bc0db02b5017e198892e804f23b432b84c7007a009c07f805f09e2045c659887283ff0e041bf8c6a822f0ee411a8b2680bf195c26384750d2600f4369805f03fe045c274840d191221dc43d8943082e1e6c01d8903105e233463841178cae017c23a84c707ba045c39843dd8cae07fc02f8475098e1a4c000803d0da60f743708551180a103464489dd07fe1d4442d43dd83f61a4c01e8843107e1e8c3bf882f077e31c40ca82e50eae22d20ffc05f007a131c23a86d306de0ddc1c0837f116a0bc40ff84e9081a1704644875f10ee068426083dd10b611744ee8af9020a0d7c37e85259a82150c21a445d898e11d40d084c107ba216c3498d2f0f36))))) (q (q (q (ReplayFast.packedGroup 6 0xea00bc007017a0654041801711ed028e01381df004213743448685000e02f40ca80830372157c20f85810a06005c47b8a5313f20ea418e88b5156e11b40564041911a18d40c1403b94b2173c4cb402781fe0ee40ce80a30081005e29083bf002e1e243cd401781aa0efa003c86d0076008452980270246038445a8b770efa24f439e87750f1a0b9418480c3010603bc00b850315662a6c2378345000e29bc472412386c60ea4108401781de008452986cd01120dac00b88b481df12f4472401796ee1df449e873d0eea1e3417283090186020c44b88e5034229bc5b28555000e22041a28c6901f6198c00b40e190da00ec010802714a614fc4fc80e111d1009e436803b044214cc28183b90106008452981230186000407f80ef048622e43c187391156239446782e30346302466d80270efa2204479893d0bde125452f83db043e275447642598a221b8a110c03b011208e445a8b770eea24a4483879d0efa24f439e878d0042294c366836b0772020c09180c301fe03bc12188cf1156239444b84f301d2039c18681a118122d941dd8cd901020afc54c86a106a6073c21f87451301048e29f8123139a27e42af822102ea265c15b83b284730b8c172889c844327e42af84cb121a08842c240ef899e03ba110c44d08d1087e60b88ec83ff05d41d9403b91ee11fc07f803b0621032e34c80ca807700ec0f581ff1862233c04183bf030e12fc558850311d107ae01d81eb03ff1e6c4818b77116a1ac41d489f883d700ec04183bf030e133452c855f063e06e20efc40d03732a442668aae81c306e456b403b80760b5c051c3b901fe2a4426680a3067500ee04183b901fe00ec0ce81df01c2238c0d1877512522b9c07d887a833b1374077c6850d1217d419d403b810601040ef877901c223241f588e301860b8c27981a301d2039c3ba877d12521d5449e8027061a2a9c10f8221033a247c1f0803a8083103407f817e8077125428e80ef0836170c20a4027808200ec01340e1897a03820c6c9370d79038604180210342144c49a83bf0cca196434b87990f361e84494818d0fd60c543f18c9901d21562056c2e51565020e01088f906de02b404181a104b1020e07088b516ee1dec3b6877d0fd61cf4172837506e607ac184802106de02b452986ef0aa2096425e8c0914de020c28185150d9a273453b836f0c4a181445a85510aca305c31d81ff1a35020e22b8577010634ea0ffc43706ea0dcc1dc826b06da04e42a389cd0caa18545ce81fb047209d4040825503fd09660108268847304e421b85470caa27f44e640e188fe00841b780c3015a294c12c89f904220d8c37785510c4a159411c84bd0502038421b830f08690a0636d851511721fa42bc40e186de02b40f58239097a0084529821106c6096418486ef0aa2030c436851508ae22e439c87e901c229bc085857701ca03b4041814d0e660cc43d98881047a117a134ca5304b727e4472423d83de2c520f5c23d03d622d211ec0ad00420dbc5298259047a22aa12cc9f916aa080610083631ac21b2c5788434847b0ee4121823c84a7274431789d4848703fc25c84bd097e1a24342833b0bea32c40bf88c8847b068c3be87eb00420dbc0568a530dde154411c89730af2140c044886c847323941b780ad00422cfa056c0ad11ed084637686cd15fe084211bc60f0562194a108cd5f042108be237848e84231b2c302843483cb079410b85928403159419641ff8a0a1c820eec6a50d6222da0ecc02111f102b601088f905ae0dbc0ec86910d6222d45bb890710661afc28186710abe133452c80ad0de216042e781dc81c3058407041eb86e222aa0efccad114907661b789f882ff13340bf41d189fe263a0d5c51d0c461b0a0ccc25903a10636417814f0d7e1b0c56a869508821bfa0a7c6970f71051e17782531419043e67d8067021d044622983fc81bb310c2dd40cb85ca309449d40af828e0d5a03dc051019607e418340518df620540f582fe8087032418340378f4a2e14418402786260c54110821f1531008601080fb1102008401e80ff00f601443698027192e102c202847509b20ee419d875911560df447688ab008623ca013c051004201ec3698027029e2caa013c021124200f403d8021006e014426c802701fe1b4c108847505e225bc0578545054e209c3008607020a18ea057c2f10d5602bc2d1800d0016077c06e856f02a102be17884330c2205441aa80a505e90146028807b806e009c010865709ba14dc60c86710d4e1aa4024c49d07da10d201bc8f7004200f407f86d3077200dc02888d30676053c1dc803d01fe008401b805111a60cec23a84cf004e02bc1538d671242012443d887d000201ec4a1811112ca0f044388551116a04143cf800e80f700f41b7837700f622d443882f115ee03666a084348093008415384cf08ea1a4c013803d01b201244a187990f3625c4481882f15d6140c65c80b3031a23ac1ee80011902190c36f418d83ea0c1a024c13908fe1a4c47188e1000207d410086dd0bbe162c30e889113ae13242818531009220743728435116a0b841ed86b304ca05141aa40d988ea00842678d67054e009c1b78377116a0bc46a084350d66300c20940af807a00dc5aa80d9015e21ec43e885b03b2082c28d80bb02de356c41c81ed03fa1e6c3bf874f03fe32d403ec07d0279) (q (ReplayFast.packedGroup 6 0x9c06d8009026a05e41fa88f70c2a09ea013c34d004e075433b87cb102613ec21a41d5869e19c40ea4061936e0e4c133886d01b6018469f81b908aa10d2133c8ab11ee23e430a81db0176287c48841db94ba215a0a6c9bf0509002e461860b0016048e48783fa8017182c46181230016053422a8cec829b036c305802708ea128a091c60b004e0bc41c985e9054d009e1fc84510c6d002e47b860b0016002430a88c31156009c1fc814d024618f4133842f00e60abc09a81db04f722ac066c8f9143e03320edc5750f960d420a6c3f9115623e430586150c6610d423b8a1510721dfc06684c70941009e47b860b11f2185447686390c6e097c13d827f1056287c22a8c3b11020cd406687cb1026009c33889b700ea27c41e740a9916a053405441d5902610d431b8ae512e9074640984348153230c054839915e217b40e8867705ee0be400784c70f8d07461cc8af10bda1ac437787f109fe071e22984348153230c1cc86b10dde1bb457885ef0bee113422880a90fe21fcc194817d056201d40e3863304f60f441ea8337066a023442b8881084a04020e3c639159207542de40a991860e6457885ef0d621bb437788db01520bdc0e3842915920d340be81d119ea1edc1e941d191ee230c1cc80a911560cdc42b80c30bce144c1d988e4838f0be42fb86b107321bbc46d88ab0c2a18cc47681c7069a05f40e889bf07a20f5419b8335197a215c440859701860dfc54b41c78bee18cc17c83990d621bb4377823704f60f441ea8337066a05dc42b80fd1102076c0e381008bef0e6457886b10dde159421a45ed88aa17b22f7c9e91ac217b657f84348bd311543f7414d916a230c1cc80a911560d741ad88f710da053446d80c90a42179e47b86151a1624420a6c8c3116a0d741ac83990d621bb4302812308a618f2054c8c305e217a40a680a91a4105361ac80a90bce206a054c35b0d6202a40e886ee815302a4197814c8bd3230c40285e904f60a0a2f4c80505e21d0c2f3c9df1b0d16f622f84cd0b79178e1b4854513c62e7c36845d787ee35ea2eac4d90941131626284ae8b9f02ec48845cd92ee12ca2e4c52101921724182877d120e24f44198ccc8b93199433587d28b8328ac34d875c846f170411b43298b820ca22e1c5c116ad094e12988f28b6b2a1447945a78b82229a22dc45b11e5130e26188f28b471c94479459f8b8235a22cec5c11ad9109621288f28b2f3324479451f8a3e23ca2c9c9d511e515c62b888f28b0b30dc479457d988223ca2bbcc7711e515be5f088f28aab2d344794553967223ca292c5c1124d147651288f2838f071c4794511946e23ca285c9c911e508b611688f28817102c47945058c9e23ca275c64b11e513a62cf88f2845308a447944e78b8217da272c5cf11e513362f388f2899717a447942338b8208ca264c5c10ca512362ea88f288f7175c47944618b3a23ca22fc59711e510362e0840c88bb25fc479445388a20a9a221c45108aa0a9a21cc3990d621bba117c50b045d10c60228b1088531ac437686ef08522b241a7834d05f20742214c00d05ee07441a8441b87be308a20bc52111710d0655083410609104e1c982f1069d10461b38d0e87ff0dac4b643fd86ea0dcc47a89c485b30f641e982d9136d0fee355835d0d990fd61c9832f16350fb64f083f487d71c4c0aa43dd98da0c1a1e0c2e5068d0b2e16583dd0e010ece1cc86b113f10e761ec83d3073a26ba043c0870d910bbe3498ac107f61b7a08bc065022d0a7e1af82ef02ad091e35f84290d7905863b187a3077a091c1258161053e01fa18cc08318dd06ae0cb8318821b02d4086414f996e06ac0a787ba8037000423d84af1442159400d43a580020b9434f8956872b215430f8d0c83972ffc4554099857e007c1c38a0705b6283436f809903962cca1c4c6ad0c1a1bb21c1c23905fd0e06356864c86ff246c5af41098c4209dc22185b281a3042446c866901a1044e1c3811286fb0ccc07b814c818303041c14377952e1dec48c870d0bc607d42c58b67145610442d743578efe068a196c6950c2e1aea194c6b1069e08dc376431f83de0c76171821d15c20bfa0b4c38b068a05a437043118c3e1232187c2e512910bd64db874285df0d7c65e825f07290b5e0cd83c2857f0e241a1829d0dbd0a9e2638c2885031acc0a8427585c62b32134c371176d090e0f8861f08720e9c330879b0fee16c2110c2c31101084623b85310d5e140209bc47908ee04da103c1f5049507ae6a4864880a301440fc8c6e83bf0de415f83bc82ff0d8434086cd0a5e2d0206ac2f1020a0d7c57c85250c01017e06a805f02fd06e62988d228307060c06a892f066222020cec9c5127e24ea0c1c17f000e21e41dc80ff0b6905fe07f80fb01aa131c34285f3196213c2091c4550c7903be3dd86971901014640a805081c330bc47240d5800e236a028c301016a0142056c1d705f5028e30f81fb1575020e0fe8cc08097253c49c403b82b2022c0aa40278096081c01a4007800e076200bc2c10779001e00380170a2a12f405e819501060efc45c879a802f239400b84bf004e30c44674027802e12e4013802103be295c34285db0372157c20281eb11ee294c4fc89970752190445a88f311da00045bb858b16d1009e00b84b90d121a141dc80ff067632c40bf40178146009c00b81b90abe) (ReplayFast.packedGroup 6 0x57e13c868881f3103435588b505ca140c35286a90d4e19c433980c306061dd43be877b12521cf449e870d0c8a057c00788a1086a0cbc14b8525016303e425b80b102fa10620afc045097e29440838249091e03040af82171705074e35386a9039610d400684530cde074c66b85b90996029426685db14a61aac45a84530396078c3398d031102076c46780c305ca0c0c3bd870d0efa1cf43ba8929008a092410984d50649074e44081cb03a6294c01086ab116a0b9435386a9086a029422981e30ce60f2c4458d0310ba032418287750efa24a439e832590ba03244468021111629744248045097e1cfc08380e509ba0cbc19244dd910e191426bc40105410f2e35386a9086a029426588cf08a6013c5298d030d5622d433786b909aa117426683370b72113c36883cb16fd135651d877d0e7a1dd4494864514ba21b44558857188e134e2008bfe8997294c262c02111850296229866f014912161c384bb122e032428a87750efa189c22b89290f1a1cf449e82db068a311c24a821502360f8450b400d801200341074467837e0e6a232c9930851114e35486a71731072e35486a70b4a2e740e586a90d4e19bc2df86d1089e10d20e5c04f11b619bc36285bb0be2233c22988810cde1b142df85550d8e1aac45a8a5300421aa435381cb04da230a0e5c3db05ca032423281cb181612e406484950a2a10020e5c0c905ca0c043ba877d12521cf432281cb019210d44268449188e29440c383f288cb032426884651222208c32244658bb21a2419b889e83f30b943bf8793060a0d141a1814703f2047c08e8b2c88a71aa4353866f086a17cc523404f94a6008446186a70d52089c22984650be6118c027888088cb17c4467404f809e169423284670bc621b2233c4c1008a2dd40d5404f84f6099c02744658d4e18c44878a4a88c72a2c42b44538d521a9c3378b990b711136265845f13fd102e20584c48887101c04983f4888310043444431852e1b42217c2b10dd505ee459817a857f1a7c15f41698d3e05a2214c5e10861032e00080ca873b0cac1ce424d84f609320e2c56b038910962b5854a883b15ac23341c38ad6070a20cc56b0ad1104e2c388e4880f160c47243f58b0223921f9c58911c906f60de88e4837f06fc47241ad835a23920d7c1af11c90fbe2ad88e487d714b447243b38a5623921cbc52911c90dfe26f88e486a3118c472433f88ca239218bc56111c90bd62b188e485bb157447242b18abe2392157c53511c90a7e29e88e4852f14ec47242958a7223920dac1b511c90a0629f88e484ff135c472427b8a6e239213cc4e111c9099e26a88e4837706ec472424f89a623920f0c6151209076626e88e483ab076446141d185c20b9433c86b51169071e23a80a70156142c675402f98761dec3868775125207d42c581c70bbe00bc30141c78b1607d42f083df0c05062e10b87ab174d05ee205856f001a17320bcc12b07d502661728699000227140ce8491105a24a43c68971013100ee01d89ef02a905ce132862b051905462c58d1315750536459868a828b03242908ab2826b117c33c41298fda26fc13c8129053d04ce2688576826313a44b4802682470cac12740d586ea062c1df402f87ce00ba066c4e30b6900a62cf802881530cdc54040a587de307a040c3350af901ce19a8c6680c305cc06a4047925e00ce11a83350672230c0c18856805b16946be88810b3e00b43fe8028805b22042cf858b0b4a35f40168a9506ee1dd43bd89290e1a24640fb802e805b220461d8775005a1dea017c21d05c6000418b8ae702d628b416982950102011a016c88112522b9c400858f054608741718001062e05ac2cf858b0b4a35f43868919145a0b4c5af85af090a02042fd844112ae31340f54029843a162c171800101860cfc54a8b6715c603a43ba877b080e200438687af052e0b4c01f8704801702a445a802d0015009e0068261020a0542005c8c3001623dc01389db11f21854014800f088610d431b863d0d6a166c1028261160a104c0f0836f1156084c1868b810f0500a64ed802711f2003423c802908f223dc017836f0726076c4558443086a18f435a835504fe00cc298852910da239405d841d041500ce0008821053e154443680bb122231743ba402f8bd20d4435a81c6805b22d446180a90016009c0914029801e04cc05281d0804f276c030400b8c2a230c00580270866182420988ab00520d541a68677072e00bc47b80cd0012230c0ed80ff01fa01cc47284d5149e12841e383f9006600b4142863880e715ac2b48ab4805f009c304800b00520d54461834d072e0dbc47c8413115619f4219814d0ad615a40ed87e510da02ec48887751252131c20c40299186002c0138433001200a43168131005e04d4039806f02e205ec0a2414d91ca14dc3ed414591860f541e9833505b900be2a280db005d04c621980291a36087c31480090c2a0f6c1f987e508660a0417081fb0fae16cc2ed8d6b11020cd465d40298c12104c455861505c600a41ed83f9006600b41f988ed0c720a1416a88811afa35ac58582fe805318543048413115623dc06680090052018433b84c7028901863038609183900be3e58d3f05e900a621982810cee1f2c25084d50a99009e00588c3024601841a68027005200bc0bc842f0262053431e41798016230c0918061069a))) (q (ReplayFast.packedGroup 6 0x1a242fa88cf168a131c46d413384be225a092c285112d046651a826906de077412d40eb85c6328417182ff122207cc075406d80da0b32085c0bd1736123c21f850d131503ae1678c0c81cf0d9c27940c1856a08ca056c39b07a102763c18903126501e6172840a80bb2e1c44b405b80da262c3b58509023e1a8c09d87490e961e3448383c1060e073412b4057832e1cf43a687eb021604f409d85790afe01e402d843d09da2dc2011c2b103fd0056056809d0232087401182a10972084c1f486410b4a03ac00a80ad013a08fc11d8219152a1dd43be89710e7a24f40838bb100ae0c2c0738ca311b61c2c404805d07c2179202ec001184d008e07580ad013a08fc11d821d04322a543be873d0eaa24f401188d7097a042c0838bb100ae154c0738b2119460304465402384762a543bd89190efa24f439e80ad013a08fc10c88db097a2d94085810704b22ec402b819701ce262c3908ca30b1a1c641f385b10046186402e41198186236a075c4010e5d030606083e10ae61052056c5db0f0102660568098813b176c10e80150042215c46183370d1e04cc6b54015802a23e204cc9170132141c04e40ad85c6072a04ec90710661dd43c6892905c61a4c1c389c5120a281c28b865a802b02741dc821d002a0c2411a836c814b081444b409d843a176c109801508be1234282847b0b4a08ec05288c30d0e0a8419b84b9080202b425484ad087222d434c89170eea1df4494878d0e7a0274374885705c600043c68929047e08ec10e8215043206ac1c2886d197a03ac18580e7068a04640c2807500ee1c843a08125085613bc391895681d708fc0838d4b017e137a04ec21d0426176c22f847b054212a421c88b5046a1e0425382e30002100425c848d0a0a08fc11d8215043219e41f686ef00ee0dbc18a8345068602740b2872106a6328c3a087650e660044075851f0356075c092820f085609ac12b40ad843a084c28840a5918608742ed821308be12342758309046a23dc3528253086a117c357868708f61e04150848b0a2212a45d586ef07320f1436680a50012003428f40a5814a1abc27b8aff0cf20e64056405997ca245a00ac5db14c635aa009ccb704b9000e00182c318ea0ef416b81ef0536004c41a877b196e100c17f801505d20b9c50285070a2e242a009c1ef0eda09c41398013088e186c02c871b0e2e1c7440a8be90dea1a5c123400385860f0c0c88c75077a07bc39087010eca000c40a82ff120e20cc01083bd078606441a58cb707fa0e4412ec2470d2e0c9463c40038006005400983070ef6241c3b6883304ba32dc1fe453b8cfe326a29cc2eb070e283229bc335191514d634f83870c8a25ac373452d87520182295c2dd072e110c56b86ee8a530d6444b4473814211ca293c681112d14961d5834e86231a4c25d851303e20c42285c367112d13fe133868889e71b34208890e822711d408944e988e211bc48542a38546171a0fcc69f0f2607e406281468333220401986868227099c08941478d3e0d140a3811c81c7013c14080e2810724a417183cb061a05ac39087010eca1bdc041819885db1a5434b87ba859f0bb41674135809e04d2101c2f3040513865d98c6a89bf02d4651414d89b2053226ec21d07951356266859285fb24bc2638475065e0bf2265cd1b0da112de22483f2890b099c5ff4465881a06f2229c52f143911161338978881707ec4dd439d88c2184a13bc2790bb100c60188bf0837b099c23a8276835b06f40d68074829f11e4007407b905e01ec0a7432b843e27320ffc2790373096c3758443080e2b5c1d682b703fd05ce14b83b3086904560de833f0825023e1af83f900ca00d40dc8173086a18cc2eb8a83148a023c08a41bf8b1623b2094c86d112e04a445a41af86560e740df81af135e0f42114c8b3134d089630f840a83ef0cac1148c14818f031c1f3822503ed10de0ec85b4881707ec06843e9899a117c24643cb80022a8a03dc0b900f50ec613d86c886eb09a4411891686db1174190833a866310042574325858e34ca189c2970d910c162fa81d90d1906fe1cd81bf0739047608e811f12150c0e1ba8c0e85b30ec417a86ee84ef0ac4257408b851e0a1c04589d884ab0ecc3664251835e06fc03a420988ca2b9a0e9c21d05d610a44c9831281371a644a0401f803e079c3b485ff07820d0c0b3809b0df104863588796821324543bd8907123220cc51785b0803307d446c894705ca1dd43bd878d0e1a1db448c820704e609dc65f81090032094432a807906ea2dcc09083448397146c24840f986b20b641e881bf136d03a622285fb176900ee35a812f0075037e23a840a81bb0fa43d487ba80b7004c21e805a8163076452a40a598ae0bea027c6b90cde1a4435586a70d52294c02781cb03c6114c01088b5014a082403985f3086a22ec44585b90d0e0b9421b83db089e0cc419c86850da20bfc44f884d09720db43ba877d070e13cc06181390f1a24f40748343068a292424a825508de1524293874716690296052804f11b502965298021118602940588880814b1aa435380a5086902c60e984531496013c33780b10b72113c06e40b18d5622d417281d308a6292c0e5820d040a078c0278a530d4a1aa435386910ce219cc2ed84cd081a03e4467830314ba003c47f80df108a02c4242884a86070a5c4f3417d866e) (q (ReplayFast.packedGroup 6 0x23f42ea80a709f225a21a3c5e1119d0d06299886c865714c44364329982e0ec216ec6ad09d610ba12bc3af0701087e1a1834504ae047c10f41b9872e0b7435781b880f7240c03d42e182c60f0c3328c06815f1ac4281832b10721e8c057829f95a60b12057c5030d620cac41c877f053e0fac1b786b10dda0b1421a894b0986183c17080af06510cae50282c516760dbc12d40139156004c47b432583fe149a0b1c16312950c6611083c30f36240c56d82fe82f3034c0bc403b850e00ea18ac2d511f1087e216876a83bb06d44364185830a0da40ee821e81af035c436430f8d0a16dc229430b83fe10d203cc07910d90c16416883912521dfc0754167866a059a0eac29510d901760ea804f0a8a0172181c52101920d02176c19b0db1038e071886c837706ec4364241928e22d211dc2570781077e48b81f303ce2e245c684e080a30144380416b856e06b20b3c1cd01f1040e0b581670206272c1208a00821b240c08681de81b308ec03980d885d3068465a897b0f3602d40efc903105e0c640ef416d870e05b20d3c21b034d0b5e0f7896083bf33e469a82ec80270b0c44281df0696004a16ac02103d90b460f7837484971a6417280010eea241c3c6879d10660c0c5c48c75138a241438087050a2e141c3e085910bfe255c2398346800707bc16182ff0ef6241c386879d0006092a00fc0bb05ca1e6c481801f122d01861d4806081df1bec0774061898e0182167c0bb118100a60fa8028859b11d426382c50b6a06fc10e853a837f16d411881be858b00e444042058b420814309428b855e10d2087c6a7051500ee01d810e856b114422a849c8333066444b42b38566225a073c0e7112d0aae296889681c7038c44b429b8d3a225a07cc0f9112d043e0878896811f023c44b41218242225a098c131112d009e0138896851f0ffc44b406180c2225a135c8b1112d05e60bc8896801b09ac006428d95ea225a145c411112d045e08b8896850f1c4c44b404b8096225a0bfc17f112d0a1649588968507124c44b427d955a225a082c105112d09ce582889684e309ac4ef426f92aa225a132ca27112d098e3de889684c329dc44b425f84fa225a12ec9bf112d096641e8896847f09ac564423d95ee225a11dcaf9112d08ce1358a32841f292c44b406380c6225a106c2d1112d082e1328896840b098c44b41ff8c5a225a0fec62b112d07e6135863a80cb019444b41f784c2225a0eac36b112d073616a889683970a3444b41b18516225a033c067112d06be3198896835718d444b41a3850e225a0b2c28f112d052e1a4889681f718c444b40a386c2225a040c20d112d01e61b2889680e70d7c44b405f807e0b12026c2b70991011e3bf8914807300cc461805f076a215a019c3b9006607b442b4033808e059402688ed007200cc47b808b01f500ce02688ed0072011c0b280c3006601cc533848880e7059402688ed008e030c1dc87d90efe068c45582ab0b1630ac3ca899d039501360238165003631a43ec8357115500e601c88b5008e05940198305119e12fc06183df009a23dc29084950fb21f54387877f123220cc0d181cd1156225c05181f6809b030c0458a7907f500e6023816500660c1446784bf018600e444b807311da0f7c02688f701160d9c55c8081029606bc1b7840d08da22ac3138401161d013634c8521092a1f64387877f10660134561403985ca011c0198305119e01e447b8401007101e60238165018606ac040807911d90596019886d02ca110203cc58b07be177403c4165836222d40ea88f706d206140ee821f1a360c3c0fd877f02c907763548d3c83ab06c445a8be7008f011c46d41519516236a01cc699000200cc29b868d11da2b442ed803903f60f7c2c5815100f212042418d46836300cc0d8412384f2104c203844b08d1013609185a91349006e00d88c300e607e400dc3b903aa006c003885701920c84643888103ba233c2cc88ab12221dd43be89290fd609a457388b506de34a4358825b0aa2066c25d894c8037001c42b83b90b4a032447b8321190e22040ee88cf081a134400d8599065622ac28182e3122208743ba892902320f2c25d80e5009a123a0fcc881118607e447b81ab03b507e6064852103da215c49088cf097e0114247841708da1ce4492810708020394150840d096507b652e88c283bb138c52a80cd11da138c0168736839b00cc16a835901f2082c47c839907a1072e0fd8897024622d41ac828282471c3c41987cf03da07f4000869905ca26944ab86170c3a13a2045c007118606ac47687d512321f643bf80bb034622ac19788af0396048c04085f5116a233c5618a7303c607ec30a8897133a0d9c55c808b12a9072e6be83068357066444b81ab032e248403988cf047a22020d5c1ab1242233a0d5c199112e10045ff8537054222ac440804517dd066602785ca81f733fc46780fb11a6154c197802d1155051e36981d503f6185430c861f0c4223dc16f88b505ca061443681470efe07e45618387019202ec45588db125a215a0c2c3691a06279c36541478c2a1b4c0ea861f11ee0b7c45a82e50c4218640fd81651102061419b832f061e215c45587750ef60e1c494878d0e1a0b6c29c8147002a09bc5d241858d1212e446988cf030a236c26d826712c2215a0c2c7ff0fb203243da41658ffe08d401980810332) (ReplayFast.packedGroup 6 0x2fc05a82e70c46186c41780ee802300ec04788f7000e236c00888b500e60414023811702f2003a008c8f7011e004401088f90306001c46d804b11da0fe401a85f9044e024423b86af17e219e422f801f0496077a025c08f034223dc0c28182806b023c47b8035138a145c4828c850b4a2ed201dc8f7011e004401088f9000e236c07f83b9038600ec0ba817702e2084402588ed044e17e40378061116a00d464289c5120a145c5da406f91ee004400388db009623b401088f9007605dc04783b901fe070c0b88211044e17e40d08183074e1b640b1879b017e1994053406180e6082c1a6404b807601bc04783b901fe070c0d088f700220f6c01088f9030607d4121818505d222d4164812100c100ee04783b901fe070c0d088f700220f6c01088f90306001c46d81c500ee012c476824300c2024c01d81851169012e025808f077203fc0d088f70022060c11a800711b60fc4051833b00e2126434440a391ee004400388db07f2008447c86ad08662fc423a85d08097023c1dc80ff038623dc008802111f2001c46d804b07f2089c23b86af0a620244101800f025a1594280409191ee004400388db07e2089c298808f0342060c038c8ab119e0b8c02284c11aaa2a9a025c08f077203fc0e28077009623b4030c18311ee023c0fa801107b622ac0868c3b02121e6c48386171066018201dc2f1055601cc08280d9093600ec1fb800e8097001c46d84c70126023c1dc80ff038a024403881c3034223dc008802111f2060c00388db08ea0c6c21a8d2708a202cc37981490db20414025409391ee023c01088f906de0ea44a1801f1169023e47b8011004223e40c18235000e236c07f83b904ce02340478435089e112415883f4811f0ee407f802111f2060c11a800711b613fc19d8011011e140c24b829510da02ec0ce88b507520bc41c4408f804223e41dc80ff030608d400388db09fe0cec35682d904ae01d413382b108850236357808e81070b041b983ba803f00d44e28517120a321434c81830f321e6c3c68903003e24ea008c00711b6004401a89c50a060a9a01ac18310721e8c3bf81de8023060c45a8011017621b404181a1006a140c02383a7011a058a023c00711b614c42a184350a06068401088f900e60414143820b0692003c03280470362072c15d81e3196a1c1c046c79b105e2812023c183046a185415986c3107222ac6be8046806b028c00388db0946004405f8083000e236c05180cf004223e445a87cb0d6202ec4368073069604140d080ff077211dc0a78065022e056439689f1038a0234049803503c6040c30a825f069e0dbc4a18c5b0319040e0a58459051a10d2067c1a103060b0c1d3816305c21e6c332861b014f20bc40a8c80810722d40518021030608d400388db01fe020a008c8b5014600840c18235000e236c07f8011010723e435883b904ce13fc25284a103720cec14a82af0cee11e41d482d919ee033c21a40819996018660880a6802322d40d0802111f2060c36c80a3046a001c46d80010772040c07d886d00e60184082803b1156003c488821d002202043ba89070cda23b4494879d10660de466582a91766020a081c183046a04f2051c183046a02cc0518103024e22d409ec0a5060e078c2de8d7c814b008447c81a103061b6400388db046a03fc1dc877d120e1cf43ce883319a632d45d98c85119e0b0426c80a5029a23b419d8ccb1a6a0aac4c580cb10d9049e0518103034202cc0c1893b030a241c476883303c21352081c0b30306001c081824b1275040e05981a103061b6400388db116a03ec43680db01a6041400740fb834200840c18001059e1e6c3c18cb512862ecc16080cb0bd601441c8835310721df410e8745190a1d3415481271395032e167879b128632d439c81a10206060a051c021000e236c47c8183046a03fc1dc84ff0676028c45a86b10752096a051c00711b6099c34285db0166060c11a893b0efa1dec3a689190146233c1188437037e23b46be8b5f019616bc30e861708da1274281829510da065409d813d023e007406e40a3804223e400388db01460b7415380d5872e0a2a051c40f000e119446d405b800e236c07f86a500af015c0108d1d004223e402b852f00b622d405189e880b7215c02b852f08ee016c3ee408f84ce13fc295833a80b70b9407d8615004223e40c181c9128e1df439e89e90b0a098446787c5188e099a02bc057086a06ac2a086c880af0a0c04788b510da215c0ff83b1004223e40c180bb033617e400082bd12760b2416087750efa241c400873d0f3a311c5c880d506de015c25c88cf03d61a1426181bf0bb61ca202bc0bb00ae146402d428381460a0c19284348507150414d408f851e0a0c18540818102023a01dc2f90075029e69a8c85014d015609d813d00aa0472009c01306ae1e6a009c29f06e2004a1abc90304032b64162401b91b6001c42b82c510da006c47684d114d200bc2bd401386de22d401088f9058a2b644428907033620cc43680130d620802126c07310d900664368019049a022445a434b826614921a4c3a904790b2e105839c80a3014416541fd856223e20d7c0bb080506164a3890710661e746658c7507fa0efa0adc15b10d9029e3288c78813b027416d408b8b4a0614436808b003502961f8845f0a3a11340528081035e07f40a7800f086a)))) (q (q (ReplayFast.packedGroup 6 0x7f4096813f080a03944fd843b09ca00d2003c8c311b6001c0178856806b0dbc053402f91b600d402088c3006a23b40008043010e1dd44008095005e09e40fe80f715f612c42d184050ce2162c09285c4805f07f401e88ed04f200bc52980b501620adc0d68075082603d420f8684812b010c3bd891903ea09e447b88cf14a602545a280b5014605ca020c8db0a4223b40fa80c900861df43bd893d123203bc02080d681df23b46b5841b119d010e0fa8042808300b421b402f915a00bc21b40238082008a06bc2771155025652981fd016a101c0b580b080ff025403a4035806a01ee00f88c2806b0b14461803511da01fc043807b11b6075406b827f025e25441ed88f7076203bc30a88b505ca04e2043c59d086e35aa03dc8ed00f610dc13b802f115501ee16181f101fe01ec3ff88f7119e294c08483df010d01fe01a88f714a6042413086cc80f71e8c0b083c2806b077413c8035026201ec46d81d5025e0fcc211868480f723b44618035026208840fd80ff044a176c3478333058a22ac03d8d63002a0b8c3ae837b06f20c6403f8244826323b411281139ad60b1201ac11311b609dc01a41258c8202d201ac0351155044e13c81dd03aa035c097840707e6254409e8685014a04c409b8423055a044a01ac27911da00d401680cc806b23b40ee82c5006a233c61d8d6b07be241c50488330d7e140c592410380d614a40b1817102ed033e0dd808301d60f4a033c067036102b603c832f015902560358273026602541a682f9019e032c08187cb19ae04920a7c07901f60cdc1ec83d301260972031c1d500c60d4419f813717e904c613c81dd049a075406b8131093e056c0138065029d05de04180b107aa029412e40d985ee03620baca2907a105c6044825082c7020c057415f81220f520acc0830161055e3548d06829309ac233814882ab0bac2138b2301460552074c0e900ce056a056c26b020a040412e80ac82930f441e9820d04a102560358095029105561b780ae82a701cc05740f584f2029407a4085999634d43d2898b0fbe1564042413184ce04c20a5c07307ad0526099834e81df03c407786cc816b07f405a40918126024403a414380e602c20a0c271047e1232071c26d01c61b4209fc47504ce07f4258411587f6230a031c063022904f613f80d703aa127a09cc1f50fae32fa098c397135504be06b81d50949036612681f7004e03641aa412d88ea0462095c40d13ed049e07886cc817312cc0c080b8824712fc0228bc714a1048619184ab0161013605a804d016104660fe8330822f04e4212411582ae21b2089c15310d904360aa886c82130a044364105835221b2031c06310d90196032886c81b7036c4364103827e21b2080c1b710d903ee0d9886c81e3151443640ef86c621b2075c35b10d9034e069886c80cf019c43640e98a8621b2071c54710d90366097886c819f050c43640cb828221b205fc12b10d902e63698418816b1bac47c40b18dde23e2057c6ed11f1029e37888f8814b0bd447c40a389d623e204ac3ab11f1024e1d188f881230e8447c408f8aca23e2046c56711f1022628288f881070e6447c4073873e23e2038c6af11f101be35688f880d71ac447c40698cfa044a030c4cf02f500be003802e80bb19ec29a405b85ee04c2028c67f03a5002600481c680531ff4014402d807200b2025c1010589011e35982ca804f0bdc013403d86fe045201dc37d062900d601c8d7c80471b2414b8434803310d468d8312802f0ce40af4003803e0c8400f8011007a30fc00c88f7058a008c2d28001068e166445582e3043a000c01d8047190a201c00b8ce50069011e000877f0f1603aa00bc2e30006000400b80348077000418240358d7e1af428b80e9176a17f44b3401791f21ac410e82e30002198434a89670c821bb41b783ad146a19b403b892903221e6400b81ea8047007c01d886d036a006447b8011007a23e401a86b104f20a8405883b9056203c412d842f0046048c20983ab0b8602bc04a826504b100ee008803d11f200d435880b1003e09e4150840d00320ee409c81bd04b610bc01183ab0a9e132201ac011007a23e400f827904ee006405882a10d0a176c23288db11ee0b1445a86990472004400088ab05a20dd41b8826903e6079c3c187871252240c3b8872b0f3202e449983431a5a1d4c00d89670b222cc4034806b034a020a00dc29d166500660088857058a004401e801b04ee23e400c832111b61ae445582e3006a1dd4499894b01c500d6494811880371664008803d11f20064352801b04fa004e00988aa8037236c43680c9115624443be893d00350066008803d11f21a9400c803500ba015c142886d125a0c8445a819b058a22ac1b8821d0cd900d616281ef0586007c26d892d0d0a0a842ed831d1155007e008885680331a941d88267061e0ca2008c3b901fe001c46d802111f2060c11a80110d4a007c1d88019044618a404684348033008447c8011000e236c352801f076218540c1805b058607bc47682670d0a176c6b28018803f068401088f90022016c0c188850f36240c0f7800711b6007c2a280890cb9007e01088f90306004402d886d01760bb2008c18311ee023c00f801110da02ec167851b01961e6c0ce8cb5176622d4160805101f6029200fc08f034223dc0c182c3074e1b640b182e10f36) (q (ReplayFast.packedGroup 6 0x1c01088c311ee004c16288db028e2a2c42b81af0ef624643d8807701c209ec11983db054d0076003816d11d9004e00888ed000e008423f82c503da051c42b81af00961dec48c87b100ee10da008c0070042230c16280130022236c47686b9000e01542ca85db1ad60edc00bc32f1381004600982c5000e0084461847f002e00b4008830901ae09dc42b4011800e0084461801708fe23b430f83b7003a004413c899e805b001c01088c3058a004c00b847f11da00b406b802f10ad005e00386930042230c4768cad0a260c4442b83950452233a009c0070042230c00b88ab00820cbc009407181b6034c007404188fe005c45580070042230c197802f10ae234c025402f85aa001a00ec5db027207241ef82a4802f0b1400b82e3000e008446188f704da23b407881470392049c36885850ce2131c02040178612001c01088c311da00ec52e801181ea215a004c071011e02c2003c017000e00440048cad002724bc46d4009802e004c008800711da0024162832f03ea258446780bb060e241c41981970a3622ac65688db05c6161464186bf065a34d42ef801c802b032c1a640138026002403f8013001223b404288b500d6020c1978091020a04041e68075002a00ec0174091810601ac058807907aa023412e4085802e0b1447681f5001200040088007122e1dd43be877b120e24a440087eb0e1a20cc5f3832f190a332c69a88db11561e941c28a43101e1c84324803f0b1e1614467811309820214103407f80f201fc1e9810504ba0f4203fc07901260974051404d865610d200bc01710ad00560418079020a040403f40118022005447b401f89b2162c23a853b0baa1fd45a440158026002452980e6802323dc00b8011058a236c00980090a16294c02680910012013447681f5046a174c009850b14a6001c00f861503561b3408b84f501620dbc04188b504722b0c3ba877b12521e3448c80151096154c03d401583ea00041868a43002a085409c85ad11b20f942c6821e809b001c00980090a16294c00f81ab03fe0134366409180e609bc0a1802f065e05d2026c11709ea013201dc10311b50046009800911da004401d88dd012a053c07788588077294c009800900f200ea008c0090026004403c8091110500465298079002202460e683350145010e03581628027005c00982c50086001c03bc85705ae154c467401794ba0022009c2c50086001c00b801311da215c02a88f7195a35ac2c288da8027005c47680430012001c11481130025005e1628043001223b4529826d003e1b3400b8d5f0c2a03c40a98163015e07e445a809100ee29742a98113047207ec000838302721dd449488db07be0f9c42781551141028e1e883d902020242021c8ed058a010c2ef8055844a23da021c2c50086002400388ed14a6028c2ef858b10ae06bc0cb80bb0eea1df43bd874d12322f2c5ad86150c420b7c36488b50a06079402a40a394a6002416288ed04da007c00b861502a6058c11c81c880af03ac2d34013919e2a2c46d88f70a260f7c25d861f0025010e1628235008600242738958808702a4004401f94a61b2a00ec2ff14121df406e874d018a00744d440138d8616ac4198661151d002600482c48023098436581c10d99002600880071186002442b85990025002600f804311b6230c5298057003e236c52988ed02fe09043ba892914a60334364854102ae05fc45a843509b624b4455826908c2028c23a8679040a002417d40cd82fe22d4476861503fe346c115890f08ee136c2c287c48087001c47680f700861df449e8a69119e215c26885d9019a040e01688aa81ef007c529808184c200ee36586cd0682346a008c0111185007e16288f71186001c4768081003e001c47681f5007622d41728699128e01643ba89070a2e141c3c6879d1066057463a8b890e2902064558c3b120e1e744198c750101001e0038440802f1b2c6af80f6800f001c5b7801681ef18140fc40b5821e10d2003c007002e03dc52983c50d96357c0fc8605016903de1e28a5304aa043c6af843480830ad45fa40178072005a01ac1bb00f20f5200bc8f70082005c16288ed01c2176c01a861f021100d60038485115603dc05d88ed03ea0c1c3ba80e10bb60b8c16688ed000e03842ed80f7017607d4183877b0212187430b82e30e1a1dd43c688cf09ce011408182d3116a07f4096821504321a642728035043d04260fa80d081ef118c00340f58aa6012a077c0290ffa154c4684041800e010426988aa80c701ac0ac404191da01040314089805a154a031c1db000d005e0038017037607541338b24805f02240574017858a236c031802f002e001c47b80d791da07ec3ca877b1232215402581d911662aac3464063805e035c42b402f91ee00bc02588ed002e0b14171861f0392154a017c01711ee00bc42b88ed0c3e0b8c0fd8001000e0cdc11480cf0b16167445a85ad0d321fd43ff87f912ae1dfc4198c3b19e61b042418878805f23b430f800702262974171884710a2213c1ef8138802f00bc00381bb00f207541338017080e0fcc052825d00c6057a04ac0ad115900be003802f015a22aa03dcd8910e500be01788ed00830b1402588db0052154a01ec06f099100be42b814f000d005e0358176800f01ec00b82c51186007c00388ed04fe07d44968685115624543ba89291002) (ReplayFast.packedGroup 6 0x154c00a843504da0d0436640618072010402d88f7195a215a02dc04f11b5016629085c908ae0b1c39a80ec80ab04440b24053896602ac2e64051840222aa027c0230f01013612e81a28007000c461400580de005a001c0030009012e045800480930664002404785660012020c4d7000900fe09a80048077013c00240398642001201bc45d000900be22d80048053117c002402784a60012011c4cd000900862de8004803f1744002401d8512001200cc0f30009005e1138004802b15c40024011982e0012005c9210009001e2df80058042236c0088007098a002c00384c51516215c4768007058a07d4002801902de23da005c50b001630e405a400b800e131400881ab0a82083a002c007098a0014008801c800b23dc00f88ed058a00140fa8059116a0ee4014801100f2002c1c982f100f200541978262800b23b416281f5002e177c0688011003e006428b85070a0623b41628017000e19ec2c58693004601e430a8617000a22d40948393002a0cbc1e7400591da1eec01b877512e21e34216876b0dfe0084008800705ca0afc1d280050e3d005e01088db002e0b14476801f03ea016445a801100f20ee4005801100f20e4c11e80151b0e009c1168070802f007c00c80230052005c2608039119d005e47682c503ea008c00b802f01a100e6197814c805f006428b850711da185c01c87bb006e15b401787ad0efa233c20487551759005e00f82c50042176c6b5801711b500e600080190a2e141c003869311da185c3dd8831107600de0fa83dd128900be01088db0aa2037a00fc2c511ee00a401788ab11da07d400c800700220b8c04c88b5003e02cc06d80d306ee003c467849101b213642818036803f23b40fa8023043a0b8c2ef80ff098e007c095402f8032001c0118029002201e41dc88ed03ea22ac1db8099116a002c00a802f01b6034c007849100b607dc28186b50d6604a40338434805f00bc013401580f20414080825d136e01d409980150361009e008802701d20132017c23501fe0044230820b098e11d403084a111f60152013c011007204340ad84d9017e0194156800f004e128a002c005014208ea014c02111b5008e42b81510043001c23f802111da230c0f688570096133c2a98bff0075007608780810d52346c07184348033006400e88da8033001c01088c302fa0044003801d0042230c00c80ad11da215c0258089115500660038021118600440178529003200fc4554019800e006434982748033001c01088c3002200bc2948023007e22b408a86ab021e0ecc00c402391da215c00880070042230c01780410ffa00a447b81150d560b7c21b83b303fe008a020c0070042230c008804102ce220c68d83b3022901060038021118600440b382df110500be47680070042230c45a82c5005e148400080c90482026c42b87750efa1dec30b861d0ffa200449e8919008e233c45581d9065e1a342ed88b3018e162c1d2846f08e20102023c2eb000e0e1c33e869f002224a43c68a4305b6085410f402f916a0b1411a80070d3e23b4008885703ea090417287750efa1dec3c6873d0e9a24f448c804716be23dc04381390b5a07a41f283e70cce1634017804900a2355c25c80070042230c008850b11da16d4137807a80a30b94286842d0ed604745dd83c0809323b41f383e5017a001c34f8021118600440c382510522087c1c5810b090e047409d40478022001c01088c30c2a23dc28586d108620ecc05a402f85ca001c34f8011070e027429c8299005d010648587a503150076003801d098900de3598040803b2a2c00e402f839e087a013c67108ee009a00ec2c5002200bc127803703aa01e40dd83f304de161419f88ab008e007445a404780f20cf44db812907a900de2428036807f0cbc0a4403780220b1442b88ab000e19f4017824f11da0ee40fa85cf0eea1dec21b81bf1252200438685df15ce087451682a3071e0b4c01f806c805f004401780ad058a215c467804511da07d40008d6b000e01244558037116a245c1c380510eea1dec48389710e1a20cc1778206806f22ac467802f0376004403c81d5058a23b401b82670166036c069805306ee003c338805a806f06ec03c81d504ce00e2017c8ed058a07d46b5800700921a4c1dc801110ae233c05d8045060e1dd43be877b120e1e344b8874d0e1a246441982070492084c149802f1b0e22d402385230a1e00dc2c58abb042e342430b811d085a2cbc1e0403785ca23b40fa8001006d011e0c4806d032601f201bc0070d2623b45188ccb190605a430e8036805f0b144768d6b10ae233c02280bb03ea0c1c3bd870d040e092410982bb0eea001c4558377005e01a445a402f8772004419e852904ce038407c800b08ea13c4272802f008e03540294049802223dc2858048805f09441e4802e80ab0ab40e54053893a12dc5fa404984f630e4265403992a2036401c40418ce21ad4024403982b6043403280bf001d00c66098031185100be09982b8805b2b74009c0b9095d004600388ed0042230c00081fb0022004c30f8693058a00b40f68857035e1dd43bd890702de24a43b689191066014c36089a50a1e148c46d80e1090a16142ed82331156233c5e583e305c62c8c3d2838c805b00e416288ed0c3e07ec00380211186167442a83030ffe236c3bf8a8b035e215a009c01111da))) (q (q (ReplayFast.packedGroup 4 0x1dec39e893d0e1a048c083822f00be092402c81a6802f003442b82c50016103424288ab088a10a4072875b12521372003c0190026005c2698001801a215c46d80c3097e012447b82c5008a0004005840d11561004171821d131a039425a84b307de0c5c33a846d008e09740a2803500f20dbc10481e300aa001a00bc00d0026012447b82c50016103424282671156301423a82fd07de014c62a849f002e075400e801b1169006600588ce8027004c46d885700961c9a009c00d00161034014832f180a11d42638cbb002600b427e8031003100a6006800b081a11d4263802d1341006e006869305c619141c3878312061dc44888421122e14e41a280c5016e1f840f3801b0236047c2ab805c801f003c0064027864e0bcc0604025801a01cc0124023804611ac123402580d6015a011c00d03de0c1c546877b120e067c0c7870d10660924123821b0e0900861628857188e233a008c03b04da1b3436583410021005646d8be710ad003e0398035041a09740528143007a029a006c003009e018401c803b004600a40198037065e1a140208049004e12e42a98015005e1074253843500b600fc0e880650ba61454180877d127a12541ed8021001a075c00782fb028200ac01283fb06ba13ec1a689b707920f1c04b406580c2008c01d8027009e) (ReplayFast.packedGroup 3 0x1d8404f4001801a002400588cf000e10340a7800f025a0002004c00d00160b141a38011119e001c019800900260cbc5ff8025097222d40ed800d0d3207bc02289170eea241c0f288330045004e006800b058a0d1c46788ab00a20c7c5f7877505760114494885715ce0cdc07d8a8880130034008800b119e0b14003814f015a01e442b88ab0982011400288db002a030c28988b50b82020c021806303c6002411b808d008e0132002c00d000e002c20684c7180a11d417e808f00a6001400f4011802223da003ca5d001a0064009800b07720b1442b8347008a001c0f7801711b612fc061804b11ee2fbc54687950efa)) (q (ReplayFast.packedGroup 2 0x7f408c84b50ce211f45b6809301f900060028001001200ec47b4009801a001c5ff8073065e00cc0a18153024212ac013400580022974002885711b6012c47b4001877207b4000800b0042215c167873880030034003800b058a233c1a38009037600040f78013065e09dc24280cf0296215c46d82bb008a) (ReplayFast.packedGroup 0 0xc002800109a50016006800102fa001c005840d0802))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h56 h58 h64 h90 h107 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u26 := (R (R (R Z4030 u56 56) u90 90) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,Z891,(R Z1762 u97 97),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z340 7),(R (R Z3995 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1115,Z2121,(R (R Z3024 u43 43) u60 60)⟩,⟨Z559,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2325,Z3325⟩,⟨(R u71 Z749 71),Z1563,(R Z2482 u128 128),Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,Z935,Z1854,Z2772⟩,⟨⟨(R u1 Z405 1),Z4038,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1148 7),(R Z2167 u122 122),(R u57 Z3123 57)⟩,⟨Z615,(R Z1389 u123 123),Z2348,Z3384⟩,⟨Z777,Z1588,(R u121 Z2532 121),Z3618⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,Z982,(R u37 Z1911 37),Z2806⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,Z1187,Z2241,(R (R Z3183 u30 30) u58 58)⟩,⟨Z680,(R Z1468 u30 30),Z2372,Z3443⟩,⟨Z805,(R (R Z1631 u28 28) u64 64),Z2594,Z3670⟩⟩,⟨⟨⟨Z284,Z3965,Z284,Z284⟩,Z1054,(R (R Z2035 u39 39) u56 56),(R u57 Z2923 57)⟩,⟨⟨(R Z490 u90 90),Z4147,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1235,(R u124 Z2268 124),(R Z3234 u64 64)⟩,⟨(R u7 Z713 7),Z1535,(R u107 Z2415 107),Z3512⟩,⟨Z859,Z1727,Z2657,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u101 Z2734 101)⟩,⟨⟨Z360,Z4001,Z360,Z360⟩,Z1125,Z2132,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z571 u28 28),Z1341,Z2333,Z3333⟩,⟨Z759,Z1568,(R Z2487 u128 128),Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,(R u37 Z1876 37),Z2784⟩,⟨⟨(R u65 Z424 65),Z4045,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),(R u107 Z2201 107),(R u121 Z3137 121)⟩,⟨Z628,(R Z1393 u123 123),Z2356,Z3390⟩,⟨Z787,Z1592,Z2548,Z3635⟩⟩,⟨⟨⟨Z178,Z3941,Z178,Z178⟩,(R Z994 u28 28),(R u101 Z1932 101),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨(R u26 Z459 26),Z4107,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1199,(R u107 Z2253 107),(R (R Z3205 u122 122) u128 128)⟩,⟨Z690,Z1487,Z2376,Z3451⟩,⟨Z811,Z1638,Z2618,Z3692⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3974,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1075 u69 69),(R (R Z2060 u103 103) u120 120),(R u57 Z2927 57)⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2281 37),Z3252⟩,⟨(R u7 Z720 7),Z1542,(R Z2432 u103 103),Z3522⟩,⟨Z868,(R Z1734 u33 33),Z2676,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3821,Z35,Z35⟩,(R Z914 u90 90),Z1822,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1129,(R Z2141 u58 58),Z3105⟩,⟨Z586,(R Z1362 u28 28),Z2340,Z3339⟩,⟨Z768,Z1579,(R u57 Z2499 57),Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z964 u67 67),(R u101 Z1892 101),Z2797⟩,⟨⟨Z436,Z4058,Z436,Z436⟩,(R u71 Z1171 71),(R (R u107 Z2219 107) u123 123),(R u121 Z3144 121)⟩,⟨Z641,(R u124 Z1429 124),Z2362,Z3425⟩,⟨Z795,Z1598,(R Z2566 u58 58),Z3653⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3951,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1025,(R u101 Z1937 101),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z470,Z4112,Z470,Z470⟩,Z1210,(R u124 (R u107 Z2259 107) 124),(R (R Z3210 u122 122) u128 128)⟩,⟨Z699,Z1496,Z2382,Z3469⟩,⟨Z833,(R Z1654 u128 128),Z2630,Z3708⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3980,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1097 u30 30),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨(R u107 Z523 107),Z4157,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u121 Z1274 121),(R u37 Z2296 37),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u71 Z733 71),Z1554,Z2444,Z3540⟩,⟨Z877,Z1752,(R u124 Z2687 124),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,Z1843,Z2760⟩,⟨⟨(R u1 Z389 1),Z4015,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1141 7),Z2154,(R u57 Z3112 57)⟩,⟨Z599,(R Z1366 u28 28),Z2344,Z3373⟩,⟨Z772,Z1583,(R u121 Z2519 121),Z3614⟩⟩,⟨⟨⟨Z155,Z3879,Z155,Z155⟩,Z973,(R u37 Z1906 37),(R Z2801 u120 120)⟩,⟨⟨(R u26 Z450 26),Z4067,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1177,Z2223,Z3158⟩,⟨Z652,(R u124 Z1440 124),Z2368,Z3433⟩,⟨Z799,Z1606,(R Z2588 u122 122),Z3663⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3958,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1047 u5 5),Z1957,(R u57 Z2919 57)⟩,⟨⟨Z481,Z4135,Z481,Z481⟩,Z1222,(R u124 Z2263 124),Z3230⟩,⟨Z703,Z1528,(R (R Z2408 u39 39) u43 43),Z3501⟩,⟨(R u65 Z847 65),(R Z1658 u128 128),(R Z2646 u123 123),Z3715⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3990,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1105,(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u107 Z535 107),(R (R Z4164 u56 56) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u121 Z1280 121),(R u101 Z2310 101),Z3321⟩,⟨(R u71 Z742 71),Z1558,(R Z2458 u64 64),Z3566⟩,⟨(R u26 Z881 26),Z1758,Z2700,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,Z894,(R Z1763 u97 97),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z341 7),Z3997,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,Z2124,(R u124 Z3098 124)⟩,⟨(R Z567 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2329,Z3327⟩,⟨(R u71 Z751 71),Z1564,(R Z2484 u128 128),Z3574⟩⟩,⟨⟨⟨Z61,Z3850,Z61,Z61⟩,(R Z943 u3 3),Z1856,Z2773⟩,⟨⟨(R u65 Z415 65),Z4041,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1149 7),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨(R Z620 u5 5),(R Z1390 u123 123),Z2349,Z3385⟩,⟨Z778,Z1589,(R Z2537 u97 97),Z3619⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,Z989,(R u37 Z1912 37),Z2817⟩,⟨⟨(R u26 Z456 26),(R (R Z4075 u56 56) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1193,(R u107 Z2250 107),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z682,(R Z1469 u30 30),Z2373,Z3445⟩,⟨Z807,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2604,Z3689⟩⟩,⟨⟨⟨Z287,Z3968,Z287,Z287⟩,Z1056,Z2052,(R u57 Z2924 57)⟩,⟨⟨(R Z492 u90 90),Z4148,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),(R u124 Z2269 124),(R Z3235 u64 64)⟩,⟨(R u7 Z714 7),Z1536,Z2418,Z3515⟩,⟨Z864,Z1728,Z2663,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,(R u107 Z1799 107),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1126,Z2135,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R Z572 u28 28),Z1358,Z2335,Z3334⟩,⟨Z761,Z1569,(R u57 Z2490 57),Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R u37 Z1885 37),Z2786⟩,⟨⟨(R u65 Z427 65),(R (R Z4046 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1165 71),(R u107 Z2203 107),(R u121 Z3138 121)⟩,⟨Z631,Z1425,Z2358,Z3395⟩,⟨Z788,Z1594,(R Z2562 u58 58),Z3644⟩⟩,⟨⟨⟨Z179,Z3943,Z179,Z179⟩,(R Z996 u28 28),(R u101 Z1933 101),Z2843⟩,⟨⟨(R u26 Z460 26),Z4108,(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1205 u56 56),(R u107 Z2254 107),(R (R Z3206 u122 122) u128 128)⟩,⟨Z693,Z1489,Z2377,Z3454⟩,⟨(R u1 Z814 1),Z1644,Z2621,Z3701⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3975,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,(R (R Z2061 u103 103) u120 120),(R u57 Z2928 57)⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4153,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,(R u57 Z1248 57),(R u37 Z2285 37),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u7 Z722 7),Z1546,Z2435,Z3524⟩,⟨(R u26 Z869 26),(R Z1735 u33 33),Z2677,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,Z1839,Z2748⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1135 7),(R Z2142 u58 58),(R u57 Z3106 57)⟩,⟨Z594,(R Z1363 u28 28),Z2341,Z3341⟩,⟨Z769,Z1580,(R u57 Z2503 57),Z3596⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z966 u67 67),(R u101 Z1901 101),Z2798⟩,⟨⟨Z440,Z4059,Z440,Z440⟩,(R u71 Z1172 71),(R (R u107 Z2220 107) u123 123),(R u121 Z3149 121)⟩,⟨Z644,(R u124 Z1430 124),Z2365,Z3427⟩,⟨Z796,Z1600,(R Z2567 u58 58),Z3654⟩⟩,⟨⟨⟨Z261,Z3954,Z261,Z261⟩,Z1028,(R u101 Z1938 101),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨Z473,Z4113,Z473,Z473⟩,Z1213,Z2260,Z3211⟩,⟨Z700,Z1497,Z2385,Z3471⟩,⟨(R u65 Z840 65),(R Z1655 u128 128),(R Z2641 u123 123),Z3710⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3982,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1098 u30 30),(R (R Z2086 u33 33) u43 43),(R u121 Z2941 121)⟩,⟨⟨Z525,(R (R Z4158 u56 56) u120 120),Z525,Z525⟩,(R u121 Z1276 121),Z2299,Z3317⟩,⟨(R u71 Z736 71),Z1555,Z2450,Z3550⟩,⟨(R u26 Z878 26),Z1753,(R u124 Z2688 124),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,Z924,Z1844,Z2762⟩,⟨⟨(R u1 Z392 1),Z4016,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1143 7),Z2158,(R u57 Z3116 57)⟩,⟨Z602,Z1372,Z2345,Z3375⟩,⟨Z774,Z1584,(R u121 Z2523 121),Z3615⟩⟩,⟨⟨⟨Z156,Z3880,Z156,Z156⟩,Z974,(R u37 Z1907 37),(R Z2802 u120 120)⟩,⟨⟨(R u26 Z452 26),Z4070,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1182,Z2234,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z675 u30 30),(R Z1441 u90 90),Z2369,Z3434⟩,⟨Z800,(R (R Z1627 u28 28) u30 30),(R Z2589 u122 122),Z3665⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3960,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1048 u5 5),Z2022,(R u57 Z2920 57)⟩,⟨⟨Z484,(R (R Z4136 u56 56) u120 120),Z484,Z484⟩,Z1225,(R u124 Z2265 124),Z3231⟩,⟨Z704,Z1529,(R u107 Z2409 107),Z3508⟩,⟨(R u65 Z849 65),Z1712,Z2647,Z3733⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3992,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1106,(R u121 (R u107 Z2102 107) 121),(R u57 Z3010 57)⟩,⟨⟨(R u107 Z538 107),Z4167,(R u107 Z538 107),(R u107 Z538 107)⟩,(R Z1282 u90 90),(R u101 Z2311 101),Z3322⟩,⟨(R u71 Z745 71),Z1559,(R Z2459 u64 64),Z3568⟩,⟨(R u26 Z882 26),(R Z1759 u97 97),(R u37 Z2703 37),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,Z897,Z1765,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z342 7),Z3998,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1123,Z2126,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z569 u28 28),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2330,Z3328⟩,⟨Z754,Z1565,(R Z2485 u128 128),Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,Z1866,(R Z2776 u56 56)⟩,⟨⟨(R u65 Z418 65),Z4043,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1151,(R Z2169 u122 122),(R u121 Z3132 121)⟩,⟨(R Z621 u5 5),(R Z1391 u123 123),Z2351,Z3386⟩,⟨Z780,Z1590,Z2541,Z3620⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,(R Z991 u28 28),(R u37 Z1913 37),Z2824⟩,⟨⟨(R u26 Z457 26),Z4077,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1194,(R u107 Z2251 107),Z3193⟩,⟨Z685,(R Z1470 u30 30),Z2374,Z3446⟩,⟨Z809,Z1633,Z2615,Z3690⟩⟩,⟨⟨⟨Z290,Z3971,Z290,Z290⟩,Z1058,Z2055,(R u57 Z2925 57)⟩,⟨⟨Z493,(R (R Z4149 u56 56) u120 120),Z493,Z493⟩,(R u57 (R u26 Z1242 26) 57),Z2276,(R Z3236 u64 64)⟩,⟨(R u7 Z716 7),Z1540,(R u107 Z2420 107),Z3519⟩,⟨Z865,Z1729,(R (R Z2668 u56 56) u60 60),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,Z909,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z365 71),Z4005,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1127,(R Z2138 u58 58),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z575,Z1360,Z2336,Z3335⟩,⟨Z764,Z1571,(R u57 Z2493 57),Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2788⟩,⟨⟨(R u65 Z430 65),Z4048,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1167 71),(R u107 Z2205 107),(R u121 Z3142 121)⟩,⟨Z632,Z1426,Z2359,Z3412⟩,⟨Z791,Z1595,(R Z2563 u58 58),Z3645⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,Z998,(R u101 Z1934 101),Z2847⟩,⟨⟨Z462,Z4109,Z462,Z462⟩,(R Z1206 u56 56),(R u124 (R u107 Z2255 107) 124),(R (R Z3207 u122 122) u128 128)⟩,⟨Z694,Z1494,Z2379,Z3456⟩,⟨(R u1 Z817 1),Z1649,Z2623,Z3703⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z3976 u56 56) u120 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1079,Z2064,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z4154 u56 56) u120 120),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u57 Z1251 57),(R u37 Z2291 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u7 Z723 7),(R Z1547 u90 90),Z2437,Z3531⟩,⟨(R u26 Z873 26),Z1749,(R u124 Z2681 124),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,Z1840,Z2753⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1137 7),(R Z2143 u58 58),(R u57 Z3110 57)⟩,⟨Z595,(R Z1364 u28 28),Z2342,Z3353⟩,⟨Z770,Z1581,(R Z2511 u33 33),Z3610⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,Z970,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2799⟩,⟨⟨(R u26 Z443 26),(R (R Z4061 u56 56) u120 120),(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1174 71),(R (R u107 Z2221 107) u123 123),(R u121 Z3150 121)⟩,⟨(R Z647 u69 69),(R u124 Z1438 124),Z2366,Z3430⟩,⟨Z797,Z1603,Z2570,Z3658⟩⟩,⟨⟨⟨Z264,Z3955,Z264,Z264⟩,Z1032,(R u101 Z1939 101),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,Z1219,(R u124 Z2261 124),Z3225⟩,⟨Z701,Z1498,Z2392,Z3477⟩,⟨(R u65 Z843 65),(R Z1656 u128 128),(R Z2642 u123 123),Z3712⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3984,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1101 u30 30),(R u121 (R u107 Z2093 107) 121),(R u121 Z2942 121)⟩,⟨⟨(R u107 Z526 107),Z4160,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3318⟩,⟨(R u71 Z739 71),Z1556,(R Z2456 u64 64),Z3563⟩,⟨(R u26 Z879 26),Z1755,(R u124 Z2693 124),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,Z1848,Z2770⟩,⟨⟨(R u1 Z398 1),Z4034,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R Z2164 u122 122),(R u57 Z3117 57)⟩,⟨Z605,Z1373,Z2346,Z3380⟩,⟨Z775,Z1585,(R u121 Z2525 121),Z3616⟩⟩,⟨⟨⟨Z157,Z3881,Z157,Z157⟩,Z976,(R u37 Z1909 37),(R Z2803 u120 120)⟩,⟨⟨Z453,Z4072,Z453,Z453⟩,Z1183,Z2236,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R Z678 u30 30),Z1447,Z2370,Z3437⟩,⟨Z802,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2591 u122 122),Z3666⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3961,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1049 u5 5),Z2029,(R u57 Z2921 57)⟩,⟨⟨(R Z487 u90 90),Z4138,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1231 u120 120),(R u124 Z2266 124),(R Z3232 u64 64)⟩,⟨(R u7 Z707 7),Z1530,Z2411,Z3509⟩,⟨(R u65 Z854 65),Z1724,Z2650,Z3746⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3993,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1109,(R u121 (R u107 Z2106 107) 121),(R u57 Z3012 57)⟩,⟨(R Z540 u67 67),(R (R (R u26 Z1309 26) u28 28) u30 30),(R u101 Z2316 101),Z3323⟩,⟨(R u71 Z746 71),Z1560,(R Z2460 u64 64),Z3569⟩,⟨(R u26 Z884 26),(R Z1760 u97 97),(R u37 Z2706 37),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3792,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z902,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z344 7),Z4000,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1124,Z2128,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R Z570 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2332,Z3331⟩,⟨Z758,Z1566,(R Z2486 u128 128),Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,Z1868,(R Z2777 u56 56)⟩,⟨⟨(R u65 Z421 65),Z4044,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1161 71),(R u107 Z2198 107),(R u121 Z3136 121)⟩,⟨(R Z625 u5 5),(R Z1392 u123 123),Z2353,Z3388⟩,⟨Z782,Z1591,Z2547,Z3632⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3940,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z992 u28 28),(R u37 Z1915 37),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨Z458,Z4105,Z458,Z458⟩,Z1196,(R u124 (R u107 Z2252 107) 124),Z3194⟩,⟨Z688,(R Z1472 u30 30),Z2375,Z3449⟩,⟨Z810,Z1637,Z2616,Z3691⟩⟩,⟨⟨⟨Z293,Z3973,Z293,Z293⟩,(R Z1072 u69 69),(R (R Z2058 u103 103) u120 120),(R u57 Z2926 57)⟩,⟨⟨Z496,Z4151,Z496,Z496⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2278 37),Z3237⟩,⟨(R u7 Z719 7),Z1541,(R u107 Z2427 107),Z3521⟩,⟨(R u26 Z866 26),Z1732,(R u124 Z2675 124),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3820,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z911 u90 90),Z1818,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1128,(R Z2140 u58 58),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨Z578,Z1361,Z2339,Z3337⟩,⟨Z765,Z1572,(R u57 Z2497 57),Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R u101 Z1891 101),Z2796⟩,⟨⟨(R u65 Z431 65),Z4053,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1169 71),(R (R u107 Z2217 107) u123 123),(R u121 Z3143 121)⟩,⟨Z635,(R u124 Z1427 124),Z2361,Z3424⟩,⟨Z794,Z1597,(R Z2565 u58 58),Z3651⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3948,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1003,(R u101 Z1936 101),Z2850⟩,⟨⟨Z467,(R (R Z4110 u56 56) u120 120),Z467,Z467⟩,Z1209,(R u124 (R u107 Z2257 107) 124),(R Z3209 u122 122)⟩,⟨Z695,Z1495,Z2380,Z3458⟩,⟨(R u1 Z823 1),Z1653,Z2626,Z3707⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3978,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1080,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,(R u57 Z1253 57),(R u37 Z2294 37),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u7 Z725 7),Z1553,Z2439,Z3534⟩,⟨(R u26 Z875 26),Z1750,(R u124 Z2682 124),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1842,Z2758⟩,⟨⟨Z386,(R (R Z4013 u56 56) u120 120),Z386,Z386⟩,(R u7 Z1139 7),Z2148,(R u57 Z3111 57)⟩,⟨Z598,(R Z1365 u28 28),Z2343,Z3372⟩,⟨Z771,Z1582,(R u121 Z2516 121),Z3613⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,Z971,Z1905,(R Z2800 u120 120)⟩,⟨⟨(R u26 Z446 26),Z4063,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1175 71),(R (R u107 Z2222 107) u123 123),Z3155⟩,⟨(R Z651 u69 69),(R u124 Z1439 124),Z2367,Z3432⟩,⟨Z798,Z1604,Z2579,Z3661⟩⟩,⟨⟨⟨Z267,(R (R Z3956 u56 56) u120 120),Z267,Z267⟩,(R Z1046 u5 5),(R u101 Z1940 101),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨Z479,Z4134,Z479,Z479⟩,Z1220,Z2262,Z3228⟩,⟨Z702,Z1499,(R (R Z2404 u39 39) u43 43),Z3488⟩,⟨(R u65 Z845 65),(R Z1657 u128 128),(R Z2644 u123 123),Z3713⟩⟩,⟨⟨⟨Z334,Z3987,Z334,Z334⟩,(R Z1102 u30 30),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨(R u107 Z529 107),(R (R Z4163 u56 56) u120 120),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u121 Z1279 121),(R u101 Z2307 101),Z3319⟩,⟨(R u71 Z740 71),Z1557,Z2457,Z3564⟩,⟨Z880,Z1756,(R Z2696 u120 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,Z1850,Z2771⟩,⟨⟨(R u1 Z404 1),Z4035,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u7 Z1146 7),(R Z2166 u122 122),(R u57 Z3118 57)⟩,⟨Z609,Z1375,Z2347,Z3382⟩,⟨Z776,Z1586,(R u121 Z2529 121),Z3617⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,Z980,(R u37 Z1910 37),(R Z2805 u120 120)⟩,⟨⟨(R u26 Z454 26),Z4073,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1184,Z2238,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z679,Z1461,Z2371,Z3439⟩,⟨Z804,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2592 u122 122),Z3668⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3963,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1051,(R (R Z2034 u39 39) u56 56),(R u57 Z2922 57)⟩,⟨⟨(R Z489 u90 90),Z4139,(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1233 u120 120),Z2267,(R Z3233 u64 64)⟩,⟨(R u7 Z710 7),Z1534,(R u107 Z2414 107),Z3510⟩,⟨(R u65 Z856 65),Z1726,Z2651,Z3752⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3994,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1112,Z2117,(R u57 Z3014 57)⟩,⟨Z546,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u101 Z2317 101),Z3324⟩,⟨(R u71 Z748 71),Z1562,(R Z2461 u64 64),Z3570⟩,⟨Z887,(R Z1761 u97 97),(R u37 Z2710 37),Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
