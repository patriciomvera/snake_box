import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2472809 : Store4 := (node (node (node (node (node (lf 2113570) (lf 11879702699) (lf 48934106488855) (lf 17114833147)) (node (lf 14429642899) (lf 1396149973036711974) (lf 140202699612319) (lf 3195163)) (node (lf 1335331) (lf 106115691372719) (lf 1071983720075411622) (lf 3539273)) (node (lf 10920688686960707141640) (lf 1044949476249747592) (lf 69826572574827) (lf 3506547))) (node (node (lf 9731907717) (lf 62125695688745) (lf 6241869851) (lf 139105000063196)) (node (lf 1270064576834289691) (lf 12953526455) (lf 123709958095056) (lf 3457321)) (node (lf 24741763391523) (lf 1441187619047604256) (lf 1925227) (lf 3539287)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 140203773485231) (lf 3473791))) (node (node (lf 112161729912964) (lf 97318524526761) (lf 6510321755) (lf 140203706269886)) (node (lf 4228128799) (lf 9224227823600260169882) (lf 15772442787) (lf 3424565)) (node (lf 125905692565637) (lf 55530505183301) (lf 68727060930661) (lf 3391845)) (node (lf 129204361715875) (lf 62128917192721) (lf 132507192074449) (lf 2064508))) (node (node (lf 11879456905) (lf 8855234388183685070992) (lf 69825498701915) (lf 3547567)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 1062977070777794724) (lf 3375425)) (node (lf 127004935774371) (lf 15436677319) (lf 130307900350637) (lf 3211631)) (node (lf 6936768500368374268044) (lf 1761491) (lf 2056419) (lf 6936768500368374268044)))) (node (node (node (lf 10872832132) (lf 11745452199) (lf 12617996333166656897046) (lf 17114816747)) (node (lf 118209782145171) (lf 11437260579116744491030) (lf 1144036915530088606) (lf 3359011)) (node (lf 6644097059) (lf 140200686117023) (lf 132506789404873) (lf 3260747)) (node (lf 92919941079177) (lf 876635) (lf 69826438324327) (lf 3219847))) (node (node (lf 110512261111941) (lf 62125695672361) (lf 14967087323) (lf 139104060407996)) (node (lf 119857371898002) (lf 1531963) (lf 123709957996704) (lf 3326251)) (node (lf 6778298403) (lf 1441187619047604256) (lf 109412288176133265261609002) (lf 3244383)) (node (lf 32438747504683) (lf 15906480325) (lf 1144046262788341934) (lf 131952938975276))) (node (node (lf 1433745) (lf 132503030849705) (lf 8389402717) (lf 3195139)) (node (lf 6375596055) (lf 139101174472877) (lf 1603340847750594596) (lf 3359031)) (node (lf 30239321546787) (lf 15369576645) (lf 68727060930605) (lf 3539301)) (node (lf 1053937981860438178) (lf 132505178579089) (lf 1085498367919587504) (lf 1053937981860438178))) (node (node (lf 14027202705) (lf 417827) (lf 69825498701855) (lf 3293449)) (node (lf 53330676293663) (lf 34638576148511) (lf 1612349146651181126) (lf 3506497)) (node (lf 100617059360931) (lf 44535120453641) (lf 132507057823917) (lf 3342703)) (node (lf 8707709974640019669132) (lf 14430134419) (lf 1859763) (lf 8707709974640019669132)))) (node (node (node (lf 13221601413) (lf 16040452263) (lf 122060220809414) (lf 16846119099)) (node (lf 101165808402568) (lf 105015642742935) (lf 12986944728738600517664) (lf 3178789)) (node (lf 12013838499) (lf 140200551866543) (lf 132506789388457) (lf 3457357)) (node (lf 128105521160359) (lf 1925339) (lf 13503584176538450182190) (lf 3441021))) (node (node (lf 13490266249) (lf 35737416572945) (lf 14967070931) (lf 1720444884831944766)) (node (lf 2214813709) (lf 11585104751532957843482) (lf 6778806307) (lf 3457325)) (node (lf 6778363941) (lf 106115691421857) (lf 9224444023324234498218) (lf 3375457)) (node (lf 10994736881380318601250) (lf 1712209) (lf 62129856716849) (lf 1523770))) (node (node (lf 3288473613) (lf 132503030833321) (lf 16980353243) (lf 3260675)) (node (lf 12819112095) (lf 138551351550124) (lf 130307766132963) (lf 3506487)) (node (lf 56628540153895) (lf 13758931077) (lf 59930162339885) (lf 3457383)) (node (lf 11068262641749675245580) (lf 132506252353681) (lf 1085497268139327664) (lf 11068262641749675245580))) (node (node (lf 12013756563) (lf 12550856883) (lf 12913153249393756520478) (lf 3244303)) (node (lf 53330676293649) (lf 69823216672815) (lf 13208364209366475784230) (lf 3227973)) (node (lf 819750800968704162) (lf 12101460469257547055112) (lf 139104127590605) (lf 3457393)) (node (lf 7449485359) (lf 1802450) (lf 8389615723) (lf 7449485359)))) (node (node (node (lf 40134926016521) (lf 26941189365801) (lf 53332287348809) (lf 208915598884956)) (node (lf 101165808402568) (lf 828762948696850582) (lf 123710025212113) (lf 3326247)) (node (lf 15235080355) (lf 7084410014100092207262) (lf 1080992019110461608) (lf 3408215)) (node (lf 128104984289417) (lf 7315529805) (lf 140203907735783) (lf 3359103))) (node (node (lf 5167751181) (lf 91880723694654925561987088) (lf 16846119067) (lf 140203773386943)) (node (lf 761889) (lf 9224227824150620029098) (lf 15772459235) (lf 3211569)) (node (lf 125905692565667) (lf 869299194305052832) (lf 62129722712109) (lf 3490145)) (node (lf 102815948431523) (lf 53331750395921) (lf 13577312605488510795824) (lf 1835104))) (node (node (lf 82209907429036952849055752) (lf 106114751733905) (lf 16980353229) (lf 3350935)) (node (lf 14966579355) (lf 35738356244511) (lf 1062977070778040516) (lf 3440955)) (node (lf 10847144907794660253730) (lf 56630687899719) (lf 132507057873125) (lf 3539307)) (node (lf 103915728511147) (lf 1080987069898653840) (lf 811091) (lf 103915728511147))) (node (node (lf 152835740385303) (lf 12550824083) (lf 123710025195679) (lf 3490065)) (node (lf 12953329809) (lf 106115691405495) (lf 1071984270166999238) (lf 3408201)) (node (lf 1384489) (lf 1044949476249747652) (lf 8855504637150434525356) (lf 3359091)) (node (lf 4228243495) (lf 1761367) (lf 8523833435) (lf 4228243495))))) (node (node (node (node (lf 1204357) (lf 11879702695) (lf 52232641470487) (lf 16980599019)) (node (lf 12282224791) (lf 1396149973036711958) (lf 140202699579551) (lf 3490077)) (node (lf 2617548835) (lf 106115691372703) (lf 132506789404901) (lf 3162443)) (node (lf 1333088032240467976) (lf 1044949476249731208) (lf 69826572574823) (lf 3252619))) (node (node (lf 92918464454789) (lf 62126769446959) (lf 6376087635) (lf 139105000063164)) (node (lf 102815008776339) (lf 12416639145) (lf 1013431976714698912) (lf 3522857)) (node (lf 2751766563) (lf 175926223028272) (lf 7449976939) (lf 3342681)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 140203773452463) (lf 3506559))) (node (node (lf 385055) (lf 106114751783085) (lf 8389369947) (lf 1148555359906676926)) (node (lf 6375612447) (lf 106115557187757) (lf 1876069) (lf 3473717)) (node (lf 774711505958748292) (lf 178125984563269) (lf 62129722662989) (lf 3424613)) (node (lf 129205167055019) (lf 132505178579145) (lf 132507192074417) (lf 2080894))) (node (node (lf 14026940553) (lf 1466419) (lf 53332690034719) (lf 3178761)) (node (lf 1318945) (lf 69823350956079) (lf 1892455) (lf 3408193)) (node (lf 100617059377319) (lf 15436792007) (lf 139104127639725) (lf 3244399)) (node (lf 8707709976289488486564) (lf 1794259) (lf 2056403) (lf 8707709976289488486564)))) (node (node (node (lf 11074084997) (lf 12819226795) (lf 12617969311018801217558) (lf 17114816731)) (node (lf 118209782210711) (lf 101717107859607) (lf 1843297) (lf 3391779)) (node (lf 87650737709102135901454371) (lf 105015911309487) (lf 132506789404841) (lf 3293515)) (node (lf 128104447402149) (lf 181426532859980) (lf 69826438291503) (lf 3375485))) (node (node (lf 11342585993) (lf 35737416605713) (lf 14832853203) (lf 2089087)) (node (lf 119859250970779) (lf 11584834533905444192282) (lf 123709823778976) (lf 3375405)) (node (lf 3020234789) (lf 175926222913568) (lf 16040960235) (lf 3277151)) (node (lf 32438613270563) (lf 13758931085) (lf 1144045712696983726) (lf 1409068))) (node (node (lf 1433759) (lf 132504104607919) (lf 8389369933) (lf 3219847)) (node (lf 6375858207) (lf 105565801365676) (lf 1603336999258325028) (lf 3408183)) (node (lf 56627600613411) (lf 13490495621) (lf 62129722466349) (lf 3359079)) (node (lf 1053944579064430763) (lf 132506252353737) (lf 8892402629997261095088) (lf 1053944579064430763))) (node (node (lf 7674638256168252833928) (lf 3959873587) (lf 69825364451415) (lf 3326221)) (node (lf 4362346513) (lf 69823216705591) (lf 1612349146651181094) (lf 3522881)) (node (lf 127005338427555) (lf 48933166948361) (lf 139104396091597) (lf 3375473)) (node (lf 8707709976289488437388) (lf 14698569875) (lf 1728691) (lf 8707709976289488437388)))) (node (node (node (lf 13221798021) (lf 16040583343) (lf 122060220809366) (lf 2072701)) (node (lf 10738647176) (lf 7010591510958326464662) (lf 12986944728738600452128) (lf 3211559)) (node (lf 15235063971) (lf 140200551866527) (lf 128108474212521) (lf 3195219)) (node (lf 128104447402121) (lf 15705260236) (lf 132507192090855) (lf 3473789))) (node (node (lf 900812294115631236) (lf 62126769446953) (lf 16846151899) (lf 1720444884026638398)) (node (lf 6241394715) (lf 11585104749883086422042) (lf 7181492323) (lf 3522861)) (node (lf 10773348923201055662114) (lf 7121298999747529801888) (lf 1941613) (lf 3408225)) (node (lf 96218878664867) (lf 53331750395977) (lf 1657386792662171728) (lf 1572928))) (node (node (lf 3288473609) (lf 106114751766673) (lf 15101305037) (lf 3285391)) (node (lf 14966595743) (lf 1564735) (lf 130307766132933) (lf 3522871)) (node (lf 56628540137507) (lf 15369543813) (lf 68726792233005) (lf 3506535)) (node (lf 11068532859376786292772) (lf 1080987069898653896) (lf 1007715) (lf 11068532859376786292772))) (node (node (lf 945853788618670227) (lf 12282388643) (lf 12913288357382577635358) (lf 3260687)) (node (lf 12953329823) (lf 69823216672799) (lf 131407277777063) (lf 3342661)) (node (lf 1035923583082487970) (lf 12101460473106039095304) (lf 139104127590573) (lf 3482023)) (node (lf 3154468903) (lf 1720516) (lf 8389615707) (lf 3154468903)))) (node (node (node (lf 145138219352073) (lf 35737416622125) (lf 189121973370952) (lf 1711436586065690716)) (node (lf 12349341832) (lf 855785096552431766) (lf 123710025212065) (lf 3375401)) (node (lf 12013887651) (lf 9371810785588751483038) (lf 1049465172316979368) (lf 3424599)) (node (lf 6789194545579406164104) (lf 7315497029) (lf 132507192058031) (lf 3383707))) (node (node (lf 1207006484530069517) (lf 91882494649641645491191848) (lf 9224371956933029675162) (lf 140204511707358)) (node (lf 1279072873855795212) (lf 9224227824150620029082) (lf 15369789603) (lf 3309873)) (node (lf 95119098552453) (lf 869299194036617376) (lf 68726792478821) (lf 3514795)) (node (lf 129204227498147) (lf 62128917192777) (lf 1657386792661942320) (lf 1867876))) (node (node (lf 10805715085) (lf 132504104607913) (lf 1135030266232520908) (lf 3449251)) (node (lf 12819095703) (lf 69823350956091) (lf 1062977070778040484) (lf 3522875)) (node (lf 10847144912193109418018) (lf 179227241136199) (lf 139104396091627) (lf 3178861)) (node (lf 103915460059301) (lf 1728595) (lf 811059) (lf 103915460059301))) (node (node (lf 152837887868951) (lf 837769598262853778) (lf 140202833862871) (lf 3211543)) (node (lf 15100813457) (lf 106115691405487) (lf 1071984270166999206) (lf 3424585)) (node (lf 26940786663461) (lf 936859236700815496) (lf 9298240007368015970476) (lf 3391859)) (node (lf 7449468967) (lf 48934106587207) (lf 8523833403) (lf 7449468967))))) (node (node (node (node (lf 1335429) (lf 12819243183) (lf 52232641372183) (lf 16980599003)) (node (lf 14429708439) (lf 1396146124410372118) (lf 1008928926708973726) (lf 3522845)) (node (lf 6644080675) (lf 140200686117047) (lf 128108608659657) (lf 3195211)) (node (lf 1333091880732508168) (lf 745549) (lf 62129856897071) (lf 3449251))) (node (node (lf 11342520453) (lf 35737416605737) (lf 6376087579) (lf 139104999932092)) (node (lf 120409073868947) (lf 12953526441) (lf 123709958095008) (lf 3244331)) (node (lf 55528088969251) (lf 175926223028256) (lf 7315742763) (lf 3359067)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 1080995317913796782) (lf 3539327))) (node (node (lf 148437157003280) (lf 132503030849709) (lf 68725987057741) (lf 3162371)) (node (lf 4228112411) (lf 139101174472891) (lf 59930162520101) (lf 3506485)) (node (lf 1026915284114751620) (lf 178127595208773) (lf 62129722662957) (lf 3457381)) (node (lf 129205167022243) (lf 132506252353741) (lf 132507057660081) (lf 129205167022243))) (node (node (lf 11879587985) (lf 450611) (lf 69825498701911) (lf 3211529)) (node (lf 4362346527) (lf 69823350956063) (lf 61029808365607) (lf 3440961)) (node (lf 127005338443943) (lf 1646665) (lf 139104396091621) (lf 3285391)) (node (lf 8707655931444491223180) (lf 1728659) (lf 2056371) (lf 8707655931444491223180)))) (node (node (node (lf 13221568645) (lf 16040452267) (lf 12617996333166656798742) (lf 17114816699)) (node (lf 963870386419851410) (lf 105015642841239) (lf 12986944728738600517712) (lf 3457315)) (node (lf 11208532131) (lf 105015911309471) (lf 128108608430249) (lf 3342667)) (node (lf 97318121824393) (lf 1794253) (lf 13503521126143666995246) (lf 3391869))) (node (node (lf 13490069641) (lf 62126769446957) (lf 16846135515) (lf 1720444884832075870)) (node (lf 119859250946194) (lf 11585104751532957909034) (lf 6913040483) (lf 3391789)) (node (lf 55528357437477) (lf 106115691421881) (lf 15906726059) (lf 3318163)) (node (lf 58827831877675) (lf 15906611405) (lf 1974385) (lf 102266795671606))) (node (node (lf 11678236816) (lf 106114751766697) (lf 15101305051) (lf 3227907)) (node (lf 86441664369572614550798358) (lf 138551351550138) (lf 13134568224772871192612) (lf 3424567)) (node (lf 30239724216359) (lf 125907571875973) (lf 68726792429645) (lf 3408231)) (node (lf 1053944579064422562) (lf 123709085524113) (lf 1085498367919390896) (lf 1053944579064422562))) (node (node (lf 10403111059) (lf 3691405347) (lf 52232909938719) (lf 3162383)) (node (lf 6509830161) (lf 69823216705583) (lf 1612345298024710182) (lf 3547567)) (node (lf 127005875298467) (lf 12101460473106039095364) (lf 139104396091565) (lf 3408241)) (node (lf 3288719399) (lf 14832787653) (lf 137454121795762) (lf 3288719399)))) (node (node (node (lf 882795696314450053) (lf 8781505959783715651750) (lf 118211594469526) (lf 1711436586065690716)) (node (lf 12349341846) (lf 855785096552530086) (lf 12986944728738332016672) (lf 3227943)) (node (lf 11476983971) (lf 140200551833775) (lf 132506789159081) (lf 3277139)) (node (lf 101716705222821) (lf 1679437) (lf 140203907735787) (lf 3506557))) (node (node (lf 3020038157) (lf 62125695639569) (lf 14967070875) (lf 14093884496544365527102)) (node (lf 221197) (lf 105016045559979) (lf 6913024035) (lf 3522863)) (node (lf 95119098552483) (lf 869299194305118384) (lf 62129722712165) (lf 3440993)) (node (lf 102816082665643) (lf 62127843418185) (lf 1657386792662171696) (lf 1638472))) (node (node (lf 3288604689) (lf 132504104607917) (lf 16980386013) (lf 3293443)) (node (lf 10671579287) (lf 35738356244535) (lf 128108474179749) (lf 3359035)) (node (lf 56628540203047) (lf 1026932878649892996) (lf 110016382146554406048989228) (lf 3539303)) (node (lf 11068532857727317475340) (lf 1008921229187940496) (lf 1007699) (lf 11068532857727317475340))) (node (node (lf 1237015) (lf 12282388627) (lf 123710025195735) (lf 3293455)) (node (lf 15100813471) (lf 96114251527134608856825886) (lf 128108608413863) (lf 3211591)) (node (lf 1035927981128999074) (lf 12101460473106039078920) (lf 130307497500845) (lf 3506545)) (node (lf 4228243499) (lf 14765670596) (lf 8389615675) (lf 4228243499)))) (node (node (node (lf 145140366835721) (lf 62125695688749) (lf 1794139) (lf 208915598770268)) (node (lf 3959676955) (lf 855784546461073558) (lf 123710025113761) (lf 3408169)) (node (lf 8338730055520019054755) (lf 9371806279240076607646) (lf 1080992019110232232) (lf 3473751)) (node (lf 8560118009301034123428) (lf 7315628109) (lf 140203907735727) (lf 3408255))) (node (node (lf 95117487743109) (lf 91882494582086001678942224) (lf 1810525) (lf 140204511707326)) (node (lf 1302559) (lf 9224227824150619963546) (lf 15772475619) (lf 3375413)) (node (lf 125905692598437) (lf 869298094524989600) (lf 59930565189677) (lf 3539297)) (node (lf 129205167038635) (lf 53331750363153) (lf 1657386792527724592) (lf 1884262))) (node (node (lf 11879456909) (lf 132503030800529) (lf 1826911) (lf 3482023)) (node (lf 14966579351) (lf 35738356211759) (lf 1044961022799544484) (lf 3277119)) (node (lf 96218610196643) (lf 127008023060679) (lf 132507057873069) (lf 3244397)) (node (lf 130304812884139) (lf 6107619411) (lf 679987) (lf 130304812884139))) (node (node (lf 10671546515) (lf 20669939748) (lf 140202833862815) (lf 3227927)) (node (lf 15101075617) (lf 106115691405471) (lf 1044962122311188646) (lf 3457353)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 1957999) (lf 3424627)) (node (lf 7449600047) (lf 52232775721031) (lf 8255266875) (lf 7449600047))))) (node (node (node (node (lf 1335443) (lf 16040468655) (lf 12617996333166656897094) (lf 16980598971)) (node (lf 14429905047) (lf 1396149973036613654) (lf 1144037465621479582) (lf 3522847)) (node (lf 2886000675) (lf 140200686117039) (lf 128108608659625) (lf 3244363)) (node (lf 1333091880732491784) (lf 876621) (lf 69826572574767) (lf 3187075))) (node (node (lf 13490004101) (lf 26941055115281) (lf 104576584825608357357961242) (lf 1139548160517701820)) (node (lf 102265185853586) (lf 105565532897448) (lf 1013431976714698912) (lf 3309867)) (node (lf 3020202019) (lf 1441187619047604256) (lf 7449960491) (lf 3490139)) (node (lf 1400875) (lf 14832738501) (lf 1144046262788374702) (lf 1376296))) (node (node (lf 1302673) (lf 106114751783081) (lf 6510321741) (lf 3187075)) (node (lf 4228112407) (lf 139100906021037) (lf 1603340847750594628) (lf 3522869)) (node (lf 1368103) (lf 13758963909) (lf 68727060930637) (lf 3506533)) (node (lf 837765199746654370) (lf 123709085556881) (lf 1085498367919587536) (lf 837765199746654370))) (node (node (lf 14027071633) (lf 483379) (lf 53332690001951) (lf 3227913)) (node (lf 6509830175) (lf 34638576148527) (lf 56631493189671) (lf 3473729)) (node (lf 127005875314855) (lf 44535120453701) (lf 132507057823949) (lf 3309935)) (node (lf 8707709976289488486540) (lf 14698602707) (lf 1859795) (lf 8707709976289488486540)))) (node (node (node (lf 11074117765) (lf 12819226791) (lf 12617996332616565440534) (lf 16846250171)) (node (lf 10805764233) (lf 100617327796375) (lf 106389051217826615441096736) (lf 3522851)) (node (lf 11476967587) (lf 140200551866551) (lf 132506789388489) (lf 3440973)) (node (lf 101716168335497) (lf 1925325) (lf 13503584177088541573166) (lf 3416479))) (node (node (lf 110512261177481) (lf 62125695672337) (lf 14832853147) (lf 1720444884832075838)) (node (lf 270363) (lf 11585104751532957909018) (lf 7181475939) (lf 3440941)) (node (lf 6778331173) (lf 106115691421873) (lf 16040943787) (lf 3342687)) (node (lf 10994736874783114616866) (lf 14832738445) (lf 62129856946257) (lf 1490998))) (node (node (lf 1187857) (lf 97318390276241) (lf 139103322218715) (lf 3252619)) (node (lf 10805829783) (lf 138551150198956) (lf 1603340847750348836) (lf 3473719)) (node (lf 56628003282983) (lf 15369609413) (lf 68726792429613) (lf 3424615)) (node (lf 1417261) (lf 132505178546321) (lf 1085498367650955440) (lf 1417261))) (node (node (lf 12013723795) (lf 3959840803) (lf 69825364418591) (lf 3211535)) (node (lf 6510092321) (lf 69823216705567) (lf 1612349146650951718) (lf 3178821)) (node (lf 127005875364007) (lf 12101424440460528091144) (lf 132507057627309) (lf 3441009)) (node (lf 4228259887) (lf 14765670596) (lf 8523849851) (lf 4228259887)))) (node (node (node (lf 1122313) (lf 1450033) (lf 122060220711062) (lf 208915598884972)) (node (lf 12349259912) (lf 855785096552530070) (lf 12986944727638820388896) (lf 3309863)) (node (lf 12013854883) (lf 140200551833759) (lf 1080992019110461640) (lf 3359063)) (node (lf 97318121808009) (lf 6241787981) (lf 132507192090799) (lf 3539325))) (node (node (lf 5167521805) (lf 62126769446929) (lf 14698569883) (lf 140204578824383)) (node (lf 761883) (lf 7010609527555859234970) (lf 15504023779) (lf 3178801)) (node (lf 125905424130211) (lf 869299194305118368) (lf 68727060930667) (lf 3473761)) (node (lf 129204361732267) (lf 62128917192781) (lf 13577312605488510795824) (lf 1753174))) (node (node (lf 5436219409) (lf 132503030833297) (lf 139103322218701) (lf 3326211)) (node (lf 12819095707) (lf 35738356244527) (lf 130307497435301) (lf 3391803)) (node (lf 10846928735012546469922) (lf 1630279) (lf 110016824868412175078228012) (lf 3441003)) (node (lf 11068532859376786243596) (lf 1080978823225868432) (lf 1007667) (lf 11068532859376786243596))) (node (node (lf 47832447049751) (lf 12550824099) (lf 140202833862875) (lf 3326223)) (node (lf 123708011454623) (lf 96114251522628260181950494) (lf 127008828350631) (lf 3375433)) (node (lf 1035927981531652258) (lf 110514274869385) (lf 139104127393965) (lf 3539313)) (node (lf 7449468971) (lf 1802436) (lf 8523833451) (lf 7449468971)))) (node (node (node (lf 145140367032329) (lf 35737416622121) (lf 6376104027) (lf 139104127525053)) (node (lf 6107389979) (lf 106115288719529) (lf 123709890896033) (lf 3424553)) (node (lf 1351717) (lf 1581121) (lf 1080992018976014504) (lf 3490135)) (node (lf 8560081976655523119240) (lf 100344827939109294114897932) (lf 140203773485287) (lf 3441023))) (node (node (lf 112159850864772) (lf 91882494649641645491191824) (lf 68725987057755) (lf 140204511576254)) (node (lf 2214846487) (lf 9224218816401005428890) (lf 15504007331) (lf 3391797)) (node (lf 125905424130181) (lf 1613893) (lf 68726792478765) (lf 3375461)) (node (lf 102816082649251) (lf 62127843385361) (lf 132507192107217) (lf 1966192))) (node (node (lf 10805715081) (lf 132504104607889) (lf 53332690034775) (lf 3514795)) (node (lf 14966841503) (lf 35738356211743) (lf 1062975421309026468) (lf 3350935)) (node (lf 100616656707747) (lf 14362935495) (lf 139104127639781) (lf 3309933)) (node (lf 130304812884133) (lf 185823505596499) (lf 1666398938913718322) (lf 130304812884133))) (node (node (lf 12282159251) (lf 1499191) (lf 140202699612375) (lf 3277079)) (node (lf 123708011454609) (lf 140200686117051) (lf 1071984270166769830) (lf 3490121)) (node (lf 1333091880732508196) (lf 1044945627757707400) (lf 62129856929895) (lf 3473779)) (node (lf 91277957943850287122169894) (lf 52232775720983) (lf 8255135803) (lf 91277957943850287122169894))))))
set_option maxRecDepth 524288 in
private def p2472809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5442c184ee92fb17bc30c46dd80ea005c0494673844208d417ac2f50dba011215ec7650ce50ade15e85e5056d25ee13288f692f314242cc85ce92ef16542ae85cc92eb0a9419e49738102104a4b8c087082525be0d682ac91270a5c14a8083112525a61ab89688d8317bc360496d85a615f4317442b885610a4208496b86060c040264969867e0de24b3c2d311ed2596496865b04f9258e132881090c709644314961862a0c5c026495f805601aa4aec3bb0b7922e612d833a8d831b0445c861892b701d422e841292b314bc0e44957837204724aac2910345254e1ee845f080d25462f786308ddf0d0c377894f8f0e191400046f18f061bc24a6c0310345199e3c18666929715ac310486d853e21b24a4c415082e0f9c24349478ff61a6a4a2c1310a9e196c40749438bea250622486188e1b1c341c5493f87c20fca49ec7f7064924ee0978186921f12b4477890f099124e62998626926f0994142493587c20fc2499c451087524c61de837281a30a6414b820f01a124be2f583f2925b175c2ed861b12571d1426446a1896612d43ec46858d0a1a82494c61710f320d42de47d586b213b2121c2530486013211cc2390faa011230ac6150e8b21e43a249278a82185a337c66f008924961ac8923895a13a244fc6030fd6227c2f188e09243180c3f5891f8bc60fc248ec3a107dd246e37286cd11ed197632e86a09233059c14a49178c9e061a34fc7850d3d245628184da8c9f193c34f49138776125a488c08905311c1e383838a921f1d0434e490d845a0caa485c087052d24261698294920f021c1518296920b141c26d4903811e066a480c5150ba123fe0af82948e130d3c26f46538716194c38448fd829a0b9c14047e78bc212e43f386208cb71b04361865b0cba1e443a288fb8c36174c26448d1896e141c468481981ea206247cc087053123de0a8828091eb08b42a485f505aa185c479c801064523c626485d30c2d23be0a8817e9047175c41147f984ca1fe2476c5ed05820f8c06a80a891d705440c148e988a2234a38bc79b0e2d239e07c825911cb0a9419d42f7808a0bdc36ec6730eca1b72471c0d300ca0132470c34f07dd237e25b83490a0a137246ec13f06a6137246dc593097a13e246cc47507ce104246bc083009923561708322903b207436a48d387c60fba468c13709b5233e364878a919b092402648cb8ab212e426c48c9804e0d2c1bf48c784be092c026470380ca081c02646478c8e1c0c1c548c58b06119431948c3895a1322460c237117f0f042de48bd86c614341af48bb8bde185a45cc7850f2122de2fd82ac916b175c31848b38ba6175c26587f38fe609f2458c12f0f7522be1758282915b175c30c4683836a1a0a455c34909b122a62c185b2914f178431348a58e0a0e2a341c30b0571197e32f8682914704d40cd46598cb21c32437c2fb10dd1496232863085270c3c14b41d182c60c2c14941b183a2075c29281b09143179c1f8489f8c0622763028392913710942108492913320bc3c54897860e0c240264845834604340d2474b908a1d2a44ac2f9052d224e0b1804c912304dc0d0488f896e1362446c57309b5222e2b284da911314cc21e8620910f09442b685d0910b0c5c14b488387520e9c310488182ce068243fc60d058121f62f7854f0c2d21ee2fa861890cb075c432861690f31dcc3c948778692137243ac135048205740cf487382be09cc14c4871895a132a437c2fd009921b60b1886b86020a6a434c15f04e60a4a433c20501a3034402646858cba1b0a330c6610d0921963c986b18ee61ac2431c247009921863b687418f1e1d0242fc1a5034604340a2485d87c60fc242dc5e707e51a063c486808d5b1e3c35648598ae6188a42bc6bf0dc521561e5838090a70a943d94851879612aa427c3e500e51d0e3c287429047208c191484d8c5a212e417873089a313442f648498d921a6a423c0d9015121163cd876a90870bac3184841808a0e2c33787890e0920fe19f83f2907b200419547f985c21fe4191483b8dd21ce639d8738907312443c6c78d0f1e1cca41bc3e1082920d63ff876c906720bc3b548238c5e1e6641187988e9f1e143a7483180fe0a5a369c6610da520be3cd8798905b1d3c3c2879e905712dc28384fa90531e7c366c7850d99209e3cf871b8f0a1c6a412c15109d5208e3cd86e08d8f1984363482187c2104240fc5330c2d1de62ef86190ef220763cd878a90370f941f8481981f6013240bc7790bbd205612d80f3067519de02286590ced204e2248490902304ac13e480f826209f2406c11502ed202e12e802b034520261328280900f04bc13e48058fb61e42401c32510031b8c3ffc78f0f190fae1f585ec8ffb1cfc3fdc79b0e951fe614087f78dc21b263cd86c88c9f1e14372464d8002193c32647f5895a13243f9c6c30fe31dcc3a247ef84ce09f23f6c26504f91bae33086ea8fd7114422c83928fd30c1418782ca8fcf113c22b83928fcb03bc19247e3808e012418c47e188aa18823efc2a501f21f7601580908fb7196c36047d987161c3432bc0010cb2195a35fc78f0d7d1f5e022823d0fab19b43c386b68c97011433786498c96192400047d38a16059c0d147d18bb60a023e7c1550b0a13aa3e6c3b7088e125a3e5c44108be12423e4c34907dd1f1e3d887ab0f7e0b543e2c22d0645) (ReplayFast.packedGroup 6 0x84c18d4a81875e2712494c5411251226644c88ba94ff26cc41684ee94fb0d641b9467d8cfa01e2107c4130532083c06f831a94f704bc0bf49238b06248a53cc12f099d24962c1892494ef22ec170880294eb0dec539c33f098d29c62c188349323264414b4a6f84e605b414e4a43948610324a4c3bb0929105e4d985d309d1022e20b8415129217ac06f808a94d717dc53549d58a6a2752536c3e107dd29ae2fc884094d312f42f64a6787e62996006809694c711441f84a618bf218b252fc34b07e529762038a5b8bb213a252cc12f1185295e077849294ab0d64274474b8e9616ea529c32914a31fdc3484a4f877616ea526c265100d292e30284510c4926fe2de87770eda1b1c3a089bf0bb620423a5c74b09d1292627487530e9e1c4c3cf8407148f175450c4a4584b20cf23b2c12f02a20994140876504f9246e11982e112362352521c7130ea51cde41489b28dfb1bf439b4a418272050400448cf919e0a1251fc4b709f9245e48b832a947b0fd426b8626911714444454a3b81520b0251cc2df01d303a41924a3781c6026a0e4c2090391266613b8998839304540e448cd84ba233251ac26505c20a0a44ac271112924260a3890894670f2c1c14a3182a223dc2778a2f8e1e1b3a516c5eb07e128ae037808c94530a844b58295052e05bc46b4a078a7a281a513c3dd0fb1289604388369447071408e4a2184e609d4004446d8e0e11b432a4a1f825a08a42a2890e84db09b43244a1d8692216c26e483d907a187241ac8bb106a16d250dc81102561b0c32e88ea943311943164a178c2e20d42d94a158a8204bc509c617100a09f2508c80510f5283e2a789be941b08440b84a0b8a9208a4494484d909a1232504c2e905ce1952503c4af137d28160fd81f102fd23f613588fc940717642764a018b2a182431d49ff828e0a524fec707096219324edc6ed05e2276c42049fb843e0b8c19149f9897e05b427d49f7846221024fac1230c911d7e13588f68d770bac317423f8d7608fa1c5c55507161d7a4f9c5810c5d0496258812493e304840a4817e93df12ec26f49ed85b627ae119832293d3159431049e785a618f2178c2f305e219ba092c12509912796076849693c7192434942d7843e0b5c19149e18ae6189a4efc0c1018618c24e5c5fb08d2272a4eec5fb05da276e2c3862e914f229c26f49d98f421c3c27449d78d6a1e7a4eac5430e0d274e16d89b893a311744e7c5830c59273629a84af0991272e1778630913b18a4312855b0ad62272419c8330b69272642b827c938f1c3c36149c585c60b9432a49c38e821be24e0c5fb05b614924dfc12d099126f643085b4937717ec29249b98bf626ca4dbc62d136b209c20347998bf60b6c19187991367160c31749b1876216f233cc1ab096a19e24d7c227006a075a4d6c7a90ad60e4a380c6a30e012566414862e9267149c353c0010d4e06ba452c225064521fe31286290c0618143cdc57707251e3e39584708f1306a43254787845a16f23c2c04704c11e0e06a806d01191e06111853710811dfe0a3828500ea063e049818f01291df603a80928ef709c409a815f05320a54041830b009a00ac127819a8ee30be416182a10666090c04187708ee7093415283328ee309c414b47658d7e1b2a3acc4b90bd91d5e138830f10fd1d4613c827700110ebe134864c80d701ac1d781e707560fd2035c3ad07520fd2011c02300d51cee23084650e1a194c1ef86570962205a396c279109d1c9e13c83e500fa028c03947258c3a185c221844b0be21c1a38fc277057d1c562f583f48d2309941414133929e193434887070a9a04ca36fc60512651a6636f86988cd71b7c335438b8e5a0e2a022c72d0089000639680008cd31cb433446518eca194234ac7830d2919f63c1867c8d131e2434446ed8f122292336c7870cd907fe37681fe82171bb408540cd8dda0332351c6ed0d451ace37686b28d6b1e1435a46fb8f0a1bea347c78f0d1d19c63c786708daf1e3c36b468b8e761a2a02cc73b00b11c4e39d871e8dff1cec37f46878ee61a1a33ac7730ce91c463b987708e1f1dcc3a846fd8ee61bf2213c79b084d19e63cd86788bbf1dfc2ef470b8f02177a35ac77d0bbd1a3e3bd85de8a531d5c294468d8eb214a2213c725084d1a2e393842687bf1c541ef46898e260f7a1cfc70f073d1a1e388839e87171c2c1c541ff8d6a07fa085c68f021519e6344810a8ceb1a3408546718d16042a066c6870199016633c8058808b19d4022466d8cda011232ac6710089000632a80008ca31944000436788320d9a339c2330ce5224e1518892902b0a9440a493387c624ca341c2710d05074613881d0915f09ac457480d84122032106c20d12b126ae2c189a9895a13aa15ec2bd0089269e011819a934b1b5c3c7879c8db71bb436d49a3855e1af436ac79b0da9219e0328866934312ec08e499f8bb613224cec089052d191600081330c8a1e1c34848178f36205a4cdc257048a01324ccc1b90571265e0dd811c8ec315a42e447058716163438287890ec11aa60d786598716196435449958056026a4c9c45d0821022e04582969323179431f43af875a0ebc0f3498f8062026a4c6c2710c1e06f415c498b8b2a18f24c4c3a3075a17324c3c119022f045c2f6498588de11ac4204367891a0d9c20349838ad2260609e84e092ff)) (q (ReplayFast.packedGroup 6 0x2f2e3e087ab0f7e181c2b6862697930b6c1924bc784e20a625e2c2c70c4d2f0e163862297830b1c3124bbf8d2a2712483c271120d03c60788237065527961e089e4977b08b42a48834977703bc1954bb986b2101a5dbc7ff12852ed63838bb396c22ec61d7827c975f151c225861c975b152430b47378e6e25ea5d5c11502e1065e0cb809a975301fc14c4ba785aa1f925d2c01d0cce19525d1cb9907152e863ff894096e709ac5b94b9f825605fa5cec607058a188a552c4650a4a2a942484b9b825e060a5ccc70d0252195a5cbc26505c20a025cac6ed043608ac3374b938fe613225c8c13111852e3e3638962971b24ac30b4b8b84ce2e2609787f314b12e1e11689bc970b2cbc5c1c1310fe526f62a289bd165d2e0658f8b3100992dfe3de85830f8523c636187db0fe21e44478495b92b618c24a7c01d129e198a4abc16112ad2c062c18b0096fb1eec3df85410f811c2609c85750e112dee2f7852496f315842ba839296ef150426749c984ca272446a4b758c460eb43124931803224c25b9c2eb05012a06195832504fa08c45404b718c921a4c0ad4b6f86a61c521d2c5cf074a17224d1c13113451c7e0e2871e96db18c40fe862c96d701143b341c385f6070c15c498b8c12262a38fc60f0e3d2da62ac84da83c306d40f04b678ab6188a4b9c3e912e52d962a684450c392d8e58f8295023a082c18d4b61824619325afc2a1052d255e13b84bf026a255a5aec1bd0aba164c2984b5b8c1e14b41604b598bce13625abc85b09b12d564558b538692216a5a8c92108a21882511c4c114452a2e11b8a8a95e70f745794acd8a162b3250dc26514352af62818abc8ef70a8c3bd4a8d84422a324c8c317132119e61378678934f093c4d340298a2600a248ac4b71229288e13b8a22935b1e6c4d64ac18aca2b023cdc5630f352d3e08a81728e0308cc0bf437391d61c041b94b4d80ea005c04b4b4b959e02325a4c35307e52d1e02f8032968b10644894b438ac6188a5a0c35908320eec1b64ab182fe1a7435f827c94070a1455886cf08161c3c50149f593ea09f249ec93d101129ce53983ee967f201430e4b3d86920fca59dc3a107ad28ee1f087b681ab0b0406a8a3a9673106459bca250f6d296e38b87fb14b6102a59ac167147d2cce1388294934f04ec4d348a786a6137c45384b90fd528fe2838a3e93731d3c3cf89b891531514597886111512cc6138816306160a52597c1310a8a230a596c583136d2cae25f816109f52ca61de80f1092d2c9e1de8494964b12b43ea4b2386821f62590c4650a4a17542034b1f8532036c14a4b1d8bde18b258dc7fd09d12c66306830f0c7919c6338874c8e171c4c38545298afe06b42944a2f945e0a2258bc45d09252c5621e861c898f0fcc1f8833f087a131c3a2861c96270fcc1f883a706a91e363c6861c9623067400581a2961f04ec0d248ff84e623fa586ca0308152c2e2a488ba9613041c0ab4b0785c6162c317402980522c1609f81a496070bac4dd4b018a8220d255bc541156e2bfe2a088c288d30bc433784690c61291e232858313521d4c3a787130f3e291c2044afd84d60bac1444afb8062069257cc02f03492bde25e85930a012bd6139816d053113d627a836095e720bc38b85ef08d6109c2078951018a01e2578c4890945292607789298bde20e62248838922309d448848338bde150441985810b0e185c494878b076a0efc41789850c6126de1ac841908ca29242e985d9136d268e13385f5134609f2577c55f0ae20e4a576c56b15d7156c1c94ae98be214ec30b4ae7888211842484ae5877612324fec4af13f92b8e2c184ea95c3020c14d4adf80fe025a56ec13112c904ce094813295b724ac43e4aab8106025254ac443155522b613e85d704d222b432686170886112c54a4ad9888211842464ad789962b5619f83f680c3018404d488185462202569c2a315a3020c04c4acf8136033c04b4acd8546059c0d1809b012e033c4664acb83de125c248805701961952564c1290c912b1e13e85db09952b1613e8ac382521932560c503111d07ae0f581e10aba073255fc593097a13ea55ec4b70ad204f426d4abb86ba28923c0ca03080d1ade12885c8847b0b7416f86770cda1adc3c0843f088a2a2c386823d0be214fc30b47818cda1adc30c861d0be217cc3c088410aa608f255cc0e306752ade3a288ba8f03151c3c04ab5829a05243254ab38e2e103254cca990c3128be51784ec95631c8438e86d30e1e0a142ed84ec955f18c44258490906720cc317426d84da0a1248dc15105c217bc1328809123605ec36587970f4a1afc30b86190c5e25445268811073a162420f838a82f7099437586c70da605ec191495989fa13e40a3857d12b220224e1c4c713860db238cc5f312a61c6430c49418bde2502556c43f155717cc30c4aa9888a151c30e4aa78c32185c1ce843f0e0d05ee140817b04f92a9616980e306652a8e191832b14720b740788840954308c4078832a94ff160c53f47198ffe1c6254fc46708be210254ec44910f12a6e1148878953310f41f8499f933e09f254bc54114b1264606780d3132121e643c861c952b14ec3834a9380ce0dea548c34907ed2a3e17182e510812a362c285ba951314dc5444a8b84461e044208a898be2185a543c5870b02210241cc8390c312a163c686189507) (q (ReplayFast.packedGroup 6 0x2fb2438c0ef08ca21c43d885fb05b6099c4e08aaf0f4a1b6c4b8c0b7055d21c61388b31009a0aa43df8a470d5a051c39f88a3165e1eaa154c515055119d601882a3012d13c6278884500110286050803481a300d403c80a106c61eec01882a30a2622441c0837f069a0024510807f0132033603380d081430a8c4384029854600c40438099052e0a6c2f58a2102c6104c471802880f300d4151836101161edc1b0827f01421ef43da87b1167201e2050c3610f7a1ed459c80a100ea03322efc6750bbd24262eb85d31725231625c853090b302e44a44811964a10641ac8a4281d3041c07446ad8b061fec41789a9121223121cbc3250dc21b8c41786bf116a09f2154c3cf0701022e043808a806b1ee401a87b2806f0b1c3038858806b00dc3de87a701de0aa43e080350f6217ec16d8bc90dc220bc4e086310f6e28ec22e8970855325040d8ca810f2d00d601a8a3b179d00d623280ef17961ba439c86e30d7e1b84417860705522ecc01a87ab058e06c4169898d17d906c62328525116a17dc2fc827d0e0e22c41cb8be508321ed201ac6a50d7e1ab4112812b189a204417189c504d200d40d844f784e2021c14e883707c213dc5904037806e1ee2540c6eb0d8e2ecc4fd8c3f064a31041954871810e022c1bb809710e20d82107c08707c228841078296823309c404383e1178e002408c8b20941f12b450743798692143c1bc4871804e28821bbc087012e025402f80d0806f1ecc01b84e30f620b6c3f286e1105e27043db808706ed00de3d38037010e1edc43884650f8217bc3b08b1d139e15f43df80ef128211243cb87950dd61b1c39c8c4506562a0424987ab042e22c41d885690b991d865d0879c806f0aa43d3827f18a61edc23288710f8217bc0778941006e1e2c3cb87b5105e1bac3638b1d139e31141958a810afa1efc3d582171162143c3b0487185521e9c0778bcb0dc21b8c374882f0d7e1d0439c8870806f106401b4b558a1e2d52438c7b708ca138c1b1827f10e22ce43da8b590f7622c42568a5904fa132c62ac26907361bba5acc34907ee23a41f98aef17b62d6408f850f04fa1efc2eb89ce90e303bc232803709221ed421e83f7067e0d243dd88b110e12f2e3098c4517a22f2a629c4e306ed314609787ee86ef20dc1f0836108260fc41f9842906ee121c06980929643181c2f64ae78a1e287242bc2310ca91c7635a86d88e37215c5e44681820613b233ec13503360904127804c89e3020c01882a3119a068c0d28291051e0df41e78892857b26144e741ed82c6066a074c6490d26055a050c35908ca103438d879f014101e6077846506b217ec16d89c104ce2abc3d287a30f42111c22086eb0db61c4c39c870f064e0abc2068407164e02742ec8078819b11941ac827101d21e8c3d087130e1e101c2ec83590546033203cc0790cf619fc37682bd0b1207b427840e9854609c407482d3052d03a623283590c622c842e9871d0e1e0336276814705310286077846506b2103439087170e622b9c5938491072e02841728c50814318c431985f70b16210405b80cc806f03bc2328359006e1e943d186eb0e261ce419280e9081a2c9c33e403781de11941ac8c53081a254c2038b210baa0b941718a1900f2162433d867f0d021bb415e80a1088e00dc1cb80bb0cc21cf2629c0ef08ca1c8438b86eb0e620c940748ae7164e0e5c628c2e3108229ac2c48a18989f0b4c16d89070f612f0e3038bc2989b089419186e10dc620bc35f88b51021312e13882b9052a2d3e1048b4e8cfb19f44e24c498ae627ba623c213117920e60778838988b08941954c4388ca059c292862d05a615f414a85e911792c9e0768b26988308c44e24c3f81ca03ac32a4c3d858e2782074c2e501d130ee1128bba8c9f1c144fd864f140930e65b687050c5930de4f6885790ae1fba5e5c7ab0f820c9419582d3046626343f58bca94d3180c5344c09897e30221bec00b00260df261ac2af015e0c92533c08714ce0022435c2a1184a05bc4354c33810e0252618c3a5072530be2a5803903ad30b60128031162530ae510800902da0a52614c353184f050426f4c2581f203cc02646b78a161ada611c7ab0ade15741c94c218ace15641c94c1f827e307609b8008911b04f44464c1b812a026c042802b0099306616e822306451d9e2c8800180021d9a60bc02b01f6026a3e9c8cd0fa53056151829918272ffc5104c118b4622f2451c9a7049e228c0044c0f91fe0a540048c0d8bd6297a034c0690b91302e229839291a7137c2ba8561072611344694c0982da13f2603c961112522460af88908eb31d645f9483b90760caa602c0210135300e016804c980308cc5274bff804a025a5fec9350f6d22f628088bd09f52fee2af84de97f314cc2a484db17ef04f43d54bf589ba2fce1a7839297e312ec2f64bef869e15d42704bed8c4a2dd42288392852709c414948f191e209f25f5c5990a12171a5f4c34b07ed2f9e1f08b3c97cb141425b88ab15de0f8c22887c897c716740264171821a05c25f0c59909f52f7e29987e097bb01d441b4bdb8bce0fb426f4bd98bce14cc26d4bd7896e15a44554bd5934e00225e9c4b7069e17b4307861107252f4616387aa979f09c430385ed097a1fac1f84bcd80c601a40d14433886617b2360c6c104f92d7625e860f16b90e5e24883970929) (ReplayFast.packedGroup 6 0x29fe01888550546220460b8362920f0a8c01889071232310250ac7bd0a16059c5668c15004a021c03f835f18120022354c46b0dc506c60d8897c8843160c5de85ef05b6099c4e9841714fe1e943c586db11762a244be82af055a151c210810703e61aa2488c225025605fc34d869d0ff61afc27685db04f921f6119812f06462a0437186e50f4a1afc34f827d127605fc45a8823003207ec2378ac89067274c4e287a482670b4c16d85870f6103a62f780e912fa10f445d854d15d221f413384ad152a1c1c34a883302661cfc56b48338daa1fec41782ad164a2c1c58440e984ce1e2c36a87fb105e0ab45928b0701d116c6012809a8b0f09c45ea446b8d7e2ed21fec5ef12a218bc419846f08d6161c2d88237122219541a0866700360dbc1fe83748c9f04bc50a85ef15021e5c3d288bb152a18bc2a68ae90c9d2f66370878b064a02e44be4a998bde315a194c5ef15021d243cb87a514b22ba44568951160e15343ed89850dca0ca2476c5e70bc623b2531c6bd0dc2298a41ac5ef0d7a1e2c3f68a991176047c5ec45378b0608cc41a85370a8e2a043bb87970b762a541df8a8e98af10f40d88618942b17bc50a85410bb624ac45d4c538cea1154576891f0fc1313e006809a8ed312b426587450c311a6613586c90daa20bc5b988b70c5e07ec2938bbf0b1a1a643b44c0398060dea626c0bf13be175c1414c498d921b544178c3f0d2a274c5dfc26b0bf62efc5b944058d92160c20289b2911b141c4464c0f932a013249cc583127216d25c0c271170114a629c852897af04e46244205854608125b1c27316c51c6621f871897ab0a8c607482785d6209a533c3e114cd14a62fe8528921f04bc4874ba1858e2e82384c50317ad0eae25d870880230eac0084bab84122eaa446c4b711192f1e3bd82a304e2059c5e38b8100fe2f52623c2370bf303ac19544058c66105c2eb85f9050610142384b878bde1e2c3cb882f138a26cc31787bb0f7a15f45c34bc38b062ef2479c22d11e62c2a580c56d17852ade17089c58dd61b1c1918325046e088c4e241578b0615042f788bb156e2c043c5823704461fec41789ab0c5e040c1708156924b26cc4168924988b17bc36086190bb61e443a184ca977f0ab4083815882af2efc0ab4af98a2a233457c804c885f10bc0554c439032026c04a802b00fa0132620c36310a9305e28a80310342069410188cd1032021404c42058062059c28681a3117a17a414a8205182d28de51b8326982f206404a809b0106300a445c0330121215628a88548fcf15943f3888a94e315245384c0f982e224a5fdc5690ba12f961f4808908252f3e58f88cd03352f2e0fc84ea979315f42e54ba18ac606f40f14b958972136a5c9c5770c4d2e1e0b3882a96b3148c3834b1d8bf211843184035806a1f0a57eca39172a2a8a559ca3900ee119c55986e08e0305443804ae580322ad242bc6eb0d8e0cac5d98856806b00d43dc44038bde0b84364882f09ca1a442018950934b269445b44e584ca0b84364882f102e2e5c272862e94c70c8c1928c1900aa27160728ac8882f160c3fd882f082d04d609a8161033d270625c8bfa806b00d43d9467587c6298a01ac03513821ebc17086750f81270657282e1138a1edc23289c0938b2b9417080ef0fca24f437086e30d921afc51a807507c20fe43f6810307e21924228867b00f602f44e24ae5806a1eba564c66f0caa2b245d84aaf80ea2bf23c3c54507761e1a54fc10302b129262c189bc83c309040f04a4784f217b23c0c41906b21e02521c46508322b92502c33f0a66133a4e2c4870825270607787e5127a1b8437186e90d9220bc35f8739146a149431980770bee17e40fd87ed020619343258707088e0ee424940d78572035c15f43a9875215e24d4c4bf04ee2c8233ac0ef089219d24b4c45117e501e62c1807892232a1c535862e90e709943648817172e055453540d781ae02a2438c3b112d1209e2fd8b73105218c21f5c27907d5200e41386328fa705444d4470582a22dca356c01306fd0ca611880eb065119d6401897c802300441aa44f189fa13e40868a0c88132ad414043fb829a1c12154cb1300260fca066ca05153d00d601a87c2811712dc139816d0272302408e85010a0606cc0dd85a680f31fec41784eb0ba6273a01ac7b90f6601e401a82a30f8217bc04582a90f6e1d84621408b8f8217bc3de808b06c61edc23280ef12821124524878b0f2a106441787390f6a273c24980310f7e0ec428a838081171ef42f782a3010e022c6278361006203bc4a080990f161e5c41786eb12a226cc317832708ba1efc2be8217082614542e785eb019901e63d9803500f20a8c1548167182a1edc03f80ef07f610643da80310a1a303c0d1886701350fee3db846502ce305403a82a307f61b843988491087a102451682948813124421e8167182a020c15182d3064e085c204802b009a2284623440982ce1f4c0d187bf0a1a25243da43fb88ca1c5c41784090baa310a154c1670546021c488887317fe0022068c583170d028601883490a260dfa03cc0350546034403c803101420d8c3de87b7095a03bc33a807500fe020c43882a90f6217ec16d826713821e943ce87a10dd61a3c387832707f6085c49187bf0a2a13c2154c2711662181c02682a90f7e1ab439f8b2f131b1eac1638bc30ac6)))) (q (q (ReplayFast.packedGroup 6 0x1b2441787f10dca202446a8c190f8a0c9411b87ab01ca30fc33b82c70d2a1cbc31384050a66056408484c8818700a418f82a70f4e1ebc3158035002603ac170823313d61b8437286c90d3e28d45a68186805318ac18f80350026115440d80290546030c5f4803100120b8c08c87bf01a21eec289889082331454466884481a300c4315831f006a115440d8be90012057c15182e30cfa1eac08c80d1041e1ef41028a8318550b8e07a8ad2823318ac18f803508aa206c5f4800902be288415181190ef61eac06887bd13522cc458f8b8107c620641e68af0818700a4315831f006a004c22a881b14da0d7c06182bd166a288400487bd02be04dc25d87e7023a1efc0d3813305c61ec413389a513a50b8e01480130c560c7c01a80c308aa206c15e8009026e1f9c3df87b514da1edc1af8b350f7a0d64510815f0976047409984170ed61aac2c181a702020a8c303877b037e1eac40c822d03a624e42dd854b0a720ad41d8828b90d2128c03a8a2708ba200c20741338c560c7c01a82d317a9030e009862b063e04cc06187be8267314c01a40c3802600a406187bb0c560c7c01a8a6d06be1edc3da82a308aa206c09987b10bf624943de8167182a020c0d8802507e2228404d85eb0a02206410989188363002461584bf0636084c280413380520a8c315831f006a09c456b8bd4818718ac18f8133006900a6315831f006a004c22a8029152206c4014862b063e00d4009845501861efc1e588510942038c22e8396818706c4014827f0f4e1eec119862b063e00d4009845510362fa4004810113d61b8c37286eb0d7e1a7c061827d14f6138c41181fb16e106c6315831f006a004c075801305b61ec416980290f4e18ac18f803508aa08cc540881b17d2002451080c3135229bc1f183f7068e0e4c0e288ec81871ddc3aa87490f7616b431587bd16fe146425689230b7621c426540298c560c7c01a80130f4e06c4014862b063e00d400984551036030c15e800902021ed43d386070a8e27a43db87bf046627ac37086e30dca20bc35f869f04fa05fc0c388b5104607ec00c846f0c9500a63d3862b063e00d4009845501860b6c3d8860713d21efc119881b057a00242a3835f06161edc17187b500521d543bb87a505150c2e0b68c090cea0fdc26a8a2317e50af61a983f6851718ac3de8b7f06b216ec49683b5077e174c25982bc81871e9c315831f006a004c06181b18f6230dc075cc530f7d030e00980c30f761ed4315831f006a181c14587bf0f4e18ac18f80350026115443e8bfc81871eec3d3862b063e00d416982db0f62181c145851f150209c430380eb018613dc1af81b0851711541f887e107c62bb20d8c4551036302400488a107ee13f4006816f0516206404940c381861ef2075c4551036030c3de8c2b052a05bc1fb8819189d030e3a48bdf14b100a654087a680271f042f780130f5e0b84075401383621f04315831f006a030c01880130692144c51987bf00522e1c47988bb0f5614cc4c0402981420a8c16982db00521ec41b182711231004e15180310f8218ac18f80350f76255445283cb0a2a215453f838300260c2c1078acd06c50c2e28a862b063e00d41858906914b22943e04907854605e4315831f120e00d24aac2a302f218ac18f803505a60b6c3d8890784e2241c48c87bf02ae1ef2061c7a703621f042f78a810f2e1e9445d8619152a0e7421e80c315221eea061cae9115a1f6c37289fb0c9e2a3c420895101860c92327c2310bf106c64fb87c10bde06c43d780eb84ca1fb436086bd0fb6110c22586c9105e1b943c88809146a25443178325117607ec064852301d506c632789f703621f042f7862b14da0d7c59a87bd12aa186421e898515e61ec43f789710d792bce151831f15ae00d24c2c31f130a00d24aac78b0f2e20bc37586c7160e0c945d88c3e86170a8c186830b119a2064026802b12aa02624c2ca2d17a925c643d82670bde1b544b8464f93ee1f042f787bb0c9e1ebc13287ed0d821af43ed844308961b2441786e50f22202451a89510c5e0c9457481fb019203ae07588408c9f1eec4fb81b10f6a1f0413f8a6d0f6e193c50a88a58f7e2df45c388ba8c9f17bc1ac864f0886112c4528ae9115a1af43ed882f0dca25445838323064a01544c24ad7861a0c2c40c8c0e94db2894043836102ce30524fbc2d303620b6c3d882e10f5e09c4315831f17aa00d2496c58309d12296256878b0f2e1e443fd86c70e8613a45d88b591185193e4be8c450d821e2c1a08269125a0ebc324853b0e0e19ec57942e58b6200220d8c7c10f4e06c417283298bde2a043cb87a51176186454a862f073a148c3838bb30fb61b944f588a507150b960d887a70f82193c271891b06520d8459b87ae83630b6c17087b10f5e27dc0d8843d05ca151e13883e1144a29b45e9836085cb1f043d38a810f2e22ec29981b10896110c4fb843d1036130c3da85470f7e0b843d782e305ca1edc1af8bbd0f7a2c242598ad6977b12dc281891509b230245dac01300112c263e087a715021e5c45d87550362112c22189f709861ed42a382e305ca1ef41ac84e90b122b5e1c5822515ad06c63d381b10f8127de3d387b50f821eec0d882e305ca2a04221844b0f2e2ba44fb8ad68a8f0b8c17287a70f8208cc540879711762a242a38ad7952a210400c80eb122d) (q (ReplayFast.packedGroup 6 0x219c02f81a28807099413387ac87fb0c3c14a439787260ca62ae87aa8637220c2b8888e84af04b40bf41218242052c33c40b98792095c05c430b96f21eaa172c435108d0b8e106863c839314bc0e442e193fa132a16dc26f035622da0aec15d02390b1e326828b875e049c13e420f82be0022102c5ef124d07464d48b21036309e400441598aa614fc3864157826200a209ac56709b104ce30885ec823318445f94109896613a2074c4650f0102e62b785d080db20bc36485fb12b622ba02ac225122d00a62a78ada802718ac18f803500521efc62980290f7e004c08f806d15ce01b43e085ef00521efc009811f0c560c7c01a87bb116204c43d387ab00621454128819f14fe051c3d782e1172e24f436586c90d9a1ffc370879f1176186457488d512a218bc4ef854d00aa107c0f8884080db00a43df8013023e18ac18f803500da02e428880d1023208dc25d84dd10ba2fca068c4b916d102e603681790f8217bc01480b90f620b6c06887af01d21b244178699115e254420180eb80ea11743db8a3b082503a616d8bd881a302e43d882db0f7601b40bc87b50f8200a43df827f14da285407487b6817300a43df806d00261eec09887ab0c560c7c01a80d101d602e43de8b5d021204662268c0a821301b401487bf0a161ebc3e085ef11420fc41f0835f12b102e6315831f006a1f0403680d10026047c3dd81310f5600a43df825101d61ebc25680b907b61eec1f883f3098e113422980110a660e4c0de81e4817309942f784e50ef21b8405c832481d70a8c3bd8b311032310c17240d18c560c7c01a82d305c2161c3d7406d8f6a1f0401487bf0026047c3d3812f116204ac3d58569122a1ef41b0891b0f5e28943db835903621f04075801311620af401487bf023e04ac3d58569122a1ef448d87af144208dc25d812f0bde06e408e8a81028e1d543cb84ed1176186454a84b308960e2a014c013023e18ac18f803500da00a422a881b17d2002408c87a70062030c3dd813101a21eac3d782e102121ec409987bd0a1a04d443a82171032235437086c90efa22ba099c62b00da00a4009831f006a11545f4881b001204643d3811f01861eec06881310f561ebc170810910661ec2084c31f006a11545f4881b0012255c08487bd0a661e6c25689c507c61d245394119916204ac1a4808b97ae1eaa014c06d0b5a004c08f87c101161e9c01880c30f762df40ab88bb0f7a00a428688810f5d030e2898a1c811701b4009811f0c560c7c01a88b102560d243d5885b11a501b6061806d01161e9c08c87b105b617ec1338133111a1ef410289d28267030c036808b0f4e18ac18f803508aa08dc25d8119058e1ebc3d882db020216b43d587c7045a1b843cc86c90daa20bc4ee820e8233022c3d380c30c560c7c01a806d08aa08dc25d87b50b5a004c08f815904ee1eac116811902661ebc3fc8147144604740df85a703a21ef42838b2a83a3235437086c9146a1b9c388882f0b06105c4d986330b76139c2ea80c9076a0efc439413388aa05643d5823704ee181c25d81010f6a29b4151815f0f6e0d7c08e8b35037e1ef440c858306b2105c3b589390b7616d415a83b1076a14e4145411981161e9c17081330f5d022e315831f006a030c0368455046e0404009812b0f5605643d882db0bf6099c4f686e10daa20bc45b89dd0c5e149c0d78b610d4901b60618013023e18ac18f80350f82022c03687b105b6046421e844d08a625f41c9878b097220bc4e981d0823301b43d882db011605e43e080c3046e12ec16387af05c61ef4283883517f220bc08c8a7685c71f0403687b10f6a10841f8835914750b1e009811f0c560c7c151815f16c501b604587c10bde030c009811f0c560c7c01a806d058e10f4226845312fa0e4c3c584b9105e26cc0e8c7bd0a0e136c5bc81d0858f030c045806d0f8217bc009811f046e12ec13b82c70f5e23cc3d5895703721ef408e89b3028e1e943698808858f030c11b808b00da1f043bd81d191e61eaa036c7c1063e16b43158013023e00d416982e10f5e0a8c13889190f7a2f0c3d5877b046e11342298b7907262f6c25c860f037a2d2429882c1001216a403681d0846f0af440d800881171f0406184c30f4e022c0d8c7b105b60ca2045c0c30f4e03ac3e084c306520b8404587ae81d72a643e0408b802604ac3d587b5018618ac15e881b0a8e00241af808b0a6e1ef2061c013023e18ac18f80350f7622c409881290f4e1eac0618455103603ac08487b105b606c43d789c50f4a274c4ee8a630d921b54107c9e3177d06c63d885fb0f6a18ac53682a30f6e0d7c49287bd02ce305404181b1004a269c450819b009a081c45e41098c0e2f12075c5770ac621741c940c380261eec09887ab11621e9c3da85ad0f822df40ab88bb0f7a1e2c3c8882f0df600a43d78a6d178e1edc3d882db07f900a655b8796802703ac06180290f5e0994170862b063e00d4009845510360af400481370fce1efc08487ab111a05643de87b113a617ec102c7a50dd61b6c61a41598c0e30f2084c0c3002618ac18f803508aa206c15e8009026e1f9c3df80290f5e08b44e440eb8c560c7c01a80130f7603ac061817900521ebc17081090f621fbc38d86bd105e04664ee8c488213004c30380c302f200a43d782e10c560c7c01a845509161fb435e86c30fb6) (ReplayFast.packedGroup 6 0xa844c042e3861e0b8a4afc5151439207615287888f7303e44af429f853e2072245c5111305116e245845a87ab122c1ea43d989160f621e9c48b07a5121e2458486890b122c24244a989521ee2253c4a70f71129625287b8894312843dc44ab89561ee207dc0fb0f7103fe07f87b881eb03d43dc40f781ee1ee223ac4750f71113e22787b8889b11343dc40fd81fa1ee224fc49f0f710f1e1e387b887a30f443dc449d893a1ee21e6c3cd0f710f2e1e587b88937126c3dc449989321ee223ec47d0f7111e623c87b888ef11dc3dc447b88f61ee21e2c3c50f71114e22987b888af115c3dc445588aa1ee2514c35d09f9271e52689c70fa5287612d894c942b0ecc222849680ab04ac02a41bf858606fa48ec989123921c62a082d7825e176a072c46b0dc60b5c07288710f2e17e2235c7ff08d5240e6128163120621b2317c2670bea21ec360878b0d921b54417862e8b1f0a8c50140018002163a501c07f052527ee0158c0693f3145457d49f784ea2ea20f4c1bd0ac207a243bc50f10ed27b6031809a8407080c0b849e381f2234a4f0c5e516bd26f62be89bc81430d24050893f06c5277e25d80088feb153c3fa494d854a25324ecc5990c79274e25b85ec930326044e4c0f3118d26d61ae8080935b166431d49a98a1613fa4d3c07f0151269630184bd0b2614c24cecc2518351e2607c8994864b0b6c3c443018bd6309407c830111250b6625f82730bd9039616c80e50649261643782ba930325b419a830118492156162885492f325ac19d496d85420cdc19e825f12d524661148b9e902f0a8c48c46a98546059c40b46858256258c342870082f705ec16f82dd10e21e5c5448a95175e1aa42fc48718d8e215c5d98c3e904705b4468896d0529200e2fd82ed0b16200a142c7170ff62c320f7c15104ca0a144bd80c711de2e6c0f78053174906fe438882301e6090a0aec277037e05724afc25912bd035e00381b901ad25c61f085ec92b730944af886f0ee5256604382a10129255e2ce83070c811f1e11487448f7b1f1c3de46778cee1ef21f3c3e70f79205e40b87bc92ab2f843de431b86361ef20e8c1d10f7920ae41587bc91b7236c3de4951977a1ef249ccb2b0f79246648c87bc925b2cd43de488d911a1ef2271c4e3189513c627887bc924b2aec3de491b95ea1ef248aca690f791ade35b87bc90d721ac3de491397d61ef2483cc2b0f7922f645e87bc920b138c5a747098e121ef2480cb5d0f7923ee4ab87bc91e728fc3de48f195ee1ef2476cabd0f79223e44787bc91bf2afc3de48d9922a1ef246acac10f79234e51487bc91a327e43de48b592f21ef2457c8d10f79229646f87bc82d705ac3de416f82de1ef20b2c1650f7905860b087bc82db05b43de435d86ba1ef22cdc59b0f7913ce27987bc8b47168c3de459f8b3e1ef22c9c5930f7912fe25f87bc82cf059c3de450b8a161ef2283c5070f79143628687bc8a37138c28d45058a0a1ef2284c5090f792036271880c82e7138c0b945a589c616920bbc4e302ed140628087bc89ff13fc3de44fb89f61ef227ec4fd0f7913e627c87bc8b3316643de44bd897a1ef225bc4b70f790d8e27183628b57138c2d5417589c605d228bc4e30a2d0d8627183608a07140c3de451d89c614723fac265101e04c43fa489d84b614442e84891854a0b14411833704b221ba0bdc17b13d61e5c371846b952a2a245d7846a910704c42a785da9103193461f487d8bea2eb2341c2c90c0e1dc43418c24846b0f0411a85bc907720ec489463387762b645218465088e125459380e7150e18cc2dd487585922782439c233177521c619e833704a621ba434c54915352156152882290a3009458244e782be139a423c50f1155210e2fd8842903b0cf419b830310c5185e157881d0c2d20d65bc89ee90671d043ff88fa902f00c428681a087cf12dc482403587ce104446c847f00690fa613385fb102d02061f4808108291dee224877a8c2b185450744e5913a139430187ea90470cf419a80f910dd200e40186350bb226d23c4c5fb055e22dc04e8788903303e419e46158a9e1852402c03301351d863b08b7a8ffb2c943fe88c29007276431a4801850a0a04063807a8c5f1aac1758b73116e18bc08189328bf32a2454a8baf10822a2c2fc451391ea1ec2201c40304f90d1e1a383928187030c28988dd18391fe60be8a9e8bb723c448485db1719053e2c2814f09dd1f9e00c8235030901b6175806c8d7717ec35d47e186b2280a105c20b0a611f1e2cc8b188f5b2c944a381828f5312b458d8a588f33201440741198c1e04623bdc5490c391d7e1e785ce8eaf181c5e04745825609940a88ab0821315fc0844323952a0c8c19280e515151cbe133880e838b071415c471b856a082c0e346ab85da0ab40fb862e8d4b181c31242578452095a319c62d0c6607bc535467d82be19f234cc51117f51a565a580968cef059460845f385aa1d7a2d4c745099d161e08681110529032606486908acf2dac2c742e38c1a0b8c3ab45538ace17422a3c7210eaa297229fc561172914de2f286428a5f09d44ce451996862fb227bc2d5128620043f2413597e604d2273c137033913965b38bec898f0eb42bd44a38e0e17cc553446f82621fb2210c54f1721107e5288324882f058c18a829c881f1e6c4d6855b0f5110161e7890080bf))) (q (ReplayFast.packedGroup 6 0x1ed44d8837c800f016c003827504e62ed44974007802a1eac3d3800b0f66016c00987c30546301c023802b007a01fc14b82d3000e1eec1658241045a004c3e180ef064e1b8c3ff877b0f820f944278601085e28f2003c0070006130c0a2403d8f4e002c3d980130f86301c01580150f56016c1518c1f0f760194004809b00161ecc00987c3180e00ac1168ae107f20a8c07180fb007a059c40b805f05a6143419387b50dce1c443c3403d81f60d8c430803d0f6901963d58c1f0f76151400587b300261f0c603802b023e08b415188ff05a6019446187490dd628da032c00b0f660a8c47f82d30f56307c3dd85450f62099c08f822d00ca1f042fa81138c2e02d443240658226002c3d980130f86057c57083f9117a0a8c47f86370b3e0b2c5f6405b8f4e016c03240ab9442002c3d980130f860a8c501820f07f9019651080ab00161ecc00987c30546301c015819b00ca026a055c00b0f66004c3e18a21180e00ac151815f00bb2b7c004405b8b5a1e9c00587b300261f0c15180250156016c60386770bd601740b184e680bb009415181a11692145a02dc7a7004a0a8c02d816703360194568405b8f4e2b841fc801501560d7c3da87ab027a2ce41dd800b0f662b841ac8047009e009411680130f860a8c43087bb00ba2c3c0a3805b012201d407782850dc21cc43b58327092a1f343e5895d14de032c29c8840827b1e9c151830c8157002c3d980130f8602ac6068c0681572b841fc86a906c60094151803d86962a4c60240158f4e0a8c45180ab0012009409d81ed027a0d2c5678015007a01320e6c25113f104f609e87bb004a002c3d982a3027607b43ee80130f862c3c01e81cc827b1ed4012800b0f66004c3e182a315c204f413882930c1a0ff4187867d00ea051c0b3881108ba18fa09ec4c30f6a0a8c012813b03da1f74451800b0f66004c3e18ae10cfa04f410b825111c6093c3df85370cee0eec2be8359095a1d2a09ec2a3004a04ec0f6819b0402059c28b813d039b2644026413d80ce00f400a81eb06a20b342b6897716a20e4a055c7a70fba228c00587b300261f0c1518ae1000609d403f858f13ee105c60388850f62051c0b3802b049e03ec02d829f0f6a0f9442780ab071a0e4430581cd027a1eec1aa8b2511d21d345db87c0827b04f40d284d103c90a7e14f87a68fbb228c00587b300261f0c151895504ea01fc3ee8c069147002c3d980130f860a8c13989fb11452556004895515a30a8c60249558546009409d81ed15a20132451c00704e6057c4518c0691af25542cc850910db0d7c280467d90da03ec07a82a3009a07b409d81630cfa27dc004467782ce2b841fc82a3180e25842f4829b0cee235a55bc0fb1329224e2f58892827f00c455b405d95c20fe4151802506a604fc587819b00ba013460382070e2a2cec29bc9610a6e301a587c353027e0052158c09f013a2102155c2ab0bae0ac2570c7b705460ddc3db80870546304a4e1c02b0481170e0d0819b04ba2f3c2e189610bca18f2430c78710c22cba120c0fb012107b612081ec89cf0134147899101210c3607d8c048047097407d83d1004508060128b0e83970a8c139815f026e26842738201119a0944041829b061a03440e543d987b20dea4bcc3d10955008e007802292070c0c570432f868215444e1430181fa026a14fc03105462b7a005c00b10da03e44b5832f060201fc14f82a311fe2ed41f9400b853e002c015896b1442224a436c2a301350cbe4368c250546024414f82a3031200ac4b5829a853f0a8c481832f01220a7c48182a3005606344bc432f853e058c5a6429f92060a7c1518b3110c60cbc5704b4d81060a44473804c920729d44814b4b889218725a1c5410c392cee2148484966b03e404d4b318546066c481802b12f12cae1fb8b3b008e018c04d8093103624d4150808c96430e6c1cc836c963f03ec07a804c96370f940044b0d839e0b2a502ca050c412c263e483d70941086e115821b0ca928a625f816114512c1e25280f5014d2c16013809295f7115440d4af78796171a57ac24b054a142c0b2819c94eb091c6124985896e136a409c0fd06751f5600c823112751e3e329878e8947176c29d86bf0ffe09f41d784a2814709e44c280a30099196e32d8a4c8f1b0b4c4bd410588921e344094103820a040c3ea45af876216bc53a4af381ba024a578c4550c410e061c083a106fd2b9e31e83d112c12b6e2ca8a0108fa2af256cc86f05712b5e23b89ac95a7115c310494782fe251c5924acd813e1f62560c35f09f12afe2cc86b6957b266c2e64abb81ee03fc02649e9913e27a255bc3cb07012ac602483d4954f0b4c4734a9f87a212a254dc8cd0b9d2a6622486c08b1b1d8c2c64a8f896e164c06888cb0ab2183c29889011302043c5da4a3381fe03dc5194a8781a22fd2541c3e3089a1f22540c34314ff1bc43834a77926a206c34a4a73878a12aa4c0c003000e050a4b6cb5f00fe241a3c2c04b0f0910e64c0896c886710c42194437886e10e42f64a6f8b0a08742dd4a6d91c61282535c30908fa1902534c0fd0129298e214843107dd22ae28284b71155297623d8a0094a3115425085bf0c7528fe22a8624946b128425580d301fe28ce02688c70b36173a50ec0fd0955185e2fa86168d5717ec35549838182313209ac38d0269240e15289029303) (q (ReplayFast.packedGroup 6 0x2e4c3d5435186a21eaa47fcc290f5523ee58087aa91db2afc3d54785839e1e120f4c1e90f55035e06b87aa91bf256c3d548d5839e260245fc8fb0f551d5e3ab87aa8d071a0c3d548a392021eaa384c7090f551ade35b87aa898f073c263471b839e1c6a390c7210f551a6634c87aa8a3314643d541e183c21eaa3cdc79b0f5514fe29f87aa8917122c3d541c9839e072201bc0370f55223644687aa91272e843d5489197de1eaa443c8ed0f5522164cc87aa87570eac3d5488194821eaa3b9c7730f55090e12187aa90ff21fc3d5406b80d61eaa3b8c7710f5521d64cd87aa90cb221c3d5485f839e217a0dbc1b70f5506ce0d987aa83b307643d54245848a1eaa020c1cf008106f60de87aa837706ec3d5457b839e15ea0eec1dd0f55158e2b187aa8ac315843d54579839e15e20dcc1b90f55093612687aa8287073c0a14261839e09820e3c1cf038d07960f287aa83cf079c3d545758aea1eaa2bbc5770f55078e0f187aa859f073c167456f8ade1eaa2b6c56d0f5515ce2b987aa83bf077c3d5413b82761eaa0a0c1410f55076e0ed87aa849f093c3d5425184a21eaa129c2530f550b460e782d090c30be427141bf837e1eaa42ac2130b491c86260899688171c842054845937226aa41cc2a5009603cc60d41b5836a1eaa149c29310a91d6e09486a68a2f066c0ce80310a2d191e0fd81fd1011032606580c880bf26d41ae850d00be232400445578c8e1d6c2ab45f78bee27ca41aca65012d20a611482270acd0b3613282cc902f00cc006885b18511f4e58d83f283df1f4c09787550da61a8c0f74811963e29ca405c12f03dd08fe41a87aa808b011411f432f87660cba385c70b080d1fa658d82750bd91f7643a87aa83f307e417b447588ea12923e8c3c709551f3e2fe8acc8bab11ec320428b91020a2c61f4491889203bc24845698ad21eaa248c83909221754398871717711f2e17386c90daa20240f982aa8f0f16f40f885b289cf0f3c016838286db0f2c27342c3868a0db212ac25505860ce2386c70d085212a23a5c8d512d227a238ac2d305d60cd416187b08e1b0f2c50e46a98b260e4a227c44f08ae0e4a346ca330ba2129c23c88c68cfb099454c466b984219aa33bc549142519ae44788df17e504e609c87aa8c6f2cf454883e3075a0e4a01ec549007918a650887ee8c0b0f2c23b85cf0726219c1d684aa8b871bac61d458f895a275c4e7455d845229c229bc5cf074a14a61ea8bcd0092018c0bbc84502ed12ce259852889cf2c7c25444d184d60bac45b448d896a052c5714461984e1eaa21dc5fb05d61c14414863484db0bcc1788ab504d910be03a8096882f2a14246440d8d921fec27784ed0afa279c3e843fd8a8225721fac2550f550ea62ca8ae706a10e6622c894a871b0b0c3d5437d8892295a1a8c55d15b500ee01d866b0e190a0e60c82830dc1083622480ef107902e605c87aa841308340e3820909f50b2616487aa868f29fc1a243278c9a01dc32a430d88c22982172c1fd17950b8e2fd82af05b62b32166c9f50cf62002165ca09101101a603483d4812f02545a38096854708bc45f429f8bc6180c302834707e90a6e0b2819a8533001c3d741c58c1e09dc0e2429394ea2242147c3c101da124a146c16512990a161f283e10119036621a80d909090a0e3fd86c90f9e055416e87d084830b7c14142178d8e1bac4e28c4718320b7c564420f897609dc2f641ed81fa2cac25541eb947e18a42f1860307520fba0e5c9790099068644f86248317227c4e940cf819e01320b3c39b07320dd20b1c51f1581057e1398bf0828b255c55d84a6827f0cfc1b7410b8c1a2762032c27d158e31544cf405f8a1a28a202dc151126d00f659f87ec804716240d6868d0db622da00ac4370875001e3d380070f7e00540b3850b027d005600a87a700161ecc00387bf00261f0c57083f905460d8c02f80230f6a00c428a813f02c600f40238317180e224c52f8a20807b14544668af9009a00f442f40238f4e005400380230f7e016c57083f906c6017c3dd87ab0f622ce41ac8065028e2c943a9871312a62c943a687410eaa12b409882671722154429e870d0cae02ae0d5810a80cb1e9c00380230f7e2b8400587b300261f0c15189f700ca09cc51080250b862ed460a85e507f2020c1468715167618fa032c7a70546002c3d980130f862b841fc8363002a001c0118b390f7e016c02f87bb0f561ec46038299052a013c015807505a62f3c08f80650a9e1f043f484e480cb099c1ac87fd17221cfc36a871714b6102c20681fb0baa119c4b7856680471efc00587b300261f0c15180650156002c3d980130f860a8c2f28a21004a170c0118961053618f40418be2827f002c3d980130f860a8c4058c0712c2288414d8b110106233209ec515027d019600587b300261f0c151806501572adc603405f80be14440e5800b0f66004c3e182a313ee307c00480250b85017e00587b300261f0c1518065180e017c0158291012d01961518a21051e2ffa02fc51100161ecc00987c30546301c14b802b04ba01fc60f81a480b7002c3d980130f860a8c1388a0307fa057c3e1830f0c1a18fc17282e2807b0f3c1be4007802a1eac3d3800b0f66004c3e18ae107f20a8c116805b023e001c1388a0307fa02ac60f814702ce062c3dd8363165e15143a187fd0ede) (ReplayFast.packedGroup 6 0x1f0a183c3070f850c5618a87c2862f0c5c3e1447f88fe1f0a241c4830f85168e2d187c285ff0bfc3e14305860a1f0a2cec59d0f8516562ca87c28b3316643e146398c721f0a187c30f0f85182e30587c28c1318243e1460d8c1a1f0a2fec2731045008e2fe802280e709d40394491883212420f5c1310eb506860d081ea8cb3093446f40038006265a302c3e50e5907c60f888288c07140c547428184d60a02104c89f041106e609c81b887d704e43d542778c220faa12ec25d128d05a609c816881af09dc06b45e184a21a62202c25d0809171e30185c686db12e41b645d5913e1f722e5c2a11205156e2ad89a48b8f157c46240c396a6030a2b7cae1125a0fe41af45558fee1f12166c6c70da60b320fbc1f7126511de23b87c289431164480449d854a267223dc2a1054a1ebc4b187a6871f0f2c07e870c826b0e3c09a44618a0612e42c984fa85030b54140400f83c6003c01f445790e611ac37140e581ca1ec201dca9515d22d9401d438981ba02621c2c385071215520d7ca830692143c4658393026a179c0d7440d88f61f0a204c25b12e90f16152898e80d301a42e341c38f7e011c3e183d11296174428d85988147070c05143ad88a227a21d3ca2111a50e5e61088aa811317bc044436d8ac223fa044c12b0ced01ce04483e100e50d46447859b0b262aec5f9844d0d1a0f440268479094901ce21b80728407080c2e58170869b2eac2984245903e2362099c271026508265778af083af002c0068c2501f205bc46985e90bd6140427e8b490b36147a006c2a1180a026c469800d125d06be22988e0834712d43404145869a118209ec7b300021efc30984c316fa099410b879705be1c943ed8ac482170ab415781af013e196205cc99b0fdd02c63d7826500020fd405887c3093a0cec12a87b105d60a943d38a4d0d7a1b2436a880911fa22dc0a486a68163000453580b1078a0f44026889712ae11dc4c583928163000453588c703c21f042e680b90162220c2b740b181620e5a05cc477089a0512058c1e111061f02000c9990f86177c0008a5d08f60e4c1e284a909422c7c1d6859d0b9a219c2ea40018bbe07843e089990f8600041c980b10f5e001c05c85990f7a1ec42fa8c510d861f6c3f88791027a068c299810a834716641e281e10f82252c2a7810a827b11f418b8640821729e430d833f087a0fda05cc9990f8602c43d7800702f2177c0008393078a1edc0f087c10f66130c08587b50a36068c0a380b90afa2c6420685c681730d64256812f14aa1ea43aa85330a9e1b1c2e880b904fa21d44b0826301060a72085c3630bbe00041c983c513321f0c085859d163e0db4539847d074e300a085c9990f8602c43d780070bbe00041c983c503c21f0458c87b1171614cc2a785cd048a114c22b40b18162177c0008393078a26643e181e10f821fd42b7810b009616744a5410b88a62042058c5df00020e4c1e287b313321f0c2cc80b102161af436186c90cba20240a388d70bc226b44ec813d0a121814489413d9012051c13287b700ee1ed41af89a90f4e1f54204410b949a11bc3d3856f11d902c64cc87c30f660b4c16a810b0f6100064cc87c30b2a02c43d781d70f4e280423e88cd0002142c25e88b5158100064cc87c31316280423e87b701621ebc0eb87a70c1214842d68363027a1ed4000835106520f4424c804d1142082a0ebc7c3149a1af4364898b05a620243b28147097a235a058c9990f8618242ca81e10f821ecc0038b190412262c09787b10a9e0894169872f13461b0c3ed86b10dca075c05883208bbf113442e45978b3617220f0c67503c1033e14a829702de033a22bc3c514da29ca0f0c1e10f86115c4cc426f84de06ac0a585de8417165c105497581fa25d222bc4570ab6180c578499b8d7a1b542684601895e14f426442b1855a0abc0d482b088af0e4c22b80fd14e507863008af10c022bb423b8a50827704ec0f0499980261eca4cbc07f012d26461a48a83047d260e4638812916b0f2c45a498195ae1f0a2c6cb6d0b1925de064898312910afe3c182bf056e036c51545f9849a0b2419e43238766210216fc6e50f2230645d785f905be0c8a05fc0bf0d2125be3c587970d921b1c16640c38692030c1f283f292d301d404a4817901a205a0d9c2670bea19da0b4c1690366268217bc2290a922572060c0c105ed256e114812b185d00ce01980470509255662887b0929b08440cd49478a2a1d7a38dc11b0e3506e61c689ef037209dc08c8ad904a6078a495c56911b10cce1298332924f15044958926900b1dc413889e28b972ac42e5423f827208fa2a9c3c50aa51f5e0da81e28f33113449a42dd85be0b7413287d70f3208f23fec2eb0ec91cb608c82790e5a02943ac42418ad22d5a03bc07704811eb600188048ea704ac13e87db0dca30ea236cb1b148d10362998b8b0f61101e22983f0846312b41ac8b2509d2052c2918a2680030d64256862b08de1af43fd840d09d2054c0aa800083470d6409784ad164a251c3fe87ad0eaa1d343a98231043e153429d86c70e821c4c13e84cb0bba0ebc1b5846d080d05de0bb81a2898313040dd853081a314440684817807e07923d5c30b09b51c5640b87aa84ab09543d543a98e2a1eaa104c3a90f55080610087aa839f073c10441eb839e07aa0e6c1cd0f55252e55e87aa9203))))) (q (q (q (ReplayFast.packedGroup 6 0x153429d80ef08922ab445686c50fb6197c3728aa10fca2eec10f8841018a00ec05d400180020184029832d01fa2484046833b10c611f431f40f78b4618f2030c00100a6248404680f705920cb40f080fd06761e14030804d040e18f2046c053000203dc196830506120c1c198808d081a27b4254408d88aa2bec255808d00c6026207bc32d00a6000407f8921066e03dc320849b0c4903fe000830701fe0cb419e800101fe0184196c001054a0004150832c889f188c5ba852b0af10cb6196800101fa014c38181e112421eec3d387bf0f5e08a42a2890f079a18fc31e844f08fa11dc2d183930fa20132381c053124200041648a3e865b00040298921065a28fa07bc337066a03dc381405391ca014c0008883054a03f419d824d01fa0cdc167860d0c7d220e23e80530002220c472c00100a60c1c07f82a51329220e07e886311c909ce04185cb02e609cc5af41ad8a8a04b430f89090db21abc156895b035a0ac240cc8830f750b5e18488c705ad0f36304859f0c790b962298a7285af03f418482d7060d0116404817f03060ba402242d787a2240c206863883870f3450e405380a6070c3e0429581fa0a84182833b066e225c16787850c1a09c444a82951032269a130c30704c1070e3dd854f05ae1e9a09ec44d072502c623e80e080a7000407e80530f5e0c14150880f048611f404189e1053d014e3e087a71162000418f87bb04fe293435e86c30d921fec32e813d0a66150429d8b7d016212b40a8876500b623bc1728b9b018e01160298044816300041fa87bb0b320f2c2e681c3060e02c4320413d8f4e0b5c3dd4001800205e414c813d0aee1eec098846f0d861fc409e845512422bc429987bb15aa133a2bbc92115e223c42b18577072611dc48086de827b00040bc87bb000e04f2321c57d0c85240e07d8a9e827b1f0409e87ae862318341888643040e2532480c45515f62c1a000c0010f4d23b622983f68e1b142427d40018e1a00043dd470d8f661eec476870c91e318345e88a3e8e1b08cc09787c112422bc4299861f0dca1dbc4f5870d0b6923b63dd8871000300043df46698cd2007214ac60d0e5e0c3c14a82c08b2f18242ca85968d1b165423e84990d1923862d083148d4f1824353470d85a61c32115c6e50f222eec3f2822b04791a0630683110d01237e284825d074a20d246bcaab05f2260a2d8c5b106aa0fda462c30f166522d619d889f903a0c1a44bc2a10872260c167808311291ef6150881287970f2c28487bd097e28d2440c2bf012521d617f863c90d716dc2be8864830f2b940c348678a2a297c018885e903311dc14f47f3918e206231cc7f30955169631c84a6857303fc522429583920a520f3c60d06220ae2007c00f03cd091e07e802b060e0cec12d8863048e11f432085a50c1218fa432c3050c7921561f6835314421d623f4c4b9027223fc3f48880906b0c1c414c291103d0b6e1d982da9023167c304834d0a01094e150881101f2094c407482384be0cea408c8d304e609d400488110019098640f863d0676168c130481f8b3218f2408c8d304e609d400485eb10d6021c52f835f03ad033e19d85e501f2033a407c30506750ae60da82b88fef0a940df428d851a30923fac0fd18651fce25f84a90b9a10a424486388fbb07843e047c38542172c4c1474b897e1722343c40910260b3c55b886e8c3f1f6c3a1899e8c030b3c020886f07a21ee218ac3150c79165e206863a8ad7103441044bf83c21f042268c210f76308c299843d15b9127e10985ab02ee00ac183c309060e013207ac0f5093e2a6a218c29113020e4a1e4c0fd060a25ac18183d1095210a44ac8488853f0c1431f42918c16046e3048392822b045449085990c7a0c244638307009a0a7c08d8a4b15d6188a08dc1150b32248431e8309118e0c1c026829f05fe18ec0f082c9052212141f083930ab6046c48a429f8ad60f242e64291822a24842cc863b085210c41f841158522045425f8aed053d12fe1f1811507e10a7e14f8620822b139414885090c3e04541258596822b139416482c5022a071c2ad87ea822b0a4422884590a1212fc1c985930ab6045427d4117897e045a19ccc2506710b6e2a8844700720d04343429180d21eec3da82db0f5e0a640bc82908acb05bc0e3429185420b841fc835f00d219d40eb80031626025c48385e305220e64478839285c31edc51d8087106a0fca16dc4e5058a1ec413382c90262203c17585fb0d7a1b0c36a87f1055e0b6c300809f1646133c2a882e080d3078444f874b0aca140c18d859300d11d7e2288a0511d10f3e149800b0805046e08d81c684bb14243af402f86260c44026830f079e097420288650b3214cc2b287bb026212b401783cf0f5e11bc36187f1099a0cfc1c147bd8a122bda3d5c12f0fe629e232dc12f0cb51ea658d85ec8eb70eec434472f8c1a0c3c31e472d8c1a0c3c32140d981b2190a392c675090d105620a80dd090d1c362be863c8d6315f432046a7897a167c31d8501081a0d7a34cc63b10aa18fa346c32912951a062ce863c8c5716542e6431d8c560c72243c62b090d16ae31585aa8b4f18ac2d344898c561222321c6430f8518ee31d87c28c7f18fc3e1463d8c7a1f0a320c6410f8511f623e87c28b3f167c3e1448189021f0a2d0c5a10f850c4618887c286270c4c3e143098612) (ReplayFast.packedGroup 6 0x66c0158307067630942ce821503ba07562e683d5074226241fb41d3897a167c27d41c98f8200ec017808d859202320d6c4290d31056e2cc83f511bd05361548c2d1072026c431829b184900ee01d87c1000201de22487bb0a9e2b7201dc0770f7600ec01781150f7e08a42a289210262000430f876f0d5e26bc0e981c90f62255413381ab035206b40a686c305a6197431e8257127615f40ad85b70d2e0eec33441c9807600bc08a8921058a113c43a414d8a8a04c44b186c30cba095c0a6822913e2099430f86af135e06b4174864a83331794305890b0909026624281c90e5901de04c87bb00ee00020c6c4b10ecd0376018850d131e2b3c431828c80ef1f0403b8298813300bc08487a7007600bc0f7892103aa20741af830701ee0f3431f8c25009a1fac19d80dd07e202642f3818d033213f20eac02f07f228ec1f887eb079a075418341ef924200c440e830701ee18fc61283890099042615287a6818b12cc3a781088177031419a89c9066d018e2e683d500c62cd201dc0010f7600ec3e0854f08922b7201dc7bb007602ec0178001124207bc3da8545165e08a450f83bb0e861ebc3b7886a83df24840bc87b50f7e139416287b103de1ebc07f886483df099c3b289c714362e240fe82e9003214f42b3403b80021eec01d8b2f0e861e443bd87c10f4e00bc01d87bb165e1d243638131079d05de3da83fd0f8100ee3dd802f00021e9c3df829900761f042a7842108921d0c3c8861b0bea1ec417f881511ce1a04026403b8f760004017825b054a04c405d8177118614cc3c4803a83ab012424e87b682ef1eec1328b82818b0c243f98306817702ec0178001018a1eea07fc59d019503160628b2f0e861e443bd87a70452287c3d787c1124226f443240c586ca1e9c06287af0f7e10e4065859d0d02219449082ce81970a841828c25104609cc02640c58262099452681ef0eca1af43618b890d92197429e805b11de031c0f8406580ea0192028c92104b2218c183805081771eec05d87bf000200bc0058031054a2cbc3a187910ef61f04490898f103a29dc61283070fd6168431e40bb8f7600bc01882a5001612b412d851512be27e40bb8147023e16742e4853311861cfc3fd84ed06ae00c4356885e807300e41d9839e8127075405a82b2805f00bc3d9407b8f6a1f041dd8a9c80a3120c31f40439242188401d87eb0fc6165431e403b9242188422c87eb07aa18aa017c043007600043dd802f02f21f040288298805f04c4077817905321fb43ed86e5121a04c40bc82990fda1b0c3f889210f7e1394586802f0a16166440f82b50626156c466875f186100be3df813102f20a643f686c30fe21af43648921005e0d8446185330c421fac2ca863d0c760b4c189869117ba2cea017c4ad0062145403d802f06c60dfc1c0833f099a14cc5a883930b2a17243208249119a238c579407b8a2a248401786810c7e11fc2418aed080a013203bc26508922512032c1470511014623782650fb625143728791088a10fc5748afc808700ec000805100861efc2b68251124205e4003805717a2188422c87eb0b2a17242e6851507aa1f8c31e405789ca1efa021c03b00ca1ecc000805100761eec0498bd10f6209ac16a80ef0fca24f437086e30dce1b2436a86bf0e221fb40948ac300861fac49a87b700ee015c05d82230c8e1f2c0f985b9055a0edc3e7404381de0b5420f87e50dc61afc3f681290c9219ec49e81470a420314021815500f612f42cf83f9117903163f286e30d7e2b0c37387110dc21b540f582ab013e02744ea80bb91822b22049c051011b248428c406186c21ed41dd8b45092628ec4c987b680af14d42a184c513aa289c2ff868e80a31f043d9803b00021eec046844900c2024c2a6853b02f20a6405d87970f2a1bac36386610e721fb409480ef17761f943ec82dd00ae014205dc54d0a762ab430c8ba3150222ca030c4490126153429d8179053202ec3cb87950dd61b1c33087390fda04a40778bbb0fca1f6416e83bd00a3014403040bb8a9a14ec14c8aad01762e6425140bb955a194c39586e30e6628e455187e5047a2ca41de841908e60df2049c17905321efc12885db023e04a4224861d01261e2c3cb87950f6a1b243758739006214540cf814701de08343f2893705ba2b0c32b805715961c8c1be83ff0835024e0bc82990c3a1e5c3ca86eb0cc21ce451c80ef041a1f9416e8ac316520ef4028872908320df405d842508e502363dd800100761ecc2a084490c3a1e5c10b806582f20a6201dc03b0f4d018644d80ba80771ecc032803b000203bc3dd812d044a248403087bf09ca2c3403386210fd6165439787af08de1b0c3ed865d0dca23bc19082d3103d019e33a8aec80cb1ecc01d892100021eec030898d12aa1af4364806516a2188422c87bf0726165404688e10c7618f418b894b009a12140318067010e024a046c5950f621ebc2f984bd079a18ec06f820b063101962b1840f0fd62172030c12f01de08cc43989170dc61b9437386e90d7e1d0434f861f0e221ce45638807139a019453d854304d20ebc3ec87d518020dac4a481fb08c6195201dc7a700761f02029c5e707c221b201dc7b30f76000440c8449025e176c29d854d00761e2c3cb86eb0d8e2a843f28bbb100e2ecc10f85d70bba195438380c50196109a01dc12f0bb6)) (q (ReplayFast.packedGroup 6 0x1af436186c90cba02e41b2880b016d02e63dd80770046049407e812d0f5e293435e86d50d9209943df82e5000217bc45887b5005204f421e844d12ca0e4c29d81570f620bac05c8b7311fa041c085415784aa1e34451413d8f76293435e882f0daa1b2413280010bde008c25284ab08ba0f4409887b105d602e45b988fd0c6a041c293810a80531534014413190de0952096c8710f7504963e082c90249035e30780d6825309b414340df80fe29a203bc7a701be01dc09440df81be04a64cc800081bf037c2d6802300021eec07e82a50bf22df414c87b50f8209942f782050f161e4436a882f0e8604a43d882eb09a2277430b85f7013e07ac01489fd099104a601180fd071a1dcc40e886e824b115443f40df81be1e9a07fc81312d60f244bc40df8002266401187bf01fe03f415282e500ee0a643da80df024a04f42d840df8f76008c15281bf0f6209ac03b825101fa0cec169800105ca17bc256836101be1edc1ac81290f1616c421e861b0a7615340968969145d04b6135815502a6042c513871c82530d643dd84ad04d6000401186d50ff622dc59284e902a607da06fc0fd054a008c128833b037e002c3cc8c23126a2084011800101be126418e82131295049619485930d6d03fe3ee87be81f310ac20a841080ef03f41e240398f0a0cea011c8190002004c3d987c100ee115407c87bb004615142d680fd15f606842528675058a11743d8803901fe1ebc1508aab001a1224510800902da23e207fc7bb000203fc52640778f76008c2a280770f6a0eec07c8229137d03e63e080770046000407c845500261ecc2d681ec81ff1af4417884281f301dc3da8023077600043d380130f661eec2a281311152042407c84cf09920d0406780ff088227f207fc0010f7604c401185451486187c39a40f980021e9c3da873f0e8e1d0c41787390ede033c20c8632819f000400987b30f6e28ec0a640bb8a4a212c521407780ee008c11487bb000229241b280bb0f5e032e00987b3054200b404d80f911a630341d340bb8f76008c114812d0a8a258c132861f0f561b0c357865d12b627c437740778f4e0a6403b800100261ecc08480dc80ef008c1328b850f7500c610885a6805b009c016402988960d042d4861a8047000400987b30f7e008c01480770062184c07e80cb01761eba065c439112e0be416740bb800217bc3dd854f0262258c32d861f0d7a1b0c21e844308961abc3cf86c90fe212944d78a0708ba1bb4178880907f618d205bc0fd05ca0e3c35483ca80631efc00085ef0f76153c00987b3141e185401c874908921ec436389630f5e03f423d88d6805300c401180010532099400987b30f7e1e9c12d8613054a1a1c00080130f660a943dd85ef026225043c5879301ba1ed416d8029012720bc00087bb095e12c44fe873b0c9a1634186403180461eec25681570001008e3e087bb0262000400987b30f7e015c0f08115058a12b43d885fb04ce008c01887af0542024c3da8361144a2ce43db846506b20cbc38583dd007214f43ec81ab029619c411840938f7600042fd84ad026200e42a8853d0126132c39f812107d20f6c5138a5f0f6e28841bb409386ca0cfc37783f307b609ba01cc267000217ec3dd813114b21cfc3a486d502421acc049864d135e06a419282ef0ca900c600087fd0f75008e3e0800100261ecc02b82c50f62000414c82eb00261ecc3df87a704b6099c2fd87bb022a12b40f08131054a00c43da80230aa214f417186d90e861ad426583db107d008e00085fb0f7612b401188c30e7e1d0c36a82af05c602dc1a0803880631454433803107c2217c1b188c8805b00b41d3407b8c1611fc31f403b8b6610a4321402f8b2216ca000c0bb02ea00bc3dd81c90a8204bc00084490c3a1e443a184c90ba604945bb8a9710661db432b86f300760d941a183b7142e1e1c0bb403b8f7607242a0812f0002112430e87910e8613242e98a970c261ed403d83bb044205dc50b402f807600bc3df83f5031a16640948305019e2192025c0cb01fe012c43281990c8106363df802f00760fd40e4800108921eec097817912ca04a429980ff10ca17242e6860b0c12146c1e1839282eb02ec0e4802f00021eec15087af089229343ed8791168604a63d78179007600bc3df83f502521ec430682ff071a221440f815b867205d40da859d042904a63df802f00760fd43dd81c9149a1f6c3c886c30cba1af436a86c900021124132812f063e17d447e861b0a6614ec2a68045028e05440a4815b0b32042c2e682d3103e0f34029860b123a0e4a05dc02f0212072401d80010f7602ec3d3803b005e04a40df87b08253099c09441778a8227340c684c8825307242fa802f0076093400084490f76150430e87950e721e4c38887910e861e2c3fd86d50c2604a43da817707761e1c2d9857d039a0cec32080e3162d073618f82d3060e0abc027809d047104a61268031131e038c07c8c25060e04a4286828c825312b457f811f0336051c10884ed09d619041ab85af162d02ee08487bf0f4e0a641fa80bb037e1ec40f880f9184a16740e6850b0a2a1ed4094853303a904a625685f50892186c3c887430992047c09484490bea186c3c587fb0d9209940ee8651028e19fc5928800839b17242e783a503be07341ea41f187ea22d20f7c307066d077615280bb049a) (q (ReplayFast.packedGroup 6 0x9161228000826b04d40004209841200021b6c36d00010dde1d68000835f06bc000400f801e0e120a2c14500010dae1cb800086cf171c000435596de00021a9c46100010d462b78000869f227400040d181a200021a5c92b0001030e0618000869318140004241848200021a3c55300010d165f3800086872644000416982d200021a0c715000105060a08000867b2fdc000433596a60002199cc2100010cc62b98000865f223400042c3801e0b0a196c8ff00010ca64488000806f00dc0004321801e155a18ec3eb000104e609c8000863718dc00043198f92000218bc5d500010c3659e8000861719ac0004309983e00020afc15f0001083e10780008317062c00042e391560002170c00f068d0b76541800085b72a1c00042bf801e191215ecb0900010aae301800083d307a400042a990a20002050c0a100010a6e4238000852f21dc00042938a0e0002146c82b00010a1e1f3800084e712dc000426f911e0002136c8af000109a618d800084bb23cc00042598a0a000212bc8a5000109265488000847f1c24000423d8a06000211dc9a1000108e611f8000846f221c000423591b20002118c9510001088e1858000842f178400042158eb20002109c9ef0001082e29f8000840f122c0004205846e0002101c2bd000107ee1bc800083e72d5400041f193820002045c08b000107b65a4800083d72f6c00041df97e600020eec3ab000107565ab8000839b229c00041c995de00020dcc9e9000106ae007838a8343237400041998ab200020c6c561000105de2af800082eb1374000417189a6000209bc137000105be287800082c7003c1a241578aea00020a6c571000104f61a780008277135c000413389aa0002097c353000104b626c8000824b136c000411989be0002083c4e1000103ae25d800081bb12e400040cf8ad20002065c511000102e61a48000816f000428183491156232c31b40b59556090a059c5a70a01024e00084b70a0604d4384856906be23fc4a88a2111b601fc4278437072501de21e887a80d70f8c099405f800212dc28185690b3224ac09a820309f5016600084b709be26145f9881109ea1a9a014c001096e23fc0dc81190f5100563058477089a0f8c00a4023800212dc281813511b610c200fc0010a0615a41fa83510b91004e00084b70a0604d42cc8835052213ec27c863b0092097c12e817106be11fc543400f89860006009800f003e1f04000802313320b2402b858300ee1eec003812f0d061ec42fd826701721edc2328a190b1e1e743d087410e1e29644e6848d0a86289a00fc0130f7600040078007025e01dc2f7844912821da43c587910f2a1c5c3fd87430e7229642a6801f0f6a0d8451287b708ca08c41b3401f801e004c01180011332001c03b89410f2a1ce43dd812f089217bc3b4833f0f1612b449f87b706c611943b082d3003e1dc43d883e907b60fca00fc00113320a8403b80e309260ec41bd8027011e288414b4013804600044cc800f000e05e403b88050f62004c3e080030592015c08a87b708ca007c3da841900521e8c39c8859148500a61af851f0f6e00042fd8999054201dc0118a19137615f4169816309fe17a40b788d3184a0cca00fc0cb0001004e01180011332003c3dd88050f62099c2fd8007025e01dc4a0878b0f261b5441787110d56272c00989270a8212c411a864a8027008c0008999001e1eec003812f100a1ec4133807712821e443a1878b105e17ec15081790f7e004c3da8029012613241f4853b0e7630e41ee82e08027008c0008999100a1ec403b89410f1620bc2fd82a1005a142456f809b0bfa0024612834b10b602da008c0f91269003e3d787bb002200044cc80770046003c097867d0f820b2402b8583138d003e00089990212004401180130592015c2c184e50f4e093413287bb095a007c3d885fb05d61aec42287a50f3a051c36d87410d1e145c26883db023e069c461881d00d614cc007401f80020a4c4cc40138f4e09943dd8011000201dc3e085ef12821e2c36a882f00261ed402f87b10d56134435d88430b1207ac014873a80271f043dd8077000225043c5882f0daa1e5413284490bde004425687790f4e004c011836500be1ec417586ab13761aec4d982af163a162434483df0cca1ae42348653015e02d400f823b0772016202fc0011332008c3fb40118f5e004400080770f76017c4aa87b10d7a17ec17586c9105e1a4429280eb0c61017e01180011332041c3e082c90c0e1462008c00100221ec417585fb020e09944cc807700461e9c3e082c900ae042402f87b708ca2c0c3d287a30db61ce415780cf0f6a02ec20c80b31291033e00080dd1331017e000805f13310046000899900460e3408380770f4e1f0412681150c0e128408480dd019e0f4c1fc801111d21e6c1c981bd057e1f7c007401180022664011838d00220d5409d8658820f09943dd8001133201dc01189410f161e5c36486d5105e1b1c5268109024a1ec417584d116061aec4218a3b0f6e1174209807503ee041c14441258002266401181be81ff106455240b980021eec1f08087144a104c1ab845d124620b44e7400380160a8449280870006246c533405f87c2017c0a640b782de166c38640778002266407e80770046049409687bf07ea02dc15080fe816f01dc0118125025a1efc3dd87af149a) (ReplayFast.packedGroup 6 0x34009827f005a014c3d980490f82001c3df812b03661ec4138806b061e18342f683e505a211ac15d86e30d3a02a43e2864f123202f40fc404984e6166411e84f9009202dc1af4053805a004c00680530f6601743e0800701ca1efa02ec2730b3208f409a80cf0696234427c8291065a0de4039800880a709cc138806b0c1a17b40b5836d065a055c1c9402d8026007c00682a1060a00b407e803b86760a5415080b4805b1f0400680130076014c182805d000e1efc3d8802f0bea04bc50583b1077600b43da405d84e608f409a882880a70c1400182a104e609c4035860d118a225403f80830132035201dc013001a094a017c2a1144225b2011c5f504ce11244a1846b0c521e2c39981230daa279424b864d015e039c15982af03ea1952009c00d0046004c017803b00a61f043d987af0a261efa029c00d002600ec017802301fa038402e87c10f5e1efc3d387b10a92258c2fa805f0d861f6c32e87911232186c0a3843d00de129425581df072611f41e383ef009a168c029406f8d4e09640e9405f85c6095c299811f08061f6c3c88b1501fa0c640e184a50bc60c1c23e80f70099017607e82a5059e0ae40f7403b847a05d2017c0130046003402e803b005e1ecc3e087af0f7e05ec3d3402f84e6044c30680fd05fe0f3431f80f708fa0e4c02684530fa1004e011800d0f821ebc00987b1005e1efc43e878b0f2e1b24363805f11ea1eca02fc9630f4e030c132800d08f6016406b85a30612309424e835f04ba051c0c4809100ea01f41448aa70099016614980c304e613e427d835f02ca1272017c0b700b1004e01187c10f5e0994006805d00761e9c3a987b305fe004c01787b480b309cc2cc823d026a13e427d829106be0f844b88117039e09ec4b983f308fe0b6c1c9813b0a6100ee30682730526068401d80d7026e016202ec60d04e6166411e803b0226017201dc27309f2030c0d0893901660d7a017c27305c6096412b84f106ba0c3418d85eb01b100a609e845a804700343e087af005e022403887a700461efc099808900e209cc07e80e1044600a2017c7af0f82003401d87b1005e13dc3d9402f8f62017c3df87af00de01c43d387b507760994224894308d618a43cb86cb0df21db409186c711fa2d844fa86570ec61bd434986f3027e02540b18387073600ba04ac37506de10641ad403b8f82003402f87bf0f5e025403887a70f6a0eec01d813382f61eca01dc0950f4e183413982ff071a221401d8223065a01662368008807709cc01d846b0ed900a61968059005204e409987d2827f23f400c87f9059500ee306838d05fe22141f182770bda002419683550a6600ea089c3e304ee083c0f68008804708f4011409584e60a4c0d0833d117e025413b800880bf08dc11f805e81c311dc22684a4816706c44b8408784e613f450684f880e3096412b802907c60c32037c273054a0a4c0d0833d049a02540d2819d07c6182c015816502c217b4183804d184a0024038806f09020382006c00d13310176139823d026a04fa024c23d04e604d400f808707c2104c0f68a2108660b6c1c9814302da0d4a00fc0c306a1003600f82a100061f0400385ef009204ac02e80df01fa00341d3890705a60be43d8826701261efc2a482290225024e02381ba80bb001c2f7805d0f7e282c1d883bb0f6a02e4016c259005a0e0a02ec5ef00061edc0058273047a01741af84f902fa15f429988991431017611e80b906d6139c1f18a5f074d012600f8003054209cc049805d01be03f40068a21074e0024024834302da04e4390835f016501763e0801f0006024c3df87b70bde0a844a0878b0f2a20bc39c844914861ed412c8257005a17f40a0805c83770f4412f863882fb08d446a823081b318342cf80d916b505d60d7802282d70f8c58d81dd02da04e4390839280e709cc171812d00e60d7a09fc2ab072501ce03981de823b09cc14981a107c62c6c0e4826c822302e417188e9039104360bb83928197032c3df402384e604d401184310b2e0d7a009c7a70026258c3df86c30e220bda014c33d04e6088c09681df0c12167c1a681d2803f26643e0801f0f5e044401440d7852609cc14381750a5604f42bd4089867a0432014c0fd0f7e099413980290a9202241bf88bb0f4e047c3c58293050e1b240ba813d0af61dfc295828c80530994014811f02721b0421e8204805309cc2ef8223012a0cb408c81df023a10f431787b1071a035c0d88028823b09cc1028a2d123e06ec08e84f30981044600f87af048a1efc132827304ae1ed40888549011222ec3d3879505260a1c39c8175027a15ec1c8844908b6290c5fe411184ae1ed41dd82651532250422487910f2a18bc37d87390f62290c0df8a3b0f6e042449a80f912de0fcc1ab817d027d043613982930bbe02560ba820b03bd007e3d78095003d01963698064803f08f413980fd035e05ac00f8381021a0d7c278410d82d608f413983e103da050c088810d12e20c2c216847487030c7c429825b0d0d05ae0d7823d04e608d416d84bf040a12ac252847507a216fc23c835f009a05ac27f40958bde0254122c11f0cf902561a582450f2e1b1c4b1847b0f4e096c139823d034206740d28af502c200ac6128009009a01f404a437f8bde19da107c611041d000642a800080d301a4000437d93be00021bcc7e90001)))) (q (q (ReplayFast.packedGroup 6 0x1b600180130f7e032c03381b904b617441d1852880d3000c00980690f821ed43d787a7128205443c5896f0e2e1fec07440698006004c15280690b061f043da87af0bde25041dd878b007620bc12683a9136501a600182a500261efc065825b00d21f043d789410f1620bc03682cf0f62033c19e83290d7614a45e4406d8f5e004c3da87c10f7e096c06582a5071a25043ca87390f161b24132867d023e049c0ce86510c92051c33f880910020bc420c8465164d01a615287bf04b6004c3e087b50bde2504224878b0f2a20bc39c80ff00231edc51d800300260d84008404786b20b0a01dc549142d00be02d88491231004e01d8013124201b400582a1005e01a40468305053e00e40234069800600bc3df858300da001c009834500d21edc3d8846504ce17ec50c87a50f461e8436d86b30e220174114895b0b6a16ec29c83c105620bbc17688410882027c1ee868a80bb02e447481c9066a0172036c7af0006004c05c80a1066a00bc3d388e90f7e072408c87c7028204e43e94047802602e45318047090900e60798038808f0a8449083e1008e057c533406980060a840058921058a218202fc003072206b202ec08b00b900ee009802d12420b740868af0805f02e4009816f1242019c1cc812d16a200da009c0130f81009e07e800b05420c1401d40138006017c00980fd0172028416e83350f4e00bc3d7826500d21afc4b1827d0446009a034c00301421e9c0a881af0f7e02e4365869d00b6246403a8343160a1f4a017c0fd05420c1406f8295101e1dc4017405f8026000c05c80a105ba06bc19a87a70f7e15741a1822300bb05143e94027823e0462009c7c100060d141b187b700ba112405c833500260a8402f830500d21efc036812b0ef608a4434879707621a8c1bd8017004e060451089fe80db01b40c6831a80db0cd405c8119028a04e45108831001101ae00183050c1a0e34271405f800611242f7897d08ca1d843c5879505a620bc39c89cf0f7e0a6c0fd83b10b8a2ae424940138006017419a844906ca1ebc0a8826500be01a43df800304ca0544224846b00261b2c3a6873300b625ec06383ff0802053c27685d30c321e5c36389f5051e19ba034c335017205bc14d81fb09ce0ccc2df830714c61902009c003089211ac365869d0e66016c4bd89e5018e004c11086730caa2d84314401380060544009894f0309016605c805880bf000c4be84650d821e2c08f8079052e1efa02ec0c30f4d01660b7824080a7250c13588ce808f14bc5f28303060a298c243404186f2046201bc0dd072500be12180ad010602c2016c921029a2b4a00fc2a504b60d1c204881305521802009c149024605fa006c0c905d202fc4a44003801a004c04282090026007c016800d02222484023835f010a07240be87bf0f6a001c3db802f00061ecc018c3bb083208a4095887301de1b9437386e91076015434f87110e72111c00c895d1802125429c80cc805f003400981110f6a007c0168921008e0d7c04281c902fa1efc1dd87b7083209cc4cc8465054200bc3d885fb006210f400087eb109a02ec08c857d05a6161c0434031801a2484009808503921882017c00d00260444490804706be0be40eb802e80270034029800d1242017c0098031039200dc020835f00fe01263f5862080830034009803103922484139805d12e100de00681c9005a24841398293023a0a1c137818b0612077c13c859f00e614c2018c01300be0034490827307c601c41af803100d62d4403e800c8063004c00683e3031611441aa87510f62017c139807106be01a43df87af005a010412e87b3028e0b542aa82808027017c3da800d00d21efc1dd802d0f5e24844cc8031039200dc3d3822900261edc02c8a4f0b7a16042a580490f620b14313843d14862e3c39e404988ca17ec17588270176052422087d8802700b400683e100261ec403686bd12c500de00689990392017c03487bf04ca1ed40168293050e09bc18481df009214843db803708ca10643d885fb05d62c0c05d87a50f46111c36d8739164e0ac2018c00d00be01a43df89990f6a0eec3d7802d1242107422880890f6e119401887a70452016452785bd0b0214cc2a58627058a1ec441381490fb10166114812b08321dac3bb87750d9220bc351873912ee061c48c403180be0d7c1c88999001a01a412e803100b1022600684511269021e29885650a01011e13983e112e207b45104003801a021400f802d12420a84001829f090a034c0238260810b24841f1845105b2062c13a8355001101fe1398177102101f60b888e880d709cc035407384e60a4c13681ce80e30f84228847f0226206c03886de8067080c1f886950066025a038c413010a029a037c0e1041101ae27e8117010d017e088800c8083003408a802d124209cc061829303420d7c13484fd008213e41e982110f72167c183804d0726120431f405d805a003449082730c422d4431184590726167c1e6871b0a61014e2ef8208809325cc41c8724806f09cc14981a1058a24841368627025a114400481df103a09e4051401387c207b4009402d801a09cc198832d005a28840b5818a805b00341398331065a0b8c197802d054e012403480370aee1ebc3df87a70f661ec416a823301de10bc5294049805a266201bc037001900b6046800c802709cc0e8400d84e6) (q (ReplayFast.packedGroup 6 0x1ebc00987b506c2007c3df87a702a215ac00787b712c61d141ac86bd044e086436487fb00b613b425a8326801f033c07e82d701c20b9414883930b2a1904260868d0409002e3e38002800b00340078007000a002c008892108aa082410283e302bd004601787c08017000c009800b0b5a147415080df0026177c1808223068200840348008800b000c00782a10016003407e80130f7e078421c8011059e0be43de87c31306092c12f817301060014445401185421fd407e83f50f7a024c4b5400f800600343d7800f00321f1c00680130f6a03f43d7800f003200443e085ad0f4e00b407e801308aa20741eb84aa8023000c2c185ef00760efc1da80030bde2c2c3c5882f13660bc417985830c5a1e44132801108a611341c9852113b6108c35a84b50c91006600185830f5e004c3da808d0f8217bc00d815108d61cdc3a6879d05e625fc316835912de006200dc26500061e9c19e824d021202343e085ef0b06006c3d882eb0d761e943ce86d30db61ffc2688a89117601dc5d781a70a66080c10281e502020774085803f02aa2abc4e1401b80060cf412680fd071a1dcc169886f136600ac4e187a500ca066a007c003001a1ebc07e87bf0036003c3d381510e8a258c50d82270d7a005c364877d0251006e00187bf03c21f043d7826501fa004c3da801b019e0fd43d380390f620954098838d05a60bec17e83d112f6252c36585ab0d7e06f413e811f03c500e600185ef04ca1c1417586cb0d7e1b5c5d987ef09a20abc394812303ee027404f843b14620d64238402f8aba000a013c02701fa01ba011c24d1169007e07e80cb054a1efc45c825b060e0f441a785cf097e169200dc00307ea033c065821700160a9419e8201068e0f4440b819c80332a545448baf0f1d004600185830bde152401d88bb07621e2c253882f13a1003e0f080cb003d00360098011001e16b43da83bb00462484046804b0f6200340bc8229005e1edc20c80190f5e0c14150829f10ca00e422e84850afa2d4403985330035006600183590256099c0a8837300be24643f080190d360484193402f80060034011808d001e004c1b08003144a20dc3d7807502a200ba00dc76b0b6d003600181090f4e008c008892100261ed41b0800d083228ec3db81ed00a2020441b803d06760c24004808f0089003600180230022003c2d6804b0f62099c04680130f6a01243db8359018a0034398873d0e6a1c5c36386fb12a609f45a0811f067e0b8447481f1072a0e4a006c0030532099c49083bb00361b443ba86c5001a29bc13e81270c9a1954151888913c9006e0018359018a0eec37f871314fa2d044a982e1088e1f344f280e70036198c333866d141208740d4858514de05540ff8776809304243d3892100a200f419d863d00f630940e485a1009100f644f87a68047003c00880030f82004c3da83bb06c2112401e87af05322ce400582a10eb6008c03587b0807b1f0422480130f6a0eec18f805700a61dec2a4803d0f161e5443c81270d921ce410e822f0c9219bc07380c90925015e00187c10776054423586cb0d3a1db402d897b0fce2a3406382f50046106402b40538006112400987b506c2018c3d889430c521e2c3fd82bf02a6068c029835900ea20dc3db40638f4e093419e810905fe18341c68337110a30940f381b504f2078c15b80090446009421a831080bf000c17385851461015e001815112de250a025c921058a2e74352805f039101164c3819a801f00443df804b0022003c3df8067173a1ec404680130f6a1ebc02b87a70006099c4b186bd024201e2007c0030022004c18f87b50f7e012c3d7806304ca1e9c0a8800f0256258c50d87450d7a006410c86c900b623dc06382f50caa19e4326400f800600443df804b00c61e9c00987b50f5e0544132831f001e1af436186c90cba23dc169806d0f6223f4022812300f3192433d807880db000c1fa860d071a22140ad400f80061efc1fa80cf00221f0402580630f4e004c3da87af04ca0d845d9827d023e048c4fa806d0cf61ec403c800f00fb1064014c7b7147624d441083f3085200a203cc0030d92259c03c400f800617d43ae87290892099437b87310f16186c007807d003228244bd86cb0dae0ab415781f7013a02bc518835906d211cc247407d8006195c379815102ce1f640b186a10a460dc44128359059a1d5203cc00302a21b2438b87fb10021e041ac845d0d6213ba038c33303be041a025c003060a0a84005804a80db0bfc1c687d70671018e0018013054a032c12d80630a6e167461240638006004c15280cb04b60cec29b8595093d015e152806c8023000c038801104fe004c1b08a250f6a0a643db8b39165a0d6423287bf00ae06e416282c90fd61ec409582671006018c2be85470db601cc37b893100f2099c192864905de19ba03cc003029612d4055407380061c5c3fd8bb90bb22952031c00312420e6403382a10016004c1b389050b96231c03140718022000c0098361144a1f043da87b70bde2ce41ac8465136e162c2c484491252105c38c80ed01ce0c8a034c0eb02720492008c00300d20044009836100e21ed43d787a7165a1f1c3db8a3b01f20c5a038c00300d2004400987b50f5e1e9c02b8265058a0b243d8812b05d61c1436586cf0dae19744758019064900460018013054a01b43da8b2d0021) (ReplayFast.packedGroup 5 0x86104802d07c6008200ac013080e005408d815e8043004c22a81e1041201bc23b80fb057900760cc801302d20c742608b1f0b8212aa00cc005054e006200dc0030026177c124881b0406228428e831d0011006640d89350065005e00985df01a201c2009c00500061ecc00d8021003221cc09586e50d3e1c043d7801306ca00c41b08b368027001400187b30036008400c88730dca1a7c48c814b0c9219940778055002e16b400987c10f6a007405c83450492013c1b1845907b1006600180050f6603bc00d8021045a1e9c05087b517760eec37286e70dd21bec38887390b762574030857f0a9610f422087070de22ff420c801880430014001801b00261f043d9805d01de1ed4010887304661b9c37487110e7230044ae80610afe0e7422083208043001400987c10f661e9c14c802300421ec2011c33d06621d5c5e887eb08b207340f48893049e00fa010c00304ca03bc16a8ba7127a1b8c0a986bf003f0afc13e401b800a004c3e0892113321efc27281b900ce1fac06e85950a62006c58682b50c79006e00280130f8226643df81b90fd6019c49080dd0b2a14c414d837709ca23ec0ed81d9023200040214013800a1ecc0098457000a000c3d980130c261e9c14c80a106c21ed4014841900060d6414187191566006c3c587970ff61bac36380f10fda19bc0d1864880370eec5448aa915161c1c55186f10dca1bec161401980060eec0234013800a184c00980190f661efc00d875304ca1ebc00f800306c22ce43da401b800601641b0807d0f69006600987bf0032006c00fc1f303320c6a00dc005000626643d9875304ce1ec413287af061e177413183610f6a28943db83591222051c14e85c300ea102a00cc00500061ecc3df861300b20d843da80ef005212441ac845f08ce00643cb86eb10ae087c5dd4019889203bc5a586190be206ac59086fd1429004e00180050c26004c3d380a106c21ed420c87b7147624d41f9813d006a116a009c7bf0032004c07787a70532032c132822b0fb61b3413e811f024e0b1c068865700e210740ac820d020a032410d40138006006400987bf019e03bc3d380070532032c1288207067a13dc034813d025e034409287b100120a4403885e90e4e02941a48075083e0b4c16081b5101a0134015819e803300143d94013800a2662008c21507e5003e097885b065900362ca86090c75002e08781c6800b00340028027000a00340018011001e1ebc07e800b0f4e0424123809a8023000c009800f0b5a1ebc13280fd01c2088c008817902a214740ea81df0416047c13e86bd0d861b2432e805b0dba060a008c0fd0f4e0424011400f8006))) (q (ReplayFast.packedGroup 4 0x16b42ef83090012003c1028b1b087a07ac2638025107a0b4429680e31101003e00180050bd6179c4cc801301420d842b5815d163e003c0088a23031e1e0c14280db16b5004600985df03be131c1fb400f8bce004c2ef812503d604640ef8a230322064c53b4009800a2664009840703da0b441c980090e3e071418980a8801b001400182650f661f0400589990026003c1f2830d05be05ec1b087b50fb61d3c006856b04fa040c3db400f8006004c2ef8223001e002c2d6800902020d0c034851d02f2003600282650f661f0416f87db003d002e00280030026177c3d989990f7e06bc1b087b50ad61edc1ac80170f4e006411289110e8a051c3d7800b001a0f9413a80108017001400c80130bbe1efc1998999002a03742ca86090e5e14c418a800a802b004c2ef839303be23b2006c333001a07b40f58202801b0014199899900262884004837d042608ec00a81df03820fb40068b1f08fa072a00cc0050026177c3df83331332003c00c8a21003a0f94008c4070522004200ec00513322884004837d03ba08e41c982910002007200cc0050026177c3df8333001e005c0d78999054e00642298291072603742ca85310d1a13040db890300122c7c3d64017800a004c2ef87bf06662664065801703aa0c240ef881b0b2a1d2c07a8195032d) (q (ReplayFast.packedGroup 2 0x15240d9846b0dc61db44f5832b188e16d40fe80c08003001400381791332004c2ef82230036114c1488393006e00040204003800a000c3d987c100161ebc006822d0a920a0c004881b087a0b7c41e87db0515002600180051332004c3d987c100161ebc00686850f4e02841b0856b11ea1ec43068549045a) (ReplayFast.packedGroup 1 0x1000a26640098020800300143e087b31332002c2d6800304fe001c11980010256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472809 : (runProg 6 (evenMask 217) (s2472809,get4 s2472809 0) p2472809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h108 h122 h123 h124 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u76 := (R (R (R Z3957 u12 12) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u106 := (R (R (R Z4137 u42 42) u60 60) u124 124)
  have good : Claims4 f s2472809 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R u71 Z1158 71),Z2179,(R u121 Z3132 121)⟩,⟨(R u76 Z523 76),(R (R Z1363 u28 28) u59 59),Z2424,Z3443⟩,⟨Z811,Z1584,(R Z2646 u123 123),Z3660⟩,⟨(R Z993 u52 52),(R Z1869 u108 108),Z2808,Z3840⟩⟩,⟨⟨(R u76 Z178 76),Z1189,(R u37 Z2285 37),(R (R Z3205 u122 122) u128 128)⟩,⟨(R (R Z625 u5 5) u9 9),(R u76 Z1426 76),(R (R Z2482 u108 108) u128 128),Z3512⟩,⟨Z865,(R (R Z1627 u28 28) u30 30),Z2700,Z3724⟩,⟨Z1020,(R u101 Z1932 101),Z2847,Z3884⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1209,(R u14 Z2333 14),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u7 Z713 7),Z1499,(R u121 Z2532 121),Z3566⟩,⟨Z909,Z1724,Z2764,Z3776⟩,⟨Z1062,Z2031,Z2891,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),Z1231,Z2385,Z3339⟩,⟨Z754,Z1560,(R Z2593 u122 122),Z3614⟩,⟨Z947,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2786,Z3820⟩,⟨Z1123,(R u121 (R u106 Z2093 106) 121),(R u121 Z2939 121),Z1123⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1167 71),(R Z2193 u59 59),(R u121 Z3142 121)⟩,⟨Z535,(R Z1367 u59 59),(R Z2434 u103 103),Z3477⟩,⟨(R u1 Z827 1),Z1589,Z2679,Z3666⟩,⟨Z999,(R u37 Z1885 37),Z2817,Z3868⟩⟩,⟨⟨Z183,Z1195,(R u101 Z2304 101),(R (R Z3210 u122 122) u128 128)⟩,⟨(R (R Z647 u69 69) u78 78),Z1447,(R (R Z2486 u108 108) u128 128),Z3525⟩,⟨(R u26 Z873 26),(R (R Z1631 u28 28) u64 64),Z2722,Z3753⟩,⟨Z1025,(R u101 Z1937 101),(R Z2857 u103 103),Z4013⟩⟩,⟨⟨(R u71 Z321 71),Z1215,(R u14 Z2345 14),Z3319⟩,⟨(R u7 Z723 7),Z1541,(R (R Z2563 u52 52) u58 58),Z3572⟩,⟨Z919,(R u106 Z1752 106),Z2768,Z3783⟩,⟨(R Z1072 u69 69),Z2053,(R Z2907 u128 128),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z370 71),(R u57 (R u26 Z1244 26) 57),Z2392,Z3357⟩,⟨Z768,Z1565,(R (R Z2615 u52 52) u59 59),Z3618⟩,⟨Z954,Z1825,Z2792,Z3825⟩,⟨Z1127,(R u121 Z2106 121),(R u121 Z2943 121),Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1174 71),(R (R Z2217 u108 108) u123 123),(R u121 Z3150 121)⟩,⟨(R u76 (R Z593 u74 74) 76),Z1384,(R Z2458 u64 64),Z3488⟩,⟨(R u65 Z845 65),Z1594,Z2686,Z3675⟩,⟨Z1005,(R u101 Z1901 101),(R Z2832 u39 39),Z3876⟩⟩,⟨⟨(R u76 Z187 76),Z1199,(R u101 Z2313 101),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u14 Z654 14),(R Z1471 u30 30),(R u57 Z2497 57),Z3531⟩,⟨(R u26 Z882 26),Z1635,Z2748,Z3758⟩,⟨(R Z1049 u5 5),Z2011,Z2869,(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z337 7),Z1221,(R u106 Z2361 106),Z3323⟩,⟨(R u71 Z739 71),(R (R Z1552 u78 78) u90 90),Z2568,Z3578⟩,⟨Z926,(R u106 Z1756 106),Z2772,Z3789⟩,⟨(R Z1097 u30 30),Z2057,(R Z2911 u128 128),(R Z1097 u30 30)⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z1274 121),(R Z2404 u39 39),Z3385⟩,⟨Z778,Z1571,(R Z2620 u59 59),Z3635⟩,⟨(R Z964 u67 67),(R Z1842 u52 52),Z2796,Z3829⟩,⟨(R u7 Z1139 7),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u57 Z3110 57),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨Z160,Z1183,Z2228,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R (R u76 Z597 76) u108 108),(R Z1391 u123 123),Z2463,Z3506⟩,⟨(R u65 Z853 65),Z1600,(R Z2695 u124 124),Z3718⟩,⟨Z1015,(R u37 Z1908 37),Z2837,Z3880⟩⟩,⟨⟨(R u14 Z267 14),Z1203,(R u101 Z2322 101),Z3257⟩,⟨(R u14 (R u10 Z665 10) 14),Z1495,(R u121 Z2519 121),Z3546⟩,⟨Z897,(R Z1656 u128 128),Z2757,Z3762⟩,⟨Z1054,Z2026,(R Z2883 u64 64),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨Z360,Z1225,(R u106 Z2372 106),Z3328⟩,⟨(R u71 Z746 71),Z1556,(R Z2588 u122 122),Z3593⟩,⟨(R Z940 u3 3),Z1773,Z2780,Z3809⟩,⟨Z1104,(R Z2061 u103 103),(R u57 Z2926 57),Z1104⟩⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),(R u121 Z1280 121),Z2412,Z3397⟩,⟨(R u76 Z801 76),Z1580,(R Z2641 u123 123),Z3653⟩,⟨Z970,(R Z1865 u108 108),Z2802,Z3833⟩,⟨(R u7 Z1146 7),Z2170,(R u57 Z3117 57),(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1161 71),Z2183,(R u121 Z3136 121)⟩,⟨(R u76 Z525 76),(R (R Z1364 u28 28) u59 59),Z2427,Z3456⟩,⟨(R u1 Z814 1),Z1585,Z2674,Z3661⟩,⟨(R (R Z994 u28 28) u52 52),(R Z1870 u108 108),Z2811,Z3854⟩⟩,⟨⟨Z179,Z1191,(R u37 Z2287 37),(R (R Z3206 u122 122) u128 128)⟩,⟨Z637,(R u76 Z1428 76),(R Z2483 u108 108),Z3515⟩,⟨(R u26 Z866 26),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2703 37),Z3732⟩,⟨Z1021,(R u101 Z1933 101),Z2850,Z3885⟩⟩,⟨⟨(R u7 Z314 7),Z1210,(R u14 Z2339 14),(R Z3263 u123 123)⟩,⟨(R u7 Z714 7),Z1528,Z2541,Z3568⟩,⟨(R Z911 u90 90),(R (R (R Z1734 u2 2) u33 33) u42 42),Z2765,Z3778⟩,⟨Z1064,Z2049,Z2892,(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),Z1235,Z2386,Z3351⟩,⟨Z758,Z1562,Z2594,Z3615⟩,⟨Z948,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2788,Z3821⟩,⟨Z1124,(R u121 (R u106 Z2096 106) 121),(R u121 Z2940 121),Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1169 71),(R Z2194 u59 59),(R u121 Z3143 121)⟩,⟨Z538,Z1375,Z2435,Z3479⟩,⟨Z833,Z1590,Z2680,Z3668⟩,⟨Z1000,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2824,Z3873⟩⟩,⟨⟨(R u76 Z184 76),Z1196,(R u101 Z2307 101),Z3211⟩,⟨(R (R Z649 u69 69) u78 78),(R Z1468 u30 30),(R (R Z2487 u108 108) u128 128),Z3527⟩,⟨(R u26 Z875 26),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2729 101),Z3754⟩,⟨Z1028,(R u101 Z1938 101),(R Z2858 u103 103),(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),Z1217,(R u14 Z2349 14),Z3320⟩,⟨(R u7 Z725 7),(R (R Z1547 u78 78) u90 90),(R (R Z2565 u52 52) u58 58),Z3574⟩,⟨Z921,(R u106 Z1753 106),Z2769,Z3784⟩,⟨(R Z1073 u69 69),Z2054,Z2908,(R Z1073 u69 69)⟩⟩,⟨⟨Z386,(R u57 Z1248 57),Z2394,Z3380⟩,⟨(R u14 Z772 14),Z1566,(R (R Z2616 u52 52) u59 59),Z3619⟩,⟨Z956,Z1833,Z2793,Z3826⟩,⟨Z1128,(R u121 Z2109 121),(R u121 Z2944 121),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1175 71),(R (R Z2219 u108 108) u123 123),Z3158⟩,⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z1388,(R Z2459 u64 64),Z3500⟩,⟨(R u65 Z847 65),Z1595,Z2689,Z3699⟩,⟨Z1006,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2833,Z3877⟩⟩,⟨⟨(R Z190 u67 67),Z1200,(R u101 Z2316 101),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u14 Z656 14),(R Z1472 u30 30),(R u57 Z2499 57),Z3534⟩,⟨(R Z887 u2 2),Z1653,Z2753,Z3759⟩,⟨Z1050,Z2022,(R (R Z2880 u52 52) u64 64),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),Z1222,(R u106 Z2366 106),Z3324⟩,⟨(R u71 Z740 71),Z1553,Z2579,Z3579⟩,⟨Z932,(R u106 Z1758 106),Z2773,Z3791⟩,⟨(R Z1098 u30 30),(R Z2058 u103 103),(R u57 Z2923 57),(R Z1098 u30 30)⟩⟩,⟨⟨(R Z436 u74 74),(R u121 Z1276 121),(R Z2408 u39 39),Z3386⟩,⟨(R u76 Z790 76),Z1572,Z2627,Z3641⟩,⟨(R Z966 u67 67),(R Z1843 u52 52),Z2797,Z3830⟩,⟨(R u7 Z1141 7),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u57 Z3111 57),(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z1184,(R (R (R Z2247 u12 12) u42 42) u60 60),(R (R Z3183 u30 30) u58 58)⟩,⟨(R (R u76 (R Z598 u74 74) 76) u108 108),(R Z1392 u123 123),Z2465,Z3508⟩,⟨(R u65 Z854 65),Z1603,(R Z2697 u124 124),Z3719⟩,⟨Z1017,(R u37 Z1911 37),Z2839,Z3881⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1204,Z2325,(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R u14 Z676 14) u30 30),Z1496,(R u121 Z2523 121),Z3550⟩,⟨Z902,(R Z1657 u128 128),Z2758,Z3763⟩,⟨Z1056,Z2028,(R (R Z2884 u52 52) u64 64),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),Z1226,(R Z2379 u78 78),Z3333⟩,⟨(R u71 Z748 71),Z1557,(R Z2589 u122 122),Z3596⟩,⟨(R Z943 u3 3),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2781,Z3810⟩,⟨Z1107,Z2064,(R u57 Z2927 57),Z1107⟩⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),(R Z1282 u90 90),Z2414,Z3424⟩,⟨(R u76 Z802 76),Z1581,(R Z2642 u123 123),Z3654⟩,⟨Z971,(R Z1866 u108 108),Z2803,Z3835⟩,⟨(R u7 Z1148 7),Z2172,(R u57 Z3118 57),(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1163 71),Z2188,(R u121 Z3137 121)⟩,⟨(R u76 Z526 76),(R (R Z1365 u28 28) u59 59),(R Z2430 u103 103),Z3458⟩,⟨(R u1 Z821 1),Z1586,Z2676,Z3663⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 Z1875 37),Z2813,Z3861⟩⟩,⟨⟨(R u76 Z181 76),Z1193,(R u37 Z2291 37),(R (R Z3207 u122 122) u128 128)⟩,⟨Z644,(R u76 Z1437 76),(R (R Z2484 u108 108) u128 128),Z3521⟩,⟨Z868,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2710 37),Z3733⟩,⟨Z1022,(R u101 Z1934 101),(R Z2855 u103 103),Z3886⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1212,Z2343,Z3317⟩,⟨(R u7 Z719 7),Z1530,Z2548,Z3569⟩,⟨(R Z915 u90 90),(R (R (R Z1737 u2 2) u33 33) u42 42),Z2766,Z3780⟩,⟨Z1067,Z2051,Z2901,Z1067⟩⟩,⟨⟨(R u71 Z368 71),(R u57 (R u26 Z1239 26) 57),Z2388,Z3352⟩,⟨(R u14 Z761 14),Z1563,Z2607,Z3616⟩,⟨Z950,Z1818,Z2790,Z3823⟩,⟨Z1125,(R u121 (R u106 Z2100 106) 121),(R u121 Z2941 121),Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1171 71),(R Z2195 u59 59),(R u121 Z3144 121)⟩,⟨(R Z545 u67 67),Z1379,(R Z2456 u64 64),Z3483⟩,⟨(R u65 Z840 65),Z1591,Z2683,Z3670⟩,⟨Z1002,(R u101 Z1891 101),(R Z2829 u39 39),Z3874⟩⟩,⟨⟨(R u76 Z185 76),Z1197,(R u101 Z2310 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R (R Z650 u69 69) u78 78),(R Z1469 u30 30),(R u57 Z2490 57),Z3528⟩,⟨Z877,Z1633,(R u101 Z2736 101),Z3756⟩,⟨Z1032,(R u101 Z1939 101),Z2859,Z4034⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1219,(R u106 Z2356 106),Z3321⟩,⟨Z728,(R (R Z1549 u78 78) u90 90),(R Z2566 u58 58),Z3575⟩,⟨Z922,Z1754,Z2770,Z3786⟩,⟨(R Z1075 u69 69),Z2055,(R Z2909 u128 128),(R Z1075 u69 69)⟩⟩,⟨⟨(R u65 Z424 65),(R u57 Z1250 57),Z2395,Z3382⟩,⟨(R u14 Z773 14),Z1568,(R (R Z2618 u52 52) u59 59),Z3620⟩,⟨Z958,(R Z1839 u52 52),Z2794,Z3827⟩,⟨(R u7 Z1135 7),(R u106 Z2148 106),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1177,(R (R Z2220 u108 108) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R u76 (R Z595 u74 74) 76) u108 108),(R Z1389 u123 123),(R Z2460 u64 64),Z3501⟩,⟨(R u65 Z849 65),Z1597,Z2692,Z3703⟩,⟨Z1007,Z1905,Z2834,Z3878⟩⟩,⟨⟨(R u14 Z261 14),Z1201,(R u101 Z2317 101),(R Z3237 u59 59)⟩,⟨(R u14 (R u10 Z657 10) 14),Z1475,(R u57 Z2503 57),Z3543⟩,⟨Z891,(R Z1654 u128 128),Z2754,Z3760⟩,⟨Z1051,Z2023,(R (R Z2881 u52 52) u64 64),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z342 7),Z1223,(R u106 Z2367 106),Z3325⟩,⟨(R u71 Z742 71),Z1554,Z2583,Z3589⟩,⟨Z935,(R Z1761 u97 97),Z2776,Z3792⟩,⟨(R Z1101 u30 30),(R Z2059 u103 103),(R u57 Z2924 57),(R Z1101 u30 30)⟩⟩,⟨⟨Z493,(R u121 Z1277 121),Z2409,Z3388⟩,⟨(R u76 Z791 76),Z1577,Z2630,Z3644⟩,⟨(R Z967 u67 67),(R Z1844 u52 52),Z2798,Z3831⟩,⟨(R u7 Z1143 7),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u57 Z3112 57),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z1186,Z2276,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u14 Z602 14),(R Z1393 u123 123),Z2470,Z3509⟩,⟨Z859,Z1605,(R Z2698 u124 124),Z3721⟩,⟨Z1018,(R u37 Z1913 37),Z2841,Z3882⟩⟩,⟨⟨Z285,Z1205,Z2329,(R (R Z3259 u123 123) u128 128)⟩,⟨Z705,Z1497,(R u121 Z2525 121),Z3563⟩,⟨Z903,(R Z1658 u128 128),Z2760,Z3764⟩,⟨Z1058,Z2029,(R (R Z2885 u52 52) u64 64),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z363 71),Z1227,Z2382,Z3335⟩,⟨(R u71 Z749 71),Z1558,(R Z2591 u122 122),Z3610⟩,⟨Z944,Z1799,Z2783,Z3813⟩,⟨Z1111,(R u57 Z2076 57),(R u57 Z2928 57),Z1111⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2418,Z3425⟩,⟨(R u76 Z803 76),Z1582,(R Z2644 u123 123),Z3656⟩,⟨Z973,Z1867,Z2806,Z3837⟩,⟨(R u7 Z1149 7),Z2175,(R u57 Z3123 57),(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1165 71),(R Z2191 u59 59),(R u121 Z3138 121)⟩,⟨(R u76 Z529 76),(R (R Z1366 u28 28) u59 59),(R Z2432 u103 103),Z3467⟩,⟨(R u1 Z823 1),Z1588,Z2677,Z3665⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 Z1876 37),Z2815,Z3866⟩⟩,⟨⟨(R u76 Z182 76),Z1194,Z2299,(R Z3209 u122 122)⟩,⟨(R (R Z646 u69 69) u78 78),(R (R Z1442 u90 90) u124 124),(R Z2485 u128 128),Z3524⟩,⟨(R u26 Z869 26),(R (R Z1630 u30 30) u64 64),(R u37 Z2716 37),Z3739⟩,⟨Z1023,(R u101 Z1936 101),(R Z2856 u103 103),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z320 71),Z1213,(R u14 Z2344 14),Z3318⟩,⟨(R u7 Z722 7),Z1535,(R (R Z2562 u52 52) u58 58),Z3570⟩,⟨Z917,(R u106 Z1749 106),Z2767,Z3782⟩,⟨(R Z1070 u69 69),Z2052,(R Z2906 u128 128),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z369 71),(R u57 (R u26 Z1242 26) 57),Z2389,Z3353⟩,⟨(R u14 Z762 14),Z1564,Z2610,Z3617⟩,⟨Z952,Z1819,Z2791,Z3824⟩,⟨Z1126,(R u121 Z2102 121),(R u121 Z2942 121),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1172 71),(R Z2196 u59 59),(R u121 Z3149 121)⟩,⟨(R u76 Z577 76),Z1381,Z2457,Z3486⟩,⟨(R u65 Z843 65),Z1592,Z2685,Z3674⟩,⟨Z1004,(R u101 Z1892 101),(R Z2830 u39 39),Z3875⟩⟩,⟨⟨Z186,Z1198,(R u101 Z2311 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u14 (R u10 Z653 10) 14),(R Z1470 u30 30),(R u57 Z2493 57),Z3530⟩,⟨(R u26 Z879 26),Z1634,(R u101 Z2742 101),Z3757⟩,⟨(R Z1046 u5 5),(R u101 Z1940 101),Z2862,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z334,Z1220,Z2358,Z3322⟩,⟨(R u71 Z736 71),(R (R Z1551 u78 78) u90 90),(R (R Z2567 u52 52) u58 58),Z3577⟩,⟨Z924,(R u106 Z1755 106),Z2771,Z3787⟩,⟨Z1076,Z2056,(R Z2910 u128 128),Z1076⟩⟩,⟨⟨(R u65 Z427 65),(R u57 Z1253 57),Z2401,Z3384⟩,⟨(R u14 Z774 14),Z1569,(R (R Z2619 u52 52) u59 59),Z3632⟩,⟨Z961,(R Z1841 u52 52),Z2795,Z3828⟩,⟨(R u7 Z1137 7),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3106 57),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨Z141,Z1182,(R (R Z2221 u108 108) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R (R u76 (R Z596 u74 74) 76) u108 108),(R Z1390 u123 123),(R Z2461 u64 64),Z3505⟩,⟨(R u65 Z851 65),Z1598,(R Z2694 u124 124),Z3716⟩,⟨Z1008,(R u37 Z1907 37),Z2836,Z3879⟩⟩,⟨⟨(R u14 Z262 14),Z1202,(R u101 Z2320 101),Z3252⟩,⟨(R u14 (R u10 Z659 10) 14),Z1494,(R u121 Z2516 121),Z3545⟩,⟨Z894,(R Z1655 u128 128),Z2755,Z3761⟩,⟨Z1053,Z2025,(R Z2882 u52 52),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),Z1224,Z2369,Z3327⟩,⟨(R u71 Z745 71),Z1555,Z2586,Z3591⟩,⟨(R Z938 u3 3),Z1765,Z2778,Z3805⟩,⟨(R Z1102 u30 30),(R Z2060 u103 103),(R u57 Z2925 57),(R Z1102 u30 30)⟩⟩,⟨⟨Z512,(R u121 Z1279 121),Z2411,Z3390⟩,⟨Z794,Z1579,Z2636,Z3652⟩,⟨(R Z969 u67 67),Z1848,Z2799,Z3832⟩,⟨(R u7 Z1145 7),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u57 Z3116 57),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u12 12),Z1187,(R u37 Z2278 37),Z3204⟩,⟨(R u14 Z609 14),Z1425,Z2476,Z3510⟩,⟨Z864,Z1606,(R Z2699 u124 124),Z3722⟩,⟨Z1019,Z1931,Z2843,Z3883⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1206,Z2332,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u7 Z710 7),Z1498,(R u121 Z2529 121),Z3564⟩,⟨Z906,Z1712,Z2762,Z3775⟩,⟨Z1060,Z2030,Z2888,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),Z1228,Z2383,Z3337⟩,⟨(R u71 Z751 71),Z1559,(R Z2592 u122 122),Z3613⟩,⟨Z945,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2784,Z3816⟩,⟨Z1120,(R (R (R Z2086 u9 9) u33 33) u42 42),(R (R (R u57 Z2929 57) u58 58) u59 59),Z1120⟩⟩,⟨⟨(R u76 Z522 76),Z1341,Z2420,Z3427⟩,⟨Z804,Z1583,(R Z2645 u123 123),Z3658⟩,⟨(R (R Z992 u28 28) u52 52),(R Z1868 u108 108),Z2807,Z3839⟩,⟨Z1151,Z2177,(R u57 Z3124 57),Z1151⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472809 ok2472809)
