import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2486836 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539297) (lf 155653) (lf 155653)) (lf 8265006124671624773776) (lf 14362935495) (lf 68726792478765)) (node (node (lf 2214731785) (lf 1409068) (lf 2214731785) (lf 2214731785)) (lf 1351139264859291660) (lf 14698602707) (lf 8389615723)) (node (lf 30238650343447) (lf 30239992635415) (lf 53332555817045) (lf 3514795)) (node (lf 103914654638235) (lf 34638576148527) (lf 15504023779) (lf 3408183))) (node (node (node (lf 1155205) (lf 3211631) (lf 1155205) (lf 1155205)) (lf 15369412771) (lf 8560262142083443769540) (lf 16980484269)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 990910679573217476) (lf 2072701)) (node (lf 819742003801809042) (lf 1107989974220062870) (lf 105180088500219139439820828) (lf 3162391)) (node (lf 4228128799) (lf 140200551866551) (lf 15638241477) (lf 3178821))) (node (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (lf 1324114368627269666) (lf 6241755205) (lf 1958121)) (node (node (lf 46732801122323) (lf 1884262) (lf 46732801122323) (lf 46732801122323)) (lf 1581233) (lf 9076798002144061571222) (lf 1720444884832075838)) (node (lf 119307280507017) (lf 106115557187765) (lf 53332690034775) (lf 3440925)) (node (lf 12819095703) (lf 12953575585) (lf 9076870068535266394310) (lf 3211601))) (node (node (node (lf 918820095555379332) (lf 109961363914776) (lf 918820095555379332) (lf 918820095555379332)) (lf 58827831877675) (lf 1513262256791060496) (lf 2023603)) (node (lf 117108525670547) (lf 12550856883) (lf 1008925627905540248) (lf 139654889996480)) (node (lf 120409073885339) (lf 139100905971869) (lf 1843297) (lf 3244331)) (node (lf 87045020344130017658339344) (lf 117111747322053) (lf 1908937) (lf 3473751)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 10699552943005631823907) (lf 44535120453701) (lf 68726792233005)) (node (node (lf 5436088337) (lf 117659824472116) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 51132995625029) (lf 8523833435)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 68725718605853) (lf 3211529)) (node (lf 121508719730843) (lf 69823216705567) (lf 15504007331) (lf 3391803))) (node (node (node (lf 1613957) (lf 3342703) (lf 1613957) (lf 1613957)) (lf 1482885) (lf 8560262142083443753096) (lf 9298226494919463764140)) (node (node (lf 3422740499) (lf 116561655005256) (lf 3422740499) (lf 3422740499)) (lf 35737416605713) (lf 990910679573102740) (lf 208915598884956)) (node (lf 13745439023113) (lf 67623924883483) (lf 121510733455517) (lf 3326231)) (node (lf 6375596059) (lf 140200551833759) (lf 61029942616135) (lf 3375433))) (node (node (node (lf 13490135177) (lf 3359103) (lf 13490135177) (lf 13490135177)) (lf 15503581351) (lf 14027432133) (lf 1712305)) (node (lf 29138736029701) (lf 3959857203) (lf 123709622509781) (lf 17114718431)) (node (lf 972861642219094152) (lf 103916399665325) (lf 69825498701855) (lf 3522847)) (node (lf 35736342749209) (lf 46734412161093) (lf 9076870068535266164902) (lf 3227987))) (node (node (node (lf 385041) (lf 126454038577176) (lf 385041) (lf 385041)) (lf 129205167038635) (lf 14027399313) (lf 1859795)) (node (lf 117108525703317) (lf 12550824083) (lf 6241869907) (lf 3227907)) (node (lf 981886983952629915) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3440941)) (node (lf 123705863954589) (lf 117111478853765) (lf 7315742763) (lf 3178845)))) (node (node (node (node (lf 872488965) (lf 3408231) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 44535120437257) (lf 15906726117)) (node (node (lf 10805715085) (lf 1490998) (lf 10805715085) (lf 10805715085)) (lf 4228243499) (lf 1531274456545771588) (lf 16980599019)) (node (lf 87421443301523) (lf 105015642841239) (lf 68725987057741) (lf 3211535)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 59930430971973) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 40133852209157) (lf 40133852209157)) (lf 15369412781) (lf 1925325) (lf 69826438291503)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 1540282755446358086) (lf 16980484317)) (node (lf 1261025489527685140) (lf 11585104749883086422042) (lf 123709890928797) (lf 3490073)) (node (lf 86441664369572614550798358) (lf 35738356162593) (lf 61029808136231) (lf 3490121))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (lf 1450151) (lf 13758931085) (lf 1007667)) (node (lf 46731190509573) (lf 3691405347) (lf 123709622509721) (lf 9408965512754617893054)) (node (lf 32437673631771) (lf 139100906021037) (lf 12913288357932669026334) (lf 3522851)) (node (lf 53328528777241) (lf 55530236715013) (lf 197919140249672) (lf 3391829))) (node (node (node (lf 1433745) (lf 1277980) (lf 1433745) (lf 1433745)) (lf 837765199746654370) (lf 6107603027) (lf 17114783975)) (node (lf 117108525670533) (lf 20669964338) (lf 104576584825608357357961242) (lf 3293443)) (node (lf 15944730714125) (lf 35738356244527) (lf 15101272225) (lf 3211569)) (node (lf 106113677893785) (lf 125908377182341) (lf 15906726059) (lf 3318163)))) (node (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 12101532526851584983048) (lf 139104127639725)) (node (node (lf 11879587985) (lf 1523770) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 1531274456545656852) (lf 17114816731)) (node (lf 118209782161559) (lf 855784546461073558) (lf 51132995575837) (lf 3326223)) (node (lf 8117414157133615890572) (lf 106115691372703) (lf 1603340847750594628) (lf 3473729))) (node (node (node (lf 1188989885655097348) (lf 3219847) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 30239724199971) (lf 5436448837) (lf 17114718443)) (node (node (lf 15944596496403) (lf 1753174) (lf 15944596496403) (lf 15944596496403)) (lf 1450157) (lf 12617996332616565440534) (lf 2089087)) (node (lf 84122774184073) (lf 9224227824150620029082) (lf 139103053717661) (lf 3244315)) (node (lf 14966595743) (lf 1441187619047604256) (lf 13208364209916567142438) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 94568200896536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1400875) (lf 53331750395977) (lf 1666398938913718322)) (node (lf 86321931657363) (lf 12282405043) (lf 119311307448473) (lf 2072801)) (node (lf 10404369013426501148690) (lf 106115557073053) (lf 140202699612375) (lf 3309863)) (node (lf 35736342700049) (lf 55531042021381) (lf 15638257865) (lf 3539285))) (node (node (node (lf 1140957193) (lf 109962706092076) (lf 1140957193) (lf 1140957193)) (lf 59926672416781) (lf 12470404365078758055954) (lf 16577781943)) (node (lf 7822230220957683957892) (lf 20669964308) (lf 14698569883) (lf 3416479)) (node (lf 10478164982626875817996) (lf 35738356211743) (lf 7181475939) (lf 3473717)) (node (lf 106113677861009) (lf 1630279) (lf 9224444023324234498218) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (lf 8265006124671624741008) (lf 15436677319) (lf 68726792429645)) (node (node (lf 3288473609) (lf 105565196386356) (lf 3288473609) (lf 3288473609)) (lf 1351139265060642828) (lf 14430134419) (lf 8389615707)) (node (lf 47830836387863) (lf 34638307581975) (lf 68725987057755) (lf 3547567)) (node (lf 121506840682651) (lf 34638576148511) (lf 15772459235) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (lf 1482925) (lf 8560226109437932765320) (lf 15906480301)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 990910679573217428) (lf 68727732019293)) (node (lf 963857191877664914) (lf 9076653868811560468630) (lf 123709890978005) (lf 3211543)) (node (lf 6375612447) (lf 140200551866543) (lf 15906676933) (lf 3227973))) (node (node (node (lf 10268844169) (lf 3473789) (lf 10268844169) (lf 10268844169)) (lf 12282290339) (lf 5167947789) (lf 1958097)) (node (node (lf 15944596496389) (lf 2064508) (lf 15944596496389) (lf 15944596496389)) (lf 1450129) (lf 9076770979996205891734) (lf 1720444884831944766)) (node (lf 720660063086346376) (lf 106115557187757) (lf 69825498701915) (lf 3473693)) (node (lf 14966841503) (lf 12953559201) (lf 9076870068535266394278) (lf 3244369))) (node (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 123709085556937) (lf 2056419)) (node (lf 117110136283283) (lf 12282388643) (lf 1008925627771322520) (lf 3187075)) (node (lf 102815008776339) (lf 139100905906333) (lf 53332690051105) (lf 3309867)) (node (lf 87046200935750735069642768) (lf 125907840344261) (lf 1925227) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 57729796874311) (lf 13429788191944845590604)) (node (node (lf 5436219409) (lf 123157382692916) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 51132995624981) (lf 8523833403)) (node (lf 10256632915856673923090) (lf 1396149973036613654) (lf 53332555767885) (lf 3178765)) (node (lf 121508719763613) (lf 69823216672815) (lf 15772442787) (lf 3440955))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 1876149) (lf 876635) (lf 1957999)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 1369129474381430828) (lf 1761367) (lf 1711436586065690716)) (node (lf 18143619768329) (lf 11585104751532957909034) (lf 139103053766813) (lf 3375385)) (node (lf 4228112407) (lf 9371810785588751483038) (lf 61029942616103) (lf 3408201))) (node (node (node (lf 900803498022609028) (lf 3383707) (lf 900803498022609028) (lf 900803498022609028)) (lf 15503646887) (lf 14832771277) (lf 1071986469257216176)) (node (lf 46730922074117) (lf 3557187619) (lf 119311441764553) (lf 17114718399)) (node (lf 972865490711134344) (lf 103916399665309) (lf 69825364451415) (lf 3178785)) (node (lf 53328528793625) (lf 55530505183301) (lf 9076870067985174806694) (lf 3277139))) (node (node (node (lf 385055) (lf 1245208) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 15101206673) (lf 1859763)) (node (lf 99516071190661) (lf 6863008549520194945170) (lf 6241869851) (lf 3252619)) (node (lf 981886983952621714) (lf 9298010295745849426076) (lf 1585320401457250336) (lf 3457325)) (node (lf 106113677910169) (lf 125907571875973) (lf 7449960547) (lf 3277149)))) (node (node (node (node (lf 1409359877) (lf 3424615) (lf 1409359877) (lf 1409359877)) (lf 12013854883) (lf 57729796874249) (lf 16980484331)) (node (node (lf 11879456909) (lf 117660227125306) (lf 11879456909) (lf 11879456909)) (lf 7449468971) (lf 1531274456545771540) (lf 16980599003)) (node (lf 100615582834835) (lf 105015642742935) (lf 53332555702301) (lf 3244303)) (node (lf 8117414157133615939732) (lf 106115691405487) (lf 13134568226422340206660) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 15369412741) (lf 1925339) (lf 1648378493627318318)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (lf 12953460911) (lf 1540282755446358038) (lf 16980353213)) (node (lf 1261025489527685128) (lf 94905178124557991190806554) (lf 123709890863261) (lf 3522841)) (node (lf 10805829787) (lf 1441187619047604256) (lf 13208364209916567371846) (lf 3162443))) (node (node (node (lf 24740957888517) (lf 3506559) (lf 24740957888517) (lf 24740957888517)) (lf 1368201) (lf 15906611405) (lf 811091)) (node (lf 46732801187861) (lf 3691405331) (lf 119311441666201) (lf 2089213)) (node (lf 32437539397651) (lf 139100906021021) (lf 12913288357382577635358) (lf 3211559)) (node (lf 35736342732817) (lf 55531042086981) (lf 15638257893) (lf 3424597))) (node (node (node (lf 1433759) (lf 98967589650476) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 5704933395) (lf 17114783959)) (node (lf 117110136348821) (lf 169328347856916) (lf 14967087323) (lf 3318163)) (node (lf 51129237069845) (lf 35738356244511) (lf 8302034753247350751392) (lf 3375413)) (node (lf 123705863938201) (lf 954875284611965060) (lf 16040943843) (lf 3342687)))) (node (node (node (node (lf 9592613174099549683717) (lf 3178857) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 1482915) (lf 119311039013061) (lf 16980484325)) (node (node (lf 14027071633) (lf 139650460008506) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 119311307530437) (lf 17114816699)) (node (lf 100615985488019) (lf 1107989974220161190) (lf 68725718556701) (lf 3457297)) (node (lf 1302559) (lf 140200686117047) (lf 1603340847951945796) (lf 3506497))) (node (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (lf 56628540137507) (lf 6241787981) (lf 17114718439)) (node (node (lf 29138736029715) (lf 125359358771296) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 119311441649815) (lf 69827243663455)) (node (lf 119307280507029) (lf 9224227824150619963546) (lf 139103053652125) (lf 3277083)) (node (lf 10671579287) (lf 1441187619047604256) (lf 13208364209366475784230) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 53331750395921) (lf 2056439)) (node (lf 99516071190675) (lf 12550840499) (lf 123709622395033) (lf 2072769)) (node (lf 87421711769747) (lf 139101174472861) (lf 1008928926708973726) (lf 3326247)) (node (lf 53328528744465) (lf 11953868503918762827780) (lf 15638241481) (lf 3359063))) (node (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (lf 1351106279510458380) (lf 14430150867) (lf 16577650871)) (node (lf 1237015) (lf 12685058197) (lf 16846119067) (lf 3424517)) (node (lf 10478164980977407000588) (lf 69823350956087) (lf 6778806307) (lf 3506485)) (node (lf 123705863905425) (lf 56630687899719) (lf 1941613) (lf 3473761))))) (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (lf 1335331) (lf 15436792007) (lf 68726792429613)) (node (node (lf 5435957257) (lf 109963242962996) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486540) (lf 14698569875) (lf 8389615675)) (node (lf 47832447000599) (lf 1396149973036711974) (lf 53332555816989) (lf 3383707)) (node (lf 103914386186381) (lf 69823216705591) (lf 15369789603) (lf 3506487))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (lf 1417349) (lf 8560262138234951729288) (lf 139104127590605)) (node (node (lf 5570207763) (lf 125357211287616) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 972894631594852500) (lf 1711436586065690716)) (node (lf 963870386419851410) (lf 1531963) (lf 123709890977949) (lf 3227927)) (node (lf 2080595991) (lf 140200551866527) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (lf 15503515811) (lf 7315628109) (lf 1941737)) (node (node (lf 29139004497941) (lf 2080894) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 9076798002144061472918) (lf 1720444884026638398)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 69825498701911) (lf 3490077)) (node (lf 1318945) (lf 869299194305052832) (lf 8781695141208057757862) (lf 3342673))) (node (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318601250) (lf 15101206733) (lf 2056403)) (node (lf 86321931657349) (lf 12282388627) (lf 1794139) (lf 3195139)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 1585320401457348688) (lf 3375405)) (node (lf 88521357631641) (lf 112713432342661) (lf 7449976939) (lf 3539287)))) (node (node (node (node (lf 10872832132) (lf 3539301) (lf 10872832132) (lf 10872832132)) (lf 1400995) (lf 44535120453641) (lf 13429720636300764741676)) (node (node (lf 82209907429036952849055752) (lf 125356405981236) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449485359) (lf 46734814781461) (lf 8255135803)) (node (lf 10256777031044749778962) (lf 11437260579116744491030) (lf 68725987057749) (lf 3195149)) (node (lf 121508719730829) (lf 69823216672799) (lf 1053968771944571042) (lf 3522875))) (node (node (node (lf 13745036271621) (lf 3359091) (lf 13745036271621) (lf 13745036271621)) (lf 1876101) (lf 181426532859980) (lf 69826438324327)) (node (node (lf 10403094675) (lf 125357748158536) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879504) (lf 52232641470487) (lf 208915598770268)) (node (lf 10330320810210796666888) (lf 11585104751532957909018) (lf 123709890928845) (lf 3408153)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 61029808365607) (lf 3424585))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (lf 127005875298467) (lf 14832738501) (lf 1007715)) (node (lf 46732801155093) (lf 3557187603) (lf 119311441764505) (lf 17114587327)) (node (lf 972865490711117960) (lf 139100906021045) (lf 69825364418591) (lf 3359011)) (node (lf 53330676293663) (lf 55531042054213) (lf 1908841) (lf 3342675))) (node (node (node (lf 148437157003280) (lf 94568469331996) (lf 148437157003280) (lf 148437157003280)) (lf 129205167055019) (lf 1728595) (lf 1728691)) (node (lf 117108257235077) (lf 1482805) (lf 6376087579) (lf 3260675)) (node (lf 1286173) (lf 1564735) (lf 1585320401323032608) (lf 3522861)) (node (lf 123705863954585) (lf 125908377247941) (lf 7449960491) (lf 3244383)))) (node (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 15235080355) (lf 12101532530700077023300) (lf 15906726061)) (node (node (lf 10805715081) (lf 123157785346106) (lf 10805715081) (lf 10805715081)) (lf 7449468967) (lf 1531270608053633044) (lf 16980598971)) (node (lf 118207768879251) (lf 135802505322663) (lf 68725987057693) (lf 3260687)) (node (lf 8117414157133615939724) (lf 106115691405471) (lf 1603340847951945826) (lf 3408193))) (node (node (node (lf 1188963496839159812) (lf 3449251) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1026919682631024772) (lf 15705260236) (lf 1648386740300103726)) (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450159) (lf 1540278906820018198) (lf 139104127525053)) (node (lf 1261025489527668744) (lf 7010609527555859234970) (lf 139103053717709) (lf 3162395)) (node (lf 10805829783) (lf 175926223028272) (lf 13208364209916567371814) (lf 3195211))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 42334217805837) (lf 42334217805837)) (lf 1908903) (lf 8707854109071898083468) (lf 811059)) (node (lf 46732801122309) (lf 3959840803) (lf 123709622493385) (lf 2089185)) (node (lf 50031738724379) (lf 106115557138589) (lf 123710025195735) (lf 3227943)) (node (lf 53328528777233) (lf 46734412128261) (lf 15638257865) (lf 3473749))) (node (node (node (lf 11678236816) (lf 102266124582956) (lf 11678236816) (lf 11678236816)) (lf 1417261) (lf 6107619411) (lf 17114783927)) (node (lf 117110136283269) (lf 169328347856916) (lf 16846151899) (lf 3326211)) (node (lf 10477894764999764770828) (lf 69823350956091) (lf 1859683) (lf 3391797)) (node (lf 106113677893777) (lf 1026932878649892996) (lf 16040943787) (lf 3375457)))) (node (node (node (node (lf 1122437) (lf 3178861) (lf 1122437) (lf 1122437)) (lf 1876131) (lf 128107668906181) (lf 15906676941)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 121510599237829) (lf 16846250171)) (node (lf 118209782145171) (lf 1107989974220161174) (lf 68725718491165) (lf 3490065)) (node (lf 2214846491) (lf 105015911309487) (lf 15906676963) (lf 3522881))) (node (node (node (lf 10268778629) (lf 3391869) (lf 10268778629) (lf 10268778629)) (lf 56628540203047) (lf 7315529805) (lf 16040911023)) (node (node (lf 46730922074131) (lf 1835104) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 88520954929289) (lf 9224218816401005428890) (lf 9298167940976811278492) (lf 3326235)) (node (lf 12819095707) (lf 175926222913568) (lf 127008828350631) (lf 3342667))) (node (node (node (lf 95118293049477) (lf 102264782405656) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 53331750363153) (lf 2023651)) (node (lf 117108257235091) (lf 12148170915) (lf 1008925627905638600) (lf 16980385985)) (node (lf 102815008792731) (lf 103915996946589) (lf 1144037465621479582) (lf 3162411)) (node (lf 53330676293657) (lf 11953940561512800755716) (lf 1908965) (lf 3408215))) (node (node (node (lf 3288473613) (lf 123156845821996) (lf 3288473613) (lf 3288473613)) (lf 1351139265060642858) (lf 14698586323) (lf 2056315)) (node (lf 30238247673875) (lf 103366241173652) (lf 9224371956933029675162) (lf 3449251)) (node (lf 10478164982626875768844) (lf 69823350956079) (lf 7181492323) (lf 3522869)) (node (lf 123708011454617) (lf 179226167279687) (lf 68726792478821) (lf 3490145))))) (node (node (node (node (node (lf 141839281831940) (lf 3424613) (lf 141839281831940) (lf 141839281831940)) (lf 2886000675) (lf 1646665) (lf 59930162339885)) (node (node (lf 3288604689) (lf 116560312827956) (lf 3288604689) (lf 3288604689)) (lf 3288719403) (lf 1744981) (lf 8523833451)) (node (lf 47832446984211) (lf 1396149973036711958) (lf 68725718605909) (lf 3178761)) (node (lf 121506572230797) (lf 69823216705583) (lf 15772475619) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (lf 1876141) (lf 8560262142083443769480) (lf 139104127590573)) (node (node (lf 1812127763) (lf 1572928) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 990909030104334484) (lf 208915598884972)) (node (lf 1253401) (lf 34638576050203) (lf 139103053766869) (lf 3277079)) (node (lf 4228112411) (lf 140200551833775) (lf 1892455) (lf 3260743))) (node (node (node (lf 13490069641) (lf 3539325) (lf 13490069641) (lf 13490069641)) (lf 12282355879) (lf 7315496973) (lf 1941713)) (node (lf 46731190542357) (lf 3691421747) (lf 9076798001593970114710) (lf 14093884496544365527102)) (node (lf 972865490711134356) (lf 139101174472891) (lf 53332690001951) (lf 3522845)) (node (lf 35736342749213) (lf 1613893) (lf 9076843046387410583718) (lf 3195219))) (node (node (node (lf 253969) (lf 125354526933016) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 15101206729) (lf 2056371)) (node (lf 99516339658901) (lf 12550824099) (lf 6376104027) (lf 3219847)) (node (lf 837756402579759250) (lf 9298023808194401697964) (lf 1585320401457348640) (lf 3391789)) (node (lf 106113677910173) (lf 125908377215173) (lf 7315742819) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 1859747) (lf 57729796874309) (lf 13429788191944845393964)) (node (node (lf 9731940489) (lf 1474612) (lf 9731940489) (lf 9731940489)) (lf 3154468903) (lf 51132995510293) (lf 17114833147)) (node (lf 10256777044239291965458) (lf 105015642841255) (lf 53332555767837) (lf 3162383)) (node (lf 6936696433977169445004) (lf 96114251522628260181950494) (lf 1876069) (lf 3277119))) (node (node (node (lf 40133315338245) (lf 3391859) (lf 40133315338245) (lf 40133315338245)) (lf 12148121733) (lf 1794253) (lf 69826438324271)) (node (node (lf 14161191059) (lf 1638472) (lf 14161191059) (lf 14161191059)) (lf 11879702701) (lf 47834326425623) (lf 139105067049149)) (node (lf 10330320810210796666888) (lf 11585104751532957843482) (lf 139103322218709) (lf 3424537)) (node (lf 6375858207) (lf 1581121) (lf 56631493189671) (lf 3457353))) (node (node (node (lf 24740152582149) (lf 3441023) (lf 24740152582149) (lf 24740152582149)) (lf 1035927981531652258) (lf 15906480325) (lf 1007699)) (node (lf 29139004465157) (lf 3959873587) (lf 123709622509769) (lf 140204578824383)) (node (lf 1269787) (lf 103916399599773) (lf 12913153249393756520478) (lf 3457315)) (node (lf 35736342732825) (lf 46734143692805) (lf 57731273498697) (lf 3375445))) (node (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (lf 129205167022243) (lf 5839167571) (lf 1126035161941164210)) (node (lf 117110136316053) (lf 169328347856916) (lf 6107586587) (lf 3285391)) (node (lf 18143888236565) (lf 35738356244535) (lf 15101304993) (lf 3178801)) (node (lf 88521223381137) (lf 117111747289221) (lf 15906726115) (lf 3277151)))) (node (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (lf 15235113123) (lf 12101424440460528091144) (lf 139104127639781)) (node (node (lf 14026940553) (lf 125356808634426) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 12544200348022960848916) (lf 17114816747)) (node (lf 100615985504407) (lf 135801968320663) (lf 68725718556749) (lf 3293455)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 1603338648727339076) (lf 3440961))) (node (node (node (lf 1188989885118226436) (lf 3187075) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1368103) (lf 1679437) (lf 16040943847)) (node (node (lf 1220629) (lf 1736788) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 1540282755446259734) (lf 1139548160517701820)) (node (lf 88520954929301) (lf 9224227824150620029098) (lf 121510330736797) (lf 3195163)) (node (lf 12819112095) (lf 175926223028256) (lf 13208337187768711561254) (lf 3244363))) (node (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127555161342088) (lf 1712209) (lf 679987)) (node (lf 83417800140907063963435012) (lf 3959840787) (lf 123709622493337) (lf 2089153)) (node (lf 10404368998033204142098) (lf 139101174472885) (lf 140202833862871) (lf 3260711)) (node (lf 53330676293661) (lf 55530505150469) (lf 1908967) (lf 3490133))) (node (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 59926672416811) (lf 5839151123) (lf 16577781975)) (node (lf 6641530511650192507012) (lf 169328347856916) (lf 14967070875) (lf 3350935)) (node (lf 10478164982626875818004) (lf 35738356211759) (lf 6913040483) (lf 3424565)) (node (lf 123705863938193) (lf 1026937276964839556) (lf 15772442795) (lf 3408225)))) (node (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 12148121763) (lf 119310502109321) (lf 16980484301)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 121510330671253) (lf 16846119099)) (node (lf 118209782210711) (lf 1107986125593821334) (lf 105181121531399715726983244) (lf 3195157)) (node (lf 2214846487) (lf 105015911309471) (lf 15369789637) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (lf 1324087980348203042) (lf 5436448781) (lf 1144045712696983726)) (node (node (lf 29139004465171) (lf 1867876) (lf 29139004465171) (lf 29139004465171)) (lf 12953460881) (lf 8191327264458147414166) (lf 1720444884832075870)) (node (lf 119307817394327) (lf 9224227823600260169882) (lf 1826911) (lf 3391773)) (node (lf 14966579355) (lf 12953575613) (lf 135805189808295) (lf 3178833))) (node (node (node (lf 112711552966797) (lf 105563317338136) (lf 112711552966797) (lf 112711552966797)) (lf 58826892337187) (lf 1513254010118275088) (lf 2023635)) (node (lf 99516339626131) (lf 12148170899) (lf 1008925627905638552) (lf 1843393)) (node (lf 102814874558611) (lf 139100905971885) (lf 1144037465621446814) (lf 3195179)) (node (lf 53330676293649) (lf 11953940565911115702276) (lf 15638241481) (lf 3424599))) (node (node (node (lf 5435957261) (lf 125355869110316) (lf 5435957261) (lf 5435957261)) (lf 11068532859376786292748) (lf 14295916691) (lf 8523849851)) (node (lf 47830433718291) (lf 1499191) (lf 1810525) (lf 3482023)) (node (lf 88521223397517) (lf 69823350956063) (lf 6913024035) (lf 3359031)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 59930565189677) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2486836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8644b9c4d9001a25c606e81488c17182c194806700d200b44b78301060608dc0418081005e004c17a87750ef61be438087950fae0ecc4b888ad915a089c43c497181f601dc009801500561e9e3d385df044e21dc12b82b300ea07ac0a584db12b71264287887c8f4f1e9c2878498921320e43af48bb90b2089c43348a982fa0ecc432c9090e7d1c863e986fd0e8205f2305c3290ba31744446822710e51746115822310fd16be447851f8aa222da257c06900061d7c4ba8972865303ec11b806700d200b44b7830306020004257810d0e4212ac0418081005e004c008802b0006147c1d987930f2a1c1437c882d0e7e1d9c3ba817d05060bbc27585e912e610b437387b30f721d4c37186ef0482207439d85a702b20ca42d78577122621ac457897f0bc2095c2028649084d16be45485af0b4e12ac30585150dba25fc2e8888b12f626023f4c467084d1bce4be897a8dbb256c442451f81f608dc0338069005a25bc1818301000212bc0868721010a020c040802f00260044015800f00061b7417789710ee61dd43bb87b30f6a1ee43dd87050df21bf437186e70dde1bcc41687f70e821da43f4881d0ea61cec3b1817d050609044ba85e902b20ca443285770c0a196423784ad0ad6147a432c5a7095608dc07d88a911762184431886707ce177c202842509aa219428a860a9177182c28a88af12fe22ec2ef88be9303119c202842691771e9c12b821d117525fe26c88b691770524160889f01ba0032454c51b0c151b7607d8237005a053c017802b0dba208c407c81b101e22a407788d505be22ce23f80b48dbb01a400180fb046e019c016896f06060c0400084af021a1c840158011002a004c017808101061d9427589730dce1d4c120851b0a1e11bc36e8577116617a421687b90dde1cec0ac83290cb220b438287cf092922ce141859911571da4403c835100d1b762d786dd110a220c3ab888a8dbb22cc44e88b10dba22aa459c22b0f4f22ec3d384db02951d960be87410e861bf437f87d30ed60a0c4bc87650c0a208c40d880f113a1b6c458480f8aa2203c44f47a7914a07f445d472181060204017802d00260054008802b001e22cc37c879507661c8417787770dfa1d043b487a691671cfc3b387a782fa11141414721886e1c84141876b0dfe1d0c0be84ff0a2614643b2858f0f4e208e430885f101f178440747a78f4e206e44285e110351e9e3d388ab11520fd426b80ef09511e9e2a888b3113e1d5e26d81fd02951c8630384450eca05f43a086eb8dfa1f4c24c44af80ce01a4016896f0602020c04080130022000c00087210e461c9439386e30dce1bac37787370ebe1ed43e387ed10461d5c3d3824112e225d40ac8973065209840338069005a25bc181823701f6020c040802f00260054008802b095e05f439f87410e861be437e86ff0f2a1f4c3b583b30506181c24c876492fb08ac45f47658eca22bc4bd85d10bb6219a2d5c5ab0d8125ee2ed888c8ecb16bc3b2881a92f311bc24b481b9106203e16082568ecb256c2e8c551045622d22a8c0ef09b20522257c06700d200b44b783010606020c0178015002200ac00084450a26146414187650ed21c1437e87db101e20b44248807095e154432984790b3212b436185d10c6a16ca2e8c81b0ba1154607d85510cb215dc2d788b7111e22bc4bb80ef029125de26988b88b5f219c115885a8aa312c42a886590b5b16b436044af80ce01a4016896f060200bc2d783fd095e19624bac42b02aa09924b9c7b50e6e019c000815904c210b24b8c2ef0eee1bf43a0876902fa0a0c22284eb0bd210b24b7c0030002042c4b6c23f0e4e20943ab496b928e1fd24b4c58b0cdd259e1c286c292cb01b4216871110721ed24b1c31b063e07040914961878e12924afc5310945257629784a292b708ac4564959920a0ef24abc79b0ffb1ffc3fe49558ace20f44a9c83f0fed25463ca83bc929f11ec261494d85be038c17e494b8d8224d649a8848902720d440949498a1e075c2b34947909621224a2c2fd1287038c46a4941902620d4427493f8d2a19ba49ec2df05ba0032090c1bb0162048249dc84f0f0720d43c14939896624de42787df906a1f7a49ac84b0f2524ce381877c926311ec25e492f8eea24b641f872c92571964354882d1253212c41d45918b22237442045918d521ab4328859105e21244493c90f0ef5249606e847f0945248e28d86a8924307ec03a491f8e0a11b448ec82d0cb100de03680370e1e20dc383471980da1bdc38c491b8a2a159a48cc05b013d245e108824e922b0b0c0218256922711bc32c491191b62102487c7010fad243616482f2920f0774483490b920a0eda484c83f0f29241e1db86a9120b1e54481c83f10792406242866e91ff200c47ec84b101d23ee425877e91f3083c2c648f7906a1e5a47ac17d02ee014c0a9815111e7001c03686e510721c42478c0070dd31bac37448ef8b2a23b63bc88eb90562022474c2c905e1239e16382f091cb0b1c179479d8e061e72471c83f0fa12386003842d0dd220cc3db48df8f2e0b1c46ec2f111b71bf43bb46f5800e1bdc37a48d98d0a1a9a46bc83f0ee907de03682ad0e1e20dc3b741e983ee07a403a48d58436234e114800c91a3175c1258256919f0f3424848cd8a0a15042b348cb87ce1282464c2fd118f036c075821b0019) (ReplayFast.packedGroup 6 0x4c00884eb90ca05d2193c4d901d2051213fc6690945000601684eb001e020407d814f115209fc42b893d01060044411886300021f443e986f90dfa1e543b486e706960d741aa885d10b2217c193827a8dcf24f446a80df81be0bf2275c00f00560054009802f0102021407d827f115221c4194c0e7028605240f988af12fe22f449e88c910e60d843e888c30df21434194400184fe00b40338013002a0004177810d0e461b9c39b815709de13ac24b48a984fe03ec017802d00260054015800f111622a2458c6c3115b251c41d48ab8416095a454c8a310d522961c8831c914722bc43888a7111e07c40a5814312fe0364439800d0fae1c043bd82f5058e0b24448889907221d9a450c24700e9227e49384949117020c04080131115227649382f6911b0a7403a488b910e223a39fc83f0e7d22264b882f8864f0c9c1dc47a78cea0ea418e427f84fe00b4435427f84fe1e9c04180810026221e17c887f90fe1dd2432c8650779221634d833e91070ffc33b84c290ff1be44a8487d8cfe21ee30286a690f3146c43bc6850d5121ce177897690d3193c35448678456223a13fc02d04fe21aa430c31d10b7196c19c482390462512416c82b1085208e46a82fb116509fe13f88a6903b090c171831e84ff00bc13f88ae90370bd4407c8ed0b2d09fe015827f0102004c00a8011001e1e9c07d82190e4220164b988b68eaf0bd4380877a8e431d5c39088bc872b0e5403a47a7930209fa3aec2470eba0e5c3b5c66106411d9e12182e306311d963ff884485330a643afc1b700e91d761cb83188e8f07ac03a47438566091c12b47218a1e05f43a086fd0eee1f4c17b8657092d1bfe38187468de720ac3b5427f805e09fc45745d186ae232213fc27f1101147e159807484ff03ec0408013002a0044015800f0a3e09fc44744af907e201213fc27f0106020401680670026004400082f90ee61ddc38286fd0efe1d043b4817d050609ec27584450bd210b425787b90dce1bbc391873b021617440ac46a384ae082c11a451f829e147a2e8c2cf064e0c12157c6050a360abc141451f927a147c46a80db029202d426d846d092a1c8445e43b38df20ca63fb856c8607109c212844907ed0c0628a817c85df11bc24a42af82fa1dac415874284ff0ca40338069005a25bc1808303046e053c07d808501060204017807700260054008802b04fe0abc4bd83b300260204041806700d200b44b78303060225ec11b80fb005e0054008802b05de1a8c2e885cd0bb223042bb875e8aaf155c33984c08ba3095c15c875d10390bbe00980810106019c034802d12de0c0c180897b0ba10abe007802b002200540098077005a00bc0408083010a03ec0a7823700ce01a44b7830306020ca413f82ef055e218442c885f056e089c43382f50ef21bfc40482570b9a17642cb857710d10abe0158011002a004c03b802d005e020404280fb029e08dc033806912de003c041830306020ca413f82ef0de60bd43bb87790ef61bf437f87010e8220243eb88af055e17342ec85970aee2302157c2ed04ae1d9443b8219055e003403a8767116a227a3b3c76709b6126428788a28ecf052c0f688a30a1e05f23b2c2b70566256c03a887b03d613640a546f38056004400a801300ee00b40178081010a03ec0a7823700ce01a44b7800f01060c0c180832904fe0bbc17a877b0e021f5c456800f005601dc01780fb10fe004c00a87a68dbb1c8c307c8390e6d0bbe17783b390b62162177c8bb105909fe177827f076609ec3ca860b907e1d9a177c2ef04f61b743bb427f9046183c40d86f3113a182c2e6827f0c0a23543b288b08de7203c2f086f28ecb0d5c16f80db05f91bce12b82c111aa0ad416f80db00ea02d40a181ed0906228c450850f0ec909fe2cd88ab04fd1b7641a87688c1f183c442888d1106177c12b82b300ea07ac0a584db09b2134c44588871112143c4bc856d12a61f42307c6dd04562294379860b84ae235415980db00ea07ac0a1432980d20ca43058067005a25bc180830301060204009860f10b221cc42f897b10b7088c42d4873805a21640348909046e004c00a802b056e088c42d82f50ef21bfc40485970b9a095a307c0690652182c033802d12de0c0418180fb0106020401780130056003c307887312f620b23afc75f0b2d207640e887890e701a44848237005e004c00a802b001e20b417a87790dfe20242cb85cd04ae0ae41608876905b1a8c40e8223043225cc443481d90e6154443d460f80d20ca4305890900ce00b44b78301060608dc0a780fb010602040178013002a0044015860f05ea22ec40e85970b9a095c15c875d10f120760338069005a25bc181808301021d7e40286f90f2a0eca3aec87311aa036c0a484db10fa143c45446a3910a088c43c460f80d22424033802d12de0c040098015000600043b987790ef61c1437f8701105a20243eb85990bd2098c3ae875f0dc61b9c40e8723021a11bc48984970d4614643074909800615dc2bc824104c624243a9495b890e163c0b68877046a002c07c814303fa256a45dc8bb1303088c44748bb90ee21cc46a82df01b6050c05a81fd08da21f424a87218a1e1c82305c02d065222ec19480fb005e00ac007860b10fd25ee1d9897585de25c646b879490ff22b443f8227043a25cc43d48b589b225c243fc87f116a)) (q (ReplayFast.packedGroup 6 0x1d6e3c8875a8e7b1e4439e47298f221ca2216c7f1085901b63f8806c800f1fc400346ed904a1bb223cc83308f11d5641987548e4b20cc392479f90661e9238dc8390e351cde41c87368dcb20e4372471f90721c7a386c8390e191bee41b86fa8e6b20dc39a42098f3e08220d8c79f03611db63cf876c8cb320d432c401b906a006a3d6c8350f591d3641f874c8f1320fc3c4470f8ffe1c3a3d8c7ff0fc51ebe3ff87b08e2720ac389408d905602323a8c82b10291d3e41587ae89e3212c278471790961c5a32cc8310cb11d36417865889e31f9c27844798f9211e23a4c7cd08f11c763e584788e371f1c23c442d8f7610b2104c75104111c5e3a682088e271d3c10441b18e9206c2046c71b01191c3e38e808c80db1c5c03646fb8e1e01b2378c71300d9006e37d801a800f1bc400346ed8dda001a476c67711d9218617088608faf0e443eb49d78bc227da48bc47d13ad1ece26c87b28dcf0b84373485f859e217a2fac29b122d0a7e14f85f4947b271c3544a3b8cee0ffc2e049cd87fe273251cc72706770cec03644c58a361312372c6e5000d28de424890c946b14fc3684a3390ee053c4238a31865a1e363cf878c8f0f212c3c3429981320a62517c11d06392476425891c945b1a7419b4a2b878e1242514c0d50dd3055c00386e90e711ed621686330f6a20e44104a27898219a42e14a25807a052a511c67b023e0c72510c6a9143f244417c4a1d823212fa50cc2e1069e286250dc2e114331a7413483368427084c33749198086050a484c54d0a9625923a5c23704ad1c5638a806c8813159420484b083c301b40f087158e1e20dc3a544c581a6242225fc4bf0cbe131219dc8250e290cd619d86670669226e15e81f5123122562a289ee9127225444d8545112524662348918942f011c04f477d8f3e1df41784a158cfe1aa2509c11509812846130832a941f0c7418d811711412836123831a8eef19fc3bb4a0b804a03e2504c0490299281e1cc839700e9147e15f851e940b0e9c1d48074940704640a547d785c20d1419c47658fae1d943564a018d5227fe327849093fb11bc25a49fb8bb61692484c2f30eef1ddc48486a893f303ec29f84c08beb17d413949f7858627d6023825693e70c4c12b49f188ea150425849ef8cfe1b0a4f6c05b03de06623d1c8330f4527ae0248256907b130c26284810ab90ece1d9883c93d30bcc4f3c927092527963ce83b693c7129c254847b09c124be342892d8a2a1aa23dec7bd085904b6497812c8eeb03342868135125a1dd247bc13311ee0ef24f0c0cd0eaf04d4398c7570e61277e16389dd819a0bca4edc5390945276626584a293af149c27e49d58a621354254475f863e0c74150875e93a7094c18c47d18a1a11bc34287d11391274632886550d56273e4048594939b012421249cb8afa15fc47049c98a1a124a4e3c64f0925271608080fd11e526b61e689ac9387124c3e8c7d70ffe211435447758eea1f444e0c2f50cae124a432c6ab10ca124a4dfc8070b2526f6082830692c70fec2db42bb8486258a158c2bb056201d2416c1d10ad9202641688088e671d94398472f906a1cba381c7030e651c46388806c8eff24bc09a47058efe1c143c983b6937703cc17e49b9894e0f1c20c49b788be01b43df88370e1d26d612e88e08f6f1edc21649b3839e0eda4d8c92d0fa126be2378490935b15dc2c949ab8232130a4d4c1dd026105ae058816a934b034c4d249a7879a0bba4d2c50f13470f3424c49a183ba0eda4cfc11d063d267606684949337046418e47eb84860c6a3dcc7eb0ddf10b437787b882d706ec0b549998ffe1cc247bc8f70e5d265e16c831e924307b4490499582320c7a458c8b10d4d264e2ca864d0d4d26460ee89590d4d2636293898c931f033417c47db90961f6a3c7c2e107220ce21c7c06d071e1c54412878e931b11f4253498b8aaa120425e4989822e01d24c3c1c5076d26161bd83b4925324a43c349839222254a424c84910961dca15ac2b500e925ee30889798b0616924b9c0ed09491ece01f83e908491b8e37187b3085925be1838305020e08f411d88f292b710142ec840092a719fc353491385920bdc48886a6921320d442048ed87fe220c33485c6837f06fc27b855c919311bc25948bb8832021420a48a9819a0bcc32b849491471a2c195488d8ca21b0a445c64d0ca2165c47682f090e71a141b786a9120a0ee2432c8410fa720d43e9485f870a0c1a42ec62d0d7d216632886a890af05741cf833890470a8412b480587ce16923b4c4710a0e125a3a2c67b063900b60af88b2800300b4000886a8e6f1ed42164721859e0dbc196470186920ce237cc7010e891bde16c82fc8ba319d418e45af85922272275c0e9072b14e423d84a286530b840ae839f10c10abe394842d0dee1ef20f5c393072902062a286c2805f06cc009c339067a06dc4464001800203ec0428083010200bc0098015002200ac00781eb065203ec27588af10e20bb42d788a7127a088c2e8888111860abc4be44eb89d621c20f5c00f00560054009802f03d605b444586f88dfb0e8418e46f981f6228a0f5c02f03d622ba373c247073a0c620f5c0fb010200bc03b8013002a0044015800f0dce228c07d888f0df2121c26c814b114e20140f580750566178445546f981f622dc39088a68dcf21c400080830102) (q (ReplayFast.packedGroup 6 0x142428e8b2a96df181417886510d4d2db60a681b502912dae1258257029a05240da82b496d3128c25080b7078e203c17c4b67851615b42b3808b035e1bc25b2c28d051216d25b0c24b0cf20c6a52ac2f10caa165a3b7c53b0c3e1ada1d9c1f5076518de31b858714750ece0f3807486f3011c211412b87661ab2094c1290256295417942ad86ee0de438c86fb0ede2d8428185110f7a0ab45b1c6810c021a9a5b0c6fb0ede1aa435686810d06259430482ac96bf07741de48978a1a279a43ac8750c0a225a434c90311c6143443489c896bb0b1c33f8105137a20bc3c08783018a240c42789530d5227bc36084e7088a17942904b5b93de2d6649a89a096af15344f74b558fb612da59bc2f3166e1aa24b5c6c312d6159a5a9c6c112760c2a5a8c10507f627f25a7c0f312bd2d3605e80cb0dc92d2e07484a8967b1a0c4f88b3d0d512d2632f84a4968f140c5a2c6830d512d0e35486a7088a140c3db4b4186da07141e24b3f876a0ef456b837703be259259ec9030fb92cee2a3854112c91f563a887d4825b04b417c4b39818a073c3bfc77f05f12cde05b84ff09452cd617c82f1166703243f14b318e221bc437287e301760bca597c3cd0b9e15dc2cb49e7819a279c596c847108224cc3e989c093cf033442c86a913ba193c4f34b2b8bfa1eda594c2370b752ad616c8ab4964f0df41bf8964964b11bc06689c892ab2554354491b83a2246a591c2a307552c863ca89030d592bbe57787f68b7325042dc4b1f8146042a58ec72502152c6e260831f0542070c1d54b1991ae0be258bc5770b2a2c5640486ac962715142a3838e95eb254c1bd890a92eb2b8425b493992660bda41ec97513411e163c287830f62213c57a44bf897e130c41e866d0386288a385c31b063e0db407d89390d890fce1f985a480af1bec3858056962312ec2e34b098d0e2c22587c46f09612c361e887e2961711ec2504b098d122592583c6530b652c162c3866e960703b4252801f02912c0629384a295ff0fa44b94afd820a26f432b84b295f704141bd8af695f3194c2cc4af793421e4c3ed894715eb12cc327808087e700a41f94af38e6204c2578c1d70ad12bbe4718492902716cc40b88130f62213c258864f10f12bb6287846f092612c4575c8e30fb92ba6066882e9363073c24989b102612b9e48e877295cb0b7415d4ae383a204c2570c7b1102d2b7e2c085c695bb03ec29f881495b719b42514ad989b2129256bc37915ab07341db4ad3858e033444e89c895a30324443421185360842567c2e902be0ce2566c0d3159908461088272856b0b0c15a4acd86f620ba565c2c706f60c1a454c8d711c622a2452c2d906351c3617088a480b305dc0be81a700b21c343884ac988ce10a2563c4d70cda2b1629880e909452b0e25084a3004e0fd2560c7cb089a20ca55fc47508ee238255ec2e305ca0032081c10301fe23ca55dc2d105a61b9255cc65709612ade33484a492b3256435648798a8a1afa375c0c70a361bac43c4ab586aa0bf22c9c5930ca61242559c32d014e2ac6195832d0bd2055c39e87bc955f11c42838aab0d512ab643680df001929ae08e84831105241e37586a487071434483438187060e04378415582aa29aa375c6eb10812aae42087d309212aa62398494954f10e43db4aa58a7e27ba551c19f035a159a54fc373153e0eda410c8210c6515ee16a857b0e992a8616b84730e992a7e0ce832c953b0a343da4a9b8ca616da54cc7b70af623c254bc6790b1209342e1481f8bca25923dcc3850d811836306842d103d0cc6198832b034e055a317c62f0d8114863dc85208ba30e6c2e84a95834a0cb2549c03302692a463ed84b4951f055c1964a8d83b21bc2545c4410f792a260e483b6950f17b41314a85840a23c222ac05f08a92a0e05e88e0950319d416c839b063529fe29f86c2871b0e341c5871094fb1f8c3db4a7b83b204d253cc1d7076d29de14686c094eb14042b34a73887610e424c44418926110424a4a7183920dcc1db4a6f839206b40984a6d88e2139c2494a6b88e214042a184f094bf1a2c0d68a5e94d306840d186c294cf1a2c2a48a5e94cb18ac2e14a638cb2213a530c0cd14ad297e1c486c287c70f8c4fd4a5d8d22185c35b4a5b86ea26ca52cc2771145295e486837514a921fe43f890c94ab25c41db4a499492130a529c37d06fe1bc2528c45f0dc61efa527c68b06ea0202526c31b063e0704525c0ab024521be0ee81cf10dd292608f855d0979291e3458080948b1afc49b84b09487140428587bc9483117422c8912947f15dc2db49f7841e19ba48bc0210331244e2a1854912c91c5e12e857f0e2d224e2398492910b0084006485b8bda01b4413863281bf0b7c06f40078bda001c3b182629097224c446483f82ae1b7408648398cd212f241bc25b11e520d628a81d702ed20ce33284a290631c643f942b7856e0f12417c2c70f8e0bcc46b878090571a7c27e48258d3e05942aa84fc902b12fc260867708051ffe2c1866e8fe30b841d088848fcf0114234809e8fc70b2c16688f08f771a7c3dd8338807700ec04f47cd8cc2216a0b1c5430a8a1ef4377871d0dea15ec48e411185d211fc088816301691f2e33284a48f9319b425347c7858e0c1a2e4c2c7060917162e2865d0b911eee0b2800c85cf0b9c00647a58d0a244a3c8c693122d) (ReplayFast.packedGroup 6 0x14822c3c58107da19bc34e869f0869118e12585d9099e29ac1ff898b0b8e161c2c4843508c60032013c4a1004e128a04ec5270a6a10d204bc097013a095a3bbc77705e131c626588ca98df1a44349843498db12045ed4b1196220c7a231c3e508c61082635c3eb001931a61f384a898cf22dc4388539118510ee2b3843b0ad5319646188810d2a318e31086b698c30dd41db4a4985c20c7a498c5890cd20ffc2658883126229242798ae48f0b15143c24c5f87921242625c3611895266e33d82e113353176345832c98b703144724c5988de034c2494a2b88de28aa62bc0bb01921bd262ac9031429314e0828ae898a3172c2e685750b29313e1fd84b097cb0c6c5f28318989b07c41e24c1198220be2625c0e70ded312623f800c988f03ec25b4c458c5a1832621c113063d310633d899a987f0d3417e48399072172a2d0c4a709461684014841d07e9305e1678c16956b03cc55a4b418a8a02045a08566987b211c49988e698770aa44b24c39858e0dec1824c378e6e0a9c1548710986b24cc4744905930a24144a94c33858e20f2618c1c117be01d2617c3b5120a21f2616c1ab026130ae4b888e493271de446d88eb1082264a247c48f0d5130a6126831a984f21343604b2d819a143459686a4984b23ec4a38acb13f327e43614c23819a21aa610c5310ae5307e1f085370941307606281cf110d306e4628c198daa22f260bc3850609305646b8903182721641794c11819e1f8a607c0bd1125303625389e3156f176c55b4b9991b62e62605c50d0931302616083c4852f1b0c14b86be980f01b44134c058d3a0e4c13683369383238c4e04c038d0a243448886aa945b1a7c0b083388be317c45164a138906284a600c33b0e4e043a5ffc6030a221ab2599c67f16ee254c35486030a0625924a5c8d712060be41788b3317911c564a583b683c71c540f14a65846e29925fec69d0be20cfa5edc16110552ade33485a4936320141f384d9156d257606389b0887311ec4ae44098a1a19fc354883b128e21e43ed846f0a8a21043e98491108a1ff42048081052e23240d585670aca022421c89b6897311d425c4b6b8bae2daa58ac5cf16292b963348bda955f002c5724a498cf62922199c2d506651a363418aae82ab1a340aa471785aa1c5a173c2e905cd059634f8164935b173c4d64bbd8cea2ef24d5c67b13550f8e30e83e2904b120c412402f80de00ba562c4d71589267e33d899e97a319ec5e846378baa18da088c0dd02210cce342825d06652fee26d8ac89363146c4d847d58aee11bc1fd83cd0b6e1f5424a480b87f611bc2bb85cf079a165c401880b0fb61ebc48784b50832125407d802b016e05225fcc8030b2d04965b6812497ef09a419e4bf587ce1292398c73115c704145714bf38a2a1ab2382c7050b912fc648886ac97df0f442cb4ac58cbe2b125cbc8b708f622e23ddc5770b9e16520b2c16505d2002c00484330f762e5c19e4b078fb623f458384b497db03844384adf849619e456f4beb90aa1e344514be981e200325f3c39105c20c6a5f2c67b03752f8e5db8be1843200324bcc3e70bbe25e256fc5d315bd288e5038a2300e92f7e1708247073a0c6a5eec58900192f6e25084a3004e02ac0064bd98b1209142e14a3f8b9e28fa15dc00b05752c5e2e78b1697af11fc2534bd58fb612c25e9c1bd075529fe53f84c697a3120c08e84c6979f11740ef856c979b11742b54bcb869e057c0cb49638b9e15dc4b14bc996ee2d0a470c3cb07a223825e3c5450102193c25841c1863e070418d4bc58cfe1afa5e1c7b11015164e35588410fa6201c2c94bc188fe2352095c51503ae04aa500c8e3120628025dfc4a5094611341fa4bbd848e0e9c18d4bbb8b9e15dc1e68bb9900e165a58acb1513592b86326864f0b6e2b8425a4bb7803a095a15dc2e305751fae17187ea976b11fc05584a695372a6c25a4bb384960c7a5cfcb9f138506ee05881ba973b0b24066850d17392ec61be86310d812bbe0eb850f15dd2ebe06f88d4975b0e145234bab86960bf23b2c0c70a361d942494ba9818e146c4e14ba78d2a0b6c1a68338974b2104403859887ef113c1fb4ba38c5617125c4cb8910992e861a283b307892e7e32b8b9d947a0bda592c545164a2bac4644b9b8946038c0064b99908221f25cbc29d04e52e5623780c70a362e4e3028864972319fc2a28b8a962b143458a438d871a1c445c7c5490d8512363528841100e1664246892a95df2bbc2b34b8785ca281c5c38074971b1ccc0974b8b8a2a07444aa4b89920621f25c3c11b06392e161a6835711320dd44534b838cea19ec4628545117106ee0dd812297030324018813492bb13244ae4b7f849a0c7a25cc9470fb619fc2a584f1097227bc0d3810a803f007c1fb4a3d8ef6236c48788411479218e06980c510c52df62a28b7b83ae2bde33f851512a924b633f892c9587151457b499f85ca267a522c22d10270874006470185b61c023b5c8d712060bc432886aa86331dac18c462587f61514409864d0ca6291230fc47b099214bc56146178c2e189421a46138c3e184c21a4b79890a02b427e4b778d0217f43534a998a0a150c2b343218af22a6215fc2bf0566281c03a811706412dd608988b496e7046433d84cd129d2dc64e7887c968b14245a24b2b85f20bc405f80cf0ca20b2c42c88f10d4e)))) (q (q (ReplayFast.packedGroup 6 0x1d443fa83b903aa159c2b5843b054a13fc22b8003885a1b8c3ac8707006a000c05b82f6806b17342e7864b0c3622fa001c2ff0b6e08dc11f831f0006197c01a89b88dbb075c2a283fb096e1f943ed87f5153207542b3843b122e0dfc36e491792661b0c44686c50d0e18c44b281b1114305cc17b46dd86fa2594584862d10f10ca62a282ff024e05b419488990d160dd452782c910aa214c3c687b1065a12dc4f880a7034a055c36e810a910b18b44b281df17991d361b6802d03c916d631682ae83cb14ec3b386bb03ca344a194c0e90a761b9c1a9832900e914ee02181ef028504ee4cb813b1182230c33f850d0812285445c897710762104422867b0232100c45789470fa61ff45e7840b13de16d462f8d1a88170db41ba899b113109b60a1826b83ca32f209fc2e5156504ee243840b0e9a03ec0898117027604fc4bb854519ca232443887df109e293c44c82e10d2a0d4c3f38075073a0cdc135826d001a14ec48b47e78092178415a87e7115622123a6c40b0092121c4cb88a1111e23044bb8b8308de3394438874d028602dc06c80e5001a29fc44c82c9149e24e442a4a7f8ece090c373839f13ae01d23a6c04903de079435d8075062a0a6437382571132177c34582c9149e22fc42685770e9922862058049090e265c46089770a8a11bc672887111420b1417282e305c22af444c800f01ca1a2c1ba8a4f19de345c42a884d0a1614043c6874d065a029c4e548a1863e336c1218cb88d77228418c440b890e137408c867b132e100c68a840b0cda0b84263853f111e21c444c837515dd102e24389971a2a102c26e81190cf6100c18e831f06da090c447887115de14fc5e88cc68b6b11b43278a7e8817265c68a848709ba046433d8403081619b417282e305c2131c29f8d170a1e21c2205c9971a2a121c26e81190cf6100c18e831f15660db411b8243111e2304457800d10e200f40eb850f01a6050c3af807715de14fc263846d09261f3c3ec87d311fa251c37f87f902fa15b421f8d1b0c9a1aec2da840b0b75346e3608bb10c5a244a2dac64d0d7616d2577c50f03ae25ac3278aee9a2b121c26e81191a2a03640728abd0cf60c7c68cc2430019345624384dd023219ec2018d15058a19b417282e305c2131c29f88c1001a226401e868b06ea050c65d86c3038a079442a884d00ea1e743c684af048e0ee419582a504ae17742e68225117e22042bb82770b29345e0068899007a1a2c1ba8143038a25aa68ac1190cf60c7c66d8ab30486344e0a1803d0019309e2be862d0e9a309a688c51b19c1343e57388e89a1b19fc2a28a1512aa2cf442281cd03be1ff44b284590ac924d644c8a4f126a31824e0c8d71381342e1a98ce309b927b64f68074963b2c745294d098e4e042a683c61b0d6d341632d8c6284df0d4c34a8c8d066e0584137876f0869340e1ce831905360cda680c52b032533fe15185ca98b3143c62c4cfd8a8a092c33c80810d7e0db4315831b0cd6172a0eac1d5179933ee0e381d30de133e62b3843b0a021cda56ac37f15a933de2a28b0e99eb0b340854c1198220bc2679c55d098d2dfe0e68566932f19e45bf824b132e33c608988d481d7036c075800c99df1514523893711912dfe4538b7f099a13640a0c401049619e42eb85c70cd60c7c0e0814119692dfe46288bd16fe21c467789770a8a3392677c24b0cf233bc26e4b7f849619e45bf8cef82320c7c55e85d719492dfe26e8049196a045c0f28b7f028533b614b87b50d7d33ae4b888e899b704fc66d4ce994f224d45274ce7943602746324ce5911e22dc2378aee99c714e4170869510ae1adc2af861308fa2f6a016c2e1022600b25bfc67901b2039455e8b7f00193386069867f098a195c4e14cdf8cca120466ec6130d6d336e0f7875e9567120c08e80b5037e2f4254aca95156533661148bbe98ef0b94241811d18ee02d266bc21b198e0bf2348c691160909362c4824c99ab00740148422872b03cc1ca4cd381c603d40064cd182be02d2667c119099a2c0c0064aef81a62bba666c6970d3210d2665c24b194a2af418f497387e225ca664c1170f4d0afe12582be998f00940064cc5807a01245df49cf939e1a9a614cabd18520032661c24b06311d1e0fc87468127024c0c8470d82321c32660c8810c46185421a4cbf822a052265ec1ef00e932ee0f78cb9828632de07280d900192e961e38ba50d4d32d615a88d099670c7c658cca3157923ce12e88f2995f08945f04cad87d212925a5c539169525a64b484348a5b14b421a4cab8d32321a126c24d0b8d32a65028a0e994f01c41004045808a07bc0a64ca5807a092c18c831f1936009414c8142994700f40128148994303a44384ba3846e0fe45d14c9f955628524adcabd145e00322e5c5cb12b6170a64ec5d70c7617125f4c0e117d114ee295853b0869326e1258bb7157932662948434992f0db43684c958d2e1ffa649c4450c1932462c0822d157a19ba647c6970c721b42048c193032e06d40488202991b0d4c19c4c1f88f6132c60f4c8b8992321c5854c8988be1592643c3ed0869321627f8876990714a429b84349903003463ac53718e91bf617086fc98ff264c1784c7d8d360b843374c7b8a6e0fb42534c79846e0db418c45e98bd21832638c47b18e123be47782f098ef06fc2604c7581e20fbc2544c738c06) (q (ReplayFast.packedGroup 6 0x51c29d803d157a1d7a001c8a701ca00b40018035117221c42a281d70dba22e42a28679049632cc08980fb01f21fd42b384ff02220c6c614866d004d04462b384ff0cf2092c6598117196a010c09c807504fe33fa07cc5450fb6251c259864f19f9039601680030cf200d412586a102da32cc45c80fb0226045c07288b718ce03a425f870704fe19b42e58b23063503962a2824b0cf211bc25987df109e293c44c82e118621c2c02181ef0c5605342e580e517b900d612586790232267c40e8ca30019000e01680f90cbe19ec2028215111e230445c887117061b7400188af006a044c08b804904d900d602488b51606052c0068767036e1d34100400385fe049c01a811100062262136c5e1056a1ecc14c421581f219ec32f802d097e09b41f9888f118222e445b857708de298c024865b0cc20d4c42b8215062e178415a825687e719ec0168a4884db03e433d8405005a09b40248a75117e177c212821d18d509b601680f90cbe12fc33d865b0cba230445f88b904da0d4c68386b10bba1dbc1f944bf81d2276a10ac65b0cc2215c0a58d03197903e6447802d097e012407c82151566101445c88710f16045c0eb85450fce226434583750592293c4b5885512661e34450832c8fcf2f7c03a874d8bc21d323c5c049081720740a488b5054703b400642999156003210ac88f01f200b425f878b10e2012408c881d042a22dc2058aef0a7e13042418cc681f312fc02480f90b1e00b453a8ab90fce03a429c8b4b0c4201145b6814d094620cc13f83e907c201d40e2866d08fa283c21a836d05320a7415186a30bf217342fd8b4b078e166c4f2880c8fcf223c0248a75118222e445b857708de1f9c531c8990d160b245318a4e8fcf0b845ef869506a6215c03a81ef0fcd12fe01682ff024e100c25f888f16362acc57688b8963703e40168403097e29240168b4b078e230445788b90aee173c1fd8545027e2fe2524c8c1115e22e4194c80b116d03e60168a49163603e420288bf0092177c10e8427084a0fac0068abd0226052c04d875e81f300b43c580f9117d085608c847b116a333a07cc0490232052c5bd832901f208b445a821496f7046418e8b1d845a2af207cc5df009204640a582e10d2a1d7c04d822d085203e42cf80af0cdd2c6e0168403097e22e44478ab305fe049c576caed118222bc44c803510e12bb646088af10e20444001c0fb00052ace45c85450db929260168a49156622fa55cc1190f162074072800c9567012453a8a4494ff08b40064a75822603640a44a49917e00b420184bf149229d40748539045a128c23f881294eb230445c826d915e22dc136889894930d4c2ee82e117be1a5442b8075056a010c0f788ab029608b4089800c93730b2468748ef8ca21934477413f8fb6311c09f497592c60fec4ba49b1876e1e4c3ca894711ae22341784997982a21323a6c469084d12fe08c84be8c4303a4310874c927306ac2594917887623344b2478b8cf6046425f874f02921e2c20148858cf6046423d8abd16360c7210ac2e10cf6046423d8a49001a085449f4263840a098a3c5c03f15791d3e33d81190292051c04a875e8e9b14e41b188330d6d1d2e2ed89b08e0f0d4c67146e7811615aa36ecce510e118962a18a748b6f19643c5451399d63182016c02d1189141623b80a309690eae0698aec865306dc65383aa84db293c1fd88530f6233da016c02d117908fe1db83b5010e0a9c0f141e58dca1d4c11f413f928e0792016c8a7005a33c40168997027e25fc4bb8545065221c44a487f5128e293c44c826d03350ca6625819b8812230a09fc8c105b2100c457813f117213742a283fb01de0bf411588d5117e22cc2e7814f0c4a18b4318819b10e20ca4461834d170a2264523868b10aa214c3c687b115720cb2194c5151a19066e11588bf0446220462588c31712066a09fc67b103a03ac09f88d484db0d3446386f6805b00b445341e58fb623f4258864f0ca61b0c63c85b6827700f4072826c805b265c09d888f118222dc4bf84cd115e22e41fd8545005a03ec25b87dd0fb61f7c48187f5109e293c44c811110e2342c461867f12a628544f78bc517621114281837f110904461fd8545096e1f7c42786dc805b22dc26688b90a8a265c460897f115e0fec08888c30cfe2dec438819b10aa2134429878d12061ec44a98a15096e27c425884450cae00b444c8375152900b6074853b0dce00b40f2839f00e9066e0748545149e27bc3a68898822322dc26688b9132e23044bf88af07f60bfc093832910e200d40018898806b075c2a283fb0d160dd452782c912d6215442988510a2614143ce878d0f621ff43a883b9065a12dc25881d502a2029c32981108007075c2a283fb05fe049c17086e7006a215442988510f3a24cc3d787b10ffa1d4425b89f1096207542b3856b0876195c329847709fe115c00183b906fe2c72001c3fb05fe049c152811100d6066c03a80430e0e18ac31680028e0f0fec31285bb0b9a1d2a088c10b0e461c9c39b833b0c5a02a614485ba806b1b9c170854507f60bfc09386dd006a0db41bf837d0ece0c6411b80a90e4e0cec03b81d500ea1fd408888fd001a28fc371c22d117d02a61fd8b1f021602a423b84b112721f9201ac1d70a8a0fec361888d0d8a2f1c32686870d1218ac31887e50fc21f6c3ce89330e9e) (ReplayFast.packedGroup 6 0x234a0dcc1b90ab90eee1158cd8805b03bc016814c80c7018c00c8003099a224445c83bb111e0dec6748a270d250eee438801909b20a640a2c53901d2177c1b0814505f90a66031888e828b08a433387c90ede0fd2031c29915de0b1c1bd8019077622e42a289e9021203ec03181d714f21c143c9879b0fb6251c3fe8081178e1b14466856b0d0e2972031c6a1090e21c463380e9169618844198a6306a622643458a4f10aa1e743c683b7065a07140a78145032200f40218062877713ac438837b11be29e214cc01915de133445c84d9115e0554438829906a621220aac37b13d204242a2815485332bbc1bd8019090e133445c85450d4221c463380e910921a5435b8613053226c217acc110de1006600c88b6837f22543be885480cf06fc19f401980ce000c45382f5118622441bd88830812006217ac2f51121028e3cc88408033049c2868a15108a1ff42b188410fa60dec33f883b128e1b04423879d11f626141dd828d01461c4432b8abb139200642484799900e1f4c57c84908f170b1c26244418d26223a0cdc19b11710bd616388c30a1a1dda0aac1d714f21c143c9879b128e1ff404086c503aa1a1c14a891680cf22dc4538aef00ce0dec093869306c20d341af8871113222040eb868b059e33a453c87930f3223ec3c3894702aa217c19688a314ce054c12d825d04c2043439187270e6e1b9419d805508b60004154808c80cf223c0338aef024e0bd41bd878b10e20d4c473889901ae1dca033c067111d028e18280a3060d019e577806711720bd62a2837b164623ec3ed8947114230e467b86c50b6206de2eb88c081af1a2c163837b11f61e1c4a38acb065a299c36180a709da20fa033caef06f61e2c43880d70006049c2208881044e019c27f850b0a021f9c6828227117e0b1c1bd800311f61e1c56588ed036e0bd419088930cfa318a17ac0d507b2227c17a41b7814e06dc62e889891db11b432789f891270b1c48f8a7480cf22041bd878b10e2019c3f3c7731755158e2a48b7e80cf22041bd878b10e2019c40089331755019e47d8c391596251c16388bf0e3e049c2b180668e3f03541ec82f5124e12622b1c2c70f8d019e551823701f612ac033871f04762f3c46088af0bb223b2220c4ab06f6239c3b9877b11b623ec4a3890f0f2e2b2c1da83b715ae1f9c15482a7018211cc44984410ac51f9e1da8ad705520a9c51c810c8f8f03043f3471f80ce043411c8a388777077c1dd808b0ad90bd606a82f481af22dc06b88a68d27086c07582df85fa0b7c46a40d795de0dec3e380d709ba25dc44785450d2621c453c89571291035e577837b0f8e049c26988af111e1a4c438850f14f21e4c3ca879b11f6251c47187fd12922f3c2a4822b117e0f3424886570c9e0c1406b83068d270d845d740a38146124c32780d793ca1b0439382950675028e051810d0e461c9c38f833b01ae0a5400c86928f8f1f1c45b4299838a0a623e3c7c7114d01ae0608aa880cf1bd437686e50e4e0434035806715460e343438a428f8f2c0c57782ed00060dec3e384dd12ee1e2c43881b7109322644748849149d1e2e0eb878a8f8f134c2558aef06f62c0c00182270f8e2b345bd8c38959b22bc45f83cd024e239c3bd88db121e1e5c56b83b5076e0a240ef8b088f8f0dec56687c710e21e0446b8bab91d222640dbc219036e2e8e112800c96f71e0458dc8d711cd2c0e45b8aef1102229c1bd8b0309ba25dc2a28b2311f61f6c4a388a1187233dc36285d916352c8e3b988e6914315141bd88fb0fb6251c4508c3919ee1b1458dc5b111812c0e26988af09560dec0938b03117e0f3447387730ef6236c47d890f0f2e2b2c61c8ad7076a0aa41448b0986761c9c08689e501821252581c4ab06f6049c10e822d001a0284473877311b623ec3cb8acb18722b5c1da810d05520a2451c429986a60a62577c00311212bb606d8483022a052402488148ac7158c58486c295bb1f8c17849f991f6251c4fc87c695732b743614ab384320d3c336866508fa11fc006833718ea09a421a406388a2018a53ac37b1849297614a85b114b9298e25186b708fa184a52ec6330f6a20a422d87188bbf0d8429c85de949323ec4a3830715ba27ba441c1d70a2a1ac2370c88307fe1b82513c34d113127fe3c0884d0f8e172436080fb046e18ac51349e98f0a1f1a450c8fb0fb6251c45048cf88da233a4f2c46f08e60432449c0c11125276e3458c1712761b0a480c2e9120122862e48cf717461b120dbc69506a60364174815f159e0cf41348267036e063c0c9805f0a5610d241cc2e902be2fdc21a47f581ce0b6c5d547e788e627a23c5c8b7111e034c385cc2b076d1c1e15483ba8dcf0c0c014842484670884119800c8dc303ec33b830b060e08dc328888d0d8214fc31588388dbb02142b646b192162852349c9ff0d81177e6838a5d0cca1a4c25fcc87094d008e01183f487e70b6c61f431785d209b20dbc1b707590a660b08d0084ff021c373426d8906334210acbbf00521292088c6851371000e00188c4805b012401e80ef043608ac6248bbe80070444021800305b200b410a865f11aa036c08980b5028e0bf40d9818104010856088804300060b64016821501b6044c3af8146842b23540014111805a000c07cc8d501b6044c0a44003917a000c37040e5920621da01ac0e90292))) (q (ReplayFast.packedGroup 6 0x233e1e68577095e165a0a0c4d1028107061258679004a2af418f81c1027232d2466c1f301ce0532449c4050d21212e43e86051082201c4d648498086053241fccb30296091c490422f8aee0fec23782ff11fa251c48e822f147e2ec4165896c906319ec08c89ab19662074241800d048e2484512436786ce0662157c517055d1fa628b8908845f11bc17f87db027e24744fe854d19e9087e117821f00191f562c488d28edf0b644608679049633c418f47078a362aac49145198a320f4c24846dd83a61c1a348c5e10fd103e645784db009203e2317c6a71082201c4d688be8c1711bc62745638a0e1aa2280c5cf0fa9083646180eb0d2a083419b44ef941e010c0fd814c89c713bc239815889170a9c3f342778cfe1e2448188a304ee1a9a242c04f117911660ec8710887f23ec4a38c1714ca1b0221ec79311f61e1c54a885e87e7057c0488bcb016a017c33284851071013e35c83af090e013a16fc289051a2d4a140c9371119066e241811d0981013e0018057009e223c140836d06f621ac0ee88c30cfe14344aa889103362e0c16c82a1863a0a0e08e88d4850321ac14088c281470f3405186a4850319fc1c1404f809e22f2034c8310a9d013e424804f00d220fa042c2d90452086c46a895b023a120c4cf80b505422f4a034c36110e22e1428780c703ba29e4140879b0ffa0774042806885031e5c3cd872f0ffa1b7409a416585be086c1118025155902162a4856312d61fdc47189c680d315b431287930f2a1e5c4a388e30e5e04d424c8a7300d1013e027837506f60db4424889111322e9c16c83f3015a335a027c04f10e2143c41f80c703ba021453c87930f2a1e5c3cd89470e7e238c39787fd02fa126409a86250ac615b4221805100d10216424807f84462202034c4110c5d013e41f8b59109201fc27f8223010a220411588bf0a02142c41f81dd02da000c0b286c301021b0429f8549117226843c987950f2e1e6c3c3860b0e5e1ff44498069055209b444c804f0bca290c3db87b50e5215dc5508ab1059e0b5408788f1019626a2027c28304fa013c03c826104ba2a0c09a416589fe08ac45f85010a16077420384e3010a1b0c040853f1172337c40a81650f2e2682136c6950a5633720b2c0fb09fe1cbc0998131006202dc05e848b0642024432c80b1058a335a042c67d0d161adc44c861302ca235203fc83f16b220fc42484591096077431285630ace15b42a289a10f2a1e5c30588e30e5e22e4111888100fe116c21f843d14e602dc06580bd07e6226434586c105060a0414688f280ff07743178085011601fc09a8133016e032c05e80fb04da226434586c1050609ec2f289b484db0b6c13688d488b320fc425883f03ba05b442486250ac6159c2b68bcf08b226843c987950f2e1e1c471869111321a2c11588bf181e0f3424887990cae2ac2348c545117214fc34a82db0a561dbc21a88cd1a36230411586770d22233c45f48cd8c9e1244450c3cd12f9227e53b81f6912722bc44f853f0a8a22e466f88930d6e318c30988810a5613f444c814f0d160cbc36082610526244a449c5451172198c33e86c11a3618ac44988c0913f15ac361845f0d0e33e43e0462f88be1f043df87370df61a1c31748938baa28ea425c8010f3a2682424c057111d14ae2958c6c907f000c43547758cf631da0edc0cd0a1a27043fb81db0dba1dd23e2c71912261f14644405780ae229a407cb8d12591f9e5b18c3a8f8f1f8c23c891c8e0b240c5b187048d63146c3584005800a043a3c6cd1b11191c1646b8c1505e6141c53e46c58f2a235c4c74661851207da137c3d30931015e45b8057000622f443588971185015e001886b117a22dc33084ff0a1e142c28088bd03ba298444c869510e20d4c68388bf019a0be4443877b0ef2236c4cc86f30f2e04d456a89a101060db41bd837d159e22444b282e10d8a09bc19b8881001a09642ff800f00ae0a02362c69506a6318a330c00310d622f445b80cd03ba27043ca872d0fee2b544d083bd1352159c1bd8b670a8a1c940878621859a1f1a2efc5e50f6d16b634485430d8502fe0bc80bf02b1154656b8c37167d12fe178860517e10f56332869f0d3a12fa193cad70212151c5aa879280d7030444e806a85bb203c47340038006231214cc60515e908fe1ea80d1092d06fe55d896e837319fc5918183858e0dec47d8947123a16b461c406386f623ec4a385ab187100b61bd83b7047e067c534893b1595000e00188bc80332e64178401388fa2c02001c8a70032000c0318013005a2244461837b110622e43498871112a1fd41ae8855109a2264440879d0f1a240c16783b514b2254a016c0ef099a11ec25284a3005a11340c1818b0a7a13cc275418385fa253416e40d789fe1dda009c0630006004c0dc888e8027223c00c847b0956000c03181bf024e22441bd82c7118619fc441887101d20a6447d80d7149229d456588990092198432d80fb09460c9c0f7818b0306004a14cc67f058e1dcc41d8b36837f223c26681b991220dec16388c3037e22e20a2c0ef11aa11fc1dd40638532006407783f300c606e4001889106f605140248551029a03ec0e283b70f2623ec4a3830710be212a0a2c299003203bc1f980630372000c448837b028a21c445c8ce9113106e6077847b0946149c01681b909d72bb446a42dd85ba) (q (ReplayFast.packedGroup 6 0x1ddc3b9877911b6141c28b87db128e1bcc3cb88410e6e10b44fe860b1762068c4a987230ec6153448483750c1a2c7c13282a9110e01ec13d42af90d603e444786b9075e000c2b088b709a222e423781b911220fec688867f05a62264117806b0d1a125c3ed8947079e27f43058bb10d82068c2a6862d0f2a042c1578a00892f22dc07c888f0d1a01ac35c83af10d6000c26888b908de1dcc3e7883b05f20bc424886a501aa0b2c28b888111e2123e5b187b6879f0db41fd87db11fa27f430580fb0d7a2ca418c422f87f611bc33f83cf045e1f6c48e89fd0c160b2c166854d0dda3422117c7731076123c17c41418d7a16ca031c6b9075e21ac00186d900c504f646085d713ca07040a0824b16d608bc6594063916e018c45f80f9111e1ae41d7886b0006230c09e8461112104f646081c102822dac024813c88c319fc1bd82c711ce1ddc3b988db0a0e145c47d89470f2e21042e486c1130a2ddc14487b4827b23044f281c1049611845b5813d1965118646085d7038205045b58147045f00f408c81130802093400640638d720ebc43580030ede22fc45b80f9111e1ae41d7886b000619fc1178891037211bc45c84d108c201242f08ac9078e125c0318b22892f15dc16e446181f2223c45f8577115e173c1e682dc845f169c45b86b9075e21ac001822f08c2012434884050cf6046441f446190d6169c45f86b9075e000c45784031062202c45c422f90d622fc33f80f9111e22dc35c83af0006158426d84d1115e22e42e783cd0c5e08bc1fd868d0c0617f43d4841511761cdc23042d38d1626e213bc6650d3a1a7c64384a0847f16e4360420d8d3a0cfa07cc86b05da03e445b822b0d720ebc00184d701de2f042518cc50ade053200dc4451561000616788a304ba096c3c9879711f6217c49b87530eb21b9403680d100a60f64000801a83c719ec20240f981f2228446141bf8d821b0c319842b0bda17ac2a788a308de16da0bdc2cf11f61e1c4a38c1711461b0414a85ed126e18cc3ad882881f305ec44c80f911220b3c33f888f090a158410681bf047e297411588bf0c0a30bc43e8af505520a9c13b883b03c61e543c38a9e847f0b3c33f86b11246071c0e9883b108e23ec3c389470f3a305c45186c1130a0a2442d41bf81f22244435888f090a08340df887114ba233411f417b81f22244447820d064a21ac38385a70cf219fc24285610d62146c49181c703a620ec4238841128e1e7437f87d30d821b0c4c2828d067601b438887ef0e76209c319842b0bd6153c237892b05a62aec0ac80d1092e005c0bd470790d6230433c81bf8cfe21ac24286b10a36248c0e381d31076210447d89470fa61b043618bb10c5a14fc0df88b909a213aa11fc7f5115d06fe388846f037e08fc48440f990d6223c38380f911431b6424240f99182230c435888f090a03e452e87f5909625f23b7c6d911851c1e2d3876e841b0dd444c888f10d6083433cc7f510e108361ba889906f62244435820d118619fc1b682db188222e4242846f01f2228438343ad8cf2092c191433d91ca224214ec2e902be2b3c19e829d04d207a41d681951072070c02f8b79086906960d280a71801298e33c8bb2862f047418b419f83c6067c5348651060d24de167868b126e305a446c94711f606a40d2888d060d1106220886a94bb260444041a3876e0ed404381a28d0f1a1c6134a598cf232922e9c6790ba5290e1708c30947719d465449cd8bb22732386c67b0e1927fe33b89fe9473314c5ae48cf8b9e233a136c35304d9289e2818b3c944b19ec588414189b605024edc38513b5288633c8c908ba7174c66544638cf2118a498c679126120e61a7883880d70b3403549f986ea33a215fc679057d273626989cc8a4b0d3c292411b85ca046a42bc2e110ad27b626c8afe8e9b011c3a649e98d2a323248cc67518f91bf60fc8918833719ec0cd44518cea1bf2126c6790499008e228802293cb19e446049c992663042106c2e106da1a845c2820d0ded26d60e780c70261233626d88cc8d4b285427f867f124621c410c834f0d4a32dc1ce839f13d91a96170867f1246285443884ff03e60d3c50c8a2d0d4a10d24caca6f14da2592466c04911991a9602f8cb70331122602e800c8833145c30186a4830719ec4ca4129858e0dec066867f13ce239457487730ef604a447d89470306018c3d78c390d8212242d88418935b19fc5b18737131e1dcc46d89470f2e2ec422c83b68e0b1c141e788a892b7287c43e42df86f619fc16f87930f2a23ec4a3890314020c2c3608b770a2e256a16fc37b0cfe26141db82df12d50906302824103922bd222cc1c908b111863e08460935320ec42387db128e1e743058bb10d820edc31681d9121125be3ec896d9266263a4b5c1d903ed1fa633f87770d5219545dc8840848304141bd867f185e21f416f82a910761bc447d8755137a0c2c16882408fbf0dec33f8b510fca1f743ef879d1206213c1da83b712a628544f786c11762021c2f287e88ec323c43748761065e0a4c543495b852a1ed24abc1cf018e1ccc49141a38346078a49dc1c9151924de1958927840e090248fc1e9032920e60af8525032514ce066850714411496292853310721a7421a45e98cfe0cac2f489528e671ccc098415b839e1ac208dc11b02b602d2479cacf11a923b633d87eb12b5) (ReplayFast.packedGroup 6 0xb4e1fd85cf0aee0fac0e780c5010e0b4a2e9c37d06fe21f442384650f3a24cc1de8525966a24ea1f5c3cd08de25bc4ce43bb918622bc1f585250956050445b8b970992250c1dd414185c20a0c0a088c085070a0c5314525918619fc457840104462204302887d107621044a388070d8218ac3dd88c113ca092c62885c48a470d2c5d743eb85c2230c457836d16c2230409f88b911da050445b8b97099203d41dd4141909601fa09fc2e106da2d8446085cf0aee0fec111888110fa20ec47e8141027d0a76292829c84ef09dc29143df8cfe07742a289550a0614441fd83df0c5a0fac43c45b9818a1ccc49645b78c3a169200dc52d003516d634f8c8687d7215442688530f3a240c3fe8b5f16c60faa1efc7b712ca1e8c019845d0ad620043fc87030f5a2e041ef841683c70b840f14265843a09922c3c37d06fe294c4e4884712a62d8c5a2860912c914b60e780c514ad006e16483750cfe1e4c3ca8787128e235c481832d13de24344a98877035213b405d801a8a4711ec4c587ff19151426289889889df0dec46f89a0898b0db44d844b9839e0314385422f845e128a24bc0bb1801123e1bf837d1661119643e82a9108e1bc422ac93316690fae13f81f6879f0dec51c43678f6e2c9c3f188f1006602ec3ab42d3826a1d5c39586570fb623f40a084b0810f173c2bb806b06fa0dfc33f8031006607dc5298c1d166a03e4043899283832acc0e042af839e031444483b68547251c47d868b1572217a13dc02717350996298895f045f009c070800c83e70dec0828ac283c70d2c4dd41d397822d3a0e3c47b038314c44af802701c22f820d6c2d91375068e2a28b5a833f139c23a84b082e719fc3b988d7128e2a944ff40878c06021a09ec4650c46115207ccb350fc62b9a043c65718fe1ddc2fe84e90a4101ae3028b7080c7148c296403f81ba0a8a01ac5e1056a22aa016c06301f2223c35c83af10d6000c2b088c30cfe00b4448837b058e239c3bb877311b6235c47d89470f2e210401f85c90d820edc4a981d3038e2d1428e8295103d00b601a886b00921ae41d78003005a135c23385e10d2210a4014806b110a10140e08b6a80d7178443586b9075e000c01684d7034621ac35c83af00060b84035403581f2223c01686b9075e21ac001856103c6021c43880351122239c46b803e806b000c29884d701d212a456381f3158a00d4277814d02260c4c01e8043001a290c10e821900460d9a043c1e3118619fc07c888f010e224416388e70eee1dcc46d85090a3a23ec4a387971082172456589ef0d820edc4a98295035a179409e4087805a021c2c781e3118619fc07c888f10d61ae41d7800309ae08bc45c840115be230413286a909fe24940cf827b113223a40b9877284f70ebc00184d7073e0e744908075008609ec0a6419f875e000c26b892504f6067a132c83b108e251c3ce893317620edc6088cfa83470e7c1ce82b5124201d402189f30295067e56d826482e721dc28e8b45059219fc3c38947065a0cac4f786c1176205cc2f685e9121224344b886dc810f078c461867f01f2223c45f808711220b1c47387770ee6236c284851d11f6251c3cb88410b922b2c4f786c1076e2ddc14a81ad027b074c4b24087917e078c45788c301f2223c43586b9075e000c01684d705fe08bc45c813d0cfe173c1fd819f0a1214740d18b7716561dcc46d89470f2e27bc5d883b5076e021c484422f96e619ec08c8403049632ca0f1c86b0d720ebc001802d09ae0db41ba837b1132224417081e310e22b1407484ee83c722bc1b68375113221ac1bd8891133622e41708b6111820fec07c888f11861ae41d78003005a135c0f1822f09fe2494132827b81da204a132c4d709de197c251422f86fa0dfc1bd8375142a1ddc41d884705960b343ce89330dfe0be460880cf0e72294c67d86e5077a1c8c03e84b902b205e20f1c8af06da0dd444c886b06f622444cd88b905c22d8446083fb01f2223c46186b9075e000c01684d7117e15dc2e7819f09fe142428e81a316ee2c9c03b8a0f0373197c5b441a38b9e15dc41d8847108223f449988070b6630442ef87ba833f28543f4877710760f2c1e882cb059a27443f186e50bfa1edc39184b88217161c201407b80520032016c02d1186018e35c83af10d61b64001403f8f2a1e044268985076e17240438289033d00b643580f9111e1ae41d78003116e018c016803f09b6158403d889100921a4410e800d0226174c0f1883e80d7136c024899b16c2224a01fc5db007e0fac5fd402d915e19fc07c888f116e1ae41d7886b00061584016807b112201ac32a84c505e221c43b988db03e61f6c4a38797027a169c5d88403106222e41fd860b13fa068c07d836d0296094c18c407b8cfe0dec16388e7098a1dcc46d88fb128e1e5c2e486c30d820a540d1406b805a22bc33f80f9111e22dc35c83af10d6000c448813d0b4e100c41888b908de0fec11782d300d61a3464f88990a2e01ec3ed8947079e182c4fe86c10a9a16d4085407b81f2223c45b86b9075e21ac001877310760be417886a501aa1f8c2478880805b22bc33f80f9111e018c45b86b9075e21ac00185611a2201ec09e889111ce236c1138797005a220203dc8b701f2223c35c83af10d6000c26888b908de344433f80630b1e15841fd81b9055e19542be857f05e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd437840f9805a230c33f822b111e279c2838517135226b4177400585fe021c46188af005a0db41ba889905c203e4255867b050622dc5cb810b117a0774115888f025221c400288810432182c5f48c7a800b07741be837f05be0f7c4238953142a2d8c14684450a061ca42458ad111ee00141b343df83ba1e743818b5f026a04cc154849685bf0df41bf803314a61c641468455108d0a364a98a150a060902141c02d0456223c17789e70a2e141c06682a30e5a0a0c0198a7a85070df41bf82de81f3021c2008adf118222bc01688b906fa0dfc2c788c3051a0eec44783df05de0fec1be83eb0832040c49985250e060fac5c080f882071f944238a15033e0a0a07cc37d0f3a1c0c1de81330552294c07c810288330fac1fd837d006200cc52980f90206123c478877308ee2a4207cc7e30cfe15fc17880f911b611d4420828287d72ce40198586877708ac043428d805a230c237822b111e0a34177c22711010a364f385170a0e03341be837f0cfe0a34151872d026a076416fc965131e24445b142a3819a1c12146c37d06fe00c40198a5312ca263c3f1857d15cd0a0e4a98a1516c61114290427784320d3c0cc88390911090630486010f79042e23d810b00c604fe34e87fe8217132423d8b0b021609da065c50708e2270a043c8c3005a22fc04388bd03ba032c448829909de2972065c087117a230c45f802d0d720ebc065889906ea04fc33d8141116e0904441888f10e203cc04241418cfe0e0c016413f9186032c44c8375005a021c09f88bc819700b404388bd03ba230c45f867f115e032c141888310e2050445b81e3111e0edc4a58794828300b444b8141111d0a0e0658087117a230c016813f834622e2065c2e1005a021c45e81dd117e230c35c83af06da032c070888f00ae174c23d8881025221c410c8be9062e2e8a094c67b15ee16e429f80fb098e0eb420140e1845223b2065c36d005a22bc04388bd118622fc09388b909c22df409f848510e2223c45b85d31102023e30582190a6e017c63a80e0810f22fc461802d0ac2021c44c8375011e22dc120888f0196224416781c7137a22e45cb84c9054604a20e3c3750cfe1e0447d87830f12240c3c9884f065a2ddc4a98a1514b627bc2768c72819700b446188bf010e2264120888f0ac2023c45b86b9075e071c065424186ea19fc12040cb9186021c44c8375117e19fc01680cb111e090600d82c9073e08fe6308a71076a07640fb828d050e2fac36040cb917222fc2b080871132023c45b88c306ea19fc45783af05b2088c4a2888106d2181443e8c2f0a6203cc41d88411782251c40384a7045227bc06586c0838f0b644a2867b08f613240428b4f01ea038c5f0836881970f1c1fa85990f76152c21b85791539023e46183750cfe22bc01683cd0dd61a3404788910196071c0e481d9047e24144c286030bfa1e4c4b28947176205ea11fc3750cfe08fc0bd883b10fa10645bb81f70dde0a243f7854f13b5071e16783750cfe2bd41db86030879032e1e6868d0dd60dd408287df0196090453882de811f22bc1e688c306ea19fc016808f111e006c1cf8a61115229c41da81d9109a227a047c08f05b2230c457802d06ea071c53883b7076a076411f8283118108fe33f85770b9e212c0fb8bb112822d920e3c795120621f403f408f85b2230c457802d079a1bac438868d06ea049c45c846f193e13fc0658a71076e0ed40e281d9054a071c46089e514c6092c2eb88d1037629345db804b011e06420e3c67f0b9e212c1fd81f70c620a2411f40cb88de19fc3c987950f0e251c47189030af627bc36082ef10fa153405e80cb0ec104a65a7879314b621c2043c561118622fc457802d010e22441bd81c7111e0f3c16388b9025222dc5cb84c905a729245914129825211820e3c8910ac2230c45f807f06f600b433f887d053230bc41d81c903b20a9c4a3806d067627bc36088270fde071c12086330856153a0e3c87d1082201c096c6050f75021e45f88c3115e00b41dd888f05a6021c1578871025a22dc264839f038e22021cfc87d185e211c15384650f3a2a22096c02d11860abc43880cd025a256c440412d879a279c45484ff0f2a261c0ca4087917e0b4c1dd888f05c2230c016836d0ba6220404388c1075a086408e8ba2810f00b446188bf0776223c2e9888106da0b4c33d84ab0ac222bc2d38403073e22dc5cb84c9098603ec08e808710e20864640860a810f03140e7808702590e7e45f802d0ba6220433f83cd13ce0334688862f11521a3427f851710e217f43968195164e071454942d3805a0eec44788c3115e22e420083eb116e0b4c15788710a620e7c46085df1102092c2eb81950b8a18f40f445df90fa30bc41d82a708ca251c5ab439f805a22e41f588b705a60abc43885310aee173c0358881032a07142ef419584320d3c15c85eb0c160e7c1ce807508d6016c01d85e90329182e1a782e1143228b421a45eb84320d3c02f8195044a17a60af800c8bbf19fc1db89b10e2a1e542a5862d11ae12bc59a87bb0c061eda169c02d11720fac45b82e1024e0db42e9888105a623041d680fb0376177c438834f0a6228645168335086a099c02f891e8bbf073c062813116321cb2169c02d0ba622041b683eb116e0b842b082d310e20d3c2988a19043228b421a805f044a038600680e11795) (q (ReplayFast.packedGroup 6 0x2f646188b908de00b42b0867f175221c45d7834b06ba2264440837510fa30bc153883b108e21041548787128e1e7438187d313de0edc538854b08b21c6430787f3105203d40ab82d7181e02f40df86870a2e265207ac46f065e0ccc1308b4d1515038e4e1892b05aa2d32054c37b16b6268429f87930f2a130447d890301f62164183403386fa0dfc0ee8032814f04142a28264811b01f40be406986a603dc00582e9015a02ac33784c10b1a10cc2fb855d03860cfa033c15902e9018602788988067031428a892d182a211c3ca89330dfe0ef417a807d060100c649680c5143d00161a5834910d900060168001111e001444c8375028222f467589a0800b00b40028001006601a401888810d2a318c04e8619111e1a842438c6704d214e429a82b9050a089403082af183a01dc1bf837d03ed00c60168127000a00c4000803300d2019c34a8487111e1a8435c808d1a0e149c04e8c670c2e160c2ee822d043a1694157800d093a127c1bd877511210236000888f04ea00b40938005006200cc0348067117a077424386a109de2244042836d13620abc29f887118ce09b2042c47b05c219ec49f8695066e085c2fb829f013a163410886b70646191457284bb0b89019e34a847b0a5e132421c86b70942009c227861f0c2e1554412852b01ed00ce0168001111e22bc00283af006622641ba868b0592050445e81dd13421e4c3cb8787128e1cbc19688a314ce1b0c5c0854300ce02144408363055e21c2042c27504ba0d940b686e880cf02ec0538130806700140168001111e0d4c43882af028200cc00283510d2a00c4034847b0d720db41bd88910cf60b84510893f0ffe100c2c28067023a29fa033c2e10cf60c8c263821100cd00ce000888f005a00141a98871018a073c1a88881006212ac45788bf05f21dec3bc88db13321be447587970db222f427789a1183a04c4448836d06fa0aa407d82e1075a0694460817504f21eea000c97d010a2264345800100d2067c448837b006211ec0a088bd115e00b405487930f2e251c3d686c30a8600ca042c00100d20b6c4a2400184560002034c141090a22da000c00506c221c41a68899170a00b44578141117a077401886b9075e22fc0008a790f261e5c3cd872f0f5a1ff454c806900662242034c67b010a02dc07a80e30262003407d881c80671a2c4a386c10d8623ec0bd8c1710be173c5d885b10c5a08ec07e810a800300141b0887106be22041a68899170a00b44d987970e5e1e544718793128e1e1c45f81cf0d1600c425588af116e0f3406389b5026a1254019865708e60cac19688cf14be000412d81a48063001401688b90062226402786d91179013e1ba8102806300c401688b9000a1a8434a8141117a013c0ee8545116e01a468384ff18ce159c400879d14f200b40ee85450ace200437f836d06f622441708339029e05dc0628281111d01a60a088bd005a00c445788b9080200141a6835106a6223c440887102aa224456f88c107f601a40948a7880d3151404683fb018a07741bf837d00d20be2046c1dd00660aa422e805103aa02343fd40698a8a1dcc3bd87db128e1ff425889170c9e217202bc34d033d00c645c802d028222f40ee89351172050445e8545005a0774141888f136200b400288af117222fc141888f028222f40ee82d30d720ebc02b86a106da0dec448803119ce2202018c8af117e0dec44882e106da00b4093800511720a0c4478141117a07741698695067206ec1d688c10b9e15dc35c83af00ae013c27086a104ea00c44388c67037201a2169c353006221c2151cbe904ed0a0e45c8005028222f402788b705020d341b0889913f221c2140c545005a067c57d889084cb1e144de828115f9067e16c894482831b6400241298f261f6c4a38bc682172904470841482072d64527408785d20032018c545018a1dfc17c80310ef61de44cc87fd11d604c421d8a990ad603fc19084130822165a034c2e10d2a14e41a989e90d6e0cdc0dd85f104220c8a002c08705de01a42558005112200b44618087020622dc5cb83bb111e042c26484ef1179042e163837b05a502a601689a1076e22f40e780a882070dec01688c30456223c16389e713ba141c46d879701f319fc1c183b7076a07240ec82a706761c643f782410a9e22c2054c87109922d3a034c00511220dec01688c3010e22e40828ac3079e219a002c08705de230c1dd888f010e02a42558005115e01a445b8b9701f221c408581031131042e016801b134222f426482648207021c45788c3000a02a425583bb111e01a445b802d01f221c41168abd172e19ec093813f021622f40ee89a116b61e543cb853f0a86240c3978953142a2d8c5c0844509fe1edc3f18bdb107a321c05b89e281f3230c1dd888f005a021c054867b000a14b44418899117a0b840854069805a05044f385070a2e0a8c3ca884d076e0ed44f781c903b20a9c03440a9917222bc043840115be23041fd802d000a163c461867f01f20eec44781a3020604a414183b7076a07240ec828d109a214c42889030f621d444a98a15088a067c29085e70bca02a40fb428d976207da141c67f0f261e544a3890313de1b044a98a150a9618b464941298cfe073c06283b70f261e544a38903182a1b044a98b450a3a3112081c1a3055e040c3ce8933076e0ed40e481d9054e) (ReplayFast.packedGroup 6 0xcc44788bd005a073c0628a571132006c0078001080e09d417c8887055e1dec15482a706da0dfc3fe80850df622e402bc7bf00c5009e00f8033111e22f401681cf018a295c44c801b001e000420381270d720d4444082f9110e0abc3bd82a9054e0dfc3fe86fb0f7e015c03186b3004d018e2a2856b0876117a013c2e10d2a121c45c8b9700c619ec2518027126201a202bc02d039e031444382a9054e0abc1bf87110c1e0be43bd87fd0df2266452b801b0002101c2658b39153204c445c803701fe014c0334033917a00b40e7816d003600cc02b819e80c7121c45c8b970cf624fa02bc2d9117a003c00d8487000200b45c2834d076e22643c9868b009e251c45c8b970cf61b0c29f819b0982047c0b3879100ae0274357866f0b1600346698cac80af2c2c13d83e118de25a2019c00f0036000426588b913f2015c44c40318d2a0d3435b401f8db2003a00dc00f114222da007c001005a230c00f848700c622f400783e7003622441bd81f3134222e45cb8795099631c448184ff01521ab432e85fb13f5006e461800f005a018c45e81dd003e0004019888f0062068c1db8883003621c404788988063023400f8001001e0f9c461802d00c622f40ee867f06ea22640188871011e15144aa84ff01fa12a2047c2e1090e22e45cb867b18e2307c09f8c98806300cc447802d00c6230c01888bc811b230c007802d00c622f40ee801f0cfe000426588b90a8a2df44aa887109fe0f9c116821d17d22f5c00640338456003e0168063117a230c45f808d111e13bc06588911102003c01981a316b622e429f821903362e8a019c00f005a230c046888f0196220400f8063117a13bc448836d06ea00cc44c808f10e1003e01688c3011a223c0658881003e018c45e84ef1122077433f8001024e0ebc26588b90a8a068c5be804f12aa0dfc1be8871113213fc10c834f017a0b845f480f500be00340cb8199001e057410180771666294c42387e30ef90236461802d00c622f40ee808d11220a6403f408d8206220404688c300c622f400f802d0d7203dc44189a110e21e4c0798947043e22543ba88b8820702344618063117a007c35c887d1076251c0cf80f7112a22e446a82fb0ee903de4618063117a007c1b683751132078c4388b7d01c222e2046c063117a007c000802d099622e404681f31121023600f8063117a230c00084cb11722df443880f305b20234440835d043e03d603188bd11862df44388545005a077433f8127075e255402784ff07e62262046c063117a230c00f8001099622e45be887110fa20ec4a381e3149e2262031c0f5111e000400f808d01f213542ed880501ee184403140f989aa19a42c18063119503d600f8001011a0f9c07a8847126603e443889d501fb08745f440f9805a031417c40f7919611fc11940f5803e000404683e71186135450a895309fe17ec55b88ca811b158400f84871186000401686b9075e22fc046888f0196220407a889106f60b1c25c887101ee226400d81c7076e0ed45388c3903b2198207bc53109aa08641a78be913aa20cc1f4829d001903d601688bf1186023444780cb1102000400f84d50cfe03d4157887101ee226400d82c9047d03de298808f04320e745f481e904ed03d601688bf1186023444780cb1102000400f84d506da0dd41bf837d1132023c4388c1d005a032c4408871057200042f08467018a2264170867f024e1ae41d781f700ee038c4238855142a254c27f85fb0c9618ac35f853f0ae607fc0da81b300e60eb431f82690419038e49982f88197174c1cf408d917e01fc4618001003e1354016887d1076251c046889106f60a644f781c5039e14fc438846718410236461887d108e1e74000801f09aa00b404683b7039e074c438408d85b2230c43e8841100e181400f800109aa0db40cf8b61118215dc46a82fb0b3211fc4b0401f9186007c45b80e30456223c177802d0cfe033406589e70a2e1b141db83b50392023424540e38456223c177802d019a038c0ec82a9110d038e016837d06fe19fc38c8533131e09044c1408d92da211a00fc8b7090a22fc45b88c30cfe0004016801f111e03344ad85e101c622e4267808d11220dec41788e502021dcc46d8173128e1e5c4608bb1130a25ac1db408d81c622e401680cd12b60004233867f08c62304046815b10e203dc1db83b501ea07240ec8899146e0a3207bc6c5005903d6440802d0cfe0edc1da81c5039207640ca828d09fe265a046c02d019a256c44082b90002178433f86b906da0dd41bf837d1132023443880bd069e286402f8623050a192c133863e811b03340e789230a36211c3ce89330dfe0ef404682f481c700b4066895b1102158423783cf1a22279c448887109fe25bc4ce83c7027a02f4071889914c2006c48682c9039207641da877303ee1e1c14388a281c7182c0ca839d03d102f61b683750c16226200fc8b7117e230c05e84ab01ea007c448807f005a19fc14c887d185e0a9c0e481d908b220ec42388410e32251c3ce87d310521b0407c842b0a0e11c4319857712560b4455d8b4d01ed007e07a8001099e12ac45b8467117e00b400f88c10aee056c4388523113201fc33f802d10fa30bc15388470f3a0edc07c84590a0e11c407140f787b21da207ac36d06f60384448401f87fe29ac2ea824d0842109c00683e5003d))) (q (ReplayFast.packedGroup 6 0x193c49c417383ba194432b86a71076211c3ed879d076e2c4c49c838e82cf11ec48c8585001a2fa418b41658d0a1a9c0adcc35108d055600288b70cea067c0f182d901e622645e0868511aa08ac45f860502b6198c34c8697086a14dc0aa857711822d8412586cf133e172a0adc11b000a22dc33a866f0aea055427f85310a6e14a40c486ab117a10d4459884703ba17cc08e879d076e156c64b4155917e2e9425340698da601a20a0c79512b2264456888d70a22140c3408add0f6d01a660c81dd110222444618069111e04f4048813f91be0eda09ec8df16bd02461548c3d055901a600288b703ba1584093806911320dbc34283b70f2a240c115887b117d01a6079816d075e1a6c1a582db11aa08ac034815f116622fc1b680910c0a0edc27f8b20826b22dc07d810511722e5c264855681eb19d412383a70645029e10c8acf1745001600080051189023605383b6800b023406381cf000a0edc3ca86d30daa03d2094c17d088e1aaa046c6d30119040e285826e811b230c081808c823f0e8418d410381f2040c461410b92161a9a081c8710696001444c8685070603fe0008c1a81f32ebc43840f783ba306a07ac8c310d222f2002c0050139032e2c6866e806f020c01b4005800a02f636988c2800b000400288c48153020c3ab40a7982a1e52047c1a118590016002808d8daa223c44b88bc800b023c333836d000a19f432d812716c20c6c04680a7080a08dc24388c109be22e445e850d0d5220ec12a825304561b9c47e88bf12c622ba053c6670cb60a82002c00511320dbc448408f811e027600088c4811f001444c836f06da224433a88990d0a049c04688bd03ba14344aa86a90a7e20ec42086d10fb61f4c32186410c76230433a82d9090e038418e88b909be101407d846f096a12441fd83c7084222ba046c00100cd021615a8a1680cf158460d404f823a1d12019c51700c500161b680050002073c0424005811a146c063804f000a0a2c154808d0a360c940478067035600ca047c28b0a36031c42386ff02ee05f40d382790e22183c2718764811b00041b6808580c20044034c8f310e1019e01687e700c718243564061869621c202ac6d10ce622e2008c69b118900161b6800500aa1e54008828b077901560638054802300440024059834e01f41c740558a361cfc48181771246053c33e87011101004628d80c70022013e1de879511c6240c4e389228023146c063804f108e210438186ff0fa604d40be8499010600442218058809f146c06389230d5a271c3ec87030dfe04d40be80830022111c02c403392ae193c4ae4005800a0592016c6830ac5009e16a825d1145007e14a86c0803713fc62a401395ba035417c400f85b23102000c01b0002007c45f800f0066006c000801f117e0f9c0078c711172004c01388bc8027004c448837b014e00b200fc02d002622441bd800f0d42006c243801f18ce12e4447807f00360004016801311220dec007801f0a5e22f405388b90996121c5cb853910de1a8463384ff14f21e4c3ca88fb128e1cfc257804f118201540be8179016e053c25283c707d20184062888e80c315dc49e88d5016a03ec030859680ab000400d848700262244016837b001e14bc45e80a71172132c3508c6714f21e4c47d8947009e2304028805300aa00c4328878c80630c14183823d0476271200fc01311220dec016801b090e000400f88bd014e22e45cb84cb094602dc0188c33111d00c6000801b090e004c448802d06f6007c45e80a71172132c0078031072a21c453c879311f6251c02788c10aee1e542578b0b07c231bc35b85fb078e1662030c307061619442d5404f91722e5c3704031802622441bd801b090e003c350802d0062223c02784b918cd013e00988910062223c163837b005a006c2438001003e22f40f9883d11722e5c05b89d88063004c448837b005a006c243800f00020d3444c868b059e00c404e852f0d5e1ad445e81f3134222e45cb8793099623ec3c3894710be228c36086c301f60964315853f009e17e2018c013112200b400d8487000200c445e81f311722e5c26582fb0945013e32e84c08063006c0098891001e0d3444c82cf06c221c41bd802d14b61e4c47d89bd11720bec21c40138036003c000801300622204313804f00c225e404e40578bb62012027c013001e00c44408231111e00b41b1835110e214b444c40318002003c00d801300620184019c527013a185c4bc40318002003c00d8013006231c404e86b512f100c6019888f005a0004007801b002600c445e81dd080e22e4027889906a621c40628c1d05f20abc15482a70ef60dfc37d87fd00ad00ce00d8033033d01860168001001e006c0098031117a31c468388b90d2a0182019c02d024e0004007801b002600c41f3861b0bb6201417d8583013a3032018c3e70a5e009e26a80f9119611f430b89fa8027007c45e802d03ba003c350801b090e009c63388710066004c447851311321a5417086b70c2611f45ed8a2d0a7e1312009c02710e2007c01988bd001e1a8400d848718ce000401686b90026226402788b909960e52009c0f30d2a215c018861308fa004c5ed84cb0abd00ce45e802d03ba003c1b083530a12223a013c01b001e1a8401681cf003e00cc44780c514ae226401380631102319404e8a1b06da0aba031c027003e) (q (ReplayFast.packedGroup 6 0x62429b867505b204cc10a802901fa00344598bbd023a01d4202874c826733344fb411187520b64079847f140a129c25281110266047445981890ded04ce07986f705b214c407981891166044c270411181e611fc253809908d206b40c68084821f19043684105836a048a07ec11b001903de34b8b04813303cc55a867505b21bdc5de8181031609ac0f48bc10452086c25184a7001a22cc08d811d0406138404c8095083a0f8412b83130496032c07180e5991e10d2071c69909f9032e2ad84f50866032a070c8090b3502a633a82d9032205ac18e831f140a0944129809e814f301c31a408d86ee0a9c1da4083816e0852034c2e5145d019e27f80e480b3240c49740378da600dc46180690446223c02c86d5117a07740a0889901c2023443840598d7203dc1b688c3006e01a433a8223111e0bfc00288b70d72049c02c86670cca19f434d86990d2e226421a837106e6019c45e8083016e031406480bb158221c429b84a7190e0f841f788bf09c212ac18e80a9023a2f24542800c810700dc13a8223111e016434d80fd11310166461803700d2088c44782ff0d721b5445e8083018a145460a81050f2a0ef414580a7108e2164179877b0df20c0402c8834814f031407140838daa22f41b688c3006e01a433a8223111e09d443880e111321a14164837106e6029c45c813d019202ec08788770a22140c178877b11b626643fe8797077a07dc13f853f0da218ec4608083139604cc2568110821f230c01b80690cea09d441d8847108a1e7438187fd077a07dc041808b04fe04cc2b6853f0a8212b428886d1123a18ec4e588c0814f00dc03486d510e2038444c837306e2230c34288bd0446223c17f8005116e1ae409384ab014e032405d80a910ee1a9c27f85110a0617ec0bc88bf17920c8423c8110815302ec13a8847108a1e7438187fd077a07dc04181330116043c13f856d0e4a139c3f68552814f00dc111888f04ea03f2034c0371122029c034869b11320dbc0a08980814f1ae407b4069912200dc0348223027e223a034c891118601a445e80370446223c1b7889906da02a406280a710e102a616388e511b61e5c42083bd01520ab2034c037000a22dc4488223111e0dbc44c836d026a0154062887100d215c40e0408d818a1454046414199d60eda07ec37306e20b2407e413d86e60dc4164803704ea03f643f80a903ed03861d0869b014f0d3c05340698a62086415140378da6038445c806910e2220400288b7006e0bfc35c83af024e230c09e888f01fa306a09ec675033e2abc1b48bdf08a206ec3f88bc104e617dc48c4131990e16da090c24b193903f606281cf0a2a03f460a814112a1038603480370da6230c43881cf1102001445b82ff0d720ebc60d851501c2223c0628c15011a1e541de82a9054e04141c781a7106a1d0437c88db108a304a082c87712222432070c19f06d20e840704091818a0b1c39840378da600da02ac2c715e500de03480051102224443888c3039e00dc44780c511ce02443bd88bd133204d40984037918604f445f88810c0a01a44388891183214543568847108a1e743fe8a7906da0dbc44c869b006e2304338863b0da214fc48d4037912201a444088c3027a22fc60c88710c0a145435688470f3a29e41b78899039e256415382a915ae1bec3df836d108a1ff442088070e060a9400281270b4e15dc0aa815b00aa04145718133018600da02ac8af05b61a6c45b88b9172e19cc265866f02ca015426086390242163410b833e82cb14fc364856908ae117c32584370bde18a20adc6050a2a2c5a0aac5cd0b2904f6440806910e2230c448822b111e3064048c0c511ca236c3cb813d012229e20a0c1dd02f605ca07ec165028101a6369888100d20bfc35c88c302aa223c07e88bf02b6181400288b709fe14c429b85290ed622f421a87950fee07740b285e316be0edc25f86ad05520a9c1c781a7035e194432a86571076211c42084f10ad224cc4038b35154e16620adc0691102230c0aa888f01fa22fc30282ff0d7230640ee8165028222e40ad877b11b6264c4cc87fd0f2e21045af83b70d4e2d8c35682a9054e0e3c0d786830a2206ac39b87c1026615ac209845e82b707743028005116e0bc45b782f902b6195416588471082211405b80c905520a9c3ce8703100e1ff459883b70b3216540d581af078e12a426581330ad6104c457415b8c0a2dbc59a88470f3a1db41de83b504fa0a4449d40fd80d2220400288b702b6065433286990d2e321c07e84a682b7001445b88c302aa223c27f8531117a059c44c815b10ed06560348881118605544478005116e049c60c856103ba059c44c868502ca17ec3008179117205ec5af8ad10f2a235c4818add168505ee304860105921a1415482a7167623a44aa877311b6140c3c38797153e25920bcc22d157a19d423d8c71144219bc3ff84030b0a00345f48bd1181a15646434167800a22dc4618155111e08b40ee82ff0d720c940b388b902821804304817316be2b443ca88d712062b740bac7b70d062d0a0b9c6090c02077415482a7167605cc3b9877b11b61f6c4cc87fd0f2e15ac2b383b70a060e3c39b81ab0f8212dc099840d08bd05ce0ee82f1166a19443db850312a905060ee817302822d7a0b9c1dd05520a9c0b982f10ee6236c3ed879710820edc3538b13071e) (ReplayFast.packedGroup 6 0x2be00e88af030a22e4024800b04ee2dd41728113111e22dc2e8875d118a1d1c1a6814304f202dc06c80ad118621c462c87d91266243444c8391068e218200ec18d080e064400e815b023219ec386875d06a6207444c87470296050c14e80b7004a22dc0758cb7157a0034476888f10e2174418480af17a20db41cc82c90a1e231403b823f0a7e0bdc34584e50ee61dec3c38947121e0cb4363849902a218b431883c912c900760c6835d01f6044c00e88b907f6291445f8123116e0a2c09c800d0432220436b8137118904e61a48225110200740c6835d01f622e40898a45117e048c45b828b07f604de07987dd095e04b41a5412387f627f45e18b2e803b007409187470e8607e4503835d026e09440f881fd0226063445c88d510e2223c09c8a0f0fd62af403d822d094a0ca445f413987f6101c5c183ab116e177410a401d86ba044c203818d003a010c09c8a07157a22e40068a0f043a197c45f8bbf0651048e146814d0dae063401280b706ba045c28f811301f60bfc45c88d5001a23141fd888f040a0874455854501e622fc2e687dd0fc215dc4ba84af0ea216545f785b30bca18c409182cd03c90d763ae874706a6052c146875d0e8e0d4c0a18025157a174446288b9080e0b4c01f8219043a1d9c44088bf06da04f41a5435384a6010c503831886a325dc457434d80920a640a5427988120cca0a3c74704f226240a3434b8db6230a1a4c6d711890a9627982a4866700fc45b420392fe226445c87d111850636101818c865f07ec0f680748027240c009802c864b0aa415386f086470a6450440898112159a18bc04909b20532044c0890ac905d608f85fd11ae12bc48182f114aa2c340ba427b838209ea185c50d019a2cb4328889d138d0c2633d8a07141a288a183c6050d5909de06d811304ed046e08980d90a76046c03a42fd8226291217dc2d919910be6365864a85eb14543bb42af89ee0aba05cc153017205da06fc35501bd0bce1ed87a30f6d01160bc892500890ba661188b685bf08340e0899f0801073e27c84fb0cdd069e0e381cf034d0b5e2138425089210d20b2c68502c90266345809881c71a2c0714131885e04c2042c06f01090a0e2f0828284cb134c13242d58db60272169c56109b90b462b084de8403158410042cb8ac214f215fc56109c10abe2b0855c854b15842ad41fb83f622f20f6c1ed11790a8e2b788bc83fb07f445e42a18ae222f214ec4d111790a6626d88bc852311ac45e428d8dbe22f2145c4d711790a1e26a88bc813b1b4c04e41a7837207240d34283858227aa04ec09d114d09362b6856701162cea118c3850461023e0478b8e831b09340c6428185921dda0c7c2c90d0a06640c784ff146509fe089845084fb0b94621427b93ca2f9a088c2cf022109e60fc8848828b13340a2427785b21d7437e8747140e274c0a1426f83820b044eb8a0702a909b6226844b085109960e4814084b306dc0d5413f804e04fa128c65f0cda1d1c0fc8397141d056e0ad819116e5093e0f58338849b05540218a068497262409d42498fb623f454d424588f606e4337401f803e1722017c1eb00ea00bc1e242418a9229a42b3423f8cf626ac08c84d119e508f62f0846906f1024e33f80928467194432b886482ab0554460412182422302118c43f118108865ec88c0843f1f54460421794c62302108cb611181083656f88c084070afc46041ff993623020fbccc3118107ce12688c083d3273446041e394b223020eeca251181076631b88c083ab2a5c46041d3849223020e7c245118107261ff88c0838f162446041c1849623020dfc5bf118106ee33888c0837319dc46041b38bb223020d7c5a70be906b62d3824e8357171446041a98b8623020d3c5c7118106962e088c0834718ec46041a18b7a23020cdc5a711f1065e2c088c0832b169c20241918b4e100a0c6c8d1118106160248119030a1d743a34189947a23920c2c4d314050606164801882f70d141c88c4c82f311ec26684a281272cd404941738d16259a0b5c1510659059e287882c82cb0cb449486a682b70124266867b0232102a016cb63006600b43db4003890212f44c58559000505562eb8c9b16c105062418115098504fe345832d114605440a98836827b2e2444a4133912a2134481892c824b258c47f87ba8247206c17b83cb07a21dcc55f8bd4821b0c2418281ab0219047e63f88ef0caa273a08ec68b0f710446342891c81fb074457b40f78d3a16d2079c545096d039633a811e81c70e2419681a90d85028e30280a28197075c1de40a98cea0c6c4eb8a0481330e1c19582930d81024e5b18b42809f0b640274045824a0522011c0f301ee008c5e084a6804719d416c80f301ee008c110859f00f611fc07e402381e60b6417e867501ee008c1f0804500f62ef404c8bc10236128c2d080750996136420f84d50836024c12582510196027c0c288b301c60c4c0724093863e095c0dd8092808b0f8433a82d901e6002c3f5820b02660ea4502831f08f6126c0228122804703cc16c802905fa0d2c07b802307ea10bc2248099015103f62538c95195619ba07bcbc1035a062429b85290a6219d416c80f3045604f4005811b086a22cc34b80f7023a19bc06585f30da2044424e80fc827b19d416c84350d2e19bc2c588d2826b1aa4356868510e903f607984a5035a)))) (q (q (ReplayFast.packedGroup 6 0x20c17b40378d161dcc3bd8787128e1ebc45186c704b609844898a410796105a011c9e5057610041068234803b000401b88c4801f223c0db89e5038221ac45b82e9000a229c13d826f058222640ff8257176e0554164831f0056012c1b6839b01f60bdc03b88c50ee61dec3458787128e2664196832b025e067412d82610e3220a431986c080130024005c1c1036e0192004c009003a229c00588990002231400784ab032a00ec04f807b115e01242f08065048e008c44782c900b201bc1d48a3b01a22af41258871014e27b445b40a798b2034c44e40598bc20ad403a80590d45008e03d88af0bc2019412182470012002c00784ab032a00ec00e88a70002231433a82fb05b2008c15a807511aa08a4234823d02260fdc17c831c80f7002404f800b001e12ac0ca803b117e220444c840707f601ec11b824312c6205c3d889f1014e223c01188b705a6202a011c2d9003a229c00088c505f619d401f80230452067c5e0800d06d2044c459868f02d219bc219819a814f258c40b87b1102212bc40c89330b9e0fec2bb82c90f762fbc17b86070bfe14143de86f504ba082203dc4070012027c005800f0956065401d88bf110200744538001118a19d413e8065014e0b8c55e807b004a02f465982d30f9213fc36988c3025a202409a40bd8cce12ac33a80fb022e0c4409188b70f920a9408740a7803a229c00088c50cea09f400784ab032a002404f800b007622fc440889914760c7c18d807701f60db446a888f014e181405e40a78592173c1fd81250f76200c3c387db160e12d425b82950c9e151c50880a6813f0074034c0ff114d019600e88a70002231448a8a3b140a2af418c8bb7022e0ad201dc0db0076036458e80db048e0cbc2ee821d003a229c00088c5147601a402182c305220c4c11682f9013e32ec30e80648077177400e88a70002231458e8a3b00d201bc01d40db803a229c00088c50cea09f452240d98bba087444c801d114e00044628675001e12ac58e8a3b00d201bc02182c3062608ac65d888f148a0364169803f1166050c0b4809b039e167417c40d9997621c40a58149013602dc19982f90a1e17ec30d8c03118501a600e88a70002231433a82fd0639002e440801d114e0004462800f09560b8422880e5001628ec07d82370382065403488af0dc6173c1fd8001118a2b84124883b0da621ec461405988d23352005cabd003a229c00088c504fe3464072400980162e8c06c800b003a229c00088c50cea003c00482e5022609fc13e80f514761e9c44c8237038209ac0fd887101b622bc074803f116605a42178227117e0fd44b1898d1022016446140e9801e12ac00e88a70002231433a827d038203641728a3b03f622bc45b82d31016089c45f40db81b2044c00e88a70002231417280f504d621c451d81fb008609fc44c800f116a22dc111888f18b2034c2d740d9801600744538001118a003c5d182e5022609fc51d8899008632ec0a18871016e036c199888f01b216bc62c400b801632ba06cc0e903f607b400080d90d76281446240e981d2000406c8143118a28ec0128abc81d303a400088c50cea04640e0827d195d046600088c50cea0a64457828b116e08640078227044a22fc006811304fa050c11b80b70a0103a609b80d9822632ba068c66d0cbe283a034c029047900f647880d111e900ee11e8469056a0362007c8b9023219ec09c84d3001e06440e0881d133e00340db81e2801f04ec45c8139099a01a4007811b0cf60464263853f007a0b944cf803b048e03a405b80db000222dc4628871111e114444c8949028e200201ec8b9023219ec40e800d1172046433d813b098e00f4007853f117204e42668069023619ec08c881d000222dc4628451140a226465d88711292200411488b7111e034c0a3413b917201a408d867b02322074336846d0906060c0068247045204ec0008b97111e2314438845101a6143c44c85af0925051e499890c827322e433d8139023220740068a13001e046c00086cd118904e645c8139004a1d3a09cc8b9023232c2034c00f117219ec08c829d00d22af40c18247038204dc3af8075069a070c0c88a1c826f010c0fd814a80d322e414e81191945003e45c800f023207dc0ad81370632091c620867b00d22074447800d116e00f409d88710272282c0a4413981a615dc1628351079a173c40d4137917231043718abc8237007445340e98e9e0a7408c8483023602d45e881bd09ee0abc228816881b3168c17c403b85ca060c241824702350086010803a815f19fc5cf401d803a22bc09b81f1015e03a418b40af826e007445788b7015e036465b40af826e07c40c680af148a22fc2bb88d5111e0074457804902a20c8c08b851f02f622641648147189a04e41ad83591186220428686850c0a12320a3ca070626275a09cc137003a22bc0248151022e147c0bd81f1029a0c8c0c28c4d06b6080a09bc0af11aa223c00e88af030a22e44388137113204e445b80d3121a1dec4878c59051904e600e88af090e04e406c83328273007445784d9028e091c1414137815e0074457813700f6003409c802509b2051c5a48bde827302bc43888d5003a22bc0248a0b02a204e41a441518eba1d1c0a14139803a22bc0c288b9116e11bc05788d5111e03ec146854518b22bac2594137803a22bc06cc20b0505) (q (ReplayFast.packedGroup 6 0x12a2035c00f11210196345823080b311ec15f405783a627aa027c101111a15240d8404d81de0c5a025c04303d5011e11b840109560432020c6810d061eda017c1b3034d00962a186890c4a0a5c044824103c1008e3ec893313bd00860298051059e04fa00dc94d11a9003e02c828d0042231400d802300b2003c00480251172151401788c30cfe00bc461886b1172065411b822304a609541158881117e181409288af00822ad45c5887080830b44373402f832a22e411b822b06ae22fc12982550452067c37b88b705a202dc1818501115d009602c834b0042231401288990d16006c16c8059061201dc0078023046e088c11588d5110222fc050804f10fa15dc302836d107621044a38717100e299c4f786c10b32150c318862d0de225941eb88f0804b006c16c805907220d040278cd680431b5c02c401b80b21b5c004800f00ca0164011806d116e223c121824710d62314010802500360a34116800d11da11fc16a88c310d622e415f8b9110e22e84117889909fe0a0200dc8c510d601b40108025032222dc1218399062a0c3c189828d045a003423f82d51186006c15f84c70a7e0abc07e8bed0169006e4a788b9118a15141b688c3172227bc438884d003608ba012c5dd00da22dc1f38025140e011c234823d0852132c0ca4025848608b4006806d116e0f9c2ee824711da065411e8b870cba015c12986470845008644788bf004a012c2bb88c5046e0084457828d00de01ac0334021851a0efc462804110e223145c888b9005e11a447683c3004101061a2835911320604440402f818a2e4449688b9108e0c2449982c505ed009644788bf118a22dc1218247046e0a3416a88c300f617840418871018a2e440e8892d1172211c26589330dfe0c040268085078a23b402083e90852243417b80250136226416287cb005d021650383c108d20212041c3b3078a281c02384690042226c11a407b8aee22dc457806b110201bc43883b317d20f141b68a070722016c0c7889880df22bc0c880c5172214540e88af7125a22e45cb853f170620ec4238845098e23f438187fd01f628fc097840d0ad901b636b82d511860a34286886b118a223c06680ae80cf01b4440402380b201ec01188b70012019c037886b05aa223c1c8889911862e74146406b8b9e01aa037c2d5063619d446288c3063203ec447886b0cf622e4592828c80cf01ec011888f00120ba445b806500ce003a036c35910e1019e03382e5157a2edc1628a45115e173445f8577079a206a033cabd0bc22eda011c02300970b54461402380f6223c02c8065001e0024011804b06da281c1cd839100da0a3444080670a2a21c41ac81f500b6066410c8be880cf2204112807700cd01b61c8839b1102281c112807706da13fc146806791320b24462867f10ee20ec3c3894701c60cac52380990d8217b445c806d133e1d8c131800c8097008c440804b0636089455e404b8046220402588990d0a0c64435867b0cea22e4462806706b221c45c8828c80cf197c1e281c5036a041452580670a8a255427f84a3176a0afc20e841f04ad019e32f82a10546128a025c2e106862f9c5f287cc8047223c4358275004622fc033839105c22f9c5f2865b0fae21c406282e117ca196c19f831901f60394462886b0bba2edc12b821d148a00ac055808300960f9c5a4806f050d020e14f8071012e09cc5fe864a80cf008c45f808311722264033836d140e0e6c46289d7051a087415f889502662914426887108fe240c642822e80cf0c6407d8899004622fc04188b9111e09d4350886b0bba2edc12b821d148a2af423f831b0cba19d446280a7115e012c1fd8095078a0a341b582bf01e608bc03387dc814f20141f183e70bf618445da87a5086a031404fc52910e1020e4cf8a448047223c243886b0aee181404188b90cf62f9c44c82c90d0a008c401880d100e1e1c48e89331082243435580c5019202ec27487c70e921ce462b825d0661008e2bb858f04ea1eec2ca88af0b9a2edc01187eb0469020e1468083063203ec1a486050aee1514035895310761f6c4a384b70b522f12041c36d073604f4462407b80b2003c004886b05b22a0446282230456235410d8881117e15dc03d88b7156a067c669847f10e20d041ab889911861a2c30280830d56210442288070ffa16643dd8595078e22bc2e684a500460a1c18d8b831235020e0cf835711862ad44388515051901ee02c88d5133e22e411588bf0446220454088c5001221ac237807b0cb6037c43880c701061bdc056878f11321a2c5ca834a81070d041ab88991186146c3458b9280f7016446a899f117208ac45f800f05b2229418f8a0701f6048c4eb88ae80df07444074037806e21aa032c2c100b3229c004803b803a21aa01bc01d114d008e1cc8a070a3e27d2007c9e50382002443581b7001e088c15c888f003a229c13d826f17c607fc0aa8899115e267c16f831f06da0e6c45c8a4d080222fc05988c503561a2c315828d0a8a0afc3638215109a22dc17488e3134d003e0e0800f05b2085c46a80ab133e008c4538001118a0484054840080470b6410883bf0ded003e44081b703820024435888f001e0074453827b04de0b0444c88af03fe095c5db8155059200ac025836d073601dc462802308f6267c1468a45001a22fc10781f303aa07741fc862b006e) (ReplayFast.packedGroup 6 0x5e09188bf000604bc461860500122fcc42287fd10821f4c42386ff0f3a20ec3ed87870a2a01ac203804103ae231c01e8899002201cc0a58151005211bc4a4812b002e146429f816b06da0ee436e82a7136d01ce2f0804900e20ad43248b6d00ee28ac4bb407185b6003c2f0804904ae025c03688d5035e01c4039833f033a02c40a1403d8d0a21cc167836f06561c8409b82a7055209740a9803d064901de2148179084501b641180968083000c09188bf025e230c020806a801304bc4538009007501861b786850215002645f81230006229c461806b0082039c00486931782018402684d90316128a030c003114e01ac45f812300821a4c030889906de0b3c30288d91076210440388fb02ca053c07388af0f76052c0db8151028a10040ca81a5046e02d407d830c8013229c461806b0082039c45b850d060e20ec420884511f61e1c3e987fd00da018444c836f059e1a14195825b04c201dc4578049001221cc46a807d11720d4465f407d935e0f4c126400991320b3c1b781c503be07340a681430de20d4400480fb0eaa15dc09c830c80ef1a14051406d918601ac3498041911e239c16388db097e1e5c42085110a062ddc2a84003825e000a00bcaa30a8e2322001c8a7003a230c4538123117e0364435807f00d6223c1638003116e005c2e680410bf617f430182f10ee61dec46d88d711f61be43fe879710822b5c5a387bd0e6e2cfc39e806d076e0db41b782ad1132022c03e801100ee22bc0aa8515017e0c0203bc011168e01ac2e7814b02a205ac29f808300ed010603f888f00d60b1c02085110a2a140c17888db11ae21045bb8076808301fc020888e802f000c45b807f111e01ac163886b023e17f43018175115e136400b84ff0a2a140c068873711320dbc58d87950f022cfc03683b6802f000c0ba811f00fe223c035886b187a22bc2f086030bfa17ec45b806b058e036443b8b470d52226433e815503ae0bc4445877b05e61be406780170601055626c80d10302027c21a815501e617e4325866b08d2056a0bac11f0c0617f403f888f00d60b1c0c685150a0605d461e807682eb180c0ba40778e6e1e543c08b3f00da0edc156836f00ee22640ad80df05cd063608f807f111e01ac61e86030bfa01ac5a38737058e05d43ca87810fee2cfc03683b7179e0ab208fc07f023e223a001c07f111e01ac163850d00060bc446d88410d52193c2c8404180d630f4356400380fe223c035886b031a047c2fe8603187a143403582c711ce2d1c35480410ee61dec46d842d0e6e19343cf88fb11fa1ff43cb8827167e000c03683b706ee0932036c3b100d9000e45788b907fa000c2d98b650c69063628682c7079a1c7c310868d031a180c19082dc831b1ab42c988410c9a26fa068c0d119422b6c0c681ac837715d42bb814b0cdd06360c6815a82d3031c28d83cd120d02d6334866b016a087a0adc0d102b605a403a41b599420c5a0d6c15b02d206b409640cb8f2e21040658a7905520ab20d5c18f049d017e0c0805f025905760c7807482b700440ad815c82d300440b481aa836305440a5816a82bb03440ae8338835b016c03a41ab81660cda02bc0570e8d051e0af8192827f051c09f8434834f071c10941a3870a1e1c4a38099012a009c08e82610dca20820cfc88f06ae11020cac15104b105e6269819482db32840bc40e582da03920cec16d0401066e0b682ca8327064c438419983ce21c202dc05b10e1062e0c5887080bb017443840f181e221c20c7c1f510e106360f78870830f07c44384185868a21c20c1c35510e1039e073887080bf017c43841818a6e21c20b0c16110e105fe0c3887082bb0574438417b82fe21c20afc15f10e105ae36888c482d30e8c462415b874a23120abc5591189055631c88c482a3068c462414b837623120a3c699118904fe34b88c4827b19cc462404f8396013a05ec0d3017904ce287813282771a7c4804139851e249a003c293000d04a628e8128826f0dcc0b54135946a2312099c0c703a205f2098c431026101b6182828900d904be36988c481a3034443840ff813203fc196402f867a223a014c8b9037207a4014802e825b0664438400991321a144bf846f025a0024448412d859e1962092cc8310e1048e14680688027235c009412185660f1208dc1b70351046600088a6822f07ac19a411388f6132c5fa400389a601242f081d90372072400182d681471434051410f94622152084c3e7148a037423f8ad8805f00bc132800c81db03b44b989ed0429041611c871281ff055c3078710819b0b1c4484023819a146c011849880832f245ff8040812f025c12b40a5814a1c7203dc27500f503f615b888081eb0ac4440405b80b62202079c2691101017602e888081d30a14440405f80be2202072c27506d1038e30a888081bf089444040db8432220206cc2b9110103461a788808183239c4b88550817b030451440b384ce2202057c1b904ca07240d9802f0f660032055c14b01560532056c0a711d20a0428180a081530e1409e40a7858e0bd2050c8db10821dcc3c388fb058e19fc1c2887711b2217c2888a9481372fd4634847d08a610d204bc8ab0359018e2888062812b0b3c1c288a281130af4440408586862202041c51515e101ee14f8271053606a2037c8f102121bc2036c1cd03be1c4202cc4a700b2))) (q (ReplayFast.packedGroup 6 0x1840a88011034a08dc1fc85c9161e0db409a4009802e0d24461867f111e06dc00088b70a1a2244030878b000e004c2048897142a1e0445c886b107606e40c38065113206140044011829601840a8811a80171e8c0014009836e30241b681eb0b9208dc48a400185aa002c003803500120bb4008800100b9004601a8010800301d40a5805d00c205440db8001034a06a409f8401099a11ec12281a700f60bac06e8a13094a055c21a803d0bf10046008814b02a206dc03081a500ba01d402982210802021c122400b8016017201ac05d001600d202ec00f00b900e601c80f100b1017602e834b006d01763508037069200d608c80351185013623e818502c201344154035800e00244488035014e0a3201ac89111ce236c42081b700c2254c5b185fb0c1200d4146803911b621043b989470cfe01845a380a119da22642a2805d11720b9c12240018262000203ac109000101ce089800080e3026c000406f948a0002033c97b000101860cb800080bf0f54000405d81ee000202dc74b0001015e1f1800080a708b40004051843a0002022c5db0001000e00183dc807f0fb4000403d8b46000201cc3f1000100d62d2800080431774000401987ce000200bc22b000100264338000800f0bbc00040038b1e00060078021002e224400181190db6014444782c7117e001c2bb8003008a017401088c30cfe1454496892b1076211c420884508da1e1c4a38933100e1ff462d886b000222bc2e78bef001222641c2811d02e60cb431681530032058a004c0450042230c28a80030cfe04640048089010a00f42668009042a036c01f400180a2223c02288c3117e0084001892d108e24cc62d886b1076251c3c38845058e145433f80070aee24ac000805d0012101c01a8899070a0264523811d065a16b431681530e361c7448687090ee20e3437780cf02de05c401c82ab08b61c3a01ac049000604640048089010a178414180df00da22ac0d7800d066a02c445a40079122000c028888f00ae0b1c001804500ba0084004867f0a2a24b441d8847108a23ec3c3894712661ff462d886b006a22641c28095175a04740b9832d172e22e429f8153121a13340578815019e03ec0038207061900d6001811900120224010808501b600d401ecb41117100d600480df189201740018119007e00d401e4051801201fa022c00302321b6c00788c311220084001800900a601fc447806100ce036c01580510332063c022807503d63304059816106690146044806700a2017c07180f301d2016c0bf811680c302b444c405f80a2017c04f8434808b019c0cc818f01ea07ac03a80b3008a03a202ec48700a7005c0104051825a064c02e815f01b6003200cc60300310106083806e80572fb402040218006007e1468118802f002452e802110d601ac45b8061117e0ba400b83cd003d005e03088b700420ba417680171815007e001850d0cfe22fc18589c10bfa1e04426802b0716007a00bc7d91266005a015c8bf00060f4c286867f03b6270439687f7109a023c3e240218006018433f800900fe223c00088a7117e22dc035850d058e014401083cd01be06dc2048a1514021a3464f88b9107621043d587f7109a11b423981b90f0e1f4c12089a51346019c0c380b701fa0db44f786c10a7e18ac110800d022a050c37e84c7005607ac1fc8899082e117407f40518a1a000c45f8021142a2eec4204021915e0124004807f111e01ac163850d114e000c141820b0812285406f800d06a2211c0558933030e034c17b401b90d6061c0da40198a3a0f2c07086aa8013002408c800280130a3445f800300c201c443e88470dfe20ec4a38787001221ac5c8851503a20004453801900d6014445b801b068222641c280b90b5a0084013817d018601cc3768577014a0442028c003117e0184038887d108a1ff442087d3108e1bfc41d894710861454004886b03a219fc30280c70eca05a409981670c4a303c12082330206194c029805108be29443e187bf11e21bec12f810480e7226416781a280e300640018001114e060c07c405780ae230a004c06b001201c446180030a2a19fc354883b128e0004453801900e6086c0758077116e006c01a8bc1068200f445c8bad113101de00c80030002229c03888c3001222fc28a867f0d5220ec4a38073081200a405188ae80e70b0400188bf0c0a01cc45b801b068222640548173117214fc26684ea80e7000c45f8409162a22e41a888af0bc2012445588d501d632fa038c12700060004453801905da067a004c0190006000400488a680c301844614019911e0184461800300d60b1c00c88be80c3000c02bc0010db6229a026c09f09ee064a022c17b06690106078800c807b133410a403b8332057201ac049036625fc18b8b6d0a3e015a001c349000500c616783810061005e447806b05d22392004c1830d25000e45380410012000c09188bf025e005c0eb88af00d6230c3028bf3108e2104422879d100e1ff401a886b1366246c030836d0a7e226400887bb036100d6461860517e6210440388af006a22dc3498bc101ca004416d81bb025616542078598806b18145f988410a2a0f343cc401780760124020812f0012000c09185e1001e005c45b897f01de1a4c026804516da2f04072819d04da0ad401a89ed0022275c3a6819b00e200340d081bf0275) (q (ReplayFast.packedGroup 5 0x844478c1511ca1e5446d8841168e1aa435680070d0218242a8400b8956224400a88af0016001a00ac4ab003e005400d802300dd002e004888f004200ac00e8029058e004c3ca87810fee2b5c0468bcf06761c4439386e5004a0062001c00b000500b64d780028027004c001402b8312000a00cc019021900a63108002802b25dc00a40018afe0002013c46f0005009611d80008047045400a40218a1a000a00fc0490029007606a80028037052400a40118b760002006c3fb0001000e45b800300d2000c006809d1185003600b8009000e0034447806b058e2374065400d802a00040048007000a0044447806b115e003445c83fb187a018c5b18a270181003600080150022064409e847b099a03b40a080510019006600e8008802b000c01b40098006229a002c1190007005c14683490db6000c461888f000e003c2868a15108e24cc00488450ffa20ec4a387870cfe224401082c119c20b1c0938241075e00940028899070a009c19680bd05ed00160008187030a00141e2804b012d00264f3886a8007003c36d88b70006223c44880a71185000e001888f0042033446188910012061444c8385003602841784009800219fc1608187194230241b6806d008607ac44c80d702da064c45c814f021e0202001c88f0006230c43580c5003d000e44780cd000e230c448801501ae002444c81850005002643583850036028400c8008803716b44568b46803302ec06483850cfe02840498add1076211c39c8787009e2a3a00ac0510055000e001803900b20b9c01f8015086a3014037803b028d005602f816103560132001c6db0005002e019800b0059000e001828c8013003c01740039186005c004800300ea22dc44780d30031000e00b8009000621ac447806b012222e2001c8c3002e003c00080090a2a101c00d888f10c621ac44888b703a22b4c01782c7004627044f0864f08e611c43bd88db00aa1e0400a86f910820404099812902ee000c03c87a10f461cd40188158803f24b442389330679006e03980b70012223c00cc349143e24b2004c28d0012230c00c818700920d24204806f12ee02aa00cc127003622da008c04500321364650805b00ce01c2004c0170012230c447889710d5002645b85e10032019c028802b024a0064253847f00dd000600780011836000400f400587260482000c2d5002e230c00488a7000222dc0028119029614344488061111e0b1c01488af0c42001c00987950f021fdc56b808d179e0cec0a881b700221c9c02381a48053224400488a7000222dc002886b118604640038029000222dc44780130fba1e040d98061006a015c09f40358296) (ReplayFast.packedGroup 2 0x5c0078005025e001460d88c31122005405b800b1172000c0048005004e223c00a801d00420b1c457800d064e001c009879510221f743fb808d096a2f3c020871900020094414892b00221a0431a40039172223c4488015003a0084203800711ce1dec46d890f1082000c01640158012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486836 : (runProg 6 (evenMask 217) (s2486836,get4 s2486836 0) p2486836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h59 h60 h64 h82 h84 h92 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2486836 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2762⟩,⟨⟨(R u7 Z339 7),(R (R Z4014 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1101 u18 18) u30 30),(R u121 Z2102 121),(R u57 Z3110 57)⟩,⟨Z499,Z1355,Z2330,Z3337⟩,⟨Z681,Z1564,(R u121 Z2516 121),Z3574⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3820,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u82 Z899 82),Z1865,(R u120 Z2794 120)⟩,⟨⟨Z387,Z4071,Z387,Z387⟩,(R u71 Z1172 71),(R Z2164 u122 122),Z3158⟩,⟨(R Z540 u67 67),(R Z1392 u92 92),Z2351,Z3422⟩,⟨(R u7 Z713 7),Z1592,(R u82 Z2583 82),Z3632⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3876,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1910 37),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z450,(R (R Z4159 u60 60) u124 124),Z450,Z450⟩,(R u120 (R u84 Z1226 84) 120),Z2219,(R (R Z3233 u59 59) u64 64)⟩,⟨Z581,Z1527,Z2383,Z3454⟩,⟨(R u71 Z748 71),(R u128 Z1642 128),Z2641,Z3690⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3948,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1032,(R (R Z2035 u39 39) u56 56),(R u121 Z2938 121)⟩,⟨Z473,(R u121 Z1274 121),(R Z2274 u124 124),(R u128 (R Z3313 u124 124) 128)⟩,⟨Z635,Z1545,Z2435,Z3521⟩,⟨Z779,Z1749,(R u120 (R u84 Z2692 84) 120),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z833 u18 18),Z1819,Z2773⟩,⟨⟨(R u7 Z343 7),Z4026,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),Z2122,(R u57 Z3117 57)⟩,⟨Z512,(R (R Z1365 u28 28) u59 59),Z2339,Z3352⟩,⟨Z688,Z1569,(R u121 Z2529 121),Z3591⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3825,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u84 (R u82 Z904 82) 84),Z1870,Z2804⟩,⟨⟨(R u1 Z401 1),Z4105,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1196,(R Z2169 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z548,Z1467,Z2362,Z3430⟩,⟨(R u7 Z720 7),Z1598,Z2600,Z3652⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3880,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z950 84),(R u101 Z1932 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨Z454,(R u57 Z1242 57),Z2250,(R u128 Z3245 128)⟩,⟨(R Z596 u92 92),Z1531,Z2392,Z3467⟩,⟨Z764,Z1723,Z2645,Z3701⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3955,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1058,(R u120 Z2056 120),(R u121 Z2942 121)⟩,⟨Z479,(R u121 Z1280 121),(R u37 Z2281 37),Z3321⟩,⟨(R Z649 u69 69),Z1550,(R Z2459 u64 64),Z3530⟩,⟨Z788,Z1753,(R u37 Z2710 37),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3786,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),Z1831,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z362 71),(R (R Z4047 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1143 7),(R (R Z2138 u44 44) u58 58),(R u121 Z3136 121)⟩,⟨Z520,Z1379,Z2343,Z3384⟩,⟨Z700,Z1580,Z2553,Z3613⟩⟩,⟨⟨⟨Z156,Z3837,Z156,Z156⟩,(R u82 Z908 82),(R u101 Z1892 101),Z2824⟩,⟨⟨(R u65 Z424 65),Z4112,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,(R (R Z2191 u44 44) u59 59),(R u128 Z3198 128)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1472 u30 30),Z2368,Z3437⟩,⟨Z728,Z1614,Z2613,Z3658⟩⟩,⟨⟨⟨Z261,Z3884,Z261,Z261⟩,(R u84 (R u82 Z997 82) 84),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨Z458,(R u57 Z1250 57),Z2256,Z3263⟩,⟨Z602,Z1535,(R Z2406 u39 39),Z3486⟩,⟨Z771,Z1728,(R (R (R Z2673 u20 20) u56 56) u60 60),Z3708⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z3977 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1070 u69 69),(R u57 Z2070 57),(R u121 Z3036 121)⟩,⟨Z484,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2299,Z3325⟩,⟨Z657,Z1555,(R u128 Z2480 128),Z3546⟩,⟨Z796,Z1758,(R u101 Z2736 101),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 (R u82 Z891 82) 84),(R Z1842 u44 44),Z2788⟩,⟨⟨(R u71 Z368 71),(R (R Z4062 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨Z529,(R Z1388 u92 92),Z2347,Z3390⟩,⟨Z704,Z1585,(R (R Z2566 u18 18) u58 58),Z3617⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3868,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,Z928,(R u37 Z1906 37),(R u120 Z2834 120)⟩,⟨⟨Z441,(R (R Z4144 u60 60) u124 124),Z441,Z441⟩,(R u120 (R u84 Z1221 84) 120),(R Z2196 u59 59),Z3211⟩,⟨Z574,Z1496,Z2374,Z3445⟩,⟨(R u71 Z740 71),(R (R Z1630 u30 30) u64 64),(R Z2619 u59 59),Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3941,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1023,Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z467,(R u121 Z1265 121),Z2264,(R u128 (R u120 Z3304 120) 128)⟩,⟨(R Z625 u5 5),Z1540,Z2420,Z3505⟩,⟨Z775,Z1732,(R u84 Z2683 84),Z3715⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4005,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1092,(R Z2086 u33 33),(R u121 Z3040 121)⟩,⟨Z491,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R u101 Z2320 101),Z3331⟩,⟨(R Z676 u30 30),Z1559,(R u57 Z2493 57),Z3568⟩,⟨Z801,Z1765,Z2748,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,Z809,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2770⟩,⟨⟨(R u7 Z340 7),Z4019,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1102 u18 18) u30 30),(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨Z500,Z1358,Z2332,Z3339⟩,⟨Z682,Z1565,(R u121 Z2519 121),Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 (R u82 Z901 82) 84),Z1867,(R u120 Z2795 120)⟩,⟨⟨(R u1 Z389 1),Z4072,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1175 71),(R Z2166 u122 122),Z3166⟩,⟨(R Z541 u67 67),Z1393,Z2356,Z3424⟩,⟨(R u7 Z714 7),Z1594,(R u82 Z2586 82),Z3635⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3877,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z945 84),(R u37 Z1912 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z451,(R (R Z4165 u60 60) u124 124),Z451,Z451⟩,(R u120 (R u84 Z1227 84) 120),Z2220,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z593 u92 92),Z1528,Z2385,Z3455⟩,⟨(R u71 Z751 71),(R u128 Z1648 128),Z2642,Z3691⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),Z2048,(R u121 Z2939 121)⟩,⟨Z476,(R u121 Z1276 121),(R Z2275 u124 124),Z3318⟩,⟨Z637,Z1546,Z2439,Z3524⟩,⟨Z780,Z1750,Z2700,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z840 65) 82),Z1824,(R Z2774 u56 56)⟩,⟨⟨(R u7 Z344 7),Z4027,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),Z2124,(R u57 Z3118 57)⟩,⟨(R Z514 u3 3),(R (R Z1366 u28 28) u59 59),Z2340,Z3372⟩,⟨Z694,Z1571,(R u121 Z2532 121),Z3593⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u84 (R u82 Z905 82) 84),(R u37 Z1885 37),Z2806⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1204 u20 20) u56 56),Z2170,(R (R Z3183 u30 30) u58 58)⟩,⟨Z551,(R Z1469 u30 30),Z2365,Z3432⟩,⟨(R u7 Z722 7),Z1603,Z2601,Z3653⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3881,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z952 84),(R u101 Z1933 101),(R u120 Z2908 120)⟩,⟨Z455,(R u57 Z1244 57),Z2251,(R u128 Z3246 128)⟩,⟨(R Z597 u92 92),Z1532,Z2394,Z3469⟩,⟨Z765,Z1724,Z2646,Z3703⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z3957 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1060,(R u120 Z2057 120),(R u121 Z2943 121)⟩,⟨Z480,Z1282,(R u37 Z2285 37),Z3322⟩,⟨(R Z651 u69 69),Z1551,(R (R Z2460 u44 44) u64 64),Z3531⟩,⟨Z790,Z1754,(R u37 Z2712 37),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3787,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z851 65),Z1837,(R u120 Z2781 120)⟩,⟨⟨(R u71 Z363 71),Z4057,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1145 7),(R (R Z2140 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨Z522,Z1384,Z2344,Z3385⟩,⟨Z701,Z1581,(R Z2562 u58 58),Z3614⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,(R u82 Z910 82),(R u101 Z1901 101),(R (R Z2829 u39 39) u56 56)⟩,⟨⟨(R u65 Z428 65),Z4133,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1213 84),(R (R Z2193 u44 44) u59 59),(R u128 Z3200 128)⟩,⟨(R (R Z571 u28 28) u44 44),Z1473,Z2370,Z3439⟩,⟨(R u71 Z733 71),(R (R Z1627 u28 28) u30 30),(R Z2615 u59 59),Z3661⟩⟩,⟨⟨⟨Z264,Z3885,Z264,Z264⟩,(R u84 (R u82 Z999 82) 84),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨Z459,(R u57 Z1251 57),Z2258,(R u128 (R u120 Z3292 120) 128)⟩,⟨Z605,Z1536,(R Z2408 u39 39),Z3500⟩,⟨Z772,Z1729,(R u84 Z2677 84),Z3710⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3999,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R u121 Z3037 121)⟩,⟨Z485,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2304 101),Z3326⟩,⟨Z659,Z1556,Z2483,Z3563⟩,⟨Z797,(R Z1760 u97 97),(R u101 Z2738 101),Z3757⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z3793,(R Z61 u18 18),(R Z61 u18 18)⟩,(R u84 (R u82 Z892 82) 84),Z1855,(R u120 Z2790 120)⟩,⟨⟨(R u71 Z369 71),Z4064,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),Z2145,(R u121 Z3144 121)⟩,⟨Z531,(R Z1389 u92 92),Z2348,Z3395⟩,⟨Z705,Z1586,(R (R Z2567 u18 18) u58 58),Z3618⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3873,(R u84 Z179 84),(R u84 Z179 84)⟩,Z932,(R u37 Z1907 37),(R u120 Z2837 120)⟩,⟨⟨Z443,Z4147,Z443,Z443⟩,Z1222,Z2205,Z3225⟩,⟨Z576,Z1497,Z2375,Z3446⟩,⟨(R u71 Z742 71),(R (R Z1631 u28 28) u64 64),(R Z2620 u59 59),Z3668⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,Z1025,Z2026,(R u121 Z2935 121)⟩,⟨Z469,(R u121 Z1268 121),Z2267,(R u128 (R u120 Z3305 120) 128)⟩,⟨Z626,Z1542,(R Z2430 u103 103),Z3506⟩,⟨Z776,(R Z1734 u33 33),(R u120 Z2685 120),Z3716⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4008,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1097 u18 18) u30 30),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨Z493,(R u82 Z1331 82),(R u101 Z2322 101),Z3332⟩,⟨(R Z677 u30 30),Z1560,(R u57 Z2497 57),Z3569⟩,⟨Z802,Z1773,Z2753,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2771⟩,⟨⟨(R u7 Z341 7),Z4022,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1126,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨Z503,(R (R Z1363 u28 28) u59 59),Z2333,Z3341⟩,⟨Z686,Z1566,(R u121 Z2523 121),Z3578⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3823,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u84 (R u82 Z902 82) 84),Z1868,Z2796⟩,⟨⟨(R u1 Z396 1),Z4073,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1182,(R Z2167 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z545 u67 67),Z1447,Z2359,Z3425⟩,⟨(R u7 Z716 7),Z1595,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨Z185,Z3878,Z185,Z185⟩,(R u84 Z947 84),(R u37 Z1913 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z452,(R (R Z4166 u60 60) u124 124),Z452,Z452⟩,Z1235,Z2221,(R (R Z3236 u59 59) u64 64)⟩,⟨Z594,Z1529,Z2388,Z3456⟩,⟨Z758,(R Z1653 u92 92),Z2643,Z3696⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1049 u5 5),(R u120 Z2051 120),(R u121 Z2940 121)⟩,⟨Z477,(R u121 Z1277 121),Z2276,Z3319⟩,⟨Z644,Z1547,(R (R Z2456 u44 44) u64 64),Z3527⟩,⟨Z785,Z1751,(R u37 Z2703 37),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3783,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u82 (R u65 Z843 65) 82),Z1825,(R Z2776 u56 56)⟩,⟨⟨Z360,Z4028,Z360,Z360⟩,(R u7 Z1139 7),Z2126,(R u57 Z3124 57)⟩,⟨(R Z515 u3 3),(R Z1367 u59 59),Z2341,Z3373⟩,⟨Z698,Z1572,(R Z2537 u97 97),Z3596⟩⟩,⟨⟨⟨Z152,Z3833,Z152,Z152⟩,(R u84 (R u82 Z906 82) 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2817⟩,⟨⟨(R u65 Z418 65),Z4108,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1205 u20 20) u56 56),Z2183,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R Z567 u28 28),(R Z1470 u30 30),Z2366,Z3433⟩,⟨(R u7 Z723 7),Z1604,Z2607,Z3654⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,Z958,(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨Z456,(R u57 Z1245 57),Z2253,(R u128 Z3247 128)⟩,⟨(R Z598 u92 92),Z1533,Z2401,Z3477⟩,⟨Z768,Z1726,Z2647,Z3706⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3961,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1064,Z2064,(R u121 Z2944 121)⟩,⟨Z481,Z1288,(R u37 Z2291 37),Z3323⟩,⟨Z652,Z1553,(R (R Z2461 u44 44) u64 64),Z3534⟩,⟨Z791,Z1755,(R u37 Z2716 37),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z853 65),(R Z1839 u44 44),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z365 71),Z4058,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1148 7),(R (R Z2141 u44 44) u58 58),(R u121 Z3138 121)⟩,⟨Z523,Z1385,Z2345,Z3386⟩,⟨Z702,Z1582,(R (R Z2563 u18 18) u58 58),Z3615⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3861,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u82 Z915 82),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2830 u39 39) u56 56)⟩,⟨⟨Z436,Z4134,Z436,Z436⟩,(R u120 (R u84 Z1215 84) 120),(R (R Z2194 u44 44) u59 59),Z3204⟩,⟨(R (R Z572 u28 28) u44 44),Z1494,Z2372,Z3441⟩,⟨(R u71 Z736 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2616 u59 59),Z3663⟩⟩,⟨⟨⟨Z267,Z3886,Z267,Z267⟩,(R u84 (R u82 Z1000 82) 84),Z1957,(R u57 Z2927 57)⟩,⟨Z460,(R u57 Z1253 57),Z2260,(R u128 (R u120 Z3298 120) 128)⟩,⟨Z609,Z1538,Z2409,Z3501⟩,⟨Z773,Z1730,(R u120 Z2679 120),Z3712⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4001,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1076,(R u57 Z2076 57),(R u121 Z3038 121)⟩,⟨Z486,(R (R (R Z1312 u18 18) u28 28) u58 58),(R u101 Z2316 101),Z3327⟩,⟨(R Z673 u30 30),Z1557,Z2488,Z3564⟩,⟨Z798,(R Z1761 u97 97),(R u101 Z2742 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3810,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u84 (R u82 Z894 82) 84),Z1858,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),Z2154,(R u121 Z3149 121)⟩,⟨Z535,(R Z1390 u92 92),Z2349,Z3397⟩,⟨(R u7 Z707 7),Z1590,(R u82 Z2574 82),Z3619⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3874,(R u84 Z181 84),(R u84 Z181 84)⟩,Z935,(R u37 Z1908 37),(R u120 Z2839 120)⟩,⟨⟨Z444,(R (R Z4150 u60 60) u124 124),Z444,Z444⟩,(R u120 Z1223 120),Z2217,Z3231⟩,⟨Z577,Z1498,Z2379,Z3449⟩,⟨(R u71 Z745 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2636,Z3670⟩⟩,⟨⟨⟨Z290,Z3944,Z290,Z290⟩,Z1028,Z2029,(R u121 Z2936 121)⟩,⟨Z470,(R u121 Z1270 121),(R Z2270 u124 124),(R u128 Z3306 128)⟩,⟨Z628,Z1543,(R Z2432 u103 103),Z3517⟩,⟨Z777,(R Z1735 u33 33),(R u120 (R u84 Z2686 84) 120),Z3718⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4010,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1098 u18 18) u30 30),(R u121 Z2096 121),Z3105⟩,⟨Z496,(R (R Z1337 u92 92) u122 122),Z2325,Z3333⟩,⟨(R Z678 u30 30),Z1562,(R u57 Z2499 57),Z3570⟩,⟨Z803,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2758,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3778,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z823 1),Z1818,Z2772⟩,⟨⟨(R u7 Z342 7),Z4025,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1132 7),Z2117,(R u57 Z3116 57)⟩,⟨Z509,(R (R Z1364 u28 28) u59 59),Z2335,Z3351⟩,⟨Z687,Z1568,(R u121 Z2525 121),Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 (R u82 Z903 82) 84),Z1869,Z2797⟩,⟨⟨(R u1 Z398 1),(R (R Z4076 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R Z2168 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z546,Z1461,Z2361,Z3427⟩,⟨(R u7 Z719 7),Z1597,Z2594,Z3647⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3879,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z948 84),(R u37 Z1915 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨Z453,(R u57 Z1239 57),Z2222,(R Z3237 u59 59)⟩,⟨(R Z595 u92 92),Z1530,Z2389,Z3458⟩,⟨Z761,Z1712,Z2644,Z3699⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3954,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R u120 Z2054 120),(R u121 Z2941 121)⟩,⟨Z478,(R u121 Z1279 121),(R u37 Z2278 37),Z3320⟩,⟨(R Z646 u69 69),Z1548,(R (R Z2458 u44 44) u64 64),Z3528⟩,⟨Z787,Z1752,(R u37 Z2706 37),Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,(R u82 (R u65 Z847 65) 82),Z1830,(R Z2777 u56 56)⟩,⟨⟨(R u71 Z361 71),(R (R Z4031 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1141 7),Z2135,(R u121 Z3132 121)⟩,⟨(R Z519 u3 3),Z1378,Z2342,Z3382⟩,⟨Z699,Z1579,Z2541,Z3610⟩⟩,⟨⟨⟨Z154,Z3835,Z154,Z154⟩,(R u82 Z907 82),(R u101 Z1891 101),Z2821⟩,⟨⟨(R u65 Z422 65),(R (R Z4111 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1209 84),Z2185,Z3194⟩,⟨(R Z568 u44 44),(R Z1471 u30 30),Z2367,Z3434⟩,⟨(R u7 Z725 7),Z1606,Z2610,Z3656⟩⟩,⟨⟨⟨Z259,Z3883,Z259,Z259⟩,(R Z969 u67 67),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨Z457,(R u57 Z1248 57),Z2254,Z3252⟩,⟨Z599,Z1534,(R Z2404 u39 39),Z3483⟩,⟨Z770,Z1727,Z2650,Z3707⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3973,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1067,(R u57 Z2067 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z482,(R (R (R Z1309 u18 18) u28 28) u30 30),(R u37 Z2294 37),Z3324⟩,⟨Z653,Z1554,(R u128 Z2477 128),Z3545⟩,⟨Z795,Z1756,(R u101 Z2732 101),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z856 65),(R Z1840 u44 44),Z2784⟩,⟨⟨(R u71 Z367 71),Z4059,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),(R Z2142 u58 58),(R u121 Z3142 121)⟩,⟨Z525,Z1387,Z2346,Z3388⟩,⟨Z703,Z1584,(R (R Z2565 u18 18) u58 58),Z3616⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3866,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z917,Z1905,(R u120 Z2833 120)⟩,⟨⟨Z440,(R (R Z4137 u60 60) u124 124),Z440,Z440⟩,(R u84 Z1219 84),(R (R Z2195 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨Z573,Z1495,Z2373,Z3443⟩,⟨(R u71 Z739 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2618 u59 59),Z3665⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3939,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R u84 Z1021 84) u92 92),Z2011,(R u57 Z2928 57)⟩,⟨Z461,(R u57 Z1254 57),Z2262,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R Z621 u5 5),Z1539,Z2414,Z3503⟩,⟨Z774,Z1731,(R u120 (R u84 Z2680 84) 120),Z3713⟩⟩,⟨⟨⟨Z334,Z4002,Z334,Z334⟩,Z1080,(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z487,(R (R (R Z1313 u18 18) u30 30) u58 58),(R u101 Z2317 101),Z3328⟩,⟨(R Z675 u30 30),Z1558,(R u57 Z2490 57),Z3566⟩,⟨Z799,(R Z1763 u97 97),(R u101 Z2745 101),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u82 Z895 82),Z1859,(R u120 Z2793 120)⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,(R u71 Z1171 71),Z2161,(R u121 Z3150 121)⟩,⟨Z538,(R Z1391 u92 92),Z2350,Z3413⟩,⟨(R u7 Z710 7),Z1591,(R u82 Z2577 82),Z3620⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,(R (R Z938 u3 3) u20 20),(R u37 Z1909 37),(R Z2858 u103 103)⟩,⟨⟨Z446,(R (R Z4155 u60 60) u124 124),Z446,Z446⟩,(R u84 Z1225 84),Z2218,(R (R Z3232 u59 59) u64 64)⟩,⟨Z579,Z1499,Z2382,Z3452⟩,⟨(R u71 Z746 71),(R u128 Z1636 128),Z2640,Z3689⟩⟩,⟨⟨⟨Z293,Z3945,Z293,Z293⟩,Z1030,(R (R Z2034 u39 39) u56 56),(R u121 Z2937 121)⟩,⟨Z472,(R u121 Z1271 121),(R Z2272 u124 124),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z631,Z1544,(R Z2433 u103 103),Z3519⟩,⟨Z778,(R Z1737 u33 33),(R u84 Z2689 84),Z3719⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4011,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1099 u18 18),(R u121 Z2100 121),(R u57 Z3106 57)⟩,⟨Z497,Z1341,Z2329,Z3335⟩,⟨Z680,Z1563,(R u57 Z2503 57),Z3572⟩,⟨Z805,Z1799,Z2760,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486836 ok2486836)
