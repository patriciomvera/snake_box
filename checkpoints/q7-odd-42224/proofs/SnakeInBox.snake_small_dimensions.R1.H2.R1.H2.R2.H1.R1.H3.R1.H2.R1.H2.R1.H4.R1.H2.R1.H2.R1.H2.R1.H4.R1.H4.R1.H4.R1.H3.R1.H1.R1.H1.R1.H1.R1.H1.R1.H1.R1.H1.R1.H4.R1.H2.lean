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
private def s1795488 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 106113677861009) (lf 57729796874249) (lf 68726792478821)) (node (node (lf 1433745) (lf 102264782405656) (lf 1433745) (lf 1433745)) (lf 1351139264859291660) (lf 6107603027) (lf 1908953)) (node (node (lf 99516339626117) (lf 102266795671606) (lf 99516339626117) (lf 99516339626117)) (lf 1396146124410372118) (lf 14967070931) (lf 3326217)) (node (node (lf 981886983952621714) (lf 117661166649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691372703) (lf 15369789603) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (lf 1482915) (lf 1679555) (lf 9298226494919463764140)) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (lf 16040583343) (lf 12544200348022960848916) (lf 16846250171)) (node (node (lf 84023517438318590189256710) (lf 12482797626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 138001528627387) (lf 68725718556701) (lf 3326231)) (node (node (lf 8117414157133615939732) (lf 15436734566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953575613) (lf 61029808365607) (lf 3293515))) (node (node (node (lf 1122313) (lf 12214255623) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 5167947789) (lf 16175177937)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 9076798002144061571270) (lf 1720444884026638398)) (node (node (lf 13745439023113) (lf 12885549120) (lf 13745439023113) (lf 13745439023113)) (lf 106115557138589) (lf 69825498701915) (lf 3178785)) (node (node (lf 10805829783) (lf 126458199326806) (lf 10805829783) (lf 10805829783)) (lf 55530236715013) (lf 197919140266084) (lf 3473751))) (node (node (node (lf 9887797112474236461060) (lf 14362402902) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1400875) (lf 1695943) (lf 2056403)) (node (node (lf 46731190509573) (lf 100067638165556) (lf 46731190509573) (lf 46731190509573)) (lf 12282388627) (lf 14564368537) (lf 16175079617)) (node (node (lf 972861642219094152) (lf 14362001475) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738356211743) (lf 1585320401457348688) (lf 3522869)) (node (node (lf 53330676293661) (lf 16913399932) (lf 53330676293661) (lf 53330676293661)) (lf 1630279) (lf 1908937) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 8265006124671624741008) (lf 12101532530700077023240) (lf 68726792429613)) (node (node (lf 1433759) (lf 109961363914776) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 102157552558725185994768402) (lf 8389615723)) (node (node (lf 7822122132367603810436) (lf 109963377180726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 53332555817045) (lf 3162383)) (node (node (lf 10477894764999764770828) (lf 16107765832) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 140200551833775) (lf 1876069) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (lf 1482925) (lf 1925327) (lf 69826438291503)) (node (node (lf 14027071633) (lf 10469531676) (lf 14027071633) (lf 14027071633)) (lf 35737416605713) (lf 990910679573217428) (lf 1711436586065690716)) (node (node (lf 118207768879251) (lf 13893058618) (lf 118207768879251) (lf 118207768879251)) (lf 9224227824150619963546) (lf 139103053766869) (lf 3473689)) (node (node (lf 2214846491) (lf 16913129596) (lf 2214846491) (lf 2214846491)) (lf 565315) (lf 13208337187768711561254) (lf 3244369))) (node (node (node (lf 9731907717) (lf 12885426183) (lf 9731907717) (lf 9731907717)) (lf 12282290339) (lf 14832771277) (lf 1007715)) (node (node (lf 15944596496403) (lf 11543273516) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 9076798002144061472918) (lf 9408965512754617893054)) (node (node (lf 1261025489527685140) (lf 123158187999296) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 139100905971885) (lf 69825498701855) (lf 3227943)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 97926681079912863791333380) (lf 16175145191) (lf 3277149))) (node (node (node (lf 112711552966797) (lf 15435874311) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 53331750395977) (lf 1728691)) (node (node (lf 86321931657363) (lf 13087703092) (lf 86321931657363) (lf 86321931657363)) (lf 169328347856916) (lf 8265118743802991411352) (lf 3252619)) (node (node (lf 32437673631771) (lf 15301640259) (lf 32437673631771) (lf 32437673631771)) (lf 34638576148527) (lf 15101321437) (lf 3473719)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 7315742763) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 6644129827) (lf 8560262138234951729288) (lf 132507057873125)) (node (node (lf 3288473613) (lf 117657945423896) (lf 3288473613) (lf 3288473613)) (lf 7449468967) (lf 14698602707) (lf 8523833435)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 1107986125593821334) (lf 68725718605853) (lf 3293455)) (node (node (lf 121506840682651) (lf 14228774996) (lf 121506840682651) (lf 121506840682651)) (lf 9371810785588751483038) (lf 1603338648727339076) (lf 3375433))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 1876149) (lf 1053962173398220994) (lf 132507192090855)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 1761367) (lf 208915598770268)) (node (node (lf 100615985488019) (lf 125356808634426) (lf 100615985488019) (lf 100615985488019)) (lf 106115557187741) (lf 139103053717709) (lf 3244315)) (node (node (lf 2080595991) (lf 123159530176596) (lf 2080595991) (lf 2080595991)) (lf 1614019) (lf 9076870068535266394310) (lf 3391829))) (node (node (node (lf 10268844169) (lf 13422362631) (lf 10268844169) (lf 10268844169)) (lf 127005875364007) (lf 14832738445) (lf 811059)) (node (node (lf 46732801122323) (lf 116559775957036) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 119311441764505) (lf 2089153)) (node (node (lf 88520954929301) (lf 138551351017536) (lf 88520954929301) (lf 88520954929301)) (lf 9298023808194401632412) (lf 105784551419033653416149022) (lf 3178801)) (node (node (lf 14966841503) (lf 139653010145376) (lf 14966841503) (lf 14966841503)) (lf 125908377215173) (lf 16175145189) (lf 3342687))) (node (node (node (lf 647185) (lf 16912449543) (lf 647185) (lf 647185)) (lf 129205167022243) (lf 12396644407632502292496) (lf 2023639)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 169328347856916) (lf 6376087635) (lf 3350935)) (node (node (lf 87421711769747) (lf 1966275) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672815) (lf 6913040483) (lf 3391803)) (node (lf 123705863954589) (lf 44535120453701) (lf 109412288176133265261609002) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 1859747) (lf 745551) (lf 132507057823917)) (node (node (lf 5435957257) (lf 16107372568) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 51132995624981) (lf 16980598971)) (node (node (lf 47832447000599) (lf 16107618358) (lf 47832447000599) (lf 47832447000599)) (lf 11585104751532957909034) (lf 68725987057741) (lf 3277077)) (node (node (lf 103914654638229) (lf 15034081376) (lf 103914654638229) (lf 103914654638229)) (lf 175926223028256) (lf 15906676933) (lf 3490121))) (node (node (node (lf 1122439) (lf 11543085063) (lf 1122439) (lf 1122439)) (lf 1026919682631024772) (lf 7315529805) (lf 9372022478413690945710)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12953460881) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 7895918115861830975622) (lf 139650460008506) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399599773) (lf 9298167940976811278492) (lf 3440925)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 1613893) (lf 9076870068535266164902) (lf 3539285))) (node (node (node (lf 7379382255801213173892) (lf 1695879) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15637733513) (lf 647239) (lf 2023651)) (node (node (lf 29138736029701) (lf 126455380754476) (lf 29138736029701) (lf 29138736029701)) (lf 12148170915) (lf 14564384921) (lf 2072769)) (node (node (lf 88520954912905) (lf 1695811) (lf 88520954912905) (lf 88520954912905)) (lf 35738356244527) (lf 8265145767599913156766) (lf 3391797)) (node (node (lf 35736342732825) (lf 139653278580836) (lf 35736342732825) (lf 35736342732825)) (lf 125908377182341) (lf 1908965) (lf 3473761))) (node (node (node (lf 647215) (lf 85772107743256) (lf 647215) (lf 647215)) (lf 1417261) (lf 8265082710607389065360) (lf 16577781975)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 14967087323) (lf 3547567)) (node (node (lf 120409073885339) (lf 17047249022) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405495) (lf 6913024035) (lf 3277119)) (node (lf 106113677893785) (lf 44535120453641) (lf 16846282987) (lf 3359083))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863905425) (lf 12101532530700077023300) (lf 59930565189677)) (node (node (lf 1695889) (lf 105563317338136) (lf 1695889) (lf 1695889)) (lf 103915728511147) (lf 5704933395) (lf 16510681304)) (node (node (lf 117108525670533) (lf 105565330604086) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036613654) (lf 14967070875) (lf 3178765)) (node (node (lf 1286173) (lf 123158724870216) (lf 1286173) (lf 1286173)) (lf 105015911309487) (lf 15772475619) (lf 3440961))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (lf 1876131) (lf 1794253) (lf 1957999)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (lf 8781505959783715651750) (lf 1531274456545656852) (lf 16846119099)) (node (node (lf 84023517546408279781031942) (lf 13087752250) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7010609527555859234970) (lf 68725718491165) (lf 3375385)) (node (node (lf 8117414155484147122316) (lf 1966159) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953575601) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 12214919222) (lf 40133852209157) (lf 40133852209157)) (lf 10846928735012479320070) (lf 7315628109) (lf 16175177905)) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 8191327264458147414166) (lf 17114816735)) (node (node (lf 18143619768329) (lf 13893107776) (lf 18143619768329) (lf 18143619768329)) (lf 139101174472885) (lf 53332690034719) (lf 3359011)) (node (node (lf 12819112095) (lf 16107880534) (lf 12819112095) (lf 12819112095)) (lf 55531042086981) (lf 15638257893) (lf 3490135))) (node (node (node (lf 9887797121270329483268) (lf 15033171975) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 1827023) (lf 2056371)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 15101272265) (lf 1144052859925168320)) (node (node (lf 972865490711134344) (lf 14362894422) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823350956087) (lf 1585320401457348640) (lf 3359031)) (node (node (lf 35736342700049) (lf 17047617662) (lf 35736342700049) (lf 35736342700049)) (lf 56630687899719) (lf 1925227) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 8265006124671490523280) (lf 119310502125705) (lf 59930162339885)) (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 14430150867) (lf 8389615707)) (node (node (lf 7822230218758660702340) (lf 12214460470) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 855784546461073558) (lf 68725987057755) (lf 3211535)) (node (node (lf 10478164982626875818004) (lf 138551887888456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 140200551833759) (lf 59930430971973) (lf 3547567))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (lf 1417349) (lf 1794243) (lf 13503516619794991923246)) (node (node (lf 14027202705) (lf 13087506460) (lf 14027202705) (lf 14027202705)) (lf 1369121227842879504) (lf 972894631594852500) (lf 208915598884972)) (node (node (lf 100615985504407) (lf 116560715481146) (lf 100615985504407) (lf 100615985504407)) (lf 9224218816401005428890) (lf 121510733455517) (lf 3490073)) (node (node (lf 2214846487) (lf 17046683727) (lf 2214846487) (lf 2214846487)) (lf 581699) (lf 13208364209916567142438) (lf 3342673))) (node (node (node (lf 10268778629) (lf 12886007872) (lf 10268778629) (lf 10268778629)) (lf 15503515811) (lf 14832738501) (lf 1007699)) (node (node (lf 29138736029715) (lf 13087637548) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 9076798001593970114710) (lf 2089213)) (node (node (lf 1261021641035644936) (lf 125357211287616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971869) (lf 69825364451415) (lf 3326247)) (node (node (lf 14966579355) (lf 126458870415456) (lf 14966579355) (lf 14966579355)) (lf 97926681115943859833552900) (lf 15638257865) (lf 3211615))) (node (node (node (lf 918828891648401540) (lf 15436144742) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 53331750395921) (lf 1126035161941164210)) (node (node (lf 99516071190675) (lf 109963242962996) (lf 99516071190675) (lf 99516071190675)) (lf 20669964338) (lf 1794139) (lf 3260675)) (node (node (lf 32437539397651) (lf 15435874371) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705591) (lf 15101321377) (lf 3506487)) (node (lf 87046200935750735069642768) (lf 8486430125394151096454) (lf 7449960547) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 10699552943005631823907) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 5435957261) (lf 123155503644696) (lf 5435957261) (lf 5435957261)) (lf 7449600047) (lf 14430134419) (lf 8523833403)) (node (node (lf 47830433718291) (lf 123157516910646) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220062870) (lf 53332555767885) (lf 3326223)) (node (node (lf 86322065875085) (lf 14362001487) (lf 86322065875085) (lf 86322065875085)) (lf 1581121) (lf 1603340847750594628) (lf 3408201))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 1876101) (lf 1679437) (lf 132507192058031)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 52232641470535) (lf 16980353213)) (node (node (lf 118209782145171) (lf 126456320278586) (lf 118209782145171) (lf 118209782145171)) (lf 103916399665325) (lf 121510330736797) (lf 3277083)) (node (node (lf 4228112411) (lf 125358553464916) (lf 4228112411) (lf 4228112411)) (lf 1630403) (lf 9076870068535266394278) (lf 3424597))) (node (node (node (lf 110511187435657) (lf 13422878792) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 679987)) (node (node (lf 15944596496389) (lf 117659287601196) (lf 15944596496389) (lf 15944596496389)) (lf 3959840787) (lf 15101272279) (lf 17114734817)) (node (node (lf 119307280507029) (lf 139650862661696) (lf 119307280507029) (lf 119307280507029)) (lf 9298023808193998979228) (lf 105785658228184424664121374) (lf 3244337)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 117111478853765) (lf 132506789388489) (lf 3375457))) (node (node (node (lf 253959) (lf 16912539772) (lf 253959) (lf 253959)) (lf 1053937981860438178) (lf 123709085556881) (lf 2023607)) (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (lf 20669964308) (lf 6376087579) (lf 3416479)) (node (node (lf 102815008792731) (lf 16912449603) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672799) (lf 7181475939) (lf 3522875)) (node (lf 106113677910169) (lf 57729259987013) (lf 16040960235) (lf 3506535)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (lf 11476983971) (lf 876623) (lf 139104396091565)) (node (node (lf 3288604689) (lf 138548666662936) (lf 3288604689) (lf 3288604689)) (lf 12819226795) (lf 1531274456545771588) (lf 17114816747)) (node (node (lf 47832446984211) (lf 138550679928886) (lf 47832446984211) (lf 47832446984211)) (lf 11585104751532957909018) (lf 53332555702301) (lf 3211543)) (node (node (lf 121508719763613) (lf 15301640271) (lf 121508719763613) (lf 121508719763613)) (lf 1441187619047604256) (lf 1062977070778040516) (lf 3195211))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 5436448781) (lf 16175194349)) (node (node (lf 10134659219) (lf 16107405340) (lf 10134659219) (lf 10134659219)) (lf 16174817457) (lf 1540278906820018198) (lf 1720444884832075870)) (node (node (lf 7896026205551489900678) (lf 12885450816) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3490077)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 46734412161093) (lf 9076870067985174806694) (lf 3359063))) (node (node (node (lf 1155085) (lf 14227767303) (lf 1155085) (lf 1155085)) (lf 1450121) (lf 778319) (lf 2023635)) (node (node (lf 46730922074117) (lf 16107536428) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 15101272277) (lf 1974497)) (node (node (lf 119307817394313) (lf 1695939) (lf 119307817394313) (lf 119307817394313)) (lf 35738356244511) (lf 9371954918371161129118) (lf 3424565)) (node (node (lf 53328528777241) (lf 16108011622) (lf 53328528777241) (lf 53328528777241)) (lf 7822338331541218279556) (lf 15638241481) (lf 3490145))) (node (node (node (lf 9961593105864873607174) (lf 94568200896536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416811) (lf 8855446076609906966672) (lf 16577781943)) (node (node (lf 99516071190661) (lf 16107601972) (lf 99516071190661) (lf 99516071190661)) (lf 34638307581975) (lf 14832853203) (lf 3383707)) (node (node (lf 102815008776339) (lf 13422420040) (lf 102815008776339) (lf 102815008776339)) (lf 106115691405487) (lf 7181459491) (lf 3326271)) (node (lf 123705863938201) (lf 57729796874309) (lf 15772442795) (lf 3309933))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (lf 8265006124671624773784) (lf 12101424440460528091144) (lf 68726792478765)) (node (node (lf 1302663) (lf 10201096216) (lf 1302663) (lf 1302663)) (lf 103915460059277) (lf 6107619411) (lf 2056315)) (node (node (lf 117110136348821) (lf 12214362166) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 3195149)) (node (node (lf 51129237069845) (lf 125357748158536) (lf 51129237069845) (lf 51129237069845)) (lf 105015911309471) (lf 15504007331) (lf 3473729))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 12148121763) (lf 1925325) (lf 69826438324327)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 121510599237843) (lf 9372081034554964132026)) (node (node (lf 87421443301523) (lf 109963645616186) (lf 87421443301523) (lf 87421443301523)) (lf 9224227824150620029098) (lf 105180088500219139439820828) (lf 3408153)) (node (node (lf 8117414157133615890572) (lf 1966287) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 869299194305052832) (lf 13208364209916567371846) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 12482723847) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794593103878) (lf 7315496973) (lf 16174948529)) (node (node (lf 7748434236364146507923) (lf 102266124582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 9076798002144061571222) (lf 17114718399)) (node (node (lf 10330320810210796666888) (lf 116561118134336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139101174472861) (lf 69825498701911) (lf 3522851)) (node (node (lf 14966595743) (lf 138552827412566) (lf 14966595743) (lf 14966595743)) (lf 46734412128261) (lf 15638257893) (lf 3539287))) (node (node (node (lf 95118293082253) (lf 15033491552) (lf 95118293082253) (lf 95118293082253)) (lf 58826892337187) (lf 1958095) (lf 1859795)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (lf 12550824083) (lf 15101272217) (lf 3195139)) (node (node (lf 972865490711117960) (lf 15033172035) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823350956079) (lf 1585320401457250336) (lf 3408183)) (node (node (lf 53328528744465) (lf 139654889193596) (lf 53328528744465) (lf 53328528744465)) (lf 98531217821735768159698950) (lf 7449976939) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 8560262142083443769540) (lf 68726792233005)) (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 14698586323) (lf 8389615675)) (node (node (lf 7822230220957683957892) (lf 13893025846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1107989974220161190) (lf 53332555816989) (lf 3244303)) (node (node (lf 10478164982626875768844) (lf 139651399532616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9371810785588751548590) (lf 13134568226422340206660) (lf 3227973))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (lf 1876141) (lf 1925315) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 109961632350236) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 990909030104334484) (lf 208915598884956)) (node (node (lf 118208171548823) (lf 117660227125306) (lf 118208171548823) (lf 118208171548823)) (lf 9224227823600260169882) (lf 123709890928845) (lf 3522841)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 680003) (lf 13208364209366475784230) (lf 3195219))) (node (node (node (lf 110511187370117) (lf 1105987) (lf 110511187370117) (lf 110511187370117)) (lf 12282355879) (lf 13758931085) (lf 1007667)) (node (node (lf 46730922074131) (lf 11543371820) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 123709622509781) (lf 2089201)) (node (node (lf 1261025489527685128) (lf 126456722931776) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100905906333) (lf 52232909938719) (lf 3391789)) (node (node (lf 12819095703) (lf 16107962464) (lf 12819095703) (lf 12819095703)) (lf 117111747322053) (lf 1908967) (lf 3277151))) (node (node (node (lf 918828892453707908) (lf 1966087) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 53331750363153) (lf 2089207)) (node (node (lf 117108257235091) (lf 12080242740) (lf 117108257235091) (lf 117108257235091)) (lf 169328347856916) (lf 6376104027) (lf 3285391)) (node (node (lf 10404368998033204142098) (lf 15436636262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705583) (lf 15101206689) (lf 3522871)) (node (lf 88521357631641) (lf 8486466157489704943750) (lf 7449960491) (lf 3408231)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 1368227) (lf 8560262142083443753096) (lf 139104127639725)) (node (node (lf 2214731785) (lf 125354526933016) (lf 2214731785) (lf 2214731785)) (lf 12819243183) (lf 14698569875) (lf 8255266875)) (node (node (lf 30238650343447) (lf 125356540198966) (lf 30238650343447) (lf 30238650343447)) (lf 9076653868811560468630) (lf 68725987057749) (lf 3358995)) (node (node (lf 103914386186389) (lf 14362992726) (lf 103914386186389) (lf 103914386186389)) (lf 1441187619047604256) (lf 15906676963) (lf 3424585))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 12148121733) (lf 5436448837) (lf 8855513644349823500462)) (node (node (lf 3422724115) (lf 123155772080156) (lf 3422724115) (lf 3422724115)) (lf 16174686381) (lf 52232641470487) (lf 1139548160517701820)) (node (node (lf 118209782210711) (lf 16107651130) (lf 118209782210711) (lf 118209782210711)) (lf 103916399665309) (lf 139103053717661) (lf 3326235)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (lf 1728707) (lf 8781695141208057757862) (lf 3473749))) (node (node (node (lf 13490069641) (lf 1695751) (lf 13490069641) (lf 13490069641)) (lf 1368201) (lf 1695823) (lf 1666398938913718322)) (node (node (lf 29139004497941) (lf 123156845821996) (lf 29139004497941) (lf 29139004497941)) (lf 12282405043) (lf 14564384969) (lf 2072817)) (node (node (lf 119307817394327) (lf 13422362691) (lf 119307817394327) (lf 119307817394327)) (lf 1564735) (lf 105785658228184424395685918) (lf 3326257)) (node (node (lf 35736342749209) (lf 16107995236) (lf 35736342749209) (lf 35736342749209)) (lf 125908377247941) (lf 16175145189) (lf 3408225))) (node (node (node (lf 385055) (lf 17046683655) (lf 385055) (lf 385055)) (lf 1053944579064430763) (lf 123709085524113) (lf 17114783959)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 12685058197) (lf 6107586587) (lf 3449251)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 96111964126363120197550110) (lf 6778806307) (lf 3211583)) (node (lf 123705863954585) (lf 40136939708425) (lf 15906726059) (lf 3539303)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 15235113123) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 5436088337) (lf 139648178307096) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 1531274456545771540) (lf 17114816731)) (node (node (lf 47832447049751) (lf 139650191573046) (lf 47832447049751) (lf 47832447049751)) (lf 11585104751532957843482) (lf 68725987057693) (lf 3227927)) (node (node (lf 6936696433977169445004) (lf 15302516836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1441187619047604256) (lf 1892455) (lf 3244363))) (node (node (node (lf 1368199) (lf 12080021511) (lf 1368199) (lf 1368199)) (lf 30239724199971) (lf 6241755205) (lf 16175194321)) (node (node (lf 10403094675) (lf 138548935098396) (lf 10403094675) (lf 10403094675)) (lf 16174686353) (lf 1540282755446259734) (lf 1720444884832075838)) (node (node (lf 7896026205551422750854) (lf 13087801408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100906021021) (lf 1826911) (lf 3522845)) (node (node (lf 86441664369572614550798358) (lf 123159664394326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55530505183301) (lf 1908841) (lf 3408215))) (node (node (node (lf 24740957921293) (lf 14228185172) (lf 24740957921293) (lf 24740957921293)) (lf 1908873) (lf 909391) (lf 2023603)) (node (node (lf 46732801155093) (lf 138550008840236) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 14564368585) (lf 1974465)) (node (node (lf 720660063086346376) (lf 14227767363) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823350956091) (lf 1843297) (lf 3473717)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 8412634141899923931268) (lf 16175145161) (lf 3514795))) (node (node (node (lf 1187975) (lf 98966247473176) (lf 1187975) (lf 1187975)) (lf 59926672416781) (lf 1728595) (lf 16577650871)) (node (node (lf 117108257235077) (lf 138550545711156) (lf 117108257235077) (lf 117108257235077)) (lf 1396149973036711974) (lf 16846135515) (lf 3178761)) (node (node (lf 120409073868947) (lf 13893173320) (lf 120409073868947) (lf 120409073868947)) (lf 106115691405471) (lf 15504023779) (lf 3350935)) (node (lf 106113677893777) (lf 44535120437257) (lf 9224444023324234498218) (lf 3211631))))) (node (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 8265006124671624773776) (lf 12101532526851584983048) (lf 68726792429645)) (node (node (lf 1433735) (lf 13087473688) (lf 1433735) (lf 1433735)) (lf 8707709976289488486540) (lf 5839151123) (lf 8523849851)) (node (node (lf 117110136283269) (lf 13087719478) (lf 117110136283269) (lf 117110136283269)) (lf 105015642841255) (lf 1810525) (lf 3326221)) (node (node (lf 51129505521685) (lf 126457259802696) (lf 51129505521685) (lf 51129505521685)) (lf 140200551866551) (lf 8634112179769926238370) (lf 3506497))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 15369412771) (lf 1794255) (lf 69826438324271)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 990910679573217476) (lf 2072701)) (node (node (lf 100615582834835) (lf 12482895930) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029082) (lf 123709890978005) (lf 3424537)) (node (node (lf 1302559) (lf 16912449615) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 13208364209916567371814) (lf 3211601))) (node (node (node (lf 9740205138888510980100) (lf 12483354682) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 10847144912193109417990) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 9076770979996205891734) (lf 17114587327)) (node (node (lf 10330320810210796666888) (lf 117660629778496) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103915996946589) (lf 53332690001951) (lf 3211559)) (node (node (lf 10671579287) (lf 139652339056726) (lf 10671579287) (lf 10671579287)) (lf 55531042021381) (lf 16175145191) (lf 3490139))) (node (node (node (lf 95118293049477) (lf 15301640199) (lf 95118293049477) (lf 95118293049477)) (lf 58827831877675) (lf 1712209) (lf 1859763)) (node (node (lf 83417800140907063963435012) (lf 12080144436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 14564270233) (lf 3227907)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 69823350956063) (lf 1585320401323032608) (lf 3424567)) (node (lf 53330676293657) (lf 127008023060679) (lf 7315742819) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 2886000675) (lf 8560226109437932765320) (lf 13429720636300764741676)) (node (node (lf 1140957193) (lf 116558433779736) (lf 1140957193) (lf 1140957193)) (lf 7449468971) (lf 14295916691) (lf 8523833451)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 1107989974220161174) (lf 68725718605909) (lf 3260687)) (node (node (lf 88521223397525) (lf 14227767375) (lf 88521223397525) (lf 88521223397525)) (lf 9371810785588751548574) (lf 1603340847951945826) (lf 3342663))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (lf 1482885) (lf 1925339) (lf 13503584176538181550126)) (node (node (lf 1204243) (lf 10469629980) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 106115557187765) (lf 123709890928797) (lf 3195163)) (node (node (lf 6375612447) (lf 117661971955796) (lf 6375612447) (lf 6375612447)) (lf 811075) (lf 131407143526599) (lf 3375445))) (node (node (node (lf 13490004101) (lf 1597575) (lf 13490004101) (lf 13490004101)) (lf 15503646887) (lf 15906611405) (lf 811091)) (node (node (lf 29139004465171) (lf 13892943916) (lf 29139004465171) (lf 29139004465171)) (lf 3691405331) (lf 14564384981) (lf 2089185)) (node (node (lf 1261025489527668744) (lf 16107700288) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9298023808194401697964) (lf 69825364418591) (lf 3522861)) (node (node (lf 14966579351) (lf 138553498501216) (lf 14966579351) (lf 14966579351)) (lf 125907840344261) (lf 15638257865) (lf 3318163))) (node (node (node (lf 253969) (lf 1966215) (lf 253969) (lf 253969)) (lf 102816082649251) (lf 12396576851988690042896) (lf 2023655)) (node (node (lf 99516339626131) (lf 13893009460) (lf 99516339626131) (lf 99516339626131)) (lf 169328347856916) (lf 6241869907) (lf 3326211)) (node (node (lf 10404369013426501148690) (lf 1966147) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 69823216705567) (lf 1859683) (lf 3359035)) (node (lf 106113677910173) (lf 1646665) (lf 7181459499) (lf 3424615)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400995) (lf 647245) (lf 132507057823949)) (node (node (lf 3288473609) (lf 126454038577176) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 1744981) (lf 16980599019)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 53332555767837) (lf 3195157)) (node (node (lf 121506572230805) (lf 15033172047) (lf 121506572230805) (lf 121506572230805)) (lf 175926223028272) (lf 15638241477) (lf 3457353))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (lf 15369412741) (lf 6241787981) (lf 9372026984762365821102)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 1540282755446358086) (lf 2089087)) (node (node (lf 6715326495144419672198) (lf 138550948364346) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139100906021045) (lf 139103053652125) (lf 3391773)) (node (node (lf 4228112407) (lf 16107864148) (lf 4228112407) (lf 4228112407)) (lf 1859779) (lf 9076843046387410583718) (lf 3490133))) (node (node (node (lf 13490135177) (lf 1105999) (lf 13490135177) (lf 13490135177)) (lf 1908903) (lf 663631) (lf 2056439)) (node (node (lf 46731190542357) (lf 125355869110316) (lf 46731190542357) (lf 46731190542357)) (lf 12550840499) (lf 119311441666201) (lf 2072801)) (node (node (lf 119307280507017) (lf 13423370312) (lf 119307280507017) (lf 119307280507017)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3375413)) (node (node (lf 53330676293663) (lf 138553766936676) (lf 53330676293663) (lf 53330676293663)) (lf 117111747289221) (lf 15638241481) (lf 3440993))) (node (node (node (lf 647199) (lf 17046757502) (lf 647199) (lf 647199)) (lf 1053944578930204834) (lf 8855446076609906966728) (lf 17114783927)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 103366241173652) (lf 104576584825608357357961242) (lf 3514795)) (node (node (lf 120407060603027) (lf 17046683715) (lf 120407060603027) (lf 120407060603027)) (lf 96114251522628260181950494) (lf 7181492323) (lf 3244351)) (node (lf 88521223381137) (lf 57729796874311) (lf 16040943843) (lf 3342697)))) (node (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (lf 1417379) (lf 1695949) (lf 139104127393965)) (node (node (lf 5436219409) (lf 94568469331996) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 1531270608053633044) (lf 17114816699)) (node (node (lf 84022336846697872777953286) (lf 105565599039546) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94905178124557991190806554) (lf 68725718556749) (lf 3277079)) (node (node (lf 8117288054694580748428) (lf 15435874383) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 175926222913568) (lf 61029942616103) (lf 3260747))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 7315497029) (lf 16175194289)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320592) (lf 119311441649815) (lf 1720444884831944766)) (node (node (lf 1253401) (lf 109964048269376) (lf 1253401) (lf 1253401)) (lf 106115557138605) (lf 53332690034775) (lf 3522847)) (node (node (lf 10805829787) (lf 125358687682646) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 57731273498697) (lf 3424599))) (node (node (node (lf 24740957888517) (lf 14362001415) (lf 24740957888517) (lf 24740957888517)) (lf 127555161342088) (lf 1712335) (lf 2056419)) (node (node (lf 29139004465157) (lf 139649520484396) (lf 29139004465157) (lf 29139004465157)) (lf 12282388643) (lf 119311307448473) (lf 1843393)) (node (node (lf 972865490711134356) (lf 14228676692) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738356211759) (lf 53332690051105) (lf 3506485)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 8412670172895966150788) (lf 1974505) (lf 3539297))) (node (node (node (lf 1302673) (lf 100065759117336) (lf 1302673) (lf 1302673)) (lf 1351106279510458380) (lf 5839167571) (lf 2023641)) (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036711958) (lf 14832853147) (lf 3227913)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691372719) (lf 15772459235) (lf 3375425)) (node (lf 123705863938193) (lf 57729259970569) (lf 1941613) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p1795488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4540888a12971714544e84b8984760c425b4c3bf16d12e1e23f8b85893a1edc3ee88210d592e0e177865309392e0626a8b7f8bc21a0a5bec11905fd2dee1f185a89587092453f47e795861f9a396caad0e551c9e40887268df31be43964b798bbe278a5bbc70b00f52dd651d814e96e70b2c53ec357023229f237dc7630df61dfc1cc4b7186962dbe08282f693ef1dfc4e386fb023227da5b6c46f00f61e94409870896d702ec17b479d8f3a107251cc1d907311ec651c87b096d315c42c64b67825e131a5b2c5e116c7139c3414b6181ba2d7e0f38148830303040c04b5d89b21a0a5adc0e316ad2d661df8a9c96af145c1df84a296ab079c1cc4b538daa278a5a8c47f138d2d3e0a48b4d821e0c3a5a5c13306211f26124830c8f3f1f24376c41d0dda1e7a0c0c1c703012d263ee872a872b0c44186810f06aa05241ca8a15942a1c9a5a3c2d5062128c60fa8a30968b04bc1884b43806600d41804b418d0e151428a8b3f8d7e2cf657a86ac9677163c32486aa9673079c53b86aa966f037417947bb904e1eea59ac2dd06f20c9a0bfc0bd09fe05fa3bcc07b06ee1c3c3ff8778966718c42c185b0966304ac0454b2f83a60e62596c363072d209641288270ead2cae50b88168bf317e433542af855e022a125c585049616da594c2ff05fa046c120823f1425173e1f685cf07d12c9e34386aa964b0b141788a290d55082e408881c840b081403f820a8a07025c04a839c8397072c281855a964711fc25c4b21880e02642014b1f81ba0bb4329849e963b1a4c18c4b1b8c9a1afa507c6490c9a164450782ea9633195c3414b17853e0a5c12f47b390221eca564c1c115912c561b582fe962719343564b118e76022c0b98385064d1cee134873a961f08c444a4b0d84d60c8a585c79b08392c2619983268e770e0c19246f78dee1cea583c2d505ed2c161aa8363064e1a6434f89e4958f0b740b98385158d0df61bd837c9607151435f4ae3837e0c9c19581c315c52c06339830e832b0c940ca832c95ff0e1c1874afd849a0e0c1854afb81de0bda57cc835110e27ca57bc2f701de27ca57aca5f102d2bce10a825e95e30de41874aef8bc22b9a576c24d01152ba62708ae895d728d424f4ae981f20582573c6730d052b9617282e3002d2b8e14d808a959f00fc5674ae18afa166a39bc81b0e6d2b7e54a82f28eb30bcc379c6f30eb12b76553841108260f3c23d4adb8d3e0cb256cc3e70cf2131a379c6f314d12b5e34386090d552b562908ad38d1a1ab250dca1b0b212b4632586ac959f1a0c566c66f0ce20fb255fcabf07bd2b2e34186450cde19c420a841307620fb2564c56d040d2946189830f04922942563c30f0cae0c9a562c7d50ac92b0e402881e9583092416f8310957f104c20883cd08f52af636e89889577005c55cc3b10766104255bca0f0b212ad617786f70ebd0df61be808a95671f9c40287b495530934554837f156319741894aaf84920b7c1854aad8fba2082555c1c301152aa61bf830a954f117c23084128e7b1be439e4aa5855a022a3f1c81b0fc52a8e12f821504712a8637987d50acd0f7e2098411088e0f7a37ac6f50fad2a7e28e818c953b11fc24f46758cea131254dc71b0e5f2054397474d90361d3254cc2db01d60bda535ca6b0f610aee15d82b1056a253a15dc8c70576236a54bc5d70d050ba61748a9593ea1e02549c8990daa226a4afc95f002d2a4624780c48fcb20443f249239246211c00b4a8f8576097a546c23113652a2e2d086bc95131aec543ca5f0fa52a160a48763104e1c8a541c07b083a1c2c40a879a950310bc29c4a7f861a0c440e6813894fb0e6450c82fe94f7136c53cc52f095129de50f839e94eb158c539c7870fb71f743ed45978d02165c2554a7189c21a0a537c56314db2064535c81b0fa929a63c0839e94cf122c2634a6585b603cc17b4a638d7a290e52188248fdf20443f7476d8df21db2530c51703c2158a52fc827104929763f788111055296e16a830e94b31a643354a57891e19aa52ac57d0b8a16ca529c5450ac529461708016949f20ac3b3c8110ecd293616a824f061a16dc2dc8583054218da525c4b9149320ac523c8110f7d2916246866a9487209c3bf4a418df21d8251fc48b098128f60a58a3b8eb228e640d87248b17162c4fec9fd1039162e35686b10c9a162c51bc2eb093628d6513875e946714843564a318406022a517c6fb08fa201e40386548f1f11fc290849c8dfb01ec023870910261bf2389c78f0de301ec3788712945b14742b14a2b8436094a514c9fb1039289e37b87b6944b0b141764a2183ce2882511ca1f073128861cc86ad143f1e0450ec81b1031286e3f087eb904e1faa50cc77f142f209c3b142198432161a50ac8110f0505ae0c6818b00be05ac0b48a13800601ec37288150e151ba600186e78dd21b9a508c58f141f1d74506c8050fcd282e16282ea94130b0c1754a0785860bb23c4c6f90f1128163c08a0390361ec2500c003083a1b9c407879c93ff1e0c16189fd85d627ee37a875a8ddf000c37886ee93f31a3435549f78ec60bfa4fac81b0eb107fe03d82ab0e12204c3a841f183fe07c404549f3844208bc00b49f18b92093c12f49ef924a24c449583bf093510b6216801693db046425d49eb823a151c1b084b90ca60bfa4f4c50d0a7e158a4f3c3d1094d) (q (ReplayFast.packedGroup 6 0x1b9640a86e48e2f205438b4705902a1c12384c8130e11084e3c58212837b1e2c0de474f8f161d3a38ac8110e291e5640887948e23206c388477190361dc227bc7dd09ed1e5e3ee87c28e8b1f743cc4743900a1fc239fc8050f2d17c641385f08e1b209c38640b9904e02e232ac80d0ca91c5640586548e23202432a45f18ff217c227bc7c709ed12263d68488883b1e8420e42138e8a084a386c743042506f639f81bc81731c5405c407b8e2201ea384c70900f51bae386807a80071bac001463b8d8a17cc31d863695732ae455f4acb954e2b2a5c6c03317192c4616e8b108f3711743cd43df95720f7a37ec0310df92b3e1d98ace8b9f0ecc2e7473b85ba1cea57ec2dd15f92b260548ac8962b0b2c58a462f88ba18ba121c0350485047e019811e848b00d41224247806a091a244c3ad091118b622e862c88df115c23743c987520f22315c45d0c55155e22d85568aa3116c2a8455388b6154a1e5c3a90795011e018804687cb00dc1f2447188ae11c22aac45b0aa9048e0198122824300cc0904a3588ca28d2566c38717a9296e3398a5a94570ecc56643db87620f6a02cc03900b111ee22f847a88ef117c23b4139807604e209ec03b027904de01d8136827700ec09d4639853228aa31ac4650c69094e01e82528ab7118c2ad43dd87620f7231bc4650c6d08661db82188b0f0edc2c3455988c615621f6c3b307d90fa61d983e887d7119431c419787660faa0bfc19702fd072e23181ca97b32e3c3564b9588fe046425c43e787ce2e525ebc71f06530ca403d470f8a421c3a5eac6770d3e1b225e9c40f12f91b9637280028547188c15147738f161dca5e8c2c50d1a0c6c17587570edf209c3b74807904e201a5e7c26b06491b9e350832485670acc045438f81ca05b400186e70e610e361c7808907191e6e20e862b0f3620543fe4bcd898a19942d94bc38cfa04d41874929807600f443b867706291d6e3ad808b05ba2f0a3adc9290eb52f2e33286610bf92f2616e833917892f1e16e8bc58d4209b41924bc3807600f41854bc18a9e152c5414bbf8476097a3a0c74100f52a862b083f1096d1d0638488130e811c3e0718aa089930dac4f144c38986196c26443298ffe1c3a191c3290cc60c8a5dec5450f1913fe27e84ff064d2eee49789390a8a24b2032c06503392ee634382c315412ede07184fa8ec31e2c3b082ea976b1a1c3564bb3825213125d7c47f09392eae23284610b712bb6187830d02562bb2105c68704150e061c0837f01152e7e01e803f0b712a9615c8aa487170e241c5808a961b04bc0b14b0592e210c2556c05101591ede3db8aad0d612c063568af78c96126a572c47f09752b8e30489d48ba7174c2cd4aa184160bb23adc8470115082e3ad820b0d592946087853d098928d62be857f0c712066242853f096d1efe40e86a88f1b1a1c35f470b901e1e3237fc28905f91bd60e985668d67043c25d4491901e1bfa227c4e70bc2015c20a425b880612dc3dd879083eb158c0adc6f50f7d056626384c90922156a027c15910ee013c052895303e6056a0dfcaa11031056602780a510ee05644e881f502b5056602780a510ee05640adc02500b105660f688bf02b2056c0df81c30382096c5bc844f0a772d4c4f2444f92f221dc22788ff16021474341865b0ce212a44e389bb01c611fc27dc2ed08f328d424e444f8e161a0a12dcb790aba2b94025815902b60e4c0df81c30382096c34186e30cba1a9c3598a5084b7056c58c804b03da05641c9804f037e070404480a510ee25e44d686d504b611e422785390a7613ec255868307ba1974339870b0c3224741a9835715c624e2572c1ed02b615740278089014a074c4f1825b135a177c36a8ae508f311e4212844915ed11e629c8479085e2bde32386390cde1a0a572c6d513ca141c2ff8a230d6129f61df89d894a321dc4bc8a51123a0c3c557865b018a005a528c357160a24e24fbc68d13e7147435647a38f4610723b1c81d15a5013e027872b92a6071636e89e2809f013c052804100ae19fc44e8673123a195c32e81bf038221dc4bc89ad038a0b0c16588ff12722b8c17a870a838b19c44e38673123a046432b865b0cba06fc0e081d310ee25e44d681c511fe1c2c06381450e46209c3b18b7d06ae24e417a8ae28e17196c32e80c513e5071608c81bf0386074c5d789bb1756031c06a84a9117e066c1938a7d1271013e0e181c110ee25e402781c514a224720e2c04103a6015c44e81c103861c2c49c89f711fe2c040e2835715ca2e7c3954ae5975a03744dd49f78bc2296c48e868305960d5c26a872b93ee0e62385c0570bc20e4c385820509c61a0a385c057113a07040e1804f12f221dc572830f123a06fc0e281a703a6010443a897713562bdc47f82c3175e26ec5cf89c702322eb40a680c701b2032c391872b1522209c3ee80170ec61e1c1068b7d073e000c1af86e5102a1c2c03d82a911be0ce45864af7866a2bda5d8c6830bba1b8a580c2c105862c0448e4baf81ba2eb655a814e9757051c55acab50e552ea606e82ec974f13743414ba589ba2dfa5cfc48b173d2e8e29a84a8974311b42044aab86220c3c14e8aaa973f131420584ca966b1a8459a4b9d823224725cdc64d0ca21abc5ccc7e70b1d2e5e27385e1172b015c2084b938a2a12725c8ca1916f92e3e325849c971b) (ReplayFast.packedGroup 6 0x12da3ecc7d90805324624584a6991f1a445414c8d8c9e1692645c5830cd5009e07e84ab004e0582644c119190f2df432984b8990b193c2c94c8396aa1dfc3dd8a5f190312e43258b0287b700bc1ed4c7f8aca1f4c3ef87bb148212dc32982ec98fb2ad40a44a1994322132628c1e703c2220445284e118a131ee501849c93df280c4f74c798b4a1fcc3f78797105612dc3258c4498ef145c63ac47f093a12dc639ca030f7931c606e88e895672acc24d4c6f8bbe24d23d8c1d9093a1ec40a44c6d900e1d5a635c4b916160522634c1db0291319e3cb87f298cb08bc11089228fb31cfc3ec4c638afa16da630c10f0a7a19e262fc92f099e2eec2b14c5d86c2316e0eb8398940b079c06e8399140a2e4a5fdc399152a2fea62cc671099e28fa14cc0d90eb1086e14c821a8e0b007c3824bcf85c62f3a61dc2e502ea0c9a15ecb7d18762e5210dc21b04e50abe15e82ae98af0b0c1b182fe95e327d45018b1e8f0b1d0c3c24aeb85ba2bc2382caeb05dd018e0c5818d0366018c3828b7698ab1d7c629cb490fb60524528856298a303e425447698e861da2598c02d07b909461c0830d061e0944598454d897612f424386e90a99313e16f82e1076115363ce854d0dd5313616682cf0dc9312e33284aa94ef29dc3584c4985822ea2623c7270fad207e506881f0d5531162a286ba98870d0417b4c418f62052a61fc58d0c9e126a61ec31b016e17a618c831b0bd205b439a87a2985f12042878c2f0d5930ee3cb876a95132a242b04c39913e259c3d04c37914604043fc4c31868e30c261ac36b05962b6c5278b7c98671e5440e4c3185aa0bdc0158afb844a2bea510c515144130be40e87b3093530864cb8c20985b14f43c641b9835606e42b141a986b606a41cc4c2b820203bc40641a983520c6a614c6250b49309e3ce85750dd11fee16d87fe8c1f1794541441d8c1e10743fd46278c4e1af2612c87512ee2a0a611c86d12de2a0a610c86312ca2a0a60fc8bb068e236a3cfc8b5068e2352292c79f0a4906c60d8831a983b22d4077810110110c7e4038211063d306e22b845b0ac123361d683a9093523265a188409073233441c88c915053066022814e982f078c3754c1583aa0e62609c9a9002a002c00988048c37186c30f8b05934a2c121b8c37306e22dda608c1e10731303e07781010ffd30365fb82cb1209302e2848562981300cc018814c980f10dc21a84a2980b1f6c2b24c03876a0edc3354c0188ae116c2b2443d8f16127421e849e97ff07541ad839897fb07540dc814897f7037451241af835a06bc35f4bf988ba116c35d4bf7875a0ebc4034bef8d2615245f74bf58e2a20aa588c1190a8a2c425f9c0dd17c929362718a4c96d70bdc10a802b01de20121d0c2d5061a0c4453f83a116d52fc6240850909392fbe1b786be8ba70f3c2e94bed8772114a5f5ca9505d52fa61ae8a3892e3250c4b84be5944a0d745f24be78cda19cc48e46f38de628925f2ca95073104d609a84c697c70d941b386ea97c31f8c3c94bdf8f6a28342c84bdd8d260d745814bdb817604e25eac1e703b222d25e2c90d002a002c00987f8964b280c56e4b1188fe2d7c25c8b0b8f761c8a09ac1350ab6130257dc0ef0fe12b7606b851709392b6e3498b02853f16c42db829f0c6d2b3e35d8a49096d2b2e28485130f452afe236846914252ae626a8a4d8b961a0a515c5710b51284e2a08549150525e613185790e1902e62418111017125d6241849c92e30054009800b0fe125b652786bc8e531cfc394496785b62bea4b1c0b712bf05b454d81208e27128c2b383b908ce10521f2c4590e260f924adc1c7018204f24abc965132e218c509417b81da049c0bd815d15fa0144045493d85620e92483c2e5178a004a27fc2e509fe14cc0ba80130d420c9a474c2c3109a0bb4465c9f50ec9141635185048cf3130c2628679032d22ae2bf866a910f0b741c38ada90d70b94171842a85930b1c16486e890c3113425648378d4620dc193485d809202b20bdc2e5091e04940bd80c490b30df404581730645214e0b2815d09a204f2427c6690959213616182fe90770b0c17e45b58b6a19642dc483782fa10aa41ac94304da002c4a1826b04da004c3f8482795ba2ae240dc5dd1595205633d8a4c90270ce458848118d1a2c92407c461159d005e437801690132194404480590e620123ffc8350ffd1fe642187f88fe3212c3f847dd907e1f72406c85d12bd1f3e43087ce8f8f21ac3e347c3906e1f0a3d6c8770f591e8641d87a08f33214c3cc45cf88c2173a218c85908610ece01f83b2874f21341d3463b854218ea405c461145518e601e863887db11841f643e988c20fa20cbc461032d1df642c877c87cb11641d583e48863213c2184015802a10c2005c00b0861004e0098430802f25c400b480992ce005a402c975002d1ffe44380168ff3241c00b47f1927a005a3eec8e9002d1f3e4b180168f8f25b400b47c39156005a3d6c979002d1e8646580168f33255c00b477d92b6005a215c42b002d0ece1d98016874f0e9c00b43b5876a005a210c421002d0ec61d88016876f0edc00b477b8efa1dea3aac77d0ea91d2e3be874a8e6b1df439a47218efa1c82383c77d0e0d1c063be8700883b1f3c20e407b8f9e01ea001c7ff00051d2640787488e3b203c38e4489902a12223c5c8151615))) (q (ReplayFast.packedGroup 6 0x162467e89ee977724944958a3d125a19c4660891f18821c940a781e7177531063388c95126e2b445ddc92f09a633d2568ca1d140614545688b92947b24ac4928577120204645dd891f147a238c4528c41114a11fc64a893717261b7c49748a5924a031c06b88a506820bdc16d8c64947b046416180dd147a2ea25ddc9350aee2404366893906c61b6c5dd492b925633dc4234c2d94be30b2681c2c30d0e04645be88e90eca1d9c06a8a1d10562c9c356878d0d7a13b422185e50a4933de67b8cc29a0314643128a8299ff19c42678ba50d061b442e6819719d133de67f892d099e33da67fc92503ce15dc4808119029a1c9c3c1839919fb0d8c6514cfb8f1a33e65218b549947328c49c4cf78ce233d6637868299e7142c28c878a99e31eec25e4a6f85da29bc3564ab98cde2ae23b4c11907c633c425d86530c9e0c043b485a899e31f143e0876d0e860c0432885a899df326c2b484a899db079c675c5150ac52eee64a89370d0e1adc2bb8901124a0464258892f1776321e5818831105e1db43cb8c86950f1afc543856299d3122c267867118b2299c64d81cf0952339e27c855a93df325449b892b0a2a24940f38a210732192c4f7878099cb1af4527830299c704641f18ae499c3041453c4c51819a036c372496d8b6e16c411d862312da20ea5a0c783103a33546594b3f81f212ba492c88118a224942f08cc516c619b43388cc1125a24e449785771202325449b891f0dc60d8c59f8b41125532be3388b80967f15742bb8901192a24dc27086830cb619b436e8caf12722eec48f868706c62cfa667c67116b931464408ccf18a12f862c68be10805337e345881918d61ab265aca0d124d31466518939196a325449b86870aee2404660891f06c60e6463786830cb619c449689350db624bc5818b3d192a24dc283851518a224aa65acc95126e136427284e11969333e440877f14be330c2bb8901192a24dc651893906c61e3466f8c6f0d0619c46674cdf89b213945dd4cdd83f2336e07c815e99b3196c2554cd78a16335634586ac99a31ab43558443197f142c3ce455f8d0e1d943b38a1d10561ab42af878c997b280c24d4cb5997a24aa659c397073e31741af81e9150531fe33785c30d0531ae50e87bc989332cc2b04c438a8e14fc5414c198e861ed25c1c0d503b22dd65ba82f294df031c28384a894bb0bcc1758a1581b20b22493c3bf0b7e15c42c8447981ba11e4411881d14821ecc5c1447981ba2c4c3568ba90c9611e2490c6010f3915de2bb8847998a24ba422c0c705e515de2bb8cc28b570b54621457794de211c11d855d196a12c465f88810ce6325449b88451242249c0f38a150a0e142c28a85ab1256031c49a86cd12722eec343824f174a24cc49283e3183231243128577188a29742d64c498f1631243c1839918bf0d941b38a829893291c3f784b7097a193c08b85ad0c522dda60cc46d008a15943e987d70f761e5425b840508fa0ee42564a6f992a24dc28c8a148b57211c11d855d196a12c465f88810ce6325449b88451242249c127893314de24ac5d2892507c624d436e86cd123e24e45dd81e70d0e30642d58c490f8a1f7c4118831097a1594593878d0d76045c23685e506ca2a0a624ccbf1102079c65a87890df20e640a7814906aa10040878a5b18fe238a60cc6870fea1fb43f787890df228744158399073e053c59386bb06ca0d9c04b860e8b570f8c2d485ab0c9e15dc31484b718d61f1408b86f918322a0a537cc95126e145450ac9350aba32d42588cbf1102325449b86dd0d9a247c49c8bbb03ce1a1c502ca6f0d59248e1cc8a150299211e2ae8cb5096232fc4408673192a24dc4238c6f0d0624d436e86cd123e24e45dd81e719a2238c502892b1892141c62f892305c20c341888355021e320a491c847124629fa62fc007005e00ac4278a7e9893325449b89390d0e317c536ca6d0d59281623f80dd140a2e4c1aa87b9061a29046244cd383b628b2668ccb509620b5464a89370ce60c341aa8229046223144988609194624e4593881714be1e34667ccc5177516e62e685b899971b141508390996b332c4928c95126e24d436689390d0e1b7448f8cbf11021b6c49781e7125a0be44228927196a1a04267892b0a2a28843568367102e208c41087eb0f121be43ed839f0ace158c152809f0d722f8c38e8ccd00820fe420089f104be24cc11d85aa999b053c0a680cd0245332e49a892d0ce613542ee86829993314c4104c7b98f61f52663c4d30d0532fe65f8cc58db624d2661c91f19831b7449a4cbf992a24dc65a84e1125613642738925194632f6496847f125e145449c8bbb0d0e1ab440b881d10421eec3d98cbb8fb62a8424d4cb9825e2d9c26186690d8e0c3a65bc6a914da158265accb1126932ce0ad84b6996319cc2ef8682995f141c28e84a901f22292491c2df124532b62ec8682995715c4654c58f0fcf1f9c3584ca79412238a652c5450a8e1de2651c6cd1269328659383631445327e12c816298cf319c25e4c9d94820bc2542ca851099326e26384c1039e02ec09b42e985d22d52640c76b0ece1e5c4158c8094e729cc2b241598986131c0ac866903a22f0a64cc30d06220d540878a4b0d810f6e1ed859a8e071c243818060992f17343414c958daa24d2535ca6b09352e261608b88991f1a3c6474c9388fe) (q (ReplayFast.packedGroup 6 0x2da2012c02504bd1f2616f8ac285730b7c3e442b1891e02ec2564139849e0c42060c0c10271071e16e837906620c3c186824d0492343c15882b9011621640e38b3504e517c62b887eb0d0e2a0c37586010c4a17c43a485ad1a6b083c1214d3386ca18a435e49f783c2145c4fb47fb85ee088411787fa9a631a342bb4d2f94ca34b6110822f0f5934ae4b38d29845e08844044d2786d62b6a692c33505ed1ede06b85210f6e1272691c69905ae0cdc1934d1f92ce347c16c8d21845e1fe268fc8a312ce0bdc61bc221186d2fd63498bdd05962fd268ec9cf1a371b544e64d1981321bf268bc9e10d96278a68ac6230b69344e4dc8d118daa26da2d7c5af1051343e19881ef0749343668686dd0db22782686c94f0daa2542685c1c512a63426366894e9a0f1b6c36f894e9a0b276c36e894c99fb0e841784c83928e1b744e14c7b903a2b5a5d5c6e504ca17c25cfc5fb16970a6c1394b17800e08e231fc6870a8a18fa526c5150fcd0dc61b88b770a921afa4fbcc7b0ac5094e5798252838b1b440e249f192921b744e646c58dba26da34ac693150d18fe28e81db140916be50e8ad6860b0b2c1b5830488170ca43998a8302da1a5418d4139838e04e21d1c0d90086053a1d0c75f13f6289c40e8bd886430b7c1d942b38b6e16d431f840a80ab093c2e6868300aa0e8415986c507460c34185866705820b7c16e803b0b6e0ecc2bb83e107d20c842738ba5149a097c58b8139045618fc03f82bf0db21b442d788b310f222d445888a1117e22f42a280dd0a2a31d22d7c9cd11f616bc178875f13f6289c40e89f71372271428b8bae8b5f038c06a888e8747173434186c5049e0a8402485b7007e0fa419084e704be29fc31f83a28093093c2e685af0816012431f825e8d8b093c2e685b90b662e7c1f4866709ce29fa159c3a100aa1734341824f1756001c006801105c20c4418681cd0d8a16e42d983210afa097c11c829505651b1612782e1061a0d541888127039a043c00683a100aa17345d586c50bf21b6c36e86d5055e27c40208b4b1906224c4a48b8311e9320e64188ff11ca23cc67b88fc9907320c448889d1106226c67bc54519ab0784660c687195314745024c8383b603540a387250e4e28743c181db0732254c4a889f38d0e27ca5a5c8b310f222d445388bf15eb151464145f985c20c3415086c50622030c20585f90c6d0e8612783a1097f0b845a543a18b9a1a0c1fb824f0742097c58b863f049e102c2db84bf06220c2c1d1c2df05ba0e8c1d98ccb045601fc15f440b8cce160c18686c50c6d0fde12785cd0b7216cc25f866706210e862e68683049e012425f831105be00941d940498072093c2e68bab0b7216dc32f86670b0a0c441868c03039a0a84024808a80ab1734341824f17560b54188830d0076073402a83a1097e16e42db86c50542197c2c288150116300c157804913e10e8612782d5062200ec2e68a7f16c60fa42db822f0442197c6014055849e0b541868311039a00ec2e68683175602ec099812705ee0e841148cf719aa097c19085b900aa332a190c40b07d101562e6824f05aa0c4401d8bab024e04cc1d0830d017608a417b8cf719aa097c11880c3039a1a0c1908383066e19ac045856f00aa0fa42dc88150c461b6c2748af507ee22744e889d911be27944c681db0a3a18246548cfd0d610fde16a830d06aa0c440878cc11136273c4eb89c51316076c2a286c1105220bc3f187970fb612f42b283f707e21642660c68719821af267ec81d10421f943ed859307f6159a660c687105220bc50e87db19822b5c356851d11a9330644a89c9137e076c2a28a2c95eb22dc44f88bf117a22d456b8af5198133de365838706a1335616a824f061a0c440e682af052a02ec17b81330b9a20541c883e9066e29343714b0985ae2c2264bca6b0ac12ac63378c9686172ac41854cc38fde20ac3f98797096e192c35d4c7987c6151463c86490c9e2b3a660c5df0ce61b3434188bf099e1a1c62288b2994f1a2430086aa984f0d5442649218a1a15042b143138ae6309a156c2b9055a0e04045812b0625148e097867d09a2299a288cb9915ad037e2888cd4819f0bcc17580cf01be19341638b130dd21aac28885231241094633d8250994705940e08160992b12a425380c707722adc1794c6f8516159c2b1809f03761baa492c28d0512169a462c24f0cf60c320f7c1fd03dd114631885830b6507be0f7808a833b06840ce845100d5229604c80950ac906fe0df86b0908f1dfc5aa457798de330c65189250aee24041b188a50efe2d5442348a5994615dc48083631982285c45282a5165a1e044fa8ca7192a231449b4cf5899e1a0a452c577120222940208c95126e097c11d883b11c623161188229118933062bb89011946325449b8687114a010449286ab102e285c67a82a504be08ec660891f06c632840a1830299eb325449b8ca30d0e1aac41187890aee24045968cc2998b0a9412f4c418916133c254475186be0d8437887090ea2310428585190f460aac632c6890c0a1aaa620c7090ea21ab435886890d162a0c30682aa97772efc1804a3d83ce0e7a4f7c3f50df924ae3e68556914b211c4958925114a238c64a8937125b145423c48c5918a182449848a5947a24b4338892b17022eec452891f198a24bc4f78231126127be24b85771202) (ReplayFast.packedGroup 6 0xafe53e898c82d72f9c336816b11fe0b0c44e801110ee202c33886730c06182c4c684e7172e015c209876313a21b7c36d84750ada05940b1802d017604f41ef87ad011208b415f8af28ec7139c02b8413172e0ee44dd89c708fe26b42ae87630daa279428a8a368ec72e5c22384e708f61d8c0548d5a8ec7001c5cb844700ae139c23d89ed01521d1605d81628c1719b429d866d0c16276400886030466088c3d68671138e26ec33789df07c605ac47f847f17ce196450487570ebe27ec51387bb103a12ec08787450772166c2ff87290cda00444dd8671138e11fc32d865d0a2a2e4c35780c701c61a3406288bf02ea15da3a2c0110cda05ac47f8be714121d7c5138671138e26ec23f8d5f1716126a305c66d0ce2271c00889bb0cde277c5a989e50c161ca65a589d08c170efc23f8515093632d43da416b82d6180e3368b78880f15c423f83e3077e16a460c849e82d705ac336889d0cfe004443b880b046208bc02b83de82d719b444e867f0ce2271c00889bb0cde277c4c6816b07d70f8c23f85710b7e0efc2c887e10fd21eec3a28a270976101c24f810f0082031c0b04195845e0f7a092c4e1024904ee23681e508121ca40a64125800e19c4339865b01fa012c0138091994604f2008c011045e19b432d8011005e00ac25584e1113a02444ec84dd131a136c4e8822b07d6237a048c2330021013e136832a80230044336865b009e276404883ef0ec622740ca81251a1e136c4e8813b11be0fac19a8500827719c4339866d0cae196c32e821f06721eb40ba8c3b018a073409d43eb8cda19bc4ef8be70ce2271c2df8769047e090447f82c3023226ac43a897707d6032c06c86e50ffa0bac2df83e30eae1d746468a0d03a2180c31643eb8b7e0f8c2b882ef0eae1d7c3ae87bb169228340a481d1078207941f54125832a2f9c3368671138e0044027809107de1d8c44e8119018e041407888ff0f5a0b0c17782170eae049450b8c26832b19b449c866d0022013c04883ef0cb606543d680f10cfe343a0cacbe7059619b4008804f01220fbc3b1889d0ce2271c11081950c151d8e32d84e101f2343a305c8ff05d6232c5be41958cda06545f343eb8c06182c2a640918cda004433889c717ce0244063810501f203c447f889d0f5a0b0c08c821705de1d5c50b884d06aa049449c819586ae1caa092c6570cba0652048c66d009e2764008865b131a1374254853513ca29e44e8850713c607144a9809111fe08a446f86090fcd0246336898d0bc2137433889c710ee2f9c161809105d6015c3ab8ae91036285c0878bba81230b0c4d5889d0232079c17587570ebe285c3dd8b490fb621344f58149029a159c1af80d91a3101761ab88e8809f0044336804f01e21d8a027c0110cb629ec33689d10cfe19b40088671138e19bc4ef89ab10ea25dc5f3865b095612a422583d10a0e14d4295898d13ca20dc1f185e3046208b447f88df0586342c66f82eb0eae1d7c4fd8a170f761f6c40e89eb1aa21ac43068b41054e2a0a008c66d10ee202c4d6866f0cb622fc6af89d100ba02444f185df153e138425584a9038a1b5422585070a7210bc55a8d0f07d60144027815f002204943b1c2230f5900460af866d0daa2f9c47f82c30ce219cc32b813d11fe279443b822d05d60d4c00889fb0ec624e2027c04f040d0fae0b281611946166456482af040e191c04083ea956b015c0b284131592058254fcbe70cda23fc1618671138e227406a8ab5103d27b62f0805702ca209c0548412812319b45f388bf1abe017447f80c713c627444d5887512ee07144a981e105e61d7c4fd86f70f06207436a89e5153e1d641cc80910ea1207e08c8c688df71bec41d405d8cda14ec336822911be0da43368be70ce2271c45f8d5f13a2358411488df00ba14740b587e78cda19c44e3866f13be2f9c32d87e7077212ac26e84e1131a22741f181d10fc2207c3dd864b13d91f9e2b887e70b250da6304816b8462276202ec0c701e603fc3d6889d041a04640ed851d135621d44bb81490e461c943938a170e6e28743c1818d00ba358c4a9832f12720b2c0b5836905fd358e51e827d0d613586110866d14ca1eb26afc66d1695357651486b09ab701fc028813d02c53566293852d00290f061e0859096971b6c4f14837935a005400987ac8a03259c69641d18ae216fc2c7417d83a214042ad401182fa0b940088007085e20dc5a5832a991b1eec3f58c8d0975355e127867b0b89318e4188773163929fe1bc82dd061917162e28c628be72cd453f43db8afa16c414f84250be60f6a1f4c03f07d10e0e16e824d07060c326aac4a7095200b405d83b69aa7108c27c8b3198822cc42534cf58ce233d2515c5bf14551f2600887c8995716fc6554a5794ae300a0e4c1c90721132e249813309950fde33983f70d05354623681e90acd353e5418d4d88da15926a5c33902ea068a5bdc5bf0ae22dea6a4cca719a1351e2a28b030c9612da6a2c311039a0c3261fc3bf0a2a16fc61f4d438d0e1aea6a0c3bf187d34c619a8d309a7f1e5c3f44d3d87c6046463385a4987f1abc40e87b30fca30fa69dc48f1a73088411783b49603280c50e8b009a6f14cc295800a9a6334c43554d0f895612a422583dc966b00ec01e8310837f076c28e81be871309341c4830c958716fc2b883bf149b1f942c84859949a)))) (q (q (ReplayFast.packedGroup 6 0x20c3ad47c981061f22518c0831461204e041881286fb020c1be481581062052045c083011507c604181f0942328441754bc782060f5c257490781062f1c483800b18052f4e1dc84ae9537181c292402d894e00b425440a7814e02ac12f4a7d8b9a33d2105c20b05d528de2c186a1146d028e05181a493e302dc0b68a9b024526b616e8576843b310407881030ff20ecc10e49a98daa22ea4d2c563086e15924d0c35d0731267637c878906220c340878355029a0e740208cc493330b7418849958bbe276a4c8c36310a925f62e6866f14e125662a28c8092870b0c06e82e88aeb0d2c2ba490d88fe038c24e48ef943a2ed2467ca41143a29ba446c4d90ce232b242ac11918e11df61f184b68e43019c0d146438e422b2a310c1f90749165e2a28b228aeb03dc58344658a0e2ed2231c0ff14e2165c113823708bf123c1da44558aea1c32041c9a501061b744a1408388aa267404189a508be11942ef8647054a0ad436a86db0d9a233c4d48999135a18246718ad70d0e35141aa835d102e2ce448685770fd6223433989f105ba2684186830f047604bc321899488c3043c25e44559ac62694232845f0106174436e89430daa26a432382b5119e1b344d686db13320a9431089910efa11842318c59132a1514343895910aa11543418ba509c225f444681e719f628f459c8a0506ca0d9c3c386050c1a142c3ed8d4e8efb2694232845f0106174436e89430c8e1b344d682a50ce62fac4864621925a02744468ccf1329186632982ea8b9f0cdc17b45ab85962ff2213c1050b55020e2ff89a5084e020c30c85cf14fa18844ce4643813a26445d28b7b12f91886310822911dd18862ef86dd12861b344d68b27102e207450b87e50c4208ec33f890d049e26842b8846108be09542c981d107722f4a310c2b50bbe1b344d68b27102e297c36d89990c861884486464388c2118c3398025043e1df426586428c432c9c2ccc82308532904504441f85522a0a041c083134a107c36a89a8883f10a420f86a70c4216646b1c23111dd1666214841f0d4e188436689ad0bbe1b6c2cc89989abf19cc0208b4d029919fe161836305f916662ff8b271046290440b8a5f0f76118422f8463042a0954119859914121df4207890d12fa093c33984cb05c226844ca8545177a0f8c1aa8b4d0979020e2ff89a50852107c6af89a90c42020c111823104661df447786db0d9a26644d68b27102e208c52f8a411412243425f864385c2265418683551779020e321865b0baa1184041845f002219c436d867f132a2664119825f013a088c2cc89910efa103425580ed00b135863c582a705522dda6afc6d5134935565208a0a9a8b2cb450f8b2693e3172412789f09a83031c5034ba799ea2e9c1f44d379a8a0e0c0454d1f89c6134c1f44d198a2a29da671c397143e2b5a65ac1b7029132964db88fb113224b44e64c8d952a281a59dc75d13f6283440e8b3a98f728ec0a44c6f8ce629fa634ca1714be315c31bca510d7d0a5e14b8636968b19cc5a24c4393c62ef44f04c2f87a6040c2554c2b81aa07643ac4beb85862fac5964c2789b2139c1f44c258d9e237a611c8750d9e218a60cc91d0d9e244a609c9d90d9a2752607c1a1034602840354bfd86d60bf2540c9f5143a2c4c1764425884a2a024f3c4dd13cd2f9e066897486f7060c68f432386f60c8a5e2c9fb18f52f06306879c85271afc14986ba976701ec4004b8b8c123502357c6090d5d1b9e299852b17891abe3468a2514521aba2fac5f50dcd2e1e2498bb296d327641b18914843b0b7433e848b14ce316409a803b03961a8c52284f9065a087440d4b678c0e14643584b418d0e329c59386ad0c0e142c5414a1593ea287417982eb142a3522531ca6307312c9628e81e10a8a2a1a564c521170d1a96601842d08561a923a0c0f71a4917762ee8ba683d71d040f54abf92ce2aae1108aa7845e2012550c4a91a6e343a09bc48b147e326c0e78d0f000e04da54fc339064d29f630e8613182529ee0bc81a2946f09b430986310bf914160bc8504942719942cd447581ae11d21edc66f07b504ee022813a82f700340bd43f78b9a0fda05cc0cd0171015633d805493e3118423285b4813b145434386ad102e297c62287bb08fe151440e87b3093620843ed8aa116060a4c59181b708ba00cc2b18561013a10d45b649ed980231ba4f5c45b157d0ace33d82b28bf319ec2fc48598b7e21624bcc45b194923a622d8c429197116c5e0483788b6284a413caa7104d206e3328d54901726ac61247e79346308a09ac67d02691f2659a8aaa8f63003c3e447638d1630ba167c2d112f102e616780b88e0b16fc5b443898cee0e2230dc67d16cd16e633785b88ba7185c2e943e5806e0f9225fc67d097d132e33e84ca8c2b341c4f8460b820a30aa301c0f7181d173e30a861a8a0300fc2e743ed807e202a177c03f07d9065e01f819682d726b4005883680230044685409586821402008cbe702d619b400889bb0ce2271c08c847f0cde277c4d5860311fe0b0c06e82ef0eae1d7c50b87bb16920c045ca8ce30292052c5fe8241012a1c1437e460397ce05ac3368011137619c44e3811908fe19bc4ef823113b215c430188bf01ae11d40ec89e502921b5c3928b2513a1180e280834b066a279449c82cb06ae1a342b6cb7d0eda195223ac5210f61) (q (ReplayFast.packedGroup 6 0x95418841f591e623ac47888a10a8a07d2499c4e109ce1364499854515fa2f7e2a2809d1b4a26a46c349339b36217c4b089811166369407185171266128c24e83bb0ca6192c17888251b4d24ce3d787b90f66297c520873d0fae0bc40c685670c9a10ec6d341bd8ce60b84188824d001a06f4434c25502b9081e3398ac109c213642d988691266012c103899f91f226d44e08d7b117124ce3ee87cf101a35ec3e1420790d219cc56084e109b205744cf857706ba2f7c2bb835d1265070e0e182070721267e0ae88690ce62b0427084d905ba0c3c1aa899f17bf1f743e7880d0f862abe2a28da4933f0d54499c4e109ce13641198933133e2abc47588f1114216fc23f851715652abe2a281d3155e2bf64588cc11a252abe2a28a6b1b4a26a24cfc8f71b0a26ca499c4e709b2366c4798981116626fc2df83bf16b615c45ef48698ce62b0427084d90b662abc2bb869306ba2bf447c886912d6267c4da89c10f8e0b1423f8d8b0a8a2f7400c8933106220a428985090ee61c4418d83190bde084405b8a0095fb19cc55785771582138427384d915fa012c3e7880d0f322f741f1882f0f2e1a5a57ec6731b5205740aa81ed060e1a0414a4aaf9b520b7457e8aaf070a2cd404541eb87320e5c04d82a703d51d1e07a8dac837b36a40de42438dca1d1c121450d94be14326d6c0e9101136ae1108cc5845e1fc2647c221045e2032563c221045e1f3a490c23113ad146e52f87bb0f1a262c6d589c48a1b1eec3f584b70c96193c35f8cc50b5106f60f6808a830b0f8c2a284bd148e20ac0c2416983c215141f1869306ba2f741628a87106220bc416851b0a1a1e243b987970fb61d0c1cd831b097a12dc6498169016e193c08f871b0e3e1e2c1948625051216b20c2c1e10a8a0f8c25e87c50f761f4c4908c930ac626940c28367158d061652086bf16361b043478629150606f40c282f0958f0d945418c8f0c4a3112557c2dd1b522abc667830b060e0c3c0f68173158e195c0ae832d0672012c216821a9b570f8c6a34da980a207dc0ae4c9f83da327a51fc54513850c1e6678a3f06150a5616e830707220a5412f4da78d7a34cc31288369b4b145c0f08a870c9635c2499c9330f8e012c349835d02ba074c5434ab38ae20efc559859083eb0f8c0f0851703ea1a5a6d1c2d50e8215dc5ee809d105e27744c5879707c61a5a6c9c2d5066e0bdc0a98b47042a364a387c5210e1d36866368a0a9b3f1a1c2a28bb5140a337c41081d703d21f6c541856188d215826cec09d13b9366e27089ae9b330eac1d689610a8a12da678c3e319e1365e45c83e311593656019803709790196006817500ca022a654c1e11951165e4e285971371364e16a8b35066e1a6458380eb01f6300a6c8c6bd0d821a1c2a289c4921b145c48640a385ba26640aa8b350106054c0514d4d8a8a093c33d8b030d760d54311830d0cce1402649c1df1a99316e1b38c5a8d2f1514649453194be1eec1d58d4712c11296019803715ca217a1dbc5290a62129434b866b0862002c00a8013076d363e4e28bdd126d36360eb856294d7151423f809d117a262c4eb81e10a2e0efc5358562964b1a1c5924d8b8a8a2b6c5248b228b0715145ee8829105e28743cb8b231372234456b89b2852f16dc2da8583052d16ce127867b184e17342d94d898d0e2b226c3c9c5137235ec45e4d85937e22dc6bdc5451af5360e54a8a0a997b0efc65e4cbb88fe20a44178a030f2e32ea1edc5c307b505560aa8c3c9b0303a407a88049aff03a407a87ce9afb03a407a880c948730445218bdc9af711fc6b84505891a1412387c0e30d0e1c3c3298b84816b1a1c28a86ad1046290440b8a5f05d60bcc05a82c701ca1b943748b7717c615243c64c3d83ee1f220d8c1b1187935e61178d0e9aef2b9c645c5c70dc51a5e34b8c8a9aeb03cc0838c029ae705d40624027825e1344291802707652fae1198bea9ae3038c4fb49078862241a156c24f055935be12782ad04bd35b602580571a1d2e665cc86aa9ad703f402581649ad308040f9808a9acf04a40b04cb982be059409680510115327e0fb808a968b1b3436789cc967f14d459f438b966a0e2c57646c989b232e2103c081040d014e02981f702c9186e2ac86c88ad71394558812f195e2b9c0cb861b098619a42b58c9f16893456097815915ce16ee2e685e1032d16ce2db85b50cce0c44186812705420122293c23b07c23452280c5bb0a0216ca266c527099929fe0dd8778838f071c01e8a7e804b199c12785b7004a0c8264dcc9b09552fae12783210b8928fe126808a841328342c941c18342068c0e080a1041114b619e832686430b8419044cd8a5a13345f5800b00260ecc51f4d658016004c00a87ce9ac7004c005801510110f561ec83d508623566009801507612f1e2998bc695ff0b7457f4d4f96760baa6a2c6d313c134de34f82dd0cd500fe01d803f098d333e01d803d061531c61dc8c70998b08ec1aa830a990303041934c718a0e12ba539c1e714e60e6209bc48b026e131a5fec3d11426279a041c0831a6d2a860418aa0954b020c5524beb81063562156c0830559071e04181c682b3020c0ac41ef810607ba128c08304a10abe04182ae8017020c00540138106004a27fc08309fd05ee041817a802b020c00a438181060e021c5c08307152bb60418aec8eb7) (ReplayFast.packedGroup 6 0x57c3e482e115ce0a562ef801681eb03a46bf83fb0f8d013605181590ce6021c0268a7101f22e8c2ef8ca302ca043c37181f715fa022c23e8383138615dc2a28a4b17b90136051867316fe028c339808702b20134095810f15e6302c04581f702ca03d414a83910f8e092418389da87231514063867307f60e4415c87c5148e0d54520882b1709302e339824d070615dc1ae83071647270c2a28bdd1b1620bc4da879707210c1e2ef8b22852b04ac3398d7f05720a54183404d95e60bbc3398161158203d46bf87c707622e5c1fd40278cfa04bc026848b158203b401341598cfa05625efca1d15a514063118500974703e40b0815f1b52012c3e48669189e12aa5c2cb1b05e1056602680e902b1176e1e885db08212c8e157825e95fb03e45d14391964612f41f1897e815302a43e44159825e01340ac8ac101ea0eca043c03b007a02140438ccf13320e42579c12701d20582561cc8b0d052ace1628da0942319343248a1094370b543398a5b061a267e087823b126514364588d970d2d11863dd84610a1924ce5bd83e318cd21a61cc877f0f02297c4fa8b1b05d521161648d488e8f19cc0acc12f02b11d06520884509551a560db84b888cb238c5ee88f2864311942544207934a27a4541404d8cfa04bc0ac820702c2065c0268320840f19f4097816102be02943e441bd83d20e7c0aac09f0ac9054e4d2879c823f150460540fb9b062682051c5b3014627444ef84d9138e19cc08f88ff02aa03ac07d81530379055608f88ff09c226ec23f84e7131a08c44ec85bf1566055428b88be823f254c33984e7131a0f8c27089bb05f204fc08f88bf02aa054c07a80e9037b2b043d641578daa27920aac4e7131a0f8c27089bb02aa043c57287bd0fc6055c49389d882af049c11182330f59047e23f81e101c6145c6b8849d0a7e151c3d787b90f661eec39e881d15ca062c05b89e3023e1b5438d89e50e5e2b4c0b741558ce62b040aa804b15fa1eb20aac67316f206f2051c5b309b219cc27384e10146272c4de89831362055c0aa8b47047608c44e485710b7e0efc50d8b7a82ab19cc05185b31396055c56084d9137a13844d888f502aa031c3a382071169055627080a3136216cc4e5815709b226f40aa88b501c6081e6c48d1c82af13644de84e713060f8c27089b110ca043c093812b02ae2b943e0874302d2081c15789cc840f2bcc12f8809047608cc5bd89c882ab19cc10382e102aa21a418842078ce62b040518809009606f40b4c5df1399028e27085b3014605a41038945013a3432103c54509c2139c3398741044208a41178231136a1f1c1038a6b024e22e46c98a5b03c2145c2bb83550d291d062a284e109ce08a411882070e8225fc64788b113660f8c2df812703c214343e98a2d1a251d06273867314d6364c36a857713aa2f7441585af95862622103c2d50aea1d046d1857711a226cc4dc81c38b5e2f720b4c67309b227040b480eb01f6054c56087ce82d3136427389811b3619cc1148231158e234c4df81270ae216fc1df8a5b168e164412a82570fca05740de881d03862b5c6c989c481471384273867309b216cc0518153158205a4472894d128e24fc4a2854507f60f8c10388a682d3138426c816911f226d44e0847f0a8a35c445c80f501d21f1a0b4c4e109ce13640b4854507f607d461e88b119aa2f7c4db43fb8a8a031c6be80f501d21e641f1801718ea1b5428a8d8082d3031c27084e709b2366c479885f12c226046bf88b302d2361c1f8c6d5138505a628b81e10d0e33545da8b85102e2074410864f0fd6297c3d987db1a66128c2b389eb07f60fc461440a389c2139c26c85b302d2043c01d81270256055c051894d128e24fc4a789450a8a0f8c2ef82af16462bcc12f87c10fe208ec11987431456252a051c16909c213642d980a3133e043c27084e709b207d44998c3d12fe263c42d895d030a22c261ec09d03ae2f7e36a8d86955f177c4db81d78a8a11fc6b888ba8147138426c85b3014626d44e08d9d0daa276a051c16902ae04ac093803b021e138427389330a8a028c4bf83e3136e12f42ef82af0f822bcc12f8743101a08ec1198b7b1365028e2a28127021e139c3398b230f82291c3a1882b17ba15dc16e80a305720c3411d809d17be2dec0eb8aaf002d2f7e4c486d513152abe11989d483af1b54402823313ad028e095803b0ce6043c2a28b23148e20ac5ee85770706022c04687c50f1211fc0ab84e706aa0c2458186c10d1e1a44314868104be0a941578c4313120cf41f180a30736141c0eb8c4908d21f9a499c1570256049c273867309b2366c14a830705721f3c11588d3130208cc4df89c30ae216fc1df85910fca207456b86d513890c1e01d830904be0abc4e142958bbe270a0b4c4e109ce19cc26c85b3158205a4472894d128e24fc4a789450a8a0f8c2ef8697148e20ac10388a7037a012c3f882e1061e0d543c68d0c840f038c63b41bd82ba36a461e81ed052a0c1a0b4c4e10ce613642d9820705c20c3c1aa81bd02d223e44da89c1155e22e20b4c1bd0ce60b8418783550622003427084e709b207d46bd816902ba074c499416986aa093417c813f00a2022c5ef838512fe263c42d895d116205a42bb4d7b89b2139c27081bd03ea19cc170830f06aa22cc0f08d7b02ba24ce3e4808d126535ee3398afd85c2))) (q (ReplayFast.packedGroup 6 0x145411e8a5f0ce232b448a86871216241442086090d820ee41e183bf121217842278b9707ce119c1f08917196e159c699854103d217c2360c7e50f66321424d44c389b204fc15184c30a4e14c628a8363058602745798121132625845da88171046208450b8a5f0f1229043ed8c570cfe06e462e8a07000703940014527813a14364798221045e2a643e744c3984e139c26c838d08d723f4110822f153220121c6c9c50a8a0d8c6bd846b0a3617642938c4e8547246c04e8910816302c447242538a2a082a029c0531a21081e2dd880e83af078460886fb0efe1e1c52f87db16061b04649868f0522081a055ccaf127d020623d80810156094c053405380a605f636a894e80a735cc1b1805303c2302c0be86d51562075c47d8a3f13ed075e36a836303c2302c3388caf025223ec0cb89f70a7a0a8a0bec36303c2302c26c817d13ee15141f8405380a635cc36a838d0a1a1b5409f8987101a075a1c6cd7300a60e3436a80270986143645d834b145d130e33886830daa096419e88ba84b30b0c2588363027e09621c6c13f09b2139c613838d145e111e1a589a8871b261c2bb833d116635ec3dd846b14b214320fac8ad195e22ca029c1f500a50a8e26184c1007634e20faca99044208bc36a801680a735cc1b1805303c2302c517417d8a2e060c26c84e7184e07d447988eb11f211fc5308a590faa32f447b40539ae61c5c36a88fb0daa05f402981d783ae22ca029c6d515620bbc6b980270546015c2f08b970826111c029847a85470fa429883f082fb35cc1618363004e04fc25886710d0605f412cc38d0aee1a4c37787570efe28944d08397018e074c152816502be00e412c810f197221343b287670ee220ac18c86bd04c20a8a0becd730daa22ec33886830b760d8c0be810f039735fc426417d8d32131c2618669039605f429647178e2e28be36a88fa930f20944afc6ef0eae282a38bcc2709ce136438b853192be35ec235c363191604742a28c4308fe0b0c5798a170f76297c298867f0d2e2c0c360823b0d1e1a4431182910b4616e4235898713a60efc5c28c9692bf1b5452c8d7b06c6151450b87bb14be19fc34b86c10b46276a38dc22b002d1c5e26c83f080eb0bf403a82fe8ddf1a4c1618363142e1dbc52f8c5706362fbc35f80b709e6257a1cec47d0c9618da1b8c2c3145e1e6a11ec5491b1904860688c3c8007000c090823d17ad06e60f4839d013e159a073ca99191d02c61108a99198901d66be8075093a192c63b86bd0e3e0a4419440759afa02c4090871b0e3e1c5c19480e70522008c57b40038dde000c372871f024201d403781b906e21a3c5654825941620945ee4d858cfe35fe3b289f5141135f622e845b0d8135ee3ab8a0883ef28243ab875f13f6285c513878318ae19fc62e839705520a24194871f024231dc068849e80a707dc02980e91ab535ce0138aae825319c424981290d0616ec26346798456087c3fc40eb81d6124c094816100ae19e2690c2211a4135c616482ea9773254407c8bb90a3a229a5dcc0c71771339e3388c4109560f440cb8c59098e073c6734d2585ca19aa31bca1714be18dc4264d15902e1ab2561c66f15852f1e10f83390cd21984246848f076a0c945e3826d00150d364b9868717ed01ae1a6844d00d531a607f85ce8f370d8c634446b8c561e6c401846b0de133ce50b8a5f05fe31843c64c8d83c214745114bcd8eca20a4426883b0d7a043c11d86231799322e4ac884c8a4f285c3dd8a5f0a4d27de28b81e1150e192c4fb4c7788fe120c090497581a225d2633c2170ff1313e6ce89c08a4f20ec34b85270d81310e22c845d13261a5c52486c095e72bcc42f404f85ca05d40278012987f03dc16b8d24987b120c27d4c29813e07fa530c54514c1302e0718411991a0e621efc3df005e10425c2c5130f352de604c85668e8f03a43a349f78d2627dc2bb80c70b9d288e5118bb495ef2bdc35e4b43806600d41814b2387aa12b2014c02907b92bce019895916852abe36a891894b31b541ed474785ca1d1a2e7c2d70b9d1d1e09487468e33000c38c80e694970b5c52c480d867a15da0aac09b02a91f261b1835d12011d1e2498d728b5f343c01784aa8aeb33cc5bb40a3836e12f2013c02701462de4573445f87d627621c8c68d1565009e0518027009a19cc5bf8cad15622b9c0cb85df0e8e253c37189d50d4e15d468e85df138622ec4ca8d130a8a29842d787d6809b06140268168830b015c025803901fe0884118845f1a1d05a607f8161045e00ec1108d39076212aa07ac23107bd0136075812702c1009e0518027009a19cc53885df129d01363398b7f156203d44a389450ce632b44a5894d07d624fa013c0a31562009c33981690d05009e013804d0ce629c42ef88fa809b009c33980a301ea2dfc47888f30ce632b447b88f907d623aa013c673004e05641c84027809a19cc051839114e22e9401385df0f92043c4e1899511762624436896f134606123e4c1611582160e07683fb81fa005a1c8c6730146013407a8cb10d062abc4e140f58ce63452026c04d0096014402b80f50ce6056612e8a7081eb028c0ac8673010e03d408781270256022c1c1857706ba2c8c33983830aee0d743498cad0daa0e446c58583043e20321c8c9c1137e26bc4c087cf138a087c61f860911a503d63398ac101ea) (q (ReplayFast.packedGroup 6 0xb2c631411b89ce260c1f1847f0d0e0d8c4318965132e285c3dd8a5f15ca1af4699811d023607b42908ac9144603840ee8b29059a255a0f6c36310c6265c09f88b50f3e30fc0f5892f0f020b2c2d585a10e2107a600180271226252402989cf136207a40f6819b1586272a103c363142e297c33f86bd047614020f6c68706c611f423f89bd0ce218dc6bd41e985861a1c1b184d9184e26f423f819b13961734337896d0ade10a432a419b8d0e35ec03fc2c306c6285c52f8807151619fa035c221045e2a6440440539a36000e00180531096066c07f8d3b00d62544006894709c212a4283807e8243048409e407f8a8a1a1c07f8a0503a601fa0cdc00300a62394013890300d62ee427089510586253c2ef8a710cb607a20becbc505d501ae0be8053800601ac02980ff001a13844be82ef024a197432d815985ee04f409084a8824b0a54538412180ae178455a819b02c9003607f84d1091612ac2548121089604940cd853909f20032092c48b09560bdc532815880a701ac001802703ae014c47e88e106c623cc5de8829143a138447d85df164a29c4450865b01f20c82029c00300d6075c013812506c60b0c0298c8d03ae1b8c34384e10bbe29c432d81ed11662ef441888cf105107b632d84e101f207a625480e78a0e082a029c97d05de13844ee805300ae178407384130c8a097c11d8d8480a727142a289a710e225cc1b1898b00a6322c28d88bd021e1dfc07c8b2f02bd0496001897d004e245c03581d705de138437185df14e22c6432c865b024a07a402b84130bb618f4322864104be2a8c33c863901da17f425486e7156907a6488854512361a1c4858905108224241f18ca9114603e425485070dce2ed42f188171b3e0d9428d41d7852a33d20cccbbd085220c20c2c757102e29ba035c003004e01ac270897d0daa081c07388fb02d303fc0c28169091e04f2075ca431385003600680ea82b3197416c803f045e0ec2075c18502d1003600680ea827b08c46bc412181fe01fe0c2816480d7000c01384e10daa02c448c836300d626a40f083f10a8a21a2035c4e101f22bf459f85350242123c4ad813d00fe07b465181a1033e012c035412189c22bf4574865b02b1039e270808180ae17845cb8413079a0202058c207091619c46578c5914ce32b40e7855b084614a4598405386c6322c08e854503ad000e0018945004e243c1b18053137202c447882a3135e2ef44148a1d01ce2c94458834711a22b5c54640b180062514013890f06c6014c4dc82c3016226bc07acbbd0ec220c2058c0270006243c4a282c300a626e41b1898f12ba216c26c8671195a26cc058877f102e0e5c1cc8c5d03d2157c37f8b40816319c44a289b90d0e0dc42b88ac31369000e029800312a2027415189468007014c00184e700ae17840588121013a32bc07a88f28243178402b84e711fa03d65bf83ed045e03d2058c003004e04fc65780b1013a14c448840b180a602c40018caf00ae139c013891b138a0d8c6458d87021e05840cc81628007014c09f83e10006094c1f082a311fa271423f85451316269c4b98363024215dc6c786930596362c5fa88311976046c08e87730a2e142458e831b0bde07de0b687351595048661f8a6b0b12248203ac363191a01d2001c05301620f8409f80030a620fa41c6400387c20b0c1b18027027e12c426c867103ee1a1c28a8bb50242205c4118821142e297c1a6839d0f121f6c33f8c5711922fe427d8c5d0372000a0fbc4d90ce232b41f084b106c60f9c013813f131622f44eb83bf03ee0ce412c868287c3009c48d809d12220a8e26c86710d060a562ef86e284a70d8c646809d00e902c612980b100a6094c4a8829500a6094c01389030586254428a82a301c633f2151c2530156094c4538053004e240c1518671195a252c4a88515077e0f84115846b123e0dac5698817103a1ecc1ce849a88d71d1c10f87f087c32544463860915ae0e6e360881c8547254426c8295813a251a129c053004e130c151836304a611ac343851507c20784654809d13e614f422d85490a1a205c411881d104219c452f87890fb632b45c386bd0736159c152828d08ce0a5441e88fb0bbe149c13c8c288a4f149c02b8415005e2a8a14ac221045e0a5434145278a2a230447588f7077e182436043e180a6094c235852704a6009c02984c3096211ac151813f00eb14545da88210fb608f440e87b3119a0d8c343881714be1af46be88230f12285c5a18b2d03720a3403a8b770ca631345c980230935094e029802709860a8c1b182c307ce094c1f043e783c2302a1f0c053004e130c151836307ce27146bd8a170f76297c33f86971b2208ec1f086230b4616e462743e780a622f4439802709860a8c25883e700ae178437185f10456087c6c08d67157517c62f08057027e07dc6bd83b9142e113c33f8645177d0f9e3388cad13ae12c445e813f13160efc0fb83e712be15da1f3c747043e08ac40241f7934e21c41b181f711b90a8e013891b0a2a0f9c4708bb5103a20843d987db05460274451891103c2038c3388cad122a2d6c48480570bc21c4a151c02707ce0a8c47043e7844208bc54c87f88547009c151891b0a2a2ed440b881d10421f6c1f388c30be2015c33c80e91acd17c60138515176a20743d98823148219c4656891512120efc30c849a87cf) (ReplayFast.packedGroup 6 0x2f40778c368203079c08080d70a2e08f660883f1037104060f3823d0aee1a4c1cc877f0f021e0c3c3876f14be280c39387db1afa2fbc56d811f052a0be433982d5160e031c0a4810f13e20c4418d831d042a194c1698267020212743218122852b079c1cc87870fb6047c3c1872718121a4c3bf8a5f0d7a2b6c5f78d7d0ede285c55782cb162a16ac58e831b0522099c15f811102da053c399873506520fc4022829515950afe0f383990efe1dbc55782cb163a099c50b85ab041e1a4c52f86bd05220c6c3c387db023e1e0c3938c0915b62fbc6be80db019a05b418f87310e66159c374832908da0a564b08caf12a908f62e7802b04421b5420f801683731e1c3ed81e7047a0a5205fc173017e0d541b1835d0aee1a6416b8d23064a173c05e80ef0452230a077c673010e00ac10b8c02817f07b40b980bf07c2088415f86d501de06e218fc76f0a12144c28b80c701b6033424c8b07181a2b2c3ce86e90e6a0b440b6831e820322a40778101074d06e60808016817f079c05f83e707e2140c1d481b887e31e0c3c387270fb62de40a740bf817e15dc0f383f117d210d61f08221045200ac61c441f81de22ea1f8c693150e15243c387db052a0f9e06383e184420bdc117822905b61e821d4cc47029d08f62a4823d150e1f541ceca03171d02fe1ce82d70d320ea417b82210452230c0158b110f42234c05e80bf0ce2348c1958b9f14950ea616b86990ce62c1c043802b044208a460180bb017a02fc4cc832b149617ec10d42958ace047c3bf87810f06297c5018727181235f40a784a3180e0ea414a439d85ae0e3606382f686d3006c3814099829e0264251429587fa0a52190c43508721b0214ac46f0f4e1e943c587090d1e189a0b9c019145d007600e86fc8133007c04c410b86961fec11086028033000c00c888312922514085892d12a1042e35380191a1902d62b28545128d02662518567029e026460383fd08de011c38087aa8033000c14a8019111e26c417389b9016a0d8c487835d0aee0b74339836506ce0d544c7895d10b60e0c187810f064227ec3c1881d147a27cc5da88b10a0e1464285834d11a205cc11580bb02150d36632841e82e7263c42d88d103fe0ce404681c102e61d6a190c363121e0d741aa888f1362079c4c7895d10b629741758be30ca602343ad8bc3135e151425c87c50f761be43e98253914a053205ac687131e257442d8b5519f61dfc3c0854114be27d450e86bd164e2ed42f2844314ba1e7200cc295016a094c4e789cd06420d8c489835d0aee0b74339835501ba2cdc3af8b490032078c3ac8097169a051200cc9fb103a2ed429088b50a1e2c9c22185ff0ebe289c3ab8a5f06ba15dc1b2836706aa1a1c4318965132e03745f186f118421f446328ca70bce179446a89c90d76087c19c85d10aa211fc54e880707720b242cd80190cbe30ec4044321966e1a1c3ab89fb14be1e0c40e86bd07320e5c5938bb5051a078c0ea84430bca143c6104259916a2f542908a2284a70a5405a892d03ce2fcc2bb825906aa0d8c48d867305ba0c3c0878b6104a61c9205ac0031126226c04e88910ce20c841aa836306ca21fc04380b506ba15da05ac09d112220cc442888b05ba0e0c5e1808b011a02d2190c515176a20843ed88230f12205c52f86871066221444586bd072e06e414680b4852b1a9c14a8d128547046464542959a360a541b1835503da079c5f982a30aed0afe28b89a885470374129872516be043c557867305ba0c3a0f4c69903d2087c33982dd179214b40bc8906852b07b412cc1e707321e04129c9f5166d07b600186d5113107a629b861f0d6904963bf8a5f163501ae3818280804f1a442a086be8007000c0358011024a009a059cc5d03d1009e00181ed11fe01ac4f289bb13a214544a98027123a094c40b881d10421dbc3d987db0546271c23f8b9309360ee4011822911be02cc45f81e10ace119c118844f057d02ce47f897710ea04fc0c18c3f12720d5c34682cb06320c6c13180b30e31094e28a86b104520da446f41ed80d6000c4f289bb13a2009c48e81ed0b320b0c28a86ad0c9613ec2c580c71412283c3af83b9077e1f6c4c684e7089e015c23386f502c907b600189d112a6009c48e806b13ca26ec4ec81ed049708b446f41ed935625dc43a89ff0a2a1664356868b18ba14543588c650c1a07a66b08cb282430bac3048d5c81c3198435186a1164501ae0018b5280a72adc504400d8b9a092a001c00310ca014c07081e911ea03fc0068d3b09c225f403584a905de04820f5c609194107a6070800300a6273c3438949004e244c16184e112fa075c4e589bd02361d5c40b8a6f0cb6049208dc68706c6285c52f807f109a12d43c640e18006014c4e786871292009c4898363136207a447a806b054626f40f588171046207450b8a5f0f121ecc3c686bd0a96153c08d8ac3139634cc312847f0d0e0d8c4318965132e2cb41cc81ed013614845bb8a8304a60f1407084a084a73134594411b9226046c4d841eb80d62ed4290879f03bb2b5c0d7c2311391046e2738983184e01ac3438363035e285c52f811b0d7a272c31185cd0cde16e42d8823b0afa16ac4e4892f077e08a461f88d5116a2b5c3048521073506be343836310c6265c09f877f102e2cb41cc8bb5164e148445a879f187e07ac13d892f035e))))) (q (q (q (ReplayFast.packedGroup 6 0xb6616c8918883f016c36d841e889f2cac58a44478ce2331a20fc24507ef08c447d42d985b22262122c05b0dae09121f3c99112310ca63438c650f162cdc3ab89fb14be1e0c69981b907310c0e1b183e7140d099611488d2848b099412242f787c61eec35982f684cb1b6c02d424580b61adc12289e113aa23ec3438265027e037418189db0cde173414e891906c6215450389c30eae27d42698c2d17990c0e06e868700b615c4181891906c6215450389c30eae19c42698370860715c402d81d5131216fc1df83f7156e2c7a132c9d500b622642728ab113b615c4181826512310c0e02d889909ca1a1c0cd847f138619c41b88757102e281c24c8bb484cb15ac0ea89c307d626220eac4e315dd06e60ea81b8848b107c4f089d5134621b402d86b70452236c56b8ae3102e285c3dd8a5f0606276c1328ab11232134c65089c303aa0912181c68700b60ca44c484e3195e2bbc4e1891902320d8c1818ae50b461af220fc05b092e107c27181951131107e114841f156227844c489d513b60ca446d441f89ca2262205c76d16f9101e40b88230f76297c3c482bf1a661af41cc862503c6232a1fbc7b914822cda1f8c2c9078d0f9e31b8756859b1a1c10586ad0ca2293440e428d88b2117422d8ace848b04641b1868719c62b5c14682a9102e1bac50b874916fa0c0c166824487b7076406b83a714650f1e0ea8c1687870c641078244875319bc63f839b1a3e0f6a027c04f0d42004a1d3c72d02910e6e2718a96869b287c5194171826205c406241958bc22dfc02b83ed03290d261a383e086532b5c304881d0fca1c1218fc05102c90bde3f5857114562e2440342db845e300a16cc67309ca32b215fc47f0ef90a7612785cd0ce62ac42698d1f0b720a5c2fc80250be509962e68ab11a3e205212cc50f0d5908f62df84068407333c57680510406059208fc4f5090605ba02dc05b023e34720fbc2a7069907763438771143a2c7413d86aa823f016c35b8393092e006447a8003112607dc08f88d5047a1e0450e81dc847b1adc1c984970032016c47a81f70006224c11e8259066a24bc0c18687023e23544b28863132e0e5c5ff82a705521bc43e88d29046202bc4e48ad70c12205c411881d14be1d3c3f2878d0d7a09943b186c10b26154428f85eb119509964318997078e0f0c4ab870304c60a0211ec35506ba0d8c497891305ae0cdc19a89cf116a2f54343852101ae1ab4411881d0df21ecc5d7823d1379047e199811f06ba24ba0fbc05b03ee347210acbd5073107de0fb805b0d6e0e4c24b801911ea000c4498d2b04b107de02d86b70726125c00c88f506aa0d741b1892f12260b5c08041b983c62dda08fc349068e09644e7406982ea07046a580c500d2198424a804e820319cc52d8b07061a00ac05d8215101102fe51788fc81331f6c600407586c6246a02dc6b70726125c04c807500320afc02d82db05b22a9a02dc6b70726125c04c80750006006415f889b03ce269c4b9805b0aee1a4c05f835d117a099446e8b550efe1e0c3c38a170ede297c39387db1b1e2f745f7811f0642262c080851303720b2c58a83190636044413381f683731af431186bf03ce269c4b9887112360fdc4ee86251b4e1bb4022871f199904061ae869316aa1dfc52f86bd0c46079c3c387db023e1afc5f7876f142e02fc4d3897310e2159c6a884690372369c06689dd07ee246c16585ab0522102a02dc6b70726125c04c80750006006415f889b039222f4080851700b5072619a8abe80b701d435b8393092e026400c82bf0006226c0f3887306aa0d8c48d867307060c3c18682b9021e072410288bd01ae2d7c39187250e4e1eec39b87830fae165c0c6839f0ace2f0c099805b054a119c045885d100909961a382f712ce00ac112880483930b5c19a8b6a824719c416a8b35046e089c3528133097e124c0e48a5a80eb1adc1c984970032026415f800300ea0d541ae83630aee0b5c091887f0ce60c3c04e889102662be2091c6b70726125c03a85150d0e006404c82bf03ce0c7c2b38123013e0a72091cced0a8a14540f3856718020d9c1b283630d0e0ca43568823103a1be43a787b3181223345f38be316ee124438e812316be053406b80db18a2011c23489eb06d218141328280865333b42a2835d0aee0b5c1b183550452234c4618671061e0ae4099822f0f410c8633884d517610c7e28a88ef0fa90a763568a1f147901d628a86870d6e0e4c24b801901320afc001829d013a1ab44488817195e297c03a878d0d7a21fc29e862307ee065c2658af8851b0a241468ce4863b292458d42bf863a0d742bb836311c20b74339836506ce0d5447e85150d0e000c43e830f07060ae453681e711da239c41e883f19da15144798bc30266022c3ee808d057e08cc47b431d91fa1a1c0018a2110f90afe37887ab0a2a1a1c08f8567057e2a0c237860105a70efc1cd86a8857f181c19087be853b1a1c51040998132346a0f6c57705aa1a6419b8d2301de0c920b9c2d50442307417b409982e607b404c83370aee02fc2234295845e088400b40bf8a2e035c1ae80be8393031414e81c8847b19f45a741018a2e035c05fc1e7047902660f681e702e602fc080835506c60d742bb8d2302ce0a5406b851703161ce439b87270f661f5404c40ef960e02f4077429585ae1a641928d230b9e) (q (ReplayFast.packedGroup 6 0x133c1de8d77032d0fb62678671026d0f0622e845b132634f448543bd899e122c62c8d53026900d6019803512650dc647a88b50f3e0b545b742f78a8a33ea16cc45d132631e44cb42c78f761fac16385a50c4a1492164c3bd0c0e10dc5f042c789da121425b41878d6e0e4c0c3811b003107ee30381fa84871a1c1058bb50ca60bdc40b414187c616fc2b886870082010c022825f04762dec3fa87ed0fe61fbc52087e3143a1e5c41582f305d6163c6538d3302820b1c303854c840729741648c6c83f7194c6a7820b0c0213bc2924187830e06f600f88f0830f046c014801f00a625fc4dc89b31362079c0c3890f03d606f20c3c5df0052007c0c381bd845223420c3c2d50ce6007c3048ad7102e208c40e87eb0f121be44ce87e5073208ec1278355136a296c2b885bf1456043c2c683f50299046e36d8052821718242884053803e26da017c02f076101361df80528053013435b8393021606f4014897d00061b6c36b89db0bb233d447d82d91386278408d8d7a8303198435086a307aa129a0bdc35506ba0c3416e88e2805300a408586b70726000c36b86b70726000c06fc6db13c1020e559847d192900a608586b70726000c36d89d5009a042c0de83710d6e0e4c00186db12fa276c35b839300061b6c3438159010624641b182c30332270c08d87570efe205c5038a6f07322ed4063865b03a6061c28384af174a057c45d802912b6067a041c6b70726000c36d886d12de268c343855d092e0be433981d50ad62b9c0438989138616f410180830aee05ec5938bb5194e181c28380df117614940fd80f9174613ac25781810052067a06fc68702f62ed42838b270c0e329c162857101be1e743a482430fc21d5c5128591018e2f4a121c76f0fd6297c18c8b7b1a6634d20bdc2c50ae2205c40e876f0fd6297c40387e506322dec69984870782083c12140838d6e0e4c0018203010e0e0c518817b01062b5c46d821f1ad6005a041c3e30ae21a1c40b881d0fd6297c3f28b7b0b4a34cc3c6823b0c4a153c2a58083011a1f9c1de847884070d541ae82b9126a0b741878203024e0fea1b8c3930d6e000c181c6db11f506f6085801f09210566272800282170134549810b10fa007c447868702b222542ec8ae710fe0d8c0cc88911af6285c52f811b10761af444b823b0c4619bc52a41998ce206f20acc87d0216007c447848310fe056418188970cde06f40cc8890837b1a1c24581bd0f36141c68a430390fa042c00f888f0906056443f82c30d0e15c40cc8891091619c41b88184837b1a1c2458c41018e0c0a0acc8930db62262085ca9310fa007c44784db1126133c448854509ba22241f4888b110a20cc35b83930d0e335443c81990ce6056404387b1112a042c6ab8233112e1ffc1f1848f05c205c41b4882511020e0c0ba808b1522023408784bd0f8a1ef45238789143a20ac62d8bb50526340435d419990fa21fc1b1819882b31a1c00f888f09b6224c26788910a8a13741f4867302b2225c2e68d4d049e20c42dc85b71482188c33386191931056600f888f09b6224c26788910a8a1374444888b110a20cc1f185bf08c231e43bf87d3102e18a462d81bd1681042e07881030ffd01a60348533009f14ac027404d809a042c270839302b22e940b4415989c203fc32e865b07da056203ac46b00e9042e00f8491009b013400f888f1526042c43f83631132177c36d8cf50d06224c448865d177a20c44148789143a304443c848116dd042e43f836309b6133c44988910926226c0858879092a0ea444044958b9e03cc57c449389b6224c2678891177a2c944148879143a04143fd8481868e21ec56b8b0e809b007c240849109c20132248c6b70726000c36d89b68903007c4478a930902120e57385df1131120616a84db099e224c4488481161d110e22185e8890315143438ca910f22dbc19a83471102070c43d4037806e00d42d443c38596285c3b78a5f0b562c7435e82910bda0f0c315874b100511e6303858c827319ec09c41ed8d6e0e4c1aa835d03d911ae1aa83630f92348c16b8699066e173c192802b017a319a0f8c1f10349111e2d98ab0883f193417f43c385961a4c1e185aa878b0f142514407890213da1f8c67b1add023e018808e81070b74041438b8cee0e2a1f3c8551a050876267821c81df0b5407740498cf601221b4c50b19bd03ae1ae80ea853b1b6c14e419589ce0652058c4cf0161023e047836886270ebc189406586720192041cb35010507a619e81e887530d74521410185aa0402156c67b0559009632e802482e30b840b8412989b204a2027c339009d0ca634c852c848b19745f5419b8bae2ff20a5c6771a6d00ee01d881a801b19bc00640dd8cee2bfa02dc3ed174d00a62268028803f016c36d84970d6e016c122801f0752276a00fc05b0db6016c36b841f048a176402d819b01ba007c33884d315ce278448c86870606281c23e807f0ead007e0cd801f083e016c4c489c309c62bbc1f3401f8336107c12285d900b6111c00f886d134625bc4e189e10d0e11e428f850f080e0ca411688da803f016c12285d9088e066c20f80dd06aa0d741b183650aee21b44d1896f1232270c33982dd08fe0f8c187810f09761f143de8a410df22bc45d4814b0292007c1f8419b883e09142ec805b088e11ac4e189e108fe066a235c24500b6) (ReplayFast.packedGroup 6 0x7ec23c81c3073107ee267819912262104482890b0d0e1adc1aa836706ca1f240fd88c30c12050459c41fb946e087c373821c8107061c00284cf0d6e020c0f141c38f02010c4fa8a1d108a29ba041c1870272001424584cf0106070a0f1c4810779050656b82a910461bac5208a5c81cf035428e8cc913e5020e21b85710b7e325428382cd176a0ee43a0882280f7141c64a4005827200a435b800512d2266c4df8493130a00a44df899b12d2219c3438673089e27240f3854505ee28141aa835d06ce0d9428c850b0aee0b74462830f13a6043c1f184bd0f8a1ef43dd8789143a1f4c51e81f700cb05540ff4005827200a4002806500f62604484898306c60bda03dc687006a01ec07380830921039e4b0828c80f700d41b189051082244448981fb01ce01ea04cc36307cd0196343801d092a020c0328bf9121620c4161840a81070eb41d78905058615b2032c55d07ce001a00ec363000f1b6c48c400587d204e43438029030e19cc002800712f6255442889811306151417b835506ba0d9c1b2857705ba0c3c0878a1503ce1e0439287d5147a05340a48155003900d63438bf9132e20bc0f38098800f00a401a800712c20bdc4b2400784ca1a1c041867305ce125c09f8393051a0bdc4e688b50bbe1ec40f881411396093c2dc85b70c4618cc02486650cce298c0038171061a074c11c80651995050617b89cd10c609942b883e30b7e090c08582c911aa0b1c15a87570efe1e440a08a5d073210243d481e308e10a36343885f137a2854101c78116a900d60148687010619cc1aa835d0aee0b7401a896112ca36643e0830d118a1d0c11d8b7b12d5020e5fc8993051a20c43298760806b0b741b2836706aa020c01a820303ce15140e481fb00f5080e46289ca83f7078c3438a150a8a11b4562403586aa0d9c1b282dd010607ec4318545006907ee2df857102160d541b3836505ba020c3398497027e0e4c07388d503f60ae45c18243061e22d428380c1067207c40e040e78b7e0f8c34381e7142a151463c83690faa26942b2862508da317a041c6730d0e217c4de81e7142a0c3c46287810e4a043c4e08a3d029a15c42df8045021607fa002c139030e070c26d8687005210dc2b885bf0216080c13280050aee0b140738082800b136c0024203805212bc1ae82030aed12be36d896e8407125425784370ae20f8c2df820308ba116c66185a480f70d941b3868717c601ec52e88010eae27ec52f881d164e329c303862b11961aea257c6db10d9080e26d855d092e15c42df810b03f62e0c002c6db11b622ec297800483f716fc2b8810b06ca0d9c3438043008a07fc5f18c2b14ba080c0fd8b3a892b1b6c4e14493922a2da417b83e689230bdc1f3891283e303c40818808839330245858d94800b0ce410f81c90cc2123c39d8017000a040c03381f084cb076406a8adf07310726254802d01e2005a09cc187005204fc09c81c9099e09941f684819562065a132c6b70726037c1fd41c9827223f401489c50392246c03a811901be2bd44e741c9827223f44e2898b13ae00a413289cf090222f40e48577090f363c1ae8cf8890315140c1805513ba0f8c2df8a1b08c20d543bf8c1084cb061c13280288273061c35b8393027223dc2408483889e075a23cc1e708f112064df8029089e27242a286b709022da467d4481937e00a40c3844f1392151416a8cf7116e2dbc19a857706ba33ea235c7bb0ef9113e36d89d486e314bc53c817b894e00b407883b08273061c014813902f604fc1f68a7d032d05ee09c8187005205ec1b8843789b61b6c1e0cab113b505ee014817b00520dc60e6829d91e6238447a821586c6046457a41cd8052073410a8bd503ce34ac4de8913066a1e7c08c8577089e2b5a10ac371042a0bdc14e437186c61f24451834985ae0b6619a8b6e853b244c45a81eb0f3e34aa10ac911116607ac082834911a507360ec81cd19ee244c0f58490839b24444de8363191905ee0bd81c38db626220bdc17b03b20c0c26d86db08d6123c14a417b8db615c42df83c1086e270c48c896f10da010c022811907c60d8c65087690732181c300823f04821dfc3dd854c8273061c014817b027223ac16a89810d6e1a1c014813f072612044c18545195233ec456835d16de0cd42bb417b8d6e0e4c0bd83fb027e1adc14e86db13b505ee35b859d032e0ef418181970ce6133c53381330d6e0ef436d8294827319cc0c3802907d2085413282d9038604e447988f50a8a093c0bd8cfa82730e4c16a8139118a015412781cd16de16e419a8cca838723e44e088b913960b545b78335068e15dc0e188d885b3060c02a89c119ee272a132c13f0d6e0e4c24142158d0e00a409f86b7072616fc24182d9042a099441e88e711e623d41f1854518f2079c1b48a0508c233ec31285190efe1f4c62f8155147909962df857106e209942a28a1b06aa33ea132c10b04c90dc60858370842b08544798cf711e90856014848703b216fc2b886730d0e0b5410a89f31952205c41185df0fd62674646823b0d72169a10ac183005216fc4de83e3042a124611488d4842b15c456b881710461fac23087890b4a1ae410a4487939a33dc4e144838606120626d8673010e1b6c3d881071a7604f2083c10701e6005a23cccfb18c2248a235c8fb19c222ea21bc91913860d8c08c892287f7))) (q (ReplayFast.packedGroup 6 0xf4417a8cd90735041e01480050db6041c2bb835d02da307c5f4877f142e07546578919026a270a0b6c107000a138c1c9827906a2338432d8b7e820f1b6c19a88bb066600a436d81d911b6001436d89e113aa07ac0ea891881cf0cd4199889e81630d740eb407592b22df418e8c88800b001435b81ed02da02c403a80050052039c0f486d504720fa46ab86d5138626244e689db16aa0f8c3bf87bb14be351a073c0b103da01d4002802903d2039c2bb86d503b9039e36a810680ff01fc0738119054607ec45a40e791e6039c459407f91c22444489807f1145041e1f48107047219bc34c82dd049e015455888c5076e16e419e863b0d69041e08382399232270c4e682a311f5041e4ea8989138627344ed85450b7e0f8c2308846816307b400286b70dae02c400286d5005200140f686d7020e06e42bb41078442041c2e741fb83b2035454241ed828200120f4c6d7000907764e181d7139906e64e189cd075230d445d81b91231075e67c8bdc83871adc00c88f083730b545b8413585962df2092c01f136101fe2a280d5182204941744075800a00a41ae85770d6e01d403f813502db1b5c05841358d6e0e4c51786d7003101fe03f86d5131101fe1aa8363028204fc03f8135155d01fe1b18075145e1a9c36b86d51386347448c896f10da268c33982dd00aa01fc4ed4141803e344203ac6a703da01d209ac67303d20b7434c8535067a0ca435a8325018217d410d831481f7183430287a281971a8445540a7942a1e02043c35d0d0e1d9450b87670ee228743bf882b0636329c5938bb517d21e342798a9a80cb18240e8401d86ca0d9c56b882302821e24520839f14ba0f1a002c029000a007403289cf010e15dc24386b70726029a057c01f1371021e35b8393010e029e00f81d71371021e4e789c5010e246c1b182a3046223f2043c9cf138a15141f4898b10e225cc4d386731aae0b744ee823111fa01fc28d884680ff0f8c2a281e706aa0c34187823b021e12f43e287c10f761be43a187d3029a05241d18565008a032c2008be30b5215e4374406581be007600280290d6e0e4c07d801d00ca15dc04381d706ba00d4053818100fd021e1ae8065027e1adc1c9867303ae1ec41188035010e2d543bf813514be1192043c9bd11ea08cc40480af010e08b446a4087826a26841ae839717fe070c16288630d0e0774153882903721afc397854b02da2f42032c6b70726075c04380350472019403fc2310485019624b858903020d8c1b3836500fe24244828841122219bc032891683030bdc09cc1fb122101fe0f383e90bb2125c34385890d6e0d8c1b383651212241442089110a8a33dc50288a30a0e08cc03289170afa00342d8807f0ff218c424782e501e205d406281810561019634381e70a8a2814285851907c604e431280651889090e34388e111e60d8c08c8545190d08e601a80a792ca26f44898099046223d2043c5d90d0e04fc35b83930ce60b7437181d7010e0e0c3d8805b1aae029c0f3823905ee0e6467d8c8d12c2217c4e088b30efe1e041198a5f143a1f3c69986bd176a123c0788175018a04c431285190116023441b42398d6e04fc3d88393010e0b741aa830f021e08e432f857f048508e61198a570d421a8c1ea859b0bfe185c5938d650026205c2a287c719e21e62053c13f0bb219cc3d883830726021c16e823111ea08e432f86650afe28d41218355070a0abc0458265116a08cc0f8880902ea031418480a70b2a191a121c2dd061e0c34060832d045a086a11cc2331012123c33586a10d460f546b181878c2e166a09ac1c3058a1a1c3bf8bf7030d02ee339848b007e0b740cb8ce714ce316409a80bb09f21a8c648802d0cd616041d8421d87aa081e3518a44830319ac0bdc6a307a901964188829105e1e2450e87db147a319403241398f3a2a0c385804508da15943ef87d70df21e541d183cb0809044616e82d8803b03ec0028029027e136c0bd85d915ce007433781110aee1f240e181390916066401f88a304460dc209cc5d90afa08cc33784db15ce157434383e9047200342e2896d0a5e1fe401e848f010504462ec857d0466136c36d866f15ce1a1c35b8111043a01fc1038d7a82230fa40c082e505c60eca03fc66f001a0a7c3fc86a10271007600280fb09b61764573817b005204fc0cb821d0aba125c343801d04860b0c6bd8a1714be21345be878d022a04444e0807f09e2154424487ca8487136c2ec8ae7000d08e645188a9115e0f9c459401d89b61764573801c843b136c245867119de31620e1c1d901aa2f920c3c2c506ba1a1c3bf87810ede297c4fa8a1d06361e345128b2715a606d427980cb08850606245866b0d4206042b484cc82f7001411883028273123c69240fb8d6e0e4c08d8019000a007c11888f0800b00a40c38139000a05ec4e781e7038603ec2bb41c3939e079c4eb813f0d6e0e4c0e1891b06c60b0c07388bd05462714267848b0ce20fb40cb85bb0dc61bec174823b018e114455041fb86c627fc5aa41c39316273c0f386b7072619cc16e81d7138a15140e1835510d1070e462830f061a267c4ee417b800a037a073c1d901aa1042041c17b095100160c386b7072600142418187000a133c338848b007e04e401481990d0e04fc35b839301060fb4484890b120a21040cb800712261b8c0f380e71146) (q (ReplayFast.packedGroup 6 0x2600d8009073e1e0450e8c6500521e1c3ed8a030e9a1dfc3dd82d706aa00040478047001e145468c8ad1119a1ab4580860d0c1203ec06d86850f3a1c1c192870b04c20f246a8806104fd003e50e802906aa00041c9800f06c22e5408c855315ca1f2c3e683ab0f16147c01a404780120e7c3c08a1d00521e1c3ed835500020e4c023800f0a2a33ac01a81bb1255011e004839f0f02287401487870fb600041b080470a2a33ac01a892a808f0004010cb450e51003e04782d702820c9c192800f015e088409c400f81de2472004c06b00360a2c15482a5062e00040108009001e00a463286ad0d620264324860d00e606dc0dd8ced01621f4c3ef87d5019a036c3f586f914062c040a688cd01f61e2c380874b0ffa011c31683ff07ea169413d824700fd003e41188210df21f6c6048a7f19d5002604782d7062e0d5424b813f0282308c3948101064e0c943bc80af034e06dc063817f017a04e4004800f04de09c4084808b02f2064c0c7801508e602b402081450e4a280c50e86ad0d62192c2ff8bed09410086047828b062e0d5428a850f0a3e0504611872901ce1de40db80af01720b5c063832504c20524392874d140603ac01041018202244a010cc65018e1aac325849f02360084140411b8f461c1c0308280817302bc06383a6815f023c5838c1880d7006c14582a900020d840928099102e208c40e87bb0df21ecc035847f02322ebc25d849b029a036c4f7406b90421f6c40e87b310461be404782d700d6302467586f10fa2155c1c68bf0813300a408d860d0d61023e19a88bf00eb1b3445d406b90420b5c1aa81411846026407386f1064e1f440b38555015e03ec16b8355028202641928c23103a1ecc411806b00ea036c1e24075902e0b5c1aa814101320c9c0b380b9064a098461186f10fee2ddc073881d0f661e54411874f0df201d437282810876110424d86c10c9e084c11f82fb0b820f940a684030df901ae130874f0df2023c06d806a824b0d8400d828b05520004287851f0236208c40e86f90e9e14540a08c230249050634f8728824b1bc45bb851f0a1e145416b83550132039c19287a301f61a24092808f84c2053c047828082731b3c60e412581b6126462880750af61c5208dc2a918ca202c36687e681d7182407586d3035d03ae1188ae281cf25944bb86d312dd026619a88bf11761b4c45a401b86aa0264073878100360a2c1cf40e781ae000456880e68037006c04c40e78a421cdc50e818b1466059c3428b09184a235200dc52101ae006c031c39f0f02280c50e8b8f1465006e06f80330a42035c0738823103a1be439e87b3029e063425180970036110403140e781be00cc29080d714661ac45c787b90df21cf40a7818d012e006c222806281bf0f6c325847481632b443ea8cea815f1a2c28784068133039c21a407f80522c4c3868a0080eb313402fc9770d9a25ba01aca1d0052280c35686b116022334344843f0dd900a63458258803f2fe434389a6803b08d454c807e800b0bf417f8241047e2e32000c0010ce22e040024001800a00043378ba5003d001e08c80748003001c36a803506c60074000802911f60a8c4e14035800e00d4557401d800e1b5c68d40018002007c00386d7006a02640144007800a007c26e82ef006a00a42f08007015e017c0f380b11236244400e854507a204d4206882108ce3012058c3630162271415188fc81630604121405f939e070c47a401d9226246c421891111c2242c4208905122a079c2a286870302007467b8a0506aa1f24461805f114502be01a8029000202665328d291a4208545634007806a007c057855d0052001c36d89e1138623ec4b789a3013102be00086db010f299414a40758a8a01d200fc035003e243c4d78029023608540924035800a19cc5d28035028202ba01ac01f000a19cc5d28029027e1ec400081d5024a021c01a8b0680ff005c11288da80bf087c2838bc70105014e2478016806b26bc305819880030014657803501be00141f7802900a603ac14e819b03ce04e40588545042a15dc0e4890b06760cf4461807f11460d9c1b280d5170630ac17980970ebe1bf45bb86f70fb6000402f872f13d205bc0c4419b937a244c1b18119039503ae0028029006a0fbc19b834b0aee066c05881f50daa03aa0cdc02901be00d419b8577003e26c436a81b880a7001401a8aef0daa137402940878d6e0e4c00c81bc806b037c00280290bc200d44e780af09ba2b9c48d8215010e271201ac19b006a0014083c4dd010f19c45bf4035800a17840cd84dd15ce1a1c01480df07de00d4118829d026a070c40b88231042079c52f87890fb62fe41cc839f18b60d8c1b28841122215142b289a502aa2db201ac0050bc2066c26e8ae70052037c043829d0386079c08381390a8a085417b803503923304482801d1146230c19c87c8838726f44b289970132244a043c0050bc2066c26e8ae7092e00a406f8087039a041a043c02901be26f44b289971392244c08c808704520cd446a8bd503d5066e0028caf01be00a41c9801f135e26c40e180b10aee0cd40ccccf71161041e35b8b6905ee26fa043c5770596021c58a40df8dae037c002811b03aa041c0b68029000a138c2ae86db12de246404c8199138505b636d89a2826b2c9c5da85ff0a0e066a083c6d702360c0c00284e3020e) (ReplayFast.packedGroup 6 0x2624234853f103e028405980d3019218bc34485731755022e366886d12de268c118808b11f5030e2ef85e10bb217344ea89890142265203ac01b00e90286304808f8a3a32aa045c0d5140e27ec3c180e701be3042039c3990efe1e0450b8a1d083e1aaa00dc6cb003603aa023c1e70282049200dc0a1008e006c3668ae313c1006e2ff85d90462088c36680ef0466006c32f869d0d360f542cd401b872619dc4378017091e03c41708171071222ac0458273003614cc2958b04808f028433b86b701de2e943668145008e198c5a2808f03ce2dbc4ea898902ae208c40e87890fca0e640e8835500e5011e05080ef028a1b3435b8b45008e023e47d807b85f227844ea811f099e122c67a83c10b7a023c2b8807b1735011e05080ef0d9a2d140f386cf0cee2e9435b82d5018604145b78d3b027a133c023835507321e0450e81579a6227820a2c6cd0d9e19dc17c86b7072604fc2ec8231046633d43d8815710ca07c44048145091e0b840b8869f0d3a1a6c1c4808b04ea358c299801a82af23ec08fc9e110da270c4b789a3022b047c08a41458cee21940f88809091e0b840b888ab0712022c139801b0a6614ac6b1401b891e12b41ea8177110e0d3c00d40ef801203ba0a0c60d0c0a0b1434682a9054e23a45058a050eae27ec285876f0f0606a454141398f3a1a2c66841258c1a18140f382a9054e23a409287570ebe27ec3dd8b490fb61e0c2b285630732142c3bc878b036e1e9c25e814d02630fe4237412583ce0bac52e864d0f3a142c502411583ce049408a8a3c824b079c15482a7024a0bac3ab89fb0f761e0c40e83990d5625e43bc864b0d2904960f3864d0ca61aac40b88230f761e241cc89790d2a1de208fc68d0d56355441140a18d960284010411b98ca1ac428c8100822b1e0453b8b39053227d428c850b0d1204066b8879c814303ac5a280a10172079c08083990f0227d450480ae82131ab428382230105018608780610ce9040636688fb12de268c43680df01cd028605080eb8d9a236a050c0b9001203ac0f383990f02287405085770d1a08c435586cd15c503be36689b681d70d5c050857681cf27fc51e40df855216643a840a1866a0b5c4b38b6f191d023e2de85df0bb227844ea8ae31a9d00ce0198a06806b28641cc401b834602840d04009803600044f1800100361b6c4e881e7006a002436a839913ca1e044968a2115a223fc34680c701ae24e40478b06806b000400d891d0db6274401a815681b7000468b40618a7a018200dc6cd0035018653a83988037006c06b81d9001200040308d16813302641cc40bd81ae1e3a030c521073201841ce878080c30d341cc401b8d96006a02fc2c3058a2402021c221045e259c00b401b801202f402188fd1a8a273c0f3805f12360e645fd87830aee1c9c00d405f939e00244a14043817a017a01ac061006900160228043000902f605e80b8806b002401a845708b629ca05ec0bd00e903361c3830c817b02f400480db00122c1c36780c702e62b4410140bd819a037c19a857700121a345108001004211fc258811905960bfc15e856d0eca1dac22d83af0ee2280c3cb83190636129405e40df8d9e34ac030837a819b002406680db866a15dc3468a211689033606686cf1a55033600481e707321e1c3ed8c01006a0082061c2d5166902f627981b50bde08442a987cb18a210f2030c00903ce28841cc864d172100d6004800103ce145451083990c9a1a2c3bf87810f0e285c01a87db05fe1f3467681150aad00260308001001214ea00dc01b16c102e636689e08163145c0c54061801200043668d1680130004030800911fe24b43944097812e2eb2057c6cd11f50266540878080ff06b465a406396b231cc15f40618012017e367813f092e1b34652400f9326003a019c11918f500261aa80010012018433186570d0a00cc49c835906b60d5c48e8001092e04fc031830c806701843318355006600242bb835b06b21a1432b88c5061a0c3c11d810f0d9e1b34000805f139a21b44d181e70a2a1ab440b88230f121be41cf814d0292025c06680db0dd607fc374826304620b4422a82cf13a500ce00480330aed01ce46289da80d70d5c48c406180120d542bb835906b60d5c0308001123a0b54008830d0aee1a3424b813f00c7018c4e881e70a2a1ab4502881d10421ecc3ed856708ce01ac4e3847f09360ee4462825704aa0bbc573840f09d101ae4e88515135621d4353839309620c844c68d510de21f442ab8bf10ec6031c1df812313b1018e0008b4a80c300242bb835500661b3c0308001008f296c16a8011118a0ae402380c3026219ac1188587085e17dc30d406194b604cc000804785aa24a400882b905b500ce1ab80218d9a2462004c3550012116c010899703ce00cc45780d7016100ce0108997000200444d5869f10ae106c20c841700f201dc03882d7066a30ec192803310722f3c11a8c028067079c60087d5143a1454000801110ae1ac4304899b042e08dc601402180021b3c4d5401b821e0372007c96110be2a0a004c0090002079c01040098012148406b801b062e00040238ad10162037c3c081bb00660e7c154828b001e0262023c0090a42035c031801b05160aa40048521062e0004611800f013206dc06f400f8516148406b88230e7a062c0c681b304fa2ddc397811f0f6d)))) (q (q (ReplayFast.packedGroup 6 0x259c190802b127e04cc3f88227129501ee366807b128a006401488e5114e02164b38daa80f704fc03d88e5015a2c1a03dc6730bba24fc2ef8cf50f621b344a3805b00fa229c04287f105c203c407a8355061e01ec08780c1129a07041f18507028231ac5da40f5858a03d2002c91f000a231a05bc48b0c6e0612055c91f118e02dc002c6151a1602ac4418123128e19c4481836b059634343438849128224ec08a8caf128a24fc28a8bb5102e207450b876f14be0f0c3ca85ab0632039c35e878d000a167c2d1826713d61022091cc35120502de4a786d5069e231c68586151a1a19cc09189450bba08c449f894b0c122b5c40e87e503a225342e38cf5016e251a091c94f0daa0d3c4638d0b1a1a1a1c36686151a0e14540588947064224fc09181331295048e36686d505ea048a098c6a102f502de2a282d5102e297c5de8355143623144a640b18c2a027468540ab8156342400140ab8db6253a049c6890c021aa2014c1db0a42035c4a0893b028a1ef439287d50ace28b405587b90f661cf440e80b1031a2b544f980290d5a06d4049843b0c961a243d1878b0e6a1e9c3e5816f0aae02dc0a38131097502ae06b85210946051456e80bd128e076c3ea8a2d0a7a14842b3872501ae052c087814707fa02aa0a5c9470ce211f42b384c509aa24fc1fe814e828b280c50e8bd88283151425e40cd8cee033209dc36f063606d435f41338c120b4a092c6b10a321e7208fc33903de09a4191410b843e01a408187f081df175c5b140eb800226ec004889c81cf0db418c828f0d7902e61e88665091a284c2e9861112e102be32f857f04ee09cc14d8326815b03cc6d540a7929e0214686409798ca3342048c5d10afa2b84045c6110c2e081c4b840858bbe08cc4a5860915ae205c411881d0f7629043f282eb1412194432989030216164c3398cf50bba251c49f854507e612da034c0f100d101f64a985df0c2a341c28e89f3000600644118821110629043ed80d503b6281c5298903128e133c573407589c22e94687405381220582027c08502e20ec201fc45d176618b201ac361182900c61af82a7072d0086365801b81de02bc01a804f007e02e42bb86cd003609e45a280210062014a035c5cd00f500c635b801b04f21b342bb8011174a2d14116803103ce1a341f4886d12de268c4e1898913aa011c1aa835906b61a0403a807b13b60f8c2df806b027501ee12788c50cce16da03ac1e700e901ae1f1810f061608ec0358a2a8063004409f87b1174a2b9c2de801103ce1a34437886d12de268c4e189890782304c02383e306aa0d641ad8031021e04ec03ac1ff014e0e7a018c30b061e08ec3348a2b01ce020a010c1e7058a28945d6875f13f600c43ed8783180200841cc403f815e013c07780350d9a278435b801119ea16ec62c86c7057214f42678a670266122c2bb86cd0d9e1a3401f8bd5139a2814283851d005a1f0a01fc6b7002233d42dd8c590d8e0ae4267848b007e32b45d280830a0e030c06385ae809f03bc01a86cd0d6e00445d286cf00360e4c09f83170d3e0b741c3838301ba2314087804f012e03041028bd5110e0c9c1368283050a18d4566853d039e1d6c2ac842308ee02b46af87230e4e1eec3eb89cd0ac601d428e89e080eb022c459404f8d6e00441c382b905ba231406e86cf099e122c656814b0076161c5e48424806b02bc01a85770d9e1b3448c804f03ce2732035ca150fd9018608c807a809f0d5c0234035815e013c01a86cd0d9e273448c806100a7035445d404f806a02bc077801b072604fc10f804f09b6014c03486cd0e3501a619c82e500d1017e2958a7a80a7017c0f8404f81de02bc01a801b043e1b3436789cd00be01ac029822b043e013c24783b5076601d2027c21f095612a4225804f07660ec403ac03900fa209a029c0ef015e00d400d821f0d9a08b436789cd00be014a035c01b01de02bc01a821f0d9a08b436789cd00be1784029c22b00a6343a02fc10300bd01860f3811f00e9017e0f380c701e21f3c01987f8806b02bc07786cd0d9e03ac2bb805f139a079c24584cf024a031c620850700d6246c1ab8061006901ae56988230f1201aa092c1e705da27ec3c1806b80d60e62075c6b7015e04fc07784cf0d9a1b3c00d80eb139a2f5400889e10916246445d80d50a3a315450340eb89161adc00884cf007e087c0418533009e03ac61783b10766326a075c4cf0d6e0044075411f8232270a08ac4cf16fe03ae67a8cad0b7604da057c01b045202ba073c50717be1fb204bc69f05ba0e1c06e8339190101ee1ab8034808f360c1cc402186b60d6416286f3012e07fa00dc01b01de008417c807b01ce1b3436586b713c22d144e188bb11b621b44b789a3008e23ea073c0210cee006c0778ba500aa08c436686cb0d6e27845a288bb11b6276c4c48c1315c6023a03dc0550cee2e940cb84cf09163164656803f0d861b1c15c80df0d9a1b2c35b89e1168a236c47d8ae300f5037e16a8d75027903261ea8186808f03540ec851d022a2a040238a6881872b4c5148a24814305245288cd280431b2c010408b9b2e12f203ac2c318f9008605c80eb168a01d406180210a3a079c35b80110012022c3668ae3136e21b44b789a313aa1ac440b8823104229dc3c486f90fb60aa4153868318ba1bc45bb84cf09ba200c0df8cd31386) (q (ReplayFast.packedGroup 6 0x262405c84dd148e20ac6938aef123102e61ba8119017106de1b9836f035b246449a8673038d06ae4b789a30f1626dc0d5856508da1f9c08b81b7015906ae08789a310da074c0d58b7703ca22642708cda80fb14742a28cc100fa27cc1b481ad03be20843f387db0ac1073617182e5002d02b602f8898807300e405640ab807202aa045c0390115047e01c811e802700e400941cb8072327a017c039005d037e01c80de810700e404141c9807234ea0e1c039060d061e01c8186838300e46b441bf807232e20c0c039030106f601c8462837700e467f41b9807207ba0a7c039029d06d601c886a836700e421541af807210b20d4c0390769069601c8420834300e41c0419b80722bb20ccc03906f9065e01c8aa48123036433981450215022e2ce809081030204045406b80d6022a0c9cb330115063e223808a831b2314045418b9aae022a006c00d0115062614b808a830f0ab40454185848a022a012c025011506061f8808a82f725f404541779562022a024c049011505ce159808a82df17e4045405580aa022a0b3cab90115055e2dc808a829f0944045414b95b2022a0a3c58501150516127808a826b170c04541338cde022a098c5cd0115048e2e5808a822316d4045410b8b6e022a084c57d011503d62ce82ee81e716740cb40d98b8e022a01cc03910dd00f600080210f5900e636688770002212c2ef803d00722a3a062c2c3176d02e60f28252815b015c09780ad155235a205bc3a1140d02d628a8ad2815f0d6c1ac857515a502b626b8b0c8157063c08f40a986620de431040a789161344254409794ba025a048c2d70d3e122c33580ff0d9e30fc6348c4108c6109410c408b81161b744ed408b929a00044ef86cd13b5021609382e11b520e2a040c5c9004a231203ecbbd105228744f9401d91b60cfc00e405f87261b1427086d112fa341436e8d0d1a0e185402f8c83111a33d42458671195e16ec53384c1025a01ee6a9855a80bf0e4c2708d0b12fa12c45de82ef105220bc50e879700ce017c4c4406792fa1384577808080bf0f8c0a0810f19ba27cc45d401581e604f2009c3d3079a3562005c431002a002c00983b1076a129a014cd4f142219445cc4019808a07940a64005929e341c68586cd000a017c00c88e5046a343430a8d07129e001402f8d0b00ce1b3400189450032239413c888307c20d1c01440679a1a18546858d07129e1b34001805f00322394002894511062bec014c029114d017e683894f0d9a000c441805f000a342c30a806711ca01ec48f8123012101ee1128235066629943f8406780be240c1618d07129e1b3400188831a163434343861500f61374033891f02460dac4a38671016d01ee4a78d0d1a0e1854685805f0d9a000c441807b123e019e0028d07129e1b340018d0d00fa019c453407b92060b0c343884b02460dac4a384cf091633cc0c24067843e01a411587f080bf253c3668d0d00be229c033807d11c9019e683894f0d9a000c4418d0d0c2a342c02f88a7005225140ed851d0ce61a1c36a82310bba28142a280a680bf001461888e5129e341c3668d0b0032017c48f82c500061854686867311061a1c4248941127632c434084cf128e082c17585190a161d5c3af89fb0ede297c3ed881d17de039c62280b50c1e2c9a02fc6730d9a000c16e821f067201a408587f100ce017c03d83d70a66187462081a50346114c06080a880f7212c4b888350d42184c14382b71025001600280851205001603d8d07129e1b340018883000a231c68586150daa3434339808b02221774453851d03b608c44a58ad710421f6c52980a787f6251a045c07b1a0e253c36680031106001446386151a1a25140568029066a229a042c07b1a0e253c3668003110600144638d0b1a1a1854045894b014e229c19a8084814f2b5c41087db05f2000c44180290a3a076c4a28a530123251c3388114811708c403dc8c71a0e253c36680031106342c68686870c2a212c472801900f6240c161817d1296022c4a384cf091601f44538a0913f62074084408b8ba2022c26e813507a202e441184ab14823502045c11909620b0c343893f07d2022c4a6866f0afa16c42db8623047631145278300811704642a283e3097a10a43e2407b9a0e253c3668d0b11ca006400186150daa34344418005118e1a1c424894112760b7433980af06a6029c03d89470a8a03d449f83e90156252c2e88091129a0f8c1b4808b0cca16043f880f102ea031408784bd0f8a1ef43dd8a4714821be450e87d310561ab404b8c65016a2ef414985191ae22a0c06c807e80f700642678aef00f502be683894f0d9a342c00c80af01eb137457740af9a0e253c36680031106001416e8d0b0c2a00644638d0d0d0e24fc03d894707d21514055894b012225341f1808b0cbe160405d88a7014e1fc40ba80af065502ee0ed8cc08117174433982dd0176022c2cd40bb8ce60b741ec81310cd6291423e848f07aa2b3c3f8861104e2188c5e540918ba219cc16e80910afa2ccc10e40ab8ce6182456b8817103a297c3f28bbd03a20d54035894c80f7006426781e30916133c33982dd017602442be81310cd5001600280ab129e247c4638d0b1a1a1854683807a816b07942ee893f19ea11b405a40ad9a163434343894f0d9a185468386d5128a006428a8029016223944538947160e) (ReplayFast.packedGroup 6 0x62c006891d007a018404b809e80e700cc0c5891c8077000c00280eb000200442468047005a042407384eb00f6026444e81e712ee21d44d584cf0106028417689e70ebe27ec4c68b490fb61e0c40e80a3147a2d5403f81f7049500b6001800501d61234211807b0132011c0008011113a079c03984cf010604040a380a1192200b401d814b07b9028624685070a562a0445f87250faa0282080c89d0106133c246801101ce0bb43af81010a0e314a080c4cf091a108c648802d02ce0f72041c0c701aa310429588be80e7001400089d9000603ac2468099008e004444e807b138e01cc07389fd194e2d9c04140e785820b1404fc66b0d4615da041c4eb000200440f3897710ea26ac3ce8a5d0eae1d7c4fd87bb0fb61e0c40e8a3d16aa0a2c1aa809f0a0e147445f808313f21aac2bb86850c961414522853d05ba2e7425c40838a0e0004246860911be278c06c808301ce15dc0da833902f2040c39040e7854a0184012891c81070004008866b0d4615dc030818d123901ce002800113b213ac04c804712ee21d4001889d135603ac03d865f0cce051c03980e70c0e18043ce8a5d0ebe27ec3ed878316aa28f400089c7091a00440f3897710ea0d541458083013f159c2b1809f11d1039e00084eb03ce25dc43a89ab020227ec52e811b104620843c487db16aa039c4f68a3c81cf00044d5897709d621d408089fb14ba046c411878916aa0d544e3848d0022079c041c5070a3a22fc04184dd07d2039c2bb806100d6247208dcca7024904060008783103a2d544fc86b106aa15dc28e88bf01cf05e454f407380f6000c0028001113a271c4ec8099008e079c4bb887505ce26ac46f860902020aa4073891d0232282409080728203079c51e8a7705322ce43c085190d1227d408040e7828e199c0088145162e17ca04cc005000214ea04bc00105ca0b842bb80611239011e0028001008e263400180eb002217744f14047800a000429d80050002000c44e80eb00f61a9c371809711be046c11689d90b7e15c4094811b000a000400180eb0d4e1b8c04b83ef01e616fc2b88003000a000444e80290b1201ec1f781e712ee21d44d580eb013222fc03485770d1a0e44023835706b6285448e81ff0f261f541de815501ce12cc4e34129851624943c28b548133079c28e80d51502026439287d5051601fc6a881fe82370014000800301d6227435386e3012e237c03d81e7147a1e043c389f5143a1f6c05180af194e08b44ec40af80060014000889d12ee21d44d5807b14ba04e2051c4690a32159a04bc89d00f6079c4bb88751356028c51e82990f0227d450e8a5d18ca025c3458bc10235028e1f780f312ee21d444e89ab00f6177c05189c7099e2b9c67440a385520a9c0f383e306d2028c52e86eb022e151c25e87bd0f7628743e98c6502a5028e15482a70eae27ec3dd8783103a2d546328751015e25e40518778824328a43a84069913a182446f821f00d208ac01e40fd824e037206fc1c90951032e100831e81731754308857f0196166c2478223005d022e2258449082901f6270816880f718545a2800113a1017632d8669038208041bf819a8037133c3388177195a022c67a85bb00ba148c44c807b0d6e1b2c00d8d0a80f733d42dd84cf0ce232b44f183bd0002341a02ec4cf0ce2122c67a807d195a16ec09b8c59025a01744f180011a0e01ea02ec671099e33d42dd8cad026e04a403e812d02ee27542b888fb18b2043c2de848b0d6e1b0c3638d0b1a2e32544ea89190586141c09088db0b5e031c07e817f00ba005c49a826b039a0cb2045c0f318b219c424584cf098e073c29e80b9002a253c00089e31a2e2d1436186c701be045404580ff126a029c6b6868d0a0e214c0e98a0481bf0ae406f40b998b21b7c03e86d1039e0ef42ad81bb09f203fc0534067892e043c05c807d09c2137426d889913120fa4340806681cf01145d04067821e01f44e18119123219cc575893515520e4c6868d0b00ce109c47d80bb028a05cc012831080cf2734087807d138622ec0338054817326dc087807d13860e4c0bb80b9002219cc48c81191132337445d86df1a1a019c30a40b9821e01f40bb89c307261a0c5d285bd131234346858d070c2a0f8c2a28067117602e40738461035501f633884cf19ea16ec5334067896203d403e84dd00ce2bbc0d5c8990232246203ec5450d0e26241f181ab14be0a4c35d862500f906ae40b89f28173205c3e9898907c6342c30a85451a1a1a1c4a780b90efa0afc0a088190ca62ed43558519021e26dc0c180e7113204640d581ac81cf138466e40b99a16343434386150a8a291c41586bb0c4a253c35f81b7102e26241f180b1136e1ab42a28687148e20ac14987d30f22141c285851901721f9c44c88a508da138407c8bd3080902ee1f186151a1615146868687129e02ec16280b106d226dc0ea87d3102e2b4c3558519035605043e28a470ee620ac09d80e70d76189405c41ab91760f8c2a289a312de043c08c891903ae20c441687730e8606c41aa836d061606ac11d86250bce16b20ebc54505261aec31281aa83ab343468586150a8a0f8c34387bb14be050435f8d27021e0d5448c830b08c219cc12485bf061e27541708233002d02e63438545148e20ac35f87bb0fa61f1437c89a312de142c28c878b0fce1dd40f2856508da))) (q (q (ReplayFast.packedGroup 6 0x17a036c08300da2ab2005c1af03660694048800a80c701ec4e18063136d01fe55481c1011e058c04784e100fe01a2047c25500a20684185407f955207040ae86dd00561b443398ac100fa023c11d807f136d023e1888b4705c2043203fc0c70ce62b0403a807f138e08f405989d880ff01d4015807d1176145c06389c307c6151463a407d81d2005a03ac18700ea014412e8025029d01ee47b89d71262235c571881080eb04c40c0406b891e06a2007c2a9054e003a02dc9fb0f061d5c50b884d107604741cb83990512026c04f404182b6294a018c6870d26226c49b8aab065e2a62016c05709be0592014c6090051007e0c8811e802b14cc295816a800714ec0018075113a1cac00489bb1a5e0e4c11482311a5a0bd446f89d9091e18240088ba5131a005426783e9003e0d24698881d0fca07440b8806b028a332c0ab401f8e56000c03a889d001226ec696848f00222e9400a805b131a08c44ec822911be182445f808f00a9000e3958075113a01ec061807f137624744bb8875019e271c08c8b7312720d2411488bf11be01f40188035073e0a9415489e3005a007c2ef80730a3a010440e87d70d6227a400140418e4e1d9c0a4814d01a601046268bba80fb01d444e891d00fe26ec06789c7023200445d2807b01861e043c18a1d0e4e052406381c9027a016c118851d13b21824358407b80fe26ec03a889d00fa22fc082809512a6079c03d805b01bd01f603a889d03b2076c03e89528187279403a889d00fe26ec0648953123a34bc061834b127222fc1ab82cb14721dfc50b8b7d138e033e008811481930d0c69740c3866e34ba03fc075113a0024395407d80fe278a03ac22911be01d4059819500f901d605980ff039208bc00880748167004465681c502b102be0cc832480fb26344ec89e3016624e461f88bf015e01f44dd40b3802201cc36a89e50c121a34355881d016626ec2ef8a70816718241df85150d8102be4f183bf002201cc36a851713ca18243588859103a03643d98683093613645a840a5981e21840d14003800603ea050c0031401027e00181fe80f3000c059407780060c4a038c0031a91016600180ce809f000c3a8404780062a0a01ec003083900ee001878a8067000c3d1402d80061bc200fc00316ed004e001879c801f1bac001c03b0006263c04f802d134e145420d8419082e01e403b807108b6116422b80470026222c3258687189200445ae800e8027000c4c7802d134e116c22e8457013e011c28a888b151200f2001c003002200040194003814225ec0578013111600b400188ed134e016411885bf1335004e22d8459013e02844bd80a5132600b4057888b003e12f44d3804f08ae10240a18c0100b2004c3e940af813e02844bd80a51326000c476845b08b2115c27080ff14e206f42de80a708fa096c6388c48814f03fc27085ae814b133c24580a112f6000c476809f08b2115c05280ff14e2029c25585bd0a0e0ee43ec8c1a814b133c01d8ae702290286050802d134e000c47680a5111603fc26e845b08ba196c00884a90d0e350c2838b3c814b041c4c9802d08b61164052890b0232007c25e40a58ce602862ee89a2813f01845a28941000226aa009c45b08b2004a04cc6930275025e2ae86e28123157429c408b8aba11ea041c55d08ed01ee297807a80ff1b8403d40738db601ea034c4e500f5018636f807a80b7136c03d404f82da01ec22d845d0f221e5452f87d71a86013c60040598d4e0164023898e80b304c4099845b08b2016c67a8993003e12f408781191216051418886670215007e0b6807b0f76291c3e9882b1802007c027c1e713561b444a0404782da01ec35380090a2a250460d86d10fa626ac52f801e806700cc4a0403d807a0044341400393461b6c36e86cd000500f622d845908ae138426c84e5131e264c03d851508fe312201dc5df134500ce36e89a280271eec3f584b70c9e004a016c02d13561b344d1402d80021b644a0401388b211742d2400d980227b428c8cbe8007000c002800101d60044023800d026200ec02d8192801b01ec0028047000603ac000889d03ce00340b5803d0cca00b426e81230026312c25380c7011601045ba402d80f6000c0028001113a01cc4e3803d0cce011c00881e700b20104098802d006624740a2825f054a0e52016c0050002000c44e8073138e011c01e81470cce19942b7807b01d60264006802d13b205ac353801103ce031c06a88bf0a6612b41dc83d7089a013c48e8061141215dc3ae806904110166039807b00060014000889d138e011c01e81470cce19940758099001a05ac353801103ce2dd406380d5117e14cc25683d7089a0164027891c80b304645048a3b0299013e02781450dc60c440e180c100b202940cf4073800a000c07584cf008e05da01ec005000603ac023803d099e05da01ec003000a00044e3804700760364075805b00060014000889d008e00ec06c80eb0132003401689d902d610cc008810b012208ec48e82c302320c043b289f5143a329c057403b81321a9c371402d82d604d408480c913c5003603d80050132011c0008011000622740f380eb005a042401d89c7001a141c29584fd117e291406a8033018626b448e400d80f6000c0028001113a00ec4e380eb091a011c01681e713ce0fa403980c7095a0f6408480010022) (ReplayFast.packedGroup 6 0x26dc00d8a7113862d142de85d913aa005c47d801d018e160c07c88bb03c2147400f8919058600a402c8a8105da11b43c089fb00b60e7c40e804e803f031c12482df019a15dc10f86af00710076003894f00fa008444c866d16ca002c4db8a710bb213842d78007129e01f401088990cda2d9400589b7003629c42ec817b13aa00244e18989168a0f8c2de84e112de19a423e801d12320e241c5808d00a205940b081d30396043c45d84bb0a3a00bc3de87c10f7628743a187d30126028c01b401d891e0be412e8052802f0724053400b800e01f4336894f004222645b28989168a002c0bb818f09b224644e1847f003a0fdc005800700fa19b44a7802111322d944c48b45031e24640bb84d9138611fc00e85890012145406288bb016e031c072802309360eec00f8a29002d008e3dc8a41002d0076004851513aa0efc24d87b91482007450488fa803b145424d87b3103a008c358400b800e01f45a2866d129e008444c8b6513120024079800b0d92136444689190d0627542de801d11f62164011cae300e900762b8804c8017001c03e8b45138600244b78989001627541fb800700fa2d144e1898912de0024005801d08fe145424e80c70936008c1dd801f104629044ea890d1176005e003894f00fa008444c82230466282400b80851231007e4ea8009000e01f45a28515129e008444c896f10da1ab434586890d1a15dc11888fb12ea1ac4050803d041a08cc00b80fd1232282454a8078803b25bc004800700fa2d144e18989001627541f1847f0f5e1ee43d987bb1482207425d810f07ee0024003807d168a1454356868d0aee0374504891880170f8c23f8515077e16fc24d87af0f6a1ecc3dd87eb0e7e283440e82bf1642100c3828093087200da004c00701b6253a003c393000e002444c80271176022447d800b13c20d0c54c829480170184003800911320e4c01388bb011223ec0058497003e0074657819501ea015a00ec01f0d4e001c00488990726009c45d808911f607140188989003a020c4ea401f800e002444c839302ee136405889c2803b14841c9808911f616fc5c5801c8013001c09f801f11f6010c00488ba803f01841c98d0d125a001e1c986c50036270c0128577005a246402088fb058634340e28061008e001c31f835511760cc400f827902fa27541118233002e01ac078817509fe029200fc331072600e415d801f0749011e0e286c50036270c0308545072600b40338899004e05ec45d80f5011601b440b8cf1131101061978086805b00942bb86c50ce6071c02088ba804b1b140168919001622641c980411176010c0e288fb0d6e006c3398ba507d226244e180bb026205140c48157004a042c0b780488083002c44c801b138619cc5d2898900ce0e4c0c1805507c634340e280610a3a05040ed8040805b1b1400d8067072607141b58b150ece20ac0168d0c803732bc00d402d93862ef403040279132002c48c802d066215dc01380ad0da21322013c02d066215dc1a289e11132002c48c804311f6060c0e2802700c100b61c980611a1a1b444f18687008623ec01688990016246416181f9030614540138577013a1ab44e1882309b2290417880c700fe032c0cb81990749009e34382c312de21b41b580b5013a205c4118a170ede297c520831b008e02640138963060a083c17880d1071d00b644c800b03f21b1405680f909c200b41aa80cb02be059400d893d12b6012c0ce40438682010a004c899001234344a78061038a023c47d80910f6620744f940919132035c004894f00c2343405e89c3195e26245ab823113a9023e44c8009129e343438781c48113253c071806101122464161808b193a208a045cd0d13e60712044c00b129d020e058888d138501fe04481f3037d016628e81e10ace1f7c3ea8a41143a0162017c51d03c232a42b1864b08d61f4a00fc21f003e07f40dc811f015609a40ba802f109e12b433080ae80fb278c000800480f72764000894a80eb08a401c40578bc2139c5cb8057079e104c04582011ab61d14065406d89ba17845cb8057079a104c04582011ab603b4065405d845a00e2023c2cb06d62c72015c02b11f500fe05f802b0d4e0e4c02e402b8dba1b3401588e480770f8c3be84bd090a045c02340378ae200dc51585a5052220dc316803f0ffa150c01d40699a1a000468b86cd0a75018e344868b0025017e3398145030a0c3202ec021012d00e646d86cd0dba237c00088c6804b09343398111004a0a84186402b800223fa005c02b00162af2015c67300ea015c01c85e1174a03bc27380f507bd002e005812f1552023c0e084d902c5002e03f81270dba002c1198223002d002e03f800b0dba01d4270810f005627544db83e315ca34fc493402b801601fc095819700d2049c03a8d9b137e2b1c1df85710b7e23cc2c887e90fca289c40e8b5b116602a436c8577016a2712005c07f02560fbc03a802b001601740e08151049a19cc65681c30b5e270c4ea83eb136d00ae12e8ae6801701fc095819702ca00ac02f81a1074a018417a86dd0ce60ae403e800a80bf018436e81650056031c03a8673195a1b44573825718de017c07c80f70db201f410f8063138e117c4dd4063947e018a02fc07f0256065c015812707de002c1148221034a01b2005c673005601fc093810d092e1b6400582b906aa)) (q (ReplayFast.packedGroup 4 0x4008801701d617744c6889d12ee177c0018cf500d200ac4e3800d0f0228740388b6700c500363a981e712ee21d451e8b55054a0d54145800f055601bc022846d0026046400c87250e4e28743eb8ca70019004e1aa877712ee24741bb80810d1a16fc1f1807118661022007c2a510ea00a400785bf006a006a005c6cd0002004400b80eb0bba263444e807303ce0e4c004807b12ee21d400985df0006002c67a806900561d7c3ae89fb138e2d243ed8a0d103a28f45aa80a319ae329c1528355051600cc3aa877b002a0aac02780650037020448e40158516079c05183a300de00640aa8119022612d41bb80770721004e3c089f500171b340008017113a25dc43a800300e6297401f400980ba1b3400b8001113a004403981e70ba21b544f280eb19ea271c2ee898d12ee21d4005802b002628f45aa83550036297400781a7006a151c5ff891d0aee017c16e802f061e02e418688bf01822f6c004801501c20cb200dc35505160aa40f3897710ea1d5c3af89fb0f761f6c40e80a318ca013c474891d0076017a009c7810f061e1c4fa8a1d0e4e1f6c66b8c650746028c6b88012802f005c00080058dba001200bcd0b0d9a00442ef839302b21a0a005c0010005002613c821a800f0024003894f00fa008444c866d12de21b45b289890016) (ReplayFast.packedGroup 0 0x1c002800b00e61b341c9800900f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1795488 : (runProg 6 (evenMask 217) (s1795488,get4 s1795488 0) p1795488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s1795488 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z801,Z1837,Z2758⟩,⟨⟨(R u71 Z321 71),Z3944,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1101 u18 18) u30 30),(R u57 Z2070 57),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z483,Z4034,Z483,Z483⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2313 101),Z3359⟩,⟨⟨(R Z651 u69 69),Z4106,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1585,(R u121 Z2523 121),Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 (R u82 Z892 82) 84),(R u101 Z1890 101),Z2804⟩,⟨⟨(R u71 Z362 71),Z3962,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1175 71),(R Z2142 u58 58),(R u121 Z3149 121)⟩,⟨⟨Z515,Z4051,Z515,Z515⟩,Z1477,Z2348,Z3430⟩,⟨⟨Z701,Z4123,Z701,Z701⟩,(R u128 Z1636 128),Z2607,Z3668⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,Z935,(R u37 Z1912 37),(R u128 Z2899 128)⟩,⟨⟨(R u65 Z424 65),Z3999,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1235,Z2217,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,Z1538,Z2385,Z3469⟩,⟨⟨(R u71 Z736 71),Z4142,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1728,(R (R (R Z2669 u20 20) u56 56) u60 60),Z3721⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3924,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1023,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z458,Z4017,Z458,Z458⟩,(R u121 Z1277 121),(R u124 Z2265 124),(R u128 Z3310 128)⟩,⟨⟨(R Z596 u92 92),Z4087,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1559,(R (R Z2456 u44 44) u64 64),Z3570⟩,⟨⟨Z774,(R Z4163 u56 56),Z774,Z774⟩,Z1765,(R u124 (R u84 Z2693 84) 124),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z809,(R Z1843 u44 44),Z2771⟩,⟨⟨(R u71 Z330 71),Z3948,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),Z2086,(R u57 Z3110 57)⟩,⟨⟨Z488,Z4038,Z488,Z488⟩,Z1384,Z2330,Z3382⟩,⟨⟨(R Z673 u30 30),(R Z4110 u56 56),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1597,Z2541,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 (R u82 Z901 82) 84),(R u101 Z1896 101),Z2824⟩,⟨⟨(R u71 Z369 71),Z3966,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1196,(R Z2166 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z523,Z4055,Z523,Z523⟩,Z1497,Z2361,Z3436⟩,⟨⟨(R u7 Z707 7),Z4129,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59),Z3691⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3909,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z945 84),(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨⟨Z441,Z4003,Z441,Z441⟩,(R u57 Z1245 57),Z2221,Z3263⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4072,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1544,Z2392,Z3501⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1735,(R u84 Z2680 84),Z3746⟩⟩,⟨⟨⟨Z293,Z3929,Z293,Z293⟩,Z1051,Z2022,(R u121 Z2944 121)⟩,⟨⟨Z467,Z4021,Z467,Z467⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),Z2271,Z3322⟩,⟨⟨Z602,Z4091,Z602,Z602⟩,Z1564,(R u128 Z2464 128),Z3577⟩,⟨Z778,Z1813,(R u37 Z2710 37),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z830 1),Z1868,Z2780⟩,⟨⟨(R u7 Z337 7),Z3952,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,(R Z1391 u92 92),Z2339,Z3388⟩,⟨⟨Z682,Z4115,Z682,Z682⟩,Z1603,(R (R Z2565 u18 18) u58 58),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 (R u82 Z905 82) 84),(R u101 (R Z1904 u69 69) 101),Z2833⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1219 84),Z2170,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z531,Z4059,Z531,Z531⟩,Z1529,Z2372,Z3445⟩,⟨⟨(R u7 Z716 7),Z4133,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2641,Z3708⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3915,(R u84 Z184 84),(R u84 Z184 84)⟩,Z961,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨Z450,Z4008,Z450,Z450⟩,(R u57 Z1253 57),Z2253,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z573,Z4077,Z573,Z573⟩,Z1550,Z2404,Z3545⟩,⟨⟨(R u71 Z751 71),Z4152,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1752,(R u124 Z2684 124),Z3757⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3935,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1067,(R Z2035 u56 56),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z473,Z4025,Z473,Z473⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),(R u37 Z2287 37),Z3328⟩,⟨⟨Z626,(R Z4096 u56 56),Z626,Z626⟩,Z1571,(R u57 Z2490 57),Z3591⟩,⟨Z788,Z1819,Z2722,Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R u82 (R u65 Z847 65) 82),(R u37 Z1879 37),Z2792⟩,⟨⟨(R u7 Z341 7),(R Z3956 u56 56),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2124,(R u121 Z3138 121)⟩,⟨⟨Z503,(R Z4046 u56 56),Z503,Z503⟩,(R Z1469 u30 30),Z2343,Z3417⟩,⟨⟨Z690,Z4119,Z690,Z690⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u82 Z2586 82),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3901,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u82 Z915 82),(R u37 Z1908 37),Z2858⟩,⟨⟨Z410,Z3975,Z410,Z410⟩,(R u84 Z1225 84),(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨Z541,Z4064,Z541,Z541⟩,Z1534,Z2379,Z3454⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1712,Z2645,Z3715⟩⟩,⟨⟨⟨Z189,Z3920,Z189,Z189⟩,(R u84 Z1006 84),(R u37 (R u7 Z1971 7) 37),(R u121 Z2936 121)⟩,⟨⟨Z454,Z4012,Z454,Z454⟩,(R u121 Z1270 121),(R u124 Z2259 124),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z583,Z4082,Z583,Z583⟩,Z1555,Z2430,Z3564⟩,⟨⟨Z770,Z4157,Z770,Z770⟩,Z1758,(R u124 (R u84 Z2688 84) 124),Z3761⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3939,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,Z2059,(R u121 Z3039 121)⟩,⟨⟨Z479,Z4029,Z479,Z479⟩,Z1341,(R u101 Z2304 101),Z3339⟩,⟨⟨Z635,Z4102,Z635,Z635⟩,Z1580,(R u57 Z2503 57),Z3610⟩,⟨Z796,Z1825,(R u101 Z2740 101),Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z802,(R Z1839 u44 44),Z2760⟩,⟨⟨(R u71 Z322 71),Z3945,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1104,(R u57 Z2074 57),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z484,Z4035,Z484,Z484⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2317 101),Z3372⟩,⟨⟨Z652,Z4107,Z652,Z652⟩,Z1590,(R u121 Z2525 121),Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 (R u82 Z894 82) 84),(R u101 Z1891 101),Z2806⟩,⟨⟨(R u71 Z363 71),Z3963,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1177,(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z519,Z4052,Z519,Z519⟩,Z1494,Z2349,Z3432⟩,⟨⟨Z703,(R Z4124 u56 56),Z703,Z703⟩,(R u128 Z1641 128),Z2613,Z3670⟩⟩,⟨⟨⟨Z156,Z3906,Z156,Z156⟩,(R Z938 u20 20),(R u37 Z1913 37),(R u128 Z2900 128)⟩,⟨⟨(R u65 Z428 65),Z4000,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1239 57),Z2218,(R u128 Z3240 128)⟩,⟨⟨Z551,Z4069,Z551,Z551⟩,Z1539,Z2386,Z3477⟩,⟨⟨(R u71 Z739 71),(R Z4143 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1729,(R u124 Z2675 124),Z3722⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3925,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z459,Z4018,Z459,Z459⟩,(R u121 Z1279 121),(R u124 Z2266 124),(R u128 Z3314 128)⟩,⟨⟨(R Z597 u92 92),Z4088,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1560,(R (R Z2458 u44 44) u64 64),Z3572⟩,⟨⟨Z775,(R Z4164 u56 56),Z775,Z775⟩,Z1773,Z2700,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,Z810,Z1853,Z2772⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨⟨Z490,Z4039,Z490,Z490⟩,(R Z1388 u92 92),Z2332,Z3384⟩,⟨⟨(R Z675 u30 30),Z4112,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1598,Z2553,Z3620⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3883,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u84 (R u82 Z902 82) 84),(R u101 Z1898 101),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z370 71),Z3967,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1205 u20 20) u56 56),(R Z2167 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,Z1498,Z2362,Z3437⟩,⟨⟨(R u7 Z710 7),Z4130,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59),Z3696⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3910,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z947 84),(R u101 Z1936 101),(R u57 Z2924 57)⟩,⟨⟨Z443,Z4004,Z443,Z443⟩,(R u57 Z1248 57),Z2222,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4073,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1545,Z2394,Z3506⟩,⟨⟨(R u71 Z746 71),Z4148,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1737,(R u124 Z2681 124),Z3752⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3930,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,Z2026,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z469,Z4022,Z469,Z469⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2276,Z3323⟩,⟨⟨Z605,Z4093,Z605,Z605⟩,Z1566,(R u128 Z2471 128),Z3578⟩,⟨Z780,Z1814,(R u37 Z2712 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z833 u18 18),Z1869,Z2783⟩,⟨⟨(R u7 Z338 7),Z3953,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1149 7),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,(R Z1392 u92 92),Z2340,Z3390⟩,⟨⟨Z683,Z4116,Z683,Z683⟩,Z1606,(R (R Z2566 u18 18) u58 58),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 (R u82 Z906 82) 84),Z1905,Z2839⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1220 84),Z2181,(R u128 Z3200 128)⟩,⟨⟨Z535,Z4060,Z535,Z535⟩,Z1531,Z2373,Z3446⟩,⟨⟨(R u7 Z719 7),Z4134,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2642,Z3710⟩⟩,⟨⟨⟨Z185,Z3916,Z185,Z185⟩,Z969,Z1957,(R u57 Z2928 57)⟩,⟨⟨Z451,Z4009,Z451,Z451⟩,(R u57 Z1254 57),(R u124 Z2255 124),(R u128 Z3298 128)⟩,⟨⟨Z576,Z4078,Z576,Z576⟩,Z1552,Z2406,Z3547⟩,⟨⟨Z758,Z4153,Z758,Z758⟩,Z1753,Z2685,Z3758⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3936,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1072 u69 69),Z2052,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z476,Z4026,Z476,Z476⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R u37 Z2291 37),Z3331⟩,⟨⟨Z628,Z4099,Z628,Z628⟩,Z1572,(R u57 Z2493 57),Z3596⟩,⟨Z790,Z1821,(R u101 Z2729 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z849 65),(R u37 Z1880 37),Z2794⟩,⟨⟨(R u7 Z342 7),Z3958,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1169 71),(R (R Z2138 u44 44) u58 58),(R u121 Z3142 121)⟩,⟨⟨Z509,Z4048,Z509,Z509⟩,(R Z1470 u30 30),Z2344,Z3424⟩,⟨⟨Z694,Z4120,Z694,Z694⟩,(R (R Z1630 u30 30) u64 64),(R Z2588 u122 122),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u37 Z1909 37),(R u128 Z2887 128)⟩,⟨⟨(R u65 Z415 65),(R Z3976 u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1226 84),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z544,Z4065,Z544,Z544⟩,Z1535,Z2381,Z3456⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1723,Z2646,Z3716⟩⟩,⟨⟨⟨Z247,Z3921,Z247,Z247⟩,(R u84 (R u82 Z1008 82) 84),(R u37 (R u7 Z1973 7) 37),(R u121 Z2937 121)⟩,⟨⟨Z455,(R Z4013 u56 56),Z455,Z455⟩,(R u121 Z1271 121),(R u124 Z2261 124),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,Z1556,Z2432,Z3566⟩,⟨⟨Z771,(R Z4158 u56 56),Z771,Z771⟩,Z1760,(R u84 Z2689 84),Z3762⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3941,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1080,Z2061,(R u121 Z3040 121)⟩,⟨⟨Z480,(R Z4030 u56 56),Z480,Z480⟩,Z1358,(R u101 Z2307 101),Z3341⟩,⟨⟨Z637,Z4103,Z637,Z637⟩,Z1581,(R u57 Z2506 57),Z3612⟩,⟨Z797,Z1830,(R u101 Z2745 101),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,(R Z1840 u44 44),Z2762⟩,⟨⟨(R u71 Z327 71),Z3946,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1110,(R u57 Z2076 57),Z3105⟩,⟨⟨Z485,Z4036,Z485,Z485⟩,(R Z1367 u59 59),Z2325,Z3373⟩,⟨⟨Z659,Z4108,Z659,Z659⟩,Z1591,(R u121 Z2529 121),Z3617⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3880,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u82 Z895 82),(R u101 Z1892 101),Z2817⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,Z2144,Z3155⟩,⟨⟨Z520,Z4053,Z520,Z520⟩,Z1495,Z2351,Z3433⟩,⟨⟨Z704,(R Z4125 u56 56),Z704,Z704⟩,(R Z1653 u92 92),(R Z2615 u59 59),Z3689⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R Z940 u20 20),(R u37 Z1915 37),(R u128 Z2905 128)⟩,⟨⟨Z436,Z4001,Z436,Z436⟩,(R u57 Z1242 57),Z2219,(R u128 Z3246 128)⟩,⟨⟨(R Z567 u28 28),Z4070,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1542,Z2388,Z3486⟩,⟨⟨(R u71 Z740 71),Z4145,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1730,(R u84 Z2677 84),Z3724⟩⟩,⟨⟨⟨Z287,Z3926,Z287,Z287⟩,Z1030,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z460,Z4019,Z460,Z460⟩,(R u121 Z1280 121),(R u124 Z2268 124),Z3319⟩,⟨⟨(R Z598 u92 92),Z4089,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1562,(R (R Z2460 u44 44) u64 64),Z3574⟩,⟨⟨Z776,Z4167,Z776,Z776⟩,Z1791,(R u37 Z2703 37),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,Z811,Z1865,Z2773⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,(R u7 Z1139 7),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨⟨Z491,Z4040,Z491,Z491⟩,(R Z1389 u92 92),Z2333,Z3385⟩,⟨⟨(R Z678 u30 30),Z4113,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1601,(R Z2562 u58 58),Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 (R u82 Z903 82) 84),(R u101 Z1899 101),(R Z2830 u56 56)⟩,⟨⟨Z386,Z3968,Z386,Z386⟩,(R u84 Z1213 84),(R Z2168 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z526,Z4057,Z526,Z526⟩,Z1499,Z2366,Z3439⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2620 u59 59),Z3699⟩⟩,⟨⟨⟨Z182,Z3913,Z182,Z182⟩,(R u84 Z948 84),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z444,Z4006,Z444,Z444⟩,(R u57 Z1250 57),Z2250,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4074,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1546,Z2395,Z3528⟩,⟨⟨(R u71 Z748 71),(R Z4149 u56 56),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1749,(R u124 (R u84 Z2682 84) 124),Z3754⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3931 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,Z2029,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z470,Z4023,Z470,Z470⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2278 37),Z3324⟩,⟨⟨(R Z621 u5 5),Z4094,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1568,(R u128 Z2481 128),Z3579⟩,⟨Z785,Z1817,(R u37 Z2716 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u82 (R u65 Z840 65) 82),Z1870,Z2788⟩,⟨⟨(R u7 Z339 7),Z3954,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1163 71),(R u121 Z2109 121),(R u57 Z3123 57)⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,Z1393,Z2341,Z3401⟩,⟨⟨Z684,Z4117,Z684,Z684⟩,(R (R Z1627 u28 28) u30 30),(R u82 Z2574 82),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z907 82),(R u37 Z1906 37),Z2855⟩,⟨⟨(R u1 Z395 1),Z3973,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u84 Z1221 84),Z2183,(R Z3209 u122 122)⟩,⟨⟨Z538,(R Z4061 u56 56),Z538,Z538⟩,Z1532,Z2374,Z3449⟩,⟨⟨(R u7 Z720 7),Z4135,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2643,Z3712⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3918,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 (R u82 Z999 82) 84),Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z452,Z4010,Z452,Z452⟩,(R u121 Z1265 121),(R u124 Z2257 124),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z579,Z4079,Z579,Z579⟩,Z1553,Z2407,Z3551⟩,⟨⟨Z764,(R Z4154 u56 56),Z764,Z764⟩,Z1755,(R u84 Z2686 84),Z3759⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3937,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1073 u69 69),Z2055,(R u121 Z3037 121)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R u82 Z1331 82),(R u37 Z2294 37),Z3333⟩,⟨⟨Z631,Z4100,Z631,Z631⟩,Z1574,(R u57 Z2497 57),Z3608⟩,⟨Z791,Z1822,(R u101 Z2736 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z856 65),(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨(R u7 Z343 7),Z3959,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R (R Z2140 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,(R Z1471 u30 30),Z2345,Z3425⟩,⟨⟨Z699,Z4121,Z699,Z699⟩,(R (R Z1631 u28 28) u64 64),Z2594,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z928,(R u37 Z1910 37),(R u128 Z2893 128)⟩,⟨⟨(R u65 Z418 65),Z3978,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1227 84),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z545,Z4066,Z545,Z545⟩,Z1536,Z2382,Z3458⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,Z1724,Z2647,Z3718⟩⟩,⟨⟨⟨Z261,Z3922,Z261,Z261⟩,(R u84 (R u82 Z1012 82) 84),(R u37 (R u7 Z1974 7) 37),(R u121 Z2938 121)⟩,⟨⟨Z456,Z4015,Z456,Z456⟩,(R u121 Z1274 121),(R u124 Z2263 124),(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z593 u92 92),Z4085,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1557,Z2435,Z3568⟩,⟨⟨Z772,Z4160,Z772,Z772⟩,Z1761,(R u124 Z2690 124),Z3763⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3942,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1092,Z2064,(R u121 Z3041 121)⟩,⟨⟨Z481,Z4032,Z481,Z481⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2310 101),Z3351⟩,⟨⟨Z644,Z4104,Z644,Z644⟩,Z1582,(R u121 Z2516 121),Z3613⟩,⟨Z798,Z1831,Z2748,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,(R Z1842 u44 44),Z2770⟩,⟨⟨(R u71 Z328 71),Z3947,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1126,(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨⟨Z486,Z4037,Z486,Z486⟩,Z1378,Z2329,Z3380⟩,⟨⟨Z665,Z4109,Z665,Z665⟩,Z1592,Z2537,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u82 Z899 82),(R u101 Z1895 101),Z2821⟩,⟨⟨(R u71 Z367 71),Z3965,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,(R Z2164 u122 122),Z3158⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,Z1496,Z2356,Z3434⟩,⟨⟨Z705,Z4128,Z705,Z705⟩,Z1659,(R Z2616 u59 59),Z3690⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3908,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z942 u20 20),(R u101 Z1932 101),Z2908⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,(R u57 Z1244 57),Z2220,(R u128 Z3247 128)⟩,⟨⟨(R Z568 u44 44),Z4071,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1543,Z2389,Z3500⟩,⟨⟨(R u71 Z742 71),Z4146,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1732,(R u124 Z2678 124),Z3739⟩⟩,⟨⟨⟨Z290,Z3927,Z290,Z290⟩,Z1032,Z2011,(R u121 Z2943 121)⟩,⟨⟨Z461,Z4020,Z461,Z461⟩,Z1288,(R u124 Z2269 124),Z3321⟩,⟨⟨Z599,Z4090,Z599,Z599⟩,Z1563,(R (R Z2461 u44 44) u64 64),Z3575⟩,⟨Z777,Z1799,(R u37 Z2706 37),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z823 1),Z1867,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z335 7),Z3951,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1145 7),(R u121 Z2100 121),(R u57 Z3116 57)⟩,⟨⟨Z493,Z4041,Z493,Z493⟩,(R Z1390 u92 92),Z2335,Z3386⟩,⟨⟨Z679,Z4114,Z679,Z679⟩,Z1602,(R (R Z2563 u18 18) u58 58),Z3651⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3885,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u84 (R u82 Z904 82) 84),(R u101 Z1901 101),(R Z2831 u56 56)⟩,⟨⟨Z387,Z3969,Z387,Z387⟩,(R u84 Z1215 84),(R Z2169 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z529,Z4058,Z529,Z529⟩,Z1527,Z2368,Z3443⟩,⟨⟨(R u7 Z714 7),Z4132,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2632,Z3707⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3914,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z952 84),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z446,Z4007,Z446,Z446⟩,(R u57 Z1251 57),(R u124 Z2252 124),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4075 u56 56),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1548,Z2401,Z3534⟩,⟨⟨(R u71 Z749 71),Z4151,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1750,(R u84 Z2683 84),Z3756⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3932 u56 56),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1060,(R Z2034 u56 56),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),(R u37 Z2281 37),Z3327⟩,⟨⟨(R Z625 u5 5),(R Z4095 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1569,Z2488,Z3589⟩,⟨Z787,Z1818,(R u37 Z2719 37),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u82 (R u65 Z843 65) 82),(R u37 Z1873 37),Z2791⟩,⟨⟨(R u7 Z340 7),Z3955,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2117,(R u121 Z3136 121)⟩,⟨⟨Z500,Z4045,Z500,Z500⟩,Z1447,Z2342,Z3413⟩,⟨⟨Z685,Z4118,Z685,Z685⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u82 Z2583 82),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u82 Z910 82),(R u37 Z1907 37),Z2856⟩,⟨⟨(R u1 Z398 1),Z3974,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,(R (R Z2191 u44 44) u59 59),Z3211⟩,⟨⟨Z540,Z4063,Z540,Z540⟩,Z1533,Z2375,Z3452⟩,⟨⟨(R u7 Z722 7),(R Z4136 u56 56),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2644,Z3713⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3919,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 (R u82 Z1000 82) 84),(R u37 (R u7 Z1962 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z453,Z4011,Z453,Z453⟩,(R u121 Z1268 121),Z2258,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z581,Z4080,Z581,Z581⟩,Z1554,Z2408,Z3563⟩,⟨⟨Z768,Z4156,Z768,Z768⟩,Z1756,(R u124 Z2687 124),Z3760⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3938,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1074 u69 69),Z2058,(R u121 Z3038 121)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R (R Z1337 u92 92) u122 122),Z2299,Z3337⟩,⟨⟨Z632,Z4101,Z632,Z632⟩,Z1579,(R u57 Z2499 57),Z3609⟩,⟨Z795,Z1824,(R u101 Z2738 101),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 (R u82 Z891 82) 84),(R u101 Z1889 101),Z2799⟩,⟨⟨(R u7 Z344 7),Z3961,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R (R Z2141 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨Z514,Z4050,Z514,Z514⟩,Z1473,Z2346,Z3427⟩,⟨⟨Z700,Z4122,Z700,Z700⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2601,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R u37 Z1911 37),(R u128 Z2894 128)⟩,⟨⟨(R u65 Z422 65),Z3979,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1232,Z2205,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z546,Z4067,Z546,Z546⟩,Z1537,Z2383,Z3467⟩,⟨⟨(R u71 Z733 71),Z4141,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1726,Z2650,Z3719⟩⟩,⟨⟨⟨Z264,Z3923,Z264,Z264⟩,(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z457,Z4016,Z457,Z457⟩,(R u121 Z1276 121),Z2264,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z595 u92 92),Z4086,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1558,Z2439,Z3569⟩,⟨⟨Z773,Z4161,Z773,Z773⟩,Z1763,(R u124 (R u84 Z2691 84) 124),Z3764⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3943,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1097 u18 18) u30 30),(R u57 Z2067 57),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z482,Z4033,Z482,Z482⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),Z3353⟩,⟨⟨(R Z647 u69 69),Z4105,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1584,(R u121 Z2519 121),Z3614⟩,⟨Z799,Z1834,Z2753,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1795488 ok1795488)
