import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2455193 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 434227) (lf 2105561) (lf 141839281831940)) (node (lf 46732801155093) (lf 106115691405471) (lf 3178801) (lf 46732801155093)) (node (lf 10805829787) (lf 1744981) (lf 3252619) (lf 10805829787)) (node (lf 319523) (lf 141302345474257) (lf 138552693194836) (lf 319523))) (node (node (lf 7231862348606289805445) (lf 103366241058964) (lf 140754468831420) (lf 7231862348606289805445)) (node (lf 99516339626117) (lf 1613893) (lf 3375425) (lf 99516339626117)) (node (lf 53328528777233) (lf 15101272265) (lf 3539327) (lf 53328528777233)) (node (lf 129205167038635) (lf 129757943210148) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 139100906021045) (lf 3252619) (lf 112711552966797)) (node (lf 972865490711134356) (lf 1044953874766045380) (lf 3473749) (lf 972865490711134356)) (node (lf 106113677861009) (lf 53332555767837) (lf 123155772080156) (lf 106113677861009)) (node (lf 8707709976289488486564) (lf 15906726059) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 14027071633) (lf 1564735) (lf 3326223) (lf 14027071633)) (node (lf 121506572230805) (lf 15906480325) (lf 3506533) (lf 121506572230805)) (node (lf 55528357404677) (lf 139103053717661) (lf 105565599039546) (lf 55528357404677)) (node (lf 35737416622125) (lf 139104127393965) (lf 35737416622125) (lf 35737416622125)))) (node (node (node (lf 10872832132) (lf 483379) (lf 8389615675) (lf 10872832132)) (node (lf 86321931657363) (lf 35738356162593) (lf 3473717) (lf 86321931657363)) (node (lf 12819095707) (lf 12544200348022960848916) (lf 3375485) (lf 12819095707)) (node (lf 127555161342116) (lf 9445746397716005191840) (lf 125359358771296) (lf 127555161342116))) (node (node (lf 10268778629) (lf 1531963) (lf 25636585566) (lf 10268778629)) (node (lf 1677910035) (lf 55531042021381) (lf 3506497) (lf 1677910035)) (node (lf 53330676293657) (lf 6241869851) (lf 116558433779736) (lf 53330676293657)) (node (lf 1417261) (lf 196819561496614) (lf 1417261) (lf 1417261))) (node (node (lf 385055) (lf 106115557138605) (lf 3350935) (lf 385055)) (node (lf 1269787) (lf 181426532859980) (lf 3211615) (lf 1269787)) (node (lf 8265006124671624773776) (lf 51132995575837) (lf 109962706092076) (lf 8265006124671624773776)) (node (lf 1433647) (lf 7315742765) (lf 1433647) (lf 1433647))) (node (node (lf 10134659219) (lf 4362592303) (lf 3424537) (lf 10134659219)) (node (lf 8117288054694580748428) (lf 1712209) (lf 3424615) (lf 8117288054694580748428)) (node (lf 15369281699) (lf 6510338139) (lf 109964048269376) (lf 15369281699)) (node (lf 4362477613) (lf 202317388120144) (lf 4362477613) (lf 4362477613)))) (node (node (node (lf 4630814725) (lf 169328347856916) (lf 2072701) (lf 4630814725)) (node (lf 117108525670547) (lf 1441187619047604256) (lf 3408183) (lf 117108525670547)) (node (lf 18144022470681) (lf 120960776315076) (lf 3473789) (lf 18144022470681)) (node (lf 1400875) (lf 876643) (lf 1400875) (lf 1400875))) (node (node (lf 13490069641) (lf 104466222637210) (lf 210014908956734) (lf 13490069641)) (node (lf 1253401) (lf 125908377182341) (lf 3227975) (lf 1253401)) (node (lf 106113677910173) (lf 122060556427418) (lf 138548666662936) (lf 106113677910173)) (node (lf 11068532859376786292772) (lf 860233) (lf 11068532859376786292772) (lf 11068532859376786292772))) (node (node (lf 11678236816) (lf 139101174472877) (lf 3514795) (lf 11678236816)) (node (lf 102815008792731) (lf 15705260236) (lf 3408225) (lf 102815008792731)) (node (lf 11476967587) (lf 139103053766869) (lf 125355869110316) (lf 11476967587)) (node (lf 4228243495) (lf 8389501005) (lf 4228243495) (lf 4228243495))) (node (node (lf 29138736029715) (lf 4362592287) (lf 3391773) (lf 29138736029715)) (node (lf 2214846491) (lf 5436416017) (lf 3285391) (lf 2214846491)) (node (lf 15369347237) (lf 1843297) (lf 138551351017536) (lf 15369347237)) (node (lf 11879702701) (lf 1657384043480219696) (lf 11879702701) (lf 11879702701)))) (node (node (node (lf 11074117765) (lf 103915996881045) (lf 1711436586065690716) (lf 11074117765)) (node (lf 117108525703317) (lf 1153027620231151792) (lf 3391803) (lf 117108525703317)) (node (lf 53330676293663) (lf 15101272277) (lf 3383707) (lf 53330676293663)) (node (lf 10994520702001000833058) (lf 13134550210374361710628) (lf 10994520702001000833058) (lf 10994520702001000833058))) (node (node (lf 24740957888517) (lf 106115557187741) (lf 17248821441) (lf 24740957888517)) (node (lf 119307817394327) (lf 1026937276964839556) (lf 3342667) (lf 119307817394327)) (node (lf 106113677893785) (lf 68725718605909) (lf 105563585773596) (lf 106113677893785)) (node (lf 130303739125901) (lf 15638241481) (lf 130303739125901) (lf 130303739125901))) (node (node (lf 10805715085) (lf 139100905971869) (lf 3162383) (lf 10805715085)) (node (lf 981871590655615122) (lf 14027432133) (lf 3375461) (lf 981871590655615122)) (node (lf 29140078338083) (lf 139103322218701) (lf 1474612) (lf 29140078338083)) (node (lf 12819226795) (lf 139104127639781) (lf 12819226795) (lf 12819226795))) (node (node (lf 15944596496389) (lf 4228341791) (lf 3195179) (lf 15944596496389)) (node (lf 6375596059) (lf 114912656949392) (lf 3457393) (lf 6375596059)) (node (lf 99517413499013) (lf 1585320401457348640) (lf 138551887888456) (lf 99517413499013)) (node (lf 11879686289) (lf 811091) (lf 11879686289) (lf 11879686289))))) (node (node (node (node (lf 1204357) (lf 3959857203) (lf 17181769944) (lf 1204357)) (node (lf 29139004465157) (lf 105565935485086) (lf 3375413) (lf 29139004465157)) (node (lf 10805829783) (lf 1531274456545771588) (lf 3449251) (lf 10805829783)) (node (lf 385063) (lf 141302345375905) (lf 1835104) (lf 385063))) (node (node (lf 1122313) (lf 103366241058964) (lf 140754468700348) (lf 1122313)) (node (lf 117110136348821) (lf 55531042054213) (lf 3408193) (lf 117110136348821)) (node (lf 53330676293661) (lf 15101272217) (lf 85772107743256) (lf 53330676293661)) (node (lf 102816082649251) (lf 127558718357668) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 918820095555379332) (lf 103916399599773) (lf 3260675) (lf 918820095555379332)) (node (lf 972861642219094152) (lf 1044949476249731208) (lf 3490133) (lf 972861642219094152)) (node (lf 123708011454617) (lf 53332555702301) (lf 125354795368476) (lf 123708011454617)) (node (lf 8707709976289488486540) (lf 130857723322538) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 14027202705) (lf 4362592315) (lf 3211543) (lf 14027202705)) (node (lf 121506840682637) (lf 13758931085) (lf 3539301) (lf 121506840682637)) (node (lf 55528894275589) (lf 139103053652125) (lf 109963645616186) (lf 55528894275589)) (node (lf 3288719405) (lf 1067481769849749676) (lf 3288719405) (lf 3288719405)))) (node (node (node (lf 2483101701) (lf 3959840787) (lf 1007723) (lf 2483101701)) (node (lf 99516071190675) (lf 175926223028272) (lf 3506485) (lf 99516071190675)) (node (lf 12819095703) (lf 1531274456545656852) (lf 3391869) (lf 12819095703)) (node (lf 127554490237064) (lf 9445746397715736690848) (lf 138553498501216) (lf 127554490237064))) (node (node (lf 13490004101) (lf 11585104751532957909034) (lf 25636585534) (lf 13490004101)) (node (lf 2080579607) (lf 117111747322053) (lf 3522881) (lf 2080579607)) (node (lf 53330676293649) (lf 6376087635) (lf 1245208) (lf 53330676293649)) (node (lf 26941055131685) (lf 1908841) (lf 26941055131685) (lf 26941055131685))) (node (node (lf 148437157003280) (lf 106115557138589) (lf 3416479) (lf 148437157003280)) (node (lf 50031738724379) (lf 1794253) (lf 3318163) (lf 50031738724379)) (node (lf 2617548835) (lf 68725718556701) (lf 116559775957036) (lf 2617548835)) (node (lf 3288719403) (lf 68726792478765) (lf 3288719403) (lf 3288719403))) (node (node (lf 10403094675) (lf 4362592287) (lf 3490073) (lf 10403094675)) (node (lf 8117414157133615939732) (lf 5436448841) (lf 3457383) (lf 8117414157133615939732)) (node (lf 99517413499043) (lf 6510338079) (lf 116561118134336) (lf 99517413499043)) (node (lf 3288702993) (lf 202317388120112) (lf 3288702993) (lf 3288702993)))) (node (node (node (lf 78582687194285503361908741) (lf 1387137825643986964) (lf 1711436586065690716) (lf 78582687194285503361908741)) (node (lf 117110136283283) (lf 175926222913568) (lf 3424567) (lf 117110136283283)) (node (lf 35736342749213) (lf 120960776315028) (lf 3506557) (lf 35736342749213)) (node (lf 32438747504683) (lf 1876069) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 13490135177) (lf 103366643761306) (lf 17249050849) (lf 13490135177)) (node (lf 18143619768341) (lf 1026937276964864197) (lf 3342663) (lf 18143619768341)) (node (lf 106113677910169) (lf 1810525) (lf 94568469331996) (lf 106113677910169)) (node (lf 90673421184014633310388236) (lf 7047258185) (lf 90673421184014633310388236) (lf 90673421184014633310388236))) (node (node (lf 1140957193) (lf 139101174472861) (lf 3522821) (lf 1140957193)) (node (lf 102814874558611) (lf 5436448837) (lf 3473761) (lf 102814874558611)) (node (lf 11476983971) (lf 139103053766813) (lf 138550008840236) (lf 11476983971)) (node (lf 11879702695) (lf 8389500973) (lf 11879702695) (lf 11879702695))) (node (node (lf 46730922074131) (lf 4228341791) (lf 3490077) (lf 46730922074131)) (node (lf 2214846487) (lf 6510223377) (lf 3375473) (lf 2214846487)) (node (lf 12148056197) (lf 53332690051153) (lf 116561655005256) (lf 12148056197)) (node (lf 106114751783085) (lf 1007715) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 11074183301) (lf 12617949348) (lf 208915598770268) (lf 11074183301)) (node (lf 99516071190661) (lf 1153027620231151776) (lf 3440955) (lf 99516071190661)) (node (lf 18143888220177) (lf 123709622493337) (lf 3408255) (lf 18143888220177)) (node (lf 10994736874783114616866) (lf 13134568226422339960868) (lf 10994736874783114616866) (lf 10994736874783114616866))) (node (node (lf 42334217805837) (lf 139101174472891) (lf 141304157438144) (lf 42334217805837)) (node (lf 119307280507017) (lf 21878079559) (lf 3342673) (lf 119307280507017)) (node (lf 123705863938201) (lf 51133398294557) (lf 109961632350236) (lf 123705863938201)) (node (lf 130304812916909) (lf 1908937) (lf 130304812916909) (lf 130304812916909))) (node (node (lf 10805715081) (lf 139100905906333) (lf 3211535) (lf 10805715081)) (node (lf 1286173) (lf 14832771277) (lf 3391845) (lf 1286173)) (node (lf 55528894275619) (lf 139103322218653) (lf 123157382692916) (lf 55528894275619)) (node (lf 12819226791) (lf 139104127639725) (lf 12819226791) (lf 12819226791))) (node (node (lf 29139004497941) (lf 516143) (lf 3309867) (lf 29139004497941)) (node (lf 6375596055) (lf 123159329734800) (lf 3482023) (lf 6375596055)) (node (lf 125905692565637) (lf 1585320401457250336) (lf 1736788) (lf 125905692565637)) (node (lf 106114751766673) (lf 679987) (lf 106114751766673) (lf 106114751766673))))) (node (node (node (node (lf 1335429) (lf 3557187619) (lf 1024123) (lf 1335429)) (node (lf 46732801187861) (lf 105015844126878) (lf 3391797) (lf 46732801187861)) (node (lf 12819112095) (lf 1531274456545771540) (lf 3187075) (lf 12819112095)) (node (lf 11678310562) (lf 9445746397716005191888) (lf 1867876) (lf 11678310562))) (node (node (lf 40133852209157) (lf 170428463464486) (lf 139104060407996) (lf 40133852209157)) (node (lf 117110136283269) (lf 55530236715013) (lf 3440961) (lf 117110136283269)) (node (lf 35736342700049) (lf 14564270233) (lf 94568200896536) (lf 35736342700049)) (node (lf 129205167022243) (lf 6644359207) (lf 129205167022243) (lf 129205167022243))) (node (node (lf 918828891648401540) (lf 139100906021037) (lf 3293443) (lf 918828891648401540)) (node (lf 972865490711134344) (lf 1044953874296242312) (lf 3539285) (lf 972865490711134344)) (node (lf 123708011454609) (lf 68725987057693) (lf 138548935098396) (lf 123708011454609)) (node (lf 8707709974640019669132) (lf 1941613) (lf 8707709974640019669132) (lf 8707709974640019669132))) (node (node (lf 1543675923) (lf 35738356244511) (lf 3277079) (lf 1543675923)) (node (lf 121508719763613) (lf 15906611405) (lf 3359079) (lf 121508719763613)) (node (lf 11611185315) (lf 8265136760400524181660) (lf 1523770) (lf 11611185315)) (node (lf 4362477615) (lf 1958062) (lf 4362477615) (lf 4362477615)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 1007707) (lf 4630585349)) (node (lf 117108257235091) (lf 175926223028256) (lf 3522869) (lf 117108257235091)) (node (lf 14966841503) (lf 119311307415701) (lf 3416479) (lf 14966841503)) (node (lf 127555161342088) (lf 9445746396616225063072) (lf 138553766936676) (lf 127555161342088))) (node (node (lf 10268844169) (lf 11585104751532957909018) (lf 210014908956734) (lf 10268844169)) (node (lf 1252017190694215698) (lf 125907840344261) (lf 3547567) (lf 1252017190694215698)) (node (lf 87046200935750735069642768) (lf 6376087579) (lf 123155503644696) (lf 87046200935750735069642768)) (node (lf 59926672416811) (lf 860261) (lf 59926672416811) (lf 59926672416811))) (node (node (lf 1302673) (lf 139101174472885) (lf 3449251) (lf 1302673)) (node (lf 10404368998033204142098) (lf 1925325) (lf 3342687) (lf 10404368998033204142098)) (node (lf 2885984291) (lf 105181121531399715726917660) (lf 1409068) (lf 2885984291)) (node (lf 3288719399) (lf 8389501029) (lf 3288719399) (lf 3288719399))) (node (node (lf 10403111059) (lf 532543) (lf 3195163) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 6510223437) (lf 3359083) (lf 8117414157133615939724)) (node (lf 12148121765) (lf 1576312652513886238) (lf 1572928) (lf 12148121765)) (node (lf 4362477585) (lf 202317387923504) (lf 4362477585) (lf 4362477585)))) (node (node (node (lf 10000343173) (lf 1387137825643986964) (lf 208915598884972) (lf 10000343173)) (node (lf 86321931657349) (lf 141300197728417) (lf 3522871) (lf 86321931657349)) (node (lf 35736342749209) (lf 118761551593620) (lf 3539325) (lf 35736342749209)) (node (lf 32438613270563) (lf 13134568226422340206660) (lf 32438613270563) (lf 32438613270563))) (node (node (lf 900803498022609028) (lf 106115557187765) (lf 17249050817) (lf 900803498022609028)) (node (lf 1261025489527685140) (lf 954875284611965060) (lf 3195211) (lf 1261025489527685140)) (node (lf 123708011454623) (lf 53332555817045) (lf 98966515908636) (lf 123708011454623)) (node (lf 11068532859376786243596) (lf 15638241481) (lf 11068532859376786243596) (lf 11068532859376786243596))) (node (node (lf 3288604689) (lf 103915996946589) (lf 3547567) (lf 3288604689)) (node (lf 120409073885339) (lf 6241755205) (lf 3490145) (lf 120409073885339)) (node (lf 93469629776035) (lf 139103322218709) (lf 109963242962996) (lf 93469629776035)) (node (lf 12819243183) (lf 7315497005) (lf 12819243183) (lf 12819243183))) (node (node (lf 29139004465171) (lf 516155) (lf 3522847) (lf 29139004465171)) (node (lf 4228128799) (lf 12396644407632368042000) (lf 3408241) (lf 4228128799)) (node (lf 15369412773) (lf 53332689952801) (lf 1638472) (lf 15369412773)) (node (lf 12953460911) (lf 1007699) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 13221666949) (lf 12617949332) (lf 141304224522429) (lf 13221666949)) (node (lf 117108257235077) (lf 1153027620231053472) (lf 3522875) (lf 117108257235077)) (node (lf 35736342732825) (lf 14564368585) (lf 3441023) (lf 35736342732825)) (node (lf 102816082665643) (lf 128108474179749) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 103916399665325) (lf 3195139) (lf 95118293082253)) (node (lf 88520954912905) (lf 1646665) (lf 3391829) (lf 88520954912905)) (node (lf 106113677893777) (lf 53332555767885) (lf 116558702215196) (lf 106113677893777)) (node (lf 130303739076749) (lf 7315742763) (lf 130303739076749) (lf 130303739076749))) (node (node (lf 11879456905) (lf 9298023808194401632412) (lf 3244303) (lf 11879456905)) (node (lf 10478164982626875818004) (lf 15906513101) (lf 3424613) (lf 10478164982626875818004)) (node (lf 29140078338053) (lf 139103053717709) (lf 125356405981236) (lf 29140078338053)) (node (lf 16040583343) (lf 139104127590605) (lf 16040583343) (lf 16040583343))) (node (node (lf 46731190542357) (lf 516127) (lf 3391789) (lf 46731190542357)) (node (lf 6375858207) (lf 6107603027) (lf 3359091) (lf 6375858207)) (node (lf 1368103) (lf 1585320401323032608) (lf 123159530176596) (lf 1368103)) (node (lf 12953460881) (lf 1666398938913718322) (lf 12953460881) (lf 12953460881))))) (node (node (node (node (lf 1335443) (lf 3557187603) (lf 8389615723) (lf 1335443)) (node (lf 46732801122309) (lf 1581121) (lf 3424565) (lf 46732801122309)) (node (lf 10671579287) (lf 1531270608053633044) (lf 3219847) (lf 10671579287)) (node (lf 96768164659336) (lf 8302034753247350751392) (lf 2064508) (lf 96768164659336))) (node (node (lf 40133852274697) (lf 170428463464470) (lf 1153060608667254972) (lf 40133852274697)) (node (lf 1237015) (lf 55531042086981) (lf 3473729) (lf 1237015)) (node (lf 53328528744465) (lf 1794139) (lf 109961363914776) (lf 53328528744465)) (node (lf 1053937981860438178) (lf 196819561496646) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 253969) (lf 139100906021021) (lf 3326211) (lf 253969)) (node (lf 972865490711117960) (lf 1044953874766045320) (lf 3244381) (lf 972865490711117960)) (node (lf 8264866511433774596240) (lf 68725718556749) (lf 98967589650476) (lf 8264866511433774596240)) (node (lf 8707709976289488437388) (lf 8389501035) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 1812127763) (lf 4362592315) (lf 3408153) (lf 1812127763)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 3408231) (lf 6936696433977169445004)) (node (lf 12148056227) (lf 1826911) (lf 123157785346106) (lf 12148056227)) (node (lf 35737416605713) (lf 7315529777) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 2483200005) (lf 169328347856932) (lf 1007675) (lf 2483200005)) (node (lf 99516339626131) (lf 1441187619047604256) (lf 3359031) (lf 99516339626131)) (node (lf 1318945) (lf 121510330671253) (lf 3441021) (lf 1318945)) (node (lf 127555161325704) (lf 827491) (lf 127555161325704) (lf 127555161325704))) (node (node (lf 110511187435657) (lf 104466222637226) (lf 25636356158) (lf 110511187435657)) (node (lf 10604437650) (lf 125908377215173) (lf 3211591) (lf 10604437650)) (node (lf 88521357631641) (lf 14832853147) (lf 125354526933016) (lf 88521357631641)) (node (lf 24741897609229) (lf 7047258185) (lf 24741897609229) (lf 24741897609229))) (node (node (lf 1433745) (lf 106115557073053) (lf 3482023) (lf 1433745)) (node (lf 10404369013426501148690) (lf 1925339) (lf 3375457) (lf 10404369013426501148690)) (node (lf 11208532131) (lf 139103322218715) (lf 123156845821996) (lf 11208532131)) (node (lf 4228259887) (lf 7315693613) (lf 4228259887) (lf 4228259887))) (node (node (lf 1220629) (lf 4362592303) (lf 3326235) (lf 1220629)) (node (lf 8117414157133615890572) (lf 6510223433) (lf 3457387) (lf 8117414157133615890572)) (node (lf 11611185285) (lf 14967062686) (lf 125357211287616) (lf 11611185285)) (node (lf 11215908654132681342992) (lf 202317119488048) (lf 11215908654132681342992) (lf 11215908654132681342992)))) (node (node (node (lf 13221568645) (lf 169328347742228) (lf 208915598884956) (lf 13221568645)) (node (lf 99516339658901) (lf 869299194305052832) (lf 3359035) (lf 99516339658901)) (node (lf 53328528793625) (lf 990910679573102740) (lf 3359103) (lf 53328528793625)) (node (lf 58827831877675) (lf 13134568226422340206628) (lf 58827831877675) (lf 58827831877675))) (node (node (lf 1155085) (lf 106115557187757) (lf 141304224555201) (lf 1155085)) (node (lf 1261025489527668744) (lf 1026932878649892996) (lf 3244363) (lf 1261025489527668744)) (node (lf 88521223381137) (lf 68725987057755) (lf 102265050841116) (lf 88521223381137)) (node (lf 130303739125925) (lf 1908965) (lf 130303739125925) (lf 130303739125925))) (node (node (lf 5436219409) (lf 139100905971885) (lf 3383707) (lf 5436219409)) (node (lf 120409073868947) (lf 7315628109) (lf 3514795) (lf 120409073868947)) (node (lf 1351717) (lf 123709890928797) (lf 116560312827956) (lf 1351717)) (node (lf 11745452199) (lf 68726792429613) (lf 11745452199) (lf 11745452199))) (node (node (lf 46732801122323) (lf 4228341807) (lf 3178785) (lf 46732801122323)) (node (lf 2080595991) (lf 123709085524113) (lf 3441009) (lf 2080595991)) (node (lf 15369281669) (lf 1585320401457348688) (lf 125357748158536) (lf 15369281669)) (node (lf 12953460909) (lf 1007667) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 13221798021) (lf 12148048020) (lf 140754468831452) (lf 13221798021)) (node (lf 117110136316053) (lf 1153027620096835744) (lf 3350935) (lf 117110136316053)) (node (lf 53328528777241) (lf 14564368537) (lf 3473791) (lf 53328528777241)) (node (lf 102815948431523) (lf 129757943210180) (lf 102815948431523) (lf 102815948431523))) (node (node (lf 95118293049477) (lf 103916399665309) (lf 3227907) (lf 95118293049477)) (node (lf 720660063086346376) (lf 128106595131529) (lf 3424597) (lf 720660063086346376)) (node (lf 123708011454621) (lf 68725987057749) (lf 1277980) (lf 123708011454621)) (node (lf 6936768500368374268044) (lf 13355992207901063921706) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 14026940553) (lf 9298023808193998979228) (lf 3260687) (lf 14026940553)) (node (lf 10478164982626875768844) (lf 14832738501) (lf 3457381) (lf 10478164982626875768844)) (node (lf 55528894341157) (lf 121510330736797) (lf 138550545711156) (lf 55528894341157)) (node (lf 1450033) (lf 139104127590573) (lf 1450033) (lf 1450033))) (node (node (lf 29138736029701) (lf 106115691405487) (lf 3457325) (lf 29138736029701)) (node (lf 86441664369572614550798358) (lf 5704933395) (lf 3391859) (lf 86441664369572614550798358)) (node (lf 3154436131) (lf 123710025212065) (lf 125358553464916) (lf 3154436131)) (node (lf 864788446912544912) (lf 2105577) (lf 864788446912544912) (lf 864788446912544912))))))
set_option maxRecDepth 524288 in
private def p2455193 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a66182853a824f0bcc09386108b5f0cfc2d7426581e603ec1bc40f184ca03c4146420b84160bfc1fe40f181e208b2139c209015609ca34bc34707a2104a34ac027016d09ce13982268d27170c1c4869186ce10b213dc27d04f6116a347c4cb096d0486090837c8d1b048c146468b811e0c16050800885ab0c1416a83068d1309842154687822a0994146468587be1092341c0810b6519ee207836b0cf509de20782770855098e131828d0d03128433fc5c30cfb099c286467b84f210b233cc50d0cb7171c1f546458bd6083a320c2670c9d189e2d982670bd60a322d2c26f04e2012a1ccc4e307311466094811d0a81145e2fc83ea8a1b103c215450785460e6219ac335067a0b22280c40f04ce145a27fc36906d6174227dc251084511ee17f830487370f3c1cd419b85da1742000c00108f6066a231c0cd08c602b227cc3a3074213c617082b4820f169405b406d820e01b405744ef8b12056c22044ed83ca0f1c2e8429783ee0a5a275c0d30461132e1028207087d127e24f8230865f0cbc11944b18402089a256c2010449127e06b800888df127c237400189960002221c4f10885126628084b088e7141c239443d8a0e10f207fc4ad01fd004e256801287fb14341fe44758a1a1262222c4fb0889117627d84f888a713ec27543bf8a320efa1fec4ff07f90efe27683be888b13bc1df40ff88ea03fa025c45d0095004e2298012800311140004443888600022ebc04d0c8105261ed864480c301840a445b98412189a0ebc0330bad03860eb85b881b3038406c445f88ca117c025443d887a000230fc22d093b12b424e44978a32125a0fcc1f90c3d118628c84608b6f067c11745058cb6084223bc4170b6e085a22cc04b08b2141423b4677809e0134142445f89e2117a33ac16f031d19ce2028416838b00fc0b781c48ce30b7c16d82c08bf707f42fd463787a6106a015c02b0c6d19be0bb83a08cdb05940cf81be8cd7101421640bd83ee0a6200ac05b002a02f401a4669842216f62de83048ccf102425cc345082d0b2625c82c889af02dc235c4d708d51996040821089af135c24582108cc7137c1cb4661864a0eec01982c48cbf0fd4182465d815602a422046438546190a261c3050986135c28984168cb70fec1824659876e0e8a240c1fb03e601420f7c1ef0902012a303c4df0729140e08f837c89bf181c26f448f879a1052234c50308d1116e22d804a88af123c22b84a10519195e1c783a68cab098414e464987c219222cac2570b29194e252858e8b9b17341be465185de0df225bc4b70591193e08e828c87370a8c1d9839a8c9b04a4146442784a210d4213464b81020c1a324c041038d191e26b846a8b4b16942344645848a06840e242b1856205dc0c583a107460b8400b82b48c2b102413a86150829190e1c783948c83013c0fd8285053918fe1fb85168b5308042d4463d8102085a06cc06b065e036231dc235043518e61db863782ee062a158c17705620e8a31ac26d05150fc60f682f307e118ce20284148c63020410883fb060d18be1c783a88c5b103c115462b87ee10b2314c50f097f140c25f414982060522313c275044d18961fb8416896b0bf419c830888e712d4164445188a211ca311c19f0465188604c8361062517fe13f85fe8203040411882330c170414305461f83e2014230ec247084518361dd860c8c37023c10e461986c2185e12984228c2b10b4309c5c30a11053e0c6814f031d184619f837c8c1f16f4183460d864a100a305c1d900a117a61ef83a08bcb05ac2f444718a1a11c22e5c2e105be107a242c3230bc9112e10b84850896172a304c40507ae10521c1c34b0812105a0a4c38302910926124821a8c0f13ec2884605855e0e8a301c2010425113e22784de8c03084c2d1c5a3073117fe1408050889f085422784888bfb0c942f0447f89f611fa2fdc1f500a117e627a84db8a1a136a2fbc167043517d626d844b09ea0fc22f9c24d043517c616382c505b20ae2231c46308db141c236447d8a1a11f22f7c24d0439022e045821c8bdb0f7c21045eb8b2e128a23cc50708f117a612b821a8bcf0c842f2c4330805178e1db85e1886a100a26ec50309b9177e12685dd82ea086a2edc1750445176612684228baf0ee40ba818a8a2f145c14545d5876e100a147c4e9051d174e21485c3099d174602582c908b6141c25a45cf86ae0c4a2d4c26d0b520a2a2e6c4a909ab135c26a45cb89460a4a2e4c50b09e9171e2e184f28b7f024c10e4517885613a62df8516892b140c274445588aa12522e2c3b70741170e28c85168b831474249c503092516fe28c84a0891b115424645bd8b6a122a2ddc08d062513f61a5841688c313f41fe422181460882224c04b089211822dcc153030910661018419042216de226850e8b6b114426145b3840608422d7c1290b5d16c62d6828c8b5f0a3420b85ad8946142e286850a8b5705d410f44e58a3213922d4c2250942169e28c848e8b4b140c25244418002012c21e850708b510fe0008441087d168e24485a189f6137a2cfc203041d1676100820e8b37080410844ab88aa12aa25ec50d0979166600082c9087e140425b4487894a0804107844d889a121a223c0010892111a2cbc50d0909120622c8505090116560b6821a8b27060c1d4434385da0d0c1be4591855e0c422c7c1e90515) (ReplayFast.packedGroup 6 0xada2fac553049e15122f6c2510bd917a60148033056d174e0a0813300a1172e0b885e884d309a42e5414d848a1082017c02f0ba5046608c814c8ba704dc06345cb83ca0a2a00ec311003a0c4a2e2c3110626172c35145ad8b420e522aac05f00c6063228bc2670519062e0c5864288df10d41ffc23b08410486179812087cb01ec2cd43c38bba16541f1429782720a5a1cbc50b0ce50b8617783b1067e174a16ec1e907a617220a5c14b088108c61e9841481af035c11842b9878a06ca041c083042d0a3e147850c8137026c111424385460f3418186290825041e08383ee83bb090410e41a5841218920d1c0a308dd055626d864282a70804136822482a3090410d41318c6a16b431940d18b0e03442b68435026103462c3828702a203440b4839702aa0f741ec828305a204341a9833082a300f41238231045e03540a88153034a068c16882e507fe1c0a068c03d050e091c1f28517000a07742128423078a0ffc200824306220b841f181a5046603442aa4243878a0a1c15c82430b090ae615c82c10be2017c16e41dd83ba00f414382470a2e0d8c1a982d1034a08cc1e180d1078a1556141815502ae155414386e5075a137427b86f907d50f9621986d283bb07741f24555850e1bd4322855c84870eb42aa81e90dee152432184dd09ee090c2a74555875a0fac27a84db0aaa08e42a586430a9115562ab86430aa916de1d982ef0be916460f48239879e08e2271c4f109c612340af859c8a2f08fc2fb423989e20eb428b413184721ab42ff8130872f05a42e2424385de0fa20fcc5170dc9067e2f5859a807b090c0cf803d03f20344119403d848600f42db41f983f219b20dec1c3037e0f140ab8396807b067c2c88243008200f416885ff04660424141815503ba06f41e1470b87b60b42373c07b023a112a322c2010c8a18d2172c42105ca108a312c2750449188e2cb850b0c4a0842041c0830995164612180d50c4511ee18e859080e701cc23d46d386b6108a076c0d501d9116625e850b0dcd04b622c812c8663035419846c583da1b4a158c0050d8900ae01582b08c870ebc3214101809a0402377c2ff088e12cc15d83a68c7301a4062418f805218e40c2c18f03a6061235bc5f1013605cc10f409d863e000c04e80290d6e040c05746a1876a181224fc1a10465018601980c7058e0184061445787b610821f3c457095909fe026802d015e03120cdc3e70335069e16c82f881af09fc1198151034d001e06b800700060b3c24f86ef04650ee6350842e80570ee40154709879e078c1f5470787b2108224ac4950a3a143227dc4fb0a9517e61e784f1031717e41f4405d80ba00d40c544f182be0f3c37240bd84a202f2098c299053607d4098430d876e17540ba85ab0c260e8c1d0830d09e1184e00e83a28a0f184c286444f875e0e3c28342df879e057c22786e4856f0c5418982df056d1c16047821e8e07062402e81fe8d3f0f3434f86ec8df70f4c31942c385d2008c16142dd85ba0bea30dc3ad0e01028630d80a10bee0022050c0a10df51c061e685c88dff08fc10e46fd8012023c2a146fb82e6088a15cc2e105711be62b681e90a991bde2b581e90a951bd62b781e90aa1137e1e684df0dd91bce2b584350b011bc613a850c8ddf07640d346ed879a1b92375c27b08b60dac21646e5871e0eb41cb4289829e0612115c2550445072e1dd86e483370efc0cd414d82560a24115814d0396110202ec18900ba062a374c08500f614a225cc40509711a461fa8691066105560ec81db02a91b9e32f84128cc7198c3044103818e040c0614379839e0df41bc805701fa012a183c2a3060d1b96019818e80eb056c0b184cb087a01d41084131827a04c402842e781d6039c1738044849305b412446d983be0632203c48d0db10f2e20383cb08291b8e1e686328dc30cfc2de44df89be18ca276c5090c650f460f683d109d91b7610886dd082d196e28d84db0729181e19c85d0896f028c2e7441b8cb610aa1fcc41b07f2181a19bc40504da10aa060c1390132030216bc417082a0b5c19b84b68dbf12842e184050855174e20285d308251b76037833306251b6e10b820f00fe132a36cc45b009610f42658071042116f604085bd0a2a143c24684bf0a0916f60408625082e19941fa85bc8daf081c21e46d584de09c42e846d1878e1b42369c1e509da1744368c40708291b3e00b801f03151b3617783b107d11b2e28486c98b8610aa32bc3ad0cad18be1d6862e8d8f18cc13685b08d8b0e8c1d083dd05691ace359864c8d8710ac1f983a68d8303140638069015d0dee177837a8d7f0a4408383ec8d73102c35c46bd84de079414846bb885610bc20584fe8d7310342e846b7813a0c5400b80c28d6b1034214419b85e6066a235c46b01691ace2f582108d630f3c1f546af86a2108a356c13d03fa0a7a355c5930cb91aa61aa8433084509ae1ec83dd05a1084e13581190519041e22e84a6801701fc22582930016041a006c07f001a02dc2338597097a084c008864a8c1f058c109400d8016003430746a7840209b411346a582da08f410d46318b2e12f4318460f8c1e084a351c01d056d14de12585368d43171c1f445c98c6617241f5469f8b42144420a469d882a174e2e483e888df092c10e42c9845608b41de80cd08de0b221bbc5d306ed1a6e299861b0011)) (q (ReplayFast.packedGroup 6 0xa32050c26d00460a1c180800d0ab6008429680a101d901ae12b825501da162a011c287060200342ac80bb02ae086c0358287004214ac0118586820f151438282230bee02fe182854481770a1c180801b0b0e01ae136806a81730e5c268406b850e008429584050b5d006e05c8123003602ec13680bf03d2047414684a10b8601ac120810680d7047414684a308fa12842e1806b020f19f42b3406b83ba086c0b3817500d6162411983cf032206c205fc5950a9d02ee00d8123020e1502059c0b3015a089a00dc1230172006c011c2410175006e05c8123003609b401180bb8aca014e094826280470774037812903d20a4425184a5094e11f4234845d016e008c05d814b00a60ccc0958425078a0fc40d983ab032208cc084828303b61b4a05dc12900de129423480b5015612a426a80bf0942170c0a48333084a0f1405d401b84da02e409181370682006a0a5c1ed05e6173414841378296159409b8641003708742fb821b0b2a006c34d4137826e05220a5c6a50a99052625084a30b8612f432f842a826f01bc10e412b845e10940c882b8824700342ac41198d16148a083c259043a09642fb868a807f07441d4400d8ada00fc00680210a52040e2be858101e309b4077c6df0c9903b62a0851901d70d2c260403f84da00fa072c5970c46084419c868e81ab1014040863d08961134092850f0ce61a5c3688606807f0034010803f01ca008401f80810b16025e202859b012b1b24241403f8a5a14c4202833f0ce6142428a85a70b8612ac246842d06d6166c007859c801b15ec01080ef0a5a003404a824504b6159c133803e812b153c04a8565048e09b401f40958d06099c2268652801b09b401080ef0a5a00fc00685670d06120c2e1850c807f150428c870c801b036c04a854f014e003406d80810822165c25e85050cca18f41fd8205040e055c32582d5007e0044193843f098e0d3204ac1e90b1e128c2cb863f0cc9003625184910a36150405386a7015202ac006810f012a0d4c06a80ed012e1092006c20101021af414881ed012a0d4c06a869101d61a1416a800d09de13142468602812b00f404a403f807a0b4424f8149007e0022076c35301d903be13680b901cb020410086b2817f0cf4176837c817703ac21781e506e61afa05cc0210a5502b61fb842a814f0d8c3224097837208ca045c2070115025624f82d100120f6c0d081c480cb025c115400f801e12c403280948137168c2ce409585160a342568055039a052a033c00500cd021e13686c880c7044c031408389ca170c3614061881e19f4280852103da0794255848d093a0a3410880f100c101d60be86d8804300842c14067876e063a030c08502590086010856c805f027c18f821d00ea0c4c30680330776018407280c680430084033826d0b0e13a4017831f087614fc2018099013a0edc15b4077880a080424185090db9019e0108067063e00bc2ac809f00eb087c0ba862480cf0084017826d00ce048c1f3826d0d1a12842e184a708ba128c2cb857503060bbc1d8842f07de0dac37c81ed09d6018c2c24067863e188429f402f863e00cc1dd8661058e0aac017406388b6012c03a8082804315ec2b680210b0e0cfc339826d080a1b2a023c56b048e096c2b286f70a010086010857a805f0bec027806305121552010c56d004209b401781230e1a156412082570aca15340f4828e808307a41e7841a805f0084058802f0ab2096429f402f808e1594123853e80430124136802102461c342ac402180421564058853f00ce010401983bb0cc20b1c16c802f05f5010603b80410aea040c2c24041882215340688041012a002203bc26d09d6026a010c55901620084033c565008f103c136820100ce120c25084cf0b66167c28b82130516021c03b812b0232126c23a84930a361a9c023815281130ecc1ca402184da0c9429f80a70962169c01080890a99008601e8041004218a400480b9017605bc0bd80ee814f0c9413680a70042026e2a685750b1e1be417783b1020d008601e80410c5200240bd802080cf103c100826d0b4e125c2e186a7045a19ec2168067065a118a044c4830942166c10980770111022e03b870e808f011c056817f08bd01262fb808b0012059c04d402182de00a401f8021017e03ba023c447088610f423280ad0092011c13286eb08160cd205fc0bf056607c43244089890612842cd859d0516021c0ac81e703c21102017c137005e022413f410382be0f3c0f485b70735025601480950187040c05780c289d70edc2e5420f8996056410744e982460d1426043f38d1a13a4286419d82ae1b92075c6b90855039e10085a708c2054c0c186b881a7103c0d285c108590106123808901a613ac11981a1033a0fcc07380eb00820d4c168449f81a6127c168417b848e1a141a98363007e05ec0a482d08dff025c37f470f85fe19a2386c0850cdf067c14645b1881e15922d6c0850b3513062d8867287e7041414143df89820fcc2d6439f87be0532077c03f01dd0ad633782b5073d1c0e11e85528bd70d1431141738bd6145a097c50509a102fe05f812e82cf059c0b98008825f04bc02840bf805a04dc05f46d383aa0632351c6270ac914162cb84bd0a0919b618f857a8c8b0f8421240838106083a2f5c5eb0b3d18a60448095001103be077802106c60aca312c21f02e6) (ReplayFast.packedGroup 6 0x1dc00a403d823a01ec3134015817602440178287007a15942ac8319076e02c4015817502fa087c052809301460e841d1821b061e002412e81bb029e005401a805f070e0d9c04b403d80c209b4202842b0a4212ac31a828d03d204742a3803d0a6901861db817507420f1403040f784da121c32640f3823a01ec337401d803a0c4a048c0910b0d03b60528008812301942c2403d807a0c641ab85cf003b0074048800881cf0f5c3314095801615fc00580650b01020e31a84a10b4e1a9c253845d0b860ec4041842b085e0fbc1d283f501f60bac17880e6805f00bc143852b009202ec04a83b7004212142ac858700ef101413686c900ed03ae1aa847a812b025429580bb050e008402480110b0d0396207826d0b3a05cc241810f0d250256017852b01760394007c40504da025421585210956123422a800f0519039614380490aba0084032855f002310cc1aa80110b8902ee005857a8143002c2ab404986460082017c52b00920a1c0174049801614ac143826d0042012405d857f075a01942c0824104ae15942a586f7014103560a881dd0126059a069c5c30b4e03e407b862b044d01e612382450a65004e03c801280cf05dc0334013854a004a065c3ad03f102a613383f2814f0ec40c5409b864a048a04bc27501a501ae1d685f880bb096c0534025849a17da00dc42b071e196a005c05d00160edc00d806b090a009404085cb04da166c22686530a990096219837106020094136856501aa0e7c29185250dd2052204ac26d012d01ae136805d0b0e101421585210956123422a828d0b36003e2ce800f09610176005801b00ba01ac04a408788660044186406b88660af4186855880bb021c035402b876e05d4015805c810f161c202826d0856148428d84ab0a160392035c00b00360c041438559017614aa005c00b0b0900e60af854c8017002c01c809b003602a4219806b010e1592035c01b01aa14fc136806a815310cc1b880cb0c1a09b4012806b026d026e0058039075e0a8c054863109461244273838f0c6a18bc04d86a703da06040b186aa815302a400d40cb88660dc4012826d0aca01ac07540a988660dc4012826d0aca01ac06a853e8073002c00d8039012b00442ba40398ab2032c2ca854c80230eec2f3400b8072006c0058565081e099c008855d0152025434140a986e20092008c01100ca157c043c6830cfe120a008c01b06e20194012855e801700e400d8229010e16342ae80a900160204202842b0a42146c255850b0c460a2c008828c80170dc400540a9880a006c1b8826d0856148428d84ab08aa142c145828d09fa07b40f2812d01e61a9a043c0650b0d01ae0428063098a148421583f707ea102c2068211089a1294145828d03da079408985d1054e0d24184406389561234145828d03da07940314065879a01862028633010e142201cc06500d61594054858d04ce00e4143850100c21bd2054c565081e19f41d685210a36147c255850b08ba1904054848f0aa615140b68255020d01ae14386a500d616342a886f507a604c2035c6a50b0e0a1c37c861a80cb006c0768565081e006c180867d0a36142c035806502960c84091406b8b1a14bc37d838300d5019633e851b0a16103c0a581530af20e0c03241538cfa146c26d8643079a161a0a5c48f0a6103b618086a501da0c8409185310a5e042429240ed8d4a052c37f80ed0af215dc2a4810983d2186a076c0ed0a8a150c084853281db0ec4076858d05ba1542076c0cb0aa6101427e83cd01d9032e1d880ca829714c4293852f021214920a4c19f0b1d04de2b280d50a750496385854881d7148c06ac35b0c3902fe2a2808f017d01862a18255043608740bc816b0df9004634b833903ca045406a400b880a099c1378271001607b42d2801100c203561e881ed08b611e40f486c508e6142428a8391077e12340cc82050cc900460408339002211da005c00b00c30d1c2de400b8102035409282930946002c03040d584e209bc06a84050b4a112425d80110daa0f1c36885c90a220ec422e82f507d900460408339082e1454287848d097e199425a801109950396202869704da18d4134828d082e1b440f681150c0d003e079800e80c3142c36880e48073047407540258406099c0304013807205840128013073104ae0c286ce82470eec01986b681770c8c0ba83b70176072c1d0803303ae074c2ee82c703760bdc0ff40bb82ea0edc05d8613043d042630483d701db143c26e8642819702a41e7815509e902ee0ba83b709f102ce01680c6815307a435840a1879e19e2032c5770a761824032854880d7150c2a8806582da0192011c2410e05006e01180a1050e0c04006855b0152162c1208567081e008429682590a32150400d826d00d6153c05d84a10946169c24b85c308e210b403e840f041209cc116862d01960db40cb81af0992037c1a484728153008c1438301001a156c05080210a5a09b4076823f0ace036c20282090166128425185a7092e142c2dc8273045a105c20a80a906520d1c16440b380460a1c180800d0ab60284010852d04da03b411f856704121014035854f05160a3434381e103ce112426681090922146c33580b306da0cac19c84c28213101423a850b0c5a06b420a406b847a01ac13385668143008c1438301001a156c050858b0036055c10d40bb8a32))) (q (q (ReplayFast.packedGroup 6 0x15320d7c3e10a9906b60e0854c82df05bc2a6416582ca15320d2c24f0a990686127829682230394089811105b60be20cfc4950c5d024e005856d086a005e0498016818b06fc2a64069818a01a406341998d0a1532029c0530439064e1308275053208dc2b24191801615b20a0c3bb064a198401982ad058e04540a0827f0c7202c20a1c2c7028604520c7c31d0776198401982ab058e04540a0827f011a02c20b8c1710a99062e10482750c5906261e283d301c303842a64187867e104a0c2c2370a990426202850f09ee147420983e908520ccc084414d878a0f3c0a6854c80971264025418385360a7c33b810b03aa01420bfc3cd08120a1c1d68175091e142428885c308ba10ac13b827900ad05f61e283cf084205ee128854c82f30e3c15186ee82eb09d40ac417386d21ad20b6c2fd06760c0a007c31d001d05ae2bd856d086a18620a3c45d0d99024e0a38092822f0dcc1f440d3822e09f40694101868a140a07fc2350201034e05580d306d603fa02bc3eb00ae0fa20b0c3eb07d2073c02bc05703dd04a6068812881cf039c2e24061875e01820aec10301a20a720acc507005505561e485d082a700a433a415184060b7a075c0f701d6031a0a7c3250ae9052e01983250189033e23680ce829308d42ee4053829208d402941498a6e15820a3c1f50ba505160cb81930ba104b6072840281c307dc1db8171038203840c4408981ba04b202cc237011207dc05e85ff00b2016c0df80e1030d050e16382d9058904261b382e9021104fe078841e82770fa42e3850c81770eec05d840282030a6414d81010bf504de14c829b01f617ea09ac1c703820164305413381f6040c028413188121062097c00b0ad504b611b80890532040c2ff40f981f203c4168400d886a0032038c08505de0d040978070825706942b240f383c60fba052c42301f203cc052836e8253039c211412586e210ea091c371028d04761b88364822b0dc417d41138716160a088c3890b0504261c28582820f0e342c14103828a160a07dc1350b0503e61a7858281ef050c2c140f386fe160a078c3590b0503be09d858281db0d6c2c140eb8636160a073c3550b050396191858281bb10e42c140d98632160a06bc13f0b050356219858281a310dc2c140bb8642160a010c3bb090a008205ac15f09bd028611b80a08167113428786e28163050405940ad813e0872054c24d086a108417283c2814b043414d40778b7e00240b38076802f08ec00b40a18112005c0998480812f09042114015880a005204ac33f07660a8c1e683f905460cfc12183df060501fe03f860e812708ec00b829b03fa17fa048c25108ad00862fe802081130a7c14d81fb0bfd021e11d8041886a108a00ac0150081020e05581110169007e10f8315003e0e7415f82b680f307740a8828101b202b406b4077814a088a038c3410a0501961e6808880c70d1431b4017853e0a640a085fe80070adc18a8003002d0036219800c80bb0d2c209851300fa16d41854053847e14e200bc0170185011e16582cf07c501061e582d6807b005c0954015802a057436d40398a16199a017c20108d50056265821100e20052015c4090461008e2a483e1024900761a080dc802b083c21f4011844a089c0c181810cb9002e00a855904da002c0178129002a008c208801101760c7403183610626007403780d10d45002e00580bb00461aa42c140158016005405d4023805e008c2c1826d01de161a011c01101760c741dd8091055e0b0423d8381080500562df81670435003e18882ab05a1002e005800f002200bc01580150ab2008c2c1858504da018c07b825b0071008e18e83bb0046100a015c00b048209642b2802b015214fa015c00f0b05008e20e847a802b0a1c00680a080170044007828708760054017800b0baa0c74081401580220eec00782870876025418e8402801f0044007800b002a03ac2bd401580220c84007802f002a08340118355005601dc2b2401b875a006a015c20d06e2091c0204023801e0054005802f050e15fc02385910a7a152c01e82450ac9003e00a8011001e02441dd80230a9a05c43024023841a0a1c0d4825f06ae11ea007c00b0b02003c00ac5590176021c05d855900220c8400a82af0d42086418a4015804600542b2802f0056154c12a85450d021902015c011064200bc25b86810c8201942a14023802a00441908287035212dc12e4015847e008c00a854302121512011c23d005e047401580230aa20f34363402b83d20a4c25085c3066e161a00ac23f047a14ca008c011005609b400a83b70b96156414385750df2020c2d44011805602ec1368015005e004402e856500a6160a031c55901e614fa02ec5850aea0ecc2c1855905de138c031854d00f214fc02e8361084a0f141ed83b905a20d9c19840118176004400a4077886616142ac867d0a020394131852103da07940b1815b022a101a020c5850ab201dc049853e8057005405d826d005e02c4020802b02ea05f40a880970aca06942d384a10c9e14fa020c015017609b406a85650aea010412b816d0bca16fc07682228083103c2c2854d07660102043c087002102b61e0823280c701ec03186b30a4202b204bc2590441024e0f4815f0dcd004618c801080ef15342c182450d5101860af80e6802b161c017801501e2160a00ac0bb0632) (ReplayFast.packedGroup 6 0x18c2ac806b857a16140358239015e13c2031c19100f217dc05a8063032102de08c821c816b02fc10e40b189c61612057c2f305da13640f184e50b86195c0b982bb095e12cc239844908160dac2144017802e062a056c29f0532024c2ff40a581ba04b201fc03f05a1028e0008530812f022414e405982f601640db832e80cf025c03383fe813b0a6414d81bf0265011e21a824d03a2176421082e5008e0272031c24d0bde086c02bc06f02cd010e1268435026d00660d981ad0032010a018c2c5058200c408a402b8a12144427285c308ba164c21480570855000e01580630006014a04fc0db0245027606d811c8087036c021409b837614fa04cc0ed0a7d0256071853e812704f429f408f827214fa046c3610a7d021e129853e80f3092c29f406f811e14fa036c35f0a7d01a61b1853e80cf08ec03c406589f604ba030c00b0de5017e03d808102d614fa02ec277019a08b2028c11f00fa017422c82a108ce134405b82c30201012e067827a808b068c29f403b836a06c401d8144807f0d4c29f4017832a065c2cc4003814614fa000c001001600fc07280d50096000c2ac856d049a03dc052818302960112001c04b0aca000401f80d5002e000c028819101ee007a028c0d500160544042853f01da185c2b6404b81260002024c0870ad900fe00b80030002003420780930ac90036005800d0ab207442b6824d079e10d40f280ca801b002c01f851b09b613c4180800d0ada05ec01080bd037215d409a829e807f10ac0058301001a00fc0a682750ac900fe214836b085601241d6838f09b2137427284f70cae00fc36683e905760bcc0254049875a0e3c32184f10dca0e540b1815b009213cc0b04049875a0e3c272865702f20aec23086d7095d000600b8003001601242ac80010b0e10141e68099030d0006001801700921564005805f0ae2018406e80a10aca080c20780e508060eac07b81b90176070c14f829d032615e41c781110bea0a8c1b3810d010a10c402886010a42146c0e4816302b6127426d820b0316190c1de800080bf018400b805f01ba02840bf856480bf000c00b80610092156400b86e30a2a1234072800304020194019806702ae05940b782150012021402f806880cf072c0ef861a80cb005c371850f079a005c00184dd0016190c2b44061802e161c0018049016a156202fc0ef0a7d0126005856d0092039407b858701ba100c1d581d1021208d4380856503be19540ac404987260c0404d8048809b06ac1b5819a8093012404a8574809307441e7830103aa15e4014c2ef014d005e001802901ca005c0e8805f0b0a00a40248017086a0c9418640178ab200a42c2800300920c9418083b700ce080420084f902ae05c403080170aca1bc402685210192123410a806f010a14fc09c82530d5a071a030c0e500bf053c2c383d305c10136100840f0de209d430f85208053002c2b68029009a015606e80ba809b00a40a08584805300a40268584805b00b4034827e809b002c0f3856c808b037407b81110226013402f86c08053000c0148575067e101400582e105de0ec41e9837706d602e430886730a1214442e1845d08560fbc0e7805503dd00a62c381910bc61612001c0030af5007e0dc817b053d000e0c88029003e01142c3843505ca108c1a880170aca000c04882d0808b00a400f804502f608ec2b28003863e10d401085d5000601bc0a88584808b00a42c3401f863e002c2ac81d10ada02b404f8045003e09342b285ab0b1a17a413a83cf075a031c09d829505de18342bc40298cda00a40c8405781fa015a014c029080a037407b8061013a18342ea82b7011a09fc08883670852146c285841706660c440d3810680c300a400f80dd0c1a17542b9857f02fe0e3c2b280610079007e06e84030ab215ec04f801f01d500a6036857b001600a42018065076e15ba04cc5090a1e144427285c309ba11741d6838f085213c42c9836b00ad01b62bd841100520492022c235015900a60328029008a0f4c33985090b861bc42c28565030a0622022c4050826144422e86cd031e15d2014c333068a07742dd853f013204e406080b1018602bc0368029021603a40d082e30089019620283cd071e0eb4032839509b213742e1850f09ee10a408b841280cb01941d6838f079a101415081dd08261424288851309ca170c22e84d5074e10a421583e907d60aec1ba849906f101961c783cd080a1b3427a84db0a16019420982a103bb0ccc1a28317013214fa0d2c1a50a7d035e08081dd09a1022606b853e807b06e40444005876e037405d85d501b2196427c80050079001e237823b000e09aa0f3c0dd0ba90336066846d08b507960ab815f0be6156209ac643089e0f140ab815f026907860e8855883bb01ec2f5418d85120632065c6e5019613640ef85c30d120a620edc1b9053d075e2b484350af107561c9809a83a70aa40bc41d183520642084c3cd08060eac10d81570212137437641a1834215320e6c5ed0a99064e0c9854c835309242a6415382a61532023c1a9008d0226044854c80b301642a64135826a1532050c0a10a9901e60d48078812302442a641c783520b9a0dec1bd0a99001e0d48006817b02f42a641c5890215320e1c5d70a990706213854c837f07cc2a641b7836e15320ddc25b0a9906e60fb854c808b06a402241b38386)) (q (ReplayFast.packedGroup 6 0x542c380dd0ab2015c143805f0006055c10b84830916191c01685a7091211fc0098011006e007c1e280190036020c00482d1000e0c9c2b2802f025600ec01a8074802b003c01e83b1000a156420283d30df61724284851503be170c246842b04c20f9406e8096801f00140248002801b001406e80d9008100162958015001e00142ac800d00e215ea006c2ef076200340198586801b101400640158a56003c02185870ab20ec4177840501ae069401f400f800a002c2938559001615cc04082870dc200742bc81d7006100162ac800b000a00542ba800f0a5500560028559007a14ac01385970a1600542c38087002d00160058559000a15d4177852b01ae161c021c435008d00160d280050b0e010c01e4045828e1442021c3b105de101401fc69d078a011201ec00b0ae900be0fe867702b900b608d8694804f0ec426884f50a3605cc17786cd07de03cc1ea83c903d61aec2e884ff01ea0dea007c3b105de080408f807b0b3600bc26b84830916122405580270b86135422e817306860fa40798154801b0f4c34e400b801e10d4005824d007a02a2005c0550ab2003c00585fd001a00b401f852b0dd2007201fc00f006710d4018c087084600f4172803e805b00342bd401d8682047c10085ad0a0a022c334802f0916134428d83f505fa02ac22881210de20074215400f80aa00042c3800b001e0d1401681e1001a10141e9857b00a214aa016c043001b0c74006800b006219c4188401d80960072007c00b001e02940478325006600b40a1400f80aa00842c38559001e010e29586e10af5003e005800d063a00c416582cd00da003a014c06f0439004e009813e8037006c014402180f20082002c08d0136010a001c005000501360a48002800f001c001404982e2000a023c1cd0005011607080028087066400140418baa000a01ec707000500de15a800280570c3400140298562000a012c5db0005008e2ef800280431774001401f87b2000a00dc169000500660bb800280270f740014011876e000a006c2af0005002e1da80038026003400f85590322000c005843502f61abc04882d10322000c0d7835d0381002e2c283ad00260e3c005801100060064051840509720f3401540198022008c2c340118022064200bc08d0081004600d80170032000c0108047004a0f140e8855904ea080c00985850a1a04ec29082f3091a115403f8010804b005c0018019011a06942124021811a0a1c0248564802f161c1438585075a0f341c784050006005a00dc0010a550066208801900060184032809100410066180800d0027000c00d819100320374009858100ca024407c4019800206440018019034a022406e81da80330644001803d0aca161400c834b003e156404283cd0261007e00181d080330644001852b0032007c2c34019800606440f0868309121684245845100fa161408780fb0266040c0e2858702f6009419980f101be00dc0148019018a0f140ce402983220344001817b03b20272012c1910006161c0bd80d10845008e2c280b307c9007e068801e8037000c00981910b0e05ec09440138322000c2c286e30a1200f42e186f10ac90036009800c802f00ac247400d801a161c0c880030b0a10d405e801f0122043c082801700ca0ccc010809f00361944269845d02fa1b3200dc00b00350086034803e802f002c0c88003086a02f400f81050b0a005c04f804f050a006c0a680288037000c21a801f00b6013c05e81050372063414283bb08de012402c8022802f000c21a801f017a09840bd8585075a0e3c0dc80ad01261594305850d0a36136c0de80950845003600680138b0a0f340058003080a0e3c1d6802b0c6500362bd800d0b0a064417780a7078a161c001817b086a1082006c00d0b0200842b9400d8006002c0c88585002615e40eb800d014216c2009c3250066064400181b90776054c2f840038322018c00984050006037402985c30856098407f81750ac9000e2c2801300c6002c00b80030a22117402283cf0d9a15d200bc0130b0a005c1d982ef080a16141e7869c802f01142b98585079e004c202804d030d004e0c880450036037400980d901ce161a009c58500c6064400d80dd075a0e3c000852b079e15ec01282a30c8613642708587092e16d402e816d008601f40098067060e0c2c2b282ff0692005a012c0450ae9006e0c880630036161c126802500ed006e2bd801b05de16141e780a68037018c0058191008a15e40eb85730036159403380fe80c702c42ac405d8322015e06e8099010e108a023c3ad0b0901160238191008a0c741dd85e10b0d01160228047880a1614247851108ba143c26e85090b8606441e7838f075a1a7c30d84290d3a1c241ca81eb03560b4c22284ff00a901160c88055008a06440358559008e161a00dc2750b0a0eb41c78209081e0f3c286819f0036146c28f818107fa114c0e940458322011402a40538b0a0f3c276404580c610142c2819100a602bc022855880a7018c2c28191079e02d403c80010bee02dc2bd840500160cfc0c385090a2a143c28984bf09aa01cc09380530b86125c20280d30c2a09d4104836900b9014e0c8856500a6015c31d40b5880a16142ac80af82be1a7a026c51108ba143c26e85090b8613942028585079e0e3c1d686ed0852164c1f583e902e60132031c19100aa) (q (ReplayFast.packedGroup 1 0x112003c1a90001001601080008007000c0058001009a158c37880390a35000e0008079001600942fb80290d310006000852b00160034002803d001e) (ReplayFast.packedGroup 0 0x64400080230b0e000c000800b01ba00aa001c003000a0d14003863707a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455193 : (runProg 5 (evenMask 217) (s2455193,get4 s2455193 0) p2455193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h28 h30 h43 h44 h56 h58 h59 h60 h64 h84 h92 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u27 := (R (R (R Z4042 u43 43) u91 91) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u51 := (R (R (R Z4142 u43 43) u107 107) u115 115)
  have u63 := (R (R (R Z4146 u43 43) u107 107) u127 127)
  have u99 := (R (R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107) u115 115)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have good : Claims4 f s2455193 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 (R u27 Z1239 27) 57),(R u124 (R u123 Z3084 123) 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z456,Z1582,Z3545,Z456⟩,⟨(R u71 Z733 71),Z2117,Z3854,(R u71 Z733 71)⟩,⟨(R u51 (R u27 Z932 27) 51),Z2475,Z4138,(R u51 (R u27 Z932 27) 51)⟩⟩,⟨⟨Z87,(R (R Z1339 u89 89) u122 122),(R (R Z3206 u122 122) u125 125),Z87⟩,⟨Z483,Z1712,Z3614,Z483⟩,⟨Z773,(R u124 Z2266 124),Z3886,Z773⟩,⟨Z1058,(R (R Z2589 u113 113) u122 122),Z1058,Z1058⟩⟩,⟨⟨Z293,Z1533,Z3322,Z293⟩,⟨(R Z595 u92 92),(R Z1865 u99 99),Z3712,(R Z595 u92 92)⟩,⟨Z801,Z2342,Z3973,Z801⟩,⟨Z1124,(R u101 Z2736 101),Z1124,Z1124⟩⟩,⟨⟨(R u71 Z369 71),Z1553,Z3390,(R u71 Z369 71)⟩,⟨Z685,(R u101 Z1937 101),Z3782,Z685⟩,⟨Z883,Z2374,Z4050,Z883⟩,⟨Z1184,Z2799,Z1184,Z1184⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 (R u27 Z1248 27) 57),(R u57 Z3112 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z467,Z1614,Z3568,Z467⟩,⟨(R u71 Z745 71),(R Z2142 u58 58),Z3873,(R u71 Z745 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2484,Z4147,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),Z1447,(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),(R u84 Z181 84)⟩,⟨(R u27 Z496 27),Z1732,Z3618,(R u27 Z496 27)⟩,⟨Z777,(R u37 Z2285 37),Z3951,Z777⟩,⟨Z1076,(R (R (R u51 Z2616 51) u55 55) u59 59),Z1076,Z1076⟩⟩,⟨⟨(R u7 Z314 7),Z1537,Z3328,(R u7 Z314 7)⟩,⟨Z599,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3752,Z599⟩,⟨Z808,Z2347,Z4005,Z808⟩,⟨Z1129,(R u56 Z2757 56),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z415 65),(R u27 Z1558 27),Z3434,(R u65 Z415 65)⟩,⟨Z700,Z2011,Z3787,Z700⟩,⟨(R u84 Z894 84),(R u63 Z2385 63),Z4067,(R u84 Z894 84)⟩,⟨(R u56 Z1197 56),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1311 u28 28) u30 30) u58 58),Z3158,(R u1 Z45 1)⟩,⟨Z473,(R (R Z1631 u28 28) u64 64),Z3574,Z473⟩,⟨Z759,(R (R Z2164 u105 105) u122 122),Z3877,Z759⟩,⟨Z1023,(R u57 (R u51 Z2499 51) 57),Z1023,Z1023⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1496 u89 89) u125 125),(R u63 (R (R Z3237 u55 55) u59 59) 63),(R u84 Z186 84)⟩,⟨Z546,Z1758,Z3645,Z546⟩,⟨Z787,(R (R Z2325 u105 105) u125 125),Z3958,Z787⟩,⟨(R Z1098 u30 30),(R u56 (R u51 Z2653 51) 56),(R Z1098 u30 30),(R Z1098 u30 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1541,Z3337,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z628,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3759,Z628⟩,⟨(R u65 Z843 65),Z2361,Z4011,(R u65 Z843 65)⟩,⟨(R u7 Z1146 7),(R u56 Z2767 56),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨Z443,(R u63 Z1563 63),Z3452,Z443⟩,⟨(R u7 Z707 7),(R u56 Z2030 56),Z3823,(R u7 Z707 7)⟩,⟨(R u84 Z903 84),Z2435,Z4077,(R u84 Z903 84)⟩,⟨(R u84 Z1209 84),(R (R u56 Z2885 56) u64 64),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1331,(R (R Z3183 u30 30) u58 58),(R u65 Z67 65)⟩,⟨Z479,(R Z1654 u92 92),Z3591,Z479⟩,⟨Z768,(R u124 Z2261 124),Z3881,Z768⟩,⟨(R Z1044 u5 5),(R Z2565 u58 58),(R Z1044 u5 5),(R Z1044 u5 5)⟩⟩,⟨⟨Z264,Z1529,(R u124 Z3309 124),Z264⟩,⟨Z579,(R Z1763 u97 97),Z3670,Z579⟩,⟨Z796,Z2335,Z3965,Z796⟩,⟨Z1112,(R u84 Z2689 84),Z1112,Z1112⟩⟩,⟨⟨(R u71 Z362 71),Z1545,Z3382,(R u71 Z362 71)⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),Z3775,(R Z647 u69 69)⟩,⟨Z869,Z2369,(R (R Z4026 u43 43) u107 107),Z869⟩,⟨(R u71 Z1169 71),Z2784,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z451,(R u63 Z1569 63),Z3519,Z451⟩,⟨(R u7 Z720 7),(R (R Z2060 u103 103) u120 120),Z3829,(R u7 Z720 7)⟩,⟨Z907,(R (R Z2458 u44 44) u64 64),Z4112,Z907⟩,⟨(R u84 Z1220 84),(R u57 Z2926 57),(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1242 57),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u65 Z21 65)⟩,⟨Z457,(R (R Z1604 u91 91) u127 127),Z3563,Z457⟩,⟨(R u71 Z736 71),(R (R Z2138 u44 44) u58 58),Z3861,(R u71 Z736 71)⟩,⟨(R u51 (R u27 Z935 27) 51),Z2481,(R (R Z4140 u43 43) u107 107),(R u51 (R u27 Z935 27) 51)⟩⟩,⟨⟨Z141,(R (R Z1340 u92 92) u122 122),(R (R Z3207 u122 122) u125 125),Z141⟩,⟨Z485,Z1726,Z3615,Z485⟩,⟨Z774,(R u124 Z2268 124),Z3939,Z774⟩,⟨Z1060,(R (R Z2591 u113 113) u122 122),Z1060,Z1060⟩⟩,⟨⟨(R Z295 u69 69),Z1534,Z3323,(R Z295 u69 69)⟩,⟨(R Z596 u92 92),(R Z1867 u99 99),Z3713,(R Z596 u92 92)⟩,⟨Z803,Z2344,Z3974,Z803⟩,⟨Z1126,(R (R Z2748 u113 113) u125 125),Z1126,Z1126⟩⟩,⟨⟨(R u71 Z370 71),(R u27 Z1554 27),Z3424,(R u71 Z370 71)⟩,⟨Z693,(R u101 Z1938 101),Z3783,Z693⟩,⟨Z884,Z2375,Z4053,Z884⟩,⟨(R u56 Z1186 56),(R Z2802 u120 120),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1254 57),(R u63 (R u57 Z3116 57) 63),(R u1 Z38 1)⟩,⟨Z469,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3569,Z469⟩,⟨(R u71 Z748 71),(R (R Z2143 u44 44) u58 58),Z3874,(R u71 Z748 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2486,Z4151,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1469 u30 30),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),(R u84 Z183 84)⟩,⟨(R u27 Z499 27),Z1749,Z3619,(R u27 Z499 27)⟩,⟨Z778,(R u37 Z2287 37),(R (R Z3952 u43 43) u107 107),Z778⟩,⟨Z1077,Z2647,Z1077,Z1077⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1538,Z3331,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z609,(R u101 Z1891 101),Z3756,Z609⟩,⟨(R u1 Z814 1),Z2348,Z4008,(R u1 Z814 1)⟩,⟨(R u7 Z1132 7),Z2762,(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z418 65),(R u27 Z1559 27),Z3437,(R u65 Z418 65)⟩,⟨Z701,(R u56 Z2023 56),Z3789,Z701⟩,⟨Z895,(R u63 Z2392 63),Z4070,Z895⟩,⟨(R u56 Z1198 56),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1312 u28 28) u58 58),(R (R Z3179 u58 58) u64 64),Z61⟩,⟨Z476,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3575,Z476⟩,⟨Z761,(R (R Z2166 u105 105) u122 122),Z3878,Z761⟩,⟨Z1025,Z2541,Z1025,Z1025⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z1498 u89 89) u125 125),(R u124 Z3302 124),(R u84 Z187 84)⟩,⟨Z547,(R Z1759 u97 97),Z3651,Z547⟩,⟨Z790,Z2329,Z3961,Z790⟩,⟨Z1099,(R u56 Z2659 56),Z1099,Z1099⟩⟩,⟨⟨(R u7 Z335 7),Z1542,Z3338,(R u7 Z335 7)⟩,⟨Z631,(R u37 Z1906 37),Z3761,Z631⟩,⟨(R u65 Z849 65),Z2365,Z4015,(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),(R u56 Z2768 56),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z444,(R u27 Z1565 27),Z3456,Z444⟩,⟨(R u7 Z710 7),(R u56 Z2031 56),Z3826,(R u7 Z710 7)⟩,⟨(R u84 Z904 84),Z2437,Z4105,(R u84 Z904 84)⟩,⟨Z1210,(R u57 Z2923 57),Z1210,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u65 Z69 65)⟩,⟨Z480,(R Z1655 u92 92),Z3593,Z480⟩,⟨Z769,Z2262,Z3882,Z769⟩,⟨(R Z1046 u5 5),(R Z2567 u58 58),(R Z1046 u5 5),(R Z1046 u5 5)⟩⟩,⟨⟨Z267,Z1530,(R (R Z3314 u120 120) u127 127),Z267⟩,⟨Z581,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z3696,Z581⟩,⟨Z797,Z2336,Z3968,Z797⟩,⟨Z1117,(R u124 (R u84 Z2693 84) 124),Z1117,Z1117⟩⟩,⟨⟨(R u71 Z365 71),Z1546,Z3384,(R u71 Z365 71)⟩,⟨Z652,(R u101 Z1933 101),Z3776,Z652⟩,⟨Z873,Z2371,Z4027,Z873⟩,⟨(R u71 Z1172 71),Z2788,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z452,(R u63 (R u27 Z1571 27) 63),Z3524,Z452⟩,⟨(R u7 Z723 7),(R (R Z2061 u103 103) u120 120),Z3830,(R u7 Z723 7)⟩,⟨Z909,(R (R Z2460 u44 44) u64 64),(R (R Z4132 u43 43) u107 107),Z909⟩,⟨Z1222,(R u57 Z2928 57),Z1222,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1244 57),(R u63 (R u57 Z3106 57) 63),(R u65 Z22 65)⟩,⟨Z459,(R (R Z1605 u91 91) u127 127),Z3564,Z459⟩,⟨(R u71 Z739 71),(R (R Z2140 u44 44) u58 58),Z3866,(R u71 Z739 71)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z2482,(R (R Z4141 u43 43) u107 107),(R (R (R Z969 u67 67) u91 91) u115 115)⟩⟩,⟨⟨Z156,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z3209 u122 122) u125 125),Z156⟩,⟨Z486,Z1728,Z3616,Z486⟩,⟨Z775,(R u124 Z2269 124),Z3941,Z775⟩,⟨Z1067,(R u51 Z2610 51),Z1067,Z1067⟩⟩,⟨⟨(R Z296 u69 69),Z1535,Z3325,(R Z296 u69 69)⟩,⟨(R Z597 u92 92),(R Z1868 u99 99),Z3715,(R Z597 u92 92)⟩,⟨Z804,Z2345,Z3978,Z804⟩,⟨Z1127,Z2753,Z1127,Z1127⟩⟩,⟨⟨(R u1 Z389 1),Z1556,Z3427,(R u1 Z389 1)⟩,⟨Z694,(R u101 Z1939 101),Z3784,Z694⟩,⟨(R u84 Z891 84),Z2377,(R (R Z4057 u43 43) u107 107),(R u84 Z891 84)⟩,⟨(R u56 Z1191 56),(R (R (R (R Z2857 u103 103) u115 115) u120 120) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,(R u63 (R u57 Z3117 57) 63),(R u1 Z39 1)⟩,⟨Z470,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3570,Z470⟩,⟨(R u71 Z751 71),Z2158,Z3875,(R u71 Z751 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2487,Z4156,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1470 u30 30),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R u84 Z184 84)⟩,⟨(R (R Z515 u3 3) u43 43),Z1750,Z3620,(R (R Z515 u3 3) u43 43)⟩,⟨Z780,(R u37 Z2291 37),Z3953,Z780⟩,⟨Z1080,(R u56 (R u51 Z2648 51) 56),Z1080,Z1080⟩⟩,⟨⟨(R u71 Z320 71),Z1539,Z3333,(R u71 Z320 71)⟩,⟨(R Z621 u5 5),(R u101 Z1892 101),Z3757,(R Z621 u5 5)⟩,⟨(R u1 Z817 1),Z2353,(R (R Z4009 u43 43) u107 107),(R u1 Z817 1)⟩,⟨(R u7 Z1135 7),(R u56 Z2764 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u63 (R u27 Z1560 27) 63),Z3443,(R u65 Z424 65)⟩,⟨Z702,(R u56 Z2025 56),Z3801,Z702⟩,⟨(R u84 Z901 84),(R (R Z2404 u39 39) u43 43),(R (R Z4071 u43 43) u107 107),(R u84 Z901 84)⟩,⟨(R u56 Z1202 56),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1313 u30 30) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u65 Z63 65)⟩,⟨Z477,Z1648,Z3579,Z477⟩,⟨Z764,(R (R Z2167 u105 105) u122 122),Z3879,Z764⟩,⟨Z1028,(R Z2562 u58 58),Z1028,Z1028⟩⟩,⟨⟨(R Z189 u67 67),Z1527,(R u124 Z3303 124),(R Z189 u67 67)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1760 u97 97),Z3663,(R (R Z569 u28 28) u44 44)⟩,⟨Z794,Z2330,Z3962,Z794⟩,⟨(R Z1102 u30 30),(R u124 Z2687 124),(R Z1102 u30 30),(R Z1102 u30 30)⟩⟩,⟨⟨(R u7 Z342 7),Z1543,Z3339,(R u7 Z342 7)⟩,⟨Z635,(R u37 Z1910 37),Z3762,Z635⟩,⟨(R (R Z859 u89 89) u113 113),Z2367,Z4022,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1163 71),(R u56 Z2769 56),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z446,(R u63 (R u27 Z1566 27) 63),Z3467,Z446⟩,⟨(R u7 Z713 7),(R Z2033 u39 39),Z3827,(R u7 Z713 7)⟩,⟨(R u84 Z905 84),Z2444,(R (R Z4106 u43 43) u107 107),(R u84 Z905 84)⟩,⟨(R u84 Z1213 84),(R u57 Z2924 57),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z3200,(R u65 Z70 65)⟩,⟨Z481,(R Z1657 u92 92),Z3596,Z481⟩,⟨Z770,(R u124 Z2263 124),Z3883,Z770⟩,⟨Z1051,Z2583,Z1051,Z1051⟩⟩,⟨⟨Z287,Z1531,Z3319,Z287⟩,⟨Z583,Z1818,Z3708,Z583⟩,⟨Z798,Z2340,Z3971,Z798⟩,⟨Z1121,(R u37 Z2710 37),Z1121,Z1121⟩⟩,⟨⟨(R u71 Z366 71),Z1550,Z3385,(R u71 Z366 71)⟩,⟨(R Z675 u30 30),(R u101 Z1934 101),Z3778,(R Z675 u30 30)⟩,⟨Z881,Z2372,Z4028,Z881⟩,⟨(R u71 Z1175 71),Z2796,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z453,(R u63 (R u27 Z1572 27) 63),Z3528,Z453⟩,⟨(R u7 Z725 7),(R u57 Z2070 57),Z3833,(R u7 Z725 7)⟩,⟨Z917,(R (R Z2461 u44 44) u64 64),Z4133,Z917⟩,⟨(R u84 Z1225 84),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),(R u57 Z3110 57),(R u65 Z31 65)⟩,⟨Z460,Z1606,Z3566,Z460⟩,⟨(R u71 Z742 71),(R (R Z2141 u44 44) u58 58),Z3868,(R u71 Z742 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2483,(R (R Z4145 u43 43) u107 107),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z159,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z3210 u122 122),Z159⟩,⟨Z493,Z1729,Z3617,Z493⟩,⟨Z776,Z2276,Z3948,Z776⟩,⟨(R Z1072 u69 69),(R (R (R u51 Z2615 51) u55 55) u59 59),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 Z304 7),Z1536,Z3327,(R u7 Z304 7)⟩,⟨(R Z598 u92 92),(R Z1869 u99 99),Z3745,(R Z598 u92 92)⟩,⟨Z806,Z2346,Z3999,Z806⟩,⟨Z1128,(R u56 Z2755 56),Z1128,Z1128⟩⟩,⟨⟨(R u1 Z398 1),(R u63 Z1557 63),Z3433,(R u1 Z398 1)⟩,⟨Z699,(R u101 Z1940 101),Z3786,Z699⟩,⟨(R u84 Z892 84),Z2382,Z4058,(R u84 Z892 84)⟩,⟨Z1196,(R u56 Z2875 56),Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 (R u57 Z3118 57) 63),(R u1 Z43 1)⟩,⟨Z472,(R (R Z1630 u30 30) u64 64),Z3572,Z472⟩,⟨Z758,Z2161,Z3876,Z758⟩,⟨(R (R u84 Z1022 84) u92 92),(R u57 (R u51 Z2490 51) 57),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨Z185,(R (R Z1495 u89 89) u125 125),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z185⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z1752,Z3644,(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z785,(R u101 Z2311 101),Z3954,Z785⟩,⟨Z1082,(R u51 Z2650 51),Z1082,Z1082⟩⟩,⟨⟨(R u71 Z321 71),Z1540,Z3335,(R u71 Z321 71)⟩,⟨(R Z625 u5 5),(R u101 Z1901 101),Z3758,(R Z625 u5 5)⟩,⟨(R u65 Z840 65),Z2358,Z4010,(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),(R u56 Z2766 56),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z440,(R u63 Z1562 63),Z3449,Z440⟩,⟨Z704,(R u56 Z2028 56),Z3806,Z704⟩,⟨(R u84 Z902 84),(R (R (R Z2434 u103 103) u107 107) u127 127),Z4073,(R u84 Z902 84)⟩,⟨(R Z1203 u20 20),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z1203 u20 20),(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u65 Z65 65)⟩,⟨Z478,(R Z1653 u92 92),Z3589,Z478⟩,⟨Z765,(R Z2169 u122 122),Z3880,Z765⟩,⟨Z1032,(R Z2563 u58 58),Z1032,Z1032⟩⟩,⟨⟨Z247,Z1528,Z3306,Z247⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1761 u97 97),Z3665,(R (R Z572 u28 28) u44 44)⟩,⟨Z795,Z2332,Z3964,Z795⟩,⟨Z1109,(R u124 (R u84 Z2688 84) 124),Z1109,Z1109⟩⟩,⟨⟨(R u7 Z344 7),Z1544,Z3341,(R u7 Z344 7)⟩,⟨Z644,(R u37 Z1913 37),Z3763,Z644⟩,⟨Z864,Z2368,Z4025,Z864⟩,⟨(R u71 Z1167 71),Z2771,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z450,(R u63 Z1568 63),Z3469,Z450⟩,⟨(R u7 Z716 7),Z2055,Z3828,(R u7 Z716 7)⟩,⟨(R u84 Z906 84),(R (R Z2456 u44 44) u64 64),Z4108,(R u84 Z906 84)⟩,⟨(R u84 Z1219 84),(R u57 Z2925 57),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z3205 u122 122) u125 125),(R u65 Z71 65)⟩,⟨Z482,(R Z1658 u92 92),Z3613,Z482⟩,⟨Z771,(R u124 Z2265 124),Z3884,Z771⟩,⟨Z1054,(R (R Z2588 u113 113) u122 122),Z1054,Z1054⟩⟩,⟨⟨Z290,Z1532,Z3321,Z290⟩,⟨(R Z593 u92 92),Z1860,Z3710,(R Z593 u92 92)⟩,⟨Z800,Z2341,(R (R Z3972 u43 43) u107 107),Z800⟩,⟨Z1123,(R Z2722 u55 55),Z1123,Z1123⟩⟩,⟨⟨(R u71 Z367 71),Z1552,Z3386,(R u71 Z367 71)⟩,⟨(R Z678 u30 30),(R u101 Z1936 101),Z3780,(R Z678 u30 30)⟩,⟨Z882,Z2373,Z4032,Z882⟩,⟨Z1182,Z2797,Z1182,Z1182⟩⟩,⟨⟨Z454,Z1581,Z3531,Z454⟩,⟨Z728,(R u57 Z2074 57),Z3835,Z728⟩,⟨(R u27 Z928 27),Z2465,Z4134,(R u27 Z928 27)⟩,⟨(R Z1232 u120 120),(R u124 (R u123 Z3083 123) 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2455193 ok2455193)
