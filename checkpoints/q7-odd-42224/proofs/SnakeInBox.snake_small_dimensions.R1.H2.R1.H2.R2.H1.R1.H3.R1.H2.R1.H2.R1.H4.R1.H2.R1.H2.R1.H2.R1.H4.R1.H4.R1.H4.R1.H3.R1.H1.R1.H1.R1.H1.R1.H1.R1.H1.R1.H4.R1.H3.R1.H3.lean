import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2464550 : Store4 := (node (node (node (node (node (lf 1335429) (lf 6241869907) (lf 1335429) (lf 1335429)) (node (lf 990879889287708812) (lf 9076870067985174806694) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12282388643) (lf 16577650871) (lf 12282388643) (lf 12282388643)) (node (lf 128107668971721) (lf 100067101294636) (lf 128107668971721) (lf 128107668971721))) (node (node (lf 13490135177) (lf 14832853205) (lf 13490135177) (lf 13490135177)) (node (lf 11476967587) (lf 16846282987) (lf 11476967587) (lf 11476967587)) (node (lf 1107989974220062870) (lf 8389607532) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 13758931085) (lf 116560715481146) (lf 13758931085) (lf 13758931085))) (node (node (lf 10268876947) (lf 53332555735073) (lf 10268876947) (lf 10268876947)) (node (lf 127005875298467) (lf 1957999) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117047) (lf 141304359002337) (lf 140200686117047) (lf 140200686117047)) (node (lf 981902380739747986) (lf 117661166649416) (lf 981902380739747986) (lf 981902380739747986))) (node (node (lf 84122774184073) (lf 486445941139456068) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816082649251) (lf 811059) (lf 102816082649251) (lf 102816082649251)) (node (lf 55531042054213) (lf 1490998) (lf 55531042054213) (lf 55531042054213)) (node (lf 770135) (lf 139653278580836) (lf 770135) (lf 770135)))) (node (node (node (lf 13221568645) (lf 14967070875) (lf 13221568645) (lf 13221568645)) (node (lf 14966579355) (lf 860263) (lf 14966579355) (lf 14966579355)) (node (lf 409620) (lf 8389615707) (lf 409620) (lf 409620)) (node (lf 181426532859980) (lf 116559775957036) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 11678236816) (lf 139103053717709) (lf 11678236816) (lf 11678236816)) (node (lf 6778363941) (lf 68726792478821) (lf 6778363941) (lf 6778363941)) (node (lf 1581229) (lf 17249050861) (lf 1581229) (lf 1581229)) (node (lf 114912724066449) (lf 126456320278586) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 117108257235077) (lf 9445746397716005126304) (lf 117108257235077) (lf 117108257235077)) (node (lf 15637733541) (lf 139654017663206) (lf 15637733541) (lf 15637733541)) (node (lf 140200551833759) (lf 141304291655872) (lf 140200551833759) (lf 140200551833759)) (node (lf 121510599237829) (lf 139651399532616) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 119307280507017) (lf 130307766132963) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819226795) (lf 2023635) (lf 12819226795) (lf 12819226795)) (node (lf 125907571875973) (lf 1736788) (lf 125907571875973) (lf 125907571875973)) (lf 9076798002144061472918))) (node (node (node (lf 7231862348606289805445) (lf 1810525) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53330676293657) (lf 7047258185) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015642841239) (lf 16980599019) (lf 105015642841239) (lf 105015642841239)) (node (lf 15705260236) (lf 139649520484396) (lf 15705260236) (lf 15705260236))) (node (node (lf 11879456905) (lf 1826911) (lf 11879456905) (lf 11879456905)) (node (lf 15369347237) (lf 8389500973) (lf 15369347237) (lf 15369347237)) (node (lf 1564735) (lf 69826438225983) (lf 1564735) (lf 1564735)) (node (lf 123159329734800) (lf 116561118134336) (lf 123159329734800) (lf 123159329734800))) (node (node (lf 100615985488019) (lf 15504023779) (lf 100615985488019) (lf 100615985488019)) (node (lf 15637815461) (lf 60480388137040) (lf 15637815461) (lf 15637815461)) (node (lf 4362584096) (lf 3244363) (lf 4362584096) (lf 4362584096)) (node (lf 990910679573217428) (lf 138552693194836) (lf 990910679573217428) (lf 990910679573217428))) (node (node (lf 972865490711134344) (lf 1062975421309026468) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1450033) (lf 2056371) (lf 1450033) (lf 1450033)) (node (lf 954875284611965060) (lf 1884262) (lf 954875284611965060) (lf 954875284611965060)) (lf 119311441666201))) (node (node (node (lf 13490004101) (lf 68725987057741) (lf 13490004101) (lf 13490004101)) (node (lf 12953329817) (lf 15638257865) (lf 12953329817) (lf 12953329817)) (node (lf 855784546461073558) (lf 17114816731) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832771277) (lf 126456051843126) (lf 14832771277) (lf 14832771277))) (node (node (lf 7748434236364146507923) (lf 1008928926708973726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282290339) (lf 130307900350637) (lf 12282290339) (lf 12282290339)) (node (lf 69823216705591) (lf 69826371108926) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698586323) (lf 126456722931776) (lf 14698586323) (lf 14698586323))) (node (node (lf 2147688468) (lf 15504007331) (lf 2147688468) (lf 2147688468)) (node (lf 127554490237064) (lf 1007715) (lf 127554490237064) (lf 127554490237064)) (node (lf 141300197744817) (lf 3252619) (lf 141300197744817) (lf 141300197744817)) (node (lf 1761367) (lf 138552827412566) (lf 1761367) (lf 1761367))) (node (node (lf 14698373275) (lf 6980165730) (lf 14698373275) (lf 14698373275)) (node (lf 1466419) (lf 1126035161941164210) (lf 1466419) (lf 1466419)) (node (lf 15436677319) (lf 102264782405656) (lf 15436677319) (lf 15436677319)) (lf 123709622395033)))) (node (node (node (node (lf 10872832132) (lf 14967087323) (lf 10872832132) (lf 10872832132)) (node (lf 10805829783) (lf 1908841) (lf 10805829783) (lf 10805829783)) (node (lf 12282388627) (lf 2056315) (lf 12282388627) (lf 12282388627)) (node (lf 7969930299079227113608) (lf 102266124582956) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 900803498022609028) (lf 16980353243) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12013838499) (lf 9224444023324234498218) (lf 12013838499) (lf 12013838499)) (node (lf 1581243) (lf 8389607516) (lf 1581243) (lf 1581243)) (node (lf 15906611405) (lf 117660227125306) (lf 15906611405) (lf 15906611405))) (node (node (lf 117108257235091) (lf 123709890961617) (lf 117108257235091) (lf 117108257235091)) (node (lf 127005875364007) (lf 8523735143) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309487) (lf 141304358772929) (lf 105015911309487) (lf 105015911309487)) (node (lf 1744981) (lf 125357748158536) (lf 1744981) (lf 1744981))) (node (node (lf 119307280507029) (lf 486445941139456036) (lf 119307280507029) (lf 119307280507029)) (node (lf 129205167022243) (lf 67076786634802) (lf 129205167022243) (lf 129205167022243)) (node (lf 117111747322053) (lf 1523770) (lf 117111747322053) (lf 117111747322053)) (node (lf 8191327264458147414166) (lf 139654889193596) (lf 8191327264458147414166) (lf 8191327264458147414166)))) (node (node (node (lf 11074117765) (lf 14698569883) (lf 11074117765) (lf 11074117765)) (node (lf 12819095703) (lf 7047274569) (lf 12819095703) (lf 12819095703)) (node (lf 3355738132) (lf 8389615675) (lf 3355738132) (lf 3355738132)) (node (lf 1794253) (lf 117659287601196) (lf 1794253) (lf 1794253))) (node (node (lf 9731940489) (lf 16980353237) (lf 9731940489) (lf 9731940489)) (node (lf 11611185315) (lf 8389501029) (lf 11611185315) (lf 11611185315)) (node (lf 16980123821) (lf 17249050845) (lf 16980123821) (lf 16980123821)) (node (lf 123709085556881) (lf 138550948364346) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 100615582834835) (lf 9445746396616225063072) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879637129) (lf 131407344877742) (lf 11879637129) (lf 11879637129)) (node (lf 9371810785588751483038) (lf 3285391) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 119311307415701) (lf 117661971955796) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 720660063086346376) (lf 1062977070778040516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12819226791) (lf 2023603) (lf 12819226791) (lf 12819226791)) (node (lf 125908377247941) (lf 1753174) (lf 125908377247941) (lf 125908377247941)) (lf 9076798001593970114710))) (node (node (node (lf 9731907717) (lf 68725987057755) (lf 9731907717) (lf 9731907717)) (node (lf 10805829785) (lf 860233) (lf 10805829785) (lf 10805829785)) (node (lf 100617327796375) (lf 16980599003) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241787981) (lf 102266795671606) (lf 6241787981) (lf 6241787981))) (node (node (lf 14026940553) (lf 69825498701911) (lf 14026940553) (lf 14026940553)) (node (lf 15369281669) (lf 68726792429645) (lf 15369281669) (lf 15369281669)) (node (lf 35738356244535) (lf 69827176546398) (lf 35738356244535) (lf 35738356244535)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595))) (node (node (lf 118209782145171) (lf 15772459235) (lf 118209782145171) (lf 118209782145171)) (node (lf 15637717129) (lf 60480387940400) (lf 15637717129) (lf 15637717129)) (node (lf 4362469408) (lf 3260747) (lf 4362469408) (lf 4362469408)) (node (lf 972894631594852500) (lf 139652204838996) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 972865490711117960) (lf 1062977070777794724) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362477613) (lf 1859795) (lf 4362477613) (lf 4362477613)) (node (lf 1026932878649892996) (lf 2064508) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 123709622493385))) (node (node (node (lf 10268844169) (lf 68725718556749) (lf 10268844169) (lf 10268844169)) (node (lf 106113677861009) (lf 15638241481) (lf 106113677861009) (lf 106113677861009)) (node (lf 1107989974220161190) (lf 17114816699) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15906513101) (lf 139650191573046) (lf 15906513101) (lf 15906513101))) (node (node (lf 1220629) (lf 1144037465621479582) (lf 1220629) (lf 1220629)) (node (lf 12282355879) (lf 139104127590605) (lf 12282355879) (lf 12282355879)) (node (lf 106115691405495) (lf 9445881521099197104318) (lf 106115691405495) (lf 106115691405495)) (node (lf 14295916691) (lf 138551351017536) (lf 14295916691) (lf 14295916691))) (node (node (lf 204820) (lf 15772442787) (lf 204820) (lf 204820)) (node (lf 127555161342088) (lf 1007699) (lf 127555161342088) (lf 127555161342088)) (node (lf 17248559281) (lf 3219847) (lf 17248559281) (lf 17248559281)) (node (lf 6308946002) (lf 139652339056726) (lf 6308946002) (lf 6308946002))) (node (node (lf 981886983952621714) (lf 7382827111) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 450611) (lf 17114783975) (lf 450611) (lf 450611)) (node (lf 15436792007) (lf 105563317338136) (lf 15436792007) (lf 15436792007)) (lf 1008925627905638600)))) (node (node (node (node (lf 10000343173) (lf 14967070931) (lf 10000343173) (lf 10000343173)) (node (lf 12819112095) (lf 7047274597) (lf 12819112095) (lf 12819112095)) (node (lf 12550824099) (lf 8523849851) (lf 12550824099) (lf 12550824099)) (node (lf 8560226109437932765320) (lf 105564659515436) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 9731940485) (lf 15101305045) (lf 9731940485) (lf 9731940485)) (node (lf 8338730055520019054755) (lf 1941613) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1532077) (lf 8389492828) (lf 1532077) (lf 1532077)) (node (lf 1712209) (lf 123157785346106) (lf 1712209) (lf 1712209))) (node (node (lf 10268876933) (lf 141302345474257) (lf 10268876933) (lf 10268876933)) (node (lf 11879637157) (lf 140203773485287) (lf 11879637157) (lf 11879637157)) (node (lf 105015911309471) (lf 141304224555201) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510599237843) (lf 126457259802696) (lf 121510599237843) (lf 121510599237843))) (node (node (lf 88520954929289) (lf 468429893160960036) (lf 88520954929289) (lf 88520954929289)) (node (lf 11611185293) (lf 2056439) (lf 11611185293) (lf 11611185293)) (node (lf 125908377215173) (lf 1572928) (lf 125908377215173) (lf 125908377215173)) (lf 9076798002144061571222))) (node (node (node (lf 11074183301) (lf 16846119067) (lf 11074183301) (lf 11074183301)) (node (lf 14966841503) (lf 7047274569) (lf 14966841503) (lf 14966841503)) (node (lf 294932) (lf 8523833403) (lf 294932) (lf 294932)) (node (lf 1925325) (lf 125355869110316) (lf 1925325) (lf 1925325))) (node (node (lf 14026940557) (lf 16980353229) (lf 14026940557) (lf 14026940557)) (node (lf 15369281699) (lf 7315693613) (lf 15369281699) (lf 15369281699)) (node (lf 2072769) (lf 1153060609606910172) (lf 2072769) (lf 2072769)) (node (lf 123709085524113) (lf 139650460008506) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 100615985504407) (lf 1859683) (lf 100615985504407) (lf 100615985504407)) (node (lf 15637733513) (lf 139654017663150) (lf 15637733513) (lf 15637733513)) (node (lf 1581121) (lf 3227925) (lf 1581121) (lf 1581121)) (node (lf 121510330671253) (lf 125358553464916) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 972865490711134356) (lf 1062977070778040484) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16040583343) (lf 2056419) (lf 16040583343) (lf 16040583343)) (node (lf 125907840311429) (lf 1835104) (lf 125907840311429) (lf 125907840311429)) (lf 123709622509781))) (node (node (node (lf 10268778629) (lf 68725718605909) (lf 10268778629) (lf 10268778629)) (node (lf 106113677910169) (lf 128108608659657) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015642742935) (lf 16980598971) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241755205) (lf 105565330604086) (lf 6241755205) (lf 6241755205))) (node (node (lf 11879587985) (lf 1576312652513886294) (lf 11879587985) (lf 11879587985)) (node (lf 1026915284114751620) (lf 68726792429613) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956091) (lf 69827176546366) (lf 69823350956091) (lf 69823350956091)) (node (lf 5839167571) (lf 123158187999296) (lf 5839167571) (lf 5839167571))) (node (node (lf 118209782210711) (lf 15369789603) (lf 118209782210711) (lf 118209782210711)) (node (lf 96768164659336) (lf 60480119504944) (lf 96768164659336) (lf 96768164659336)) (node (lf 12953575601) (lf 3277149) (lf 12953575601) (lf 12953575601)) (node (lf 990909030104334484) (lf 125358687682646) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 10671579283) (lf 1892455) (lf 10671579283) (lf 10671579283)) (node (lf 12953460911) (lf 1859763) (lf 12953460911) (lf 12953460911)) (node (lf 1026937276964839556) (lf 2080894) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 123709622493337))) (node (node (node (lf 110511187435657) (lf 12839366271999406669900) (lf 110511187435657) (lf 110511187435657)) (node (lf 123708011454617) (lf 128108541542600) (lf 123708011454617) (lf 123708011454617)) (node (lf 1107989974220161174) (lf 16846119099) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832738501) (lf 105565599039546) (lf 14832738501) (lf 14832738501))) (node (node (lf 5704458261) (lf 1843297) (lf 5704458261) (lf 5704458261)) (node (lf 15503581351) (lf 130307497500845) (lf 15503581351) (lf 15503581351)) (node (lf 106115691372719) (lf 9445881518900173848766) (lf 106115691372719) (lf 106115691372719)) (node (lf 14698602707) (lf 139650862661696) (lf 14698602707) (lf 14698602707))) (node (node (lf 262169) (lf 1876069) (lf 262169) (lf 262169)) (node (lf 127555161325704) (lf 1007667) (lf 127555161325704) (lf 127555161325704)) (node (lf 1153027620231053472) (lf 1245208) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6308946002) (lf 126459138850916) (lf 6308946002) (lf 6308946002))) (node (node (lf 1810593) (lf 9076870068535266394278) (lf 1810593) (lf 1810593)) (node (lf 483379) (lf 17114783927) (lf 483379) (lf 483379)) (node (lf 6979919940) (lf 138548666662936) (lf 6979919940) (lf 6979919940)) (lf 1794139)))) (node (node (node (node (lf 11074084997) (lf 16846151899) (lf 11074084997) (lf 11074084997)) (node (lf 10671579287) (lf 57731273498697) (lf 10671579287) (lf 10671579287)) (node (lf 409636) (lf 8389615723) (lf 409636) (lf 409636)) (node (lf 8560262138234951729288) (lf 109962706092076) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1433745) (lf 16980386013) (lf 1433745) (lf 1433745)) (node (lf 1351717) (lf 8389501035) (lf 1351717) (lf 1351717)) (node (lf 2072763) (lf 16980599021) (lf 2072763) (lf 2072763)) (node (lf 6510223433) (lf 125356808634426) (lf 6510223433) (lf 6510223433))) (node (node (lf 14295441557) (lf 141302345441489) (lf 14295441557) (lf 14295441557)) (node (lf 11208532105) (lf 140203773452463) (lf 11208532105) (lf 11208532105)) (node (lf 140200551833775) (lf 141304291885280) (lf 140200551833775) (lf 140200551833775)) (node (lf 121510330785941) (lf 138551887888456) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 119307817394327) (lf 486445941139210276) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819243183) (lf 2023651) (lf 12819243183) (lf 12819243183)) (node (lf 117111478853765) (lf 1638472) (lf 117111478853765) (lf 117111478853765)) (lf 9076770979996205891734))) (node (node (node (lf 13221798021) (lf 9224371956933029675162) (lf 13221798021) (lf 13221798021)) (node (lf 1318945) (lf 860261) (lf 1318945) (lf 1318945)) (node (lf 450610) (lf 17114833147) (lf 450610) (lf 450610)) (node (lf 1925339) (lf 138550008840236) (lf 1925339) (lf 1925339))) (node (node (lf 10805715081) (lf 9298167940976811344076) (lf 10805715081) (lf 10805715081)) (node (lf 11611185285) (lf 8389501005) (lf 11611185285) (lf 11611185285)) (node (lf 2072749) (lf 2089087) (lf 2072749) (lf 2072749)) (node (lf 123159329734856) (lf 109964048269376) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 118209782161559) (lf 6913040483) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879620745) (lf 7449976881) (lf 11879620745) (lf 11879620745)) (node (lf 4362584112) (lf 3195211) (lf 4362584112) (lf 4362584112)) (node (lf 990910679573217476) (lf 126458065109076) (lf 990910679573217476) (lf 990910679573217476))) (node (node (lf 972861642219094152) (lf 1044961022799544484) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8781505959783715651750) (lf 2056403) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 125908377182341) (lf 1867876) (lf 125908377182341) (lf 125908377182341)) (lf 119311441764505))) (node (node (node (lf 110511187370117) (lf 68725987057749) (lf 110511187370117) (lf 110511187370117)) (node (lf 10805780625) (lf 15638257893) (lf 10805780625) (lf 10805780625)) (node (lf 135801968320663) (lf 17114816747) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315628109) (lf 125356540198966) (lf 7315628109) (lf 7315628109))) (node (node (lf 7674638256168252833928) (lf 140202833862875) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745419427) (lf 139104127639781) (lf 11745419427) (lf 11745419427)) (node (lf 69823350956087) (lf 69827176415294) (lf 69823350956087) (lf 69823350956087)) (node (lf 14430150867) (lf 125357211287616) (lf 14430150867) (lf 14430150867))) (node (node (lf 1253401) (lf 15772475619) (lf 1253401) (lf 1253401)) (node (lf 127555161342116) (lf 59380607877168) (lf 127555161342116) (lf 127555161342116)) (node (lf 17248559295) (lf 3211615) (lf 17248559295) (lf 17248559295)) (node (lf 990910679573102740) (lf 126458199326806) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 12550627475) (lf 60480119693410) (lf 12550627475) (lf 12550627475)) (node (lf 12953460881) (lf 1728691) (lf 12953460881) (lf 12953460881)) (node (lf 14362935495) (lf 94568200896536) (lf 14362935495) (lf 14362935495)) (lf 119311307448473))) (node (node (node (lf 13490069641) (lf 139103053766869) (lf 13490069641) (lf 13490069641)) (node (lf 11208532131) (lf 16040960235) (lf 11208532131) (lf 11208532131)) (node (lf 1107986125593821334) (lf 68727664902236) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906480325) (lf 109963645616186) (lf 15906480325) (lf 15906480325))) (node (node (lf 151738241974293) (lf 53332690051105) (lf 151738241974293) (lf 151738241974293)) (node (lf 15503646887) (lf 1067481769849749676) (lf 15503646887) (lf 15503646887)) (node (lf 106115691372703) (lf 9408965512754617893054) (lf 106115691372703) (lf 106115691372703)) (node (lf 14430134419) (lf 116561655005256) (lf 14430134419) (lf 14430134419))) (node (node (lf 88520954929301) (lf 59930162520101) (lf 88520954929301) (lf 88520954929301)) (node (lf 96218878664867) (lf 811091) (lf 96218878664867) (lf 96218878664867)) (node (lf 1613893) (lf 1409068) (lf 1613893) (lf 1613893)) (node (lf 712786) (lf 138553766936676) (lf 712786) (lf 712786))) (node (node (lf 1810581) (lf 9076843046387410583718) (lf 1810581) (lf 1810581)) (node (lf 12550856883) (lf 16577781943) (lf 12550856883) (lf 12550856883)) (node (lf 6979977289) (lf 139648178307096) (lf 6979977289) (lf 6979977289)) (lf 6376104027)))))
set_option maxRecDepth 524288 in
private def p2464550 : Prog := (q (q (ReplayFast.packedGroup 6 0xdaa060c2ff0181129603384a489530104253c045000501de07f804b00ed129604b8084885f06fc0298039085e077a235c31108d5002617a80bf00121192002c0bf000a119408f44a3817e0482250c0bf0242036a24fc0bf0231127604d80950051126e09881508933025c01442c7858e0a0224bc22b054d05260a4843e882b02e420a401181660094008401d803a025c0394005802a02fc08c811f0916001401a806a80130a5c0044495802a114c0378035001a0352219c04100050a06140843304f9122e05f848b08c9124e14b8251087a119417c4491814e0fa20b5c16b032108a611482bb0821075e0b381d680470a5c128847d0012008a103c20705f1123e0b281d6872f04d40a842d581fe047a099c30101fe04ca0d3c1a705a90d46185844085bf08cc21642d985b6117a15cc3010265096e15c82bd0321067e155826682970f8409b83968117022c08d80a501d2052a03cc079033d038e12d80e2850f085c187401981660062004c351001109ce17e82d881c7041407141a1860206820efc301050d066e16f81de80330a6c0b48019033609ca06cc0bf05fe0362227c13b01fe046a1a8c29b06a109fe0ab832c81b30a5c13f403187f6113c01440238062008c06c414381fe02ec0a1811a84ef0a2c1618276850f06fc02981ea84cb0a1c1278264891b08cc21081db85b6076a045c11f0116046a0cec2ad015210d2094c129071505ce0e981d1033a05ca16cc0bb028e046a13cc2d904f1122e06b800701b51126080844889130bcc0ea434b8696077a00cc01902d20612243c2b10861066e0cd81b0890b0a9421842d385820b4a241c3b301e60e2a240c2ab0869030608080c1023d11fe08080028063035c01880d88343040c0d0447d8166100e05680028233100c08c4277846609dc16c833285530c1c154832083cf02a40f3447b85de0752090c0f701ea0fec014804d024111e602583f487df013c18081ef07dd11de16e832081870bfc06144758092000a239c04d00e1020e039808300dd11c605f82ff023511be01080dc84c30984190446d8696076a170c2ab086108ee10b823a854f011c0eb421384260c24191426185b209820f3c2e1020d0436053810c83c70a9c1838320800b001400680d882ff069c145817e821f078c0f3810f05ee023422742df85be09da235c25705f110e60b3843888d30ab41c1427f84a209fa233c1f703a5030e1fd811b023a030c21d40e381c60292232c1010206000a137c16504de0bcc0e9442584660cca1a5c2df04f108761a5821c863f0504212421b84360abc18f4463826a0cda230c1350639117e161833288bb0c3409a842086b70a7c165431d861a0d1a132c16104c9083e156829083470bbc0e8419f863a083a01bc1a3033e0752009c013006d0d6617b81d4869b0d641a6434f86b60d3a0c3c1f7030d10d61428434883f03fc20f445b87520a341cf445985ce09c2136c25104d9115e0948364868f0b0c19a40e7847a0d1a01ac03501cd0b86170826288ab014c08e43eb87d60e72229c01500e1113e18080550239113602781e283d3006c03541e383c60ba40f4423b807a08ea0dec23303790e961d283ad04660e8a21fc11d0236013420b441b8176046a1e2c28905260f121fdc13f027a00a21cdc0f707f505260a3814900510dfe0278070867b006c01b433b867a0b9419d4355836a077a1a8c019087d0c3e1828322847710ac084401f803e036a0dec305066d043e0f381e9037a08ea07dc0fb021d073e17481ce81d708ac0e84085823e04740758084843f0aac1924087861e0c4404383d3043e106c18a83ad05de0d441aa83e086a30c3c18a835107590d560b5835503a90d4e1a981d486a303f408380a906fd0226044807a83130d440c4429182c20a44133437f825e0e4202cc03d01220162111c2ed053609b20d0c053023d04ce027811c810f0c5418783ad01fa106c189831105e20bb4172844d007600f41bf8223025a0ef4193812f0722113c0798107029e029c054813102660f841cd827103420474040804b010d11460798152889f03cc0478152889b0c3c18a83eb0759112e03280d4889302e408d435581fa0d4e01d810886970d540c4834b06a5021e043807a82e30b641314009887a02cc06c826d04de067c0048170888f013c08f4445856208b2221c09b01ee0572220c2ab064110fe05980d8887b02cc0b7826e8877013401444398092074a0c3c01702ce061a21bc2c304660ce221ac24f04c510ce0bd829902ed10c61828320885f0224104823a885b06d40ee442b85ba0c8a214c16504d5109e16182d080ef01dc1f8434f869e0622212c2fd0239108e07e810a884308cc19b441f8176050c08c441d85e6074220dc3110626064220cc0db013e037220bc0bb0051105605680d8882702fc06c4411861e0cb2207c305056a0c82206c30b0645102e173826c8813059413744078172040408f4405817203521ffc0bb07fe04f4201c2eb0241100605c81010231039e0738085810a00a21ffc13d02310ff607a80bb01b50fee07a802887f3037406d809f01690fce179825507e6074a1fbc24f04c90fd60fb804300dd0fce021800287e306ec01c43ef836e079a1f6c251052e09f21f5c0fd02110fa607e8106843f087c1148190845b0c2c1904223844608b40c843e782ca073a1f2c0f3029d) (q (ReplayFast.packedGroup 6 0xdda0b9c48904e1059e01d810c817b02f4163409186460c2c1c183a7056a0c9202ec09100b9058e081845482a3064c10e414f85ba1102054c0a90521052e17e8448816f02dc052414980220da2041c16505361024041826e809301240eb4143801e000a09bc28d050a0f0a01ac3d9009e0df2008c03d002200d41f2812f825e0d7a09ac0bf05fe0bb41788447050104ce17f84a0800b0bfc00240fb85fa0522078c2ff0925001614b800481d70bfc251405182060142074c1f70871030604d81e880b30c0402c4035802204d409b80c10069021609a836280ab0154014401186e60214008803d807a016a008c137065e0304218848700220a9415583810732052c05880e3852e09b2060c131026a0302008c30f042a078c182821b002208f422f834f06ae0d5411a4085860a0212060c35d095604cc1b140758602111a028c05100ea00e204bc01b00e5024e0a8828d01810046197814d0386004202cc1bf00a60792008c01100b20dec1da83b1012608ec1dd409380b200441d8837b007a049c1f54085866a053c167843080b30db4008836900b20d72041c04907e501f607d8360802303ec0084035824e0e4a008c01106c100660218474802f05cc00781d280230dd41b68019002201f401a83bb07720c1400c8017076608cc22f407d8032020c00880e9003202141748097008e07440e98211044201f400a802102e605ac049804b022e108400180ad01c5024e16a8233012501f6174804703a201f40394097802203a40754085802203a400c80eb010a013404b801b01e1025e042804d008e01cc04b80f18052050c2104085808e01bc0368339002a119404240eb81d608cc0f040eb850e0f2a00ec3f508e9004600c8011003a00d601a81bc803b006407483b3046610b40ee83b103660072074c019002f0c0400b408b852e11f4209401180320044041c03501e20daa01ac0bf05fe013c0d0849f080e12540014017802e01040d34011802200d40938332806b0c041b5402f833a0e2a00ec04701d5004601780210022097400c8231034e08fc023822b092e04bc00e808300e607440d1841d02ce058c01482f70372000c05d8143087e0644045803501d203b405383f905460a0c152849702be099a11fc36b04661174093842d0741043e0ce8388805f00640bc802f024e0dac119845d070a116c23640118032043c008836e834f013c00b8407094d004601082310536105400181a7008a05ec00842318096010403741a78952005a087c01902f200bc08783d507ba09dc1e1410f825e00640bc802f0692043c023822b092e07440d181b9065a0adc0b5410f878a043c0d383a5079d069e093827708ba0e7a087c3c107ae120c16181a6805f013c08740178602013c087802f00de05e400b8464805f0c04027806f00da00bc042401980320dd20f5c28d069505a60ce839080ef0c3419a401980ee0db2008c169002200620efc28d03b70b0c0cd40c1866209ea049c30f07b101de0608077012608c411983b30602013c0f8840702f207ac0ef82f7082e000a049c0770126013c0f083b2812701dc06083b901260ec40f781f707660ebc0a8c28d08d9024e03b80c10772070c04983b303f6008421b81310802046405d846281270c0420380930262046408e80bb0206051600180ff802a01142174093818207c40bc8337061a0e7418080ff083e04cc0a28029080e0ce420b843280ef0b7c06083a9012601dc02783f103c20daa049c1f103ee0f2c1e783d104660c1422f407787520b7c060817903b607ec16a823307b2011c187823f072e05441d1813100ee024a16ac2db008e0ce420f8077012605140144093867210041de8093095d076e0ed823105a90ea61d4804f08fd0b6611982d903b911fe093842087e308cc1b542db85b60cdc09a81e107450b6e16d830d03ba0e8a1d4c2df075207c40fb83cb08ba049c1d043a9875208cc11880c102f20dac0edc30103d6101c17b84a903b50ea6060817905be0b540fd804704560ce409383a902060fc403a83bd02620cdc186848d07450ea60238339075201ac0478093072e0ef41d1813109190ea600a80030802101c09882e9066e0754186815f073e116c0be43398036025c03542d5860207bc20384a903b603fc16a83a085bf0ce41d481f105be0a1e14383d888c712a4217c06b0126126220bc04503b50e9616f83d686730ce409a812706c50ce61d481f101820ce41eb8233024e0e1219cc3a903e2049c19c846107490ef620b811886730b0c19c43a98182070c0fd804f07520104022847f0602047c05c80028753070c0fd804f02f2076c081810100060054035808f012e024c01480bb093604621c2c3a905ab0c3423141db809e0c0408f84a5085e02e425741bd876603c611981db05a9030607883b5077a03041d981bd073a0c3416a41bd81e20ef406080bf05fe03fc08d813107660ed409381bc818302fc17f804f03de07c40d0849f023e03041d883af000600240228015076e01ac01a80d5014e02bc1078384837b06f41dd40f186da0dd425880f108430dac199c45d06c50b5611980bf05fe108419981310582046c17a828081e30bfc05f80ff05aa046c0348131029e03c406a80a7020e0b74210836a896302fc17f804f0342127c08f80c1026203e40a88109011e00ec257c06b095b005400144ab86aa) (ReplayFast.packedGroup 6 0x60406a80b9012a03ec18f833d009600940014019805a055c15c80270032070c0fd828104fa00dc1e483c10512076a01bc2b9004e02d401b8431008a0ac4094404583be009a01bc35507b500660ad8027006e006403481cd01b9006601681570572009c00c81fb04fa024a00cc157080200640ab802d023a0ba420083ff00ce01ac00a8051000500de0ab815b005a009c01b80dd003601a421f840b0652024a01bc02d02ae0ae40338027006e011408e811901261164066827d00d6072c0fd4045806e00b40ab82b902b6019c013804b009a01a403180d5036602ec08b80a9077e07ec1e5828104da01141e940a983ea02a40e4827101860714176825301ce079c19f40c3840608e2054c16f000500de01681570572056c01382a5065209a4049804d00d2018c06a80bb022e090405481f501ce030c1778317063200dc0c840c385f20cfc0dc823881530f441df826d0641024e15c831f01ce07d41e983d1077e0f2c182804581260d1a016c02d008a035413c8113015201aa05ac3e3078e077c1ec40a9820212a204ac12d01cd01de0fc81cc808b0e6c04a802d009a01ac02282eb01ee0542016c103020212b2013c0bf01d6009c06a801500361194061402781d6009c00d80d30466030a013c0a9004e029c05f81f1016a08fc03a811f026205040258077015608540d382c1059a063c14f82a101fa042c016408b88460e9a016c1330506022c016822b02220b840a94111817a0f8a085c23f03e208ec090827e81fb070412b40bd866a05c4186846880ef02fc05a8075047e05040f8811f009604c4054809b004e04cc141808b014e03ac016826f0286000c006800b015e004c03981a5017a0b04166818d035e07d416880fd07c201dc1d340fd81fa0ab419a830d070503f61e483d3041e0e4205ec09b00e6022c05f81f104de04d4110824d03ae02f415f81af03ea091c121832d02660a0c045802d00ae08ac07cc0f90556098a07cc3e3006a0f441d5830d036a03f417140bd85e606640d581d503f502d6054809b0206040405a804f017902d608081030152026c05a8111017b03b403540b5820604040a180a90136022c075826f0462110c05a833d017a01cc076c00d000502f6031824703f606bc0cc8358815304cc141808b01d600b40f8826f01860fec17a8103020208c4026804f005202f40768099028603e4053810b00e6000c057817301ce07d411580a9070e0e7c22283c6815302a40b0819f07c508ae1ef83a7088a0e32054c2e1071e02a41e8417384fa07141ac81fa8217029c01d810a81db03ac133405581aa09e400d8250800b03640458139000a002411f8177003603b402a416f816605bc0b942238376000a10bc1ad0495064e0c9837881eb03d424e420d804207dc039416182be05841e981f502db0894153402d817e09d2015c02d005606120b3c29b081100c618083fb083600c20a9c35107590146025804106720144014415188ca0972045c0050096022a09cc1f102d9021e0a88152802300440968315073a124409c4011810e04e40b38315014e0fa400883a0840f036405f81a102ed05b605f8234827304b410382ed010e0c4c188831506060b940c882bb04e2088c071816d075e04e41a3813103be11241d981630005081e0b3808706260c4418a801103220e8415d846101c504e61ce81390729059e188831302d60bb40b3832704e1059e1158311062605ac177816703a9081610282068417082c10682f88123085c04841e983d2074c214414d829a115a054c2ad015101260fb804883f708f40fd422f847a08ba0d8c23d036106be11e81ae847308f411c424984920db2125c24b06d9027604e836c83db07b41b641f983f20db2122c24506d9090e121836c835706ac1b64247848e0db20d6c1ad06d908de11b836c844b08941b64227844e0db20fac1f506d90a161a0836c85030d0c1b6427d868a0db20f9c1f306d909ee0b281f707e509e624e80bb08960ffa13ac1f1089d025e04d8096827304e41a3426f84020084099426d851609e2133c09902b9071e1798270838b0cac0ae412185ee0ba40e281c7024201cc00d825d87f610fa090c2e905ee127404d813d087d020e0fb8082806702e42248121027a0fec20c849d005600cc19e4259893a01c212bc21503e2040417c401d803a05e41f741a3855a068a128c3fb02b9056615b8410820b05641cd80e1809a046205bc10501c202da05ec0bd06e1069e0d3837081c7038c1b8424184ea0d6a09ac13506e108fe238837081b303641b8408b81160dc211dc46b06e103ae0758370846b0fb41b8400980120dc2119c48b06e108c624f837081e303c41b8413382660dc2002c00506e1088614083708047008c1b840c381860dc210dc2c506e1085612c8370817f02fc1b8421185f60dc2104c29706e1080614c837083e30bfc1b841e9852a0dc20f3c2750595079613e837083bb09d416441d784ae0dc20e9c25106e105ee13a817a839b09d414e417984ea05e2072c021009e03941ff849c839307240e68072837b085c10f41b3815a1012033c49d00ce0ffa072c1f106fd02d6072800b0169054615881e306420c9416b830904820542037c20105c5007601081ef0602013c203801d00dd022610480888107020c14d843d0805069e04f8280821b0594086827083470a3c0f34193824a))) (q (ReplayFast.packedGroup 6 0x78c16e842b06420abc10e400d801a1032004c1b90012008c243837480770d9c01e8369044a00d40f983e7091e0bcc01d810d02120a9423b4035806a00e60d1836e806b0dbc097803506e500de1b4803d00fa0d741aa8000806b01740a782a9007a041c01a830905560c9410e8195002d00d6154832306420acc12f806f04390056184803d04260c8c0ff805b06d2078400a836a801b0034116403380a606dc10582050072072c02c40158076089400a403183460eda017c1650106010c0dd8466803703640bb81d90002006a003c0d90412074c078843d000d00b60d1812e805703cc043401f854a08dc00f402984b60d7a013c2bd06bd00960a6835e804704941af402185e603a413d4009846e01e2001c0030011007e079845107ca023c0988249067606941694007836e06ec111817708fa001a00ec0b106bd006e10380bf004500660e38352802f0aac1478260802b06dc0f681d080270a14114400f860e0c240c44003817e0804001400d832e0872004c1f1017e002408d400b850a089c208400784aa059a001c13f07f60e6c00f400186d6001c1b5804f0602101c001836b009e03fc1b5800d03de002c000814702920dd2006c00b001a023c24d8000801b002c1b5804f00e2114c010801b08ca01d405d80bf005202340bc844c80170dac027811901760c040b184070289001e0d080bb000d00060008364800f06fc0284001804e00540008021000e02b409b802700020084022804f00c20054067806500360fec0ae8007014602ac05680c7013600a413980d300660ba403480170016028407782c1014e066c00c826507a9002e1e583cd07a600dc1c44007802a0004022804b000e000a000c015002600040278301034201ac20380ec80030054005806d00960004076800b013201ca000c00d0016009c0bd801301360e6c00781c3002a000405080a3015a009400e802d012e04f413980ef03ba06340ba81b103050076009809b0736036c00a80ad01560034005806d0506009c053805f003a048c0988141019a02f40b44025802a02b4009809b0736024c06d400d8026026c1cd80db002a009c00680ad039a002c0068025013a01cc01883fb00fe085a012c00f0026026c1cd80db002a0274039806d0386048c056803b0506009c053805704fa0a04045824f01f1003600a800b013a01cc006806d0096000a005c0250016012c020806a804b005405680ab00ce004c04d839b01b6009c0e681f9003a04c40a0813b019a009421b8168803b11240ae82fd0129002e033801301360e6c06d800f004e005400180b3015e002c1fd807702ba04b407382fd089e0244115819d071d002e059800b03020732009c013002a02ec00e80b9009603b40164013801e070c00a80c5003a013c08a80b90096050c05d804d0052009c0bd8063093a057408b80c9024604b4009828103f6061401581a9005e063c18c81e7067e02240618080805f01ec11780808027057400a80e7048e000c005c00b002500760358015001a02e4219400f808e00d40078003009612a4035400f808e00741fe849d002a009c059800d001601ac016804d009e0e6c01480db002604542218247001e07ea00ec03507fa127400a8027003a0294024814300aa02cc006800b015e01ac054804d073600a406d8013022a045c221802f035e062c0c681990472079c23d833e805f027c01783d4813f07ac1c383c3079200de2078036806b005404f80350831026e09f80e080ab02940014049804e00740bd80a507fa12740fb818708e6000c1cd8418808f009c00a828300aa039414d817b001e01240fb8479008e060c0d2809b016a02dc0018015014e009c05580c1026204ec06580cd055a0e4405ec2c3017903361f0831d074d032e21a842707c10306221844901ce0cac0e740b787f606c40018199039e112204dc02701ca05ec0fb818308f202740d683fb006209140e7809a816b050417e809b8892000a023c4790536005406480d10506057c0a180a1016a011c0a0814a808f03940138015014e011c04d849d07f603bc160812307ee0f841ea83a7061a1092023c047041902d602380a88093015414d83cd002a029c013843509020ab41e8812b0711003e0bd800f001a02bc05a81f7009202a404b8183033206c205ac10f0799015600a80c9004e02dc06080b500a9030601381030096046418f813102760f4c18e83a0816f02dc0528055804e005402a8002816f009c00a80b581660732054c09d03ea01ca052c04b008601aa049c1cd004d01b61ff825880d70ffc24e806a80ab02b40e64045802a031c00d83fb023100d61cd815501c1005601a8015008a01540ae80b907f6045425480c0808b00d41cd8155009a100408c80cb095201aa01ac0f504f100c60ae847307350066010801b00620f0200ac019002a02ec01680b9095100b624e8097087601b200ac02d004e015c082807501aa008400a801b01f60fec21f811905ce012c0268029006a011400180b7014a0e8c06f844507150116013802d00ea041406b828301aa008400a801b01f60fec21f82e70232012c026802900ae00d40498045000602dc052839f01be11141c3409386960f6a01ac03507920f8c0bf827c806b00dc0968034806f00dc1e382d904f900de05a827704f900961ed831d07450066033802d02b6006401081f908de) (q (ReplayFast.packedGroup 4 0x7400b8015001d000e03e8003001b0044003400386ba01f40048003006200bc00c802d000e0084150848503e200a4019801b001a05da001c0030775007e001807c801b0034013401988620a94015400f804e064400f8018800b00140074007800e003a005c00b001d007600e800e806707a400740118022003a018c139001d00be104800e805b0364007402b81c6003a014c1d3001d009e0b5800e804311f4007401f804e003a00dc26b001d0066138800e8007003c001801a802f00640eb801f03c9003e01c8025007204bc010800906e6005c1b782ab037a087c190821905ba003c084834d007d00861b780210775005e1b7801703460092011c44506f1005e1b7802d004600241b7801706fa068c014401786e6005c01b4001800201f2014c2ab045a064a011c031004604bc1dd401786de07d40b6815f002d008e1b78021855608b4011839c803f086c1ba401984220dd200ac31906e9004e18d8374801b040c019400b804200ba004c00b00120f94006400b802a0064093800b010a0dd2005c05d007a0da41128035050a004c0058159003e064200cc00906e50056004800d825e0dca004c05d007a00ec00a8041020e029c01a8369044a0a4c004800d005200640af817c801b00f40154009807a0da411281fd03c6003400483628083) (ReplayFast.packedGroup 2 0x18289000e00041ae800906ca00140968372800b001401240078696000a002c123088a0d8a001c03700fa000c002800b000701f40068011001e0df4001807d000e004c0114011800601f4004800f003e0eec0038013088a0e72007c00300fa00a405f802f000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464550 : (runProg 5 (evenMask 217) (s2464550,get4 s2464550 0) p2464550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h26 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R u3 Z3897 3) u14 14)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2464550 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R u37 Z2281 37),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z700 78),Z2646,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u121 Z1276 121),(R u121 Z3041 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1861,Z4000,Z1861,Z1861⟩⟩,⟨⟨(R u84 Z187 84),(R u78 Z2362 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z843 65),(R u101 Z2740 101),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1392 u92 92),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u101 Z1938 101),Z4056,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u78 Z467 78),Z2450,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z958,Z2806,Z958,Z958⟩,⟨Z1586,Z3293,Z1586,Z1586⟩,⟨(R Z2112 u97 97),Z4106,(R Z2112 u97 97),(R Z2112 u97 97)⟩⟩,⟨⟨Z574,(R (R Z2562 u58 58) u178 178),Z574,Z574⟩,⟨Z1060,(R u57 Z2927 57),Z1060,Z1060⟩,⟨Z1726,(R u3 Z3905 3),Z1726,Z1726⟩,⟨(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),Z4157,(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z2317 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z746 71),(R u60 (R u56 Z2652 56) 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z3111 57),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z4008,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2372,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u26 Z882 26),Z2758,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R u94 Z3199 94),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨Z2050,Z4060,Z2050,Z2050⟩⟩,⟨⟨Z481,Z2485,Z481,Z481⟩,⟨(R u84 Z1000 84),(R (R Z2853 u103 103) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1598,(R (R Z3315 u120 120) u124 124),Z1598,Z1598⟩,⟨Z2154,Z4113,Z2154,Z2154⟩⟩,⟨⟨Z581,Z2568,Z581,Z581⟩,⟨(R u71 Z1169 71),(R u121 Z2937 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1754,(R u3 Z3921 3),Z1754,Z1754⟩,Z2221⟩⟩,⟨⟨⟨Z87,Z2329,Z87,Z87⟩,⟨Z777,(R u56 Z2659 56),Z777,Z777⟩,⟨Z1379,(R u121 Z3136 121),Z1379,Z1379⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4016,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨(R u71 Z366 71),Z2382,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z903 84),(R u56 Z2768 56),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1553,Z3231,Z1553,Z1553⟩,⟨(R (R Z2061 u103 103) u120 120),Z4070,(R (R Z2061 u103 103) u120 120),(R (R Z2061 u103 103) u120 120)⟩⟩,⟨⟨Z531,(R u121 Z2516 121),Z531,Z531⟩,⟨(R u84 Z1009 84),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3665,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2166 u122 122),Z4138,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩,⟨⟨(R Z597 u92 92),(R Z2592 u122 122),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1182,(R u121 Z2941 121),Z1182,Z1182⟩,⟨(R Z1760 u97 97),(R u3 Z3929 3),(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2258⟩⟩,⟨⟨⟨(R u84 Z183 84),Z2343,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u78 Z796 78),(R u84 Z2683 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1388 u92 92),(R u121 Z3143 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u101 Z1933 101),Z4045,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨Z436,(R Z2430 u103 103),Z436,Z436⟩,⟨(R u84 Z945 84),Z2786,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1566,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1566,Z1566⟩,⟨(R u121 Z2096 121),Z4074,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u121 Z2529 121),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u57 Z2923 57),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1641,Z3854,Z1641,Z1641⟩,⟨Z2170,Z4145,Z2170,Z2170⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1235,(R (R u121 Z2945 121) u122 122),Z1235,Z1235⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3944,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,Z2267⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u101 Z2304 101),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u71 Z736 71),Z2647,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 Z1277 121),Z3105,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1866,Z4001,Z1866,Z1866⟩⟩,⟨⟨(R Z189 u67 67),(R u78 Z2365 78),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u65 Z845 65),Z2748,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R u101 Z1939 101),Z4057,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z470,Z2472,Z470,Z470⟩,⟨Z961,(R u56 Z2811 56),Z961,Z961⟩,⟨Z1590,Z3300,Z1590,Z1590⟩,⟨Z2117,Z4108,Z2117,Z2117⟩⟩,⟨⟨Z576,(R (R Z2563 u58 58) u178 178),Z576,Z576⟩,⟨Z1067,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1067,Z1067⟩,⟨Z1749,(R u3 Z3907 3),Z1749,Z1749⟩,⟨Z2218,Z4167,Z2218,Z2218⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z2320 101),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z748 71),(R u56 Z2653 56),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u57 Z3112 57),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩,⟨(R u101 Z1891 101),Z4009,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u71 Z361 71),(R u78 Z2374 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z891 84),(R u56 Z2764 56),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u94 Z1541 94),(R u94 Z3200 94),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2052,Z4063,Z2052,Z2052⟩⟩,⟨⟨Z522,Z2487,Z522,Z522⟩,⟨(R u84 Z1002 84),(R (R Z2855 u103 103) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1603,Z3324,Z1603,Z1603⟩,⟨Z2158,Z4132,Z2158,Z2158⟩⟩,⟨⟨(R Z593 u92 92),(R Z2588 u122 122),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u71 Z1172 71),(R u121 Z2938 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1755,(R u3 Z3923 3),Z1755,Z1755⟩,Z2222⟩⟩,⟨⟨⟨(R u84 Z179 84),Z2332,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u78 Z785 78),(R u60 (R u56 Z2664 56) 60),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1381,(R u121 Z3137 121),Z1381,Z1381⟩,⟨(R u37 Z1907 37),Z4034,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u71 Z367 71),Z2388,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z906 84),Z2770,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1554,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1554,Z1554⟩,⟨Z2064,Z4071,Z2064,Z2064⟩⟩,⟨⟨Z535,(R u121 Z2519 121),Z535,Z535⟩,⟨(R u84 Z1012 84),(R (R (R u56 Z2883 56) u64 64) u184 184),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3666,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2167 u122 122),Z4139,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩,⟨⟨(R Z598 u92 92),(R Z2593 u122 122),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u56 Z1197 56),(R u121 Z2942 121),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z1761 u97 97),(R u3 Z3935 3),(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2260⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2346,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z801,(R u84 Z2689 84),Z801,Z801⟩,⟨(R Z1389 u92 92),(R u121 Z3144 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u101 Z1934 101),Z4049,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z440,(R Z2432 u103 103),Z440,Z440⟩,⟨(R u84 Z948 84),Z2796,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1580,Z3261,Z1580,Z1580⟩,⟨(R u121 Z2100 121),Z4077,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩,⟨⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R u121 Z2532 121),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u57 Z2924 57),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u94 Z1647 94),Z3868,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),Z4146,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R Z651 u69 69),(R (R (R (R Z2619 u19 19) u35 35) u59 59) u179 179),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u121 Z3036 121),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3945,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R Z2270 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u101 Z2313 101),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z739 71),(R u60 Z2649 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z1279 121),(R u57 Z3106 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1867,Z4002,Z1867,Z1867⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z2368 78),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z859,Z2753,Z859,Z859⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2011,Z4058,Z2011,Z2011⟩⟩,⟨⟨(R u78 Z477 78),Z2475,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z997 84),Z2843,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1591,Z3306,Z1591,Z1591⟩,⟨Z2144,Z4109,Z2144,Z2144⟩⟩,⟨⟨Z577,(R (R Z2565 u58 58) u178 178),Z577,Z577⟩,⟨(R u94 Z1119 94),(R u121 Z2935 121),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1752,(R u3 Z3909 3),Z1752,Z1752⟩,Z2219⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z2322 101),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z751 71),(R u60 Z2655 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z3118 57),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u101 Z1892 101),Z4011,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u71 Z364 71),(R u78 Z2375 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z894 84),(R u56 Z2766 56),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R Z3205 u122 122),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2055,Z4064,Z2055,Z2055⟩⟩,⟨⟨Z525,Z2488,Z525,Z525⟩,⟨(R u84 Z1006 84),(R (R Z2856 u103 103) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1606,Z3415,Z1606,Z1606⟩,⟨Z2161,Z4134,Z2161,Z2161⟩⟩,⟨⟨(R Z595 u92 92),(R Z2589 u122 122),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u71 Z1175 71),(R u121 Z2939 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1757,(R u3 Z3925 3),Z1757,Z1757⟩,Z2250⟩⟩,⟨⟨⟨(R u84 Z181 84),Z2335,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z790,Z2676,Z790,Z790⟩,⟨Z1384,(R u121 Z3138 121),Z1384,Z1384⟩,⟨(R u37 Z1910 37),Z4035,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2404 u15 15) u39 39),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z915 u90 90),Z2771,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1557,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1557,Z1557⟩,⟨(R u57 Z2067 57),Z4072,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z538,(R u121 Z2523 121),Z538,Z538⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u94 Z1634 94),Z3746,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2168 u122 122),Z4141,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩,⟨⟨(R u78 Z626 78),Z2594,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1213 84),(R u121 Z2943 121),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1763 u97 97),(R u3 Z3937 3),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2262⟩⟩,⟨⟨⟨Z185,(R Z2351 u14 14),Z185,Z185⟩,⟨Z803,(R (R Z2694 u120 120) u124 124),Z803,Z803⟩,⟨(R Z1390 u92 92),(R u121 Z3150 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u101 Z1936 101),Z4050,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u26 Z456 26),Z2435,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u84 Z950 84),Z2798,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1584,Z3262,Z1584,Z1584⟩,⟨(R u121 Z2102 121),Z4078,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z2541,(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u57 Z2925 57),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1657 u92 92),(R u3 Z3895 3),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z4153,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z2642,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u121 Z3038 121),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z3958,(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164)⟩,Z2276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u101 Z2316 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z742 71),Z2650,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z3110 57),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1868,Z4005,Z1868,Z1868⟩⟩,⟨⟨(R u71 Z321 71),(R u78 Z2371 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z864,(R u56 Z2755 56),Z864,Z864⟩,⟨(R u94 (R u78 Z1536 78) 94),(R u94 Z3193 94),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u56 Z2028 56),Z4059,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩,⟨⟨(R u78 Z479 78),Z2478,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z999 84),Z2850,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1597,(R (R Z3311 u120 120) u124 124),Z1597,Z1597⟩,⟨Z2150,Z4112,Z2150,Z2150⟩⟩,⟨⟨Z579,(R (R Z2567 u58 58) u178 178),Z579,Z579⟩,⟨(R u71 Z1163 71),(R u121 Z2936 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1753,(R u3 Z3915 3),Z1753,Z1753⟩,Z2220⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2325,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z758,(R u60 (R u56 Z2658 56) 60),Z758,Z758⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R u121 Z3132 121),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1901 101),Z4015,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u71 Z365 71),Z2376,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z902 84),(R u56 Z2767 56),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u94 (R u78 Z1546 78) 94),Z3211,(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨(R (R Z2058 u103 103) u120 120),Z4067,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩⟩,⟨⟨Z529,(R u57 Z2490 57),Z529,Z529⟩,⟨(R u84 Z1008 84),(R u56 Z2863 56),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3663,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2164 u122 122),Z4135,(R Z2164 u122 122),(R Z2164 u122 122)⟩⟩,⟨⟨(R Z596 u92 92),(R Z2591 u122 122),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1177,(R u121 Z2940 121),Z1177,Z1177⟩,⟨Z1758,(R u3 Z3927 3),Z1758,Z1758⟩,Z2253⟩⟩,⟨⟨⟨Z182,Z2341,Z182,Z182⟩,⟨(R u78 Z795 78),(R u84 Z2677 84),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1387,(R u121 Z3142 121),Z1387,Z1387⟩,⟨(R u37 Z1913 37),Z4044,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z386,Z2411,Z386,Z386⟩,⟨(R u84 Z944 84),Z2784,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1560,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1560,Z1560⟩,⟨(R u121 Z2093 121),Z4073,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z546,(R u121 Z2525 121),Z546,Z546⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R (R u56 Z2885 56) u64 64) u184 184),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u94 Z1636 94),Z3752,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2169 u122 122),Z4142,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z2615 u35 35) u59 59) u179 179),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1225 84),(R u121 Z2944 121),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3941,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,Z2264⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2361,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z840 65),(R u101 Z2729 101),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1391 u92 92),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u101 Z1937 101),Z4053,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u14 14),Z2439,(R (R (R Z462 u2 2) u9 9) u14 14),(R (R (R Z462 u2 2) u9 9) u14 14)⟩,⟨(R u84 Z952 84),(R Z2802 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1585,Z3263,Z1585,Z1585⟩,⟨(R u121 Z2106 121),Z4105,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z573,Z2548,Z573,Z573⟩,⟨Z1050,(R u57 Z2926 57),Z1050,Z1050⟩,⟨Z1712,(R u3 Z3901 3),Z1712,Z1712⟩,⟨(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),Z4156,(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z2644,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u121 Z1274 121),(R u121 Z3040 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),Z3959,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164),(R (R (R (R Z1843 u4 4) u35 35) u44 44) u164 164)⟩,(R u37 Z2278 37)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2464550 ok2464550)
