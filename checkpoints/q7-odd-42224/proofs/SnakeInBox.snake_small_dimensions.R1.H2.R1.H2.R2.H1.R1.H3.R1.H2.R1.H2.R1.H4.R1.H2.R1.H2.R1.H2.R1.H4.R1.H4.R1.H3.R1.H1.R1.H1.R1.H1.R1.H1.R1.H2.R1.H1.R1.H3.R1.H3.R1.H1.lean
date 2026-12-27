import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2296180 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522875) (lf 286725) (lf 286725)) (lf 35736342749213) (lf 1126002723126591642) (lf 53332690018385)) (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 95119098552483) (lf 140750441922720) (lf 8389501035)) (node (node (lf 46732801155093) (lf 98966515908636) (lf 46732801155093) (lf 46732801155093)) (lf 129205167022243) (lf 1695823) (lf 8389615707)) (node (node (lf 119307817394325) (lf 12482797626) (lf 119307817394325) (lf 119307817394325)) (lf 797232803100295312) (lf 1843417) (lf 3244303))) (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (lf 123705863954589) (lf 68723839311917) (lf 9445746397716005126304)) (node (node (lf 1433745) (lf 10201653272) (lf 1433745) (lf 1433745)) (lf 10846928735012479320070) (lf 14295801989) (lf 130307833036972)) (node (node (lf 99516071190661) (lf 102265856147496) (lf 99516071190661) (lf 99516071190661)) (lf 130303739076749) (lf 6107603027) (lf 14020088513050138345532)) (node (node (lf 120409073885339) (lf 15436611648) (lf 120409073885339) (lf 120409073885339)) (lf 12148170899) (lf 53332555817045) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3277151) (lf 13221666949) (lf 13221666949)) (lf 8265006124671624773776) (lf 34638576148511) (lf 1603340847951921188)) (node (node (lf 5436219409) (lf 1105987) (lf 5436219409) (lf 5436219409)) (lf 22542605918217) (lf 745551) (lf 1657385143260479536)) (node (node (lf 30238650343447) (lf 13087637548) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 12544200348022960848916) (lf 1720442135247568958)) (node (node (lf 88521223348365) (lf 1753167) (lf 88521223348365) (lf 88521223348365)) (lf 12148162724) (lf 105181121517887267174711324) (lf 3260711))) (node (node (node (lf 9740061023700435124228) (lf 3539301) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8338730055520019054755) (lf 860289795624386718) (lf 1908905)) (node (node (lf 10403094675) (lf 94568200896536) (lf 10403094675) (lf 10403094675)) (lf 1044931881915941000) (lf 5436448837) (lf 2056403)) (node (node (lf 18143619768341) (lf 14362771508) (lf 18143619768341) (lf 18143619768341)) (lf 26941055115281) (lf 999917878962077846) (lf 3326211)) (node (node (lf 6375596055) (lf 138553498501216) (lf 6375596055) (lf 6375596055)) (lf 100617260679318) (lf 9298167940976811344076) (lf 3522861)))) (node (node (node (node (lf 548899) (lf 3326269) (lf 548899) (lf 548899)) (lf 35736342732825) (lf 35738222026781) (lf 12986944728738600517712)) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (lf 95119098552453) (lf 565315) (lf 893005)) (node (node (lf 46732801122309) (lf 10469531676) (lf 46732801122309) (lf 46732801122309)) (lf 90673421238059478307651620) (lf 1712335) (lf 1007675)) (node (node (lf 972861642219094152) (lf 116560715481146) (lf 972861642219094152) (lf 972861642219094152)) (lf 3691421747) (lf 1794139) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (lf 88521223381137) (lf 68723570810909) (lf 876643)) (node (node (lf 1433759) (lf 11275395112) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 8486466157489704943750) (lf 7449960495)) (node (node (lf 117108525670533) (lf 11274936360) (lf 117108525670533) (lf 117108525670533)) (lf 1062944631225090188) (lf 14295916691) (lf 1153060609606910172)) (node (node (lf 981871590655615122) (lf 14227767363) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824099) (lf 51133398294557) (lf 3277083))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (lf 2617548835) (lf 4228309039) (lf 128108608643239)) (node (node (lf 11879456905) (lf 14227767303) (lf 11879456905) (lf 11879456905)) (lf 10920688686960707141640) (lf 12175328519692063703106) (lf 1007735)) (node (node (lf 100615582834835) (lf 14362705964) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 121510599237781) (lf 17249050817)) (node (node (lf 990879889489084564) (lf 1884239) (lf 990879889489084564) (lf 990879889489084564)) (lf 12148048020) (lf 121510733455517) (lf 3408169))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (lf 2751766563) (lf 35738356162593) (lf 7449960491)) (node (node (lf 12013756563) (lf 105563317338136) (lf 12013756563) (lf 12013756563)) (lf 32438613270563) (lf 6241755205) (lf 1728691)) (node (node (lf 48929945346057) (lf 102266795671606) (lf 48929945346057) (lf 48929945346057)) (lf 3288702993) (lf 14564384981) (lf 3514795)) (node (lf 10805829783) (lf 94902964506261946789871642) (lf 1826911) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (lf 53330676293661) (lf 68723570860085) (lf 12986944727638820388896)) (node (node (lf 139271) (lf 3359103) (lf 139271) (lf 139271)) (lf 810740302977712260) (lf 1630403) (lf 7315497005)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (lf 97318390292645) (lf 1712209) (lf 16980598971)) (node (node (lf 32437673631771) (lf 138550948364346) (lf 32437673631771) (lf 32437673631771)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3211543))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (lf 123705863938193) (lf 1564735) (lf 15504007331)) (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 127005875298467) (lf 14564253833) (lf 131407344681134)) (node (node (lf 7822122132367603810436) (lf 123156577386536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719399) (lf 8043744303020015894674) (lf 140754468831452)) (node (node (lf 85835946946058649289785356) (lf 15033172035) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 29140480991253) (lf 53332555767837) (lf 3490077))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (lf 6644129827) (lf 106115691405487) (lf 1044962122311188646)) (node (node (lf 14027202705) (lf 15033171975) (lf 14027202705) (lf 14027202705)) (lf 10920940892388331929608) (lf 1925325) (lf 1007715)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 16040583343) (lf 990909030104334484) (lf 3162371)) (node (node (lf 1302559) (lf 14363033684) (lf 1302559) (lf 1302559)) (lf 11437260579116744491030) (lf 123709890928797) (lf 3522857))) (node (node (node (lf 11342585993) (lf 3457393) (lf 11342585993) (lf 11342585993)) (lf 24741763391493) (lf 11806208975238779502624) (lf 15906726059)) (node (node (lf 46730922074131) (lf 13892780056) (lf 46730922074131) (lf 46730922074131)) (lf 10994736874783114616866) (lf 14027432133) (lf 17181769944)) (node (node (lf 10330320810210796666888) (lf 12214460470) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362477585) (lf 123709622509721) (lf 3211529)) (node (lf 12819095707) (lf 94905178124557991190806554) (lf 12913153249393756454942) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (lf 53330676293649) (lf 35738221977645) (lf 141302345474257)) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (lf 30239321546787) (lf 5704884293) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 138548935098396) (lf 117110136283283) (lf 117110136283283)) (lf 130303739125925) (lf 15101206733) (lf 2072701)) (node (node (lf 50031738707987) (lf 13893107776) (lf 50031738707987) (lf 50031738707987)) (lf 3959840787) (lf 14967070875) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3244381) (lf 10000375941) (lf 10000375941)) (lf 123708011454617) (lf 4362592311) (lf 7315726405)) (node (node (lf 3288473609) (lf 12483354682) (lf 3288473609) (lf 3288473609)) (lf 8486322024707362447494) (lf 1044953874094915720) (lf 7449747505)) (node (node (lf 7822230220957885309060) (lf 100067101294636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7449468967) (lf 51132995510293) (lf 7449862207)) (node (node (lf 88521223397525) (lf 16912449603) (lf 88521223397525) (lf 88521223397525)) (lf 1387141674136125460) (lf 68725718556749) (lf 3391779))) (node (node (node (lf 22541129293829) (lf 3391845) (lf 22541129293829) (lf 22541129293829)) (lf 15235063971) (lf 105015911309487) (lf 860201)) (node (node (lf 1812111379) (lf 16912449543) (lf 1812111379) (lf 1812111379)) (lf 792726454291169416) (lf 1925315) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 13087703092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416622121) (lf 122609976533143) (lf 3252619)) (node (node (lf 2080595991) (lf 15034138720) (lf 2080595991) (lf 2080595991)) (lf 11437512784544503480342) (lf 139103053717709) (lf 3309867))) (node (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 2751766533) (lf 141300197744801) (lf 1941613)) (node (node (lf 29139004497941) (lf 15436283928) (lf 29139004497941) (lf 29139004497941)) (lf 102815948431523) (lf 15906611405) (lf 17181769944)) (node (node (lf 10330573015638421438472) (lf 123157516910646) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751766697) (lf 15101272277) (lf 3195149)) (node (lf 14966841503) (lf 855786745484361882) (lf 1004422578034032798) (lf 3506487))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 548869) (lf 548869)) (lf 35736342749209) (lf 9224227823600260169882) (lf 53332690018337)) (node (node (lf 9887797121271134789636) (lf 3375485) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 99517145063587) (lf 1153027620231053472) (lf 7315742765)) (node (node (lf 29139004465157) (lf 100066027552796) (lf 29139004465157) (lf 29139004465157)) (lf 1053937981860438178) (lf 663631) (lf 8389615675)) (node (node (lf 720660063086346376) (lf 13087752250) (lf 720660063086346376) (lf 720660063086346376)) (lf 864788446912544912) (lf 15101272217) (lf 3260687))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (lf 106113677910169) (lf 68723839311901) (lf 9445746397715736690848)) (node (node (lf 1695889) (lf 10469212167) (lf 1695889) (lf 1695889)) (lf 96218610196643) (lf 117111747289221) (lf 138554371571884)) (node (node (lf 117108257235077) (lf 105564391079976) (lf 117108257235077) (lf 117108257235077)) (lf 792728653582860428) (lf 5704933395) (lf 1711436585126035516)) (node (node (lf 102815008776339) (lf 138551351017536) (lf 102815008776339) (lf 102815008776339)) (lf 12550856883) (lf 68725987057755) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3293535) (lf 13221798021) (lf 13221798021)) (lf 8265006124671624741008) (lf 4228341815) (lf 1603338648525766692)) (node (node (lf 82209907429036952849055752) (lf 1597575) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57727112241161) (lf 876623) (lf 1657385143260282928)) (node (node (lf 10256524826167014998022) (lf 11543371820) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819243183) (lf 12544200349672429617172) (lf 1720439936224313406)) (node (node (lf 121506840682645) (lf 1753295) (lf 121506840682645) (lf 121506840682645)) (lf 12148162708) (lf 139103322218715) (lf 3309863))) (node (node (node (lf 84122371432581) (lf 3359083) (lf 84122371432581) (lf 84122371432581)) (lf 1351717) (lf 1581121) (lf 1925227)) (node (node (lf 14161191059) (lf 98966247473176) (lf 14161191059) (lf 14161191059)) (lf 1400875) (lf 6241787981) (lf 2056371)) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (lf 3288703017) (lf 999917328870719638) (lf 3350935)) (node (node (lf 6375858207) (lf 16913318012) (lf 6375858207) (lf 6375858207)) (lf 104465886920854) (lf 9298167940976811344028) (lf 3457327)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528777241) (lf 68723839311931) (lf 12986944728738600517664)) (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (lf 99517145063557) (lf 680003) (lf 892973)) (node (node (lf 83417800140907063963435012) (lf 13087506460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 90673421184014633310388236) (lf 1695943) (lf 8255266875)) (node (node (lf 972865490711134344) (lf 14362820666) (lf 972865490711134344) (lf 972865490711134344)) (lf 3959857203) (lf 6376104027) (lf 3490065))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (lf 106113677893785) (lf 68723570745373) (lf 811043)) (node (node (lf 1695903) (lf 11543085063) (lf 1695903) (lf 1695903)) (lf 127005875314855) (lf 15637995717) (lf 909359)) (node (node (lf 117110136348821) (lf 13892911144) (lf 117110136348821) (lf 117110136348821)) (lf 1062946280693858444) (lf 14698602707) (lf 140754468946156)) (node (node (lf 981886983952621714) (lf 14228676692) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824083) (lf 68725718605853) (lf 3326235))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (lf 2885984291) (lf 4228309023) (lf 128108608413863)) (node (node (lf 14026940553) (lf 14228185172) (lf 14026940553) (lf 14026940553)) (lf 10920940892388331929636) (lf 1695949) (lf 974947)) (node (node (lf 118207768879251) (lf 123156845821996) (lf 118207768879251) (lf 118207768879251)) (lf 16040452267) (lf 990910679573217476) (lf 141304224555201)) (node (node (lf 990879889489084556) (lf 1884367) (lf 990879889489084556) (lf 990879889489084556)) (lf 1499191) (lf 139103053766813) (lf 3424553))) (node (node (node (lf 10268778629) (lf 3375473) (lf 10268778629) (lf 10268778629)) (lf 29140078338083) (lf 35738221944865) (lf 109412288176133265261609002)) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 58827831877675) (lf 7315497029) (lf 137454121795762)) (node (node (lf 18143619751945) (lf 105565330604086) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 14564384981) (lf 3547567)) (node (lf 12819112095) (lf 94905178124558541550665770) (lf 6510338139) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (lf 35736342700049) (lf 33539064438813) (lf 141302345490653)) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (lf 810742502000967812) (lf 1728707) (lf 8389501005)) (node (node (lf 117108257235091) (lf 14362574876) (lf 117108257235091) (lf 117108257235091)) (lf 97318390292621) (lf 6510223437) (lf 16846250171)) (node (node (lf 32437539397651) (lf 12885450816) (lf 32437539397651) (lf 32437539397651)) (lf 3691405347) (lf 14967087323) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (lf 123708011454621) (lf 35738356244535) (lf 15772442787)) (node (node (lf 1140957193) (lf 12214255623) (lf 1140957193) (lf 1140957193)) (lf 127005875364007) (lf 15637995657) (lf 131407076245678)) (node (node (lf 7822230220957885309074) (lf 15436415016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4228259887) (lf 1744981) (lf 8255299679)) (node (node (lf 85837127537679366701088780) (lf 15033983072) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33538661720085) (lf 68725987057741) (lf 3522845))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 87650737709102135901454371) (lf 106115691405471) (lf 1071984270166769830)) (node (node (lf 7674638256168252833928) (lf 15033491552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10920940892388331913224) (lf 1794255) (lf 1007699)) (node (node (lf 100615985488019) (lf 102266661453876) (lf 100615985488019) (lf 100615985488019)) (lf 8781505959783715651750) (lf 990910679573102740) (lf 3187075)) (node (node (lf 2214846487) (lf 123159530176596) (lf 2214846487) (lf 2214846487)) (lf 11437512784544503578662) (lf 139103322218701) (lf 3195179))) (node (node (node (lf 11342651529) (lf 3482023) (lf 11342651529) (lf 11342651529)) (lf 3020234789) (lf 1441187619047604256) (lf 16846282987)) (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (lf 10994736881380318609451) (lf 14832771277) (lf 2097384)) (node (node (lf 10330573015638421454868) (lf 13893025846) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 97318524526761) (lf 1777879) (lf 3227913)) (node (lf 14966579355) (lf 105015911276699) (lf 123710025162911) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (lf 87046200935750735069642768) (lf 35738221977629) (lf 141302345474209)) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (lf 30239724216359) (lf 5704818693) (lf 139104127393965)) (node (node (lf 86321931657349) (lf 94569274638376) (lf 86321931657349) (lf 86321931657349)) (lf 130303739125901) (lf 15101206673) (lf 1711436586065690716)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282405043) (lf 14698569883) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3277149) (lf 11074117765) (lf 11074117765)) (lf 123708011454609) (lf 4362592303) (lf 7046996005)) (node (node (lf 5435957257) (lf 12885426183) (lf 5435957257) (lf 5435957257)) (lf 8486322024707295297670) (lf 1044953874766020744) (lf 7315529777)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 12544200349672429731908) (lf 1720442135784570974)) (node (node (lf 121506840682651) (lf 16913031292) (lf 121506840682651) (lf 121506840682651)) (lf 1387137825643986964) (lf 51132995575837) (lf 3424547))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (lf 11476983971) (lf 105015911309471) (lf 1908967)) (node (node (lf 3422724115) (lf 16912539772) (lf 3422724115) (lf 3422724115)) (lf 1044931881915957412) (lf 1925339) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 12080242740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3288719401) (lf 999917878962176198) (lf 3260675)) (node (node (lf 4228112411) (lf 1884374) (lf 4228112411) (lf 4228112411)) (lf 855784546461073558) (lf 121510330736797) (lf 3326251))) (node (node (node (lf 24740957888517) (lf 3252619) (lf 24740957888517) (lf 24740957888517)) (lf 29140078338053) (lf 141300197630113) (lf 893035)) (node (node (lf 46731190542357) (lf 138548666662936) (lf 46731190542357) (lf 46731190542357)) (lf 129204227498147) (lf 14832738445) (lf 2056315)) (node (node (lf 88520954929301) (lf 15436529718) (lf 88520954929301) (lf 88520954929301)) (lf 97318390276241) (lf 1777877) (lf 3244301)) (node (lf 8191210140627843104918) (lf 1126004372998078634) (lf 1843297) (lf 3522871))))) (node (node (node (node (node (lf 286739) (lf 3195197) (lf 286739) (lf 286739)) (lf 53328528793625) (lf 35738222026805) (lf 53332689952801)) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 99517413499043) (lf 140750441808032) (lf 68726792478765)) (node (node (lf 46731190509573) (lf 102265050841116) (lf 46731190509573) (lf 46731190509573)) (lf 1417261) (lf 778319) (lf 1007723)) (node (node (lf 7969714099905612644488) (lf 12482895930) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864788446912512144) (lf 15101272217) (lf 3293455))) (node (node (node (lf 2483101701) (lf 3260747) (lf 2483101701) (lf 2483101701)) (lf 123705863954585) (lf 33538661785629) (lf 9445746396616225063072)) (node (node (lf 1302663) (lf 10470088732) (lf 1302663) (lf 1302663)) (lf 100616656707747) (lf 954875284410613892) (lf 1957999)) (node (node (lf 117110136316053) (lf 11274838056) (lf 117110136316053) (lf 117110136316053)) (lf 1062946280693907620) (lf 14430150867) (lf 141304224768221)) (node (node (lf 120409073868947) (lf 1695811) (lf 120409073868947) (lf 120409073868947)) (lf 12282388643) (lf 53332555816989) (lf 3195163))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 8265006124671490523280) (lf 4228341807) (lf 1603340847549022244)) (node (node (lf 10805715085) (lf 1695751) (lf 10805715085) (lf 10805715085)) (lf 26940786647049) (lf 745539) (lf 1657385142991847472)) (node (node (lf 10256632915856606773254) (lf 13892943916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16040468655) (lf 121510330785989) (lf 14093861976347205419070)) (node (node (lf 121506572181645) (lf 15033172047) (lf 121506572181645) (lf 121506572181645)) (lf 99517749035156) (lf 123709890977949) (lf 3326247))) (node (node (node (lf 92918464454789) (lf 3391851) (lf 92918464454789) (lf 92918464454789)) (lf 24741763391523) (lf 35738356260913) (lf 7449976939)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 32438747504683) (lf 7315529805) (lf 1859795)) (node (node (lf 18143619768329) (lf 15436513332) (lf 18143619768329) (lf 18143619768329)) (lf 35737416605713) (lf 1777753) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 855784546461073558) (lf 9298167940976811278492) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (lf 35736342732817) (lf 33539064504365) (lf 12986944728738600452128)) (node (node (lf 774704907479523460) (lf 3506557) (lf 774704907479523460) (lf 774704907479523460)) (lf 99517413499013) (lf 811075) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 10469629980) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 90673421238057828838834188) (lf 1827023) (lf 16980599019)) (node (node (lf 972865490711117960) (lf 123157785346106) (lf 972865490711117960) (lf 972865490711117960)) (lf 3557187619) (lf 6376087579) (lf 3178773))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (lf 123705863938201) (lf 95509714816837451367415836) (lf 7181459491)) (node (node (lf 1695919) (lf 11543830572) (lf 1695919) (lf 1695919)) (lf 100617059360931) (lf 13356277897) (lf 7449960495)) (node (node (lf 117110136283269) (lf 116559507521576) (lf 117110136283269) (lf 117110136283269)) (lf 1433647) (lf 14430134419) (lf 140754468946140)) (node (node (lf 1286173) (lf 1753155) (lf 1286173) (lf 1286173)) (lf 1482805) (lf 53332555767885) (lf 3391773))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 2886000675) (lf 96111964126363120197550110) (lf 1071984270166999238)) (node (node (lf 11879587985) (lf 1753095) (lf 11879587985) (lf 11879587985)) (lf 89464347790445215167578120) (lf 1679555) (lf 974931)) (node (node (lf 100615985504407) (lf 15436447788) (lf 100615985504407) (lf 100615985504407)) (lf 12819226791) (lf 990910679573217428) (lf 17248821441)) (node (node (lf 990878240020267148) (lf 16912449615) (lf 990878240020267148) (lf 990878240020267148)) (lf 30239992635415) (lf 123709890928845) (lf 3457321))) (node (node (node (lf 92919001391241) (lf 3408241) (lf 92919001391241) (lf 92919001391241)) (lf 3557072931) (lf 1441187619047702576) (lf 16040960235)) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (lf 58827831861283) (lf 5167947789) (lf 974903)) (node (node (lf 48929945329673) (lf 12214362166) (lf 48929945329673) (lf 48929945329673)) (lf 4362477609) (lf 119311441764505) (lf 3383707)) (node (lf 14966595743) (lf 94905178124558541550665754) (lf 6510338079) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 68723570860077) (lf 141302345490593)) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (lf 1368103) (lf 1859779) (lf 8389500973)) (node (node (lf 99516339626131) (lf 123155772080156) (lf 99516339626131) (lf 99516339626131)) (lf 130304007577771) (lf 6510223377) (lf 16846119099)) (node (node (lf 50029725442067) (lf 13087801408) (lf 50029725442067) (lf 50029725442067)) (lf 3691405331) (lf 14832853147) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (lf 106113677861009) (lf 35738356244511) (lf 1053968771877191842)) (node (node (lf 5435957261) (lf 12214919222) (lf 5435957261) (lf 5435957261)) (lf 6715398561535624495238) (lf 1044953874766020804) (lf 7449976913)) (node (node (lf 7822230218758660702340) (lf 138549740404776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449485359) (lf 51132995624981) (lf 7986864191)) (node (node (lf 85837127663781805736280084) (lf 1884227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11363464594523139899412) (lf 53332555702301) (lf 3522847))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (lf 11208532131) (lf 106115691372719) (lf 1071983720075411622)) (node (node (lf 1204243) (lf 1884167) (lf 1204243) (lf 1204243)) (lf 128104447402149) (lf 1925327) (lf 1007667)) (node (node (lf 118209782145171) (lf 105565196386356) (lf 118209782145171) (lf 118209782145171)) (lf 1450033) (lf 119311441649815) (lf 3195139)) (node (node (lf 4228128799) (lf 15436775508) (lf 4228128799) (lf 4228128799)) (lf 11437512784544503578646) (lf 123709890863261) (lf 3244331))) (node (node (node (lf 6198790635083801870468) (lf 3539313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 29139809902597) (lf 1441187618913386528) (lf 15772442795)) (node (node (lf 46732801122323) (lf 14362542104) (lf 46732801122323) (lf 46732801122323)) (lf 10994736881380318601250) (lf 15906513101) (lf 2097368)) (node (node (lf 10330573011789929414664) (lf 116560447045686) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751783085) (lf 14564384921) (lf 3326217)) (node (lf 12819095703) (lf 105015911211163) (lf 122610245099679) (lf 3424567)))) (node (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (lf 88521357631641) (lf 68723839311925) (lf 141302345375905)) (node (node (lf 9961593105864873607174) (lf 3539327) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 30239724199971) (lf 11953868503918561476612) (lf 138554371817676)) (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 97318390243469) (lf 1008921229322190992) (lf 1711436586065690684)) (node (node (lf 102815008792731) (lf 14362869824) (lf 102815008792731) (lf 102815008792731)) (lf 12550840499) (lf 9224371956933029675162) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3342685) (lf 13221601413) (lf 13221601413)) (lf 8264866511433774596240) (lf 4362592287) (lf 7315431461)) (node (node (lf 3288604689) (lf 12886007872) (lf 3288604689) (lf 3288604689)) (lf 1384489) (lf 1044953874766004360) (lf 7047094321)) (node (node (lf 17044108140563) (lf 105564659515436) (lf 17044108140563) (lf 17044108140563)) (lf 91277957943850287122169894) (lf 12544200349672429731860) (lf 1720442135784570942)) (node (node (lf 86322065875085) (lf 14227767375) (lf 86322065875085) (lf 86322065875085)) (lf 11363464594523139899412) (lf 68725718556701) (lf 3211559))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (lf 15235080355) (lf 864796144299262110) (lf 15638257833)) (node (node (lf 1812127763) (lf 85772107743256) (lf 1812127763) (lf 1812127763)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 13651140118577370775602)) (node (node (lf 7896026205551422750854) (lf 13893009460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362477615) (lf 999917878962176150) (lf 3285391)) (node (node (lf 6375596059) (lf 16913186940) (lf 6375596059) (lf 6375596059)) (lf 104465887019174) (lf 139103053717661) (lf 3391789))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (lf 3557138469) (lf 106115624206496) (lf 8389501035)) (node (node (lf 29138736029701) (lf 92369446043676) (lf 29138736029701) (lf 29138736029701)) (lf 129205167038635) (lf 15906480269) (lf 1024123)) (node (node (lf 84122774184073) (lf 138550679928886) (lf 84122774184073) (lf 84122774184073)) (lf 106114751766673) (lf 14564368537) (lf 3162383)) (node (lf 1318945) (lf 1126004372998078618) (lf 53332690051153) (lf 3359035))))) (node (node (node (node (node (lf 548883) (lf 3277117) (lf 548883) (lf 548883)) (lf 53330676293663) (lf 35738222026797) (lf 53332287299617)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 99517413531813) (lf 1597507) (lf 1024109)) (node (node (lf 46732801187861) (lf 105563585773596) (lf 46732801187861) (lf 46732801187861)) (lf 90671650296583557193433100) (lf 909391) (lf 1007707)) (node (node (lf 972865490711134356) (lf 13893058618) (lf 972865490711134356) (lf 972865490711134356)) (lf 1466419) (lf 1777817) (lf 3326223))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (lf 123708011454623) (lf 68723570810925) (lf 1859683)) (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 127004935774371) (lf 15503909063) (lf 909419)) (node (node (lf 99516339626117) (lf 13087604776) (lf 99516339626117) (lf 99516339626117)) (lf 1062946280693907596) (lf 14698586323) (lf 141304224653533)) (node (node (lf 837756402579759250) (lf 1695939) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282388627) (lf 68725718605909) (lf 3244315))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (lf 1335331) (lf 4228341791) (lf 1603340847951675428)) (node (node (lf 10805715081) (lf 1695879) (lf 10805715081) (lf 10805715081)) (lf 57727112224777) (lf 876635) (lf 1657384043480219696)) (node (node (lf 87421443301523) (lf 116559775957036) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 117112149942421) (lf 17249050849)) (node (node (lf 720662262378037388) (lf 15034081376) (lf 720662262378037388) (lf 720662262378037388)) (lf 99517749035156) (lf 139103053766869) (lf 3375401))) (node (node (node (lf 9731907717) (lf 3457387) (lf 9731907717) (lf 9731907717)) (lf 29139809902627) (lf 35738356260897) (lf 7315742763)) (node (node (lf 14161207443) (lf 102264782405656) (lf 14161207443) (lf 14161207443)) (lf 58827026571307) (lf 5436448781) (lf 1859763)) (node (node (lf 48930482233367) (lf 138550545711156) (lf 48930482233367) (lf 48930482233367)) (lf 4362477613) (lf 53332287332377) (lf 3482023)) (node (lf 10805829787) (lf 1531963) (lf 9298167940976408625308) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (lf 53328528777233) (lf 33539064504349) (lf 12986944728738332016672)) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 774711505958748292) (lf 1614019) (lf 8389500973)) (node (node (lf 86321931657363) (lf 13892812828) (lf 86321931657363) (lf 86321931657363)) (lf 90673421238059478307602444) (lf 1958095) (lf 16980599003)) (node (node (lf 1269787) (lf 15436562490) (lf 1269787) (lf 1269787)) (lf 3557187603) (lf 8255135771) (lf 3195157))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (lf 106113677893777) (lf 95509714830349899516968988) (lf 15772475619)) (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 127005338427555) (lf 15638077639) (lf 131407344877774)) (node (node (lf 6641530511650192507012) (lf 14362673192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719403) (lf 14698569875) (lf 139105000063196)) (node (node (lf 18143888236557) (lf 1753283) (lf 18143888236557) (lf 18143888236557)) (lf 33538661834789) (lf 68725987057749) (lf 3440925))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (lf 6644097059) (lf 106115691405495) (lf 1071984270166999206)) (node (node (lf 14027071633) (lf 1753223) (lf 14027071633) (lf 14027071633)) (lf 10920940888539839889416) (lf 1794253) (lf 974899)) (node (node (lf 118208171548823) (lf 138550008840236) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 972894631594852500) (lf 141304157438144)) (node (node (lf 990879889489035404) (lf 16913129596) (lf 990879889489035404) (lf 990879889489035404)) (lf 34638307581975) (lf 139103322218709) (lf 3506473))) (node (node (node (lf 10268844169) (lf 3441009) (lf 10268844169) (lf 10268844169)) (lf 29140078370853) (lf 1441187619047702560) (lf 15906726115)) (node (node (lf 29138736029715) (lf 10201194520) (lf 29138736029715) (lf 29138736029715)) (lf 10994520702001000833058) (lf 7315628109) (lf 17248887001)) (node (node (lf 48930482233353) (lf 13087719478) (lf 48930482233353) (lf 48930482233353)) (lf 3288670225) (lf 15101272279) (lf 3178761)) (node (lf 10671579287) (lf 94905178124558541550600218) (lf 6376087583) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 68723570860061) (lf 123709890961569)) (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 25841275035683) (lf 1613893) (lf 7315497005)) (node (node (lf 117108525670547) (lf 15436316700) (lf 117108525670547) (lf 117108525670547)) (lf 95119232770189) (lf 12396644407632502292496) (lf 1135045110511911098)) (node (node (lf 50031738724379) (lf 12885549120) (lf 50031738724379) (lf 50031738724379)) (lf 3959840803) (lf 14967070931) (lf 3326231))) (node (node (node (lf 13221568645) (lf 3490139) (lf 13221568645) (lf 13221568645)) (lf 123705863905425) (lf 4362592315) (lf 6644342821)) (node (node (lf 2214731785) (lf 12482723847) (lf 2214731785) (lf 2214731785)) (lf 8486285992611741450374) (lf 972891882010476680) (lf 7449944145)) (node (node (lf 7822230220957683957892) (lf 98967589650476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7449468971) (lf 48933972254741) (lf 7986733119)) (node (node (lf 85837127663781805736230924) (lf 1884355) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1387141674136125476) (lf 68725987057693) (lf 3178785))) (node (node (node (lf 13745036271621) (lf 3375461) (lf 13745036271621) (lf 13745036271621)) (lf 11476967587) (lf 106115691372703) (lf 1908841)) (node (node (lf 1543675923) (lf 1884295) (lf 1543675923) (lf 1543675923)) (lf 128104984289445) (lf 1794243) (lf 811091)) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (lf 26941189365801) (lf 118211661586583) (lf 3227907)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 11437512780695877238806) (lf 139103322218653) (lf 3260715))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (lf 3557105701) (lf 141300197744817) (lf 9224444023324234498218)) (node (node (lf 15944596496389) (lf 123155503644696) (lf 15944596496389) (lf 15944596496389)) (lf 102816082665643) (lf 15906480325) (lf 1900760)) (node (node (lf 10330573015638421454856) (lf 14362787894) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 106114751783081) (lf 15101272277) (lf 3178765)) (node (lf 14966579351) (lf 138001528610971) (lf 1008928926708908190) (lf 3473719)))) (node (node (node (node (lf 873787397950718084) (lf 3227973) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677910173) (lf 35738221912093) (lf 8302034753247350751392)) (node (node (lf 1302673) (lf 10200743943) (lf 1302673) (lf 1302673)) (lf 10846892702916925472774) (lf 14295867589) (lf 138554371817644)) (node (node (lf 117108525703317) (lf 100066832859176) (lf 117108525703317) (lf 117108525703317)) (lf 130304007577765) (lf 1728595) (lf 1711436586065559612)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 12148170915) (lf 1810525) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3211615) (lf 11074183301) (lf 11074183301)) (lf 8265006124671624773784) (lf 34638576148527) (lf 1603340847951921220)) (node (node (lf 5436088337) (lf 1597447) (lf 5436088337) (lf 5436088337)) (lf 26940786663461) (lf 647245) (lf 1657385143260479568)) (node (node (lf 30238247673875) (lf 11543273516) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 12544182333624451366932) (lf 1720442135784439870)) (node (node (lf 121506572230805) (lf 14228774996) (lf 121506572230805) (lf 121506572230805)) (lf 1387141674136010772) (lf 105181121531399715726917660) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15235113123) (lf 864796144030826654) (lf 15638257833)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 1044931881915957384) (lf 1679437) (lf 2056419)) (node (node (lf 1253401) (lf 116560312827956) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 972895731106496662) (lf 3293443)) (node (node (lf 4228112407) (lf 15436873824) (lf 4228112407) (lf 4228112407)) (lf 104465887019158) (lf 139103053652125) (lf 3457325))) (node (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3557072901) (lf 140750441922736) (lf 7315742765)) (node (node (lf 46730922074117) (lf 94568469331996) (lf 46730922074117) (lf 46730922074117)) (lf 102816082649251) (lf 8707854109071898083468) (lf 8389615723)) (node (node (lf 119307280507029) (lf 105565599039546) (lf 119307280507029) (lf 119307280507029)) (lf 106114751733905) (lf 14564368537) (lf 3211535)) (node (lf 18144022470681) (lf 1126004372998013082) (lf 53332690051105) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p2296180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e161dc8b83944a14f25c0c7030b6e1c7a413c82709912de62b3810116f12dfe1ce83c696fb1d3c37a4b7b84ee289e32c82d28fcf159c08085af02f2289c3f34b7982f228a41dc4b778cf21cba5bac38b080a0ee25b9c38907ad2dc629285690a992a261f083df069a2a225b7c71315f92a8e2088aa296db1ba41e34b6b909a18425b4c6d50db21c845b3c85d0c812d962c3866100e612e25b1c5af0a792d8625d865300aa2d325afc6d30a792d761c4882896b7050409f89f69617102c5854b5984ee28461c483ba905b104450847e78fce20b45abc3bb150f1b6c29e47cd950e1f325aac72116a72b7c29e4b518e9a2d3e2b786f4969b0a541684b4b8e3a2914363445388a606741fc4b4986fa0dd40574b478416184254fc71b10bb2a7c42e4b458af21d3437a47a38d0e1c723cec87d0f391dae3b587a28eff1dfc04e4b43824a0f0a5a0c12b07852cfe32d86f0967b161c37a47678ece1f3259dc2ab07b92ce63a486f2966f037c1e147cb90fa1f2a526ca4d0c212cd6169847313f727ec3e54b3388122cca411c82309912cce104846e966305e43e688730f3d2cbe0a8855e965b159c10b8172962f039458b4b2b8aea1bda594c6430dae14fa593c5750de92c962c286f496471d243984b2182a20f7a58fc1010a7d2c7615283dc963709c41694825880e11b23aec4c90eba209258cc29b087e0f4a58bc1ef03551e8642987a0962b27ec3ce4b11881a2c42589c2fd06512c461c58a1c846f0e6c1f04225844a08da587c15107c12c3632d8244958b1c0c22186ed158a1c72585c70308661c74584ca0708d92c1e024804b07ad2c1632086d10e39299e36a86cf14cd2c0e1fd83f90e2a07bc0d44b01842e293c38e4aff82020efa57ec3a3089e0ff2414c427076d1d4e07085950351145e04e877d0ea620a428b480b8f0621a4405478d819a02ba086c00b021a1d4443f878c95f705340574af9887211b257bca1515d9224644888930fc919ce33986ea95eb048c2a74af3871610141db4af191021d52577c3710a2a1b1a576c6fd0e392bae1c58411077a2ba650a871c95cf21f4444434b8cda1ac41a8834b07f509162538aa90dca194211fc23f013e09123a1c0b9016e11ca0f9c1f30b3217da3a0c7430d921d02572c70907d52b8e36786d50e7d27ce36886d50c8627cc1db4ae1869e0d1416f4adf911220be43e882e95bb1bb422183d495b71b5438f4a9780b202bc3d8c19d08b60ff202cc2f70f61015e02c8a9700ae2b6646f858714f61bda56bc4a70ac5208641084c88f6311641fd47698ed21ec255ec66115792b561cd83c295a70be42004ad1823e2b3e2ee85250a992b363cb84c90ec71d8c4134a8f88a22a3a55bc3fd080207ac55b4acb86e602ba37cc6610df12b26372854c958f1064202893a958b1cfc51f8882958716bc3084ac1889e0f7a55fca250a7d2a5e54b866100ae2af654e86f69577107447d4ab9883210744a74ab7869202ba55aca7108e92ace49a8ab18e921bd2557c285078d1eb644387ac955b11d4555ca71077d2aa6253855e954f1bf4552c6950e392a8e381871e954315ec37b4a85861e2a1438e4a9f90e6222a54ec57311e92a6e15283a507c12a663f783ba952f161c54ac6610ded2a4e00f8a91891e124425c4a8f88a602ba546c2a908aa0f8a1edc2a5074a0f6a545c343151307ac0574a878ece1faa3d9c76b0f652a1644587df90e61f7a1bbc377015d2166443885895070a0c1e04a81873e0f0253fc39f050a0f0253ec4bb097213c42524a7b8cb624ca53cc5870ded29de253865094eb1e443d2c8810f491f7644387dc94e70e8408883c29417282c42c4a7193d22042537c7910fa722043e94a6d94161eb2535c39d07811be62c386f8935726ac00f485b90fa216a4c1c9831172007a3ebc7a910d21f5a534c9550e92259a3e0c8690f81299e516846c94cb28fc4244a6387420f0a530c3d714bf27fc3e34a5d8ad61bd252dc4430e7d29660b987f18fe2224c3cc4a57813a13243bf88811041295626d85e494a70f741f081f502b51db63f8876d101e11ba528c5d10a99293e5038474949b205c428c85310a1292e2bf86f69493182c442c885110e212a523c5250abd2916502886c948728fc4354a41874204641e14a2d8e7a28b444847fb8ed61fea51fc893112128f609683c894770e6c1ef4a398e221baa51bc20908e928d644b87f590fa1fd2519c39b05560f7432886530c5e0d443584a318ad61bda517c5270dd528b6449880e8fdf1dac3f74a2b8a4a156a514c7e7144f221c3cd4a2594261fb2511c5bd0e3d08de11b80ae90ef21dc36e4a21813a01843be887f0edd287e09583c68f0f02743b18786943b09bc1db4a1b84fa0eda15dc25b057508ee113823b015d286607683c2942f09dc1db4a158eca2222509c769106128461c583b8941f01540694a09842e2822506ca0708dd282e4438810941311bc38f8a07902228164438884940715fc37a4a01901e27fe44987f093fb003c00c828e93f721f440949f9836e06d403d8193032227de005809d0eaa22043bf475980161d5e3ac875693eb19044f9c7eb13e321cc42e49ef87120ee240cc76b103127b6443882c93d7002c264875710f6208a3b2c7650fd127a644387e693cf0fd419342218462088405744d989b2007a2dac5130b6a18424f2c36708d9) (q (ReplayFast.packedGroup 6 0x3ec1af847510261e740bc805d00b6011c0b9881113da203c3fe89ff17ee26e44e6899107d20e445f94bf781f608241af847510261e740b9817900ba016c023881113da1f7440789ff04a62fdc1c9829917b12fde4c28981027e0d7c07d8a970eb20a6c5ec86db0a7a16ec2d4882304e60b9c341830884a7082407d835f08ea204c3ce817900ba016c0b9881710a220444f6880f0ffa27fc1c88bd717ee0a6413282e907a61b2c1294bf7828204fc3858aeb0e8e1bc432d89c9136a2a5a385c0fb0b6218442a1850309122a5a2c7c409083e24ea1f4c13f01f60e443b08a9705ca0fa41f5858f0da61c2c29e85bb104d2fd658a817897e70a6413282e907a62fc6365878497df1d1c31286f10a222fb632b868b0d8d2f765ee895e97d71d24230c481090a0d0c230809f07012fa62b989d097cf27544e88be58dda2b741e98be382762f8614a8b0c97bb2f7400c83a1051e0f025efc13b15b92f760988845073e0f0a5edc29517b31bb41e94bd787220a6c1728bd587a61b241f54bd3925224944fb4bd1810a0c8a5d7c6e10a992d6e1368aeb9362271446889f693770d744dbc67d14ad26ce1d18281054a0f841ee814d08b202bc036837b05b126be227847d169205345e749ab86f211f24d3c2f90ec600724cac3ab175e006a28dc51b01a525be1c488a9077227a43f949598e2a16724a0c3ab0752135a493c49f0a32173427f490b871a0e3c3ac437d833a116c1fc41a386ea0df44764147875614a40a381a301d523b654780af033a0fe2465c5950e2a06960d288c787521002461c6e10a9d23060c681830ada057245fc6e90aa122a61c483d491270e241e941a58e2a135c0d28887875610020d2c1a509ad220600d884490ff1ba41d4887d891e154243dc7590d26208a43cc01b10c521ce3818aea803f234c00f486991b621a2433c8a110cd219645a886490c722f443148539162214a422c8cb1355210e4678844906f235c4214835914a20da410c8a910692036456882089bb231c26e4045808a2032248c0530921121e460848690e30d445ad42bb80a20aea254c50b0951206e463881a89bb230c26e401d803a1372009c01309b9006e00d84dc803f26cc00f48699376007a433c8ed003d21964b7801e90c7265400f485392b2007a422c9af003d210e4db801e906f242c00f4835924e007a410c941003d206e4d3801e901b22fc00f44d789ae007a248c491003d121e243801e8927124c00f44cd899a007a247c48f003d125624a801e8ec320343b04809901a20223e2c80d0f891eae40687aa8f2f20343cb4775901a1dd204ec8450139002e422800a900b2114421475b90d21d6a3dfc87b0f7d1e4e43d87928fff2204410475591021d523f1c88110091e3e440878e8ef322043bc477d90fe1df20f2c81b03c91f4640d87d08fc3206c3f0425390fa094a36ec8870db91e2e443878a8f0b221c3c247bb910e1ffa3c4c8530f111e0642987808f6b21cc3da433d90e60cf2061c87301851ee643988708cd7224c33545919126164236ec8790db919ae431866a8f6b219c335478b90ca19aa2c8c8350b211e2641b8590867b1f8c19e42538f76094a3c2c7b904a507963da81e481871e2406147818f16030a04ec78501391df63be809c8ebf1e0404e400b8ebe002a3adc75b00151d863b0800a96b719b435849f9882627e254bc04916b52a461d18a968697143c1a54a7d952229f2510c04714412f3e1d183de961b15cc5864b138d322c4a02cc3a300b12abe1cf8aae95bb0e4456e42a180960a8214fc04b053d17c628285f0893b122424e4061808e018202fc04700bd05160248144828701240a14075809a01d228ec5090a39056e027815a82bb013c0ae4159809e056215dc34705750ae602882b8856f014415b42b580a20ad22fbc50d0bed14c624985308d5f143c35746b18a1e1ac2359c50f0d6518d624a86348bf314342fc44a9892212a23a9c1bf0ea507ce28681f2979b158c4e14bcb96be1c7a5e4c4a70c990ffe1ff809c978f050c578c00b15e21e425cbc5bd172d1e0e1c7838d04ea1d620f1c73d0d820d6c39d86c103c60dbc226c78308991d563aa800a978b03b40e44801903620023fec8930ff92a2e0668a8a978719045e0c6d9077521de1bd80ae8fb7224c43b47a785f20fea3b1c71307f51d5e0cd800b0eae1e9a1fac3f50645132617884c90ec61f6a5dfc19b000a0bc25dec15707bd2eee008813697732a1c1dc4bb789f213ec1934bb5942a0efa5a9cb530e3d2ece0a8856097630e8c5d7c71305fa0fea5d6c27711bd2eae0d483fc8f6f02743be887f0f6d2e5e2148107172d053e0a785f30ac1188e28685090c452ea637e871e9017129c2b04783901602721ffc8690f050fe61ff86e307f12e9e27c85e0974b02140e344a5891e12923e6c3bb0f9a0b2a5d1c08905120ca25d0c14b0ab92e7e287850b0ca51fa637e87e888ab115c22a80ae973b125c25a4b9b80a2014c329437786fe0dda5ccc6d30a75179e366853c8bc7136c2f044cf8bce133c2f14b978fd20ee2573c13b0ab91fa63f48ae70e3d2e5609d85e90ab92e4e14082f906452e4617c826080e301c416f4b8f91121c6a5c6c6fd0e7d2e2e0428229039d1d4643f87510015207e43d881e97130cc41e9477390f61dca418c83110a6223437e871a970f157c2b0852b0bed) (ReplayFast.packedGroup 6 0xf4c09f81410536302414e880f102a28fc39e883f0e7d2f765ee81ad11c2239c1af8407072210cc236880f102a27fc51f87b917de30a647b86ed0e122b7439f882503c217ac06e8c27833629d40a14bdd8dea1d1c5ee893b131a0d7c10b86ed087211cc40789ff147e263c32d8be70daa2b8c39e85e913161a94612c4a718471934610c6e50ab52f9e1e983d517c6262a5eec433117322b4407881513fe28fc21983910dda1c2456e8b0707a61cf439f813b027e050414a829b107e2524586894c907f141c38481ad06be20940c7858d0396066c03b87a90f4a0ffc41f805d0426030c28a85f0915b0a744a588a5842e0db423948a186be101c412846d031e20440e587dd00ee0c3a412c35f080e11b41f687bb10210a761af882484a70f2c5ee829d06ca22b445c88a5114210cc1f4824504a529be22186ed07222b745f083d2899329bc2b284c911f6239c47188f311d6227c47788dd072210cc2048c1d0e8e29fc47b88670b620844376870906da2be406a83a1101e204440b83c313fe1ff43d689ed10a203b41e983ed036e150c308829b0532064405a802b13ed13262b284c917fe2f9c60fc57313152f9e2b28be70e8e30542b98912982b10cc1c882091666203c4088813102e27fc4f6879d10a2179a5f3cc1508660e441048b33101e2044409881713fe27b43ce885117cd30462b9896097cf15942c085e689930c144c489a9137a275c4888391086610241048b3317e2203c40b874713fe1ff451f885113a616d4376870915ca0f4c1f6873d066e19a414c8197099129be5f383051822239c46e839108661024376870906da2be440789ff0ffa28fc56e83d307da0fac39e829b0532064c0c8866905e229bc0a14c1d8e5a1cc4386870f0d36007400d886698233044482899101f6082460c8747131a159c2d8843906da11cc4088813102e27b43ce88510a8605e4308898f092e0154288898b1837129c25b4c198e5a1cc4386870f0d36007400d898298230e442198c11123230543a38c17922a085c376836d08e6203c4ff8add07a6244c5f18916982b1cb4398870d0e1e1a6c609c01d003620d2608c43307222ccc40789ff0dea30345ea4c0f894e05e40b98055027612e455484970a3e14fa606c20908662ccc409879d0722203c4ff881710a220444f687470bce159c5f2c9d917ca277a2f3c0fb02f205cc02d805d181a16c430885430a0612245f085e707a530364d889c517c22f625f3c98911e624441c884331666203c4ff8be697e31cb4398870d0e1e1a6c440c01d11010a7614e8bf1181715cc4974bf1853a2fc4604c57312912fc614e8bf1180f15cc4bb4bf1853a2a745ee83e917e12f8614d8be097e32ffc5f88c058e9215cc4ce4bff8ae627725f8c57308c12dae4bf8beb13212ace4f0856f13b910fe21f8bd688c311844ce43e986ca15942c0857312260d7c07d820908ea203c4088813102e1ff44f6879d10a205e40b9805b00ba262c4d689c113b20e4421983e917f60a6413282e917e11d5e1c886ed0e122b941f6873f05d216343ab429d97ba0a746028bff15662dac4be8ab112d52dae5b585670dea267c4d1874d13c1267e3a48747133d2ace559892297ff253c558893c96d72dac5ff4c0591f62ac44744b6b96d6104c4838ab11231300e17289f697ff2dac37a8c03123226e44e689a301f61d344f085b104160d8c6028bff0cb6278a602c1790f3e1d9c2c786f698071d243a38993132e241c4cf80fb0b62082c3128bff1803196c4d046258c4a26725ffc4430dda01545fe89ff17f62b725fec82b1092150c30884970a2212f25fdc05d00b60e444ff87fd07a62f5c5f0c299152d189622186ed072218940bc813b0f3227fc1e98be113412dae4bf8ab113211c2e3ce8b6a8c4b05d43cc89ff15b90fa607d85b10a861224308850300921c2c21f83e8853b2f741b2829d127225f448f88e512062fec2b389790e8e18925fdc35f041211d440b885110261e7440887ad01f605cc0bc805b027622cc4b689770c4a1d1c4bc85b10c1606d42f485ed01ba15740a2852d09261e4412387548c4b1bc432d897a853b0d9414e862511ba24642b389150e8e1bc45fcc65b122d18965f6891b1242237c49a84331666159c40a89310f721d1c37886250cae144434583670d8d2fb65f6894f11c2159c4a5874717ef1bc432d894c97db0d7c5f688e7072210cc236880f13fe23e45f288f497db159c1228991131a1d1c378865b131d09161af820908ea204c3e5880f13fe10cc1224bdb97be1582122c391048a2f564ee8be513c509161c8856715ba04ec0b4858f0de21d1c4ec89df17b609122c7c65704e60b4a1b2c58f11fe101c482429d853a23fc48288fd06be0e44219846d101e27fc4898be5122d0a765fb891b124224a4453892511be24d41c88433166603ec104880f1022204c40a89ff0ffa1eb44f688590f3a1ee40b9817902820d945f683e914420ba414e8bd497db01ec0128027036e16c449887470de2195c594436586ca01e405d81b70b6224c43a38bed0de12fde5fb88e111f6239c475889f11de0d7c1c8843308da203c40a881713fe1ff451f87b910a22f5c5f788f70b6208442da86110c161bb43848ae50bda17ac39e85150cd2295a5fbc0fb04122fcc49d84331666204c3ce81791292253402a865b094e29f25f9c4390412))) (q (q (ReplayFast.packedGroup 6 0x16c02e8a6f13fe30045fe480787221c2442086ed0ace265c4c988bb100e261c543cadd07a626745f189a0930f1fe43fa8851112e1cfc39e85ed0bd61a9c1ff875d0a2a22e62d686108fc7082c1028215085e1f8c3bf48418dda0a6c35583d3146a1cf2074c3cb11d21d240748bea87d31cc439686fb0e1a1c3c1f6818f0392072c01c84fd003604d2074c8f11081023e04780e913ae23ec4c88101080a10cc1f48b748faf15bc37840e9871203a44c488e7179a163c563893b104a0d7c3abc9e910222be22c7c98717b503a61c48405086603a42c787d7104a23244d489bd128e0a74137880f076a27fc3fe8a3f01f203f43ab458f880a238414e84c9902227a450e40e9880a0e2418280e909921f5c412891101f20ed413a858e904b04041dc47d788660fa2264c0e9060a10cc2028389035a13243a38825150e1bb4384880f13fe1ff451f8add11262b941f6873f0e7a04fc0a0829b053219a42c6819b0fae0bc2412c433080a0e2408083b90fca27a44ff881108de085c45c40e9886610141c488f301d2237408383b907d327a4408824586da11b2074c433080a0e24384836d15f2203c40887fd13d20fb41dc818f1789023e04789d711f626444b380e9129e101c412891907d209145f9482593ba15cc0d6882511f51d5e56e813f0ead20962198391053a203c4ff8a3f17aa1bb43848add104a1cfc09f81410b1a066c2f887ab108d2f56219829d101e27fc409879d102227b451f87fd080e275c10b856713c627744e689b911b2275c32d8c0f01e203fc3abc757012629ba284c65b0ae61bc2074c433072223ec07489191666203c4ff8bd481d32f5c051811514fe21a2051c1c9078603a41cf8868811f023c0518509130e239c5e68bdb835630625e6c747131a085c376843906da11cc40789ff147e263c5f3865b0daa2b8c39e85e913161a942b98c248a1314244718bcd17af022409381ce979b29fc5838866908306ac60e4509886613243a38509004202240e780ed024e255c4ad895f12c6085c2b3836d08e6203c40989ff0f3a29bc02e81788a131d1c21985090dde2f1c10b836d08e6203c4ff8bc7042e10cc1b6847307221bb438483d3052a203c51f873d0d4a15cc4b089db14fe193c42186e710812f1e4b18a7f003e2c1e1d08841822a0f0a284c747060a210428489c30a1a142c5ed48418fe61fdc4ff87f50f761d9c407889708661bb4384873d0e7e229442040d98336036409f81729083141c384843311a20db435586a708e6080c109809d07fe1f6442085f1072216341f882f10532092c54ec65905952a1e45289d28a1310cc1c887470dda1c2456e83d3160e04ec0a082950536142445288b9872210cc5f248a193b2188658689de8a13203c40a8a3f0f721cf439f86a50bd214242f586210e5e1b7c370855d13b620fe32d864e8c43141c33c86990d360db43538621135a19643638aef0c47144c52b46218ac21574029852b0a5a007424945098e8e234c4b189d90aba14b453f849289931cb439886df0dc21bec386870f0cf21a6c28481ab09921bd2284c4330a1a1424285862106da271c10b8473101e27fc56e813b179913263768433003600741b6865909921244376839115ba0f4c09d8843106e0a542b785630caa17dc05486b089931fdc4ff87f50f72203c44b86c708e61cfc28882170bd2188400f40a3811e028c48289871312239c10480fb099206ac3a3898d0b62159c21c836d08e6203c4088813102e27fc4f6879d10a22a1c2f340a3811e0e4421980a311d6227c47888dd0992102401086ed0e120db457c880f13fe1ff451f8add07a60fb439f81e104e3037414c8bc68147023c051874708660e441828271099200842c78c0d182d163e2198391119226a44de891108122ccc3768709101e27fc3fe8a3f15ba29bc1e98ae50e7a04fc04a82990cd2002e00587d905e109c64df8c0d121d028e04780a30aca09c42868509137e243c3108c148147023c0518271899206ae39687310e1a1c3c34d8012814726fc4878623138e159c60a408f811e028c0d5827112a506ae0d5827111c506ae0d5893704e3049c0e7803b079106ae219829d101e28fc3fe89ff107e2052051c3650146241449d898911ce0fa45f68bf281470d940478021072210cc0d587470146238447988eb113e23bc46e88f7153a0a745f682110dda1c244078817104a27fc3fe88510326065c1e98ae50b6a0a6417589ea81471d1c1b280a311fe251c60a8c0917d9028e21983910e8e22b440789ff147e1ff41b286ed15ba2c1c1e9813b027e050414a80a3181a274458689d4835706ac129ca9d167e23e20d5c1ab18122fda0d5c433053a203c51f89ff0dda1c2456e873d0a0e06ac1f48be8835710cc14e880f10261f2c1af83650de2196c2c789b517f5028e4848756811f094c13884cb014602ac269895d011e073c0e58115035509c65ee8c1f035a0e4421988b911c223ac44f829d101e27fc51f82710e8e30a2138c433053a203c51f87fd13fe101c1c881ad0e5a1cc437d8679104a2b7445080dd03b209c43ab48b997ba10cc5f78747117120fe219840717ae0e44376870915ba2c1c39e873f027e050441f4bef88661cb439886fb0e1a1c3c3768bef13fe1fd44078897053a1cfc2f48c2b09ea18844564c2b803600744064bef8dda10cc1c88add160e) (ReplayFast.packedGroup 6 0x1f6a3c0c05d06de14543c04bff8e1217b45ff43b58d8e1b0428983b498671c242228c318d561cf2617cc0f0c8e12643ff403b8076308a60fc92b183d30b656e87f1165930ae09387c1851a0f22219c7090dda10cc1c8846f101e27fc3fe8a3f15ba0f4c57283ed0e7e1cf409f8141067209342c6819b053e1f043d44c29820226162028984984b0e6c203840914d20f0c48d88fd007e045453f8820984724bc0518932983f004c00e801b104100ee01d8c14983b278c60cc581011d305e05189dc982b27742b9808f13c5304e3df82a09823183c35c8740981f19ec3148640981b14842d0853c98131b143028740980b1a9c33d86c097ff111c39f4bfd8152027c1c24bfb94861b0201dc03b09f92fde53883b697e710dc14e4881802622023f1c437166513f64e880a313a900ee01d87e309f92fc6321886110be1fbc50983bb0db62c7a5f5c20502e52f6e242848108ae2d223f1c7bb0fc62cc637986f50ae62f9a58bc13b07c922ee4cc88ba931719544e5498596ea27a4408843708dd26060098c12900f012402381748fc71d243f18c01100d055e0ab855e900f1d24403899c915b028c4d047e38e8e04041b687e3131a22b44c548b784de2ab2456c567042e26144c088b706da0404401805b00ba22b436786d5071a0e3c485875b0f2a2644239880f102628fc3ce873f165a17b40a24991887610f43af48ad82020db413b865907761f343f682950f422cb409d8b0d131d200e5988b7a8fc72dd4202880289fb264401d84fd18221bd227ec8ad17b61f8c1cd87310e5a29a41e1870d0e1e00fc350828f09fa006412a813107c22c5c0e54bdb92a225ac3f18bea915b22b460f86f4915b1eec4568bda97df1a2436348ad930e22b25f6c2730c812f9e32d89da915b258439686e306da29a437a86f30786098c32b803f115a204c3e582cb052a2f961ee83e103ea2f7606f815a915b10dc1b6858111592f1e10b8209122922b62398b33115a085c5e3891497b725dc284897a97af25cc00e8013003621924c8c991179b2f344c54bd593da2a1a4fdc47313f60b2a5e6c0a3131d2f161a68bbf84aa0ada4c8c03b13222efc3a489a082af055c2fb855a977f1d245b5c0a313392d8608a8862950f159c07d85b10a7926463dd8a8713212b1e1a682b6950f2b1c4b08b11158e10dc1b68961150e204c3e5839b119e1964165829514a62cde59b83e0958f028c4b285730dee2b1c588c26314d12b1e32b843712ca0e6c1b68747150e204c3ce87cb05960a541f0813b13be28645964a878e8e22b42398b33042e258c48a839b178e049c1e14a6987360f024c8c36d0e8e25e410b843708e6204c40a87cb0f7225ec4bb865b0ae6129c32c89910cf21cbc36f870d133f1934328834f0d61264636086c70d4a14445b04879880a0db443c496f8b4216b4413487995e6200e4f48811086e11b23ddc42f11e917fe355875e885f028c47c43b58d4e1ffa06cc8f5014715cc047c65b0ded00ee04780d913ae23ec4c8803b17fe1bd201dc9a30e9a278401d89cd137223641da87f3014627a458843b588861bb41c88802814704041c884430e1221042b386ed0fe61fe44ff87f513d21eec4f687a1076a225c1dd85e70e7e1cf413382750bda17ac35380e905e217fc230403b94d210bc07680fb07922464051803b039d10be4d1839108861c24420874d13c2159c376842f10060d8c4e689b911b21fdc3fc87f50f721e8444b85e70e7e1cf435389dd0c4a1a4428986c70cae201e2b986f6885f268c3a689e108861bb41c889cd13722364217880395ba0f4c4ee8be313c510be1c884430e1221042b386ed0ff227fc3fa87a1076a225c2f3873f0bda1df404e83ff10061f643d4842f100d036604783cb01b225fc3a4858f16d50bc604e83ff0fb21ea4178819b07e118962f585ed14ad179e02e821502f10ed62d8820b1082159c3768799105621242f385b50c1618443fa85eb112e1cf435385ed0a2a295a074c17902e6017454b40d9811e03a406c844307690fa602d82ce876b21e41da862486c30d8403c830e876b0e44376896f132e251c13783b50fe62b7444989d117c627521dac997128e10344df83ad13d21eec1da83e901f224424cbc9bf03562fc22f3c5670bf6082c2f3499384ee0eea4b7c1010e121bb41c88b230cf209dc1dd87e50fd627fc51f876713e21cfc28286590c8e122424d8a6f00ba0dbc169462590f2266c080899713261bb4312893d081a09bc588896f0fca1fac5fd87670de6195c1b182d288c3148c29e40d98886036443c83cb08c2261e2b986f49177007400d801310c521e61c887490dda1c2454387f5112e1cfc39e85e90d4a26744d08573094e196c61140d990f2110c06c487992aa29a44ae8b230e5a06ac34c869b0e1e007400d885281b30c143f1874901b2266a3f1c7310e5a1b8c3128485063e0f02312c72d0e1e1cc434d8699133206ac00e887881b31d244cf8993132e159c3f18ac70c4a0e4438488410dda265c4c988bb150e1c24376856707221fcc3fc87f5130e1eec3d088970f520fb439f81dd0b1a0362563c3910e12210437689971176082c102821507fe02743d487d9150e201e38487f30fea1eec44b83ed15ca1cfc39e858d0cd22efa3f1c3910e921c24420899f0ace265c4c988bb0fc6201c217862581f630142d8862500aa)) (q (ReplayFast.packedGroup 6 0x242c3aa80f381e60ee26b6c26d0eb135ae13b86469ad308bc10f80ae9acf02e405d86c69acb02ec05b860e8dff009c51046858dfe1a1438e4d63842e11d26b0c68715d9357e2d78567170526ee1b8868d1375357614d829913ed0b0616081749ab707dc0ac4d59892e015425c46139a2e184c2a64d57842e159c2d7860a94cb1cfc532860a9aab14942b58ce5148e345c0fb854d0b2617da6a9c12b14a12fee5fd873c9aa30b4452f83d89a9f03c407f87549a9b169c52b4d4b872a0f5a6a2c38910321fbc3fd8d4508d9352632e8b2a9a8f1c7c38e84ef0b46208a6a2c3d3057e0eda6a1c36b043211d26a0c3bf076e34fe07e890a9a7b1dfc3af87551a77242c07783b88e171c2c0bc4d398da21c6a5c1c1011706223c44487ef105e2ee25c1c10115b61c7c41286d31705298e32c8a6299a3216c4448aec93e709dc32389f319a134de32c8277059534d63308aa09a671aac3538a568f070efc3c183b89493292438f4d31947e2e32697c7ef076d34b631786b09a5700cc01f82dc9a5319743294d2786a21172692c68115d933c6678884a9a4715cc54a4885910a1c8a690c56f0ded347e2ae83e1069a07e422e4d1d8bf61d3a68dc5b717513466210846c94b329644544d178abe156c0fb80df02b1345667b8c6e8d8b18143624d138d72188c382873c977b15842af8b870dd207e45de4d11850e0f023bec57309511dde3be877700fd33a62398ce90d85290e21d86ab06ba290c3a04d0b8e0a342a687c43b06ba11ca686c5250a95342e3838a569a1304741e14d078c5e1baa682c1230a9e00dc0c44d038b8e1532680c4a10a952bd62508af48c4714543114cff8dae191267ec65d0de533ee2398a01115133e6108810708ea33de53883b88eaf1d5c6794cf58d161b02679c389142d24ee2bd8b3e8b1f163c49d4cf193da14f209cc21708e504ce099800f027133be3a4898697e304045f84ced841605ca675c41d0816254a4c1c40b130504de0c58189045204da674c7b91029324e2378a7118d12d864bf8417192610544838b611279339e4ff83d299cb15ac5154bf581fa2ab423a802517e9337e1a38cde957f03f455f81790f3627a44f683bb00622c7a671c27f07752afe0128027157d1e9e1d487a699c30eac0cf83fc99bf096c1814cdd871210e41ea4cdb850e29aa66cc28714d1335e01f813095830e8c5604bf184ee2fc436c86d7157f2afc1dd41db836a06dc0ed80810ef21dfa656c2690c792fc613b8bf0992f07a40ac40f780b603dc0bc4c618daa1cf257dc45507ba0f7c1598afa8d071a0c656439587260e543aa4a4f949e1c8a62fcaed148a1b02531c68704ee2bfc3f589e90eca1ee44088889192d260e20e84210846254c49d890518be0a34142898318c2298a66ac39b078629a41428ca899a7332c34a8cd193e2222c38e4ccf8d0e09dc38e8a15076d32d607d85bd196a329a666ca151545332e34a8bec869f1944326834f0569199e1f680dd07d60fb4333819b0f56209a664c68f06c62d2a521ca430d89331e4ef8b5113b5331647f8b07101932c648b81271961330e481812710c9330608a83c6997f159c2d78cb50e3528de1b68a369587159c28a8215158507fe0c881ff036932f62d7871b111220bc42d8cbc96c30e6c53483c3007e0a145b04cbd873629a41e1826301da190436b8b629977196c4b24cb9905e216c323863f04c61b5c1e480ed0a7d32de2b38b62941316bc504407d85d601f452b4cb5911220bc2a14cb3894e2762658c917022a20da64bc36d192e1b02657c5230a7d327e6478c9e995b18a45f64cab83a607843054ca9824e04544224ca78e06105c5114b1987222c62220c39102821102354c35b0d513296411862b0eb1328e451890914ad32863ff8c671862295a64fcc9d14ae080c21e846e993b0d6421d846c99371f4c3bf4c998c620ac43274c97991e1c74391847508da1bfc38085b904060cec52b4c5f87820f241d0839f18bd2ca642c89ed093609e45944c958742219a649c40b08222552648c4430e79323e1b5821308e93236353873c991711f45de8b48991307641f64c87922a0454093801e84a31f6c12883f0990b16e4346871a9907122c244853a9903140c28386be98c718ac6314c7f900e311452b4c7d928622ac49f8a5684cb09943ac8b1b80b62c6a132c26505320b2a63dc3d317c20f5263cc05b04f20b4a63bc2d304920b4263ac2a105a11aa635486c0888311041ea4c2f981e30bc34487fe8c7b1a2433d863d104e1d8429180f10a7d145e36086c70672145a639c9cf003a004c00d886898e317a439f4c6f842e11ba636c43706da10142364881937e2202635c13b07bd31a61c5882498cf112c224877e98cb242c4114c6384d21902630c11518bf049c4c1420f841e18421dac6c7076a14543bf4c5d8812316e108846e8ebb310429e84e90eb93166165802505a1315e08a812710cd315661a839112d9314e2d0860a98a301240238176989f140c28386c4989b138c27085429897124c24a86ea98930d6c36286c7067218f41654c478a06141430744e98a7a13a429f475d8eba20ec2df4c458916122429f4c438f4205e221ac203086a11ba620c5210b1614f261fc10116e91e0610a8780987b14842d085eb0b2130ee2918af195e2051261cc1d503ae1cfa61bc5070a0a1cea61ac48b091a) (ReplayFast.packedGroup 6 0x2bc064818c9c1b0db44984e0b883a2582704c5250ad63802703c473042e11b455d88e29c0b0be400b801112820ea40458085003a2a3c31988c70e2607c4548845f1aee0d4419086769c071a6c34c801c9c03005c008894107520abc00e86330e261baa6fdc3431bf537fe32c89329bfb0be41d480171aee0c8c6fdc1a308bd2f46463801c91db1a1c32342af893e176c2a5425b84aa096c1578bd111d937e607c8209155937de2368a7119e537d639584f90e592f662218bd88bc713442f14adb93d2281456d83b89be70e741e14a5589a22952569c5c70bb22f5a081c103121525060d0871512822b4a6f8c1010a792ca607f8b289bdf03c42304ded86de0d6c3124deb8eaa1ef41504de98af6153a6f3c7490e59379622883f89bc71bac6f0c51f0a79377e4bd80a312ed37761e483c1073e330a6edc27b121537660d081ca9baf2bdc1df4dd58d2a09cc542433b8e7e0cec39d4dd3842a01740bb4dd193da28146ba4dcf93da2d5a463c713118d37362ed85c917ad372e38a8db183420ff23b1c6710ec52e862968ba08c7318e41694d3187fe1e540a24a2f98de34c44074403874614945238ce502ae013c0f98715145e164c201825f1b61350620e8d409b9310744d489bd119209dc6e48d3f102210ec21e8c8f0ebe369c44787ef1a81372613b841d0daa0edc3b2881306da358a6d3c6fd1a4a2bb438f86930b46295a69fc41d13d228141df83b71a7e369a38bcc4b09b2135c38b47b784ea099c3ac421b8f6e086a6e3c6a70eb93716142828d10d12e461d4863105022e426e1c1770fe20f6266ec6ed19b9344e0d081cc92b306844ac4ca180da060a627c5031a2530ee3768c4e8a2f012c28b475d988a1d724f9c41d13e526ce2458c3a8d47005c4d945558cba155234fc69f09a21a8a0f1cc3703c5313e61b8ca08a2f313c28b475d8a0a1d7267cc41b19f1312632c8c488b2f10742cb4d7b8d9a35ea699c5071a65188e28186229abb012c6ae46258a0a18926d8c6e51b61054e00a8152903b122440e4c3b809230ea651c90d1945370615e803a97a7229c5e949a78752269a544ccc1151121fe1d5887e96c3260c5b04c3d8e0e30f2654c12b1951315e08e8c56828f044c0a34d798e2635e23bec0530ef912a602984a88a37021428d4dbf84b60ada6dec12105160f126ddc2fd080136e634c872a8edb1db44494b15962a05ca6dbc09f00da05760ae818a9707159c2d7841d170536d640984728b2f1a1c4f941f983f2165c2fb4db3889e0e8c1ee4997932e251a529ccc114a50aa61d182a908b20f726d8c54b0a9a010406f84949b5f028c4974dad8dd2156a6d5c52d02aa158a2aac5550ded36a60cf81cc9b4f34946a34da58ad623d20fac3e103ea0f726d1c42704fa0ef25b6c52916da3686141828b09253306027805107c122161d08cc08707082c2db88850c210a4e16d829307052c761d28b1c9b3f348c4b04b81967227721bfcd2310850a9669189d081cb03945c040e78746113c1ef83dd05520a94073837906fe02bc47681ef16de0c0a6cec57313b1291634385af0d82291438d46c38cf21b0a6cdc4f50a3933c610885b119e132561e483c305060a2c64a4d9994d6260a6cbcb071b1e007c541c39f1505363e0938d8e9b2b348c4ee4d939a4625da6c8c68718bd2d5607d85bd16a9260638889809b1b240c5838d8d073e21946618d8f85160f226c6c903160e0f041e182831985194e27b84a4896315cc4e140e79ad211f2032c6610dee0aac16f84b10ca6039c0324d8b94660ef26c4c47d06a635a26c3c895140a1c6a6c2c99b0e92275a6c1c54d0a96046424743498cea0d241814b558dfa2d526c0c6ed18ce1dfc696c5ed0e7d33c6678860a9a531bdc69486f282a70e9c22a81529a5316043a7415382a602ba693c8f513a2159c4ec4c938aca2a520a9c15307bd11a6330807305c10cbe10c846907d6092c19789f6970307bc0ad4b37874a0ac41f046158c2a2b860c38033031528ce3f68765142622245e54877874a124223bc40519250a4e16d80c905b9003e155865d19fa1bdc51980a3001e0a4c23b83dd07c61b9c1c383a5074619442488bcd0962161c69a8c1905ba0b7c570815b04c60a2404f83830e92244c43b8961081e29e41de876511122e044ee4a79820e03e4479487791ee252c4f0896301f21a2c43944778cba1bdc1498cfd05560d44696865100a612c42c382dd05be11dc5294293855619743278b9b0dce161c529400f9466197437b82ab173e003c00a8019074e0f841ee81f514f234a425882dd05be0a4c1a1887694f30aac07346738852106c4d140e7874e0f741a883e101ce34b433986b088ef0e941d184770922349c144809f07051556155865d1a52193c2aa86e707c1019602682ab0cba2e7c69486510dbe1b9c31883e107ba312c0fa835100ca02ba519c65d0dee0aac5cf839b07c22cdc53c8555146529e6155839b07c2013c32e8a7914a52cde1cd82ab166d26061ce83fc921f243c4c04d7f883a09126bec65d0ded1e360f3878c9af7147c3698c710b3935e6388871518e535de1a4834d04c10f5e29780e10b390b0616083d69aeb2d7c38d4d7384ee0e3c07783ba8b4b16942f5860a994b18a4652456d82a215b45234bc18a96153424b80ed1782190a40ec751103a12726b8c18d03d206226b7c26d04fe)))) (q (q (ReplayFast.packedGroup 6 0x19b44d0425b889e096a0f0c17d09a2151400b801105f22e4400c81e103460c9c1918bb709ea0a14357825b151e08bc06981cf00de04d212dc2f91722005c0d1832304aa36220f0c17d002e0be45c881e104b60984545845305022b2c194819d1c31114e0f08932863f29c44f74261972624ca12dc1e105f22e441fc819d159624ca0f0c2bd002e0be45c883a903c20a141918bfd04b6098436f831e857316bc2b38dd084b70d0415c41e190e22684068854512ca0af46ff86870a3505f600b801112820be45c8801d134e18cc38981e1064e19dc1a186b303c20be400b801112820074463819d02fa114a0f0cb9105f2005c0088941003a231c0ce8acb0d620784491825b126507865c882f9002e0784142832303460ea417c80170022250400e863303c20a1413089a71722231c0ce86b1095e37f22a3c6d507a512be15889a083c32e4417c80170d6219640f082630646068c13b895483c31ac40f083e51341078600b80111282007433c8b9105f2269c218866301a215140d1825b089e2a3c11780b103c2151c32389c912f625944ea89b511aa1b6436586d10936126470287f30f9221b444a8c7b141e1cfc47c8ded095e277a0f0c96510c21fbc4bd8e170dfa0782358c0170022250400e8b9105f2231c0ce8acb0d620f9449946b181a2005c0088941003a19e45c882f9118e067456589a7086218cc1d483e50d6209846bb82b914d219b4438c27712c91ac600b801112820f940688679134e10c413182850cdb38044b243d98cb209e424d88ec87a30f6436783d08c9f0c8c13083410709187e40c81388a37107470989f3096e33cc1df853912e912de3f5876513e2222458243f78b02196c25e43e584b612da0bec6310a8a005c008894107520064158864f02f90a9e37e8a2d1afd05f617c83a90c620ac45c8832702fa129c32a834b0d620d441ee417d82fa0f941d482f90c620ac4130828506fa15145c880170022250400c85310dd60a9c22c83f7015e0734114813487cb0be400b801112822edc0dd8bd082fb0be45c88327056218c406887190a8a005c008894102fa2edc1f2801d0e2619b45488c990caa12cc28d44af80de146a0bec01700220be41d48631056209841428b91064e0df42a280190396073c09a82a708b20fdc057834b193219541f0817d095e034a153c2b107b907861c4865901da073c2cf832304c60c9c33c871b1c0a22243f9886d112a216c64088ed0a8e122401786cb1c120f5406b873f03c2357212dc2a7002e0be45c881a3064e096c3188e1b08f90f965db85e0854f005c00882f903460a9c5c88323050a098c2a283270ca619e412d83a901a2091c0fe8233045635a41178d9b00ea0cb422883f90ede03941f2861e8fcf04042d785670e36223c44487ef105e2d5a30fcd2712c2276449788f513a204043f389ad00b616bc6e889c112ee1e6c07444b781a21c6432d8d2888a70be45c88327002e00444a08dfb134d0c7e6fd83fa8443167c54f40d1802e00444a082f917220ea400c80d11c060c7c191825504b208842298db3096e08ac23e85f990e2387a25bc15913c62c344ee4221802e00444a080d11c06278c1d482f9044203445c8831f0646096412a834b107d088600b80111282034470189a305f22e4418f8323050a259c5c9893504aa151400c86fb1af22edc27a8c1b033a08840e780ed026a12dc2fc874f0dea15d44ee45f98b0a187a25bc3a90bd217e4587897d08721bb45ac88910e7d08865c88545002e00444a080d11c060be418f8323050a35e45db8c1b07ee06740c784f50e262e4c49a89a304b20954131865313ae19e40dc8e1d1c420884118858106a601d425b8e15094e1aba710c24301421ac470fc83f13c538760fe836d0cb226e44e68247002e2e2c11680af13c20cb41a986a50d8221ac43a886d187a20643e88859185e11cc16587bd08720a8260dc0110032072c0e68135045a06045be431f8022005c4a082f91722034470186790752068c18f8c1b126a2b2c0ce83f908022a2c6bc8e1989f2072a60dc9a306aa306c4b383a90781382636c86cb07a5306e32c82f9075209dc60d8e0905960a54130863113c5382613b87c70f9227fc42c864113c6189c3658261052a0ac4449897c98370be41d484310f4e1b7c130843912fa0ac44f140d181a2278c5c882f90652005c00889410a8a0c9c12c825507520064327c65b0c9e19441a284a70a621bac358c7130d612e565ca873e81a31c4439782f9002e2e4419381a30e220ca414083a907f60d0c1c280d1019209642a28011128200642ef84a5003a19dc35986eb0a621dbe2b98c1a8ea31d443b74c09902621bc6048472941f0c9c191867904c61b1c1698511141d304e60989909c0b27a45028b590e3603b42cf81ce9c03107432c8245102221645028b049723005c0088941011638144d342a7854e2e42565c01717260dec5654547864e0c8c33c82630c81151600b83a905f215ec70086e107f61b94702854704aa382420081f10a8a0c9c70c8e1b8cb621c43274e199c12276a70bc96516b225ea2a2c57b15160d0c2a24e15897a12dc32d84a88a8f15ec70086e507520be437083fb1c0a10040f88e09002e0c8c6bb8a8b0a8b02bc06480d11542196c25484b70a8e15140e74e13883a1c8c44787ef16d20eda708c36d1239383e0f88a8b0686) (q (ReplayFast.packedGroup 6 0x264e23c83de9077276c4f1874914b91e164e3878513b6275408089cf19de278a3c2c7850202271c4c9883b1396273e36586cf04ee196434389f50775272e4f0840313b9264e08086cf132604044e386cd0fda284c65b883b182d271e00289c396d626824dfca250775269641d89998e92262e4c389da90771d2432d86f28ed31b2c3b447d98cb219023b4c68b0cb22fb22b7c0dd033629d40a244038cb63482002c0ad000a1b2c36784030ade27744f18ab306da09dc3b483bb0fd61d9c4f884a70cb619645bd8d590c851da60768101058515be201856f0de200144ef89db0e8e1f5c32b86cb0d9e09dc1dd87eb0eca27c440986410cf21ca43888c6d17991bc607681010b3115be002856f0baf15cc2c089d88adf001405189d90e8e2cfa281c7470a11100e0028403156600146ce85650b3e1b3436785790ade175c4e889130202106c5c2440388061bc44ee89e306da140c48c85d10baa17144eb8c730c5e040436782770cb21f3414a865b14ed1bc62eb87470de22fe4281c6cf01f2106c67b8a36880700140edc9d9013b028c4ef4005800a15942b3809d02af023c4ea409d880600142b385650bf61bb43ec859f03b6055c04e852513ba1774489415789b6171c262409d813a20ec2ee89dd02ae278a0edc2170d9e03e420d8d150e6e262c1dc843b04de09d43f687650f421da44288813036e183423a8c8f09ce140c16281db009205c24c5c41b042e17061b685c09077027448b891302af129c0ab47d9800a15943ec8403042e1b8429385290a4a0db441d82770b8120ee05589dd0836101420c872f12262f344a4869b0d32034400988428fb31b2c367854b0a9a125c076827707761fac4f886590c85100e055841d000a159c2b282170bf61bb43ec859f0b66168c2db883b0eca204c444895d08ea323c64e8c6f179a0d7c218843d1a4a372463e8ca303c2100c4d688cd1382327a201cb71022e04a44328491080520ee3678a168fb3107436486cf0e3e223c13b8d2e800b09dc002459993b62dc44ea4005842e0db42e08419000902764be89750bba240a002c21706da170420e800501f20404076809d0b32305427e85dd0f9f244c05189168f0b028c4e845c18d9e2fdc23a40ad8d921b3c05645998bf6118c3768b7b1a6e015414a80ab0b32276c4e889490cb624ec2bd854d0e9e2ebc56485530a4e14a439786510942380c0298a928b332dc44ea891112ea196c2b984a70ca212e453e86e5007a055c2ad85990399027600280ef01f2040410b85c106da1b3c3e487cf0f9627a43d0885110260edc5798c4708e6107439b860b0c1e145404e4005842e0db437686cf07761fb43f587650f4221443b3881318a205cc2f38c4708e610ec21e89910f261efc0a28005054234da2e0c6cf00b603f40bc8a290775138e2b9880a898f1c4439744c593ae24642ed85c918e50bce2ee85c70bb2243a161c9dd16e2275a04ec4e3087a10ec10b8c5110b21bb436586cf13220ffc04e877f103e1e4c41d87d9028a17040bb84c5098e1d54179849d0f0a0b0c321495d886e25724b9c3a307c12576202846e928b1974525492b8e8e2d3a478c7470de9231620c89e48f6b1a9c3da475384320dc423a46538e120fb2107c515041d143e11589aa8a1b0a2c54f40ab9386348c055892a8a1709244fb4501824e135604481cc89a7109450e44cb8cf20c2a081c103077d12c608e8ad4856b1edc48580f5077102ae05582b4815b107466740ab8156257425889a5118a142c280850d1386339405689bf11e2132c4e387470e9a273c4cc841d14c5132e4e1850b0bf6134c287857302ae1b9412d89ca815b142c2868575176502ae565899906da0af432989450156273c210898b0d6625ca055c65315960af44f984d509961a8405680ab073629a41e1803f051e095c12a83dd08ba1c4420087530e5d194e285850d0ca60ad64e582bd05691ace343851a8ca729a432986b295972b7c5658973057a262e5348ad5007e142c287828f04aa09644c54adf959625cc56a8a6909621d244e786fd0e9a271c285850d0d6629cc08c8dab0cb21a1c4df8d2719792b2e15e83cb13e52a9e1ce8b40953f04841e44a2d95be1c6a258c4b10de91a4620c8a67099211b2327c4190d22193a507c689104d27ce4e582b58cb60ad24d3c41b18b525061ce8d08816f02dc103805f0ee61d7a463cc210ca9224610c878690370e445ec46df82562b52359c285051a206a326ca6919ae2b5215ac50b015a143c3268b9f0c620ad2358c277059d19b620e8aec8ca736ac4e1464f86be09bc184451b95f213d65038aec89a3177c2e5801c895f172c4ac44538e8e175c39643e587120eda1bec74f19f90d0621082619a32281c553425b8cb62f220f0c3e502fb0784229817c83bf077c0b9417d81a20be40f08b9102fa1344357825b0a36098421887a70df60fe41d4837d068213e4257832886fb0be40088b9103c20df4565817d0a36151426886af04b6098421887a70dbe0ea400c82630652193c32984f909ea032406681cf026a2f3c0a8817f1c290d064d08965083a10c400b8341039e03b41df876511121e8a1a0c78d06820f7228dc2f917220784130843107520c8c257c25507b909865c882f903c20df4565817d09a20344357825b04c2114e1428a6884c3114c343826088a721c449942619266) (ReplayFast.packedGroup 6 0x108c5068d1a826f0e8c0a88cc1158e25cc1ef801900220ab412a845b015e01341e0813690ef05445598a47031201ac43b4a4782a206240c380c71511164e0a88a470a4a12b62ae854d0a9e164c25685f703da061265bc2f31221328e301846e98a717ac6294b2f8dd221dc5974c73883231ca120c1eb0482117264fc2830516007a64cc2830516211243ec2830516210a325c49310f9087610e864a98e3147c3698c710ac52f1651d8bc5046d322e1cd83c3078205fc11b825518b52b1e1d18973158e0f7a5dcc9e913da2ee25ecc35f17b10d1e1d183fb07ba0d1c6df4ba58afe15d44e8446788ce182a570c21d038d01360268ae0802b00540cf8ba5015d32262e581c8990310641af846c98fb0a3400f4c7386be11d262dc39b19821c4456a8c1b822204846254c0b93ba210c210828d1291301e08d8852821b035c0864bfd86d62642106c201041a1d7a5fcc7b70207040c1db4bf7923a107449a432f865e11b25f9c2070c151cae388872a97b71a9c4b74bd988da203c4088a3f13d22b8c50e4bd1821e046c4214b4f821e046c42248b786be22da538c26f14e1036e37e841d0b5e1c7c44787ef110628fc1db83bf01b60e3408487550eb21dfc4c885ed171929c65798a7117e5199e64486669657085c36485670b5e282439b8a48874f0e9c2968155123203aa582c70d1a0d0ac631882b0959f04ac5674a9380322c124f2c9a3160e0f0c0938842934700144b04873833e03aa043c087039d1946009801d0ca1018e08d8063045206121f1c4dd13c902b65b3871c807308d411180ae800b00e44c38005167a23d201cc0ad000a1d244d188f913b61b3c4f185750e9a0544559805315262f3437b8d230966062c0c48235044611e44c9847b01da02bc1f18877068e00e401f832310e5268e00289a301462caa4d1c9a3015921ce564868710e5268e05189a29527054456049a395261d244ee86f71afa195c49789a30d0e3342549c74913ba001447a86730822109c5e68db3074601445498235135e2522595c58711e9194600d88668c9708a405744a18942153a158c2b10ca10906050824080df01bc325432f840e0cba570c06f015d192e114818c815b02b432586cf8dda25ea325c65b000a192c59586738dda25da325c6ed11c902b605680050c9619cc2ba8a948ce700143258573000a35f447c464b93b623d4284c5871af9100e108898481b32c3c3258b2e815b036405689a108062672056c0d90a1202b43398ae113c61b3c4994ae18a120364056867308062b822b6c1510ada28c2570c9dd0d9e24ba339c5850ce6170c487841d045a07844ee8151030e2b840878868815b001446f88e9015a23ea284c0d9000a1d1c5a788f10b0a23d206cc0d90dea14242ba8abb977a276a284c00511f2036428488f481b303643a745c1957623a206cc00501b223e44ed857502a21bdc55984b300a6062c0fe8bd1075a24cc4d088710b812f4600288f91342106c20c8405122e25345e682290e2228b206cc0d9177b161c047456d8a4a15b4682864b10ee2c3a5dbccc11459036600280d8972703d43db49059726106c2028904975f005400688369337266c20e89d6973f172c2ef8bd6972725fc207890681cf039c0288db2898b0fc4171832283d314cc17984c4818b07240e681e9018a090a157c5250ad20aba43bc3a710ed2e46009801b003a210a5c3c01b0026007400f4b6b80360074009883693471b2c4d14b618942123a251c5db09452d2625b83b6960b0ac45294551825215424f9c5af13e52bee02780530abd2bb6027805107c51b3e36486cf199d2b7e1b38d629597176445d4ac984fa09dc48d44d19ab6156a055c0ab09a1078605581e082fb02ac0be437781560dda55cc0ab1c052ade0558e0e956b02ac6fd40d1815603422a2c0ab0a891e36055878c81cf02ac07341538156054a559c0ab17792a860558d68952702ac57d4a9181562f6a009c0ab0025006e055801a835702ac0d5499581562652547c0ab16911a8e05586a2834702ac0d1401d815600724d7c0ab135d11560558454951702ac5454a8981562a2253bc0ab170d08960558224847702ac11d4a7581562ada516c0ab152128a60558a8e815f02ac05749f593ea0eda512c9e3083a26824d1c2770d0e190248cc1f30ab9243e55c89a3084e24f2339cbcd16c210144d144a38252128c2a945c38ce6246420e890688a71cb46fa872b08a6170c487869911fd27960558bb1132a004c62549cf82022cb2490c0330aa5001600286ed180e2792002c005139d01962b989da800b27942c08921000a0aac03289e50ae604044f285650d9a1b244ec89dd0b5e2e0c5a9899d082236cc5e64921800a279432e8aa117d10016055806513ca159400286cd0d9224bc49889350ad624b408085af16a610742148411084e248c47e892112360e8c6d9844f19820acc6b48c8a80cb27942b980ab13ca289432e8b3905562a845f486cf13b2267403282171852285c5e6894907460aa41bd8cc103ea02ba512c9e5000a302a50bc41906ce2ad441249f3945a32da4f2c08f139f00144e5c9330fd3348c4ed47858d0e1bc63a489e284431fa41db4005800a0af41d686cb0d921e144388dff139e1a1c37882210c811e160518784938f104466747858f0a20ee4e389da800b00143c289c7107626824e3c65b1541))) (q (q (ReplayFast.packedGroup 6 0x95c37583fb080214ac26ac1f1035107ce12b88648017002c3e7414b873a0f0c1e08111024204361428834816f35dc407400b801621da031c9e3144a1bf4667400b9bda10e42c38063016e2f34384810d113a1cfc39e85e913a2052c005895e82970474684898914022b9a086c439103231b44af811d131102de0318ded0b0e097408685e913a225044af838908722754264894703c2129c32d80b70ab504366f680630b0e09744e884391282257c4ea836d071226a4464815f029613244a381e1169e2114006802103e607f467d8473101e20444ff89e911262d6414c810c80c737b42c384d500c62ad43fa808f13b51fd65e6839108721c24420836d0bda17ac28285e91742202c3fb89ff0fea1ee4407889708e61cf40fe82190c0a1a9c5e888af12ae295c32c8bee97a3047468483c9031a0e7c6d680350921202e2f4843915ba2b9c09d8d090bd2202c4b24ab5956a018e26a8ded0872018c5e6870919a22dde44e873d00171014384843907121324636887910821a9c407826704ea27fc3fe8c351a322b741f683eb01ba002a05bc6e5069d018e21c8389099217b42f585050b0e09741b68063119a26b44a481e119022f44421802104ee19640358b7706da196413b843902be3374449813b0536061405b81fd10c211cc61788110f2227a40a180f516b1018e2c380a302960db421c838909920eb42f685eb0a0a37fc4a688d5136a21c40f08837175e01ac0318b778fe61fdc4ff87f510b21d9c4078897181230bc5bd86ab0e861dfa031c11b00420db438885ed0bd614142f4843902be33744498ae702760a6c0318185016e29d443a81bb16ee0ed226acded0b0e13545e684390e121cfc44e87fb10360a5456e813b10320db4636847303fa32245eccbd912c1322608e818697b32c344b244d59bda135455ac941146b2584448c0a312c9135621c858704ba057c5ec8a3509aa270446689ad1292078464082771122210a26acab5119a270426a8c818e22043c1d5819f19c2100417e82f71912071c0e4808b0b96006a26ac36d03c210e44d6884304ee19646df84d495930eac0cf8dbb00352ad621c8bd9129128d621c8bd9156a2b2421c836d1aa210e46d5836d03c2052c0af8a3504ee19640108a4310c2227439f87411ab21b4438388110c8611cc2448499040e08646994ac98e222b244a681f90276196445487f30fea225c6ac4ab5990210e41b68dab156a35460248047009619646a84dab8146272255ac43902be07840a58a3500421354424885513fe02dc14d8892946b028c41b44d58e2236ac2cf872f09aa1a6c34c81a1002507ce0448711039e071c2ef85cb03e60674009869905fa18bc1938677156a1a941fd8741146a2b9a640c43917b2028c4a642b58dfa16bc38f888f103232743f7875f056a036a348c36d19022aac2648691102204241c6890b0d561a9c3ee87d510460bd43274ded84ba377a448c02106da19645218861113a303c39f87411ab21b4438386ab1022190c23984991121290e32c836d103202dc23986071485356642c89e90e7e2b8c3688d59077502de1b688190fa211cc05b8b7a9b931c4417e8319173e1cba6dfc84910aa212c51f881910b21cfc3a084730e0e1aac10c8c2f040e1dfa6d5c11b0c1607f4035818c9b43148c5c24d9d81122c4a630cc6107a5366e088812110410c7e20d8107063e11ba448c891104d36266f98bcc977709e45dd4d77947e27fc6bb4ae7870e1ba457383d498b30b4462c805e9aef129c4058d698276231a6adc28d106d356629b8642918f0f441ea82950daa2b8c39e85e90d4a231a0fcc80b155207cc37481f889ab046c26a4d2f817618420a5c10f0295306e1ce871118360f0a694c35f083e11b2690c0ed1be528362118a0c9a3f041c4f74891840e2242506ca0d17512e665cc873c9a33012402583d09a0f0d7c1a04d05883a351267bcdf3130533462028d4482970eac0a5887293132c1c1e183c9073a0e7c4c48845053a0a344a344c9883213246404c8983d6117a62dc1a1191130061ce8a3897b310645ec4bbb8936190a5a1c439086e25a2439c52d10e52bb617b8dbe93eb0cb4057425d8b0e2a5412e4189873601cc4fa818895132a240c34189824a06241e28dbd009e0a0c6d0848f0a9d27d608880a782920622028c04f00a202940538aed12e61172298c6d50da227d212ec5870dea1d3c12e85310b370e6c5a145318b0e097425886f7026e196c4ed86f702a233dc51d8241896609040c541378736166c62d8711026e0064534825904ae14c243bc58716f909762c386f7180221dc501874f10ee292c2c3825d17cd164e237880f102228fc4f48ae3076d09760a885250b263414089825d19a1261600c8bba90ef161c37b865b13b61bdc0a8813710ee33dc5e680ed0966062c0fe898512c933de0a88ab299df0e8c38881e11982312a565cb050a9a171c5654cb7873605445238ab3166e044409084908b370e6c62d871107820064008863104ae32dc298c6eb0802166c2984cd78836346c44788190fde03ca555c41904de2aac6404cb782a22acc59b849097f314cc5fc4bfd816228b25fccb05196e15320fcc1f907f92b860ce8ae081e7106c5fe8bf9071e03ca5fecc9d041a11bc5fe847499a305442928b2f1a3e0f7a12ec7110746054429289731982312c12e8a3888b7) (ReplayFast.packedGroup 6 0x25fc46f86618cc20b824bfc36d0cb211cc40889e910b22f0a006c89f11d6003402c881110962254687847318a625ae3c78c4f0c2101664f48dce801b1c4438c841b11ba106447080d1113e23ac47780ed021200542ef85cb11262b2446f886712ba00345fe40158e2201641d187b10e32034439780150d361a641218651010a344a4aec36d08e6203c4098817147e1f2c42882290f1e18442898d330e7a1c143ff877100be2dea4aac0251be218444d980bb04ce2882483c101181a085c6f8878f0da6241a3a1c74302f11e664ff829f07a51ab638284390d5a1cf444e88190ff62e2423947519a661cf2230c7990f3a28fc409884d08c118de13f85670202085c0bc8751101e28fc6bd86368ea3085c2b3810102f22cb413f826d1a1e2884030813d0ea124f63aa877100c1248e0a28633871e18ca483c7750e79241636987050eb9162e48a8c3f131a040446988d11362271450883bb12f21b5436d8a2d09d22c7c058849b121620e44c885bf0b161cfa45dc0251153092454b479792de1e5c0a24637963e018431b87710fb61c143ff47918db60e341c78b1f09361d543b8879100c2024c0a246b38f1e1aca00ac015039e022443348938e32034438885df0b962b2432888670d320bf45d1450b8e0e17ac39f448b891612244d48b1f11d5119e02488c9139e227a114c7070bd6119c39f40d78932138447982170c2100b601688a901ae08a2198c8190ff611cc449820704323572114c46d08de224c05e83310a150806114800b1a462762081c201020522b62938d02845308a443b800a912f07b42fb48778afe2a52081c77f0ebe35bc081460d8aea2df22a2c06f1ae202ba085c51d111100be2d78ba9111a21443c78889105e320c21c86fd110628fc39e8507111e20644ff8d1915f2183419a810b0efe1b6c1ca8b63005e14ea28ec85b105e33fc29d44f192c22a0c2868a73108512a6441888f147e20646518b8c845308a443b89d0865f20643f78801065d08a611488771339097669189128453002c1148a7315061434248858700e6198453e42298a8a10e4005822904220c7c6cf42298b0e21dc489800b1afa12a412e80730cc22d9425d84f10452147243bcd2300152176124829e8d6711cc359861082170f4c08583d4901710143848389087227fc3fe8a3f19ba0fb45ff873f01ba1634613478f8bda2fca197c709080a25741978af28eeb11cc3088335189d1ace1988c4e8c6703d46d0460d843211cc060861082af2a0c539884519322a7a085c507021614f436981570e7a1e5419c83fe8217141c06b81430f221e543c783ff02160ce40178b988bf303d465745078a0e14143a04229845201bc0878db68a8b09746c9800a89a7084420f846e862f0db4359409d88322872005c00b13b2002c04e42f3922a321c5838c7d079106160e381c901160c5c46585e0828f1a1c32c871b10ba35aa005c00b10ed00de50a89ee80170bcc4ce800b05e609744b585870a4a00dc221897f028e044c091854510c5051e2928b710b8e176445d818515ea218c0a385f7174100de179892304ba161c00584c912aa2b44292896b006e044c091886309a614942a2c80b134100de179892304ba161c00584c912aa2b44292896b006e134e4bf89050e1200f43f28cf2807b27fc51f8b95115100de5b885c70bb222ec12e84c912aa2b44483852512d600dc3f281850712134c01e893c830b18cc3ba403d8a9e268456583ab007a218a01bc5250a9e09744b589ff1152268409d8acb101615741d585f710c607b401b818485e7161c1798b7c8947151437486e10a4e14a424983fb09460bf400944ad91b6151408f86e50dd21b8429385290926128c044801305fa0fec20081f1156e279c22f834d0bf10bce12e82f3123e002c2c3892f15a2132447e84ad12390bce179860d00151fd614688428c1b276c32d8a4a89ab0fec26a840085e7002c2c382f30993149457d81250a9e0f2452083c300860e7c24742f38016161c568852504ba0bcc4a884390992203c4ff8a3f0c1a2592264c9010422384423942f384ba161c00587f5071210e456884c9095a0bcc5e689050e1235145bb44ad88721494108841b08de203c40889ff13d233744f7813b01da12b42af42f395a2149447f891710160bcc089812310690bce292880b16e2153c5fc82f3075620d401ec03d00862c4a405c6310ee91fd6568890308360844292827712f60db423a8aad102203b44f48b71076e2b4c1c38b048eeb0ea451c476d97be157222dc21108b5183655484a71ad1156e2ad80191835002e005899d115a002e0058c228c0334cc685873c8a8f1d0439f87071a651186608847282af148c0a140b781ea1182005c587001637b40ab860d0bd210e4108831f016e1bdc2d88be7042210e41b68473102e214440a87b9101e28fc4ff86f70cae17a45d08ae70cb626d460285470c021b1c345894d0d6f29fc6ad83c08a8f34642f685eb0b6a184428a862318760a6c2a340b7887225944b08e11016e11ca306c1570eda16c421c821102be0db4239880f1022204c40b89ff147e27b43e5885115c61d0439f860d07aa0f4c28386a70d6e1b4c38487070a2a144c09d8295179a2f641ce83c3078203b4131854105a6122401388270eea017a3b6c43904220e2420d8cf90b260afc3b6455b8e220e7460d83c104b2)) (q (ReplayFast.packedGroup 6 0x14542398ce9101e1a9c4ff896f07a61f1442e42079a66180410385468527159c29e8c71094e253210cc91b115624fc10b8c29179a1c442b383cb07461ec402882a9015e02c40a180f504c6253432e82ab0525081e1ae85fd19d1073668784730c0217b46084143928622ac49f881110962254084cd0f08e6314c60885ed0c02313c45c40f5842e159c08089e913da0eec043889d0ed62cb43c8817881e71064455893f0ace04041b6813901af203c4088813147e27a44f6879d0bce09dc04340b78f1e26cc29e4087981a0eec5ab86d515c616b402fc73d002f17b4699400d8402003402f843911ca10dc5e683a30e2210c444f88eb11de0ff40c780171762021c46e8a79042216c40da88f50f5e1eb43b2881101e6081a043c711002a06843284017886e2f34388843911ca0e8c21883fd031e238400b88dd14f208442d881b50f5a20441b38474802f2384218843911ca10dc5e683a3002e237c1ee82ab11f1005e388843911ca0e8c21883fd034233843d881ad031e0fec171889f11d623bc1d680b70042042409a8867116e005c18082ff03fa02ac3288087015d02de1378367013a1d4c4078811187a1f744f483090c9e0edc33f8c64813b09bc1b3843b087a2644485809d0fd61f7c183864f0eed017e100805f11ce02dc53c8402816f02dc5d6826d01ea2dd43f28a3f1016035c47240f5913e23ac477810901ea1d6c3ac8795039a22745ff8c3301ae050c3af88e504320dc467d41cd87160cba06bc7090a7e23d205bc70915e621e447a87e511be28fc405853f11c9017e0068201113e23ac477805f11ba29e410885b1134e203c4088a3f0f5a27a44f681b7077e0ee401486d50db60e341c78ae30e7a15043b085eb0d4e13b4413405f840202dc3888305001a00541988893098e073406b86790d3203b40fe81c103721944237880f102228fc4f483bf13de0ee402f88e50daa14fc6934331913e23ac46f8bad048a0db440888131bee27a43e583bf076e34dc08480f5071a299c19c8dea816f08044708331016e14dc473453f8e7a23e435285548a6f29c446f8709118a203c47c8a3f0e7a23d440586a50aaa239205bc201001a238405b88dd066329e4555822991ea081e69188de816f0f9c47080b70aca081c1378330840f231440889e9101e28fc44f88eb11de0edc57185eb11f21a446be88de816f2384462881113d20d9c44f88eb11de02dc5dc83b9077e0e341c78a6704f603463b08bda816f238413e8109113e23ac47780b7040e08641b388c5102227a41db890b0bfe299a05bc71107ce227c475846f0b26203c40888170bd628fc3ee89e913da21441db86d50db60e34485873d0faa02dc397867906ce1a9c35582f5061102de47588ef0b3e177c2e586110a76194427086631045003638c82010836106420288dd11c22f340688711002a0034218843919c2239443383a3176236c4009400d8402106c46e841911c210145e68711002a00341d98bad11261cbc0e680d70cf21a640e081b90ca2324c02fc58903fa09fc136826311c2227c47588ef00be16b405b835506e20d7419182e30452225414b81d104860b860638660852f342c52b8d330c521e2a114c35d06e20d5444f88eb11de23e432e860103a2090c06382e0816f16240fe889f11d611cc4078811102a28fc4f687b91af614fc24b863b15de1b1c36085111a66074447c8243018e1dbc47a405f80be343c23983710452225444d89ed10a202dc3c789f6845316246bd853d105e21344b5405f901e204451f89ed1af614f200ac5df0d361cba006c0150402106c46e841911c210145e687110e32034444f88eb11de00340fe8207043211ac06b859f0bbe172c4498ac911be219c32c802100be180c3038a4310ea227414b86c681af1c4438c80d10e5e1a6c34c86510342072c044831b110e219a02fc46b0432081c44f88eb00b2212c436889500be08a42a38d330d89003600a8201113e23ac477800d0aca035c198ca9511bd035e1b6865912fe11cc344867b101e204451f89e910b235641dd85eb0db20e341c7882717761d8200ac2010836237420c88e1080a2f3444f88eb11de03b408481cd1126237c32c80d7040e086400a85370c06290c430889d0c8e0a5e344854681af080420d88dd083223842028bcd01da073444988df0cb20db407a8109113e23ac477800d08e614dc4078811147e21646ac86470c8617ac3448ca4802b11ac10c820703fa1c4438c841b11ba106447080d1113e23ac47780ed021203d40e68c5b0b3e177c44986511592237c33188670112071c32c818f01ae21244278dbf187a1ee43028bef0029035e32c889f11d623bc02f80150e0e17ac11485210f12226a00aca57104e00543b0889d052e1f4469b405f81ae144c34486c70a3a21ba00ac6591a661ffc4138c090ee21d843e5805f18ed00361008405179a227c47588ef001a23941c4801514221f943f6876513fe28fc509885110260f4c6068d0f08e60dc460886b30bda0c562d68600802b1064470841b11ba227c47588ef01da07342cf8893002a237a0e6c7110e5e1a6c34c86510342316c0e680850636090c0f583f8802b03d4084836d12ba0cc428a88550c210036100841911c210145e68711083623741d187b1001a167c39780150cf21a6c34c80ed0ca206842008319062a0c6c0e58243018e) (ReplayFast.packedGroup 6 0x10f421c8431001a085c6148bcd0e22159c0808ce1010e20443cd884b1ac61d4c56f8b2d02f2311c1b6813b01ea0784068886500422882043c095001a27a4043815b84fa2bfa04ac00308ca106420d843d087210c4006821718522f3438885670202080404a879b109621b42338b2d02f2311c09d815b13221e4c149824b84960a5e5e789028527001c0a2424b88621c446708567042e056c6238c53087610f421c80f503c2034443280210431056e28a8d6502b6184210cc78704320ed46028a0e8433196451040f5979e24e204ac00308ca106420d843b087a10e4218800d042e30a45e687110ace040410089ed0916021c48183a3012a145407a879f0f3a1ee442686110c1e056e2cf87390d861cba07acc6b1659025610b8c29179a1c441d183fd1146159c080809504ee23f41ef8d2301c9021e00184390862003410b8c29179a021c45980d11155021e006821718522f3400184310e223384100856713da122c21c8101010e025c058851501ea078400a80d110ca0084044815b04c62c4c5cf8bd703420ff40e586e9048607b44ac415b93da30344f4871100b20eec2cf85ad070e1b5436c890b0e5e0fec411867905c60426353878a81eb27b4388810112720e8c1fd80f5042e159c29e86110a3e2154375876b0cea2cb466f8b1681eb167c397876301e7337c1ee4087842e30a45e684310e2233842b3810113da303421d843d0872021c0f0809501a22194010826d12e227b421d843d0ace26443bf87d30c7a0bbc3ac82970b5a37ba068c711002a07841d18bb107fa06841f1409593da30344f4871100b20eec2cf85ad070e1b5436c872f1a660fec61b867905c61e2c52b4087842e30a45e6871119c2159c080894312721e1c1d183fb0f620b8c043827712360f7c691815a810f27b460689e900b20eec2cf85ad12de1b5436c872f1a6619e43c54003801a08040018057842e159c080846f1a2a203c40888130daa1b6c1c4838d071e28fc4f489ed0f3a1cfc58f8aff0916119c59685ed00622bc2001c00d042e159c080841b0006228c486890900ae227444a88190fde1dac3fd8d0f08e62cb40bc836d06e203d41d78025010e0424481408788e60db447e800f122d015e10b8909121a228c2b380571022212c2398c5306e20b6a02bc21718522f34484890d1146159c08089e913da021c481838914b204fc50880d1012a0dc4239880f102627fc3ce83d302f2179c12480570eaa1ef43cc40d18202159c10b8a59028204fc1c48c0d0526092c407881313fe1e741e98179049200940794087842e159c080808706e211cc409879d0bce050a043c3cb0ace04044f689e91212228c10b8c29179a021c068814384ba23f2079ca970eb21d84356882312de02de24c85428007003410b8c29179a1c4407980150ace040410081430432000c44e88951136226440c87ef0ed61fec4f688511a1e11cc59681790916311c1b680b901ea0ebc01280b7021322a41e940b7842e159c0808179188e303459682190e2202da07ac101142203d2001c00d0202159c10b8143043230a45e6871101e60054100850700060dc428a84731022204c40a881713d227b43ce87b910a2122c60681790c22015c2cf85ad098e19e467486c70d4e208c48583bb04da18ec2fc87588007141c0808567042e086400181088433012452c88b28007085c2b38101000625b4622838914b20504415883313fe20643f7876b07a6343c2398a1102f20afc51041098a0e085c2b38109042e159c08089e913da021c1d782930432296409f81410496203c40989ff0f3a0f4c0bc8249004a24f2125c5670202303428382171a1e0c5418042198526159c0808c0d0a0e1c4410b82191026205440b879d10a22cb40bc80b7816e167c2d684c70d320cbc5eb40b7804a159c08080b7060e092c124835d0d560cf210cc2930ace040460685070e22085c68783010b3e16b426386010d3217b410c8bd68603085c68785070ace0404483853d0a86215436980310ed61cfc0bc85ed14410a4e283836d04ea034409c8a0118f5050e006821718522f3438880f3002a159c080820107960a4c1808143113a225444d88190ed627b44288d0f08e62cb40bc848b188e0d541b6805501ea098c1d783070b3e16b426386990cc2159c0808c0d183e0cbe0d08636860f085c2b38c470f1e2552180c3a301622eda0a1c5070796085c2b381010286001c6228833105e20643b5884d1a1e11cc5968c110bda34c20a1c507042e159c0a181099022212c08442db839a0b1e2d685130c21050e4f489ed02850a4e233879d10262334239836d1a46229a0a1c5670202085c6148bcd079603cc388808704c60ebc068814300a228b41bd87e90cba0aac16d41438ace040460685070e22005410b81430b3e16b426386790d32081c60f85ed043306842308636828714f42a186d30e7a1cfc35586a709321892068c56702023034283821706da09d413381391026205440b879d0f7221445968179016e0b1c2cf85ad098e19e410386c1027a0342079c419128624fc10b8c29179a159c08080f3043224e41c48a59028627a414983bb113a20643b587fb1a1e11cc0bc83d3017222ea0a1c2170ace20443cd874302850a4e0808567042e296409d8389129205044a188ab127e27a44f683bb181a0a4c2cf85ad098e19e4103809506e2))))) (q (q (q (ReplayFast.packedGroup 6 0x40432c880300b601743bf875f12160eec3f687eb142627c46068c2e801b1d3c10088ef11d6227c47b88fb0b8216bc5d4888f1032009446f8753001a036a012ccfd11f1003613a82b480070004006820100061d3c4f08025126200a667e89de804b107446889b1138a298a006c2010002000c02b83ad04021d3c001800d17ee005667e8a24801b2e0c46c89b90ace04041d6836d01ae381a001c8ef11d6227c47b88fb0b821bf42d788f51752220c44789ff147e20643f7873d0e7e091435285ed11f2237c2aa88e513de00b41f2400189fa080400188f7001a10c421c843712f22f341d1871107fa0fec0c782e3002a00040688915178e00942b28a951262383413b8df8804b040446889b1138a00943cd8c6b02e5009608087ad13d22ee40d8882515fe167c2d485bb00521b5436c838d071e1cbc3ac867901e90006218843912f210dc5e680150e220e8c1fe818f087610f4080894b06ce000448a8bc71bf2285c23a826b04f60e3c4088aeb0f5a01e40d8400192960d9c218843912f210dc5e680150e220e8c1fd82e30876040446889b1138a06b40128565152a24c413788b7077e084c0b787eb132202743b387bf00020a841644025886e2f343888431087225e41d1894b002a0fec08088d11362271404a881108ea084c4c880250fda284c079871107f61d8c33a84c70dd6167c6f04025904a376c57f40158836106448a80d112950036100800311ee23444e2800d004a00544c68c3f08ee1c241c587e50426080c3fe8a3f07da30cc39f858d0f0e211c2f84025922a2f1c18f846f12f220444f48aff13be003c0124015802a159401887eb0eca1d9c409806680632bfc54a802584ee24c200ac1ad0e221c64063894b002a00c440887f30f3622540124031835a040446889b10e3227a44f68bb9104a2bfc36d838d071e098c58f84e902b200c42c48759107216fa063c10106ce23144078811147e27a44f688250db62b8c6e38a66801b080400188f708361064202894b179a003440887f30f361f2444a802500cf15940634025922a1c4400a88d3004a25e41c48cdd027e050406781fd0426019c2e581a102b6069439740678e22078446989b1138a2e1c564806709b224c40108c7a819f0e24388810111a226c44e28d0f08e638341b880670b12172c0d08d7b0c0213a455f8b5b010f20cc3f78a1080cf1c440f088d3170e2b240ac828909b1009648a8711002a078408088d311a226c438c83a3145a02c4042810903fa080c0ad8b871592056433184d904c6008414489310cb22fc424c8547004a1fb4509875d18821b4c3a84025877635cc36a838d0e7a1aac575400d800610644a5841b122a10145e68711002a080447b810113d227b400685651a4e019c4bc8a11019e098c04381590b96256409d802503fa316c2ac8d1682b31c440f088d3170e2b24589808909b1033e0fc89de804b25e466e87f10049021e0f088d30a5614b42498d9d170d00964bc871111ee23444d889c519f605c41b6835d06e200940308a210ee20744136875513be03540ac81f880cf159420c894b083624542028bcd0e22005408088d3145a019c043889d10321f44063ca9512623834239816f16f5019e042871103c2019c063801f02b62b22043c8d30e2228b404283a3002a0784043859f0e5e1a645c3815b0a56033c37586351966196c25d408791a61c445168085074600540f080870776098c5898b870b9606840ad852b1af6033c37585410c6a125c3b740878db615044ef84971966196c25c400d93da27a400184191296106c48a8405179a1c4400a820111ee040446989b1138a021c4bc83891422003444e889910321dac3fd87b919ba0f4c4ec813f0282092412581fd042611ac149859f0e5e1a645c3827f02b614ac4ac8aeb010a17d44fa429391a226c44e2853d0a8614840188aeb0d5618f431d86c08497343c239817906e2009454b400d820227a450889ed122a1c4400a88d3138a003452c8cdd03fa084c10187f90f4205d4125859f0e5e1a645c381a102b60696044831b0349092e01281010a7a1b4c39e86ab04ee2882006c10113d228444f689150e22005446889b10e3204ec09f89d9001a167c3978699170e09b42c481a11af613a42df827f0ec220f2006c9ed0e22078429e800d0da6022439f801f0bd20eac56488730b960f5a043c0030832252c20d8915080a2f343888015040223dc08088d3074628b40428087113a20643b5810903fa056c5c386991626131c131859f00b1056e2e58dd8821311cc0b98e0d02760f8415589de810f10644a5841b122a234c2028bcd0e2228b404280d113da27a400a81010e3200342cf872f0d322e1c2c581a104c609dc0e5893115160b82006c9ed00b214f4131851f0da62c4c39f8b870bd212ba001c003001a085c2b381010402021c44e88951136226440c87ef0ed627b442887b908ce2cb40bc848b027627b421c82170ace042423a882506da1e42084c217087210c46148bcd08361064232824a812b27a40ad4087812a000c21e84390862003410b8c29179a159c0808201010e0424408879b10961d4c2338b2d188e264409d8793052e16c449141098e22159c08089e913da2ee44128aff091630342cf85b10b5a0e1c36a86d90db61cbc451890d07f62c7c33c82e30062242c07ac1091045021e04a80030876) (q (ReplayFast.packedGroup 6 0x1c2410b84731a1e0db4453891f123624944948391185a050409f8aaf002e24bc09d8a5707fe1d7c44e87a91002066c1f882ed0eb2008441083a10a5a03ac2b989188173167c5e687110e5e19e42d882170ace093c05c8473101e204c51f879d18a205cc079813b0a0e16842d685b1042e07440a08207136a26b40fcc57303f107461ce8939120622d40f08115024e312a079c2170ace02e423988130f3a31444088859101e28fc4ff80f281732f341ce85b101720db41338a8319b607441e0426791fa246c0f08115024e2082127c39d15aa29a4126803f049e0db423988130f3a1f2c0b9813b07c20a5454e424f91fa246c08a8cee81b7000402b809d004e16842d682170ace03b456a80db08e6203c408881313fe28fc42c879d18a203cc3848c55002d03ce2838ad50b4216b42d8859f042e2f34388839d0e5e0f1c33c824b01e60f540a080f5040d03ce36a86d901e6005a125c93912062abc190828d1b52219206dc0ed039a2b5429a80ff0b4216b405c870906ba0db449488a7123e24941c88017113a22543fd86dd15ba0f4c1278a96817307342d8859f179a1c441ce872f078e0db447e891b03c20c841468da91041009e05c8026818f204c40b879d10a234bc0bc40b98ace085c022c3710a2a2934239402781722f3410b8567018e1f8c01388ab0492228c4598ad514fe2c1c0938044804f02e45e68217018e11cc2b3870914ca17b4282824b01b6212442a884b147e1dac4f6873d02f2150c19a875f0ee6009c1b6806081b702e41258bcd042e031c3f185670e1229942f480db049a3634616813b04bb2a0c12e8d8f160e124442185730ac109360e68a8314d233640e8c03f1989036e10b80b904962f340638719049a1f8c10b847318de159c3848a650bd614141b682c7123e249406d8c2d113a225409f876b13da07440bc80270a85093610b80c708e631bc1b68c2484972f3410b80c70fc611cc2b3870914ca17b42f5850501da03fc0788ad5039a092c42489ff0ffa28fc39e833507fe0db43d4891f17a6066c1c8881b049a0fc2125c567042e03c407f8bcd018e1f8c637871903a31844239870914ca17b42f5850506ba0db416386b90d761e1c5e9892501b6209c316889505da1e2a063c567101e20444098817147e27b43ce885118a2031a0e6ca8307920f0c145828707422032063c70914ca17ac1638c83002d02e610b8567039a34840e8824b018e030405c870a849722ac66d836d114d07462f6878f14ca212c4f68b5e818f0734690839d0e22031c1e181d11506336c1e0803f101a0384071898108020d2460041d1842e159c0e882671092215442589ff147e1dac4f6850702f2150c5af84890495099e10b8567188e314c308836d124a0d74627889d112a1dac4f681790dfe150a125c0270e7a0cd43af877f0ee6069403040c7839a0e743888ad514d2014401f80c71506344462580df01c2038c4b98401180219d466f40c79a42085c2b380c7109221544258a3f0ed627b428381790a862d7c013873d06da0cd451040c79a42085c2b38c4718a618440d9836d124a0b1c06341b38ace1844629880f1022204c51f89ed0f3a06ca124c049008e012c6e141d186da247a0e6c39d042e159c239880f1022204c40b8a3f13da1e744288611039a02ec50c8178839b159c3088c53073a28640d9c56718a2150c5af8c4d0912005a0d8c9391b92240a0d2c39518f5008e011877682e31c441ce83fb0e5e0b8c265415b883e11d453681b482b31cb4388858e81031dac3d980f7010206ca084cce7105503d624680f38912191206dc78f0eea1cf438487050e0e10b4404882681af1384272851c819f367c48e40c78d7a11cc68780c706e2295c44a8859181d031e23983710399030e5e689610e1210dc2b9873d12ca1cfc65d86a5094e2f242f48c20813b000451a40958002258c15e8e11042e159c4ab88af0272203c4088817147e27b44288c530c2214442898515002e25844b28cbb0da615cc2538b9d0a75021e3928dc080f31c445e6406798ae237202bc20111ea0804217403194ae11340438c0c80531c4439640018002270a00bc73d002e1cfa012c6d10fb1000e37e82171a820efc3bd899101fa323c1b5805d101e204440a8b01147e28145d48d470b661a1433280830e7617f406140018006000410088f313a6266c4eb80250dfa26f44d488c90e9e00a4018892d19fa2752018c36d04ea358c58088110cfa27a45028d471a761eda014c43b087a1bf44de89a9119200a41b889911a8200b63b288891b4d00a66b18b01102219f44f48a051a82351a012c6fd137a26a44648c6f145e203c40885eb147e27a4502873d0cda2ea433284ef10463504411826d04fe21ec48580ef1a29005648a8bc70b7a2832006c05b02f1000e0008003087a10ec00a800d0e9e2784014841d11a226c44e289311c1a00941338275005a19b444788190fde323c69e402d883a0404346867d005a20446478d3d14ae1d942d38889175100b64f48adb0772169c6324025883a1bf40808aff155a1d941098889175232146928d4c802b0004001843d08760034080874f1706159c4dc88d9139a0054012893519fa278a012c21706da358c5568bf51022204c13389e90f3a179c69e40158006000421e843b001a1d3c2328015075a2fdc13b8b83139a23644dc82170ace) (ReplayFast.packedGroup 6 0x2372017c201000e23ec000801708b623742d7805b11ca01145d484a9005d0116210898319ee0114470405b87360f0456a8c57050a341c47040178402005c2188439086e25445e683a300b60f74155896480b7259c471891d1c22015a00bc9670b5e1bf410088e3042e159c4ab88af14ca17ac2f680b90c22016c00b40b992ce1bf44ad8957115e21544258819140a381c4dd871a808b078462b40178dfa29942f580450d0e361c00b409d82161c6a02dc69301ae2e3a02bc5af0dfa1a1c32c871b148a223439c88511aad009e37e84211411001e1008057013a001c01380b900b600cc1b380db12f2107c104846f10221f744078a3f0ffa27fc15e80f3131a1c241c8881b08822b9461983ed0e7e0ba40cb829f0be220143e140f38e220e746f983c1193e0384200868b05c60c22019c0db12f206b44a58cdb1a220a1c0e6898d070e0e8409880330fc6203c4ff83d3052a277c32e82dc81b706b400789de817310c421c843712f22f341cd87111302036c1fd405b80b625e449882091c1a11cc079815b1a4d016e10481ad073624c41e08ad5007e04c406f83e1052a383432c89fa804f001c04e8915004e365c02d4027886210e421b8979179a0e6c56a871119c2009c1fd405b800e027402b8201017205ac4bc893106be016c2b28d2702b611cc0b3816f02121f1c513415b8aca203c40987cb021204ec0b482c9052a1882084ca3f13fe277c65988c680b727144d8893106be25e402d82130406056c38c817105361aac084889d0ff61f441e881650591042639e87410daa0424482417192f224c446889b1138a1d7c3bf86590d1605c463c82cb04ca069429187f30fee27b43dc84e90a2d05c63e387c913fe2ca40d2405b93622714239880f102627fc51f879d0f9606c402e805b18f605c436a8c30836305dc164813b052a22820b8c80f147e27fc4d889c518f60e4c54b89d913be32cc2b988c682d724541cd8ad514d22c1c643825704aa09641f081f507ba294c09d80ed12620d7c38c816b131a117414e80a106a220444f681710486159401d86f501561c94393867682e31c640b081fd0076167c055870d1bc505ae3888401180206fc2ab872f13be0d2c32a4161962a11ca05cc0b91295056e07f80f102d605846ae83d114be0b22079c8d113622714239880f1022204c4ff8a3f10b21e743e5865916520b2c1698c0f05360a6402e80e91a9e31ec078877f0db22b8c3ac85ef0fb2190c2758822817329fc17940838b6203ec21b82170ace02e4599400780ae085c04e8007010610c421c8437179a26040c780c701f616c41b3815a81b72b540708026818f0e7438883fb130237cc07080271986095c1e04083842e159c04180fb0b62134c05cc0c70121020e10b856701722f34384840708de203c4088813102e1ff451f89ed0f3a21442838bff18a6020c1e5839b15aa29a40768173027615bc1f083ed07de095436d839905d604fc3cb853c8107085c2b3840708de205c4288c5310261e74384880f147e1cf45ff8507102227b461982c70d4e020c07980930866363448f40838ace085c203846f102e2144163836710261e7462888110fba203c07f8083008a18443bb86b5061d02e66f980ed01720f2c1ce8711042e159c1b384731022204c40a87dd0f3a1ee40bc817300aa04ec06d8045012602cc2cf81710e5e19e4577830b0cae0b8c20081f108be0d341a182df125e07e449940db842e159c07688130f3a05cc0a0881710a20b1c629880f147e141c40889ed04921c44048859f0e5e19e46228206817337cc182821706ce11cc10b856701da204c3ce817302760e7405c8a831b1a0f841558cb081731c4409d80b912f607e44bb40b9873a29a41f0803f04aa0a3a048c81710a2085c0d940098a0e31ec0d286d51b01001e04e8201000e10c421c8437179a1c441ce898107f600240d68df301c2009c0988939051a0f02004c39d0e220fec4c0800901c2009c49c87a71985009e5348051007e095c6254009873a2b540d883c6800f015c04e8001004e001c04880088127085c2f3836b0f3a36d2048c7090126025c04885b1042e159c1b88473101e204c51f879d0e7a1cfc35385e9010605cc2f3813b04ba24cc271892e81071ff42d085ad0b6203b407f80f10a6a2b5462a896f10461d643d5839703360942004c59f179a1c441ce872f0696167c388872f0cf216c410b856706e214542398ce9101e204c40a88170f3a1f2c3dc88510d8e183c32b85e90e66002412781730bce04ec12e8933123e24bc2b98d768013167c388872f073a16b42d8856701da03fc0788ad5039a0f1c1258009126623f448d8b9b03c20a341908da918950026048805d0f02374c1648083079a0a643bd8c350eb1001e100800100ae027401385a10b5a16c42cf80db01721c242b380070012203c4088813147e27b43ce850717fe1cf461980f38d4e31fa004c709042e159c38c8c6f08e6343c1aa836d001203cc5418d8d049204fc00b889d0ed61fec0bc881b00aa0a5416c803f050e331209fc909022a049c24340f38e120f9c01d88a7123e23f448d8925125207041c88c2d028204fc08a8127002e0ffc410889d0f520a14400819b098900261268c24800f1c2410b856715aa0734079880f10261ff451f879d0a0e2ffc39e8c3318a218043538007001225b41c882f081e7))) (q (q (ReplayFast.packedGroup 6 0x28dc5038056815705444ed40639266278c6ff80ab08c625944388a250b2e018c3438b69096e14e41df40ab95aa24cc6ff839b11f20474090811101562c3c4ed402f805e253a055c0ab10d2095453440ab852a1bf405588d51392245c1b686871b2216f402b8b4b149e1aac44780bf041a1f443b98c588157108c6cc8255106902562c28d7c8127043c60340918e8e2c92026c39b02a20f7c11b834d0ae21bdc02684b30be62eca041c583044a061c0c6814d009902061cd857102a2291c59b8d9a80b70484088849280af108c51140338962244a017ca6914e63712010c5811af9007e6008a6b1be6038c01f8492802f136c3898baa802b09cc3418c63059a0c2417a80471935001e00b801f1262118c299800112c608040178021002a2784003826311ee0c146cb8a69079229ac1e08bc706ca25e45e683a1026211bc4ef880f0cba27fc6958295103500560108017003e24c423185330002258c10088f71b2e0052017c4630a66000400b8963003e24c44a58287040223dc5418cdb14d20bcc5a18032803f00bc139801708c614cc0008963005e098c1e4801708c614cc0008963005e098c5358017003e27844a584630a6600044b1802f04c629a44bc8021040223dc15e8bcd00b606b46438e0d13be015c6e081fd08e6203c4ff8add103604ec14a8b0d13b1016e48a8b33101e27644ef89ff15ba2f8c40d401f802e252c23185330002258c017826314d225e4010820111ee234446989c50dfa00540d688850102321c00f8b7f01122f34205805b17521c742cf86790a02073c194832b067e1e32040c4630402005c47b8021002a06b437e894b0a6600044b1802f04c629a44bc89b111a227140f08bcd08160202017c4630a66005c010800713c2341c00b84630a66001c4f0802f179a102c10088f7004200540d686fd0002258c4d888d1138a020c6438ad512f202061c8808100b7220c02d89ff0532206a041c0171296118c299800713c200bc5e6840b040223dc0108015035a1bf40008963136223444e28247050a29a44bc839100b602065d4871d0b72169c040880f13fe1ff43338adc8103102c4d888d1138a10d464e8c8f136d016e1c8840b0dfa220c44789ff0ffa28fc40c8add1632110457283ed171a1cf464780dd0cd21634178402f88c6005c0108533000e278468384630a66000400b8963073a080447b8021000e278400a81ad1296078464383c7051a007c02d859f005d016e0cf80c51b5203ac04586e10a5e2b22017c533002e234c2318007040223dc01089e1002a252c0008963035a0784643839d078e0a3400f819f030a07f42318017004214cc00389e10dfa00bc2398811140a1a1c38d402f857a3832010c4630a66000400b8963086e26341ce843912f210c45348a3b15aa0f7401f80df04aa007a00bc4630a66000401080cf0042118c2998001005e259c10088e3002e016c15e8567042e256c4ab88af1c2204e44078813102a025451f879d0f72167c2d085ad01860034263867904d219646028aef12de081c3b080f1027a058202dc8e3019e09cc218843712a61c4421c895107460ff40c782bd087a10ec2b3821712b6255c457893701a2240470880fb00b6212442a884f187a1dac3dc800d0bce08640bc405b81f616c421e843b0ace085c4ad8957115e314c16386110a2a188c3bf8779010221d432c8c0480af07142e580ab15720bec1944021802e098c01083c107920e841cf8057024e0dfc410405788c608040488bcd004208a404181428043024406b80c1179a020c05d801704c60f041e486e907420e7c0768ddd027e30b409d8021024e124442185730abd008610b85670492016c62380ed012600bc00b8463040214cc11f81311b8200842cf8a6f00ae310c3fc40d781222f3405d801704c6118c10080c111ca0e44475889f0e120f041e483a1073e315c43388dd0042102462e880f13fe1ff451f83d315ba0fb45ff827081832c4400b40918122005a05dc017086e2f34048c39d04c60f02017c02f08c614cc00089610e3203ca030c46301e5015e2b38093058a024409c402f8dfa005c131802f00ae36645044057886e29ac5e6402f8e32118c100802e802f118c2998007002e03cc4ee402f81e623d2013c0491a61005e2318533040200bc2318533004e10dc5e6843d087210c42d786fd0002001c00b82170ace036c3088057018202ec030810b01ae0422030c39d078603b40bc879b0f3e27b46e887670c72150a02bc5670b5e085c623843d08721bf402b84210e3e223c44488190ed620bc6b18c511bde0d7c4c887730f260514596817701fe018202bc437179a10e421880570216246c691894882170e7466d83c1078624bc48f803f050a0f7c0aa882082132524079c57316f9015e1b6805681b7159c2d786fd109221544258a3f0ed627b45028c37190637bc5d4871b19ee03b46068b2d0a86051427586811599035e210871f140e358a013c4630a660804013802f957a00ba013c45b0b5e1bf423185330002001c00b85671412009c2058bcd073a33dc1e080ed007e035c13380930122229206bccdb1506331205cc61f1065016e10b8567109221544ff8a3f10321dac09c800d06d60d64004400d81fe0032017c001000e005c10088df005e10c421c88e5073628ec1ee88f502aa193456a8a6904aa315a022c423008a) (ReplayFast.packedGroup 6 0x9dc04140bb801602e6019895e812715d42c289a30401020e37e841d0cb2333c34386d916ce19b202dc65904e61a2c6948a0b0c8d01162ed85c90189002e02b804508c6016c00580830126080437686cf128a247a049c57f024a024446d80931269020e2bf84630e322df4041857f024a251446b809396da1534039818d0c361be2041cc191265020621c891f128a25ea005c05700b615fc0228463057a0204041800b099219ca041c0911839020602b805b0afe118c38c8b7d00ae016c022812519ee0c5c60c897a80b700cc02b804500b6055c496405b88c625d4376820100b602444eb405b92ea10e41d6836d062e0d044c184231282036a02bc03311e623e46d2808e808b00cc02b804500b615fc525818914f5016e496850913a9015e11480458f7600cc02280910b3627544e88575196d011601980450f76275c028c9e302b62772022c0510e3200cc23180450e9e2e9437a404580a200cc022805718320e6c09283c504c6161452386f70cae330437e871906da1a1c0418d9116961c7405086a50a222224544885b0292191c3ec84970c4e38542a78553118601ac29385cd106e095c00e82850d3e19da02bcc1913a9014601988f311f21c642318c190af62df2019c033000a018a019c0070316018a017c19f106d003e33a825f0c69001e007800700c61bb46c9891e801f0e6c003802f02be018c019800e809b24cc5418cb08067028c019400f925e276c0b289e5001d007e2188439168626041ce871114d637cc1fd803f01c207ca003c01f005e0db402880070d961bb4367867312da22cc4b88979042e159c02681391022204c40a88170cb615cc25389ed10b21e743e587b910a200341638c530cb230143ff87bd00ae18fc656864280af196424b84b9096a01542888c4901e50136026801f00a2001c376897900ae118c21880c71685015e01785670d9a0db407d8a8719e220cc39b861e80a3007c02680630d9e140c339401f873600bc0268063003e2f3421b8051014600bc026839b00c6007c5e6843700a21b340af816513ca244c599881117aa0692028c6cd06da276c49589df027220444f68859150e1da448b894d160e1ada00fc39b06da0af45358df301da015c0518a6b1be600fc23180510d9a0e6c0af801f02ca210c37989e501be1d1c4898a3b13b22a1c21880b880af1c444ed8347125610c44ef82170ace058409d8ac704aa0f82026c063009a268c0028890809b018c06c8463009a015c0c28dae80af272c026c04d005e018c05186c902be27740b280bb12262c1c5348ad5007e210a026c02f00c61b244f180bb018500be03180050316018c06c80630f7604dc3dd80630dda00143648463005e259c4a88965134606c40a8857506da2cdc02686e9165e2df437a86150ab901365908a470862024c48084231612015a017c06301b21eec03186ed08c600bc040805a805f1eec031836d028a0134017414586da0e6c21887351642277402286591b2104de002853308c601440a284b1026e156c278418b92ca028c4d140d981b21b3a0a2c09108c60e6c2588abb02a215d459086f704822aca09bcc8b11e204da02dc39b028a016c08e8509031624ba0d8c005123a25946a489a28103250402d86cf0ce6352448f405b9396003c49780810c1900ce6918932805f118c0a2846307360144017805b023a00cc0c5c575148d05161cd89db164205445878575069a1bd437b845d0e9e07ac0a284b3031503660518672809b118c028839d1282013402dc913122e05442ba8b370dee291c02d80d8809b0db4026802f8362108c20f802e83631b240d884711022281402b8c168363084405181a598322762026c46300a20e744ed8b2102a215d422c86f50e9e0894026818a830b00841be417d83a630e436a83d482ef28fc4ff86ab053631820b8ca3f13fe07740ec8ae307a905be29087888047011c011403d800a00f2059c4491081008e059802282d7123465240d98aea03620b3c41b1bf105961d28a9282b715d42b6414f8afa2bd20a5c235194105162b8814e81270474049406d80da0b62086c6d70a81040e210836704c101161cd84230842011456a84b114e60f04090810d11fd038e07188190fde11b4237837106ba040a0a1c8e3012a2592031c063000e04fe2c08a94827b19e4395406380c6001c085c58111e1007e1cd8a931be6007c3248be48213174c34d873080f3101403c87470836106422940d1873a245c068894c81ff0e8c1ee834707f21c4c5768cde81e731dc63a40f18db231ea075c883111e27fc40c87d108e631e41018213034a1dfa071c6fd1106223c51f88190e7a2e34236846f0d56075c1b8821a81bb07840e781c90112067c42940db9202052c47f40cf833e033c0e4406380c6306400340d786560ca417b838481a305f45d78cb116fe0a3441b819f019e36a40e4808b010a29d438a80c4819f17142ea80c595921c4c00d406393c624cc03180c50dfa118c1b6897b11aa27244da896508720e245128d051afe0a9c28d888f10221a9c346871f13d2169c1f283b91726208a062c6fd12f6031447c80bb122e10e41b68341062e25344c18cf702fa32c2062c3170846260c4a0891680c724cc031846311aa27244da89e30dfa02ec0618965144a298a061c36d01830e6c5348ad519620a1412a894d07ba10c41a040bb8846)) (q (ReplayFast.packedGroup 6 0x32c20c5c28d050a20da0c4cb0714fe32c43e08836802b068400a40d9811203620c2c001134105de06781ca82df1c543898b6a82cf24cc351897a816f1d2405b41658e120bac3da40eb8b6e03aa0b0c70907da2b940c881931805056e0bd80df192d055e26e801d0026006c24784930a95055634b830f09da191a056cb490a621b64056414586de0b4209cc7091921042e002820082072bdc4f740ff8ad604b425040f186de0d6c52b40eb8d1e10ac39140e393da28145e540dd83c2022c04280891452192c43f8dcb1329035e22383ed03ba1cfa068c2fd03460c9a067caa105ee3792065c9ed10b214f436b87d8818f084420f8474818711141f583370e7903062138dd681731cc4396870f157102de3a38200812b1b643ec40938ad63432048c20b011f16dc041c4130d2a1c0c390888f0f661f841b089f905ca0d5c184403386c600ca03cc389172d01de49d89a080eb2a8c50a882c80071084347836715be2c0440886d50e0227a450283b901fa1a1438e87230daa16cc41183b901de000a031c27f1ad9018669c8640804b009438d405b8a221afa028c5ad016d010e32c876901e22fb2019c65904e60b2a010c1d503bd007e4e089ad119a295a007c7010b4e05ba005c1e1127100260f0883680071d64485826b105100060008d2300650006005815f00060084019800f1aaa129c49980330016057c0018021001e355425380010af6002451884ab1a1a177402189648013002c0018001004215ec0198acf178e003c0af8d55094e277c3678525003e0db40048139179a203c38489ff147e1cfc4bd85e90ed900266ff86cf08c60db409c880f1026205440b89ff147e1f2c3dc89b511aa25ec63c8177001202c402e878115de055c59a80770cf2253413180d6801f00cc05189330016000c0008033004214942bd815f001e01444ef805b179a0db409c881113d205144b2405b8a4a2bec1d18a3900b6177415784c7012219bc0f086a080b70e8c388805b0c6a0064008825f025e22b426a405b8746136c33a84d5080203841d34051800200840198525001e15ec37a8a6907362b54520812d159e149448b883714fe09644a686eb00b61c94063400f886210dc5e68711074628e400783fa806720ec010401f803e0002010c0790146056a001c10b0003000c2b9846316fa0004001800b02be00cc4eb805113c500060008061000500564a681e1018a20da000c0030016057c010800100a2025400a40518ae6149457d865b1276129c554807501fe0ac40aa8b60802b00040108015010624ca000c00b004202e420e80008043000c2b9800b02be0084205842108462f3402885251aa623f41b6806301a2196c25380fe80c7028c0604051804200cc2118421128e244466a805112e900860018573011e037400589330042030a028c6ed00c5000e4ee80511c1624bc02880cb12c2002c13b8093001609dc37e89c1135a23344ec8cd71a7e038c00140cb9832276a04ac41d12c901d625c84b5019601d430c892080a3118c028857b16fa3064005815f019e01442bd80eb13c6102c2108423012a2f32075c9e301bb24cc18b897a819f29a41cd8ad518322f940b08bbe80a3014406e40638b02018c49689d5167e0db421c89a9119226f437e800b02be040c34383170cb2251c5858bfb08462f34355891101d6078438d8ca90b3e2dfc1468845019e36a430e8231011601d425283f680a32774005815f14d20e6c56a803f17ca09540b082b718322744028884308462c1c489416187362f94054834d17ba28ea0adc03313a904fe68d80f91769038e4088d4280a3018c59589d880870db413b8167122d000637e800500c626a44de88c90f46223c021892d00022752021c81901c6091200ac9670b0204fc37e87a31112216c44787d10fc2206434388af12b622c4005891d1c2228dc32c8317191e3274236890118c610dc21e804300a2005449b415786be09cc59a414584ee2bca0a1c5a70a422d4a06dc3a301b60f7a09bc3f5038d03fe2bc852519ca184c3eb40e3883a20643f78c8f132235043db80ef0f050376339806313a1036e07280fe812302442a640d98252073a021c431086e010c5e640c7892e3432049c9ad13821bf420e88cd13b234fc4088c6e8087128c049402d8522010c2a84003887610f413b841d000a27044d688cd005a000a049c1e1012502ee6808d82812b0e744a4891303c2287c6a985291815024e2e88a510123152c6808117091d008634384f5146d0006002846300420002040c3c907820e7c65440798066274202bc043091d014621d8c12801702040058057012a02ec028800508c60804691809113b901460058057012a02ec040800508c608040288079012224d203cc27708c60014100809310f22f3406c8079121e031c2e140d986da1d5c4bd897d0e8e24ea028c00508c60804501874700a1031e08f84ad14a10206040809510ee015a040c00b00ae025405d841d000a118c10085fb018e24a445389250d0e24cc336888f01b2020407140d982b624ba063c0830177118c06382010176259c23180c7040225843a38a5c818f1bb44d1896502b6254205dc143123a02ec4a884391a0e24dc18b8ceb08462404116811f0ba2037205dc96502b6258204ac057017600140318463040202444eb80d9012a031a06cc00500c62752063c92d0107) (ReplayFast.packedGroup 6 0x2460c48916811b24cc026897b02be020c4a6807d13aa01fc0fe89c9136a235c46a81ad01f6001c11d89df0b6202344ed879b0f92212c2b980f70bce05cc37a86f717c21d2432b82cb0c22278c35d800c811b277c4f6885900ca2a1c36b86f50dee195c3c28640800f01f44ea807f014202a41ba823d000e11fa041ccc71266020c47c82731bfe1a2c4c5807d13aa01fc0fe89c911aa1d244f1800d8b5e159c37e871b111e2224446876b105e216c65c8851001a37bc3ec849918a605aa041c07f00fa2754499822b122e08e44ef81b30dea0d8c026897b0e92003c4f1407d91ae290403e83c907861ba41cf80571bd101f60988933148201fc0fe807d009a25ec4e489b511ae2354076812d0256049441b891711f2091c1cf8a7f07822534131825704b20fec4c78413021211fc066808d0222278c34a80910106277c2cf823b044e1a7c1a281a70cee249c5b585270b3a17a45624111819a070411e80a9070104263788247139226d446a810880ff01f44e489b511aa120403f8131126605fc123839f14fe0f0c1e08b41129a03b40928257122e23e41fd8111131d05fe52088d7106e04b41e483c300ae1ba46f4413194822a0c41b828b147901fe4ea848108fa1d244f1807f06aa01344bd800713be272c007c6870b7a1bf438d888b0f72222442d8883147e22344e489b511aa19641ec8c63148a301436386ab0a2a144c6c086250eaa1ffc0ca800e80ff2754240847d06aa1d244f1804d12f627244da88d5122e001c0c88b0713be1a1c131818b0b5e1bf44a6871b1106223c444888b111a28fc3f0885b0f72038c4998dff0d060f6463188ed148a1b1c24c86ab0a2a360431287790fa61d543ff800f00fe066417a830a81c7363c5418836810f16c45a3407d809a25ec46b86e307820f0c01f81a9131e01f4240847d06aa021c071893315060a1c1bb8837129a038406f84130d1607ec2f48ac50de1038e043898f0dc60f041e1803f01da27244da88d501c62904092818b106e23e44a6824702231d244f1810981220712071c087131e1b8c1e183c10df61b8437889d5009a25ec1c8803f01da098c4e489b511aa329c2de841711061ff40718a73031620dc4a682471baa020c0d7844307d9038e4ea81ad11f204c406f8cc7011f105c10581be810f263c37183c301da0f0413186fb009a25ec4e489b511aa245c6588b41023a091c142828313aa23e44a68933010e278c20a869502fe220c447888913fe1ff43b5882f0e9a10fc0e989df042a08142b38cbf0b5e1d7c6f7849b0eb1021e38c808680fb01340d4898f0dc60f0c370815b022201f44f1870f011e245c10f82330bee0742047c11108f61b8c1e081d7035a04440d4898f00fa278c047870d0e1e2dac23d86e307820f0c01f86e101c6174c084873109ee27f409885770a95038e026815b112e0742047c6e3078611ec0c086f480fb07f437183c1078600fc0768263139226d446a807d11f229cc08e8239031620dc0d2891713be2534123808f126501f602686e307820f0c066835502b607f407682630df61b844e489b511ae23540ec893303ba2a3c057894d065a1a3c0718233122e01f45a289d480fb10542de8721111e1ecc3f081b5036e07fc1848361032e01f2071c41511ae02bc196815f03fa0f0c07689df047a06b45a08cb113aa091c2b385af039a038c3cd41dd83da07460e889da83b301340ad81fd007e235c541828706ee32c441b894d044e104c52089df037e27520ebc2d70de5044637183c303fa06a44c783c1007e098c37d847f0222062c41b894d048e0a0c499874913c6105434a871d1106223c4ff87fd0ed6074e20a80ed009a25ec4e489b511aa10fc3a689df039a23e408e8125122e27542d88082839b01344bd89c9136a23540488917168227542b3800d01d1044637183c3009a056c00c8111148232c447c89d5039a105c37841cd83fa1bec370874d13be1bc40dfc5670b6229244ed85e903a106a637183c307821c4c0d4801902222c1c07080df07f206fc23e847f0e261c5437088d7039a0bdc4ed823b112e07462b1877d0ab9073618180a101521d3411e41bf86220cfc18141a98e22278c38a816f0dc60f041e1803f01da1bec0c58837129a0a0c12b869507f2073447c81a9168206e40de81bf13aa120423e83551bfe1a7c0e8849709fe144428c86c713be0ae443641d1997e07163a689de835306a4054809f03ce07120e6c6e307820f0c01f883704ae0fe4141818b0e2a04740d480a9013e088c0e2c38108f907063a585cf0e5905fe3818285129a105455240ab825a20da048c273012101360c281c113aa02ac003804d13bd02ae0e0839b07820f0c01f86f30dea05fc05581ad0262037c1f082d5178902ae37a817f07360f0c1e0891719622c1c12a857314a501360e089d507360f0c3a489e30dfa02ac48b804d09620af447c8dff0ace1a1c65e40ab87360f040e28a73034a02ac5e241c5835a07041cd83c1078600fc09880df07c22f1416a80650ded07061cd83c1078600fc0768263139226d446a8b411482049448b818b106e23e44a68247150609544998a5314ba00044d08cc70e9236cc4f18091131d001e3a68007134106ce2ba89da836301ac41b41a59b7a0a0c41b417f87360f041e18a73007e05fc41b8a83178904861e48121106d06461e483c1073e)))) (q (q (ReplayFast.packedGroup 6 0x17e6af8598807f1a1c01f40299a3a005e03280011562268200ac0150006166200ac5fb000e2594002801513c6003600b800c802b01fc003896500be000c031801512f600a4499858700d2245c083809e80d3235c115806f031a061c22a806b0292053441b80af074a01a2014c01512f6000c03f802913b50056001807f002a018e003896511ae10a42088427122e263c4a6822b17160724514819d151e11f200ac00712ca0e242d7807f00be000c0318079122e2ea444187fd044208ac0e48015039d01fe00389650bf6042a03cca3313dd018e0838a331a3d017e031805f11f101a615683dc80c7000c2b3859880bf17ec0038965000a017c33c868713c62c8c100405f8bf6001c4b28005040215940018a9500be278c3a4800c80bf001c4b288d7007e10a42088427122e263c4a6822b00de28a40c3847d039207bc547403f800e25944998dff10e202b200ac18f000e25941d9827d10e20ec44a689330112022c28780150862194c4c740378b5e1a1c6ba40238ebe008c52b402991ae05440a58a9b151a00e40a9818300d220da011c063181d000e003800313aa03b44b28005139200dc05088f90266159c0d6803f13c600a403c898f0e5a1cc41c58c690e1201fc33c87e50fda1fac26f869b0ffa28fc3d08a130fbe253406180d7181a09f402f802316f2085463f862902c9017e187830d06d20bac63f403f8006275405088f9000226840038133006e259446b8d5f0822109c4c7894d007e05dc0428089011628a402f8134807f04cc05480e1033a06f409a8a8f007e0fd424140a98372033a050c037001901e600389650e5a00a4398807f131e1a6c206894c806f000c01b87e913aa001c4b280050bf6005c4f180930b5e03b44998079131e0e2c551888f0fde028203cc933000e259400285fb002e278c04989d50b5e03b403c8009129a1a3c1378bb50e4501e64ea8007122e26140038965000a17ec00b89e313b601e44bd8151158d01e600389650dfa01e2050c00712ca21c41de409f8b5e001c4b2809f16a61b6c4388d8a813f16bc36a86d31709024e00389650822109c214898f129a245c004c10f02360022020c701028500de00189d511f200044d0874913c6004600389650dfa1a1c3f388711395000e001898f0022001c4b28405081e104420689a1122e278c4a687490252045c05c8836802f1d241004011800e2594001898f071603b400089a107721fac4f8800712ca0e2c38480111a6a24ca008c9db0126125c0038965057a127c6ff8ccf1ad6278c33c874900fe1ca2001c0a112f6001c4b2809f129a00dc4f1801711f227244da88d50006268456080df1b66113c1d18011106e04a40208b030126337c0728b6e80232b0406f844f000e004458e812f068e036c157816e8143001c4b2809f129a00dc4f184270d1e03b408140378142061200bc09f129a03b40038965023e044c0918917084a02a44bd803713c6005c499826f077e1d9440980a11342084463940a18e22379a01bc425006e03aa00bc00712ca25ec1c488370bf6001446b82010142005a054c123022620dc08f891701da17ec003896511ae02ac05489328157001c4b2842506c609bc1df87651026222407589e314061d2406389a081530014100844f07b605340bd837708f9005e4a6800712ca245c46b801706ee088c240874913c603ac44787ef1b45005e1d4847d0072088c15182ff002e1abc1a940a18afe114451480391a4636da04fc091122e001c4b280050142027c09780a913c616dc214883701da001c4b286870e46223c3f783bf13de21c40b340a9860a0f9c05b81588143010404989da813f0614048891701be0c141f380ed013e278c3a48158813f001c4b284291a36223c3f789ef158225ea048c129022e0022047c1e111ae01142ed85c9106e2dac04480d0805f07840e480d9005d02361c58411076d020e214813e80fb0214044808b145220dc02fc16f19c1001e0038184809b1b841fd40438e02168c38d400f8e12296a006cb2713b5001e4c5805f129a003c0038431009a25ec4da88d50e921b3c3a6868b13c6277c37e8043122e0644583826301c624cc6ff836317f61aac353807d001a263c20a8ac5150a33242738624801b001c02f894d0d161d244f1874d13be1bf4026897b0862003c0218917160e038c6ff893306c601f43678bfb0d4e1aac0c88263139226d446a839d154e0f0c4ea80ed014232fc2d7800d0196126410288950c4a151a03ec8d7016214545148b4b082a263a021c68b139226d421580eb1106223c44489db13fe1f843e8885b1a4624cc6ff827306c62c6c1b0804280bf003c0038431009a26d446a809100fa275407d80a11332278c37e85bd13161b3c3a6868713be374465f820b1096225424c8a651586169402f407f8e1e1c345b5407d9482062c53f80ab0791003e47c8007009a25ec539807d129a020c499808d13be023c23c874900fe0d8c4f189d5001e245c2c3811d1a1206341cf81b0811f2cf447c408d84721d345a88585090a0d0c1c0809f01920572041ca830a1a20da03fc12507861ba41cf814f106d001e3f48083129a001c47c807d94e629fc0c58120800f01340af8083129a01f44ea807f11ae02440d68007047602844ef808d13b6098c2b98a6b07820f2437a898f0dd2056c3a48709011e278a050c567198d) (q (ReplayFast.packedGroup 6 0xf240408130819729fc0688b0718560362064c12b0192032c06880cf0de9032e53f80cb160e070c1e4828d01b1032653f85331482297406487f50101032652e80c88257121424080a303e2050452e812b019303245208a7f02621fd41e44131825a1524098412b825604fa0a0c481090a028c0f88a7f02660344583813f024e0366047809f01b104fe1e4831d038d02fe19d80bf01d502960528134827316bc38d40d38dda112c08581131a9501c61e7807501ae026a01ac2050896050407085ed03c900be01a802f00e101362928569009900263438008809b00fc0268a2b03ee034a004cd730cb221643ec864718c6207436c8008826f15ec05b413580a62522064c0c90de904ce2eb86f4805710546b08883111e22243f0885b005502a6208847d089e2f32038c45700fe02a403841318126027c04780db02ad04be2948090817f182c05f8608824b00d46d9410d84ea03f45084105820a126c0868bba8223159c2d781010fce1b544df8b5e802f159c2d7810104ee1a1c01280170fcd035e13c83e8816b00145b9407580ba0512015ca3f0ffa105437e868b04e60d8c32c8cc919a637543b4868318c605543238c5f0db21b5c05a8c330056035c699811100ea04942d587390b2104960c981970241048e1c4800514c21ac2011c49d103e03a200fc01f004503c600f80f080eb007c03a4121803e27aa018c01f0061009e00f8026823f007c0b5411d803e113208dc01f1b01044e00f8d5c8223007c3bb410f803e31ea085c01f18cd042600f8a568207007c63f40f9803e1ffa075c01f0efd03a600f882281cf007c07440bd803e29ba04dc01f152d026600f8a20812f1f443b5805d02ea05e409d80bd169a0f8200fc4c3098212fc04d8099012e014c00f406b8dda01aa00cc02d00310096343802481871c2406140d78e12035a072c703138d038e0ea817c81c31bb40b840dd8dda04e2007c6ed001d036e2fd85e481b317ec2f040d38bf617da068c5fb099d033e30b81da819b1d340ed40cb8466076a064c57703b5031e2138ae8818b00044e1403d8a4a00f205dc0211a5902e6343865904ee02b200cc03f009e006403640158d4a005205bc02d0ded02c603e83fc815f006417c81e109a902ae29286ea801b003405d40a9801a0dda053c00d0e2d02960068a908147003454740a1801a125204fc00d09ad024e00684d881230034249408f801a133203fc00d08a901f60068a2880f30034057407588260582005c9690016240a039c5ed1872182a02bc6ef00ad01be07c8cec80db13442af406b801a1c242218493092a12444ff8a3f10362b7414a813b002a210c2b186a50bd21d12001cbbd000501a659d800280cb096c0014063907e000a02fcad70005015e4cf800280a7028c001404f869e000a026caa9000501161598002807f129c00140398c62000a01ac2ab000500be32f8002805b196c00140158caa000a008c62f00050036467800d014a014c027857314ed0036467800116a222f2004c0fd19c5001e000886280070614663802d0006005401f89e28007001c00189e30022003447c4003802223e40d9800712ca000c2cf8009131e2a8c44787ef005a0e2c50d894d011a098c03a80ed0e32004447c85fb11ae01cc2348877031a0dcc10e84ce801300b400888f90006167c003896511ae00244a6868f0e46223c3f7802f00e6161c50d827d07120efc4bd80ed05521512017c0030e32004447c85fb10ee133a004c01111f217ec0038965000a080400389650e3200b400888f90006167c017800904c60a2414088370d0e1c8c44787ef0b0e01cc1db83bf071203b4053897a80130de400185fb11ae0cac004832509f6179417b816f0b2a00e457e89ab057601b4514402f802223e438c80030bf613e401a800914aa1a72004c3790456143c004802f026d00d600184f90bf6235c18c828905021a744658837018a2952016c01111f2001c4b28015144a278c04980030852245c1158411131e109c4a6802f038e16542fd8ae103c2067c41b802d174e235c4d78a8f09f22dac17e8323006a2302016c8d7151e00bc00185fb011e0c9c19585e105ee00d427980d3015d005600888f9000e00364b280050bf60032008c98b0022061400a85650e92278c54a803e802b00b44ea80110006011400a89e31a6a00fa022c02d13aa00444c580030b3e001c4b2874913c62b6c03a8ba90f36263c44787ef13de25ec2278ac1027605cc10589170bb6039c0b78346805b00444c5800712ca00046af86f1134100464c581850e92000c0c2800712ca235c4f184290822109c48b898f129a0784017801109f200b44ea85c9008a2dac33881a30646015c048857b0a9e14944ed402d8006004427c85fb0a66178c34e401180060614003896513c610444c78427129a10a448b808f002100a628a836f0d8d0096446885f0049005e5098b5e802b001c4b280f9020227542ee89168007000c00a88f9002e278c003896500be00a400b89e30006001c4b288d7144a10a42088427122e263c4a6802f02ee073c0f3822f151e28a423f4029802e278c00a88f90006001c4b2802900c610a42088427122e263c4a6802d002300444ea402f83c2235c03e402d83c2001c46b802f01ba11e423d8aa11b520bdc41b83230512015c01688bf0099018e00b89e3000e259400a88f90006) (ReplayFast.packedGroup 6 0x324602836f021501463708527015d010e0608069007735e4042403581fe0464434402f81fe0464432401f9846008c0038003006628d415280050d0e1bf455e81390ace0404441888f1112222c0888cbf13e628fc3b5885b0f7218ec24484990a42148c40380bb010234cc00f80910e7900ae06f8042804704dc011868b00be1bf421587a31106223c444888b111a28fc3f087d110b61ee4428802d005e09cc1b1865919920d843b48ccb18c61a0c050830901ea055432385110c4e1a94355849700c60a54166804700aa00ac25e82f50aca175c3e985b70c4a02fa017c001138601ac00089c300be000c37e802308561e8c4468851111e1ecc3b588830d1616dc03b8c23152a00bc691856512ee02344e889ad0b6e083c51f842b0dfa2af45aa88cd041603ec06686d70a4216d40bc807b1a6630ec04c82e70cd500ce00089c3005a308c59c8d94804700044e1806b026e017c01a82bd0006019c51a8053016e159447a8033135223240158bcd1b1229ac07b811701b600e412a80630d4a008c05040338cb209cc37e868b0b5e04e465e809d004a01b4441888f1bbe122424d8a1310a21f246f78ac3011a044c019403580be00044e1868b00ee000c6118a831a46014454a8565005e377c4e886fd0b5e04e4441888f111222344178851119a37bc56180a7082a28fc3fe86fd0dda00d45628443072217ac01d40a7979a362453580f710f901de37e8a3504fa109c3d1888f0fde01dc4968d5f15b101de00089c3000601dc5ae80a7179a04944ba810111c9019e21380b880bf00044e1802d00a62e02028c067192900562b38bf1093600141c48b590f9a1f943f687eb05360a644ff87a1142627c4028820501cd003e51f89ff0886003c56e801500bd026e343865904ee21ac43a886d13fe1fbc03080b50b660022030ca0510b20182028c5e700a23034081809b0582303a06ac0fb0ace19644198861020a37bc028811f0fb1010e04f888080470d8c32c868b04e621d443687d110b228140368b1b181e191c02185b3004502c606b80e0814b0ea406e406981ca022c060402f805e01a203fc0a5024e0454051807e8113045403c4085810a022403e813110d20eac06a80b080bf17a409d805e81c304a407183f881bb038405780dd080104ae0e387ce8253072c3e74127843e1f3a042c0850f9d022604487ce823304a43e74117824e1f3a08ac22f0f9d03fe08b87ce81ef04543e7408b81161f3a072c5db0f9d037e2ef87ce81bb06843e740d983761f3a06bc19d0f9d03560cf87ce817f01cc05f4009802e0022046c6ed011900662b9801881a30e2c07240cd8b620332011c4890045028632c80a0810f159c04340af875202ba034c39b00d1033e0008d84819b03ec10581b6816b012402580b51165030e023804b059d00ee061803b07d903060e787ce814f1a3c060409f8b961f3a049c5c90f9d005637287090029024619986c0811f02a421380a2810308546b3817880ef0e2c381808080db281442c8ccb0d2a34e2035c0cd0265002613b80088083142c2f5833b023900ee0cd87a501d5003651a8007966200044e1800709fa01046ef8749000e023c035806d0006003409a839b14d204fc06b807710d2037c5608993007501de07685af0d0e014c41885af0ace2d7c65e8659125d01b60018007008204d447288f3013e23ec55e86fd11be1a1c32c8cbd0aca02da020c04100af000c3dd404180da015c06b8a6b179a00044e1813500ee00340368057024e03b43a480530ace27744d688cd122616bc3438417196a374456280410706126444a85ed0a2a34cc06e4077800e13f2036c00709fa04d42b3800d022a0e8406a80ed00da16bc3438dd10fe61e6c3e4884b10da22541e080d100a62334489856704160b1c1e5867315861a1c2d789ad125e1bf462980730cb203dc61d80cf02261aa401b406d8002270c3a48c1480af057c1e5808f09220244421857300d900360a083c90786035c37383a10922024c0068057016d00361e480d707860e840a089871085001e006808f000e04b406b83c8801b00343a4814314ba01dc2e385d9172101de0068749011e290452e812b1085003605380d701b204bc03b806b1482003203bc001026a347403b40a794d62a04053806b078229041e486e9025a0036006856b1085029e5408001014e1ba41d0886301fe2672053c3c5025a0464053412f81ae03640974135826a04ca0a1c70d028504d600080cd138501ae0358134815f02bc09a41439b7204d20a0caaf026904fe66c813482631e9c09a412b835604d2051c0a302690216042813481c70c4c09a4089811204d2070c2f90269036e182828e8117022c09a40d9850a04d206bc28d026903461438134819f374c08980d307a1032e17b813481931c14646401593fe28fc40d873d052a0052063c253013f1d2404f40a186c633d203fc07f08fd027e00088e8811f29fc09a408d947e27fc2f6844b1956038407181e481031a3c0638828803b0074009801b092101d6666808c807300e405040378cb226b403a80d7013609a416582cf06da058c0b4899d04d218ac01689a513ba1a1c3ec885f10b6284c44486f3026e033401b89d0800f2904003406b8b3e29fc06480cd01962904040828d1b8a023c049809f0d0e1bf406d871b0dbe2a9c6e6888300d62f32040ca410a66))) (q (q (ReplayFast.packedGroup 5 0x16cc00d8b5901da004c0048049008e012c09140099ae6043409a80170b661bf41c480b3000a00243f987c9021e034c1e7803680371bf43f2801b13fe02d200bc6590d0e09dc00b80610f92030a00ec001026a008c464897513ae007c37686fd000e28d434382770cb20e2404d80b30052005c2d185b3003600240868b591ae61fcc3e4889500a6043c069829902c61ac200dc1350fca1fac51f89f10236303c07c40178dfa0e24059865904ee1a1c37680630e36018407780fd11121fcc3e4885b021e034c63180708007000c47940158e32000401180cf132e050c01540138ad614945b8854f0b3e125c0a3400f8f7a03ac02e836f01e5000609a80170066008c0038a3504ee00044e18659002616c408380310ace2fc402c848909361fcc3cd884b112a179c037813b1956006c5e680151582003a00dc005081e30cc05e8633004d005600089c30e9204d40188567002e00cc32c8023000e28d45f884990026082c13b85b1020e016442585a509121e6c2f3880700de32ac6998087112a21b40028bcd027a035436087ef06b6313c5ac811c802704d400b80330cb2008c0038a3504ee001400089c3002601fc3a488d91372006c2b3810117e2126400e838b07761f943f687eb147e1e8450989f10029007609a801b0ace005c01986590046001c51a8bf10936126408080011386004c03f8749137223641e58277179a36cc56082950276007401086290e0a19ec607805f10c21b6c54c402181d2242c1dd87cd0fda03c43d08bea803b004c5e683a3026a005c0198023000e28d400d81010ace00044e1807f0e9223641e5865904ee001438385a1181a0164419879b112a025c05d80408037008c00089c3002601fc3a48020802704d400b80330cb2008c0038a3504ee0014018856702022fc42448499001e004c1c583bb0fca1fb43f589ff147e1e8450989f1016a00566198bff0bce30346078108802700044e187490046050c15e8bcd02b21c4405280df013e006c009801d005a00e4027400f826a159c00b80330cb2008c0038a3517e2126c24c8489020209dc002800111b225f41c4801516b227741ad836f001d00c600089c300421d2459e80c68043005c00188fa801f1f943f687eb007e27fc3d089f1001e043c60780210061005e09a802300ce001c51a801700ce008c0038a3504ee04d42d786fd0006196434381470272018424b888910da216c3ec802d0c4e23d42b98065007e1a9402d84b480cf14cc00f813480c71bf4343871b111e22243f7885b012a0eea02fc6590c82216c4378857000a28fc3ed838d071e048435381e280ab02c4051403b811600ea029c1210eaa) (ReplayFast.packedGroup 3 0x36004800b0b3e00340118007146a1a1c0688277015a2f342278db3008a0044093805501510046044808e801b1964005c135026e007a004c057003a00240058d35125d002e0168a308013015c00e80090046001c51a82770cb204d44be800b0e12110c4ee856b0a4a00f43f288571782024c026400b804600045e6800d0016049c08a807d00f2032c1fc80d90585003601182bd02be046407f80350072014400c89dc8017008c01d804300d204ac0f48d7901ae0044051847d07e602ac4ee40098046003402b801d00ae1bf401180d10012002c017801312ed002609a86870cb2026c01482770dfa0e2405980170b46)) (q (ReplayFast.packedGroup 2 0x4dc0038a35026a007c0018277000a020c09a4005818a00140008137135100160028137002900160008005026e275a002c00d001604d437e80090796015c2318023000e28d4002827700ea1a1c32c802500c61c6c030885101de03f444487c910da225442d80c303c6318c35587551bd6003c167816d00e5) (ReplayFast.packedGroup 0 0xc5000204dc00189d717d22ac2001c0230002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296180 : (runProg 6 (evenMask 217) (s2296180,get4 s2296180 0) p2296180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h43 h50 h51 h56 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296180 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R u1 Z6 1),(R u1 Z6 1)⟩,Z761,(R Z1498 u94 94),Z2440⟩,⟨⟨(R Z270 u5 5),Z3868,(R Z270 u5 5),(R Z270 u5 5)⟩,Z891,(R (R Z1655 u92 92) u94 94),(R u50 Z2758 50)⟩,⟨⟨Z456,Z3962,Z456,Z456⟩,Z1067,Z1958,(R u57 Z3111 57)⟩,⟨⟨Z585,Z4051,Z585,Z585⟩,(R Z1231 u120 120),(R u124 (R u100 Z2266 100) 124),Z3385⟩⟩,⟨⟨⟨Z35,Z3663,Z35,Z35⟩,Z788,Z1515,Z2485⟩,⟨⟨(R u71 Z321 71),Z3896,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z943 u51 51),(R u100 Z1753 100),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z480,Z3983,Z480,Z480⟩,Z1121,(R u57 Z2070 57),(R Z3183 u58 58)⟩,⟨⟨Z635,(R Z4074 u51 51),Z635,Z635⟩,(R u121 Z1271 121),Z2330,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,(R u65 Z70 65),(R u65 Z70 65)⟩,Z808,Z1565,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u7 Z344 7),Z3913,(R u7 Z344 7),(R u7 Z344 7)⟩,Z973,(R u37 Z1879 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z499,Z4004,Z499,Z499⟩,(R u71 Z1161 71),(R Z2142 u58 58),(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z689,(R Z4116 u43 43),Z689,Z689⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2354,Z3503⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3783,(R Z164 u36 36),(R Z164 u36 36)⟩,Z859,(R Z1605 u127 127),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u65 Z418 65),Z3941,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1022 u92 92),(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨Z547,(R Z4026 u43 43),Z547,Z547⟩,Z1194,(R Z2221 u123 123),Z3327⟩,⟨⟨(R u7 Z723 7),Z4151,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1391 u92 92) u123 123),Z2376,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3604,(R u1 Z17 1),(R u1 Z17 1)⟩,Z770,Z1503,(R Z2456 u64 64)⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,Z902,(R u37 (R u1 Z1666 1) 37),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z460,Z3966,Z460,Z460⟩,Z1098,(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z596 u92 92),Z4056,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1239 57),Z2276,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,Z795,Z1519,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z330 71),Z3900,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,Z1817,(R u56 Z2810 56)⟩,⟨⟨Z484,Z3988,Z484,Z484⟩,(R Z1127 u94 94),(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨⟨(R Z647 u69 69),Z4085,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1279 121),Z2336,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u1 Z814 1),(R u63 Z1571 63),Z2624⟩,⟨⟨(R u71 Z366 71),Z3921,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z991 u28 28),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57)⟩,⟨⟨Z522,(R Z4009 u43 43),Z522,Z522⟩,(R u71 Z1169 71),Z2156,(R u124 Z3303 124)⟩,⟨⟨(R Z701 u94 94),(R Z4122 u51 51),(R Z701 u94 94),(R Z701 u94 94)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2362,Z3509⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,(R u50 Z868 50),Z1614,(R u37 Z2716 37)⟩,⟨⟨(R u65 Z430 65),Z3945,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1028,(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨Z555,Z4034,Z555,Z555⟩,(R u56 Z1198 56),(R u100 Z2251 100),Z3337⟩,⟨(R u71 Z736 71),Z1468,Z2382,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,Z774,Z1507,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z303 7),Z3880,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z914 u114 114),(R u101 (R u65 Z1698 65) 101),(R u56 Z2769 56)⟩,⟨⟨Z469,Z3971,Z469,Z469⟩,Z1103,Z2011,(R u121 Z3138 121)⟩,⟨⟨Z602,Z4063,Z602,Z602⟩,(R u57 Z1248 57),Z2299,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,Z799,Z1553,(R u121 Z2529 121)⟩,⟨⟨Z334,Z3904,Z334,Z334⟩,Z958,(R u100 Z1853 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z488,Z3992,Z488,Z488⟩,(R u7 Z1135 7),Z2112,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z673,Z4089,Z673,Z673⟩,Z1296,Z2342,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u1 Z830 1),Z1581,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z370 71),Z3925,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z995 u28 28),(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,(R u71 Z1175 71),(R Z2168 u122 122),Z3317⟩,⟨⟨Z705,(R Z4132 u43 43),Z705,Z705⟩,(R Z1362 u28 28),Z2368,Z3515⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3829,(R u100 Z186 100),(R u100 Z186 100)⟩,Z876,(R Z1630 u64 64),(R u101 Z2736 101)⟩,⟨⟨Z444,Z3950,Z444,Z444⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R Z567 u28 28),Z4039,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u56 Z1202 56),Z2256,Z3352⟩,⟨(R u71 Z745 71),Z1473,(R Z2404 u43 43),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,Z778,Z1511,Z2475⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,Z919,(R u50 Z1729 50),Z2788⟩,⟨⟨Z476,Z3978,Z476,Z476⟩,Z1109,(R u100 Z2048 100),Z3158⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,(R u57 Z1254 57),(R u101 Z2317 101),Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R u65 Z66 65),(R u65 Z66 65)⟩,Z803,(R u63 Z1560 63),(R u50 Z2553 50)⟩,⟨⟨(R u7 Z340 7),Z3908,(R u7 Z340 7),(R u7 Z340 7)⟩,Z968,(R u100 Z1868 100),(R u56 Z2869 56)⟩,⟨⟨Z492,Z4000,Z492,Z492⟩,(R u7 Z1148 7),Z2135,(R u63 Z3231 63)⟩,⟨⟨Z679,Z4099,Z679,Z679⟩,(R (R Z1311 u28 28) u58 58),Z2346,Z3479⟩⟩,⟨⟨⟨Z153,Z3776,Z153,Z153⟩,(R u65 Z847 65),Z1590,(R u56 (R u50 Z2660 50) 56)⟩,⟨⟨(R u1 Z392 1),Z3935,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1017 u92 92),(R u101 Z1899 101),(R u57 Z2927 57)⟩,⟨⟨Z540,Z4021,Z540,Z540⟩,Z1187,Z2214,Z3322⟩,⟨⟨(R u7 Z716 7),(R Z4140 u43 43),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1366 u28 28),Z2372,Z3524⟩⟩,⟨⟨⟨Z261,Z3835,Z261,Z261⟩,(R u50 Z880 50),Z1642,Z2753⟩,⟨⟨Z452,(R Z3955 u51 51),Z452,Z452⟩,Z1054,(R u101 Z1939 101),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R Z572 u28 28),Z4043,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1219,(R u124 Z2261 124),Z3373⟩,⟨(R u71 Z751 71),(R Z1494 u94 94),(R Z2434 u127 127),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R u1 Z7 1),(R u1 Z7 1)⟩,Z764,Z1499,Z2442⟩,⟨⟨(R Z272 u5 5),Z3873,(R Z272 u5 5),(R Z272 u5 5)⟩,Z892,(R Z1656 u94 94),(R u50 Z2760 50)⟩,⟨⟨Z457,Z3963,Z457,Z457⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57)⟩,⟨⟨(R Z593 u92 92),Z4052,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1232 u120 120),(R u100 Z2267 100),Z3386⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,Z790,Z1516,Z2486⟩,⟨⟨(R u71 Z322 71),Z3897,(R u71 Z322 71),(R u71 Z322 71)⟩,Z944,Z1756,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z481,Z3984,Z481,Z481⟩,(R Z1123 u94 94),(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z637,Z4077,Z637,Z637⟩,(R u121 Z1274 121),Z2332,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3755,(R u65 Z71 65),(R u65 Z71 65)⟩,Z809,(R u63 Z1566 63),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z360,Z3914,Z360,Z360⟩,Z980,(R u37 Z1880 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z515 u43 43),Z4006,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u71 Z1163 71),(R Z2143 u58 58),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z691,(R Z4117 u43 43),Z691,Z691⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2358,Z3505⟩⟩,⟨⟨⟨Z178,Z3801,Z178,Z178⟩,Z864,Z1606,Z2700⟩,⟨⟨(R u65 Z422 65),Z3942,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1023,(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨⟨Z548,Z4027,Z548,Z548⟩,(R u56 Z1195 56),(R Z2222 u123 123),Z3328⟩,⟨⟨(R u7 Z725 7),(R Z4160 u51 51),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1392 u92 92) u123 123),Z2378,Z3540⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z771,Z1504,(R Z2458 u64 64)⟩,⟨⟨Z293,Z3877,Z293,Z293⟩,Z904,(R u37 (R u1 Z1677 1) 37),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z461,Z3967,Z461,Z461⟩,Z1099,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨⟨(R Z597 u92 92),(R Z4057 u43 43),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3397⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,Z796,Z1520,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z331 71),Z3901,(R u71 Z331 71),(R u71 Z331 71)⟩,Z952,(R u100 Z1847 100),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z485,Z3989,Z485,Z485⟩,(R Z1128 u94 94),(R u121 Z2102 121),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z651 u69 69),Z4086,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1280 121),Z2339,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3759,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z817 1),(R u63 Z1572 63),Z2630⟩,⟨⟨(R u71 Z367 71),Z3922,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z992 u28 28),(R u101 Z1889 101),(R u57 Z2920 57)⟩,⟨⟨Z523,Z4010,Z523,Z523⟩,(R u71 Z1171 71),(R Z2164 u122 122),Z3306⟩,⟨⟨(R Z702 u94 94),(R Z4123 u51 51),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1341,Z2365,Z3510⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3826,(R u100 Z182 100),(R u100 Z182 100)⟩,Z869,Z1620,Z2722⟩,⟨⟨Z436,Z3946,Z436,Z436⟩,Z1032,(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z557,Z4035,Z557,Z557⟩,Z1199,(R u124 Z2252 124),Z3339⟩,⟨(R u71 Z739 71),Z1469,(R u63 Z2385 63),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,Z775,Z1508,Z2464⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z915 u114 114),(R u101 (R u65 Z1703 65) 101),(R u50 Z2770 50)⟩,⟨⟨Z470,(R Z3972 u43 43),Z470,Z470⟩,Z1105,(R u56 Z2025 56),(R u121 Z3149 121)⟩,⟨⟨Z605,Z4065,Z605,Z605⟩,(R u57 Z1250 57),(R u101 Z2304 101),Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,Z800,Z1554,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z335 7),Z3905,(R u7 Z335 7),(R u7 Z335 7)⟩,Z961,(R u100 Z1854 100),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z489,(R Z3994 u51 51),Z489,Z489⟩,(R u7 Z1137 7),Z2117,(R u63 Z3225 63)⟩,⟨⟨Z674,Z4090,Z674,Z674⟩,Z1305,Z2343,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z833,Z1582,(R Z2645 u123 123)⟩,⟨⟨Z386,Z3926,Z386,Z386⟩,(R Z996 u28 28),(R u101 Z1895 101),(R u57 Z2924 57)⟩,⟨⟨Z531,Z4018,Z531,Z531⟩,Z1177,(R Z2169 u122 122),Z3318⟩,⟨⟨(R u7 Z710 7),Z4133,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1363 u28 28),Z2369,Z3519⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3830,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u50 Z877 50),(R (R Z1631 u28 28) u64 64),(R u101 Z2740 101)⟩,⟨⟨Z446,Z3951,Z446,Z446⟩,(R Z1047 u5 5),(R u101 Z1933 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z569 u28 28),Z4040,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1209,(R u124 (R u100 Z2257 100) 124),Z3353⟩,⟨(R u71 Z746 71),Z1485,Z2415,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,Z780,Z1512,Z2477⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,Z922,(R u50 Z1732 50),Z2799⟩,⟨⟨Z477,Z3980,Z477,Z477⟩,Z1112,(R u100 Z2055 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4070,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,(R u65 Z67 65),(R u65 Z67 65)⟩,Z804,(R u63 Z1562 63),(R u50 Z2557 50)⟩,⟨⟨(R u7 Z341 7),Z3909,(R u7 Z341 7),(R u7 Z341 7)⟩,Z969,(R u100 Z1869 100),(R u56 Z2875 56)⟩,⟨⟨Z493,Z4001,Z493,Z493⟩,(R u7 Z1149 7),(R Z2138 u58 58),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z682,Z4100,Z682,Z682⟩,(R (R Z1312 u28 28) u58 58),Z2347,Z3481⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,(R u65 Z849 65),Z1591,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u1 Z395 1),Z3936,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1018 u92 92),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨Z541,Z4023,Z541,Z541⟩,(R u56 Z1189 56),(R Z2217 u123 123),Z3323⟩,⟨⟨(R u7 Z719 7),(R (R Z4142 u43 43) u51 51),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1388 u92 92),Z2373,Z3525⟩⟩,⟨⟨⟨Z264,Z3854,Z264,Z264⟩,Z881,Z1652,(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z453,Z3958,Z453,Z453⟩,Z1056,(R u101 Z1940 101),Z3105⟩,⟨⟨Z573,(R Z4045 u51 51),Z573,Z573⟩,Z1220,(R u124 (R u100 Z2263 100) 124),Z3375⟩,⟨Z754,(R Z1495 u94 94),Z2435,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3599,(R u1 Z15 1),(R u1 Z15 1)⟩,Z765,Z1501,Z2444⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,Z895,(R (R Z1658 u92 92) u94 94),Z2762⟩,⟨⟨Z458,Z3964,Z458,Z458⟩,Z1076,(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z594,Z4054,Z594,Z594⟩,(R Z1233 u120 120),(R u124 Z2268 124),Z3388⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R u1 Z38 1),(R u1 Z38 1)⟩,Z791,Z1517,Z2487⟩,⟨⟨(R u71 Z327 71),Z3898,(R u71 Z327 71),(R u71 Z327 71)⟩,Z945,(R Z1763 u114 114),Z2806⟩,⟨⟨Z482,Z3985,Z482,Z482⟩,(R Z1124 u94 94),(R u121 Z2093 121),Z3187⟩,⟨⟨Z644,Z4082,Z644,Z644⟩,(R u121 Z1276 121),Z2333,Z3443⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z810,(R u63 Z1568 63),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z362 71),Z3918,(R u71 Z362 71),(R u71 Z362 71)⟩,Z982,(R u37 Z1882 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z519 u43 43),Z4007,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u71 Z1165 71),Z2148,(R u63 Z3237 63)⟩,⟨⟨Z696,Z4118,Z696,Z696⟩,(R (R Z1338 u92 92) u122 122),Z2359,Z3506⟩⟩,⟨⟨⟨Z179,Z3803,Z179,Z179⟩,Z865,Z1608,(R u37 Z2703 37)⟩,⟨⟨(R u65 Z424 65),Z3943,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1025,(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨Z551,(R Z4029 u51 51),Z551,Z551⟩,Z1196,Z2223,Z3333⟩,⟨Z728,(R Z1393 u123 123),Z2379,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,Z772,Z1505,(R Z2459 u64 64)⟩,⟨⟨(R Z294 u69 69),Z3878,(R Z294 u69 69),(R Z294 u69 69)⟩,Z907,(R u37 (R u1 Z1678 1) 37),(R u56 Z2767 56)⟩,⟨⟨Z462,Z3969,Z462,Z462⟩,Z1101,(R u101 (R u71 Z1999 71) 101),(R u121 Z3136 121)⟩,⟨⟨(R Z598 u92 92),Z4058,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1244 57),(R u37 Z2291 37),Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,Z797,Z1525,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z332 71),Z3902,(R u71 Z332 71),(R u71 Z332 71)⟩,Z954,(R u100 Z1848 100),(R u63 Z2821 63)⟩,⟨⟨Z486,Z3990,Z486,Z486⟩,Z1129,(R u121 Z2106 121),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z652,(R Z4087 u43 43),Z652,Z652⟩,Z1288,Z2340,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z823 1),Z1574,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z368 71),(R Z3923 u43 43),(R u71 Z368 71),(R u71 Z368 71)⟩,Z993,(R u101 Z1890 101),(R u57 Z2921 57)⟩,⟨⟨Z525,(R Z4012 u51 51),Z525,Z525⟩,(R u71 Z1172 71),(R Z2166 u122 122),(R u124 Z3309 124)⟩,⟨⟨(R Z703 u94 94),Z4128,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1355,Z2366,Z3512⟩⟩,⟨⟨⟨Z184,Z3827,Z184,Z184⟩,(R u50 Z873 50),(R (R Z1628 u28 28) u64 64),(R u101 Z2729 101)⟩,⟨⟨Z440,Z3947,Z440,Z440⟩,Z1041,(R u37 Z1912 37),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z561,Z4036,Z561,Z561⟩,(R u56 Z1200 56),Z2253,Z3341⟩,⟨(R u71 Z740 71),Z1470,(R u63 Z2392 63),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,Z776,Z1509,Z2471⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,Z917,(R u101 (R u65 Z1704 65) 101),(R u50 Z2771 50)⟩,⟨⟨Z472,Z3973,Z472,Z472⟩,Z1106,(R u56 Z2031 56),(R u121 Z3150 121)⟩,⟨⟨Z606,Z4066,Z606,Z606⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,Z801,Z1556,(R Z2537 u114 114)⟩,⟨⟨(R u7 Z338 7),Z3906,(R u7 Z338 7),(R u7 Z338 7)⟩,Z964,(R u100 Z1865 100),(R u56 Z2862 56)⟩,⟨⟨Z490,Z3997,Z490,Z490⟩,(R u7 Z1139 7),Z2124,(R u63 Z3229 63)⟩,⟨⟨Z675,(R Z4093 u51 51),Z675,Z675⟩,(R Z1309 u28 28),Z2344,Z3467⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,(R u65 Z840 65),Z1584,(R Z2646 u123 123)⟩,⟨⟨Z387,(R Z3929 u51 51),Z387,Z387⟩,Z1000,(R u101 Z1896 101),(R u57 Z2925 57)⟩,⟨⟨Z535,Z4019,Z535,Z535⟩,Z1182,Z2205,Z3319⟩,⟨⟨(R u7 Z713 7),(R Z4135 u51 51),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1364 u28 28),Z2370,Z3521⟩⟩,⟨⟨⟨Z188,Z3832,Z188,Z188⟩,Z878,(R (R Z1632 u28 28) u64 64),(R u101 Z2745 101)⟩,⟨⟨Z450,(R Z3952 u43 43),Z450,Z450⟩,(R Z1049 u5 5),(R u101 Z1934 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z570 u28 28),Z4041,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1210,(R u124 Z2259 124),Z3359⟩,⟨(R u71 Z748 71),Z1487,Z2421,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,Z785,Z1513,Z2481⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3886,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z928,(R Z1734 u36 36),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,Z1114,(R Z2061 u120 120),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z628,(R Z4071 u43 43),Z628,Z628⟩,(R u121 Z1268 121),Z2325,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R u65 Z68 65),(R u65 Z68 65)⟩,Z806,(R u63 Z1563 63),(R u50 Z2560 50)⟩,⟨⟨(R u7 Z342 7),Z3910,(R u7 Z342 7),(R u7 Z342 7)⟩,Z970,(R u100 Z1870 100),(R u56 Z2878 56)⟩,⟨⟨Z494,Z4002,Z494,Z494⟩,Z1151,(R Z2140 u58 58),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z683,Z4114,Z683,Z683⟩,(R Z1313 u58 58),Z2348,Z3500⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,(R u65 Z853 65),(R Z1603 u127 127),(R u124 Z2682 124)⟩,⟨⟨(R u1 Z398 1),Z3939,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1020 u92 92),(R u101 (R Z1904 u69 69) 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z545,Z4024,Z545,Z545⟩,(R u56 Z1191 56),(R Z2219 u123 123),Z3324⟩,⟨⟨(R u7 Z720 7),(R Z4145 u43 43),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1389 u92 92) u123 123),Z2374,Z3528⟩⟩,⟨⟨⟨Z267,Z3861,Z267,Z267⟩,(R u50 Z882 50),(R (R Z1653 u92 92) u94 94),(R u56 Z2755 56)⟩,⟨⟨Z454,Z3960,Z454,Z454⟩,Z1058,(R u101 Z1941 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z574,Z4048,Z574,Z574⟩,Z1222,(R u100 Z2264 100),Z3382⟩,⟨Z758,(R Z1496 u94 94),Z2437,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3602,(R u1 Z16 1),(R u1 Z16 1)⟩,Z768,Z1502,Z2453⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,Z901,Z1659,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨Z459,Z3965,Z459,Z459⟩,Z1097,(R u37 (R u7 Z1974 7) 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z595 u92 92),Z4055,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1235,(R u124 (R u100 Z2269 100) 124),Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,Z794,Z1518,Z2488⟩,⟨⟨(R u71 Z328 71),Z3899,(R u71 Z328 71),(R u71 Z328 71)⟩,Z947,(R u100 Z1799 100),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z483,Z3986,Z483,Z483⟩,(R Z1126 u94 94),(R u121 Z2096 121),Z3198⟩,⟨⟨(R Z646 u69 69),Z4084,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1277 121),Z2335,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z811,(R u63 Z1569 63),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u71 Z365 71),Z3920,(R u71 Z365 71),(R u71 Z365 71)⟩,Z986,(R u37 Z1885 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z520,Z4008,Z520,Z520⟩,(R u71 Z1167 71),Z2152,(R u124 Z3302 124)⟩,⟨⟨(R Z699 u94 94),Z4119,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1339 u94 94) u122 122),Z2361,Z3508⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3806,(R u100 Z180 100),(R u100 Z180 100)⟩,Z866,Z1609,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z428 65),Z3944,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1027,(R u37 Z1909 37),(R u121 Z2943 121)⟩,⟨⟨Z553,Z4032,Z553,Z553⟩,(R u56 Z1197 56),Z2236,Z3335⟩,⟨(R u71 Z733 71),Z1447,Z2381,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,Z773,Z1506,(R Z2460 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z913 u114 114),(R u101 (R u65 Z1692 65) 101),(R u56 Z2768 56)⟩,⟨⟨Z467,Z3970,Z467,Z467⟩,Z1102,(R u101 (R u71 Z2000 71) 101),(R u121 Z3137 121)⟩,⟨⟨Z599,(R Z4060 u51 51),Z599,Z599⟩,(R u57 Z1245 57),(R u37 Z2296 37),Z3413⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,Z798,Z1526,(R u121 Z2525 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3903,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z956,(R u100 Z1850 100),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z487,(R Z3991 u43 43),Z487,Z487⟩,(R u7 Z1132 7),(R u121 Z2109 121),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z654,(R Z4088 u43 43),Z654,Z654⟩,Z1293,Z2341,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u1 Z827 1),Z1580,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z369 71),(R Z3924 u43 43),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z994 u28 28),(R u101 Z1891 101),(R u57 Z2922 57)⟩,⟨⟨Z526,Z4015,Z526,Z526⟩,(R u71 Z1174 71),(R Z2167 u122 122),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R Z704 u94 94),Z4129,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1358,Z2367,Z3514⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3828,(R u100 Z185 100),(R u100 Z185 100)⟩,Z875,(R (R Z1629 u28 28) u64 64),(R u101 Z2732 101)⟩,⟨⟨Z443,Z3949,Z443,Z443⟩,(R Z1044 u5 5),(R u37 Z1913 37),(R u124 Z3095 124)⟩,⟨⟨Z564,Z4037,Z564,Z564⟩,(R u56 Z1201 56),(R u124 Z2255 124),Z3351⟩,⟨(R u71 Z742 71),Z1471,(R u63 Z2398 63),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R u65 Z26 65),(R u65 Z26 65)⟩,Z777,Z1510,Z2474⟩,⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,Z918,Z1712,(R u50 Z2772 50)⟩,⟨⟨Z473,(R Z3975 u51 51),Z473,Z473⟩,Z1108,(R Z2033 u36 36),(R Z3155 u127 127)⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,(R u57 Z1253 57),(R u101 Z2313 101),Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R u65 Z65 65),(R u65 Z65 65)⟩,Z802,(R u63 Z1557 63),(R u50 Z2551 50)⟩,⟨⟨(R u7 Z339 7),Z3907,(R u7 Z339 7),(R u7 Z339 7)⟩,Z966,(R u100 Z1866 100),(R u56 Z2865 56)⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,(R u7 Z1145 7),Z2132,(R u63 Z3230 63)⟩,⟨⟨Z678,(R Z4094 u51 51),Z678,Z678⟩,(R (R Z1310 u28 28) u58 58),Z2345,Z3469⟩⟩,⟨⟨⟨Z152,Z3775,Z152,Z152⟩,(R u65 Z843 65),Z1585,Z2647⟩,⟨⟨(R u1 Z389 1),(R Z3930 u51 51),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1009,(R u101 Z1898 101),(R u57 Z2926 57)⟩,⟨⟨Z538,Z4020,Z538,Z538⟩,Z1183,Z2211,Z3321⟩,⟨⟨(R u7 Z714 7),Z4138,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1365 u28 28),Z2371,Z3522⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,(R u50 Z879 50),Z1641,Z2748⟩,⟨⟨Z451,Z3953,Z451,Z451⟩,Z1051,(R u101 Z1937 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z571 u28 28),(R Z4042 u43 43),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1213,(R u100 Z2260 100),Z3372⟩,⟨(R u71 Z749 71),Z1489,(R Z2432 u127 127),Z3577⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3635,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z787,Z1514,Z2483⟩,⟨⟨(R u71 Z320 71),Z3895,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z940 u51 51),(R u100 Z1749 100),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z479,Z3982,Z479,Z479⟩,Z1115,Z2064,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,(R u121 Z1270 121),Z2329,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3752,(R u65 Z69 65),(R u65 Z69 65)⟩,Z807,Z1564,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u7 Z343 7),Z3912,(R u7 Z343 7),(R u7 Z343 7)⟩,Z971,(R u37 Z1873 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z496,Z4003,Z496,Z496⟩,(R u71 Z1158 71),(R Z2141 u58 58),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z685,Z4115,Z685,Z685⟩,(R (R Z1314 u28 28) u58 58),Z2353,Z3501⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3782,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u65 Z856 65),(R Z1604 u127 127),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z415 65),Z3940,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1021 u92 92),Z1905,(R u121 Z2939 121)⟩,⟨⟨Z546,Z4025,Z546,Z546⟩,Z1193,(R Z2220 u123 123),Z3325⟩,⟨⟨(R u7 Z722 7),(R Z4148 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1390 u92 92) u123 123),Z2375,Z3531⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3866,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u50 Z884 50),(R (R Z1654 u92 92) u94 94),(R u56 Z2757 56)⟩,⟨⟨Z455,Z3961,Z455,Z455⟩,Z1060,Z1957,(R u57 Z3110 57)⟩,⟨⟨Z576,Z4050,Z576,Z576⟩,Z1225,(R u124 Z2265 124),Z3384⟩,⟨Z759,(R Z1497 u94 94),Z2439,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296180 ok2296180)
