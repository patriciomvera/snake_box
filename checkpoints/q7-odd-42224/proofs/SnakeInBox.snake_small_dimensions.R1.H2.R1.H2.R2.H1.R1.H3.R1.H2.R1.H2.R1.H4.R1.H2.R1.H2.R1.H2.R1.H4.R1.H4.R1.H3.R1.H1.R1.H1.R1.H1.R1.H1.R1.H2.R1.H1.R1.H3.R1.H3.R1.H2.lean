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
private def s2296214 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 138548666662936) (lf 548869) (lf 548869)) (lf 15235063971) (lf 140750441922720) (lf 2056419)) (node (node (lf 1302673) (lf 12482895930) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 1827023) (lf 3178765)) (node (lf 6641530511650192507012) (lf 106114751783081) (lf 6376087635) (lf 3408193)) (node (lf 990879889489084564) (lf 1126002723126591642) (lf 53332287299617) (lf 3359091))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 2751766533) (lf 117111747289221) (lf 8389615675)) (node (node (lf 9731940489) (lf 14227767363) (lf 9731940489) (lf 9731940489)) (lf 90673421238059478307651620) (lf 14430134419) (lf 3473689)) (node (lf 118209782161559) (lf 12282405043) (lf 68725718605853) (lf 3342667)) (node (lf 14966595743) (lf 68723839311917) (lf 23891640356) (lf 3408255))) (node (node (node (lf 73735) (lf 11543273516) (lf 73735) (lf 73735)) (lf 25841275035683) (lf 1695949) (lf 14020088513050138345532)) (node (node (lf 12013756563) (lf 14363033684) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 121510599237781) (lf 3408169)) (node (lf 88520954929289) (lf 1387137825643986964) (lf 139103322218709) (lf 3342685)) (node (lf 53330676293661) (lf 4228341815) (lf 1941613) (lf 12214919222))) (node (node (node (lf 92919001391241) (lf 14362771508) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663461) (lf 7315628109) (lf 3187075)) (node (lf 86321931657363) (lf 3288719405) (lf 14564384981) (lf 3359031)) (node (lf 102815008776339) (lf 104465887019158) (lf 53332690034719) (lf 3408231)) (node (lf 123708011454621) (lf 1581121) (lf 138554371817676) (lf 16912449543)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 8338730055520019054755) (lf 581699) (lf 1728691)) (node (node (lf 1433759) (lf 123157785346106) (lf 1433759) (lf 1433759)) (lf 58827831861283) (lf 6510223377) (lf 3211535)) (node (lf 7822230220957683957892) (lf 106114751733905) (lf 14967087323) (lf 3522881)) (node (lf 1302559) (lf 35738222026781) (lf 12986944727638820388896) (lf 3449251))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 963883583311200390) (lf 8255266875)) (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 130304007577771) (lf 48933972369429) (lf 3244315)) (node (lf 7895918115861830975622) (lf 12550856883) (lf 68725987057741) (lf 3277139)) (node (lf 12819095703) (lf 68723570810909) (lf 2932806) (lf 3539327))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (lf 3154452519) (lf 1794255) (lf 139105000063196)) (node (node (lf 46730922074131) (lf 16913186940) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 990909030104334484) (lf 3195179)) (node (lf 972861642219094152) (lf 12148162708) (lf 139103322218653) (lf 3440993)) (node (lf 53330676293649) (lf 4228309023) (lf 7315742765) (lf 12886007872))) (node (node (node (lf 24740957921293) (lf 105565330604086) (lf 24740957921293) (lf 24740957921293)) (lf 1333091880732508196) (lf 15906480325) (lf 3260675)) (node (lf 117108525670547) (lf 35737416605737) (lf 14564384921) (lf 3506487)) (node (lf 1286173) (lf 1531963) (lf 122610245099679) (lf 3539303)) (node (lf 8265006124671624773784) (lf 35738221944865) (lf 16040935630) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 1728707) (lf 2097384)) (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 129205167038635) (lf 1728595) (lf 3457297)) (node (lf 30238247673875) (lf 3691421747) (lf 14698569883) (lf 3162439)) (node (lf 6375612447) (lf 68723570860085) (lf 9445746397716005191840) (lf 3391869))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 95119098552453) (lf 15638077577) (lf 16846250171)) (node (node (lf 1543675923) (lf 14227767375) (lf 1543675923) (lf 1543675923)) (lf 97318390243469) (lf 48933972254741) (lf 3440925)) (node (lf 48929945346057) (lf 12550824083) (lf 68725718556701) (lf 3473749)) (node (lf 35736342749213) (lf 1564735) (lf 1908905) (lf 10470088732))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 3691372583) (lf 1925339) (lf 25636585534)) (node (lf 29139004497941) (lf 12819243183) (lf 999917878962176198) (lf 3178801)) (node (lf 32437673631771) (lf 1499191) (lf 139103053652125) (lf 3539297)) (node (lf 123705863954589) (lf 106115691405471) (lf 892973) (lf 1695751))) (node (node (node (lf 9887797121271134789636) (lf 13893025846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318121824393) (lf 15906480269) (lf 3416479)) (node (lf 117108525703317) (lf 3288702993) (lf 1777877) (lf 3473723)) (node (lf 85837127663781805736230924) (lf 94905178124558541550665754) (lf 53332690051161) (lf 3285391)) (node (lf 1335331) (lf 11806208975238779502624) (lf 24696946736) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 14362574876) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391493) (lf 5704818693) (lf 2056315)) (node (node (lf 3288604689) (lf 123158187999296) (lf 3288604689) (lf 3288604689)) (lf 1053944579064422562) (lf 14430150867) (lf 3326231)) (node (lf 87421443301523) (lf 3959873587) (lf 68725987057755) (lf 3162443)) (node (lf 6375596055) (lf 35738221977645) (lf 15772442787) (lf 3506557))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (lf 774711505958748292) (lf 1044953874094915720) (lf 68726792364093)) (node (node (lf 10403094675) (lf 15033172047) (lf 10403094675) (lf 10403094675)) (lf 1062946280693907620) (lf 12544200349672429617172) (lf 3211559)) (node (lf 10330573011789929414664) (lf 33538661720085) (lf 123709890977949) (lf 3473755)) (node (lf 18143888220177) (lf 4362592311) (lf 15906726115) (lf 11543830572))) (node (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059360931) (lf 7315529805) (lf 17249050817)) (node (lf 46732801155093) (lf 12819226791) (lf 999917328870719638) (lf 3424565)) (node (lf 10404369013426501148690) (lf 1396146124410372118) (lf 9298167940976811278492) (lf 3457381)) (node (lf 106113677893785) (lf 105015911309471) (lf 8389501005) (lf 1753095))) (node (node (node (lf 918820095555379332) (lf 138550679928886) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 647239) (lf 3547567)) (node (lf 99516339626117) (lf 4362477585) (lf 15101272217) (lf 3326269)) (node (lf 121506572230805) (lf 855786745484361882) (lf 53332690018337) (lf 3457393)) (node (lf 10699336765825203077155) (lf 141300197744801) (lf 1007699) (lf 13892780056))))) (node (node (node (node (node (lf 548883) (lf 92369446043676) (lf 548883) (lf 548883)) (lf 11476983971) (lf 140750441808032) (lf 2056403)) (node (node (lf 1433745) (lf 13893058618) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 1958095) (lf 3195149)) (node (lf 7822122132367603810436) (lf 106114751766697) (lf 6376087579) (lf 3440961)) (node (lf 990879889489084556) (lf 9224227823600260169882) (lf 12986944728738600517664) (lf 3391859))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 29140078338053) (lf 954875284410613892) (lf 1007723)) (node (node (lf 10805715085) (lf 14228676692) (lf 10805715085) (lf 10805715085)) (lf 90673421238059478307602444) (lf 14698569875) (lf 3490073)) (node (lf 118209782145171) (lf 12550840499) (lf 53332555767885) (lf 3178833)) (node (lf 10671579287) (lf 68723839311901) (lf 23891312676) (lf 3441023))) (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 1679555) (lf 141304224768221)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719403) (lf 990910679573217476) (lf 3424553)) (node (lf 720660063086346376) (lf 11363464594523139899412) (lf 123709890928797) (lf 3342687)) (node (lf 35736342700049) (lf 4228341807) (lf 893035) (lf 12482723847))) (node (node (node (lf 10268844169) (lf 123157382692916) (lf 10268844169) (lf 10268844169)) (lf 22542605918217) (lf 14027432133) (lf 3195139)) (node (lf 99516071190675) (lf 35737416622121) (lf 119311441764505) (lf 3408183)) (node (lf 120409073868947) (lf 100617260679318) (lf 6510338079) (lf 3424615)) (node (lf 106113677861009) (lf 35738356260913) (lf 138554371817644) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 102265050841116) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 680003) (lf 137454121795762)) (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 10994520702001000833058) (lf 12396644407632502292496) (lf 3244303)) (node (lf 7822230220957885309060) (lf 797232803100295312) (lf 14832853147) (lf 3547567)) (node (lf 2214846491) (lf 68723839311931) (lf 123709890961569) (lf 3187075))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 99517145063587) (lf 15637995717) (lf 16980599019)) (node (node (lf 11879587985) (lf 15033983072) (lf 11879587985) (lf 11879587985)) (lf 95119232770189) (lf 51132995625029) (lf 3277083)) (node (lf 7896026205551422750854) (lf 12282388643) (lf 68725987057693) (lf 3375445)) (node (lf 14966579351) (lf 68723570745373) (lf 2932774) (lf 10200743943))) (node (node (node (lf 1237127) (lf 14362705964) (lf 1237127) (lf 1237127)) (lf 3691323431) (lf 1925327) (lf 140754468831452)) (node (node (lf 29139004465171) (lf 138553498501216) (lf 29139004465171) (lf 29139004465171)) (lf 11142112670088899674150) (lf 990910679573102740) (lf 3391789)) (node (lf 972865490711134344) (lf 99517749035156) (lf 139103053717709) (lf 3473761)) (node (lf 87045020344130017658339344) (lf 96111964126363120197550110) (lf 68726792478765) (lf 1597447))) (node (node (node (lf 24740957888517) (lf 12214362166) (lf 24740957888517) (lf 24740957888517)) (lf 1333088032240467976) (lf 13758931085) (lf 3285391)) (node (lf 117110136283283) (lf 3288703017) (lf 14564384921) (lf 3522871)) (node (lf 85835946946058649289785356) (lf 34638710399019) (lf 1008928926708908190) (lf 3359083)) (node (lf 8265006124671624773776) (lf 11806208975238779502624) (lf 16040706222) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 10469629980) (lf 1335443) (lf 1335443)) (lf 3020202019) (lf 1859779) (lf 2097368)) (node (node (lf 2214731785) (lf 13893107776) (lf 2214731785) (lf 2214731785)) (lf 129205167055019) (lf 6107603027) (lf 3211543)) (node (lf 30238650343447) (lf 3959857203) (lf 9224371956933029675162) (lf 3211591)) (node (lf 2080595991) (lf 33539064438813) (lf 9445746397716005126304) (lf 3416479))) (node (node (node (lf 11074117765) (lf 14362673192) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 15638143113) (lf 16846119099)) (node (node (lf 3422724115) (lf 14228774996) (lf 3422724115) (lf 3422724115)) (lf 130304007577765) (lf 12544200349672429731908) (lf 3522845)) (node (lf 48930482233353) (lf 1482805) (lf 68725718491165) (lf 3490133)) (node (lf 35736342749209) (lf 35738356244535) (lf 1925227) (lf 11274616839))) (node (node (node (lf 22541666164741) (lf 102266661453876) (lf 22541666164741) (lf 22541666164741)) (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 210014908956734)) (node (lf 46731190542357) (lf 16040468655) (lf 999917878962176150) (lf 3211569)) (node (lf 50029859676187) (lf 34638307581975) (lf 9298167940976811344076) (lf 3375461)) (node (lf 106113677910169) (lf 106115691372719) (lf 8389501005) (lf 1695879))) (node (node (node (lf 95118293082253) (lf 116560447045686) (lf 95118293082253) (lf 95118293082253)) (lf 128104984289447) (lf 8707854109071898083468) (lf 3449251)) (node (lf 99516071190661) (lf 35737416572945) (lf 14564368537) (lf 3522875)) (node (lf 88521223397525) (lf 94905178124557991190806554) (lf 53332690051153) (lf 3375473)) (node (lf 2617548835) (lf 1441187619047604256) (lf 202317387923504) (lf 10201096216)))) (node (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 3020234789) (lf 11953868503918561476612) (lf 1024123)) (node (node (lf 5436088337) (lf 138551351017536) (lf 5436088337) (lf 5436088337)) (lf 1417261) (lf 14698586323) (lf 3375385)) (node (lf 100615582834835) (lf 3691405347) (lf 53332555816989) (lf 3195211)) (node (lf 6375858207) (lf 35738221977629) (lf 128658095751330) (lf 3539325))) (node (node (node (lf 13221798021) (lf 100067101294636) (lf 13221798021) (lf 13221798021)) (lf 810740302977712260) (lf 1044953874766020744) (lf 1711436586065690716)) (node (node (lf 12013707411) (lf 15034081376) (lf 12013707411) (lf 12013707411)) (lf 1062946280693907596) (lf 121510330785989) (lf 3227943)) (node (lf 10330573015638421454856) (lf 11363464594523139899412) (lf 139103053766869) (lf 3490139)) (node (lf 35736342732825) (lf 4362592303) (lf 15906726059) (lf 12080021511))) (node (node (node (lf 84122371432581) (lf 12080242740) (lf 84122371432581) (lf 84122371432581)) (lf 783718705347707014) (lf 6241755205) (lf 17248821441)) (node (lf 29139004465157) (lf 16040583343) (lf 1777753) (lf 3473717)) (node (lf 102815008792731) (lf 1396149973036613654) (lf 9298167940976408625308) (lf 3506533)) (node (lf 123705863938201) (lf 864796144299262110) (lf 8389500973) (lf 1753223))) (node (node (node (lf 253969) (lf 105565599039546) (lf 253969) (lf 253969)) (lf 1044928033423917192) (lf 778319) (lf 3178761)) (node (lf 117108525670533) (lf 91880723694654925561987088) (lf 1777817) (lf 3277119)) (node (lf 88521223348365) (lf 1126004372998078634) (lf 53332689952801) (lf 3482023)) (node (lf 11208532131) (lf 141300197630113) (lf 1007667) (lf 116558433779736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568469331996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235080355) (lf 1597507) (lf 2056371)) (node (node (lf 1302663) (lf 116560715481146) (lf 1302663) (lf 1302663)) (lf 58827026571307) (lf 1712209) (lf 3244301)) (node (lf 7822230220957885309074) (lf 97318390276241) (lf 8255135771) (lf 3473729)) (node (lf 990878240020267148) (lf 35738222026805) (lf 12986944728738600452128) (lf 3473779))) (node (node (node (lf 4630618117) (lf 102265856147496) (lf 4630618117) (lf 4630618117)) (lf 3557138469) (lf 1630279) (lf 1007707)) (node (node (lf 11879456909) (lf 1753155) (lf 11879456909) (lf 11879456909)) (lf 97318390292645) (lf 8043744303020015894674) (lf 3522841)) (node (lf 118209782210711) (lf 12148170915) (lf 68725987057749) (lf 3244369)) (node (lf 12819095707) (lf 33538661785629) (lf 195720318058532) (lf 3473791))) (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 2751782947) (lf 1794253) (lf 140754468946156)) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 990910679573217428) (lf 3457321)) (node (lf 7969714099905612644488) (lf 1387141674136010772) (lf 139103322218701) (lf 3375457)) (node (lf 53328528744465) (lf 4228341791) (lf 8389501035) (lf 12483354682))) (node (node (node (lf 11342651529) (lf 138550545711156) (lf 11342651529) (lf 11342651529)) (lf 26940786647049) (lf 14832771277) (lf 3227907)) (node (lf 117108257235091) (lf 3288719401) (lf 15101272279) (lf 3424567)) (node (lf 981871590655615122) (lf 104465886920854) (lf 6376087583) (lf 3457383)) (node (lf 123705863905425) (lf 35738356260897) (lf 130307833036972) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 29139809902627) (lf 1614019) (lf 17248887001)) (node (node (lf 1695919) (lf 12885450816) (lf 1695919) (lf 1695919)) (lf 102816082665643) (lf 15101206673) (lf 3260687)) (node (lf 1237015) (lf 864788446912512144) (lf 14967070931) (lf 3178821)) (node (lf 2214846487) (lf 33539064504365) (lf 141302345474209) (lf 3219847))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 13356277897) (lf 16980599003)) (node (node (lf 14027202705) (lf 16912449603) (lf 14027202705) (lf 14027202705)) (lf 130303739125925) (lf 51132995624981) (lf 3326235)) (node (lf 1253401) (lf 12282388627) (lf 68725718556749) (lf 3391829)) (node (lf 14966841503) (lf 95509714830349899919622172) (lf 24025546790) (lf 10201653272))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 30239724199971) (lf 1794243) (lf 8255168575)) (node (lf 46732801122323) (lf 11879702699) (lf 118211661586583) (lf 3457325)) (node (lf 972865490711117960) (lf 99517749035156) (lf 121510330736797) (lf 3490145)) (node (lf 87046200935750735069642768) (lf 106115691405495) (lf 1024109) (lf 1105987))) (node (node (node (lf 9887797112474236461060) (lf 13087719478) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1333091880732508168) (lf 15906611405) (lf 3326211)) (node (lf 86321931657349) (lf 35737416605713) (lf 15101272277) (lf 3359035)) (node (lf 85837127537679366701088780) (lf 94902964506261946789871642) (lf 1004422578034032798) (lf 3391851)) (node (lf 8265006124671624741008) (lf 1441187619047702576) (lf 7315529777) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 13892812828) (lf 1597587) (lf 1597587)) (lf 3557072931) (lf 1613893) (lf 1900760)) (node (node (lf 3288473609) (lf 116561118134336) (lf 3288473609) (lf 3288473609)) (lf 129205167022243) (lf 5704933395) (lf 3227927)) (node (lf 10256524826167014998022) (lf 3557187619) (lf 1810525) (lf 3227975)) (node (lf 6375596059) (lf 68723570860077) (lf 9445746397715736690848) (lf 3441021))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 972891882010476680) (lf 1135045110511911098)) (node (node (lf 1812127763) (lf 1753167) (lf 1812127763) (lf 1812127763)) (lf 130303739076749) (lf 12544200349672429731860) (lf 3178785)) (node (lf 10330320810210796666888) (lf 33538661834789) (lf 105181121531399715726917660) (lf 3539285)) (node (lf 53328528793625) (lf 35738356244511) (lf 7315742763) (lf 11275395112))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 100616656707747) (lf 1679437) (lf 25636356158)) (node (lf 29138736029701) (lf 11745452199) (lf 972895731106496662) (lf 3375413)) (node (lf 32437539397651) (lf 1396149973036711974) (lf 8265136760400524181660) (lf 3391845)) (node (lf 123705863954585) (lf 106115691372703) (lf 8389500973) (lf 14227767303))) (node (node (node (lf 95118293049477) (lf 14362787894) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 1695823) (lf 3482023)) (node (lf 117108257235077) (lf 4362477609) (lf 1843417) (lf 3244349)) (node (lf 88521223397517) (lf 105015911211163) (lf 53332690051105) (lf 3408241)) (node (lf 2885984291) (lf 1441187618913386528) (lf 24696717360) (lf 13087473688)))) (node (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 14295867589) (lf 8389615723)) (node (node (lf 5436219409) (lf 1695811) (lf 5436219409) (lf 5436219409)) (lf 26941055131685) (lf 14295916691) (lf 3408153)) (node (lf 118207768879251) (lf 3691405331) (lf 68725718605909) (lf 3244363)) (node (lf 10805829783) (lf 68723839311925) (lf 7315431461) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 102266124582956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 810742502202318980) (lf 1044953874766004360) (lf 1711436586065690684)) (node (node (lf 14161191059) (lf 16912449615) (lf 14161191059) (lf 14161191059)) (lf 1062944631225090188) (lf 121510330785941) (lf 3326247)) (node (lf 10330573015638421438472) (lf 1387141674136125476) (lf 121510733455517) (lf 3244381)) (node (lf 53328528777241) (lf 4362592287) (lf 15772442795) (lf 12080701492))) (node (node (node (lf 92919001325701) (lf 13893009460) (lf 92919001325701) (lf 92919001325701)) (lf 819750800968704134) (lf 7315497029) (lf 141304157438144)) (node (lf 46732801187861) (lf 8781505959783715651750) (lf 53332287332377) (lf 3506485)) (node (lf 102814874558611) (lf 105015642841255) (lf 1826911) (lf 3539301)) (node (lf 106113677893777) (lf 864796144030826654) (lf 139104127639725) (lf 15033171975))) (node (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 1044931881915957384) (lf 1712335) (lf 3211529)) (node (lf 117110136348821) (lf 97318524526761) (lf 1794139) (lf 3350935)) (node (lf 121506840682645) (lf 1126004372998078618) (lf 53332555800657) (lf 3506545)) (node (lf 11476967587) (lf 106115624206496) (lf 679987) (lf 14362542104))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 15235113123) (lf 565315) (lf 1859795)) (node (node (lf 1433735) (lf 14362820666) (lf 1433735) (lf 1433735)) (lf 32438613270563) (lf 6510223437) (lf 3162383)) (node (lf 7822230218758660702340) (lf 106114751766673) (lf 104576584825608357357961242) (lf 3506497)) (node (lf 990879889489035404) (lf 35738222026797) (lf 12986944728738332016672) (lf 3252619))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 3557072901) (lf 1468216364241534982) (lf 1007675)) (node (node (lf 10805715081) (lf 1753283) (lf 10805715081) (lf 10805715081)) (lf 97318390292621) (lf 1744981) (lf 3195163)) (node (lf 6715326495144419672198) (lf 12148170899) (lf 53332555767837) (lf 3342673)) (node (lf 14966579355) (lf 68723570810925) (lf 195720318058532) (lf 3506559))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 30239724216359) (lf 1925325) (lf 140754468946140)) (node (node (lf 29138736029715) (lf 15034138720) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 972894631594852500) (lf 3522857)) (node (lf 972865490711134356) (lf 12148162724) (lf 123709890863261) (lf 3408225)) (node (lf 53330676293657) (lf 4228309039) (lf 8389501035) (lf 12885426183))) (node (node (node (lf 1155085) (lf 102266795671606) (lf 1155085) (lf 1155085)) (lf 10920688686960707141640) (lf 15906513101) (lf 3252619)) (node (lf 99516339626131) (lf 4362477615) (lf 1777879) (lf 3473719)) (node (lf 981886983952621714) (lf 855784546461073558) (lf 12913153249393756454942) (lf 3506535)) (node (lf 123708011454617) (lf 35738356162593) (lf 138554371571884) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 2751766563) (lf 1630403) (lf 17181769944)) (node (node (lf 927837191354318982) (lf 13087801408) (lf 927837191354318982) (lf 927837191354318982)) (lf 102815948431523) (lf 1008921229322190992) (lf 3326223)) (node (lf 17044108140563) (lf 1466419) (lf 14967070875) (lf 3195205)) (node (lf 4228128799) (lf 33539064504349) (lf 8302034753247350751392) (lf 3375485))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 99517413531813) (lf 15637995657) (lf 16980598971)) (node (node (lf 7674638256168252833928) (lf 16913031292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125901) (lf 46734814781461) (lf 3391773)) (node (lf 13745439023113) (lf 12550824099) (lf 51132995575837) (lf 3424597)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 24025546790) (lf 10469212167))) (node (node (node (lf 1630343) (lf 138550008840236) (lf 1630343) (lf 1630343)) (lf 3691307043) (lf 1925315) (lf 25636585566)) (node (lf 15944596496389) (lf 11879702695) (lf 122609976533143) (lf 3457327)) (node (lf 1269787) (lf 12148048020) (lf 139103053717661) (lf 3514795)) (node (lf 106113677910173) (lf 106115691405487) (lf 893005) (lf 1597575))) (node (node (node (lf 9887797121270329483268) (lf 12214460470) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1333091880732491784) (lf 14832738445) (lf 3350935)) (node (lf 99516339658901) (lf 4362477613) (lf 15101272277) (lf 3391803)) (node (lf 85837127663781805736280084) (lf 94905178124558541550665770) (lf 1843297) (lf 3457387)) (node (lf 8265006124671490523280) (lf 1441187619047702560) (lf 24696946768) (lf 102264782405656)))) (node (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (lf 29140078370853) (lf 5704884293) (lf 17181769944)) (node (node (lf 5435957257) (lf 14362869824) (lf 5435957257) (lf 5435957257)) (lf 1053937981860438178) (lf 12470404363979179180050) (lf 3277079)) (node (lf 10256632915856606773254) (lf 3557187603) (lf 53332555817045) (lf 3342663)) (node (lf 4228112407) (lf 68723570860061) (lf 9445746396616225063072) (lf 3473789))) (node (node (node (lf 11074183301) (lf 138549740404776) (lf 11074183301) (lf 11074183301)) (lf 810742502202319010) (lf 1044949476048404616) (lf 2072701)) (node (node (lf 10134659219) (lf 1753295) (lf 10134659219) (lf 10134659219)) (lf 792728653582860428) (lf 12544182333624451366932) (lf 3522851)) (node (lf 10330573015638421454868) (lf 29140480991253) (lf 139103322218715) (lf 3359067)) (node (lf 53330676293663) (lf 4362592315) (lf 1630370142566047786) (lf 11543085063))) (node (node (node (lf 9739988966106397196292) (lf 12080144436) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100617059377319) (lf 5436448837) (lf 17249050849)) (node (lf 46730922074117) (lf 12819226795) (lf 999917878962077846) (lf 3391797)) (node (lf 10404368998033204142098) (lf 1396149973036711958) (lf 9298167940976811344028) (lf 3424613)) (node (lf 88521223381137) (lf 105015911309487) (lf 7315497005) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 123157516910646) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 663631) (lf 3514795)) (node (lf 117110136316053) (lf 3288670225) (lf 15101272217) (lf 3277117)) (node (lf 121506840682651) (lf 138001528610987) (lf 53332690018385) (lf 3441009)) (node (lf 3422871587) (lf 141300197744817) (lf 202317387923504) (lf 10201194520)))) (node (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (lf 3557105701) (lf 14295801989) (lf 8389615707)) (node (node (lf 82209907429036952849055752) (lf 1695939) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 90671650296583557193433100) (lf 14698602707) (lf 3424537)) (node (lf 100615985504407) (lf 3959840803) (lf 51133398294557) (lf 3260747)) (node (lf 12819112095) (lf 35738221912093) (lf 23891640388) (lf 3383707))) (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 12175328519692063703106) (lf 1711436586065559612)) (node (node (lf 10403111059) (lf 16913129596) (lf 10403111059) (lf 10403111059)) (lf 1062946280693858444) (lf 117112149942421) (lf 3375401)) (node (lf 119307280507029) (lf 1387141674136125460) (lf 139103053766813) (lf 3277149)) (node (lf 35736342732817) (lf 34638576148527) (lf 9224444023324234498218) (lf 12214255623))) (node (node (node (lf 10268778629) (lf 116560312827956) (lf 10268778629) (lf 10268778629)) (lf 1384489) (lf 5167947789) (lf 3162371)) (node (lf 46732801122309) (lf 1450033) (lf 14564384981) (lf 3522869)) (node (lf 120409073885339) (lf 104465887019174) (lf 6510338139) (lf 3359079)) (node (lf 123705863938193) (lf 860289795624386718) (lf 139104127393965) (lf 15033491552))) (node (node (node (lf 9961593105864873607174) (lf 13087752250) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915941000) (lf 1695943) (lf 3227913)) (node (lf 117110136283269) (lf 106114751783085) (lf 6376104027) (lf 3375425)) (node (lf 720662262378037388) (lf 1126004372998013082) (lf 53332555735073) (lf 3539313)) (node (lf 12013838499) (lf 140750441922736) (lf 203417839091762) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p2296214 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29b6090814a8ab711442a945578ab611142ab4a6b821a29a62ae84d294cf08a414782b694cb186c3294a6380e6075c0c3465f8f16197c0024a61858a0d5252fc2c50be1072e06c80dd039509f6032827c8cff1e1c33f443d89f616c4032843c94bb186c31d4a5b89aa135c24f856a94b323b435f4917867e1c8648b84b4887f1c8421f4a5786460d3252ac65d0c25294e10f826e942727b450985a094a317043244a4f86260e1419f4a4d86220d62525c54f0989292624c84df098925e61b1836105b225e211ec631047926461c88990948f18241a64a458e921622521c5fb0c8229063ac85a0947f13ec2d88065087128f629284b4947717e425a4a39822604444704a37843e28d6188834094670e444814a31868225de2fe84b48d8b25dc3624a2f8c82272c25a4a2d8cb628ae272861294530c1c17f808e8da30bec368807e931b06f42c447898c761d664c687588d4b173431e469f8f121a7a33cc6790d491a26344807e944f03dc1a44a2581fa0d22511c0b902cd288638186e513dd287e27d8612943b04840a446758cea1b1250dc6590c21239e3028013016e239c1b182d906c128660de85270b1217b42d0446588ce119432546c38f121b0a49dc93b0b11239647286c2942f048c1b14a158712285238ec71d087d28560dd83ee923304f4362877b0d411cb648c872c942725c43604a1182421352507c05104dd283626e81c7026d27d605f89f4941717442d04a0987620d7a503c4eb0c25281627c8612940719643254a0182420d824ffc0d9096d05060a0827493fb09541af49fb843209ba38fc38707d919ae21f866b0e3d27e603b82be877f091c1df835493ef180c20e84df098527d60d181668d471d3c35149f391ca1a7a489c291057907560ea891293e304841b149ef84960d524f6c24b04d127ae2fd895493d30dec1bc8633034605924f3c0d9068908f619483cd06f908de11b800b0479279605c89e38a160592330c09b04d20b2403f86870cc21c8c24546fb8d1a1dc437d49e187720fb24efc49b0985277607a84c693b7107426147198cc21c6421f49d986260e1419e49d78f1a198a4eac2f9091217da0f7c61b0c7907a60f4808103dd274e04a809307e5143e0d3850f0ad52746313836e939f17ec32949cd83b2076c44c49cb8f2a1cbe3c4872e93930f041ab49c78bf618fa4e2c755011e270e0ad83d906f91d5614689c28ce3008400f8095012e168c3aa86710eea17d238dc71b087d270e1eb837a935716c44d549c1870e222a4dfc321069126f6433838d107526ee1478380937303c434cc54f09321312337c699087e19bc3904981879e26024d2c37d0702067c4d249b785fa023a4aec5b112b926d61cc8385107926ce498878e928b14942c4475f928a1d7a4d8c3cd06c126be12b808e935b245c25b49ab931618524d4c39d1001269e1cc839d109d269616b808e934725841fa49a1906e267e32c8612933b168c3ac86750db60d124cdc22d06991abe3c986ae93330fd44cbc9610689256e27c895a932b186c4c9c5db0c792646310863e931f13c430a498d8ef61e5a4c5c4e70ff9262627d89878b6218524c2c01913071034207843893030f44047497f84ae25f61e9836492f70b444bcc19f011d25de33a86da92b313ec4ac46b38cf21aca366c77b0d9925d6180808e92e71dd44b8c7930ea925be115834692db0c941a3496b864a08b41a34969887610e4231842292cf13ec30a4965875214c432046a78d261e3435346cb8f261b2a4b1c32701c60d224b0c6d70e011b263c686c891ff23fc357495f86460d1a4aec4fb0c2d228e451801892b7195c30b49598cb2185a43fc7d71166023a3abc7890ead1f1643f87c50031255e42a865910c9255648e83ec92a71e741f843eb87660faa4a8c9310e89253e086894106b125361938348929723a435f49498b32182a4a3c4e10c2525163cf877292870f043294941826e1b86370879f0d3524fe03f843f0d121e3438d493d8a86131249dc7070e9b1d3c3a647918b061e443c987469273126426a493791f21dd249ac5f10c9e24ce4988772924f0c9c0758348923b19443cec91d0f391c2638489270ca51d8e3c487628dd719e437549318f3e1e72497c0ff069d24b63b187890f4524ae1908360925318bc30549278cf21ea2492c54f0c91248e3d186e58f121b92490c4e10c29247e24d860a923b1e7c37f46df8cf21b7a48dc49909a124663c9869c922f19dc36e49158a6218fa489c1e5011d1e063c085fe922301fc02c86870f1619ea487c0fd0699243603982be92171c5c347c07f0cde1a3a484c2170679235e46b84b4920f03141a44905843e0cf2399c6730f2919de33b873292070c4c19f48fd838e23f2480c8fb07dd23fe3c9870091fb0fbc31f88fb8e0223e63c9879091ef13cc30948f5843623ce12585a111e316ac477c75311db1e7c3af43eb85d2092c1f5835511d71bfc474c79f0dc1239e00c825b016e0d8a472c7890e05238e0b8816f00d605540a888e1800a01fc331878d0d11199e00286658cce199246fc5a10db623763bd875891b70c4419f48d98cf21c2246bc70111ab1e4c39646d9800a10fc33287870e3919ce33986d891a7188431e46d78f261b5a368c6870f161b420efc375057507460ef81d1011d113e227801891a3092c2d548cf84a216aa466c2ef07d9) (q (ReplayFast.packedGroup 6 0x239c332830a91eb091c47a430b948a0c2c32c84e7112d291627388c88617139c18549a190f60f7c44548af89ca2322185c30b112d19961b684db09ce206417480d303760fd437f87030d3e04f409b8887114a22d41d988ae8c530c6431389d106e2194c14385030cc909361268a45134218a443c899f10d12a9632c8657113126864d08826948b213c4cf883e85070a0c47048af80aa014c18c88e906aa22bc47ac243138918a62e888f48b93086c50942ed8d3e2912126c8e706da093441d88230fda202417481bb07ea1c044b8821b141509361b6824d05da0a1440f88250fce20dc1d98a1509ba1c1441a87370cae165c24285d105de17da142c285107a17243f4428585d218a414287ee8c530ba40dd83f50e061b0c10d89ec86db18a440283871015093612682ed900a202c5588802850b0c641d98a2107d90936142881f104a20b43d988290fce0c641d98a1501a606ec37f87010e061c1447486ed11aa25c434f8737026e04f408982ed154a0db4488824d06a92a9600f80210b450bb6176809715490a1614287e90fde2ac617483b307da2abe37f8aad92622aa63138650850b0a1441e85c986320ecc1f5ca2114290a161dc80d303760ba41fa87030d3e04dc09e805500a6010438088d50d961bfc47483eb050a0c6c5544285910221f408882e901a62714333824706aa17f425a852f0a3e1c7410d82850b920a821f5c1bb07d518a61c4839f1079141614389d086db044406983190cda2714141836d06de14142fc8629096a14bc21f4aab93e604f2554c24306a92a9e32b8597090a2a962e885f691cf239c42f43df8cb20c2e200840305a20f7c040830a9473139c46048e791ce004c1938239068d239e0818765064a0d22457c319048e0d52455c82d10522382453c073056d228e30184c4913f0854447c8a911721f74470486d8b8a24fa42cc3cd07fa28a408f89c8908700ec2f082be90570a3c354801690230cc454480148feb0c443d6833f0faf1b5c37147d38c66144a3e7c331065e11323e6c315062e199a17fc15b07b20de20b0c2ff060e1f2a08cc331093a04640b080c28f972604047815b06f1142e285863302c7058c3dcc32f07011ed630484c88f63087c40147ad86220d5a3cfc31106a9058e319844d02c61e4e198838082c7058c226478d91660a3c148800d0f1700543b24787806a01e23c2c89305220034449828f05221e0e00a876c8cc3063c330477b801e239a1f5c31907d500663ef80188ef31f8c3bc47718f5a1dc23b7c7c10edd1db63e4876c8ed71ef43b547658fae228a3a7c7db0ec91cee3d8874e8e731ed439d46fd8f721ce2229c7d308a500fe01f86fc881f013c20744058f9a1012214c47f08511c6e3e9871a884f11e4204842688a71f3c2294017802e114a006c00d08a5005600a8452803322ac00c4779915e00623b8c7f500311dbe43680188edb223c00c476b90b200623b2c8a700311d3e40880188e7720ac00c47399086006238dc89f00311bf63e58018889b113400c440f881e0062202c4050031104620880188887110c00c440d881a0062209c413003119b637e866c8df31bf437c46bd8dfa1af2356c6fd0d5900163b880048d771e1c35d46958f0e1a5238ac7870e291c463c6871a8cc71e34331470f8f1a1c3a341c78d0d0501fe3c5807e8e171e2c38841f98e1607e2363c70b0d8d1b3e3c986ce8d231e4c34846ef8f261bba343c74f0d0d1ade3bd86b685971dec165409f8ef6027a39bc77b0ef11ca63bd87648b6f1e7c2db468b8f3e1a2a2ffc7850bfd1b3e3c185fe8b6f1dac2db46b78ede16da348c76d0b6d141e39c85068d171cdc28346878e76141a24bc729092d0b2e36782ca83f31adc0fc409f8d22027a03fc68700fd19a6345807e800b19a4002466d8cda0012330c4770cc1286626e8a1891c70e4c47148e7802a239a4e2c0431471260e19489c487d70e1c1f54969930625a2488c04112212726194836092271774489475586521d524cdc325133517a618c89c884a7011412944978816125a2b3c47b0acd106e203841a80b3010402c40578082015a213c047084d122e23b848a822f010c08b411580860452247c47d091d04a602581288257012c09541278096049a12ec04d04b9096e026825a8ad712042b544a588221292241c4830bd117ae24185ea8b37104c2cd456d890215b2214c40f085127960bc89e48a1f12042874aa389b222da1bfc37f00fd2a8608a89d7800a275c3494a9f862e0c5410e86668d1b19442f882e50c9e17c40cd82f707971a341e546638cc6001254ec6ef0f261e8254dc0c503011bce38586f295331b54376c79f0dd925ee055897a952f048c1b047818f3e1e0254ac28f06f51aa6318837a8ccb055c00286650d512a4e2ae84d0952304941b0497792ee0cfa237c46d08de0aea547c73306892a3609084d6941f031419c8a0f02992a2e1948a898c620a441bd4a87843e1f9a542c3a90722202a541c07f0d0e1e2c35a4a81810602041ef47198c3618fa37dc7190e191a3637d807e86ff1dc4346437986fe18141bc4a7f88da154a53ec31113dd29ee039817e8847103421146c586821b141344a7980ea08c415e44af895e168a53bc11d09a526be1b0835f023e26ba53ac25706bd29ce01b810894e303b40a643d387aa0f4c0474975861225d2537c60906c5) (ReplayFast.packedGroup 6 0x24c446e85a3082e2c7a092c12509a92c861898627154a137432c8891111a1f1c06c821f06821b1436a86dd0db624c435188dd15b6168c20b8249163f168432785c315b9246632b80d905ea2b3c48c8888963b1bfc58dc9310ca9246626e81c7110221f43e182f501b2087c48c805300aa2c5457783f316331bfc38089310dae2c5e32885fb06812c5638a87cd084e0d042d48b138e521b6a588c9b5107a2c1e10b899895df0eec1de8668923324645294acf949e0e1457449f595de019c4fa8aa7958a184a4facaa7160e2b3c190864b0c8e2bc41a4862b0c5a00dc2f2823908e2004c0fd810306c627d40c14b0790a221a41efcacf07bd2a9e5538ac70c252a9e3bd8aa7160d2c3e2e785f6954f2b4c5534b0d84361682553c8610c8e181417a8af10c260d241058037154e1c0c3618269047e2c2e1af836303522c2605b8128954f0edc17a84f5154d2b360e381bb10352a9e1f98a15159a071c553881a960f0bd432586470c5618b457f85df10760e1c4aa4aff90e2005c00680150edd2bbe033877b15de219c4298aff110d2c163a6858291cb0fcc472826895ff196443d865715fe2222581c9710b412bfe1908af10692082c062803715fe2c061b0836305b207ec12d4aff821a048c50687c50d3a25ac4b88a0b10792bbe32c806715de21a44ab8897064219645788349041600dc57f8aa9076224ac1af812303f61db257fc6570f421e944b887290b4216a42d585c1084a08fc324836309ce180c3168125824a15ac2684afd8e9a1df257dc0e70ed92bce26e80d30a4e12d2577c77b15e62bba57cc2d904b52bde1058af095eb004c005810295e70bd431383b70ca21e7432b8acd07e628540e3886310360c8455380f906912bc6190834695df0bd432b8877038e189c1db8ae7923a0fca3bdc7ef0ef62b9c3fe4aeb870a0bd45754ae795ce2b4a576c5170a4610fa575c9d915d31b5c38083b707d9255631383b712a92b9e32c87f1070a0edc17a83ed0e021b5c54389d88ef71fac3bd8ae595a61ff2571c9710eea17c23bdc7ed0fde19643f88627076e19643f882f5064219443d287370be217042e887e9068e08b41a48649046a1dec3b8406780ce11f44454ae1849616b2457c8af0c252b7e52286129343139c30a406780ce0d4423e887b0cb20cec4d047d78fae0d0256ec55f0ac624fa56dc055038a04f256cc13d026e01544e24ad780a609aa3c5c8b3049a1e2a56ac49509692b4e273861295a3005c00a800d0ed911f61e0847c959f192c32386050f06100c15983468f07191c316864b0bbe1774449824d002e1e0a23ec3190c4e11f44f74ab58f461942491c5230b1118a6123835508fb248c32840c18c96191c30c862b0c5a0dc40a78181030600c42388015020d019e03380c1118a2004567888a81830c4406088850fde2b4419d89b5107a288417486d70e02278219dc88315690306188838507660304569847d14421f5445088b110921c7c10b86ff067623a4376893101a203543144ad3870a1fa438f8a9b8e021b5c4844a2181b20cfa23ec3b31535030606083b308fa195c5678aaf14412b3e1c2831101b20cfc56986d481830ecc1c283110ff603043f280dd067e2a6e36b870104330bd41f640c187660e14188862705ea278437f87010dda1b5c1b8833f029e2a6a033c067111621940608219109d18a62f481110c512b264748ace8c5318a403d8ab087d7139c30740c187660c6440080c107d62072060cac90182039c4b58778818306041a480c115430c943bc406780ce2a8444187ef15a22ad61268ab495a3195c44481c715752b2603a80f9030d2a9e431896b00322a8e19380e706912a8656886e50f462b62510cacb11851a9e243893e88fb191c32586030c3218ac31685c10bbe11f412686a688fb0ecc240847d08fe164c17a88bb038e0fcc37f88e90bd2043455146a78766005400b82f5159e1b9c47486e50e6e1bfc3d185f707e6194c24281c70aba164c00c4285816a090c550424d8c8e192c315862d0bbe0032033c067049a1a9c14288528d4f086441c828581f2061c019834e849b0db41268285101509361d98319049a1fa4510871e849b0ecc18c821907d6201210cc3b3155e1c7a033c24d154e2b1c0b4831907662b543f487f30f561c7c37f88e91262019c32b86a680cf0ecc38f86ff12621bb44748387063205a4323864b0c32170456485e900ce02d40c982190c512b5655383b315ae195c56a4ad987662aa256bc6470c320ecc473891d0e3d2a9e56b81690fd21fbc174838706320ecc1f686ff0e0a23a44988737154e1a9e3ff86270bd2194c56481990abe02d40ab86a702292b5e309865715ae20f444482e9038e2ae61dc8ab895af0ecc56acacd0dfe2b4e4748ad187662b3e18c89ee959b1c7c4268acb838e0bd41f9406785d20e1c56483ed029e1c040c186cb00ce0a8a564c2e9070e0fb41b886ef0e011c7e174871e849b0d441264ab187820c6455885e8958f139c4434ac589ce2182561c3b315832abc50a4abf9262194255ec017002a1dc255dc3b905ea2ae61f986ff156f23b44684ab58c8e192c315862d0bbe005c00a87c49567005c00a873a956323d41aa478b8c8e192c315862d0bbe0c2e00b878a849b0934185898b89ce20ca185c24d0616239e273884a86170934185866589ce21d2185c24d1316))) (q (ReplayFast.packedGroup 6 0xed2515ca2b110d25361ce83a10746214c41e880b169a08d411687c5169e25325d0c32115e20d241168b4e973f0c841a48af1045a2e1a5cec5b50bb62e6e46e87970c792c3631e89370bdd1ab62e6821f0c7a1ccc19e45b58bb62c3205ac371016a0dbc1b885b502ae1ab421f4b99926617d25cbc84b145a21325cac80515461bf25c9c80901f21dba5c5c4dd0a4a2e2c31d494589ba12240e289449723149431d87950eae2e4257dc32115e20d2401b822d15f52e465788b8f841616825c6c5f104c216aa51ec4dd147923f629288fc97171e5439784b897130c1c48643b585ea17c20ccc18d0332160a0c5c3b503160fba5c3c0f901ce1d925c2c621072e24520c5c18b06e10efe18c83be97071c445aa865097030b8c1dd83ec96ff1c7438a8426969b0d1c1a78327064a2d325bec97116f7106411085a296f30e2c1c8885496ef0f043284b7585e6070c1fa419383260dc25b9c81b01ce03e400c4b718a5a2dbe2e9863a96db0c9c3b74b6b8816101c25949fb80a627ea47ac35511ea0d5a5b4c053044209ba2cec26f03e609b2060cb2d0182173c38844b78b9e170c2ce843f0cda125406484b696cf22fc00b800d002a1de25b2c55d0ca52d8e0e383ee96c312142c7430b91660c2a55ec62d0c561fe40068abc96bf18ac31689b496bb01540dc813c8f071e0c41f4b5b821a0d825acc31314412d5e17582f5107d2d561e483c70d112d4e3e6871c96a3083c2d04b4f81ce2d3607c87c4969708745a4c66715dd2af63fc862b0c5a2af25a3c389131707041f7473f931612d422d873e968b039c07c87709687145c2c14b3f8086010409d44138822104c3054b3385ca0b24134859d0be12cbe23b847b0b0d116e25a845b096d1cfe335873f0a692c8e1d886509587102c20384b695331a8c09e49d783660ed41f7498b892613fc25a47f581b2293a345c4930a2e157c3454597892a164e4eb81168b23063c0c8865288cb11ec32743b388161e020fbc6270ac62c8a0d3c62707861942060cb2d0b4e105c388406780ce2094418883703ee03044118ac30fce069c32586470c5618b41ef85df103e0e1c1d941a7838e06ec41a88030c96191c315862d07be119423885970b26060c27281a70ad90f7e4178b328183209441881f710462b0c41383df0c4e0f044188ac306321f9c41080d90182200c1c7833f0fea1b5436e810d126219dc41986530aba262c269859109222bcc41a40c18fce20c441080d9105e192c323862b0c5a03041c6881f049a177c59740c1867e2a640604ac38fce196432b8827106a071c330882115862cfa5a0c5e90dc2283259fc80307660e1c59bc81f12d62cdc1938739167b03e459dc235069d2cde1a38349046a2cda1d9c3b307de2a9637f893115d1198606c82a3870a19820fbc825154a208441882a3064219640fb46bd86420e1c1c48af10692207c401803701ce25ac39c41f7904a189c4138351105220b457487a10f4a25c439485a90b56109c11f87170e2a0d7c1b186bd03520f6c160825303ee07cc36785a1165a124c59cc5cf0e392cde0738738954b20c455287e696670034597c017002a1ce2552ca19154a209a574c3b715512a9606c8b2f0c262a945744b2f870a195c597883495d320d4272883294331964151c98b0c25019e03382a314312b7e5228614954b03645524a1990f2222c57488c514322b7a57ecafd0be92866190880116660b7c17582f5109e226c32d8af106920ff4465820b046a08b41d8877901ce207455487a10f4e25c43a68a1896672ccc44d8955166b0c841c3838915e20d24427881d166308d41168b3096672bdc464865b1196189c45e88ad0fc22ccc11f85ab0ec223b439489710ee61e9459685a10bea2aa432785cf09120f0c56e4b3386420d7c1b183b102462aa457883490f4200dc4b887790b4208b42e8884e9663039c3bc4ae9911623144328ae910022cc445788ca95d32004462886501b2222c5998ae911352cce44588651002231432d88cb1663137418980d9117a22b43f0821f06821b7436d867711ba2ca42d18b2d082e106458a871c965f071c3304b2d8b861682595c10d026d2ca6249851709692c9e2fa857b0ca92c962e185f096470f143294ae9870a0bd45748a4e96430224040830c937b24cc2f842a3854626f258fc96106792c461db871e861700341854ad1876e28524dec8850ff626f44faca390c251bee37d841a937b196432b88951186071c1db82f5155e0fca151c067054627d248cc5a30eba1d6c36f8677068217f44ff477b836a04da19dc40308020f5451442a38ef60a8c48c833b137a0bac473c8e70c2526f63bd80d912320a8c19d821f137a1b6c39b8ad09447282c41d49bd868a0d044de83130c96191c43d883d0c5618b41d285e50802202c23883d5030e288c0c14ad18c962b3e2e085f0956704341b349b591262b4219dc91901b21e0c323833b0c320c4c10f834108021b541d88abe8cc3293c36b8701076e0fba22fc00d15650a8e48c80d905ea2c440e38acf0f86087c19d89b5107a279c2e886db0dae19d436688dd0e6e1c04151859f0bee0fb422f86608273010c0208138959f0bd406c8ace96232c7c19d8b10963f293c1c289a2954b0edc5278385038e25841f749198cb2036448c8aa50f8e2234448887b0c4e0c4c59082e505ee087c1a086d50db6) (q (ReplayFast.packedGroup 6 0x236436f86eb18120fb2606c0f109952e3647c86c0910b221c41287c310ce1f1444585cd04962e342d5876112e2168410f888510a5221e5f58886981726cc32844618c7e18f423085190e3930261aa82610679301e17981c907e930161de8bfe98070d1419e8c0181aa1f325ffc6890cd2198c3e680c7067d2ff62e68bda97ab07740e783d317a90bb6176813c94bb1e5452e472181b21c843cd87950dbe1cbc4bb472181b2271c31f8a210bf21c825fdc5c70e392fe63ab879503dd2fde10f8268979f0a2c2db4a9f8b62263a4d0c345153e0cfa3c8c7910c7d22062e381ee8f87221c4d087c51116186c1a887c311022fac41285cd179e1d4c3ab89310eee1a325f5c4e7130d26865f589a08b5f24b42d74bf589a60d8c16c81ad07b52fae3e2888b0b6220942e68bea945715bc32e48858a2a1f144458a2b111214942958887110a202c24c84e101fa1312515c65b14552fce295871897d70bd44a68b4c97cb0e841f64bd594520ffa4a0c9410f592f4626a84d1035602dc0934bcb97aa2d8a5e3c6a71783188c3284ba789ae135452d8609035a2a425ccc22f068d1a06273842880db01fc340806c96730fcc5da85f295e70eec1738b990ca92b1e3118ba68f8b2b1c3e2487d87760b9c1f947c597822f2c43d88890f8621f4440861517d6219c57985b1104a0bd43e2855f126a12243af85f5084e2f4438a8afd8b862ce249ac2f507760ef4577894f0e2a23b421387730ebe2c9435347c5979621ec5e086150b62209417a8af307760ef45f588670f8a22243e1887d11022bf45e38be50d4e188c2e1893497db0c3c1af4bc7978222245e5887b15fa0bd41dd83bd0f8621f444085f5178e1dd432789710c4618945f68bce95fb12240e482f915fa161a5e3c7a70f4a1d3439b858707ce17d2579c61515e62f1a5f8c49909852e8632886550c462b72579cbcb10f62fac4338bc111122e845794ba78c4a24fa579c8890caa158c17a87c311022bcc2fa87730efe23b446c894f03920fca579c2f5091215ec579894e97430bd43d487a10f4a236436389710e521cdc1f981c1101617d42f884850ba220f45d0885317c6087c52985a300a22e9a5f7c0ef06912fb62e7893e97d72f2c43d83b90c2a16c44128be9849616ac3b487630dd61e8c4f78be78bf6194255dc05105be09d23e2cbc1179621ec44484db0c2a1f1443385b1104a0bd41258abb0b56160447687730be92f7607a84c7005e05223e2cbc1179621ec26d8615110e1f145ee888897c314ec2624bdd97ce2f842ae86550b621ea43d2882511b21cdc17a8bdc97cf10945f185b10ed2209446c82f507e616043af47c591120ee443383bb077a1f0c43e88810f8a1dcc5f3842517c616c43b188250f460bd43af8b250aee1a9c312864e97cf1f0c43e888117c215742d8882505ea17d459284890d4e2f964a786250ec61e8c32747c591120ec41dc886707760ef43e1887d110223b44988be317c2157432786230c4a1a9c3e282f5178d2f8e21285a897c3136c26b891b0242221426e87ee8f8b136c444875f0b56109411f835f06ca1824196832b0242049426887c50fde142426e888517bf107c26149dd883e2772353c4890d4d2f761f985810be92f6e10f85a08ebf1d7c2fa4bd987e623ac3d64bd7838203741fa8bd592c20cfa482c31112092f4e316853b0c8d2f463ba8971179f1684105821f15e2214a5e6c1c707e52f2e5e18886979317bc3afc75f0b512f1e2d8882482171d5c3bb85ee820b0414004810a978b0774184840297871964569491981b224625e0c65714552efe1258359063a16aa5dec1bd026d2eee57c892a9773219c3108878976f0e741c58852929b0e2c4a64109829605240eb8108976b1cdc3824b5987de25845ac4b35966a0e144324bb390f60e5c5bc8395101a2bee57d883e9237138448d4bb1892a16b43318713084d2aae06a899907ea007c5554bab85aa2eaa4d6c0d5135a04f434e86d711aa0d0401489fe975f089c1a049ad803e00844d64a95865e2a525d6c33102ba0df25d5c203052d2e9618883b906ad098e1318ba4957308bc4af48af845e2bc2131c26301a622bc32d889b03760bd455c8865043e0e6c4cc4ab983760bd455c8879094e05a4096832116ba23240918af106922ea601b8102974f105421a4af395e60fca5aec32112560d8c1d8823f07e616ac579c7290e0926c619489b0935b26b41a048af915e098a537c8ed0b55291611f8a089233087c48c494f8b5616a4124890a84c72e944658a45129e21e40de84dd0a4e034c5ae8af30e5e1d242c1855d0e6a19e409b810d0b1204f439888dd0e5623b43f1848500a2098c20a8435084a10a42d684d3047e29ba131c5a304c616aa5aec4dd117a22b43f08491092612544648b050ece1d6c5ae85a30b3e088410785cf0b861b625aec4190b52109c3898663041e0302582c6a30e9a04dc5358582929f034c46581bd0a4e291426e88bd0fc216c441b824b16ba2bcc24885fd1192253c12584d509a610942ae85ad160a1d9a5aec24b0e561cd44768679119e16b409b8b5d0226242e4858426974b16c441b431d8e521b9a067c053019e04f218dc31b063a198a387c41b0e1e19f25d1c64f126617ba5c6c61b169f173431d878f0f2a1e5c47687570e6e2e342d04b4d83de24dc2f843b58b9a087c4f386db0e6e) (ReplayFast.packedGroup 6 0x34261478011001626ec197807700e6005c4c085990f7218c40d2898307ba310416d82b50b7d341e464886119f6225a682c011001626ec317854f0c92340e2ef85dd002d3406116890e99ff004400589bb065e33d400b85990c62182a67ec821104e20dc67dc39d17f133de1688cf6998f0c4466389ee99f30a3c197801118820adc67bc16107b933d620e854d098533ce06881bb133133c64b0890499df1914236864699db0f041aa455b888e156a4e3c6d711f2271c19f4ceb86460d22674c53b0a962bfa673c0db0f9926ee0af86330f9e26ea672c0d90969338e0648ad499c30bdc1728adc99bf1894669c55f0c9d329627884c698ef19643234a23879e0de2332c169154619941a48c771046337407c8cd310761744175820b15c6288a5dcc49109692e761ca8621173919960b48aa319ba2db4119823510760c8c43386650cb221e45dc839519491996332861299bb0d3c1a383251725179e2f385a899b7088c3e64cd982be060a5b6c32516d930f646a88f91879335e46a8a308f7318c43dc4cd58a9a14f457f4cd381ce08b43b74cd1851a0ada667c6330d53057c1be45bb8b761aa253bc4a114ed1a5e1bf8697022d32964118b9d1075300e1ce8c028bb3186c44081ef0c7e176428c893e98030e7436b88f9068a0cf46008ca48c6b104c227844d0c692cd659a8954950708741068666839b2a0c0e64ccd845a08d43bc4ccb939e27ba664c13b0dc20d6a13cc0a704f1331e375875c9627092c51b8b130b5932de0af81849863057c3e94bc788ee2f1a60dc05518351cfe561873e9763102c5d84035884200d22f3c409196d165e20585968bc7178c22385e68d1b11943464b8388ca2e0a1f3c47707cd306e2448c1a8e7f11ec39f4bd7965e30c2421c39b17ad00d601a88428d4f11dc35341ab808a06aa56ec47b15b932de23d8cb68837101c20d45978086165a662c25f00cd22ae3d988aa90570cbc4154979993625e25d9c94d17651a2e312868a966b0e2c59a4b8781fa2e1a5a2c0ef168904660728118988718c46214681809e1a023c3c46b0f0d10a602784289987080c12d4cc185ea09a23ebc31101b21f5c1ac4cbf8f021d4a65ec291070127ce2ee8644825727cc09b408181020184095814a87cf17b41f3472189ba14941ce872099771c0c1f9450d835a14342b549e393c6192265cc3cd06520d7a528ca510be1242e505810b0ea61d5c24488ed0eee16a465a890a996f157c5bf4cb58ba20b842f8478b8f162122085c5d10216282a659c3d31522023a658c32904ae0f5c1af4caf86be32b630484d0941708945054cab87fe10041808c26995326cc55444d98942048c26c4ca782ba0612652c88108c1328e27087fc99430d8c0d4835e993f23bc2d44c9d8c821e543ab859e948f1274523822b0466104264dc04b009a0d8a64cc3971019325e2e68b9b9736318a4fec32b13f932565f5886098a7286c46447cb87220e5441c430997d61d3a14bcbeb118102fe05f8c52847b0ca41e6836106be095c12a8c6d06060c2404787cb034608f414b4c938b9a303c2f883b10ee60d7c648c8ed191f08fc2d549378b9a14942f889370c7532361dd86508be717042f94c0f8c36303a645c95f129932265518c87003225be192896e990f03e463c4c8597d6225a641cbeb119132065f5887498ff17345a6497392e6168263ecb9f10912056317881498f720245518c77064a1dbc5c98c7984660d3a63bc80915460d1c1a4822b172531d629587e4884711a42114c73912a0bbc4244c718b9a318c3ad87570cee1e5461e4bf98b9a2fe46314c6f89ce22da636cc2707f90b761fe82dd184d31ae3d088f90c7531a644a86591189319e26284c301d61032632c5bd05ae0a5a631c5cd0b4131865aa868918bf158c3294c5d8b9a186c62c863a98b72fac45b4c5994de1e3a62bc7fd118213744634c5589b6261a2dbc5b100ca09fa1f3c5b70d4d0b0e0e483e706de07d416188e098a7068c0944c518ae215f45d14c4f8f2e1cdc3c789310bde15dc3274c4d828e00ac0a54c4b8656103a5acc38516b1312600480130475311e06e80d10ff531161d4839b1135285e1968a16902b0c8c1be445f902a117a5b2c39d0431144e24885f916ca144a621c62f0c662d9a620c2d705b2082261fc4a30172144a61eca3b0c7530ee10f8317018e0d0261cc51b0abe160a24bc71d092e188c3c04c3786120c041e9808f186b047c1b24bfb8242138c49c453394822652290c3a9068a0cf406580db0bf60c544e386670c7a14842998bfa8e1b130c20a85a28837197c386841a9867047c0a5499d898a130c0628415133930c616385890b0602740cd8668985f0b142d54c2d842a089c3e686631857032c19f4c29842a199a2d3c21f0b4d309e0ee81cf011d309604a80970bed161e04b80930b0d308e01089108c3b07cc19e45cb8c3a172c31e4c21838e0fd260fc5cd03dd307629284dd0e41306e0e282f7027617dc39b86a08357091c12188e0824f06ac0934a5d8b9a2ff43ab8a5c983323a447683590b5a305e086842509a9254632989510b05305624c84e1123624e45e881ab098a14242b54c1381fa24f2608c7a112e2167a4dec0c901ae198a443c51d127d221618d83588f8b26f432847c38f86219c3e2888b110e2094442887b0c360ee417a8c0f8ca217344de4c098622)))) (q (q (ReplayFast.packedGroup 6 0x27ac54d83ec93c30e642eb82da9377186c3b98775126223e432784ff0c7d26de5da85f4931f0bd41f687050e6e1c0c361870112e21b5c37f8931113a1f4423a821f14a62c9419e8345139e0c5418b801d0b42157c336898b8b9e10fa485c449089611041d18c8b08be2a8c2a448f38736262a415c32317dd1ee604981b70e37015c33f86688c030724347435b84960d6a2f5c31919d916fe07e89be8a9308b411a871a89b32bc45d489be8907087c1354471873a07ba211c31107720d52186c4d9116d0b6e174821705410a564f088fb03dd09e62f883e70bdd097628a854f19ca22ca0bbc32f190618bc13c825d0882112c44986590c8a191c2f2828f06060e040bb840284bb25bc008842310aa223444887c7015220fc317843d11320cbc14a825504ba27f404883b1141611bc085875305c20c3214ac011084618bc21e889912de215444688910f8e02a441f8869052a120c22a8a0b08de1d4c17882e11262242c1e48ba0852b223444887c70c5e0cbc2cc82950f720dec0ad83b105b60f742df82c11882170410585a108de1d4c08582f1061b24c418644238cb2108a13cc2791905111629f8c3084f3316c13c443d8cae152432342db85b617aa13cc27909060cbc31785990c16114430042798c5e25bc197844519de154432b864908e211a423386010c160814100820706f60e040ad8279098618344c7427987c2004400580130b6210f4083818703da25ec13c460180262a7c5f584a4890702a431780170a7e1794324446f8ba22b8c5054423978a2604655430d890e2e8217fca0b0eae1ddc16ec5d105de17c2167c311067909766508cb1011d02be1d08be511f62652054c0af05ba02a209fc197026d02a6159846f11e60a3c0058d09015e0bfc4db882b08de12ec223848304ba0b3c1d88a950c020cbc009820b057a0c34211846d08ce02a40558187020e2724090813f097d23ce16f85cd05a511be1478d09015e0b3c1d8832f056e07ec1af42cf9a120a3c16782b285bb08b457842cf99fe082c693425d879a0b3a057c82b088e12ec008800b051e3424009825d02c20aec15b846f08ce08b424182cf13020774057818700c6041a167c28f1a1200440b082b703f60b7212ec82b056600441478d0904ba0b3c479897b137608a44db82bd02b628224ddc2cf1a120acc12e8d2892c3258446d48f394ce34a2167c25d056618dc1478d0906f2056c4db882710460ee46928d2b056d097612f8011051e342419788f3045a0adc590825d04121804663425d859e0972479c2b300220a3c68488f31a5e0bd410f88510772303a479c28f1a120acc50982bb0b8223cc17a8cf7137523ce479886894270acc16f89bb0b9a163a4ddc8510b9a284a415cd09051e004400589bb002e1ee40ad89b710560ec41598d2319f2209c0b08d19056d33e61478011001626ec00b85991a5a08b44158d09056e0b7c3dc815b056633e41978c929a5b342414780111a4634b4697c20b056e058410f88549a5b004400589bb10560ec467f82b29a47004400589bb002e342414787b902b626dc41582b31a460f84694c6371a5234ae105822d19f934a61d8828f1a4f0adc692c2df181d348e1598011001626ec41583b11a3f0bd46074d19841633fa186c2b704120b3c1864b658c3624745b2466b965a19aa682c0d90a4a137431d879b0f2a1b7c3978a3099ef0a3c1ce8d1907622a5430c863d0f2a1d5c6824cc799ee0dea159c4bb0022002c4dd828f1a1202b468188c50566299c15b883703f608b44328d1f197221e42e08d2303b20ff41d88cc717b5348e43c880101b228dc690c6db11ba2f6a68fc011001626ec0568d03051e342415982b7045a219453388370b82226c17a858e941f184c4a5c4eb11910ace005801113760a3c68480ad1a06170419782b3129620dc4db815b06f20e044bd8c43141311b40c1494b85be163c432832f068d163e10f82d395c61682056c011051e342419782bd0576082c0fd822d04520b7c0b08d1f10ca20dc44d82d3129621e450480ac88e723b449885a90c9e109454940ad8022002c4dd828f1a120af4100858f04160aec16f822d045220dc0b0889b0976231405686bf0daa1bfc39587530ee6168c2fa841508e5163e00b8c430b7d11ce242886507e606bc1f684730a2a151c4658d0b0b0213ec5078a30815b342414782bd04160aec16f8011001626ec1168865045220dc0b0889b065e252c43c88ad0fc2080447689310b56194432a82490c32188c2ae837b130616fc4bd8091015a005c22a8add1192232c27285470b1d252e1dc894a85a70b4c2f54d1f8c5e192414780111a120aec31782bd065e0dec1688201001626ec2a880170bd616fa68ecb6b019a198a32fc65f0cf5346e3818777164e0fca4a5c9ed129629f268cc39d0432345e58187009a1b0e744344d098022002c4dd80771a1220aa4dbc01114ce0c144db4d0585760adc2e08b8e99ff186c32887a1197f25c463144bb89e20cbc6808d051a1a33fc301828f06f612ec10584911a0e0f3465f4d158a86163a65fc20b1192186c43a886118c60c4465f44bf885210d225dc4f119fe181c197828f0c060dec6848381034a343400882b7188225ec04780a9015a10a421a84bf0976061a689c2f51041344617a88349a1f0e744304d0d8932138467f4d0b87e6071c1f689a90fd5) (q (ReplayFast.packedGroup 6 0xe1418988d90dbe1bcc0c983ee9687157c5a14a118c12312c508492d925a19526abcc43134935061cc8d4083d7067c0f583da9aab08ac11980189aa703b46a946b98cc61ae41294d5381c200626a8c22b04661db26a7c22b04661d9257cc32910ba2be41b0479d8f3a211a4bbc6d711aa25da695c2e91a553536194837b06be352e16a8cc29a8b13cc67cc4eb1181298e531808e87cb0f942c142038406351216dc39905b501260248cf894f7003c0ae8a7b011d080e1b3820306f5352629f81809a8f0e6417483ec9a8b0d9c1bd82d504b5350e11a80189a830ba41fa4d3f8642326c31789bf1a7b038c07984129a7723243a783a1046a212a69cc0ed0ed534de1798aee9a6b06c40df86689a672a0c12ec25d067934c603a87649a4f03c4693419393b2293c1f6821d0325269e4d38865074220e2620c821073a20da161c2c307d92d260db858281433104410405b87b218bc047805b01422d242094d2f8c5e1912696c0e101da1de2695c3ed0dfe1c0449886d7139e2422694c0e101da1d3a693c0e101da1d925a4c15d02fd02ce059831501be2d22583c2e9160d349630d839d0a4a18fc3cd86df0f1e24c419e834501660c5406f86630cce1a24577856314c9064e06682c2816b064c05a4d23865a12840918a090185346607e86989a1b03ac07f84129a1305740614cff801a005c67f49cb88a6272a681c1e303a6023a67fc0150ee1183e275860e883f107c2634c0d8a9e30320f5c08303d533de0318cf6858706dc1614cf980c6023a67bc1d7029933d60e082a299db03843b649a993521fc2673c89707360e641c2881910961f0c078854f14c618bc1948b799936260a441c33311062de41ce887a9107339c44d480b91060e6c1c2880a99cf0e144454cc7801e001c00887e30e421db2659c895073a2312655c53f0aa22bfa441c87b071e203211ec23d009a32e2438c37305020ada0cec4a710e2220a051c181030a067405181ec89bf126426f8cf498970cb46254c6f871e2072636c00d002a005c3a74c5b802a003400b8018884315342104c41870a2092466c525119930de025804f09a90d96025804d06c92a36546833a984f0bbc6104bed8a9626d25f2c225043e207a5eac5150b09049e19880188153049c268408b811602a24bac08b12e92f160458d02815b022c05642b381160aca25dc08b09752e9e0458c6c96ff022c61b423d811608f25b3c08b19652a360458bd494b7022c5d34a518116309a19dc08b06750036045800c802b022c00a424d81160932408c08b102128a60458a2882c3022c0b040178116005a42cc08b10b10f4e04583d292f7022c4bd49af811626ba4bcc08b12f129160458a5a83ab022c0ea49a5811626924c1c08b130526060458980811f022c04741d181160742520c8df067928f668688789413143c26949e5934e226c1d3883e884303ec21084ca88bf311440e839d101910f63238cef0c8a10f429b845f0bba20124e5c08b151620440068412936f036450649a399721f0a4c7c39905de268c51048cd939628f205dc0bb065e1dba45fc3910d5922ee1fc8360916f139c27a88c69167291410c489d8c621144287856b035a0df41bc8329052220ea449c62f0c91220e462881d0a9a14f45b348718a9e14ec2a5845e908f0edc423485d86520d8a423c38507dd20be4db83f28ff325c450547d18cb219122e4c6570c25161e2e78adc8a431aec57744818c4618945bf85a888ff0e64466444b83920be41fa444984662b8a045c8b717d6022c417444183e623821dac075030909766738344824b03bc4df408b81162174092887106222efc23f8481021a22dc63784d6824b022c42e8a0908fe120445b891b089622cc3fc81251176195c32d88bf11260e741da41258116217445b844b0ff211fc240891b1166282409288930cb222fc30d825d043e341212eca09024a224c32c85cd117d049645b844b0ff211fc240891b116613742b78a090116217406c844108920f8417a81c70cba19843e184e70c5e135c092810d0922283434e86a111aa1cdc12e8a5088eb161c49f444b88fe12042758a8c8883022c42e84410892112c22f85c9117e22743e88475043e173446f8a410a41172622084490896117c045885d1412195c32c88bb1126070417a839b07ea1c0438186d70d86087c4828bf7131e0cf4438823f07622fb22a4c95315510c3617a89548117220c44982f5061a211c04588bf0742310414a8870811b186c5f2408b861a211c441889305ea097c2e8808b0b9221c2045c44b08821794046808b06422bc41a48037047207f40fd835f07b618bc1c089e50c910c3623f8481061a28242a488bf0cae22ec441889305ea21c41dc824b0b561d8c485c7a31a35152644188930a9221c417a890b052b173414a454988fe1204186caf1061a1522441cbc5110621c45048659117e310630d8af117cb082c64b4bc5910621c45048659117e097c57889bf006e2f14423839504721f0c0fd8cb8978b220c43889bf15e2282432c88bf0c36196c45d854901d617345c888b297530c8c51248839412196445f824b1106211c17585d50be229bc3b948838496282432d88bb0cb222fc224844b0882220c1a383490a9203ac0738c5d1166149c22f4883864611f44414ae381e60d3a4e5c9cb0c75284e077834e941331bc30949fd8732) (ReplayFast.packedGroup 6 0xee453e86e512150c3639488d0832718bc070833102ba2eb41c08291051a0f740bf818100ee14fc00a411d8662057465e80148167016c439880909f602cc02d8a5510ea0c34428855d14ee157c437886b0f7e04741d882c105ea0f6c41d808b0ede03b43848cad084a24d4244875e823b2c4443a8a7710de21ac08e883b01161dbc10f801b03261d743b480c10e260b5e21385a883270bd443787bf025a1b1c16b824917ed047617a89fc816713ec02d80b314aa21d4186885103260ec4160811d05ea0f6c41d808b0ede006c0768709061e12a43b48d090a1e227465583b48953087c437886b0f7e1b7c3638bf70682033425484b10b1e09142d185c30b9e19b43a9843f0c4a1e02384c62f0f820dec1be8291051a056c6558a6287b70bd42e8858e861b03bc1a7834906462db43e18235061a0e1c41d419390ea21bc43587bf025a0f6c0c9883b0f86022c08e876f003616062c087a90ca9160617a88d905ae0fcc2c08af288eb25c436b89cf19960d0216bc2f511b21b1c1f987b914a502ce27d805b05ae0b043c882c1144e0b0431782f507760ef4437886b0f7e087c05985150a46145c32485c10be21dfc3ba877d0d8e25c43a68a53165a11d2059c21f058218bc17a83b1175a0eec1de886f10d61efc38487450ea21d1c3a586df0d8e02cc46a89710e6e28c4529883b165a03142578051011612cc3b7841500ea00f45328379029e1a2c35385f49a132f8c6564a658c5e0a441568cab0c911c2610f82c110de21ac3df8d09107602cc3ae8a0a85af0b5c43c852514ca1e8447c8719147a0e2c428882b0f850b5e16b885101de0d3c1a4832316da1f0c11a86270e1220ea16bc7c110de21ac3df83db032620ec3e1808b0c5e347468485150c92177c2ee8aff02be0ed43b787cf01c22eb41c0818105ae0f72684c62f0116160c68481af0ede0384198815d070206041488caa9a3b2c6c3a24d0981da160c0d7805f02991e4651388790a4a186c1dd83bd10de21ac3df8a3d0c7e1e443ca81c90e5e2bbc3448d25041a087454187cd1a3a245e24a89168327189c32981930f5133b603a891292c30e6c06e896107dd179e31185e68e3f33ac3e1443992d200ec21c47098e121c7a665c4b10b45143628786090a190ed607683b4823b038408e4cc3864618bc69e834897eb08b43b64b1f864618bc1a4834706f6038c07981fd0ed92a6e0628cea92030e8c4804a69877221d2300c1b70c012406480871894b70ba40574a4b99d62532513c82b10a102ce1cc88d90dbe350419e8345039202ca4a9c0ed19d90476198811d037d21761cc8a9b1a8d0f760cf83dc8e47057c6a4442f864624a21edc3991a550d96474893119950b061dc83b710cd06fe2508d0882f30a3466141498582023a02dc4fb130e016a092c979028d04260bc8380810f03c4525404d80960134042808706ca21741ed405b885a052444c883509f6016c09284a5103604244448389076e189c17a87dd11722ba43e287a90f4a2364394873707e217d40df81b108b2122c39185ab049201fa02dc149106a226427d82f510c6016c186821f111218bc58f41eb8bf6290202dc39b10360e141cc8889109a016c0458d52829313ec309865d09f6052409284a5021210bc0f58896894b0c84513442f89f6052409281090f8612940f5c6150242296c495842f03d6052a252c833076e206457482f503820e244a94109864234fc317810900262bc410081fd094905260a4842d89f629520a4c14909f629a4216889694d3052442a8bf510f6189c18984fb112e048452d84250b521d843b186cf0f461244534864e97eb052427d8109112d05260a488f70cba052427d842d17ea20ca5eac5c10bda2f544494bf5829213ec216886117ea2c4658887c299cf0fbc37f870112621b5c4e7833c97eb18bc673821f05ea2c7e6a683b113d62c7c10c450981e21422216c121093210b45ee80e51ab22fd20a4c4fb02922952646c2f51925052627d81491066042452d87c3084a2ba44cbc9970f49052627d8148932f1ca42d44149829235744cb88610652326c3178819118222d43ec88a501ba149c6468d4c9abb1f0c4308b11870a0c324cbc8610c5e35341d88b11018a03b4070899717da212a588c329193618bc4e18d4d07ae023c0eb805b029a2c4442580510e060ba410b86c304dd052630a81210212052452d87c3018a10bc31383b7029606bc1518d1315cd296e0908a5a97db0ca4317808b1936104a02dc3290c5e022c4e187551936353404781d700b60532588c84b16221f0c3178d4d0762351c43045118a762fb2104c2810411129630583810a22129269bc39b17e61e6c69ac8d90dbe30aa4cbc399042e265c6a34193876e064a699c09113051436286837c98570e6c69a8d33062e30aa69acb811a6a0fbc69b83f497eb048424c8a1117ea0d826adcb111095356631783290242126442e8c9b082608144944259874624045f941098652048464d8af910ba0d84009800b04b207ec1ec808f00920d1c08441498242296c49c814900be312a49cc1210292051c0538978920721ec40589028a13153c4518648885b048449c8499028b134c26284c70a1210b42b581a10289080e1948202991b0e6c0e083b107b20f5c1f7808f0dfe1c0404889310d5e1b5c0b8833f068a008c2fd89cf0f9a32342b186688327))) (q (ReplayFast.packedGroup 6 0x105c22b87fb038e1622058c0270f5a02c4220456b84963302287c8d90dd60fcc3cf81b7039206aa220c3ed07de1e7c04c82c508810206040801104bb2fac46341b183620972286c8ed0b51142624d8be0891f1774148891305720c1403c408181020044279898684bb1a243348c2d04b9118e29287190772112630d8c0a88771d5c2d240818102142446042c391b21b7c37982c281030204284889687e32fac40c4081802202044b1896f0892103c27d80650b6225a2040c3f10772004404081c112c23252040c4fb0a122064008842900b601942d88a3f0876118c040848e8a132fac00844d18c5e135428684d689670fcc25985888977158c5a442c38c4e0e1442382c313b112ce1628bc6885b033448b442192de258c3b28d4f15c5075e23d86548103075c67b80e101010fc602d8c8100210ed617e8cd0870707041cf83ee852b0bd414a425987322422008c0111132016c12c436590360aae5b98aa31a860d3a12cc83502330f7443b40e582fe060403b82ab0a16154a059c5cd0c761d642d34011802210b2043c499112d004604388970022021c413805b10d213ec24c836510aa02cc1d883c110f618bc08c80c501ca03d43b6832f0952081c1c18b130a1e109448d41198932292429d854b136a09644ee876d023215ac53b40b3810e02ca12cc5990951051667582c0810f13ec0438a54817712ec304860309361274208837b08420a44006408780b6021c411801109f620cc4dc83651006051441040878176004402d808704b21f0c1608875076a218407b899b069e249c1edc2350e9d0ed618c89ef11d21bfc6ad425990c203dc67540878176004427d805b076a021c3e183850c4e0ee412c4087810e0ee440c839b19e223ca0c9c37b0f720e02043c3110772021c42e884a810f3034317854f0c9211a4043849b0326177422943b58176016c43a4193810e142425d8193093610442ef85dd001902ee00884fb01760d9624c8c3701ee131c1a78927069200ec192840c8177004427d89b90932016c05d885107720ed437f88e906ca29ac1ad43b5900e070468983f28177016c27d8011076a02ea12ccc0907b505161dc849903820e6c1f786ff0e0223a436b8ba511b60434062814509a902ee4dc8809073621bc43587bf093234d43ae82590582087c31785a3133a105467484c701ca03d405d89490edd09664dc8809038221ac4dc880907361efc4378d350f521d7424c82590aba29dc4ee876f07e212a4257caa90f8512a6197892887e31664674821f0e19096610f8ce68397070412c4115909e0e2c41e401189f6004452a407f81e62fd2008c011112a04541d8805b10d20f0443d8b1f10aa0c44413807f0c9a087c46887690ec21ca42ff86df12e212bc51b407f8022225408a83b100b621a41e0887b163e215441383c707921f1c4468891049629bc36a87450ee60fc42f785f505ee01fc35a8a3703962f521f8c489090e19a456387150c9e109c2d74115802202ce02d882701432fa4434401189f6016c059882310620ee405081c112c2208452a8169077204542ae883314ee00443e183190c4e2aa43d087a50d9e1ca424885a9084a1342008c3230692210c07980110e710456418852703820ee432a87a90f421e9c46c89710e9a16140e08b4707e61f0c2f68323171e0d1a050c4fb14aa02cc401805b10460ee427d80a10aba20cc53b8115104203bc41584a9069e0d243e181af064a1ce411a881f070f0e1c2e882ef07e2108e5da85f0822b208c418812d121615d42bc83b9022a1b8c37386e511aa1ca43d186510bf212cc20b85e6822b15d42bc81c90ac61ecc4168ba50846094430081150e2e24d4395490b904615744198a770ac6157c1dc87b3105a242c37388e90e521bfc1f9887d05f219a438a82d6921720cc5d28423021a094426b84d3084a127c4cb83b90f6620a43288ae90c461f0c353890b05f220ba485c3b90f6620a4416866917421c5422a83df12161bfc49ac8ed05ad242e23f83f3103e0b7c04582910bba1ce403a82ba8efb2b1c32840a18166200c02d8823077213ec050882101de20ac1a78aa306921f0c19286270e72194c11a802d0f52207c0a688d9070e0bbc0d783f0814302cc40180b300b6208c1dc87b3105a19543d487a10f4e1e9446c86eb12e21d34394842304a20284300871705ad04563d9882d0cd21a5408a8159819a2b52050c47f103e0ccc1f783f301422f5404581930e7203b403a85a10b3e082c20a805f007902ce1ee80b309f6016c439877d0aba157c2b1887514ee29543e081c102d2056442882f510861f0c1c482c10a91210e317832319860d1c10081fd0c160dec1c0849f0f7306940b242a385ea158c1f9882f0dfe1224476894e82b3149c43587bf03820e6c06e82a305ea210c4cc83f5062a0c5c10e8701000a1abc355815902dd1df602d84fb14aa1df442887b907620b04317832306920dec1a380e301e622760fe876e8f731f040e082f50caa1ea446c83f107120e7c3e1883b12d6330a3c8c2f5163a0fca3bec52710de21ac3df81c10736037469a87510f52161417a84891086266418a83171696273a3afc0f316751c261918349068e038c079822d0e7512a60778bef069e05341928cad005a103a059c0b307bb0f74186c30d0dcd0f761dc89ef11a217ec3b18ab487b71ea432843b585ea) (q (ReplayFast.packedGroup 6 0x2fac3d9465f89ba03640eb81c70cc21f0c19483510566022c3178b1704160cd4287865f009a260c0398305121a244c2e0859b0c161244672845b0b2d197e26e80d91652075c31781b7038e15e428a8523112617042ee858107be158c2cec15f0cbe1802287c4dd01b20bd410e820d179a1c0c38287070d3e1cdc3a68a0d01be1454567889285670e644228841038e19843e184dd01b20acc2ce883b0622250428786d70d520d043d488d90cf21bac349c87d07e604f41aa80950d25143e0e384dd0e021a7441e850e8d53036426e81c71282044c42287b71082235433e85150a46224c2e085810d0f0be42448b388b0316043be467d89ba15e22cec81f0f6e21040e386610f8618bc26e80d906a20ca44e1804d1962023c048850f11aa0b0c105859d0f521e9446c86790e5216be64786b48b3b21143db8841038e13742bc85150a46224c2e085979742160632a82e70ae62ce22bcc8430969143e42287b710821c043a387a1096721f45a186550ac61df45e389228587071c26e80d90dae23541a08b170f5219e4506807b02790ace06c82f5179a096637f870112621b5c10f8b1681bf12ec2cb84b4800f020400380df07721fb41db87c3065218bc1d887ab0fe61fdc1be814f04b22a2c16187e5188e0704293816f0ffa1ac435786730e0230ac15942c38c5e06dc0af8cfe84b30bfc3f44159842e0bbc1dd83bd15de1f3412c86db0d9a0a7c4f0806c81bf02040ac80df0fdd09066238cf481bf037c52781c9955a1b5206fc7ab0fe61fdc06f80cd03921ea455441c986260b0a0cfcabf0da90566003808102b21f9462384b311e5056604081c9000e05642d7819f048203140d783ef09671bfc38089310dae12c65f3833e82b31f9c543821905ea056223ac2ef12a90726040800703910f963fe82b397d61f9a0e4c7e9044a05ce177847f02b31c0436b89eb0679001e31b808107360e641c287e50fd21f0c159862f036e001c1d883b9175a1fb43b8832915161aa4006400781020e6c3f283990fd20e143e1862f036e001c19c8a870b5e19240cf82410b8217740bd817319fe315427e81af044e085410587e90f561fcc3fb81590a46072416f82f905ce0adc14083e50f4210ec0c481ed0883029c13f443b958e108e348893e87cb0b9c17c87ab0fe61fdc5d041c9835e108c1f94159839221f41f982f907ca1e843d388d50e9a056425d88e087cb13f428984b50e5e1d2448b41c98dfe1c0449888d50a2612d20dbc55100af177c324400780ae02041cd87e507321fa41c287c30c5e18dc15987ab0fee001c0d782410a2a154429f85af023a1f9c3b8801b039206da120c62f0c6e0acc32485df0bba33fc0af818300ea0abc3c98770836f0fa42f387750f422c9a003c05701021eac3f987f7000e136c0db89870fcd06de17a893507e6173c2e186ff0e0224c436b897108ea0d042af8315062e10fc5bd866c80af02041cd87e507321fa41c287c30f561fdc06280df033e16bc3f381b700ae07262bc8580836f02041cd87e507321fa41c287c3018a067c2d787e705ea001c1f984b10e0225c42d1405787d207240db81af0c5e18dc1cd87e507321fa415987ab0fe61fdc06280df019a067c39185150aa216bc67f811d0fce16cc3b8807502fe053c12087450e96347434587370af62c3c02b42418f561fcc3fb843b00ae18942af83e509261a1c3d34057927e10fc02b866d0f5209043638bf68877110424385cf0bee10ec3bb40578e2210fc68d867d0cda1b0c02b859c800f02041c287c30f561fcc3fb80070fda0c442878a350daa1b7433988e9126219dc3a6870306aa2ca443e83f305f2195425985631217148c3be450f87321fa41cd87e50fe61fdc062819f0a2a16bc28787e6833f18bc32485df0bba33fc0af8723030a01cc15781ed033e0de2287c0cd01be0bd4485850f09121d442c4400781020e643f483850f8618bc1cd87e50652270c00385150c9217042ef85dd19fe057c1c082ad05520abc0c181ed014e24d43f3827f8b6209fa49ac2f51a2e0fca003c7ab0fe6001c2f387010e8e1e8443e8b43122f12ec5e385888bcf1b5c66b40078c5e18dc1cd87e507321fa415987f30fee031406f85e70aa214fc2d7811d0fce1dc448580071a65179e31787550652270c31b82b30c92179c2ef85dd03da33fc0398cb692170bd41f986ff0e061c1c49886c30e9a0f942c484870ca2188c388867d00ae294a484c01f19ca16242cb8097041a244242ecce5108717e4328483d93a604f23dcc623157d1e3631183b90ca21ea446c86eb14c20fca3acc3b90daa1b7433988e912621a8c3818355027a0fcc16289d30ef9197e58d869a8c03089c26e80d9038e04f432f86ff1262144c300465f838e137406c813d141a089c10a887d12220164087865e8e1b198c33e80588dcb045c216c31708591ad609e8abb07e513fe40d87f5111203643ef87dd115222e451a834110ee17ec2fe898308b627fc04884190f9a1cf4577853509fe194a349c01f0c9b07cc4e2460180b219f43c086230e2101ee2fe8315062e27fc20c86630cfa1a4c02c807b022d12ce25d84b28bff154429f830b0f1a177415d45e794f6061c03a87708b5f18dc159862f0aa214fc08e8cff0ee217741488a788817102c20388a113fe1fca2ccc0430faa26dc3d543e58c4a157c1f286528883) (ReplayFast.packedGroup 6 0x18bc0db87df000625040d7885d0a2a19242ee8c5b02be0f8c0b1c075055e058a001c0d90dae28d446a881b0c5e06dc3ee88a90c6e043408888c70006145432485dd18b6085427e815f0a26116c29a82270cda1d02001c8d50c5e022c25a80030bf201d432980190aba0cc408e81bf0a7e30fa003c001073221341cd881b070a1f0c31781b701021ffc06c87df0652260c03980070f521e9433c8729034206bc1f18c5b0bba244c449820b0a2a179a1f1c53f19b1068609b807b821a323c1b14007873221341cd881b0fbe0e143e1862f130601cc16588d50dae06dc06c86370006145432485dd18b613fc0af820b043e060c41a897b0881000e46a85e7096a082c24885f91226194c62d855d088900060008007038e137406c808100061ea43d087a70f4a236436f867911aa1d3439b8599141a04f420588d50772071c26e81a107ea288417a807a8343071c33087c307c6164a03ec6d70341000e0018001077a0ee41d88007038e19843e184dd01b2020403e84230e021a743a3844b0b3228345978aef021a1a542ce85270dc9108e31784dd01b21b5c46a89771442279c2058b290a2a149c291830f0bf617f432487af10260dec4ff85c1050200a43e682c38d221c7203ec00300020eec1de83b90762001c0e386610f8618bc26e80d9175a01f4380869d0e8e30842258c27141a04f459782f5021a0b0c04582cb0ede006c488407d8006001c36b807d034308944f3400380020f8c1de83b9000e071c33087c30c5e137406c808103421a743a387750b322834597842315de1a5400185928b3b272440440038006045a2c9c62f09ba071c2118b2f16860eec1de850e88471224211450f8d1e17c4592898a8587272441d41a180020f8c1cc839b07760ef41dc83b1000e071c33087c30c5e137406c808111aa102c03e88090652068424482c30d421a7c39b87490847162428a85f30c910b0e5ad8a0c8343071c33087c30c5e0ca41be87af09ba0364161821f100604a61b08beb017d01f600083b90762001c0e386610f8601f43df82cb0f6d01f600381c70cc21f0c00083b10c5e2eb404084dd11aa102c1dc80d9025201f404884890846022c0db82cb0ede006c03a84b30416244c6558aff02be0df40c1860903da068461844b391aa2ca436b862f0bce0d0428a8523061e17ec3e6864906f61c742e082810d21108e46a862f01b220ec194837b0846071c26e84b50b1212443a8860b0cf216f45068bab1565108e28a86490b760a2e5d5835e8253071c33087c3076218bc5d684dd01b2235459483bb077a0ee4094808b05860b2c3b7801b042a21bc46a83bb077a137457786890d9212dc14586670876148c67142cb8c5e06dc045832915160df40af89ca8587235459486d70c5e179c1a085150a460c3c2fd864906f611942e08281084504a60e386610f8618bc5d684dd01b2211441d868f06520dec4e182810586087c40f836117d604a2161c6d70bce0d0428a8aed0bf619242e086908003001c04080010567071c26e80d907de2f2c37f87010e0617ec2fe8311062a0c5c49886d711aa1a7c32989ff13ce102c2cc8a0d0ac600a42c94001800e071c26e80d9073600043d7880f05661ea43d087a511b21b7c33c872907e60bd4161820b07e60bd42d788028567071c40788130f5e137415987010e8e0fcc17c84b28567071c40788130f5e137406c86d711aa2ca42878809062225040888a3505660be424483f30dfe1c0c38388e90d3e1d341aa813d0b1207cc33885230cce1ee438e42b381b213740e38941022604441888b2905961bfc38188e90d3e0d5409e81f3003e0aca287c35101b2235436b81c70cc21f0c58b850f066b0fc440142b3938a199c336878d0e3a2bb406fc4170971000600381c70cc21f0c31782b3036e137406c80810cbe167400087a90f421e9c3d288d90dbe19e437588d50e9a21f41f98a0d027a102c59782f5012a0b0c19a801f01be19341aa40df838e137406c813d165e2ca4506859d0c5e037a161c0d9146a0b0a000c00709ba071c32f86610f8618bc15981b700020be424483f30e0e1d342c48515112607d62e08b388003075c06c84dd038e167400081f48b3b010c4a087be8003071c26e80d9000221ac56183111282044c395873511d2236436f867906aa21f41f98a35027a098448841f583ae071c26e86b5038e137406c86d711aa2c5c19a86a903ea2504088811305961bfc38188e90d3e0d5409e81f3003e1c32165c1d7038e21f4485883c83eb1aa426e80d91652075c31781c70b3a1c0c38287070d3e1d34506813d01bf037c28a8523112617743008afe81bf007c26e80d901be1e4c0fa81f305ce0b2a2cec6a909ba036459481d70c5e071c43e883d0a2a148c449877d0bba158c2ce8afe907b137442e46a983ae0bd410e850f179a23ac47a465f800e071c33087c30c5e0acc0db84dd01b202041a886a90d9a197c3d487a10f4e236433c88d50e9a21f41f98a0d027a102c59782df05ea0144161820b066a1e4c28a85231126177413f84dd01b22ca41ef860182be18023c9c1c709ba2cbc25d89088d9b0ca40488b788cbf075c1a881c709ba036432f800315861cd446c867910fa283432a85630d2d197e0eb81c709ba197c35ac7010e8e12ca358c523090e162232fc6d711aa197a354c5990d3e1c0c3ec83f305ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1dc8001076201b4390887906520d841af810d047e26dc2d587290d4101b604087ff10021fb4292802986520d7c011c23f18b9001e00080810006008c159800708bd008e465861b0b9a19444d98470800f0204000800301b21c8426e81c7056622b445e8007147a0c444a080230f52236436f86790dd61a4c51a40238e420c4406c81c709ba250408888bd0fc222b40118a35175e085433186670cda1c4c32886230c4a109c38e8aed0a1a121c3a28588804703640e384dd1282044c18886dd0cee21742918758800f0ccc0408003000e31044f28cc701b20ca401187a90f4a19e4394807b1419008e39088bd0fc222b40e384dd01b2194430c85f90d9a260c18280230416229c48682910b82178422a8ba10b2e235c43e40238ca217ec1a0867300fa0b9c68d400781b20ccc17a82591a15000e3ff88011352186c2928c0b0e31000600088c30102000c40b800704821f0a003c81711861fec317802307620ee4439832906fa001c1cd82f50051008e40b80d1102e23cc38086d70dfe24c41cd84b0803f0a8c3c840038002000c00f83b107720edc43982cb0f85007e00088c301021fec0e3801f0f862a94423401f800223045f5808100021fec461802316c61c1439b870112e21b5c37f893110620bd410f801f0689008e00088c101020004001862f004621cc0db87fb00da0b7c27380a70c921774185815f093e1f4c2ae856902522f44212892d0b5104a60af8723030a01cc0f640a7811618bc29f85ff023a34c203ec6511742121c31186550b0e25cc2f7406d9186071c1f98bd90dfe043447684e717c61342011c0030c5e06dc00083290eaa270c43f8073004620c418285ff0c921774185815f07c60e0405382ad04fd008e00080810ff6008c10f82f5118602043fd8b191799008e17a88c3179a1c1439b870112e21bfc4988339003f035445888a1164a1944002c6250b4616842e786fa8007000404087fb109231cc00183b107720edc1de83bb10e61f0c194862f13860df41bd815f000a001e0948830800b0a041cc88c3184e1c043658169038e22c43ea8217160e0b6c4f0829f01aa170403688930122154443f82930615000e04080010ff6230c001883118aa21241cc8c270dfe24c463981c7155600145f38bca800b21241cc8c270e021b5c37f81c7018e001419b8172800b24c4424839918e622c445087d5067a084433380050ca2189424b85d7090e2ce2001c84918e627f2000c08100021ffc00183b107720edc43b87c3065218bc1be837b029e0a04003801f0596206c566802309b6261c41a8d110053087c679402381b21f7445488b900461a745ad81368047036435786d712ee05ac51089e70a2a147c29780230bf60c5418b86490cce1704161401f87620ee443b83b70f86001c317832906fa053c1dd83bd01b22134177801f10362b34679898f07ea084411183170e02223c357806902d5007e42682ef07620ee443b83b70f86001c317832906f60a0406c87dd115222e40b4801f09b6261c41a8217160e0d140e186db02b219d44fd401f876e1f0c31783b1077221dc194884d000e0dec06c87dd115222e403e870107ea070c577801f0dba19dc145862f06f616ec2de88930c1614545dc401f9442336c4f3400787360e6440d82cb1099000e04080010ffe1f7445c8003003e001c44487f516b2189c18986d5038606cc376893106e2069c32985030d1e1d0c2b3401f959a0fbc37f870112621b5c5f38a20800f001c26d80290db619cc33a8703003d00a64f38987043e20d2003c1690c5e04cc42681b700521c0437187610d3a1e84003402982d203643ee88a90c6e1b5c46a89771442279c2fe8315062e082c4ff845b055e00a427e86670e7a14d2099c2ef08fe1c0436b89eb1441000e04080010ffe0e6c1cc8385109a1f0c00187010dc61d8434e86c10f42001c00fc4db0265001e40d862f036e1f7c003887706222e940888113026a06bc0e1801f0a7e057c1f181630c91007e317808b0fbe22a445c8c5b023a007c2278835003623d209ac3110c5e03643ee88a9117221f41f98d1105f2007c29f815f0a261df422d89ad113e1cd436f8a34803f18bc04587df18b604741578231089d001e40d862f036e03643ef86370652260c03981a1035e0f8c62d82af0b66082c32a8b170dba19dc421873e800700041cc884d0736206c1c287c30c5e06dc04087ff01b21b5c00184db18ae001c43b8a35041604d400f84d1037e10944cb401f841604d4157853f1862043400f81af0e46133c5e842af8c5e022c3ef8c5b023a244c03a844e837f134c2ae8654803f21dc5d286e1003d04d604587df093e12842088ced18b5007e43b87ff17b22e9409a82f505f21b9c00f80590e5219ec38582d68293177414882b8800f136c1cc884d0736206c1c287c301b2001c3d488d90d8e04ce4c388351a220fcc0998a52800f1f7c317898300e60ca40db808b17ce0d04105891318b6127c2cd860a8007235436b8001073221341cd881b070a1f0c31781b701021ffc06c87df115222e40038877062228d400187a90f4a236433c86eb0e6e2e941aa88c70222044c0f981bf035e070c1f482af0a2a19242ee8c5b044e0f8c24f8c31111e01cc2b48148855f1f7445488b9096a12e42498029096e17c20dfc87d07e604f417c801f1389000e06c88d51036) (q (ReplayFast.packedGroup 6 0x20243e0808b01ce03e420941bf838e137410883f30e061a7c59f870112e21bfc49888e9037d08463e183230a4e084417a8241852625bc55c8241068d0a4e401881f0116039c07c873884ff0c8c4df8af1051600dc13f82f507e61c0c34f86c3026e04341b1823f04d109fe401881f01ce2fb212cc0010252041401f81c709ba031412c83f30dfe1c0438188e9126225c434f8b3f155206fe0eb89bf0a46149c28a81c70f8618bc1918649069a170413f8be706ae044c0df858084ff20ec404899b056a08d4653876e84b3031411189bf095a084431382f510460c6432886cf0f41084611185270a2a1f0c31783230c920d3417a8803103e022c15a8235194e1ce201fc03f09ba071c0dbc2f9091224ec1f9403f84221f0c0e384dd155e2b440db87b700821ebc3df89bf12d62a8c07c803e836f08443e1862704fe084412c87c3038e2abc56884dd0c4e25442ae81b7051631ec5a0810d12de0fc46438aa3081e1d3c27384d68517088c4b78af1115e090601b8b94836f084412c87c3155e18dc1458ad1038e0fcc5b184dd0c4e254423d82f50d62208c41481b716821ea43d081110cf22354120813d004212e2145c1c7155e0fcc5b182f50d7909663e18627018a088c12c827f957e1d1212cc4dd038e032406b87c3155e2b445b18637048316241f9862712a2158c2af847b05ce0bd435885ed0d1e22ac41481b7087e1e841448690844725bc1a78349046608bc19386fc8423071c26e82111536090412c8223013a025417642598f6e2ae417a87b28483158c25d89510e8e235451d422384222a6c191862f0692088c4b78ab9068e00dc37e80b9017a20541c08c65085d088e26e8223038e13745978b430b120bd441482e7178e1ea43d0867911aa04f461184b884471d143a3893111aa15e210bc6ff0e0224c446a867c8083010c0208045199108460e383f30dfe1c0449888d50646241c33e41c990762994404416f863623d2067c39f07ea23fc0b7406f8cf21acc067806f02d906fe20385a4836f194431386230c4a0ebc37c843e820b000408281b5992a20820d1cae90f850416094825f0002218c04081b5020a201c2938d1302e60ec41dc83b710a21f0c43084e71a4618bc194837d04060b4c0d185c113c505ce000817310c506d6094825f0002218c26e885b10ae1eec68981b50a2a148c28b81b707620ee41db83bd077621443e1862f0596224c19485c10b760dec1408bab06ce043460d85f108761dd20dbc1c710b61eec00f41b58002218c094825f1a2605cc1d883b9076e21443e182cb107206862e882d282e7097c68981c709ba216c3dd8bcd0e0e1d34151858282c702dc5dd8a16826718bc3e1412981020f94094800101021fac0998af1000d04ce17a80810ffe00dc1ee82d30fda17443f4822d168a1dc43f280b703822d72094c00101021fac1f289bf000f0f743f640018002225400381290cba087c41388970b620faa094c0810fe2226444d861b1a0a173444d40c1859216aa003c007000204ca04fc5df1369001e00080a1010200043f888951132027c4f386db11ba1b7435181630a2e145400384dd01b21f1c446889115b604a443d83c3078a0304344409f8002028400088951132058c00380810fe2137406c89190956027c43d862706260d043c086d4813f02043f8889909ba246420c85170a2a0ec406c87c7111a22441b48893096617043ba87a102e61b6c46e8a0b013d05ce1a08a3502d717ec34641638002001c44a80a101021fc444c80d909ba179c34e8adb0f421dd436087c7111a224448c8419082e2ccc0b187350e621b7c46e8341165a1f3466f871c82c7137406c87c7111a22445948a31096a1b7436d8491112e237427380c1160a06d434440078002001c099c21f0141001e0008895000e04ca0acc62f0c8d04ce44c80810fe203644f386dd0daa24c433b867d0a2a1b6c46e86510c4e04a443d40078002001c050cc85104d01c61f58896800f000404087f11132225426e80d90142001c1c6887b00e20d0436a86dd0db624c433b88dd026615e2038c001112a02043f8889909ba036403889710bce04ce28a8129912617042d040718bf601c2003c0810fe2226406c800710f60c4c0e48340800f137406c8369000e0d0436a86dd0db624c433b88dd165215e404fc637111a22442938523075a19ac37b4007865218bc41f87c9013e260c40681bd000d027e3178369107e18dc3e487c7111a001c0d781bd101a0eb40db808b00e61bd41f187cd023a006c209400786d218dc26e87c7111a027c29383ad000e1bd204fc5fb09ba03642f380718f421942001c61b038e300c1a2868515de03545ba82f300aa1bfc3808705126223e438c84610a52172c038864f0ae6027a000c003000202043fd88c31966231409983b910e60edc3e18329076204a209ac6730f2a1762099c61b123a2d8a036c81b159a14c4480405380a604f2003c0d90bfa1f340298419027a1cb44ff40038002020400387c31106189c1db80030cc21fd415981c303661b5433988b911521f7446589310f2a069c5b8877c800f000400383b1077201b44658877065204a61af85cd047e316423840a7873a03642e985c500fa1c045ba8bff127e19cc28e87950e3101f636b89c7067e14745a9407b873a186c06c89e7133219cc0e187950e322dc4440888680db) (ReplayFast.packedGroup 6 0xa443183b711120c8c1dc887707622bc449589bf06be00dc05b81fb003100a61f084a7000200fc0da803f07c2129c00080d710ca02043f580290082097c26e81c710b6215c3dd8d13179a1bfc381870502e624c434f87370a2a148c0d18053112617041078b2513aa2bb42c0866d0192043c09540418fd606d410d83b1076e214c31783b910a20ca41be814f04be0ef41dd84dd10b6215c3dd88390596201c68980d300821d143a8874b0d1619e439b8adb0a1d01060698527077a0eec26e81c710b6215c3dd8b430d62162424486a70d121a0c037877f164900fe014820b00820d1c1a78327064a00fc07c83090e7100fe1f0808102de1f0c02083e5007e0cd2020c16f03ea072c3e1803f037e00a41058347069e18241938325018a33740ab8b41021a010407c840f0e9e139c26a4041838e13740208111165e031410880d700520f8404084a703d2040c662801b0a2a2ac40988a990dd106de0db881c83eb05bc3e181bf0052082c1f0808103961fb418c87f30f56189c1a3834f064e0c945a287710fca006c1c48b470dfe23a4376893106aa17a41b881f70509072e57b802882df05bc01441bf80520edc3e1816f8646082c1a340d781ae0f84253800110c218dc0e4413b87c20722098c265042e2f3206bc61b0052082c06b8131191623f2098c3b7022f257c3e140d78c6e0f8404080d6820b0d1c598834880530f84253801f0052072446440d783921ff2067c0430d2d025e1d083a3149609044a6402987c2129c040813107c2129c06783b70f860ef41dc83b10a4a186c000801f0052071c26e81bf0b12035c04e8097020a07d40b781ca820b0c8c1a480c5027a1a8433a826e81af137429281c7165e0ef41dc861b020a0e8431f879b0f2a236433c872f18422cfc67182e915de19fc34a8117141a04ec06b8058820b0edc3e183b9076204140fa8247903e2fac42541f586462ae41a383491066208c01b822d06c2048c39c41cb909607262738a54820b0bd408241bf89ba149430d87450ea21d1c498867911aa23e42328b6b19c61c6431d8a4b018a2ca450684b9022e11742e3866e82df0e8431f88fb1841033e1f084a70102033c098c9ab0261033e0e585250c360f842538001003e00a447e80cf07161f0c1918a4b068e031401b816f0526085c565416f957225bc5ca4111838e13743a2875111d224c446c8679179a014c17982e30221014e06b80528263000400f802901021f9c09883b107721fb4190892b06be1ff409184d9137e2bc40fd8b448263020400f8801000200a40e587e502621fb423183a1129a292c0b787e882630c841a389bf168a08b452d87e880532194292813107620ee41db885100521f0a098c8650a4a04c20dbc0f90ef105be0458b448263186c2e6812998d61942082c61b126d033e30d83a111f9007e0408129020a007c067816f026205ec177839f03760fbc38086cb0dfe24c40db8ae9111106de317832319d60d1c6aa80b90702174414082a082f7213455c8ac1111105be1d883b9076e21dc3e183210c5e20540bd837a826306dc43b8835037634441f9813102dd06de0dd8169064220d41a389bf006e040c05b8363047e344447240cf803e041440d8c89003e04140db80ce82631bfc38186c3039204c40df41c991d20d6a0dfc24b04cd06de41a82e9034104ae09583f2819f033c426416f8fba22a445c83f30dfe1c0438188e9126225c434f86c316fa09a41378b2d048e090c02a8ad9137a23d40648689139e199c2b285a10b46117438e40cf92d60d9201fc52701a60edc10b8a14803f04a40e38105007e007c1d883b9076e1f0c40a814f02de034c29382ef019d05ee4df80b902f505be191862f06f6205467580b902f62e4c0fe8346803f007c0698527042e0e0a00fc01f0f86071c1c3401f99d6007c31781c709ba0bbc1f987050e6e05bc0db85150c9217044ea416f838e137406287030d3e04dc08987070e9a1ac437f893103ae1c0446a80410c5e085c28a86490b822b0c2c0401f99d618bc14d81c709ba0bbc1f9801f036e122428a81f50c91007e0e384dd018a1c0c34f81370e0e1d343588b3f0dfe24c40eb862f042e145432485c1003e25bc0ab8596803f04340eb81c702de007c411416f86462bc41b1803703f608e2088c1d711ea05bc2fd8c60807f0414040803f07620ee41db87c30c5e0c8c40a837b022205a467580b902f6040c41d8235068d0446191862f06f6205408880b902f620ec54a8b9282f72bc4026803703fa104a088c323137e07241a6403f82520414000803f022206fc0bd4211838e2b6c179869f197506fe31381c705f22b9a0bdc7c30a2a18bc32485c1038e1a1a088c081000204a4082803f0a2e148c293851504b206fc3138211123a189c0e384dd0c6e2d8c1f9887d05be0bd413f811112de31ec32887a90cf21bac09e85eb00a208fc13a8037045e2e520abc80f01ce03e420241118c4e0da403387b31046200c40f882d02f60c645a081130222039c07c865106fe1ce43d486ab045a1bcc0ab887084ff0a2c35e42118c4e26fc111891d0c4e071c1f9887d05ea1ecc411881f105220b418c8b41022604444cd86511066043449f837f0cd21ea435586f302ae0dcc144866700361ce419384a10186139c50441bf8f8618bc1918527038e137413f81bf0482149c1ee83231076))) (q (ReplayFast.packedGroup 6 0x3dc0a24093803e001c02d8093084220c2049c3e10102024c06988c4812721cc1dc833305ea0a54057894d074620ac049412587ba21ca003c05b000e0f9204bc2950fd9016e0e5801f07c2025c25288c501a6016a04bc321024a025c01541cb87ca04960ea81cb003e0c8464d83e1010213e406988c501ee0d2c0648083024a046c666803f109d075600f81cb0ff620040ea87ff0642326c17a8ca30ffa126468c87e5038203943f7895f19d607a6494862f040234320eac4ef0b9107366a2861283970c8464641c3808e01142d641bf91920484400410782ba0dd40838037114d06d62de82070b35062e1d883b905822054191862f12be33ac1bd803701722272058c913006206d204cc3ed07de086417c82e7105a1ecc41281cd0132189c1898653153a062a04cc3ef07da026405840d78736035a01fc2eb007d06de1e38628836b111c24741b3873633ca0d8c62f0fa106be1928d0083470c845b64191862e0cfa0c6c5f10bea1164245417b83860be41f94179982219420b9cc7f05ea00aa099c5b90b3504c660b85a881af236436f83ed07de0be417381b080f7097c015839d0746269c3f5880709f2022c0ed80d7029a026c02e807b0ed500ae2e6861b03de2fe463f8b0d0f1e0be4173847711da24c42d58651008a07cc1dc8172803f00ac00f812b89ea261a077c62f1a5e03bc2ee86470a6e0f7a08ec5c11a5d00ae015801f020b13d42e440ef8a8a177c32540cd8bbe2bfa061c3850266195c1cd8399087902d6194835f1a9a0de43188179175502c60c881cc815b207407381b6814f101c2cf409b8116061c0c0807502ba1daa049c8070e122012007c07d073a0e841c583a30fd61fa43f287c30646022c5a28a57046a003c3b8407d85ea0fb438088f9183d003e007815d00f6329c0c0807700e62694319803880f714e42a38039823a18c400a402b805600e4036c83700830f7443c40398056186c01c88230f6620a441683b90ca21ea43d088d90dbe1bac47c80c3016a200c59b882118820b3c3d683ef11b606340584039805601b417a83e107ba1efc437886b10a228f45b28b4d07760ef403d83dd10de1efc43580ef10120bd430d801f0fda13e40ed80390dfe1c04382893111f21cdc32780410c7d00e617a8b4d0ba61714077801f0ade0fd4095809b012617d43bf877513761b1c38e826f043a2a0c066803880db0bd42e68c7f05a6082c645402b80da00ac41b807d0123310441088370c3620b441487b307c2173467e8b4d08e2089c10a82f905ce1e3c3cd89310dbe3014328407d8c360c842e680970c7a1e3c47689310ca20ec4647835e807323e4440807c805701b400f82f5166a1f0c053810510ca036445e88ad0fc20bd459a87c3065204b41f0804d0ade0bfc2c7821f0262213c2e085cf08be02b4015816f047e0924650835f07620f5c0e8808f14f602443bc801b162a1c94334848b036620ba015c0ad15f213d419480b70ef200e40158031006e0af415f8291051a2c842cd825b011e2c241af848d06ee10d4266860a820b04b4253803f0652213c0828af1137e00dc1168103016e2be2053c329191901ee03d821d041a029a095c2f5170208641fa83bd039901b6036835107c204ac41087b3105a20dc6208cfd0c36173463f821508e20be4173878f11da24c42d5865102e71484129412b80da0f8400f812b1002219427c821f15d61f0c19481571272341a0b7c5ab14b22fda0abc32905fe213c1f080c50262117c0458d2c8263087c1a286d50ce623b438188b30b5504ae17a8b350f860ca4649410f80be29c2077c61b1a6a1e6c05a406d937e0c841a8806d0fce1ecc416883701de03cc071861b1926200c39c80b505f20b9c29881f10f1e317412989310d762bbc328406d8642043c07780f301c604ac1af83b11a3e0bd401f806d109d04ae095877903f62bc2095c1110746322c0fd873a82230bd463f410f991a2002072c3b707121522070c0610299035e0708d3881a7195c50240c989ee07540a3814d023e0122061c3a1132902d61d18914814710242d4406d95e2258c66640418bea157428a8b60807f086c0d04029805208bc11582330df900a640f8235045a1ce200fc029008220d41f084a70002218c051803f1196007c105829b1912257c1b684750f8500fe01f8029008220d41f084a70002218c04087ff191201b2051c3e1094e00040148863008220d4426822f01021ffc4b78ab915e20d94160817a808300a41f084a70002218c020820b15e20462020c3e1094e00a401f801f1196296c01483e1094e007c46580410f860e2c04087ff007e01b40b4861b0002218c45488b9016a2dcc4df80a2816b00a442683e1094e007c46580410f860e2c04087ff007e01b40b4861b0002218c45488b9045a2bc4051c8770632112438c863d0a5a147405186ff11d21bb405a85e881470e2c45487dd1172275c5c08b7510d901061f08029007e129c00f88cb14b60f8425380010052218c19180810ffe00fc00f88cb00da05a4426808b16e60d3411a801900de1454020406f82ba028c65380c300ee180c251811c8083129c01487df07c2007c04087ff007e232c036884d0002218c0b4808b16e60c8c1a682350032057407281af07c200a401f84a7003e232c30d804107e61c0447c80538b9a18ea020c25f1a2100fe1f084a70002) (q (ReplayFast.packedGroup 6 0x4fa036c31f0a09016e3188cbc809b06140c0807700e6355a015c11507422702003c08b107500161aa835704a2093c4e2400380062fac02684f1130e000e003812d0056016c002807d182a1094001883510460ee40e388290f6620b42d4850d0ec61bfc3b987a302f621f45d084870b9e17ba001c005000e04b4015805b00fa3054212800309e20464036892108562fc42a782f501220ee44288809043e06ca036c0070056016c002807d025a305408c842500da024617a8bcd0a1a1bfa03ec05b000a000c278802b000e024441a81c7012e208424c8007025a01f405c87c30f3a2aa204bc4f10c262bc419089bf124e02ec07f87388123001c0158003000a016c24c84f1025a01f40488097013602e624c8c37065224a405c854f09be224c04c85b90116179205cc3290c5e02e42cd80130016081c0808509032502e619484510b7a064c1c080b91a450246001805b000a126403e84f1186e00ac0038d1915e20c844df892701fe02440f4809b8f86189c04d40bb89320804305862b0c5a190c4fb801681370bd448e8bcc8123001c5668d110032206c10084a901ca1f0a03ec3b1076e1f0c3178329125206d41bd40058006016c03e8091005620cc5348004812300ac001805b00fa02444198005894e025c00382f5179a1bfc38087030e0a24c44b886c30e6e075c45288610ca2087c5b48b250009025e0038d1110c6163c10f85c115d606cc3e1881b0a9e224a048c007025a0ec41db87c30c5e0ca41be80bf040501f6003812d043207ba036c18b0005016e01583e100da016c00f81f280db049410b405b809a085c003812d15e226fc01b805b0206007c5cf803f1091016e009816280570414001c3e100060724015805b10ca007c4628837017601b202dc00307c2072402d802b0006139c00f88c50932304c03680ef1039016e00184e707c22954015800309ce001c00f88c50932304c036881d15e206ec49381f501b500ae015813b000500ae00184e70056016c24c8c3700fa0e741d189a71a26201c0a28c0e80fb001c015812b012e024202dc0070056016c1ce81c08057000c273802b07160e8c3e1832300fa1264609880305ea324c1ee80c880fb00ac00f83a30742212440b8b9f043621ca015c1730006139c04d84991826249c061807d0055030e19083b1076e24ac1af87c31a9627a204dc01f022220c2001c8c90186343c41980c301362184003821f01ae001c10f861b116a22943ec88c71a6e300410680028137001c061809b00da08ac048839d07ba214204dc09b106e0134061886501770bd427a8007043e2bac0d987c3103a05bc17f884e8137013427a80c304660e744a683a3134e1ef440380bb01160f641eb809b011e074424d848d0ada3452119c0c30256025c419422b800e030c1f0812b0122087c68340c387c201342788a55000e04b410c804d09e208ac036838b07420e8c06187c2845701b40b9c02b02e6347a10dc01f07ba20c210ccaf1064226fc58581fb0113096c1908b0b01120b64584892a824b007c0924217803e20c2108cbf301a22a3a106c701180d05ce1dc817310f1070630d801f114222c43ea86a50f3600ac46c81c1043104ae432812b1a2631fa0fac2ef07ea1c1439b82dc83df07bc43a41f38002217a0f7c3dd10650756112807a816b0ca405a8360839703fc075801883830e7446c86df16ea2bbc6018a83018e268205ac0bf0169026604c84c482df150c3f180bb01160f641eb809b03a2023c24e80730ef2055e07d8186828b0ec41db80bb0f85035e45288b50c360e743ec88c718021c045b140bb8176035a09ac0e901f60062001c3bb077a087c1ce88b5114a1f6409a800281df0e7c578892701b7333442740d78116026a065cbdf18cd03261918a251011030e191884b1032022c4878c13093a34ea04dc543127a02662618bdf01d21032049c34f068e0c945c3407b8bb614ca026c01f1181003e01d840c800f026c007800707c202045f580d31191001e00383e1001e024c03d809b009a02042b782ff019220b43d98829106e208c40f80c30cae0ee407787c315d21ea446c80d70131032610f82f507ba2bac16988790f86170432b8d2e809b0f8404088f7009a195c41b821f05ea2bac0b7888b047e0ca40ab835f07ae032204dc007001e024c03d839d02e501ee1f0808100f621941f0808110c2195c4a3407b8c6e026c12f802b00f62eda04dc821019621441dc8a5b10720a545db83a3100e076c07885430135032e1f08d13192631fc1948bb28127003c049801f07c202040698cb3118a032c12f802a8197007c1f0808101a623144188097843e33ea049c00700b7007c42f400f800e0f943f58093001e200412f8a8700b61ffc00f87fb0fee1fcc3d580970a9e1f9469a875d0ed22f6c2d1845d0736070417a85ab1332091406580db0835025e12f8a8705ea2bac16987ef0b82224a02dc01f0ff6195c2a0805a801f1fac1ce80970c6e024c1f08a55001e1fac1d883b70fde0ca41af823f05ea17345fb8b8d08e102be07480fb0ee1024e00f8ca30ff501be5e2864880b7191c3258603157a11a4261404180de00462a6853d0071001e00383e101260044020808109e603dc06987e3106e291c2628065029a16344ae404181ee292c0154011800e016c1f0825f015e00440698040815f001c049805b1a3e) (ReplayFast.packedGroup 6 0xb5c3a942f98c2a1a0421b419f83be0fdc0cf416783be01dc0b3426d83be0afc4fc8075024e059a0c6c18d00aa09b455b86be831b1a3c3938ab70ee606320ffc1ff039e0a8414583cf07fd0a1e0f182dd0c42097441a8313117d059e0ef808b00ea01cc00c803b02cd08ae52182f883f30c1417e803482830b0c12b814112fd00460ae801083bf077c0f1c1cb10c502162ed83950c4214c40f18c9d145e1904042876108321e6c5d88287042607e20f1c8f911aa0eac298822a81c3078c07041df909a089416e85d5074e07020cfc2dd0c36206c01d81dd076201cc0838515033e05fc0ef85c10251067e083881b01160b7401d83cd10ee0ec431b8b73026a218c2ad819f171211b42f0419f8622031416e861b0416067c1a04107903600ec039808b03ba061c0c88b731aa604d4083431782c20a2c153815b03210c1e1c888d285f3237c1a142ab87562fe207bc96301ee13cc1a4834f0c120c9400784c68397072c46182f905ba0c1c42682ab103614c418b8af110ee0c7e1258c5c862f072c46182dd0c360c1c42682ab103614c410583098b9a1e2463142ab92d605a41554307807e0be612e883483970be401f884d060e0d244b581ca85f320d44b782f8860f0c9418381cb16750c1e192832700310b7616e800311310b76465865905b90bfe2d88a1a85f3249c00c8d55125d0bd6036815085e701840a542ed878e297c3cf42eb86260e3c19e42e980760df2173c3f7186a0ae2093c32f024d0b8e08f803485bb2b4c46342db8ff21d8216bc4e708e5065e1d48bf2812b092c188835914fa065c4f68483058e025438d42cf84960c4406c87d7146a2c4c36281130daa1b6c21388ed0cea1c5c617848300aa1a3a0aac1ff02aa074c14541e980260a3c04581928097012c0f442178096085a08dc04b023507fe02581fe8597012c546413f809604fa0c8c04b032101060258040809b012c026400f8096003a0aac04b02a9026602580988197012c06542c38096340a160c04b1a190ae60258974856b012c31a42b380962e9a157c04b16fd0a8e0258b668543012c528429f8096104a14ac04b06750a4e02587ce8517012c514428980961032142c04b08990a0e02589848503012c227427f80961042137c04b0a150586025816084cf012c221426580960f4a047c04b135d00ee0258980806b012c047402f809603ec01d802f0bc628a401a41518726054212dca1102423132003c867000e202212cc5630b22160a128c0d11779090627080a8846f03441d488da815302a426a423387822b22115ca3b0c8102162fd85fd145d013e503874e80971f6c1158085009e012c2738a4484571f6c0018a2d0f91086e06a8bae8433000c3b641e58c42079210bc065024208044bf8d0284230f34194837a841b122417b85f684131d6c2d042078cee28ea08dccb913620f3419488591a96046c0ec89e88407256404040bb8cd224fc05d8b2c840313a453641ff88061004183898083eb18bc63b417b82f60cf20f9c3a9042100460088180827f294409f828d02ea0aea0f7c60306f507b630f85190c7506e6313894282e306e40b841eb8a4e26320f4c40308020f544ba41e5872a264a0abc07502ad064609f8182818f031c0c841d79106279404589530116061c0c0807502ba1db20aac40307fe078c4c041518c4e0dc44e8815102aa0a0a0c2ccf90c2501360af8185009a01d43e741d183a22a1463741d190ca0e5c40341c9813e20fa0e3c453002e003400a840d0822130a0e0c1eb173506ee17b826c836b189c5bb41b38cba063c000409f8bba027a0d0c89709ca13840004195993e2f6a0c7c947112d05ee339817a8317138407f841e81a70d24037834680ff0bdc172893e8057262441380d3113600ac5fc8c7f183e098462c402b8056258c03f887b072e2034509823517e900ae41f8637075600ac415880c80ff0c8c1a4834712c601fa0bdc79517e505ce04587e882df0c6437986eb06aa0dbc11f820882cf333c4084163878a0dc40ca8652828b0c4c112838d067904fe528828d144500f6045803d01f61db209dc6570001022619080891615046632586470c5a2f12037ca9f00dd04162708896812f153c082880c80df209c08c8855006e082c11b823b189207f410081ff027603c4045806f0c3204fc315862d178a153c4da864b00ee195c15d8b2102ce025c0c1413f90f60c4c44d88830d5901be43d83130c16247c25e806f1136220c31086ac8277215408080c5027e04ec069889b0b9a237a069c0d3010104fe09f887b10160c4c305891f097a01bc44d85cd148104fe48f81928277203448183450c5e311208cc20b023200dc075876d045a20fc4138b57034104ae2708bf0824b18c40c9411981d6354208ac8ed126216ac2d486510c9e08fc21283b10aba32ba088c0fb01d21db2082c0810fe2225c28a87690ea222640de8111022a04142c241158f521da444c8891111a15dc24384810c9d044628a87690ea222642c181058aba2f8c48d40ef9492225a01ec0e9007903960018659107d037e317862d02cd00ae015889b107e0e5443d40d7879a000c44d404183ca340c040403d8662010201ac075007a00d414882b681930cb454b40c393221ccc51940bf8a9a14f462d40bb844e30a205cc52301bd026e4f7831d15c1025e05581ec8123124c25a407d831e)))) (q (q (ReplayFast.packedGroup 6 0x2adc41d40e581ca213a090c0491095047e2d8811f01ca050208fc11f109e0484424892110950506307884a8243149430d85cd18ba18ec11f80650f2a09ec3ab8b8e823f021c30b806b810204d2034c8b70c25012609084e317f612645ee84d3189628044f8804105b206b4024405d80d601a418c805c81eb316460f40ed99520792070cbeb0096023e00188968097012c03282170b622a7c27d842908710216140828504ce04040e340618102184a02ec06d02a1012e02e804b04f2050202ec4fb00c208fc12a8257010a0174161808f1a5219640408819119214ac62e408f82420bcc100408585860384171814680c30b9c13a806104ca023c02ec05d010a09d40a0835d07f9021615c81d300ba047c0a180c518660a4c07a80ed0642136c1578273047e0c0c194829910a61eec41c885f100e021450d886485330abc11f83030b561d844b88a0b042e212a149c2af047e0c0c195832d06421dac37e827185b616aa02ec05d04e20aba02ec141065a0cac02e874f09d6096a148c795183d07be24e827e82e7022c0f740af8fde1f940b980ae850f20944018ba9106109e618082c284db214410ec6651011081e306800081ab087406a8a34824f137429280d9024e081c682422184422b5a0ddc055037508061328a75054501061008121008225e212ec5ef12662aa211dc5b1116e185a108c5e508a203ba104c75f12c61d92101c003112905ee1d4817a83df349c0458181030e0574698406380c6099450040598e1e0162066c5dd0199079e3f48133940e212a00cc0190265025600c809483c7006416740bb803202ea0f0c01915f901fe00c807e82a300640a841df80321b62002c0190009033e00c80ce83b700641e541d180321b420e5c01918c106ae00c81aa838300644a741b3803223d20d0c01916a9067e00c893e83230064388418980321a3a0bcc0190d1105de00c871c82df0064334416780322ac20b1c0191389055e00c88e28277196409d403d8c5618bc40582bf057a2c841668299002600f20a4c13f0cb2213c0a2c5cd172104fe07380f9026a000c4b5876c826b000c41f4019826a22f423c8477003104d645a800317862242099c39305e9049e2e68208824b189c0b141118c4222fa083c0450d71020e1d381d48083020c020410586d20742080c56f0ab103be2b7855481bf15bc2a940bf8ade155a008c595002102c629c80108157162c00840a583ce0042050c5470021027e2a180108133076c00840978a820042043c4f90021020632d801080f31394008404d83c20042019c657002100be27680108003286c3088657000100662e68bc8801316c44ad82028003000c0d980090c5e1f0c00081450db6237450540018102000401780090c5e1f0c00c862d009900260178081000200243e183130c4e006444b849909c21a64062833f08e61b5200cc80d020a1fc40688313067e1b5444b84990c4e11ca004c00100321824198832f0eda041403e8bdf107e14442ee8008803318dc040800100f200642a781a10066026441f8177007e209a00cc08700f20004040833300fa07240d080190a11021e004883f00fb00fc0504009800224940044079810e0002017c637000200bc1c683a50f8620342a7803f104e05dc08880ee805f0044000888d0f8e020441f802f0a9e00cc3e1804d09fa18b424d89250342170426184150c4e05e42cf836b078a0f0c3a987570eee09e2026c0010a9e0724492860316be06844ed403d81be00d405581828067153c31b803d1126013404f402f907e000404083331016002404f853b093606845ef85090526006600c81331251002631780010666224c2a5853b0a2206843c2800902920aec019802f06620cbc3b6402f83d2261c11d4009800202040d088930a76152c3c285110fe22034068802f00121b7c04b40098c5e0ccc1a08a35061e21a40f4837b024a1d541ec800903f200d411d80a5122500be3c2862f0416087c4898827014a1e1c03c80b10012131c3048192805b01f462f401f878205ba00cc01300160402008c1e30006226400f825d03be0b7431b833303120ea41c8881b1112022c09a80bf062e041c0178127047600640b3802d002100be18b8157039e0a8409f802f051a1ed40f784c8817f077c16e8189072222241d4881b003e000c44c80bf052218c410888770a2a097418f8834831b2adc3c7418984ba20d416e81618b9a087c0e0402d839e0a841458cd0803f0a1c44488c303be007c44c802d0322206c0ff819f0312058409f83fc82c30a940b04189850e2224461801f1132064440d802d04da064440d81df050e222404588c3003e22640ff83fb02c20a9c145815b02fe354c3ff818905be072c43182dd0c36097441a88b90fba352c65c8877062206dc125818c8323072c43188c305ba097441a8531075203740c88718805b072c43188c305ba186c12e88350b8200b440d83a901ba25940c8c79b0dbe087c1a2402d9186007c44c82871112077c01682a902c100b61438889005a0ca443b81df024e01d4461801f113205a40ff819f0396218c12e883511721f741fe82b3139a0a343ff82b704160b3a016c2871112230c00f889902d2077c0ff819f0116072c43182dd0c36097441a863702ce2a246678a7f18b60c5c0c8846908ce0acc0ae828d00320adc1bd802d0c060be43068bfd097e) (q (ReplayFast.packedGroup 6 0x45200fc3210c3602041018039005e03ac07f801f053e182c1028107161506be01980811136186c0478233046a080c0d782310d4908d65c2813f101908ce1e08ca8811f08cc5f5808e8467020400189bf10d2064e23e8826811f0204047401f8c12007c0c981ef028e0d2a0c9c60902960d2a00fc499093a126c30481af01020b040c987c3003e08c61c58c98803f18842e68609003e18f45858c910f1d064e0d88192803f052c04086210c7a1e6c00186090c0e007c43441af805e08c404f80fd035e182424e84cb001e0d32118c09f01fa00bc26240398102000c44a80810c0a000c06940238072008a014c029004505ce0b98022819b0334011405780ae008a104c209004508be1658022807b00f401141ff83fe008a0aac155004507a60f4802283f307e4011422d93e6008a08dc11b004508a64cd8022823304640114221876a008a10cc8af0045016e02d8022842f0a6c4f241af835e008a109ca95004508465cc8022841f093401142018516008a0fdca6700450706545802280e701cc01141bb854e008a03ac075004506c61478022834b0c0c011417d853608e20bdc2bb004501de03b802282f3177c01141638462008a0a6c2290045052e1168022828f08d40114143845e008a090c3cd1a99045e040823a82270a340114101856e008a04ac14b016e053200ec24b11a2087c3b486df0dd61b1c51b801d012903be4af8143036207d411a85df055a09bc07740df95ca02c632c80b0817f09941ff40b180061fc2050c96b0045025e04b8648811712242b181c08073026444181d7011602c405080390ed902ae188817a8137005c0068015081d024e45281130086092c55b86bf0ea61dcc0dd822101262324055817902de058c18d8715041e27b42b582df112e109c32c8147013502ae55b86bf04960b944678bf704d21da4430820b0dd60efc08b4093849608840dd85cd16a2058c17285f0810b00ac3f8404d924e0862014c29b0a2a25ac02680810156249c0428235005233341338281050a173430d81010c7616fc5d48cd50f1e08cc3e14085924e129c1a78093010902ae4b580bf15462cf406f404d834a048402680bf0156184a026c96b009a2a8c0be834f046a037a090c96b094e249c4a3812107b6024a090c94702410696201840105160694100894703f60486090892712d602141ed834e810b03fc260808483f703f40fd42018802100c14581a512d601a405f8aa303f603e406fc267050a037a0fdc34f056205fa008c08702960044218861683c314a45b741d5852a008a0d5c5250c7504ae1e481a103562212082cac5020a000c42a4105954e0f844ab8081020a21444308c951042092c2e688d118ba1d8428a852512e2217c2cf8415025506a62f8865105be051e1d883fe820b184c4cf88650102218430d85cd022a1d4c3c7859f0c76105428a852517e2217a03dc40108062a040d482d10069009e2e686210c6e0f8412f802700f60414352878f0f2e23b449887370ca2069c0e183c5012101ee12f802700460c0c2e6862107c205a403d809d06260c1c3c7879711da24c41d9873703c101ee12f83e1004e07540118303013a051c10585cd0c4201ec3c7863b0a4a2a7c42f407b91da24c42d5807b047e218413a8277086604520a3c621192e318c1c887530eae215c47689310eee078204ec081028d01ee0da826c804f17343108395010603b403d8c7f01ea2c343dd82c907820f14109809d004e094a0eac8070b9a0c1c3cb87370f1e24c4376839106261ebc1f0825f03aa04940d3809083c3070c0fb81a70b52337c04884270e2a078200fc627003d079e278861283a7002441341498ae617ba013c6bb02dd007600e802704d502462f880910bdd051e0268402823f13a450e41078d4a0396239878e818f1a342f885ef058e024604e81d080d70c1c3464053818e041c18a861c8047051c072811f109e014c40280230a2a149442480fd1492212a011c0e5109e051c08f80530b9a2014011883b0c3601ac42087b70c761e3c3ca879912621cbc3ab874d02922e541928a25068e0d24424820b018a137405c8091128a2cb45c1414981ca213c0a380530c36173431d878f11da2014011883b190e0522029c053004620ec3c788ed10962fac0a4c8d1103d014e08f80e5109e14ac30d8052828f091c41c8023107603944278135849623c45fe402381ca213c08f81d3028e212409a852502921f2c3e1802319710526072884f11ce051c424861b023e26fc0a4832100d604b40a3813503a60d1c4df803701ca213c4028103072e02dc4d887c2828f074c072884f03ce0c841a389bf144a051c40281fb07460e5c4d1883e83cf074c072884f10721f2c4f287c31972008c0e980e51072279442783a9100a1f2c3e1823d197218e45f28b03047e1d842d541d381ca213c0e9884903ce16fc41c8a9f02c2207a0f3c1d310920394427811f100a14ac072884f153e207c63f8bf904c231720e9c0e5109e186c08f85250c7e212c3c784e70229071e1258a4c828f249c07f86fc81cb18dc07288e6824300bc309411f972e04d2035c1e700d6079c072861b0fd204844248525023e2d3c40f414383ea06c42368210826714ec4ef41218fd204cc3f480e5023e048407b88388283186c352878f126223b463f81f705ee0702090c81f02421d4c5fe41218242) (ReplayFast.packedGroup 6 0x21404a40998b6e0b7c63f402388be0264087802280930124004804b016b020c08240858132019a024c0030092226a025c003025a021405a800b0ba2012c30d81ab0f1e1e543cb88ed12621d5c39b85a10bde193c32881c30146030466f85f1013f0a742b183e68097002c4c4803f106d01260408a0e8013027c05e8003025a002404f80b70092032c4344049813e012c06d88790092232206dc65911ed02de1888bbf0086007204fc04b000631a40c240098096000c00481d31135002604f8659140e0024419409f809620dc641804b9a8a18dc001804b016e00ac44a885501ca027c078809903ae132c20a80030056215430d85cd183e1e3c3ca879711da24c43ab87370b4e036a072c0030056215430d863708be173460f878f0f2a1e5c47689310eae1cdc0b080db800600ac42a87c70c9e194450580c101a7066c04840cb8092225a05bc04b01020732025c04b11ee0614025c637145602dc06587c301ca000c069804b10e6097c3ea861b0b9a036c3c787950f2e23b449887570e6e193c50588cf0ac60242072c637145602dc06587c301a620c407185cd01b5038e3ca875717f9036e30d86a5032e18ec1d380670a2a07640b940d3820a002c415895f00ce082c15540cb816e032c082800b08422e7441840cb8c6e28ac1998027016e20c401c80b70faa050205ec0f7020902de30d85cd016e167c3a9875712621e543bb864f029218ea05bc5cd0c36105405b863b18ba1e3c3cb8799189e011447689310e6e1d342d4864f0ca217bc2f884270af61c545eb40b78a2a14ac26580f100cd02860e28c250279023e1d4853101ba08aa03cc7c3043e0baa033c06715a62062033c067103a196403c406780ce041400583f1007e200a033c61b0c6e023c1f887b11006325c09a8067150a028440440b5810e0182050ccb9079a0ca44d88d4b016a048c4f4408f87e2200c40e845f02c10226040806880f3000c406406787520e9c542825f026a046c404404f843e32fa026c02f19d100e61c883950053002c082401f81b22c4c023821f03c5002e065800b0142007c07980e3009d007e00f800b15c9007e014800b009a007c01c80670c4e1f0c0ff80ee80cf00e4005806700522b4c09680a10196023c2d880890162082c4af87c3016e1e9439480790b5502de0da887481631684169875305be24c459183fe811f286c0144039803e013400589f515a604b405080cb0c2216c401c80890a4a317403cc875049620ca033c5c1009a002c4fa812d0142032c2e6806700f200e4308407980162b4c09680a1019619143028211011221d2033c5cd0b82002c56988c9023a19143e18605042211f441940298016000c009cad3112d002e065804d0016004c001802900f20c8457d834715ea08640a3876d016e2c02014c04d0006002c065801f014200a44398c6918fa0c84578861b102e051c29585cd0eca18ec05b878f06c226c449883b1095d00a632c808f00160ccc014887904da186c033895f068e1f0c43a8609170a0b5c3c74067803e149426e80cb018a034a014c659009a0284014808f0026032c00f832115e208640a380b10ef202dc4d888bb00cd02c610580c50153149426e8c70811f004c026800b003e1fb43fd80b11002186c0a24079800621a2009c12d0026196407240138016032c071801310f2036c57840138016032c07981a3009a007c1a380a10416023c104400b8196013400f800b00261f0c4af80a10416051c5a28003010a196403c896304121de4047c61b011d01e6400877100f2186c2e680bd015218ea009c00b0026039600180848027004c00580cb009a19640508b4501ca08244b18779081e09fc39d8b850f1e1d3c49884eb152606e2072c0cb01422d1402687710ff620043f280bd0c362e14054c78f05ae1ff2009c00b0196013407c80f30fca1fec058880104662e12005c0130152051c4af87c30006002c44b8beb0325002e00f80e70196004c0548147001604b40628659068e039426e88c90a4a173461e87a10369039630484e70c2a00e429286210b9a039431d40e7809a032c00980a901f2205c0a3801f04060f841a38c690b9a1824295861b0c761e3c16b88c08027032c026801f064e039c009881704060f841a38c690b9a050c295861b0c7606344184013803e13740658327018a004c292834701a7082c6384013803e137400180cb01ce02f419380c50026203429381bd0422209c44b84e7160a1d9c4684013802604b4065865900722b7a054c12d06a20284207827f0e9e139c05440cb844608a4675834f06921f0c0a383270e7211f40d1408f8a4a0c22026c08f0142013407f8147069d023e0478659005e251c065853b0a9631b2065c08f0cb202844938947041e1d3a047c0d3028e052c04780eb0052249c06540eb8006007c515818e81a7257c4b680d300520d1c493834f0c1203fc065c0cb09c21d3a069c96d0006034c30483270eda062c44b40d3869603fc07582b4811f051c0a581ee80f331d44004011840206b400840399002098c056401f803e01a2017c62b0459007e040801f0f860c8c001802f01a62252017c0330102000c44d84a70c36007c3e1802b064633ac1a3813f006e173440681030a6202f444b863b00f2039200fc003011e0da404080330056226c0d7886915f62ecc406801f170a1e3c44b80790c36))) (q (q (ReplayFast.packedGroup 6 0x1e543ab878f126223b430d85d118c6193c46785f10bde337c04f4065800600cc0328088812f000c044803280cb025c032803f001d01962d8896f00ca000c50d803280cb02b463c80650691025e0828093844a174408585a108de1224243875305c223b449885a90386028c66f8427011b1c4c38b81910312188c2b1864e8117100c1ff80810075020e030837880fb173410f897280e71d742d040278622092c038830d038e04bc0498483093213840134071946e2adc36a403180620c2a037c02f0c8a33bc323803100d6033467f801f0615018e001803280ab018c02a4013865e004a035c1d5010e020410080be80cb0c9c550405b80e601d401d82130ef20cc402f82e880af017c3bc400183ea000202ac08d03760de2028c673052101262e6863d0c7607840f68307010617bc244857d0afe012434d875318c6167c010c339004204f2024c5f111d223b417685ab05f6093c36986c9179e0642019cc85006500f63c7879711da24c439b88cf0c9e034c32840338002226c2e6807d10aa1f1c4138bdb0ea61d5c49887950eee186c09a806a802706c402b80650701000603e8855000201f442a80130b62209a012c1b50f521e943758729026217a2009c0130406087c3e3805500a21abc36b897100f2168450585a3023a18bc2e085cf082a081c0198049007a04cc4da851500121fc40688c3b037a0d04187831500b6106c0a7802502d9015602a8bdb0eae1ddc3ae86df0ea624c44768013040601ec10f87c7007a00fc3c181c9040e00cc28485ef018a022c1a085fb0c9d00f610f825f0026080c324864b0c062d7c10384c509862674235803f00790156009820300f6087c12f85c10ba21924325860316be081c262806d133a00f6037803c80a31dd43608761043e004c101888d0f8e16a42d588d1084a09141248071001217042e185cf0fe2034404c85f514a62da4242805100aa13c421a8415083a168c5af875d11ba1b7c61d83410cce077c04b85fb0bfa05bc0a985610a36141a04cc76111a200243f880710b9e170c2e087a10e8e22343e385ed0132047444980330a2a06f46708584813322343e3887b00f20c4c3138aa90daa1e0432783c50a0201fa038c0090fe203443ba87a1043e1f1c5ed875d0dbe0bac0b583408027026403885cd1136129c03e88550276004a038c07d10aa01c441380d9043e02946908340814b01c4413807d10aa087c3e385fb06260c4404ec5a10ea61d5c49887770d1901c62d8807d10aa129c04e889b027601c204ec09d00fa215444687c70c6e14942e6861b145618ec4ae878f0f2a1e5c3cc87f111d224c439787570e6e1d3406c84dd183a030c12c8b29128a02e4671821701760bb40638650813b22dc4c3409980121fc203ec07d001502561e080ec811f05a40b2406782fe019a046c18300cd021e0e7806680e701cc033407580ea019a042c0fb00cd02060ee806680f7153c033407781d2019a036c07700cd01a62a8806680cb057c033406382b6019a030c17500cd017e0ae806680b30c4c08840218042016202ec4dd03d5015e19781e88097000c63440498a96015a021c043008a29343df4041830e019a01bc18100cd00c629f8066805707e40b18100804f306435f401b82c6088200cc0fd00cd003e013800b00561f0c0078325068e082c00c8837072a2fe200cc659001e0c941a3820b0035003e00788370032082c32c801b80561f0c313800b0ba202c200cc00f106e0d1c578834f061e0c9c4118739003603e4033802b0f86002c1e086590c4e17443d988290062006437886ef0e6e1e840d4403180160bc43e2400f80561f0c00487e7001e20c400587b310520e540f2878f0f361bb43598031068e2bc41a7830f064e208c06287390782006c07c806d00ce14c40a8805d02e100c6005802b0f860e54046402b801633ac4af803702fa257c1058ceb018a0c8c004800f10622bd40fe802b006220dc0ac862f021100c6007883119d603144af820b0056002c2e8861b016100ae00487e70cb202040548836801f002c253800f06d20c8c14383470056082c00188270cb20aac41b400f8f86079c005803105de209c49382f105c203dc3f38659010220dc1ca8c1f0f361acc020834f06921824192800f098e138441940418f6620a406280fd01fe019c39c81bd0a5607c40ab4031801600c441b839518fd00c600188270cb200ae4a38832804f000c4134011806601a2004c009094e000c0088a1f027619640158104803b0b1c2f840118012000c02581050022007430d85cd03561e3c3ca879711da24c43ab873714162ff40e1864f0ca217bc2f885630047030424481d0803b002400e804b020a09c401f846f047e20dc16f85b104f9007600e894b130d00764b38009143e183441b800311361f840258105094e04b400e8879025a23240df8023065a284412d805f058607641fd811f12fa0b5453980310201008e03180408023000c043801100c2226a008c0490012012c0828023010205543e18027010205543e1803906261734183878f0dda24c409281a70f2e1cdc052800900ca019c117809d080201ec00840658b9a000c047821f0f660242011c0090092021c02581050006008c60f87950eae019443480e117fa209a032cc1f0f361b7c043800900060c4448288270b62019404c820b029a058c1a1828301ba) (ReplayFast.packedGroup 6 0x240088019002b19645e9802f0036005c006809b002a07bc120874e8037018c00881790a96280a00cc0970006000400880190112017430d81970b9a00f200cc00100a2004e54f88368003018c00f8011000210244508013115a17342d488ef014d004e03d865914062f4c08c820f005e05e4003c0150809000600880070002196403540058cb200da000c00700620044009800100320332000c03f000e00c4008800100261704005810507820c4c04b8aa904ba1ea424486df0dd6086c00240198cb22f4a009c007006201ec501400180f60f8400087c2800f025c008801b001604146418837043e00640088007003e006c462800b020a320c41b821f0b82004c3e184f10c4e0c4c4648499022a1b543a983410b46031420a8ca48027035c00981c10339004e06b80128037006c30d800706a20f84008800b020a17345fe8059008d006e04b861b07c200442e6801b0c761e3c3cb879911da24c439b874d189e19442f781c30be20964011401b800e173404b861b007e314404b85290022002c2e681050c36007c00d864f17461ea43d084890afe19e44b888f90b42167c0108c1e8037004404b800b0b9a041430d85730aea17bc58680690efe00e43e18679165626c2009c05b0076010402a802d036205ea003c03f0096009c0038879106e004c3e188c909c2126401240138022069402d808b03f600b4009808701020fe401a81130036015c1bc4013802206940fd801307fa019c0ce83d100be0dd40158280800f004401f804b004e002c082802910461734003886707220c1c5fc801d81ea31fc3cd8227058a1b7c0294007802206941b4808b000e0074021808701020fe401a811306f2018402f801b0edd010e2e6861b00260ff428a83b1025100a6008803f004e002c08283e10052010c18e81c28053173404b861b003e004401e8c1f0c7601243b9877f0eea23b4498867912e216ac328864f18c60d4c2b88575067204da013c03f0096004401488790016009c0824029802200a430d83e1043e04d43df85cd00fa016403b85a08077021c0408201007600d4089808302f5004e00884f10025012e00f809700221f5443988c5001e186c00581050b9a087c188807d036e083452e85190a52012c02780d5146e30ec37186c10f4201d40d9812b048604bc241404b812e1b5436d893111ba072c5968190807f012c0048801003e1fec01f8a9f0fcd00fe008800b020a186c10f8c97007200fa037c0090ff5012e00480de806318dc00f801100961e2c017803080bb00243d5403f8c3600440058105003e1fec3fe80af09c2126452484c70a2a1054059403380121fb200fc097010a00fc008800b020a087c001803300de149c06e809309ba24642f3840708321b8c34e87470f422b6c128810d033201cc3e1805d1362007a039c38f034e059c21680ce80bb000c0198659012e024c26e8085007e00440058105123201bc0de821f0a4e03742f387471872101c34e8adb027209440cc805d0f421dd43e1811d00e617c436f82e5178e28dc0ed406f812e021401f80110016041410f8003006601bc03586590fc222b404684dd01b2246420b807f06260d0436a86dd0db624c4351867711ba025203fc097011a1374042803f0022002c08289190832105c06c8003006601bc0358659115a1f841a8821f0f8632e44d8823f021a026403f86230b86027203fc1770f9a0d0436286dd00fe1a8c3bd4099812e021401f80110016041404680d909ba087c31285170bce1e84669408d8022000c019806f00d61964046406f812e129c042803f0022002c082821f012604b426e80d91232101c20b801f00de0c4c1a086d50dba1b6c47489310d4619dc46e8043012b069c0fb8adb16522cb40cf406f800600cc32c8011001604143e1862f00dd007e042803f0022002c082801f10f1024e0018033011a196450f80de811b0214044c0091001021604280110016041404b861b0b9a038c0d54085894e003c04b40778ea624c4346405580aa0802036c0110015016e036805a80eb077c3318bc1164a0bdc0d040478ea61d5c0ca89310eee011c346403794062f4c06640139146004c01b40518752014411b40378082132c01b807500be0a2202dcc4300b500b603b80850ef1007603b80850edd003e004803f0c36007400788290f6620c43f385cd020a06ac26e80d90f1e1e6c3cb81271716233449886790e6e089c10a84170926125401680a103be22ac5e082c7164901a62e685ef161a1dd419c8b02803b00440058009007e041414b85cd0c3626ac0d584dd01b21e3c3cd87950f2e2e2c46689310cf21d5c39b8407082e124c24a8139005a028405d801d0ca100fe0018033007e286441b403f9906000c17f8032806301a401840198b420b4c3a9875711da24c43bb85a90146070c6178cdf0bde109c243848901190046008861b00320eac35287970e6e1e543ab878f126223b400180330ba216d464b8c7f0c9e070c5058b0d014632d42cf82f1053a041422b86b7001e2b7408b4011807e0042032c04b13e90046001803300ca045c008883680cb000c0198093020a003c5f585b118a5006600180330112019430d80030066026404f8105003226fc38f80950439026601f8065016a003c5f588c10c36174429281ab18ba2e4402288a5013221d204fc225074e325a04cc7970e6e)) (q (ReplayFast.packedGroup 3 0x2241d48bf8800b001400180110016041400988c90026097c00080190f8601e431381150da90066031800101ae0ca465c812101922a446a58633011e0de2009c21f000207cc04b40038022002c08280030002025c00a80130c3614ac1d4819718fe03d42e6878f0f2e1e6402282c5189e24c439b874d04b2024200ac0630022196400d8bd3005e251c6364005803e00140008011001604144398097001e087c0558064800b00040368105002a00cc00288790752058400c400580c6004432c804d0009006600080970752065c00e81f2802b01b408280630022002400c80150002025c10f80ab10020344038401980c6) (ReplayFast.packedGroup 2 0x8801f00c6000445080030cb2006c5e9802f002e003400340038002007c45080090fe600440058105115a004c001400180c6007c0008005118a28e44cf40058022007c000800b020a025c007801300dd000600a801100160414001821f000213c400240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296214 : (runProg 6 (evenMask 217) (s2296214,get4 s2296214 0) p2296214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  intro h28 h43 h50 h51 h56 h58 h60 h63 h64 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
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
  have u115 := (R u51 Z2594 51)
  have u52 := (R u56 (R u51 (R u50 Z2648 50) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2296214 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3958,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z847 65),(R (R Z1655 u92 92) u94 94),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z320 71),Z4054,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u101 (R u71 Z1999 71) 101),Z3372⟩,⟨Z487,Z1213,(R u37 Z2287 37),Z3615⟩,⟨(R Z701 u94 94),(R Z1498 u94 94),Z2453,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z880 50),Z1756,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z361 71),Z4085,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1098,(R u121 Z2106 121),Z3436⟩,⟨Z529,(R u121 Z1265 121),Z2339,Z3670⟩,⟨(R u71 Z740 71),Z1515,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z918,(R u101 Z1889 101),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z430 65),(R Z4132 u43 43),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1129,Z2156,Z3509⟩,⟨Z577,(R (R Z1312 u28 28) u58 58),Z2367,Z3749⟩,⟨Z774,(R u63 Z1566 63),Z2753,Z3906⟩⟩,⟨⟨⟨Z184,(R Z4026 u43 43),Z184,Z184⟩,Z971,(R u37 Z1913 37),Z3318⟩,⟨Z467,(R u56 Z1186 56),(R u124 Z2252 124),Z3572⟩,⟨Z637,(R (R Z1390 u92 92) u123 123),Z2386,Z3786⟩,⟨Z800,Z1606,(R (R Z2800 u114 114) u120 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z859,(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z330 71),Z4058,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1041,(R u56 Z2031 56),Z3384⟩,⟨Z491,Z1225,(R u101 Z2304 101),Z3619⟩,⟨Z705,Z1503,(R Z2461 u64 64),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,(R Z1817 u115 115),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1106,Z2121,Z3445⟩,⟨Z541,(R u121 Z1274 121),Z2343,Z3703⟩,⟨(R u71 Z748 71),Z1519,(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u55 55) u59 59),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u51 Z924 51),(R u101 Z1895 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z444,(R Z4145 u43 43),Z444,Z444⟩,(R u7 Z1146 7),(R Z2168 u122 122),Z3519⟩,⟨(R Z596 u92 92),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2371,Z3760⟩,⟨Z778,(R u63 Z1572 63),(R u50 Z2760 50),Z3910⟩⟩,⟨⟨⟨Z261,Z4035,Z261,Z261⟩,(R (R Z992 u28 28) u52 52),(R u101 Z1937 101),Z3323⟩,⟨Z473,Z1193,(R u100 Z2258 100),Z3578⟩,⟨Z652,Z1447,Z2421,Z3792⟩,⟨Z807,Z1620,(R (R (R Z2853 u115 115) u120 120) u127 127),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,(R u101 (R u65 Z1703 65) 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z334,Z4068,Z334,Z334⟩,Z1058,Z2064,Z3395⟩,⟨Z496,(R u57 Z1239 57),(R u101 Z2320 101),Z3642⟩,⟨(R u7 Z714 7),Z1507,Z2484,Z3874⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,Z902,(R u100 Z1863 100),(R u121 Z3149 121)⟩,⟨⟨(R u1 Z389 1),Z4114,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1114,Z2132,Z3454⟩,⟨Z555,(R u121 Z1280 121),Z2348,Z3712⟩,⟨Z761,Z1553,(R u124 (R u100 Z2693 100) 124),Z3898⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R u51 Z935 51),(R u101 Z1901 101),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨Z452,(R u71 Z1163 71),(R Z2217 u123 123),Z3545⟩,⟨Z602,Z1341,Z2375,Z3764⟩,⟨Z788,Z1582,(R u56 (R u50 Z2766 50) 56),Z3918⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4040,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1002,(R u101 Z1941 101),Z3331⟩,⟨Z479,(R u56 Z1198 56),(R u124 (R u100 Z2263 100) 124),Z3594⟩,⟨Z678,Z1470,Z2436,Z3823⟩,⟨Z811,(R Z1630 u64 64),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3972 u43 43),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z876,(R u50 Z1732 50),Z3105⟩,⟨⟨(R u7 Z342 7),Z4072,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1075 u69 69),(R u121 Z2093 121),Z3430⟩,⟨Z520,(R u57 Z1248 57),Z2332,Z3661⟩,⟨(R u7 Z723 7),Z1511,(R u121 Z2532 121),Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z913 u114 114),(R u100 Z1868 100),Z3178⟩,⟨⟨(R u65 Z418 65),Z4118,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1124 u94 94),(R Z2143 u58 58),Z3500⟩,⟨(R Z570 u28 28),Z1305,Z2359,Z3738⟩,⟨Z769,(R u63 Z1560 63),(R u101 Z2732 101),Z3902⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4021,(R Z164 u36 36),(R Z164 u36 36)⟩,Z954,(R u37 Z1908 37),(R u124 Z3303 124)⟩,⟨Z456,(R u71 Z1172 71),(R Z2222 u123 123),Z3566⟩,⟨(R Z625 u5 5),(R (R Z1365 u28 28) u59 59),Z2379,Z3780⟩,⟨Z796,Z1591,(R u50 Z2770 50),(R Z3923 u43 43)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4048,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,(R u37 (R u7 Z1971 7) 37),Z3339⟩,⟨Z483,(R u56 Z1202 56),(R u124 Z2268 124),Z3604⟩,⟨Z685,(R Z1494 u94 94),Z2442,Z3829⟩,⟨(R Z833 u49 49),Z1642,(R u57 Z2924 57),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3960,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z849 65),(R (R Z1658 u92 92) u94 94),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u101 (R u71 Z2000 71) 101),Z3373⟩,⟨Z488,Z1219,(R u37 Z2291 37),Z3616⟩,⟨(R Z702 u94 94),Z1499,(R Z2458 u64 64),Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,Z881,(R Z1763 u114 114),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z362 71),Z4086,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1102,(R u121 Z2109 121),Z3437⟩,⟨Z535,(R u121 Z1268 121),Z2340,Z3689⟩,⟨(R u71 Z742 71),Z1516,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,(R u101 Z1890 101),Z3187⟩,⟨⟨Z436,Z4133,Z436,Z436⟩,(R u7 Z1132 7),(R Z2164 u122 122),Z3510⟩,⟨(R Z593 u92 92),(R Z1313 u58 58),Z2368,Z3757⟩,⟨Z775,(R u63 Z1568 63),(R u56 (R u50 Z2754 50) 56),Z3907⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4027,(R u100 Z185 100),(R u100 Z185 100)⟩,Z973,(R u101 Z1932 101),Z3319⟩,⟨Z469,Z1187,Z2253,Z3574⟩,⟨Z644,(R (R Z1391 u92 92) u123 123),(R u63 Z2392 63),Z3787⟩,⟨Z801,Z1608,(R (R Z2801 u114 114) u120 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z864,(R u37 (R u1 Z1677 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z331 71),Z4063,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1044 u5 5),(R Z2033 u36 36),Z3385⟩,⟨Z492,(R Z1231 u120 120),(R u101 Z2311 101),Z3620⟩,⟨(R u7 Z707 7),Z1504,Z2474,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z892,(R u100 Z1847 100),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1108,Z2122,Z3446⟩,⟨Z545,(R u121 Z1276 121),Z2345,Z3707⟩,⟨(R u71 Z749 71),Z1520,(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u55 55) u59 59),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4009 u43 43),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u51 Z926 51),(R u101 Z1896 101),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z446,Z4151,Z446,Z446⟩,(R Z1151 u55 55),(R Z2169 u122 122),Z3528⟩,⟨(R Z597 u92 92),(R (R Z1338 u92 92) u122 122),Z2372,Z3761⟩,⟨Z779,Z1574,Z2762,Z3912⟩⟩,⟨⟨⟨Z264,Z4036,Z264,Z264⟩,(R (R Z994 u28 28) u52 52),(R u101 Z1938 101),Z3324⟩,⟨Z476,(R u56 Z1195 56),(R u124 Z2259 124),Z3579⟩,⟨Z673,Z1449,(R Z2432 u127 127),Z3801⟩,⟨Z808,(R Z1627 u28 28),(R (R (R Z2857 u115 115) u120 120) u127 127),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z871 50),(R u101 (R u65 Z1704 65) 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z339 7),Z4069,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1064,(R u57 Z2070 57),Z3424⟩,⟨Z499,(R u57 Z1242 57),Z2325,Z3644⟩,⟨(R u7 Z716 7),Z1508,Z2485,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3991 u43 43),(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,(R u100 Z1864 100),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z395 1),Z4115,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1115,(R Z2138 u58 58),Z3458⟩,⟨Z564,Z1288,Z2349,Z3713⟩,⟨Z764,Z1554,Z2700,Z3899⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,Z938,(R u101 (R Z1904 u69 69) 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z453,(R u71 Z1165 71),(R Z2219 u123 123),Z3546⟩,⟨Z603,Z1358,Z2376,Z3775⟩,⟨Z790,Z1584,(R u56 Z2767 56),Z3920⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,Z1003,Z1957,Z3333⟩,⟨Z480,Z1199,(R u124 Z2265 124),Z3596⟩,⟨Z679,Z1473,Z2437,Z3826⟩,⟨(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3973,Z35,Z35⟩,(R u50 Z877 50),(R Z1734 u36 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z343 7),Z4077,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1076,(R u121 Z2096 121),Z3432⟩,⟨Z522,(R u57 Z1250 57),Z2333,Z3663⟩,⟨(R u7 Z725 7),Z1512,(R (R Z2537 u114 114) u115 115),Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z914 u114 114),(R u100 Z1869 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4119,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1126 u94 94),Z2148,Z3501⟩,⟨(R Z571 u28 28),(R Z1309 u28 28),Z2361,Z3739⟩,⟨Z770,(R u63 Z1562 63),(R u101 Z2736 101),Z3903⟩⟩,⟨⟨⟨Z178,Z4023,Z178,Z178⟩,(R Z966 u115 115),(R u37 Z1910 37),(R u124 Z3309 124)⟩,⟨Z457,(R u71 Z1175 71),Z2223,Z3568⟩,⟨Z628,(R (R Z1366 u28 28) u59 59),Z2381,Z3782⟩,⟨Z797,(R Z1603 u127 127),(R u50 Z2771 50),(R Z3924 u43 43)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4050,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1020 u92 92),(R u37 (R u7 Z1973 7) 37),Z3351⟩,⟨Z484,Z1203,(R u124 (R u100 Z2269 100) 124),Z3610⟩,⟨Z689,(R Z1495 u94 94),Z2444,Z3830⟩,⟨(R u65 Z840 65),Z1652,(R u57 Z2925 57),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z853 65),Z1659,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z327 71),Z4056,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1027,Z2011,Z3375⟩,⟨Z489,Z1220,(R u37 Z2296 37),Z3617⟩,⟨(R Z703 u94 94),Z1501,(R Z2459 u64 64),Z3839⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3983,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 Z882 50),Z1765,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z363 71),(R Z4087 u43 43),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1103,Z2112,Z3439⟩,⟨Z538,(R u121 Z1270 121),Z2341,Z3691⟩,⟨(R u71 Z745 71),Z1517,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u51 Z921 51),(R u101 Z1891 101),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z440,Z4138,Z440,Z440⟩,(R u7 Z1135 7),(R Z2166 u122 122),Z3512⟩,⟨Z594,(R (R Z1314 u28 28) u58 58),Z2369,Z3758⟩,⟨Z776,(R u63 Z1569 63),(R u56 Z2755 56),Z3908⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4032,(R u100 Z187 100),(R u100 Z187 100)⟩,Z982,(R u101 Z1933 101),Z3321⟩,⟨Z470,(R u56 Z1189 56),(R u124 Z2255 124),Z3575⟩,⟨(R Z647 u69 69),(R (R Z1392 u92 92) u123 123),(R u63 Z2398 63),Z3789⟩,⟨Z802,Z1609,(R (R Z2802 u114 114) u120 120),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z866,(R u101 (R u65 Z1692 65) 101),(R u124 Z3095 124)⟩,⟨⟨(R u71 Z332 71),Z4065,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1051,(R u100 Z2055 100),Z3386⟩,⟨Z493,(R Z1233 u120 120),(R u101 Z2313 101),Z3632⟩,⟨(R u7 Z710 7),Z1505,Z2477,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,(R u100 Z1848 100),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z370 71),Z4099,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1109,Z2124,Z3449⟩,⟨Z546,(R u121 Z1277 121),Z2346,Z3708⟩,⟨(R u71 Z751 71),Z1524,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z928,(R u101 Z1898 101),(R u63 Z3227 63)⟩,⟨Z450,(R u71 Z1158 71),Z2211,Z3531⟩,⟨(R Z598 u92 92),(R (R Z1339 u94 94) u122 122),Z2373,Z3762⟩,⟨Z780,Z1580,(R u56 (R u50 Z2764 50) 56),Z3913⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4037,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z995 u28 28) u52 52),(R u101 Z1939 101),Z3327⟩,⟨Z477,Z1196,(R u100 Z2260 100),Z3589⟩,⟨Z674,Z1468,(R Z2434 u127 127),Z3803⟩,⟨Z809,(R (R Z1628 u28 28) u64 64),(R u56 Z2875 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z873 50),Z1712,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u7 Z340 7),Z4070,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1067,(R u57 Z2074 57),Z3425⟩,⟨(R Z515 u43 43),(R u57 Z1244 57),Z2329,Z3645⟩,⟨(R u7 Z720 7),Z1509,Z2486,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,(R u100 Z1866 100),(R Z3155 u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z4116 u43 43),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1121,(R Z2140 u58 58),Z3469⟩,⟨(R Z567 u28 28),Z1293,Z2353,Z3715⟩,⟨Z765,Z1556,(R u37 Z2710 37),Z3900⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,Z945,Z1905,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64)⟩,⟨Z454,(R u71 Z1167 71),(R Z2220 u123 123),Z3563⟩,⟨Z605,(R (R Z1363 u28 28) u59 59),Z2377,Z3776⟩,⟨Z791,Z1585,(R u56 Z2768 56),Z3921⟩⟩,⟨⟨⟨Z290,(R Z4042 u43 43),Z290,Z290⟩,(R Z1017 u92 92),Z1958,Z3335⟩,⟨Z481,(R u56 Z1200 56),(R u124 (R u100 Z2266 100) 124),Z3601⟩,⟨Z680,Z1487,Z2439,Z3827⟩,⟨(R u1 Z817 1),(R (R Z1632 u28 28) u64 64),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3978,(R u1 Z37 1),(R u1 Z37 1)⟩,Z878,(R u100 Z1749 100),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z344 7),Z4082,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1077,(R u121 Z2100 121),Z3433⟩,⟨Z523,(R u57 Z1251 57),Z2335,Z3665⟩,⟨(R u71 Z736 71),Z1513,(R u50 Z2560 50),Z3880⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,(R Z916 u114 114),(R u100 Z1870 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1127 u94 94),Z2150,Z3506⟩,⟨(R Z572 u28 28),(R (R Z1310 u28 28) u58 58),Z2362,Z3745⟩,⟨Z771,(R u63 Z1563 63),(R u101 Z2745 101),Z3904⟩⟩,⟨⟨⟨Z181,Z4024,Z181,Z181⟩,(R Z968 u115 115),(R u37 Z1911 37),(R (R Z3314 u120 120) u127 127)⟩,⟨Z459,Z1177,Z2236,Z3569⟩,⟨Z631,Z1378,Z2382,Z3783⟩,⟨Z798,(R Z1604 u127 127),Z2788,Z3925⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1021 u92 92),(R u101 (R u71 Z1988 71) 101),Z3352⟩,⟨Z485,Z1209,Z2276,Z3613⟩,⟨Z691,(R Z1496 u94 94),Z2446,Z3831⟩,⟨(R u65 Z843 65),(R (R Z1653 u92 92) u94 94),(R u57 Z2928 57),(R Z3952 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3962,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z856 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z328 71),(R Z4057 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1028,(R u56 Z2025 56),Z3382⟩,⟨Z490,Z1222,Z2299,Z3618⟩,⟨(R Z704 u94 94),Z1502,(R Z2460 u64 64),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z884 50),(R (R Z1787 u36 36) u43 43),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z365 71),(R Z4088 u43 43),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1105,Z2117,Z3443⟩,⟨Z540,(R u121 Z1271 121),Z2342,Z3696⟩,⟨(R u71 Z746 71),Z1518,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z922,(R u101 Z1892 101),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z443,(R Z4140 u43 43),Z443,Z443⟩,(R u7 Z1137 7),(R Z2167 u122 122),Z3515⟩,⟨(R Z595 u92 92),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2370,Z3759⟩,⟨Z777,(R u63 Z1571 63),(R u50 Z2758 50),Z3909⟩⟩,⟨⟨⟨Z247,Z4034,Z247,Z247⟩,(R Z991 u28 28),(R u101 Z1934 101),Z3322⟩,⟨Z472,(R u56 Z1191 56),(R u124 (R u100 Z2257 100) 124),Z3577⟩,⟨(R Z651 u69 69),(R Z1393 u123 123),(R Z2404 u43 43),Z3791⟩,⟨Z803,Z1614,(R (R Z2805 u114 114) u120 120),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z868 50),(R u101 (R u65 Z1698 65) 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4066,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1054,(R Z2061 u120 120),Z3390⟩,⟨Z494,Z1235,(R u101 Z2317 101),Z3633⟩,⟨(R u7 Z713 7),Z1506,Z2483,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z901,(R u100 Z1854 100),(R u121 Z3138 121)⟩,⟨⟨Z386,Z4100,Z386,Z386⟩,Z1112,Z2126,Z3452⟩,⟨Z548,(R u121 Z1279 121),Z2347,Z3710⟩,⟨Z758,Z1525,(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u51 Z932 51),(R u101 Z1899 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64)⟩,⟨Z451,(R u71 Z1161 71),Z2214,Z3540⟩,⟨Z599,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2374,Z3763⟩,⟨Z787,Z1581,(R u56 (R u50 Z2765 50) 56),Z3914⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4039,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z996 u28 28) u52 52),(R u101 Z1940 101),Z3328⟩,⟨Z478,(R u56 Z1197 56),(R u124 Z2261 124),Z3591⟩,⟨Z675,Z1469,Z2435,Z3806⟩,⟨Z810,(R (R Z1629 u28 28) u64 64),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3971,(R u65 Z33 65),(R u65 Z33 65)⟩,Z875,(R u50 Z1729 50),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R u7 Z341 7),(R Z4071 u43 43),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1072 u69 69),(R Z2086 u43 43),Z3427⟩,⟨(R Z519 u43 43),(R u57 Z1245 57),Z2330,Z3651⟩,⟨(R u7 Z722 7),Z1510,Z2487,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3997,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z912 u114 114),(R u100 Z1867 100),Z3158⟩,⟨⟨(R u65 Z415 65),(R Z4117 u43 43),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1123 u94 94),(R Z2141 u58 58),Z3486⟩,⟨(R Z569 u28 28),Z1296,Z2358,Z3733⟩,⟨Z768,(R u63 Z1557 63),(R (R Z2722 u49 49) u55 55),Z3901⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4020,(R Z163 u36 36),(R Z163 u36 36)⟩,Z948,(R u37 Z1906 37),(R u124 Z3302 124)⟩,⟨Z455,(R u71 Z1169 71),(R Z2221 u123 123),Z3564⟩,⟨(R Z621 u5 5),(R (R Z1364 u28 28) u59 59),Z2378,Z3778⟩,⟨Z795,Z1590,(R u56 Z2769 56),Z3922⟩⟩,⟨⟨⟨Z293,Z4043,Z293,Z293⟩,(R Z1018 u92 92),(R u37 (R u7 Z1962 7) 37),Z3337⟩,⟨Z482,(R u56 Z1201 56),(R u100 Z2267 100),Z3602⟩,⟨Z682,Z1488,Z2440,Z3828⟩,⟨(R u1 Z825 1),Z1641,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3980,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z879 50),(R u100 Z1753 100),(R u57 Z3111 57)⟩,⟨⟨Z360,Z4084,Z360,Z360⟩,Z1097,(R u121 Z2102 121),Z3434⟩,⟨Z525,(R u57 Z1253 57),Z2336,Z3666⟩,⟨(R u71 Z739 71),Z1514,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3881⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z917,(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4129,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1128 u94 94),Z2152,Z3508⟩,⟨Z576,(R (R Z1311 u28 28) u58 58),Z2365,Z3746⟩,⟨Z772,Z1564,Z2748,Z3905⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4025,(R u100 Z182 100),(R u100 Z182 100)⟩,Z970,(R u37 Z1912 37),Z3317⟩,⟨Z460,Z1182,(R u100 Z2251 100),Z3570⟩,⟨Z635,(R (R Z1389 u92 92) u123 123),(R u63 Z2385 63),Z3784⟩,⟨Z799,(R Z1605 u127 127),Z2799,Z3926⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4052,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1022 u92 92),(R u101 (R u71 Z1997 71) 101),Z3353⟩,⟨Z486,Z1210,(R u37 Z2278 37),Z3614⟩,⟨(R Z699 u94 94),(R Z1497 u94 94),Z2450,Z3832⟩,⟨(R u65 Z845 65),(R (R Z1654 u92 92) u94 94),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3953⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296214 ok2296214)
