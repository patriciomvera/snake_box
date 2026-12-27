import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506497) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 2031811) (lf 12013838499) (lf 12013838499)) (lf 1581121) (lf 7181475939)) (node (node (lf 918828892453707908) (lf 3178857) (lf 918828892453707908) (lf 918828892453707908)) (lf 22542605918217) (lf 972891882211803272) (lf 1941613)) (node (node (lf 99516071190661) (lf 2031751) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 51132995624981) (lf 16577781943)) (node (node (lf 10805813397) (lf 123156845821996) (lf 10805813397) (lf 10805813397)) (lf 855784546461073558) (lf 14967070875) (lf 3227925))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 55528088969221) (lf 15302516836) (lf 55528088969221) (lf 55528088969221)) (lf 1630403) (lf 59930162274341)) (node (node (lf 2214731789) (lf 3449251) (lf 2214731789) (lf 2214731789)) (lf 792726454291169416) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 2080579607) (lf 123155503644696) (lf 2080579607) (lf 2080579607)) (lf 106114751766673) (lf 972894631594852500) (lf 16980599003)) (node (node (lf 86441664369572614550798358) (lf 126455917625396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953542829) (lf 123709890977949) (lf 3522847))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 99517413499013) (lf 126459138850916) (lf 99517413499013) (lf 99517413499013)) (lf 125908377215173) (lf 61029942616135)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 1053944579064430763) (lf 15906611405) (lf 131407411994799)) (node (node (lf 18143619751945) (lf 14228357204) (lf 18143619751945) (lf 18143619751945)) (lf 12282405043) (lf 5973286937) (lf 210014908956734)) (node (node (lf 53328528744465) (lf 105565599039546) (lf 53328528744465) (lf 53328528744465)) (lf 16980025517) (lf 9298154428528259072156) (lf 3522857))) (node (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (lf 88858040197222780681601030) (lf 57729259970569) (lf 9076870067985174806694)) (node (node (lf 46732801122323) (lf 12886007872) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 14027432137) (lf 811059)) (node (node (lf 972861642219094152) (lf 116559507521576) (lf 972861642219094152) (lf 972861642219094152)) (lf 169328347742228) (lf 1008925627771322520) (lf 3514795)) (node (node (lf 123705863938193) (lf 13893107776) (lf 123705863938193) (lf 123705863938193)) (lf 34638576148527) (lf 12986944728738600517712) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 13893173320) (lf 1351717) (lf 1351717)) (lf 175926223028256) (lf 106993846205060452603936802)) (node (node (lf 647215) (lf 3162479) (lf 647215) (lf 647215)) (lf 57727649128457) (lf 876623) (lf 68726792429645)) (node (node (lf 117108525670533) (lf 92369177608216) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622121) (lf 51132995510293) (lf 16712122584)) (node (node (lf 8117288054694580748428) (lf 138550008840236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1107989974220062870) (lf 1810525) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 2031823) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412161093) (lf 13134568224772871192612)) (node (node (lf 3288604689) (lf 3391869) (lf 3288604689) (lf 3288604689)) (lf 1400875) (lf 7315529805) (lf 15906480301)) (node (node (lf 84022336846697872777953286) (lf 138548666662936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879653521) (lf 6375923735) (lf 1135045110511911098)) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (lf 12550840477) (lf 139103322218709) (lf 3522851))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840311429) (lf 61029808136231)) (node (node (lf 5570207763) (lf 1278087) (lf 5570207763) (lf 5570207763)) (lf 59926403964965) (lf 778319) (lf 16040730801)) (node (node (lf 10330573015638421454856) (lf 2031772) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550856883) (lf 53332287234073) (lf 3187075)) (node (node (lf 10625756950164884619280) (lf 12482895930) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1135012671697354924) (lf 6510338139) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 3375461) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 99135754527523827993837576) (lf 57731139051561)) (node (node (lf 46732801122309) (lf 13422878792) (lf 46732801122309) (lf 46732801122309)) (lf 7449468971) (lf 15101206673) (lf 2023651)) (node (node (lf 50031738740763) (lf 16644374568) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 6376104027) (lf 3293449)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 4228341791) (lf 123710025179345) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 29140078338083) (lf 126457259802696) (lf 29140078338083) (lf 29140078338083)) (lf 12953575601) (lf 15772475619)) (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (lf 10920940888539839889416) (lf 1695949) (lf 13429720636300764741676)) (node (node (lf 7822230220957885309074) (lf 102264782405656) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35737416572945) (lf 12544200348022960848916) (lf 1024123)) (node (node (lf 4228128799) (lf 12080144436) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957909018) (lf 53332555767885) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3375445) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499043) (lf 125358553464916) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715013) (lf 129757741859012)) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (lf 10994736874783114616866) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 100615985488019) (lf 12215091254) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 1540282755513368598) (lf 208915598884956)) (node (node (lf 14966579351) (lf 12214460470) (lf 14966579351) (lf 14966579351)) (lf 16980074653) (lf 139103322218653) (lf 3260711))) (node (node (node (lf 40134925950981) (lf 3318163) (lf 40134925950981) (lf 40134925950981)) (lf 8412526040113757855876) (lf 8412670172895966150788) (lf 13208364209916567142438)) (node (node (lf 10134659219) (lf 11543830572) (lf 10134659219) (lf 10134659219)) (lf 11068532857727317475340) (lf 1827023) (lf 130857723101360)) (node (node (lf 88520954929289) (lf 100066832859176) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 136903762026697) (lf 3260675)) (node (node (lf 123705863954589) (lf 125356808634426) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 6376087583) (lf 3457327))) (node (node (node (lf 6198790635083801870468) (lf 3506533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338427555) (lf 110514274869385) (lf 7315742819)) (node (node (lf 99516071190675) (lf 14228185172) (lf 99516071190675) (lf 99516071190675)) (lf 91277957943850287122169894) (lf 6107603027) (lf 2056403)) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973036711958) (lf 6107586587) (lf 3211535)) (node (node (lf 2617548835) (lf 13423370312) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 1013431976714764496) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3457353) (lf 1089541) (lf 1089541)) (node (lf 24741763391493) (lf 14228774996) (lf 24741763391493) (lf 24741763391493)) (lf 581699) (lf 57731139264581)) (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 92919941079177) (lf 1925327) (lf 15906726061)) (node (node (lf 17044108140563) (lf 109961363914776) (lf 17044108140563) (lf 17044108140563)) (lf 12953460911) (lf 121510599237781) (lf 1007723)) (node (node (lf 6375596059) (lf 13893009460) (lf 6375596059) (lf 6375596059)) (lf 12819325099) (lf 12839366271999406669900) (lf 3244315))) (node (node (node (lf 1105927) (lf 3490133) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 125359358771296) (lf 125905692598437) (lf 125905692598437)) (lf 97926681079912863791333380) (lf 1062975421309026468)) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (lf 129204227498147) (lf 15906513101) (lf 13503516619794991923246)) (node (node (lf 18143619768341) (lf 1597596) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 5973385289) (lf 8255299679)) (node (node (lf 35736342749209) (lf 125356540198966) (lf 35736342749209) (lf 35736342749209)) (lf 12953428125) (lf 139103053652125) (lf 3408169))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (lf 30239724216359) (lf 927851487757353094) (lf 1108016365720846502)) (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11611185293) (lf 44535388905489) (lf 1007715)) (node (node (lf 119307817394313) (lf 13087604776) (lf 119307817394313) (lf 119307817394313)) (lf 169328347856932) (lf 123709622395033) (lf 3350935)) (node (node (lf 88521223381137) (lf 12885450816) (lf 88521223381137) (lf 88521223381137)) (lf 35738356211743) (lf 122610177917086) (lf 3424565))) (node (node (node (lf 1207006482650996740) (lf 3424615) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8486285992611741450374) (lf 7969930299079227113608) (lf 7181459499)) (node (node (lf 117110136283283) (lf 15301927012) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 14698586323) (lf 1728691)) (node (node (lf 120407194820755) (lf 109962706092076) (lf 120407194820755) (lf 120407194820755)) (lf 105015642841255) (lf 16846135515) (lf 3326223)) (node (node (lf 6644097059) (lf 15301640259) (lf 6644097059) (lf 6644097059)) (lf 105015911309487) (lf 1013431976446263456) (lf 3375425))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 16912449603) (lf 11476983971) (lf 11476983971)) (lf 35738356162593) (lf 6778806307)) (node (node (lf 253969) (lf 3211625) (lf 253969) (lf 253969)) (lf 57727112241189) (lf 647245) (lf 68726792478821)) (node (node (lf 117108257235077) (lf 16912449543) (lf 117108257235077) (lf 117108257235077)) (lf 1450033) (lf 46734814781461) (lf 136356019617974)) (node (node (lf 14832378013) (lf 125355869110316) (lf 14832378013) (lf 14832378013)) (lf 1107989974220161190) (lf 14698569883) (lf 3211543))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338053) (lf 15435874383) (lf 29140078338053) (lf 29140078338053)) (lf 1728707) (lf 13134568226422340206660)) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (lf 92919873962120) (lf 1679437) (lf 15906676909)) (node (node (lf 3691192343) (lf 125354526933016) (lf 3691192343) (lf 3691192343)) (lf 12953460909) (lf 990909030104334484) (lf 16980598971)) (node (node (lf 10805829783) (lf 16644472884) (lf 10805829783) (lf 10805829783)) (lf 12953542813) (lf 139103053766869) (lf 3178785))) (node (node (node (lf 1122439) (lf 3473751) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 16644866148) (lf 125906229502117) (lf 125906229502117)) (lf 117111478853765) (lf 61029942616103)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 10330320810210796666888) (lf 15033663584) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 53332287332425) (lf 210014103650366)) (node (node (lf 53330676293657) (lf 12482797626) (lf 53330676293657) (lf 53330676293657)) (lf 16980025501) (lf 9298167940976408625308) (lf 3195179))) (node (node (node (lf 92919001325701) (lf 3260771) (lf 92919001325701) (lf 92919001325701)) (lf 88859811084653856798556166) (lf 57729796874249) (lf 57731273498697)) (node (node (lf 29138736029701) (lf 1105987) (lf 29138736029701) (lf 29138736029701)) (lf 4228259887) (lf 15101206733) (lf 679987)) (node (node (lf 972865490711134344) (lf 123156577386536) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148170917) (lf 1117012018828214424) (lf 3547567)) (node (node (lf 123708011454621) (lf 116561118134336) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148511) (lf 12986944728738600517664) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 24741763391523) (lf 116561655005256) (lf 24741763391523) (lf 24741763391523)) (lf 1441187619047604256) (lf 15504023779)) (node (node (lf 9961593105864873607174) (lf 3211631) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10920688686960707141640) (lf 876611) (lf 68726792429613)) (node (node (lf 117110136348821) (lf 94568200896536) (lf 117110136348821) (lf 117110136348821)) (lf 35737416605737) (lf 12544200349672429731908) (lf 16712122584)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (lf 9076653868811560468630) (lf 53332555817045) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552483) (lf 16912449615) (lf 95119098552483) (lf 95119098552483)) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (lf 32438747504683) (lf 6241755205) (lf 139104127590605)) (node (node (lf 87421443301523) (lf 11275567144) (lf 87421443301523) (lf 87421443301523)) (lf 12953460881) (lf 1540282755513466950) (lf 2072701)) (node (node (lf 12819095707) (lf 12214362166) (lf 12819095707) (lf 12819095707)) (lf 16980074677) (lf 123709890928797) (lf 3178789))) (node (node (node (lf 1122313) (lf 3244381) (lf 1122313) (lf 1122313)) (node (lf 8412526040113757855906) (lf 16913465468) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 125908377182341) (lf 13208364209916567371846)) (node (node (lf 1812127763) (lf 11274616839) (lf 1812127763) (lf 1812127763)) (lf 59926672416805) (lf 909391) (lf 15906513073)) (node (node (lf 10330573015638421438472) (lf 16912711804) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282388643) (lf 123709622493385) (lf 3195139)) (node (node (lf 10625756967207516225552) (lf 13893058618) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1135012671697289372) (lf 794719) (lf 3457325))) (node (node (node (lf 110511187435657) (lf 3391845) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 99135754527527676485877768) (lf 1621353597059760200)) (node (node (lf 10182981044251920580612) (lf 1105999) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 4228243495) (lf 8265082710607389065360) (lf 2023635)) (node (node (lf 1270064574955216914) (lf 138549740404776) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 34638307680279) (lf 6241869907) (lf 3178765)) (node (node (lf 123708011454609) (lf 16644571200) (lf 123708011454609) (lf 123708011454609)) (lf 4228309039) (lf 123709890961617) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 16644636744) (lf 55528357404707) (lf 55528357404707)) (lf 12953575585) (lf 15504007331)) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (lf 10920940892388331929608) (lf 1794253) (lf 13429788191944845393964)) (node (node (lf 7822230220957683957892) (lf 105563317338136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11215841098488869093392) (lf 12544200349672429617172) (lf 8389615723)) (node (node (lf 6375612447) (lf 13087703092) (lf 6375612447) (lf 6375612447)) (lf 11585104751532957843482) (lf 68725987057749) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3391829) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 126458065109076) (lf 125905692565667) (lf 125905692565667)) (lf 55531042086981) (lf 129757741858980)) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 10994736881380318601250) (lf 6241755149) (lf 1957999)) (node (node (lf 711652314142883974) (lf 12483526714) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 1540282755110715414) (lf 1711436586065690716)) (node (node (lf 14966841503) (lf 13893025846) (lf 14966841503) (lf 14966841503)) (lf 12953493677) (lf 139103053717709) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (lf 1368103) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 10403111059) (lf 12080021511) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786243596) (lf 1958095) (lf 130857723101360)) (node (node (lf 119307817394327) (lf 102265856147496) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 119311307448473) (lf 3285391)) (node (node (lf 106113677910169) (lf 126456320278586) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244527) (lf 778271) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875298467) (lf 119311039013061) (lf 7315742763)) (node (node (lf 117108257235091) (lf 15033171975) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 5704933395) (lf 2056371)) (node (node (lf 102814874558611) (lf 105564659515436) (lf 102814874558611) (lf 102814874558611)) (lf 1396146124410372118) (lf 104576584825608357357961242) (lf 3244303)) (node (node (lf 2885984291) (lf 14227767363) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3473723)))) (node (node (node (node (lf 872488965) (lf 3490121) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 15033172047) (lf 55528357437477) (lf 55528357437477)) (lf 680003) (lf 57731139264549)) (node (node (lf 927837191354318982) (lf 3506547) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318121824393) (lf 1794243) (lf 139104127639781)) (node (node (lf 30238247673875) (lf 10201194520) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 119311307415701) (lf 1007707)) (node (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (lf 12819325083) (lf 12839492374438441861196) (lf 3277083))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 99517145063557) (lf 126458870415456) (lf 99517145063557) (lf 99517145063557)) (lf 97926681115943859833552900) (lf 129757741613220)) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (lf 129205167038635) (lf 14832738501) (lf 16040943847)) (node (node (lf 13745439023113) (lf 13423050824) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 5973385241) (lf 7449862207)) (node (node (lf 53328528793625) (lf 126456051843126) (lf 53328528793625) (lf 53328528793625)) (lf 16980123821) (lf 8265136760400524181660) (lf 3424553))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 56628003282983) (lf 1035941177349128326) (lf 1071983720075411622)) (node (node (lf 1220629) (lf 12482723847) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 53331750363153) (lf 1007699)) (node (node (lf 720660063086346376) (lf 109962437656616) (lf 720660063086346376) (lf 720660063086346376)) (lf 169328347856916) (lf 136904298930329) (lf 3416479)) (node (node (lf 106113677893785) (lf 13087801408) (lf 106113677893785) (lf 106113677893785)) (lf 4362592311) (lf 1843297) (lf 3473717))) (node (node (node (lf 1207006484530044932) (lf 3457383) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8486322024707295297670) (lf 936859236700815496) (lf 16040960235)) (node (node (lf 86321931657349) (lf 15435874311) (lf 86321931657349) (lf 86321931657349)) (lf 12819226795) (lf 14295916691) (lf 1126035161941164210)) (node (node (lf 837756402579759250) (lf 11543371820) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 14832853147) (lf 3457297)) (node (node (lf 87650737709102135901454371) (lf 15302418532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911309471) (lf 1013430876934635680) (lf 3408193))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 16913031292) (lf 12013854883) (lf 12013854883)) (lf 1441187619047604256) (lf 7181492323)) (node (node (lf 647185) (lf 3244397) (lf 647185) (lf 647185)) (lf 57727649128487) (lf 876621) (lf 59930565189677)) (node (node (lf 117110136316053) (lf 16912539772) (lf 117110136316053) (lf 117110136316053)) (lf 26941189365801) (lf 51133264076869) (lf 16712122584)) (node (node (lf 10537312397) (lf 126455380754476) (lf 10537312397) (lf 10537312397)) (lf 1107989974220161174) (lf 16846119067) (lf 3227927))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 15436734566) (lf 55528894341157) (lf 55528894341157)) (lf 1859779) (lf 13134568226422340206628)) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (lf 96768366002312) (lf 5436448837) (lf 16980484301)) (node (node (lf 3691175955) (lf 126454038577176) (lf 3691175955) (lf 3691175955)) (lf 106114751733905) (lf 990910679573102740) (lf 16846250171)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 16980123835) (lf 121510733455517) (lf 3359011))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 138553766936676) (lf 125905692565637) (lf 125905692565637)) (lf 125907571875973) (lf 61029808365607)) (node (node (lf 1812111379) (lf 10201653272) (lf 1812111379) (lf 1812111379)) (lf 26941055131685) (lf 663631) (lf 16040960209)) (node (node (lf 10330573015638421454868) (lf 15302099044) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148170915) (lf 53332287332377) (lf 1720442135247568958)) (node (node (lf 53330676293649) (lf 13087752250) (lf 53330676293649) (lf 53330676293649)) (lf 16979959965) (lf 1826911) (lf 3244331))) (node (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (lf 88859811120685952352403462) (lf 99135754527527676485877828) (lf 57731273498665)) (node (node (lf 46730922074117) (lf 1597575) (lf 46730922074117) (lf 46730922074117)) (lf 7449485359) (lf 15101206729) (lf 1666398938913718322)) (node (node (lf 972865490711117960) (lf 125355600674856) (lf 972865490711117960) (lf 972865490711117960)) (lf 12148056213) (lf 1117015867454455960) (lf 3383707)) (node (node (lf 106113677861009) (lf 123158187999296) (lf 106113677861009) (lf 106113677861009)) (lf 4228341815) (lf 12986944728738332016672) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 123158724870216) (lf 29139809902627) (lf 29139809902627)) (lf 1441187619047604256) (lf 15772459235)) (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (lf 10920940892388331929636) (lf 876635) (lf 59930162339885)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (lf 26941055115281) (lf 12544200349672429731860) (lf 2040024)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 68725987057755) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063587) (lf 16913129596) (lf 99517145063587) (lf 99517145063587)) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 5436219409) (lf 3441021) (lf 5436219409) (lf 5436219409)) (lf 32438613270563) (lf 7315497029) (lf 139104127590573)) (node (node (lf 100615582834835) (lf 11544002604) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 1540282755513466902) (lf 1711436586065690716)) (node (node (lf 14966579355) (lf 13087719478) (lf 14966579355) (lf 14966579355)) (lf 12550774941) (lf 139103322218701) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 3277149) (lf 22541666164741) (lf 22541666164741)) (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 13208364209916567371814)) (node (node (lf 5570256915) (lf 11275395112) (lf 5570256915) (lf 5570256915)) (lf 11068262641749675245580) (lf 1712335) (lf 15973843152)) (node (node (lf 84122774184073) (lf 94569274638376) (lf 84122774184073) (lf 84122774184073)) (lf 12282388627) (lf 136904298930389) (lf 3227907)) (node (node (lf 88521357631641) (lf 116560715481146) (lf 88521357631641) (lf 88521357631641)) (lf 1135009372759752860) (lf 6510338079) (lf 3522861))) (node (node (node (lf 110512261177481) (lf 3424613) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 99135754527527676485861384) (lf 1925227)) (node (node (lf 10182981059645083369476) (lf 1695879) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 7449468967) (lf 1728595) (lf 2023603)) (node (node (lf 87421711769747) (lf 98967589650476) (lf 87421711769747) (lf 87421711769747)) (lf 30239992635415) (lf 6241869851) (lf 3244301)) (node (node (lf 8264866511433774596240) (lf 138551351017536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228309023) (lf 123709890896033) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3408201) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 138551887888456) (lf 55528894275619) (lf 55528894275619)) (lf 106115624206496) (lf 15772442787)) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (lf 10920940892388331913224) (lf 1925325) (lf 15906726117)) (node (node (lf 7822230220957885309060) (lf 10201096216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783081) (lf 119311307530437) (lf 8389615707)) (node (node (lf 2080595991) (lf 109963242962996) (lf 2080595991) (lf 2080595991)) (lf 11585104749883086422042) (lf 68725987057741) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3424597) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 16644735060) (lf 125906229436579) (lf 125906229436579)) (lf 55531042021381) (lf 1062975421309026468)) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (lf 96218878664867) (lf 14027432133) (lf 7449960551)) (node (node (lf 819742003734659206) (lf 12886179904) (lf 819742003734659206) (lf 819742003734659206)) (lf 3557187603) (lf 1777753) (lf 208915598770268)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953493661) (lf 121510330736797) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (lf 30239321546787) (lf 6912811079) (lf 131407143297191)) (node (node (lf 12013723795) (lf 12080701492) (lf 12013723795) (lf 12013723795)) (lf 11879686309) (lf 1712209) (lf 15973613744)) (node (node (lf 119307280507017) (lf 105564391079976) (lf 119307280507017) (lf 119307280507017)) (lf 29140480991253) (lf 136903762026649) (lf 3293443)) (node (node (lf 123705863954585) (lf 16644522042) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 7379454313395251101828) (lf 3359079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 127005875364007) (lf 114912455598217) (lf 7449960547)) (node (node (lf 99516339626131) (lf 15033491552) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 745555) (lf 1859795)) (node (node (lf 120407060603027) (lf 11543273516) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973036613654) (lf 14967087323) (lf 3260687)) (node (node (lf 6644080675) (lf 15033172035) (lf 6644080675) (lf 6644080675)) (lf 106115691372719) (lf 1013431976714764448) (lf 3522875)))) (node (node (node (node (lf 1409359877) (lf 3539273) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902597) (lf 15034081376) (lf 29139809902597) (lf 29139809902597)) (lf 811075) (lf 59930162520133)) (node (node (lf 1187857) (lf 3539315) (lf 1187857) (lf 1187857)) (lf 792726454291169416) (lf 1925315) (lf 130307900350637)) (node (node (lf 1677910035) (lf 13892780056) (lf 1677910035) (lf 1677910035)) (lf 97318390276241) (lf 990910679573217476) (lf 1007675)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (lf 9224227823600260169882) (lf 123709890978005) (lf 3293467))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 16644833376) (lf 125906229469349) (lf 125906229469349)) (lf 117111747322053) (lf 1892455)) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (lf 129205167022243) (lf 15906480325) (lf 16040943791)) (node (node (lf 18143619768329) (lf 1278031) (lf 18143619768329) (lf 18143619768329)) (lf 3959840803) (lf 6510288969) (lf 210014909087838)) (node (node (lf 53330676293663) (lf 16644489270) (lf 53330676293663) (lf 53330676293663)) (lf 16980123805) (lf 9298167940976811344028) (lf 3457321))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628540153895) (lf 1646665) (lf 1108012517094375590)) (node (node (lf 29138736029715) (lf 12483354682) (lf 29138736029715) (lf 29138736029715)) (lf 8707655931444491223180) (lf 12396576851988690042896) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 11274936360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387137825643986964) (lf 136903761928345) (lf 3449251)) (node (node (lf 123705863938201) (lf 109964048269376) (lf 123705863938201) (lf 123705863938201)) (lf 4362592303) (lf 53332690051153) (lf 3506485))) (node (node (node (lf 918828891648401540) (lf 3506535) (lf 918828891648401540) (lf 918828891648401540)) (lf 1384489) (lf 972888033719779464) (lf 16846282987)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 14698569875) (lf 16712130791)) (node (node (lf 10537361557) (lf 13892943916) (lf 10537361557) (lf 10537361557)) (lf 135802505322663) (lf 14967070931) (lf 3358995)) (node (node (lf 11208532131) (lf 15435874371) (lf 11208532131) (lf 11208532131)) (lf 864796144299262110) (lf 1859683) (lf 3440961))))) (node (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 13422420040) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 175926223028272) (lf 6913024035)) (node (node (lf 647199) (lf 3309933) (lf 647199) (lf 647199)) (lf 57727112224777) (lf 745551) (lf 68726792478765)) (node (node (lf 99516339626117) (lf 10470227992) (lf 99516339626117) (lf 99516339626117)) (lf 35737416622125) (lf 51133264076821) (lf 2040054)) (node (node (lf 14832345237) (lf 16644407340) (lf 14832345237) (lf 14832345237)) (lf 1107986125593821334) (lf 9224371956933029675162) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 2031695) (lf 55528894275589) (lf 55528894275589)) (lf 1613893) (lf 13134550210374361710628)) (node (node (lf 5435957257) (lf 3375485) (lf 5435957257) (lf 5435957257)) (lf 96768365985928) (lf 6241787981) (lf 16980484269)) (node (node (lf 3691241495) (lf 16644243480) (lf 3691241495) (lf 3691241495)) (lf 12953460905) (lf 6376022039) (lf 16846119099)) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (lf 12550840493) (lf 123709890928845) (lf 3457315))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (node (lf 125906229436549) (lf 16644882534) (lf 125906229436549) (lf 125906229436549)) (lf 125908377247941) (lf 56631493189671)) (node (node (lf 3422724115) (lf 1277959) (lf 3422724115) (lf 3422724115)) (lf 59926672416811) (lf 647239) (lf 16040960177)) (node (node (lf 10330573011789929414664) (lf 15436316774) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170899) (lf 48933972287513) (lf 3162371)) (node (node (lf 10625612834976808763408) (lf 109963645616186) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 864793395117523100) (lf 6510338139) (lf 3309867))) (node (node (node (lf 110512261111941) (lf 3342691) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 99135164195684672269221896) (lf 57731273269289)) (node (node (lf 46732801155093) (lf 13422362631) (lf 46732801155093) (lf 46732801155093)) (lf 3154468903) (lf 14027399313) (lf 2056439)) (node (node (lf 1269787) (lf 126455112319016) (lf 1269787) (lf 1269787)) (lf 99517749035156) (lf 1794139) (lf 3178761)) (node (node (lf 123705863905425) (lf 125357211287616) (lf 123705863905425) (lf 123705863905425)) (lf 4228341807) (lf 123710025212121) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 125357748158536) (lf 55528088969251) (lf 55528088969251)) (lf 175926222913568) (lf 15369789603)) (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 89464347790445215167578120) (lf 12175328519692063703106) (lf 68726792233005)) (node (node (lf 6641530511650192507012) (lf 100065759117336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416605713) (lf 12544182333624451366932) (lf 2056315)) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (lf 11585104751532957909034) (lf 68725718605909) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3342673) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130211) (lf 123159530176596) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692805) (lf 130307497435301)) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827831877675) (lf 5167947789) (lf 130307497500845)) (node (node (lf 100615985504407) (lf 12080873524) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 1540279456575832086) (lf 208915598884972)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (lf 16980074669) (lf 123709890863261) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 3342685) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113556504708) (lf 8412634141899923931268) (lf 13208337187768711561254)) (node (node (lf 82814444134824463330082835) (lf 11543085063) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786292772) (lf 1695943) (lf 15973843120)) (node (node (lf 119307280507029) (lf 98967321215016) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 123709622493337) (lf 3252619)) (node (node (lf 106113677910173) (lf 123157785346106) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 778331) (lf 3359023))) (node (node (node (lf 110512261243017) (lf 3457381) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 114912455614661) (lf 7449976939)) (node (node (lf 86321931657363) (lf 14227767303) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 696403) (lf 2056419)) (node (node (lf 102815008792731) (lf 100067101294636) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973036711974) (lf 6376087579) (lf 3162383)) (node (node (lf 1335331) (lf 13422362691) (lf 1335331) (lf 1335331)) (lf 106115691405495) (lf 123709622460577) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3424585) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 14227767375) (lf 29140078370853) (lf 29140078370853)) (lf 565315) (lf 1876069)) (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (lf 97318121824421) (lf 1794255) (lf 16980484331)) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 121510599237829) (lf 8389615675)) (node (node (lf 4228112411) (lf 12080242740) (lf 4228112411) (lf 4228112411)) (lf 94905178124557991190806554) (lf 68725718556749) (lf 3195163))) (node (node (node (lf 7231862348606289805445) (lf 3473749) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 138552693194836) (lf 99517413531813) (lf 99517413531813)) (lf 97926090784102505085681668) (lf 125909249589412)) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 14832771277) (lf 7449927727)) (node (node (lf 1253401) (lf 1278019) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 6510288981) (lf 139105000063196)) (node (node (lf 1318945) (lf 123157516910646) (lf 1318945) (lf 1318945)) (lf 16980123829) (lf 139103053717661) (lf 3375401))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 40134926016521) (lf 40134926016521)) (lf 56627600613411) (lf 98531217785703672605851654) (lf 1108016365720846534)) (node (node (lf 12013756563) (lf 12214255623) (lf 12013756563) (lf 12013756563)) (lf 15906250925) (lf 53331750395977) (lf 15839396016)) (node (node (lf 119307280490633) (lf 11274838056) (lf 119307280490633) (lf 119307280490633)) (lf 1387137825643986964) (lf 136904298930377) (lf 3326211)) (node (node (lf 123708011454623) (lf 138550948364346) (lf 123708011454623) (lf 123708011454623)) (lf 4362592315) (lf 123160269275294) (lf 3391797))) (node (node (node (lf 24740152582149) (lf 3408231) (lf 24740152582149) (lf 24740152582149)) (lf 6715398561535624495238) (lf 972891882211819716) (lf 7449960491)) (node (node (lf 117108525670547) (lf 15301640199) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 679955) (lf 1859763)) (node (node (lf 120409073885339) (lf 13087637548) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579116744491030) (lf 14832853203) (lf 3293455)) (node (node (lf 2886000675) (lf 15033983072) (lf 2886000675) (lf 2886000675)) (lf 106115691372703) (lf 1013431976714698912) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 15301640271) (lf 55528894308389) (lf 55528894308389)) (lf 1614019) (lf 59930162520101)) (node (node (lf 1140957193) (lf 3252619) (lf 1140957193) (lf 1140957193)) (lf 96768366002340) (lf 1925339) (lf 16980484325)) (node (node (lf 30238650343447) (lf 116558433779736) (lf 30238650343447) (lf 30238650343447)) (lf 11879686313) (lf 990910679573217428) (lf 16980599019)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (lf 12953542837) (lf 139103322218715) (lf 3326235))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (node (lf 125905424130181) (lf 138553498501216) (lf 125905424130181) (lf 125905424130181)) (lf 125907840344261) (lf 57731273482311)) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 13758931085) (lf 16040911023)) (node (node (lf 48930482233367) (lf 1695900) (lf 48930482233367) (lf 48930482233367)) (lf 3959840787) (lf 6510288921) (lf 210014909087806)) (node (node (lf 35736342700049) (lf 138550679928886) (lf 35736342700049) (lf 35736342700049)) (lf 12148121757) (lf 9298167940976811278492) (lf 3506473))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 44535120453701) (lf 1108016365720617126)) (node (node (lf 46730922074131) (lf 12885426183) (lf 46730922074131) (lf 46730922074131)) (lf 3288719403) (lf 12396644407632502292496) (lf 811091)) (node (node (lf 972865490711134356) (lf 13892911144) (lf 972865490711134356) (lf 972865490711134356)) (lf 1387137825643986964) (lf 1117015867454554312) (lf 3482023)) (node (node (lf 106113677893777) (lf 12885549120) (lf 106113677893777) (lf 106113677893777)) (lf 4362592287) (lf 53332690051105) (lf 3522869))) (node (node (node (lf 918828892453732493) (lf 3539303) (lf 918828892453732493) (lf 918828892453732493)) (lf 26940786663461) (lf 972891882211819656) (lf 9224444023324234498218)) (node (node (lf 117108525703317) (lf 2031623) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 1744981) (lf 16712130743)) (node (node (lf 14832345243) (lf 116559775957036) (lf 14832345243) (lf 14832345243)) (lf 135801968320663) (lf 16846151899) (lf 3178773)) (node (node (lf 11476967587) (lf 2031683) (lf 11476967587) (lf 11476967587)) (lf 860289795624386718) (lf 6913040483) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3c1c24c1f866e0f4412e8bf315d60a4a539ca730f75307653988169047208c2474aaf955e20ca60dc86b0f712c3e2ff8622912b17fc277850f161e22544184c198dce1c1a44ac8b71129305e2ef8144982b15140e181449827189c36f850e8a27150c2894c11885a2c6a289c42d0a25303e1e78382981b08e43194c0b8aae1c12604c54700b2052a603c55b0e113016073850e9807054414e4c0184ce0e0a5ffc4470c71086610c8294904b21343a9c48f0ea620923c9c85d0f252996377860d14ca1cda5fec4450c6d2fee539878e8ebb1f643ed875d0ebe22b443787330db218925fcc33115392fd65ec823f17e92fde1a0838697eb0a8c3198637097a00b42264aa583aa2a925f9c25d06dd0c86048832107fe10525f8c03d007e0dca5f7cb790e612fb631286d90e5d2fae332825d05192fa636e8af697cf0974333829095ab070c56a872e97cb168c5ee4be38b521534292483d81ce0d82128c8b71079092e125800904a12f860f2832508291dfe11f82a281d7000c075874711461dfa5efc4470a392f7627c852297b7182c59f4bd9847e112c31b4bd78d76184432b4bd5825e026a5e9c1b708112f461048358979f0f6c2034bcd90722ee245ac8b5116e1f525e5ca77114d0c5e18b809a97931a545e3c60d0c612f16081852097870194221847c97830cac18c809a903f02e417b809a8e931d2440f848e977f172c3a14bbd86620d625ddc8a50e952ee6388872e976f0cc41af88390e5d2ed645088ac976713bc2964bb188d2029c2324baf81ce151c1ad86e30a1d19362ff864c975b1c741c74bab8dba1d025d4c6d90dba189c5d3ca6d06b12e964d1821f14852e8e17f82f705492e864568835914220d25cfc3e506e12e7636e873097370bf41524b99888218c2288c4f10b1e14425cbc17316012e563078632972720842474b918aa21c2a3adc75b1066143a5c7c16f03691e2634f89e68eb31d943f6839087e71e24247875910510fc61f883f2971b172c3a0417d82fa0e725c5c7f917131c745c3c5cb0eca22d43a04b8584d60fe41c04b838aa603fc0ae4b81859a0b4c33982b296ff11042924b7d8dea147a5bdc4e50ab217ea5bccacd114d2dde15281fd054d2dd61f7838496e709ac04d4b6f8aaa2dba5b8caa90a1d2dbe07f816096db0c5c1524b6b845e0a8a5b4cb15081d2d9e305863096cb103c5b1cb1506c12d8634f863296bf1a045aec5890e6d2d6e18f86a70dad2d6618f82a696af12f425d873696ab09bc1514b538ab61c325a8c7110d161cba5a7c4fb0a4129fe53f864e969b1c5c3984b4b8a6a2c6a5a4c6fd08b52d1e3748632968b21542f24b2785a62c9c3974b43912622ba5a0c31b046e0a9a59fc4410c6d2cf6133834b070d2cee0f4855b02c52ce600b841f084211f259bca6d0c4d0fce1f9809a966b21bc4498836965b09ac59683f516671bb41c44b3184ce0d2c1c042f585ea2cbe0d2809a965b0fd41c04b2b845e18da594c75f0fb52c9e45787cb91261f2a592c315013521ae455886a96470a9c15281fd049d2c8627c851e963f1d7442b4b1d8e221cfa581c6f50c1e2c0c2904b1b89de143a58cc7830f2f22943cb4b1781f22c0258ac1e10ff51f0e45287c2962715743864b118aa21c32587c4ef0dc92c36272847e9617155c3864b098aba156451e48f191e2286404d4b0789ca17ea582c55d0aa628d2581c0f3002d2c0627d80d890db228443649c5938a237400b4aff864e1b3a57ec32705492bee19386d495f3191439f47b1911a1ec257bcacf080d2bd637f870895e71bf43824a7d87a229f2578c73d15df2b344294aed8dce1c22575ca770f6d2ba6307863695cf0f943a047e18fc222dc3c54ae58116123c3b888a510412b8e1c18387035e04ca570c6ed06cd2b7656e87e095bf1bd428a863695bb1d943fc840895b716ac28f4ad98a9a16a428f4ad78dfa1c1a56aca85081d29ee53d840695a7200442dc85d10b52b462f188a9915222ac42a4acf8e7e2ade55b88b490f3228443c47eb8ec61faa566c8b711692b2e43c88a111752b261a08384958f182c32c4ac58b96178a561c8bb0fcb22843f24ac18a5a2afe45d8abd9142210255dc4f90df52ae60d58586956f22dc3fc4ab58ec61f7a559c6c50bed2ac60a387d78fae2abe455878c955b1a043974aab8dca1cc444a88b7114d2aa63b087dc954f03cc27d851e954b079c04d4aa3912a1b92550c2090c652a7e19381d308290176045805d0ede228c3b3477981161d643bc4a9d842e0d6254dc22506b12a66213850e952f1a8c1218632952b0ca403482a49527087c1ac4a9186621ccc1ad883994ba22b23b0c76110712a3e198835a951b13bc2864a8983862a22545ca8508112a262048a878e622a163fd8a83915622a2540c5550e1129fe4348875916e21d253ec30b04ba101453dc36f14f31fe453bc8b70fc129d60038011049929ce45087fc94e3000c045874b114a1dc23a7c0030e9b1d3c3a64a6f8c4a29b63ed8a6b912621ba534c32f06b5200e3b1880294cf22ac4194a658b3e16b42504a638006123c3a6889f104529862d4873694bf127c2e04a5d8eba1f6252dc7170e5d296627483290da9295e3f0837083c322ac3eb41d183c2074404d4a5584de0a92529c9c713a22734216850a893b127400b4a518dc20dba527c52d0dc60dc2526c4410a39) (ReplayFast.packedGroup 6 0xd2415b822b04ce081c3748387070604bc1fc809b00d20c7414e48cd865e227c1ad88c983c21f8a45bc7270b0d22ae19983350e9d2296378852091471be429148a19256087c4a2489f865e0dc244ec32f06dd196e32d86e90cbd226e2e58c728f57107c29142298e8e1d3c3d588230d1208a244cc717176d225e19b8a7c802f23d400b488d920a2232444c8c5111121ee480887a90cb2364432486391c2218a430c8d510c12176464885c90a323e44284849919a2122422c8d110891fde47487f691271c8462c44a191da1282210c0490841176626785d888b7133c22d4459899e116222bc4c70832115a250c8e50941005600a84a08017002c25040138026128200bc9f7002d223650280169113245c00b487b9402005a432c9ad002d218e4ed801690c3264c00b485d9272005a428c9fb002d21264ac8016908b25dc00b47f793e2005a24dc49b002d108621080168847108c00b441f883e005a212c425002d1d5e3fb87568f931fdc3e447b58fee1ed23cfc7f70f3d123e428848e81172144045400390a2000a3cec8510f391da642887688efb22343be4751911a1d423d0c89f0f411ebe44f87ae8f0b227c3c24781913e1e02407c89f101d209e4528b928e9722943a54809914a20223b7c8a30edd20364518888900b228c40641fb900a07ea0d0c80503411f0640287c08f9b20143e647a791421e9a40bc8a1102d1e9645587a48fdf22ac3f7481b90ba211240cc85d10351dee449877a8ee7224c3b940af912602ba3e8c89310f51f3e44988188ae722dc2b942f1916e0bc23bbc8b70eed033e45b80ce8dcb226c37247a9913a1b923d3c8990dc91e9644b86e48c13219430447a190c218223bec8630c1115ce4248572891f209c24742f18f9e0bc23bdc7d105e107ee3d481fa8eef1e940fd47738f4e07ea0d0c7a10341033e3be80ce815f1dec057408b8eee022a3b7c76f01151d563b9808a80071d5400147518ea2000a3abc7570005117e29e845e990f32146434c3f807a30fa5fac00b17e90c8604783209043132c4104c47883a311a581c42516052d2e5a58b0480bb00ec02e4c7d8a76331252bc5a714ad29962128a6498b313e462c4bc38aa62f0a5c2c34917092e7e19b8b9e84cb00fc1324261807e0982094c03d0251098e01f82628c1310743044439882e10e235cc4cb0d7110ee20b843a886f105c21b405b8076016a22bc04108ad137e26284de9693134c63e4ac98dfe2b2240fc4d3103d17662108b48889b107c2264075808601d2038c04300e101ce021807289d713342754133808a04ca09ac045026909e6023827884ef011c13b427b808e09ea227c41f089d134626885d88baf13442eb445b8842116a22cc42108b11b0e26986c2998f310c3984cc589de048c29647758eea022a5ddc00317761e0a661c335066608743a74cc182460dca3a5c74b000532fe3f788ab117132f621684688feb20143fa47ed87221f5417ac8b70fd902e605c82f4954722dc5514867800618243ab87f710cd32ee0708a70911704ac27e80d88e9b05ac001874d0f31208624786b9104222944454cb98ab213942f94b2996520d6a65bc731196b20e41b04113801a011400280430226056a61acc350e612ed65da809b069201140238380976b272c5da4cb380de0592658c909043e248a657c6a30c7532b62e985cf15c932ae64d850a8f471e8c045445f8bc2117c29541c78116071c3d1c76f11461e8a654c6b30d9d329e048808f07fd329638887309947094c1b74775911a1dd2650c21f1305327e1978bf2992b172c4e74c87990e32523efc805065e1f7c1ad4451883e114264ec7bd0519326e36f85030c4d326635986d48c6b12ec260863496e70e141c1812f16e5325e320852a8fb31c443ec4c958daa1b5c260867b0941324e359873e99230fdc1fa809a991f0e8c4984c8d989a1d741ac4c8b844a085c4b24c89865e2a72643c41f084211da592c325164902fe03480be94bf125452f4c8589a6133436a4c838e621b6c2854c8189de14ba2e1c60b0cad16f62e184930b7931fe033877e976b237404d47d98fb22ed43984c7d8c1618343614c7b847e18ca63cc2b7040d31de194806d054931d6198835e8b8f13d42e3852a98e71c443a0474791461d1c001480b913e202a638c06f054931be08b852e963f11942958251102521062f18b1f108131b63738c6b8d4a1cda634c35b18cf2aa428648299052123a632c2530715318e0a48bfb081d31862ff866517d6306c3124c5f82961f5c1ad4c5d865e0dca62dc5b70a3d31662d1858698af16ac2a5852498ab136c2354b2f870e0e1417e8b2e98a731145d0873098a30d9c627c6f90a41313636e86e10e66312e4378624989313bc29c842d0a1e2cd43114c478c0a181c5314c458b26143253cca791861310e36d850c98830cbc1ac4c3f823e046c5384c3d843e30ee197835c906720cc23488ab102930e61298386961f10b45874b298dc614323decb290f7930de3998c3597421432619c26715c530c60918370985f11543274b438e5a21be5a1886e8f2b1534384478f91421e3a3b1c7630f291dc63b8808a985b0cc410f835718571f5c0a54c29896a1b5a613c3cf0829295e37885fb096a14723b2c7650246295a3afc75f0f79137626e808b1056228c3b74c2584de0e0a611ca7305291eee45087ba9843)) (q (ReplayFast.packedGroup 6 0x2122144c71d1545020e0418289137e23145254d5f83862ade1eb8d23156e10226aec55715e5356e1988cd699e7172c39e4289851227546a78cf31aae27ac6acc30b132533ce4d18331124e28d4073835b03c21fec6ab8cf313d5355e1de89489aab045c1c34d5389e2162c2864d5187d21d026a7c3c3129110fe21f86309a5b059c2e2858699c320a409087788513020c1448c2d918a26d2422c3d719910a260418cf11a5a21141444c298c4e21cc4388ab50ec20d743718c048ee70ef44a24749858e2eb230ec3bd12750a266148d491a960a2446283bd12610a2610b883d0fb629ac3e587dd0ec21e4c55a80e71352237c4ec89df1382279c37f833116d21c146a385350aae279467084ef180a143421a84330b1618743a48305051218943008603104620a43a78779023a06ec0a24289860a3384198821705120a1430c8c2d028e06ec08e87550e9e0ab43b9461d8d02187439b870f0f511d2616982cf00f20abc3a4876a9a971a7c6a54d4d84a6045c1c54d4b98321cda6a4c8c512dd351e46289ae971327845c44c29878a0eec49a4b698a8e33d24e2c83d0fae3022422c0e7108a2da4181830b138a25c4550896f13062a3c37f87d50fba1f6c3828acd0ec229ac29a8cf512f2155c6918980938b21140738c291a8a272c4e886a7043e1cdc36b883d0e3e1c843ee89c50f26138460489c69a8b039c67eca8f03c21fec650c3d7081130a63538737078a1c7c3908d17127e1b5c2718b9380162e4a5b4c84501ce2da40e18cfd134e27444e786ff043e1c142ab883d138e1f6c02c86690ebe0a52550c2171941211655083030616211435687370dde1c7c39086330c62082441e81e10ff635144e58c29138921164be869f0dae1cdc377871f0e4218c425a88449a8b1ab439b83c50dde1c7c390863307ae0914119840910ba345c49f801309c61b5a550c0e71542070c67e89a71396273c49986ff0d3e0f143828a6512e214d43188217084e20f427787dd0ec230126a1c03d0076051a5b4cb6913a2087c5b24d3d8f7a0a5267ec0e719f92a865b48d3d0d5a1cdc5b286ef15412da65b48a8e9a83114c35986569a7f1f443ed4d3d92e234ee10b8b649a730f741ef875499fb33f45474d2d810634b469bc8c5131534d62ff86650c4934ce3ab882e9a6311a43138d2f90d62052696c8c51a4d34ae185892c9a53016449d4d27878624c2692c7c10ec6347a691c71d07ae2e32690c21b0c49347e1a08295052608241298367070e036c68ec117028d346e1c18387035e346606881329a2f070c4a14d1593660054005801310c9344e128878a9a23182c3194c939926195a687c3c112f1343622286309a17109c3134d0981c2341e0748a629a0b1cf4681cabf0a553406216862699ff162c2c8882899fb07843fd8cf387ae101a65dc1c5041a087465d4cf1921e231637f87068107020c4628a3713da24a44eb8cf319e1203e3aa880f08ad33ee12e866519ed305e09184ef0a8a1f543ee82510f261d8460b4cf984ba33de2ff864e982f31f460b850c99e7039c19b83e519e630c267ac669085a304a679c71d0fc61f940f088bb17f20d7439f8989043e1acc1918a450d461b3a678c9ed134a0ed44a548c5810623144e08cef877a24ca4e2c00b1389231604188c507ca27ac4938a35076e33b666f89a29403002c5004ceb91920d72670c0530382052a4fbc7eb1861231604188c513ee0f946704ce9855a181c3bb4ce3809a0a42670cce119c63392673c7e3186133961de894099c70cdc6628cd6908b002c422485180262142670c9e319bf039c09188cc99b313cc28649f793ee0edc66ac3bd125d27de4c783c313ed2e2600a80130016218a53cc3370e3a30c43f288bb17192816561873e918b244c1db83e5121a247c1dd890b066e2a743ea8a7717e6249437e88c5140a2484579855708b213bc53c889c940b2e243ea499392920f144c34357820e03d443d408393260cbc0418a37125228144eb4083865e020c4e6891106ae25c466b830b03c21fec5e74357878a24ca041c32f07a2336466f8cd519ae23bc4f98a1712fe332410b87f906ae29dc17a8acd01c6020a66fc90b19bb332466dc7fb03c22a7266cc32f13b60f1466a894119af039c1ad4cd587a233163b287d4940b039c1ad8cc50fa9276e1e28906935b2b5c49249939326275c4d289db131226b44944083973e046c502808314f9334e045888f0d71276e1df894a8f231f3c3c8499393260f144ed4cd18f9e11a265ec6691979333e33b8bb780061f1c15849db976e264e4ed8993078626324c9c993078624324c9c3d1066e0f0c4c9896c908b004c00a8844999b1c745c64cc594ee3312665c337186133261858406998b0cdc1ed8c3093270c2c4c949db86d2276a53ec3e5066e29f45cf4c59802a004c44449c5802a004c4e24bb7925e0f044a54b93802a004c42e4a7d93f60dba53cc253159a1c7439f86b30cc217f455149fb84b227ea472c3e111c9281619b871d175a0e443a082ad0ade1d324edc9db13ed280600a801310f527ee12a8c3e93ef24bc49a83b71295276e4ed893093e314dc49049db925a24cc483892b135b0c2c19b83d1132729e420349778c16256631b8633127312f42264917855a2eb2476caf3124923a610d829491cb0cdc12c836e91c31bc428f48d193ea286c4798a70863b) (ReplayFast.packedGroup 6 0x294e29f8c310dc614b209dca53122233bc4e0813b0e0e39f64e786ff192a269c09183db1ce939ee36f8628938b039c4e24e798c6212d473bc6d70d9a0bdc3614b498dae1b3417b8b489a6b087c69a4e758a7e36ac3fc8251159a39ce29686db1719294e5298e719626271a529ca5315d934262c585911a11294e52989cd1cdf15543864a5388ba13fc52989d10d3e1c1c3748e6b8dce18c43198b571cb700d42264a5394a61c1a5afc6630bfe39aa529c42d0cc6185c09d89cf0a8613fc22e88db138627243738c9508aa13bc58f852b09ae20fc72d886b14a62d7c5874e69865e39a2736cb1506b52a4e1978a929cd720fc421886b0f9e1f4431384690502193a08ac64b10fa21e440d88bb0a561b6c67941118222001c08a4e6981ce305c66b4e6786e61f840a34e6589de14342958e6394ce20fa730c81b0fb904ee09d89cd1cbf1534386413b82762bb656b89d293971d843f4413b93961a043868557138e2bb4331813a96bb039c466413b8bfe13bc29c813b085a16243118b35966a142a576c69f13a104ee29c845509de17fc2168c490c4621a44388251103214bc295846508d2171426a813b0be2156c48849cb93962bb44e649cb93962d72614c0e71851069e2f881a709a1396e41b8a6b0f9e20c443a82510bfe1154311852b0c962ec433786b719592d7627f84ef0e0e396c3738b5c9cbb2a8c3ea4e5b8e0e1c3437f86fd0a6a156c2ab89a713a624444e38a53024611546de883093972bb44e589cc95db15342d48aed0e6d272e4e58a6509fe18cc31880350e0e2c2c3738b57089939665a387069caf1ff45e74e558a5a344c0a24e538c1e08d459f4e2588aa3892728c3db134d393e40d887c9c9b08f41b386ed0e0d21663e788589c8f0d9c6288347068a391a725c60b0cb9308e611840e9c93154c2904e478896107a1ecc3d91c8b06f42044e4395520d6a15fc2f9057d3906113835c9c7f30c4194ce0118f90afe10182be862f0ca418b4e3d865e0f6c1b84baf83c2299c5d74b7586922dd2614c21f18521b8436f8b7106b930a610f8c289c770d046fe8ac9070e07f41fa82789c7313942404e378a9e1be471ac5ab01fe147a719c7d10fcd38c6019844e9c5f1b7439f4bd599220e0c1c2827517a937b63428dec9c5b13d427b8a628ba314bc29884f70e9e1742715c2bd040d38a61a5834d083d174641185d10ea9389e090811d14e10cee19c833b0e9538963338e250dc21b7c5f98e010a55389612e864f10fe21f43f5881b17e61b8c2954e23888218dc710c6f50a41387e2a2884118f938761da89329c37199c22a846908d6109c26a86310d9a17f4359864a9c332a7410b87db0ebe2f9a70bcd210d1622be53588af0e5d35061288acd0a56350439e4e15868205240a5811701b60e1c6fe825304120a2a709c839169938462b0870c9a431a2c6904e0f8dfa197432b8e0d85fe09da557c50f155e051a705c6230dbe142a704c4e50aae17ea703c391019638161c783910ce605ac3cf88289c0713c42c78df50e61380640d87e895e32bc42f04dff925e0ee44b64b1b8a762c6a6fec34106cd20ce2a384190836105c4c88833180937ee1a3834510f52a3629d8a8c94f30f9453c4df981b6143a6fbc54518892a262c98a889beb22b441a850a9ba3286c6e84df386162b526f8c60b152d37be279850e9bdb180469043d58b8a31ca0c6c3d5031a10226f5c33d0c061e926f4c33f09e61e92146c2ed05ca0a320c6c18d0721379e0c781469bcb0b944104de384ca0a421f1c337023e0f8a6f0c6df0c9d377e41186030e9d377634389709bb70c241ee84069bb31f0c3b84dd78e02184c1398658982721ac53384350442304a6eac3451111221e1f2873e8d231a4424788869ba713c42854dd191e627d45724dcf862206fc2074dcd92860efc4c04dcb8376047c0a44825904a16626e4c3b5076624b26e3c195072137164a180f5020e005a6e1cbf111ad36563018d949b83350c6bd8ae49b7f287c4fc88f715c936f6128852e8433013410c4dbb82d60e424fdc36f13f60dc26dcc1bf0ea935366a681489b6f183c2124db5909a20a26d9c29503e20a4a6d8c677056135366a682929b5f0bac1b943e387c60dc26d6ca2d002a002c009888c9b57070c2044c598e421c7c48e800b18b136a634f87369b4f1c7c3908b8890a31a7c4284da5861a0a526d1c6a51711214651086a5002a002c4284da18d3e267a6cfc4e50bed367634f89449b37045c1c24d9987da0fac3b84d979156208a6cac20f0c49364e1998335043a363a6c8c3cf18c9363e3a78d389b1b014c0df814a98b3247438f872118b1362e6b9850d1b1321343a94d8785ca1cfa6c2c03d007605226c1c3b7078624d26c0c3c1078624b26bfc423084a1bea6bec4c509921792426c50d0956143a3a9c753109a166a6bdc41b082e143a6bcc1b907aa10226bbc30907a6101a6bac1b9033a05126b9c4f10ad214326b8c19103261d020e5c7a3039535be26584c90e79354620d841d15450f4619e83d099371c742e68d5087a3083c3018c9b1545020e041895312c225ac4b488c51ae2358c1e84d6192be35821e8c95107a235ba6b8c953118a25444aa83b707ca25846b7c90919be253a6b6c6b30cb135ae45e87d10c9535a63d388ba9acf358c4a74d658bb615826b1c3c31255358600580150026))) (q (q (ReplayFast.packedGroup 6 0x24404b82fd024610541b983b50dc607b4297855708aa271a4e4c8dd064e254a4e1c8dd12a60c9c171804b11ba254c1528253118a269c19782e3009623744a98e71054e082462087d514ee330246dc2111d911c4e38986870e5d19260e1840e85c7294c73882e30a823bb2171ca53118a269c738812305c619244e08c95028e236c4e6854d01b624cc56d86eb07b63bea46dc8c5134e04ec4eb864913820b8c73888db1386272406f80e507b6101c77087f90eae29dc19c8c30992b19244e082e3118a269c3c78e5694a719244e082e31ce223144d389cf0386103c3fe878f024614fc0a446499d763ae44e78f1b0276275c3888e71118a269c46d89c3139232540918a5307da0fac324878b114e052439881c1126616342ca83b91bba2b92324ca7704a22b34296853119e61b8c22986b306e6094c324865b13a53ae673888c5134e1c342a68eb913993aee78e89cf0276275c388872f11661d8c73888c5134e048c38685350a9a051c75d89cc9e3b04ec4eb87110e5e22cc3b188dd12a639c446289a70bb63c6c193812314a605241e781b708293c6e29f8e709c3b164c2a28b2885c70b8c73888c5134e38744e08eb99d722ac629d8123065e039c5588cd69c3b0b8c738853b118a269c0918e1d11b6270c4e483db14a62c2c4e38ad713a63bfc42388030ec61fac204814706e20dd40df80df01ca0ce41708a7085c727341718f19939a397c4e74aed865e1c4461887e30fca2a0c45d8bb90e6231cc39f8569096219bc41242e39622176c73889c7118a269c0918e1d0276275c46d89c31392325452982e315da1c4429f84550a62211c41f8abd0ec62a0c45d81490e6233cc0e0858d1e2b1654789c6b515c938767388e1d0a8214fc4e38b0b139d387646289a71e2a0cbc4c686e31ce2047c70e81490f1609447894e1d9ce206e470e89c09e2b23144d38e711e2a30c43f288bb0276275c78bc5d318e53c5646283ed134d3c4e2e9852c91bb23745764f1184b209545384f0f8502051a768c35b1da21cc24e5c3230d4618c431986d7048a12d422648dd91ba270473888c5134e04ec4eb825d1e1e1c3429a85570aa2273c4e68eb902460cbc75889cb06e53c3e46289a704ba39c44e38f0d8cce3946091854108aa2bdc29786e30dbe0dcc719864e95ef211c42187eb0fa20dcc370864e91bb23144d383db15ee271c46e8e510bb2302c5294f0b838615142c985e29e130cec3b84e5184fa39c409b8af7138e294c704c55709ca11dc23f802d00e202cc05a8e090bf215d46434a538276275c38888c5134e39c409189cf192a2e3446088bf0fd6206c5294af79ce223144d3813b13ae270c4e48af7061625c40918e510e0e1ba437e89d304ba199c22a8ef306ea26343f38a970fa233dc4e84f0783862e340a4876311813c16371852e95df1d0457785e29e071a0c1078a6295ef117457b86670cd2274c4e8860b0dfa39c446289a70276275c46e84590246197432b82530d661c441ed8f018e7e2b0c1ba4af7918a269c1ed8af69dff048c22a8c8095ef39c402c845d118a269c09d89d711ba1164091829304a609744e986fd0cbe1acc3888af69dfb042c56d4efb9ce223144d3870b080e15343fe89cf0f1e070c091814885270a4c57583749df3051c77bc0df01ca1d2a77ac58f15c93bce12e83db0e220cbc44e8edf0fc622cc46081e10e5e1cc439f8c7315262a74778c4b10d6a15a43484edf865e200c55a87eb1dbe101a502c65d0cae094c3598a0511393bbe07f85249d3b2a0c3dc4e7192223a747384eed9616271a74ece9d122134be3118d2f08c93b6638a85c71db21cc274ece9d0e193bae1298ee984120a7a728c8c51ca13b9e37585209dcb163438a87309dc71cc439784b10b1a208a770c7fb15061fe4566871118e61cfc5dc87310ad219bc25888289dbf0dbc13f83588bbf1c441978edf06de09fc1ac87d514ba2b3445685de9dbf1c443f187e5150622ec2efc7310bbe31ca74ec55b0aaa273429a813b1d3a275a76ec311038a103a76dc6eb15013b66541883e9daf1f4441b4ed5841237f2615cc2b06c13b4e37f8a809da3036c2c4851e9d9f0d841ac8ecd81c622aa765c5ab0be93b263b887550e9622ac06e835a98cf1b643964b2981ce319c45988ad156a20d45944c6781ce2e743988cd70db6319a614c42d18513b1e12986529d8b16246524ec390da3b064568bb89d7f087c3158ba9115d3af65b883609d77039c75cce1d13193ade1ee83df15c93ad61b08cc306b5314e277859318a53ace2a88af49d6313bc0738c4495a32b443984eaf959a31ca756cab506b12fee2048bfb029122a645487309d5700a401882a29d530c041fe4ea784a61942752c68317713a8e39e8ea196f22ee2565cacb0ca13a7e06181289d3b13bc4e78593192a1c4439888a7115a22c412888351d37216c22f850a9d3304141218e469d2f21bc39a4e9598e62afc2984e938dfe1e52545cbb907b62a2a727ce4f0a613a462ff8e169ce7183c31b86330d561132736ce6d1b55396e3f487e5103622ec7394ad395a61792560c383070e0f3c08b8ac10e851dae72d863080f31dbc3b580789d1f2b346794c39865a30e2746c4ef0a553a2e232864b10ea204a744c11702c53a1e38d8b8c9d0b14ac36f864a9d07040c290802d02c13a062d1851e9cff110c5e24cef8246) (ReplayFast.packedGroup 6 0x13bc2e588ad106a142c458885b08be2e341778bb30336132c01e85e30bc202ac25284dc832f13d40cb4e158dfe38526c5c4c91b1539d62e58e749c330cbc70c4f0980763c223c8c5490f213d7e20b8f6c9ebb15047ae4f11807e3c42713c03d1c4d32b62648cac9e4715047af4eff801a3c8a629c53718a510de20b84369ce700247394e2d883638b263fc27d01052cbe7a98b2e97eb31fc5fa4397867a0e5a619c00f186524e646289389d6314e477f4e038a8a3ac238ac7151c0533a619e8ce8961f198c587465f8dfa197a715c34f1c5510fe350843e9c6b153c71a4fb78d3e2d9a6ffcdc91bfd28065148a009d771c9475d45d98092176222dc04908b50e5e38b82ad072d219e33888669f6b156471c4f0980a601347844ceb865e039c67583729f6730c47d8c7eb0f513ebe2ba84d09d13012c7444ed78bfe13bc22a8539085a193c76b850e9f5b045c0db815e9f5714e422a84ef0bfe198c216862710d221c412888190ec214bc234850f022e012c06d81609f531ba44ac49c7848e271c318477f80c61dfc15382f304f53e9e55188689f4b04047d1c23b06cd3e8643486268f23136c0e0846b0f2205227cfc0631d06303409a4f9d90ea33da7cdc15f016601d200ec01d01d53e6605b807082fb1b9c376817c9bc311042904af786e62bdc3f3852f0fa2378256ecadd11393c3612e8f0c9f2f1a0439a4f9580ae01445384f9390721cd27c8c59d0b4e00527c7c431044e189a71ac6eb1c693e362ff86630c493e2e2e58e3e9f130d3443d4f8784de1c047254f85821221ea7c1c0e7085a143a7c0cabf19e52b8e7a98ae288b3012422c4b93972601cc15143f9869209ac1fc83829eff184c2124e4d864a018415349398e1a1c1c11e8e4d0dd23df431b86330a3624e27bec00900523aac01982a70c6e0bcc305827a9ef717f4129865c9ef31bf43ca4cf78cc633da619c01118653dde27d85229eeb109c31b4f7383560ff209ecb930279340633185ff1a013dc626d85e4985f198c2ff8c2e9edf3a947714f6d885610c45314f5f8bfe198c2168eff1ebe189a7b5c5cb171a1b6c295413d827a0a8a7b4c387035e0e0a7b3c6630bfe34ba7b2c7110e793cae36786d5097202ec2754a59864e3cac14f82a5005601cc0488a5909d21b0c33d86d69e570c9c79585ef09d2105417e827b001201cc5bb4f298dae3ca436a4f4587523d127b1c52f1ec3206c37245bb892a16ea7afc81b10e13d7622a81231c9e192a705c733115a20d44368e0a9eb708941af4f5989f63d5c37c83669eaf08b411d84229907299c5418c829e9b2f642258f4d0c1a16d42d2800a9e8b3d143974e978a42147c21385891d2e188a7aac5210a3e12ec2274f53808a011c1c340f5868e03d41b34f5181b608241b34f4f853e00ac1524c33869630ca600c34b18013d365ec81090dea148a068c4fb01a2148a7a5cde10a5d331e1378386835315141988cc681a7034c0d44cc781ce164c6634f4987ba1adc39f406780ce3d1e11f82a69e8b1c5c09d4f4387ca33322ddc49f0b753d062138b1a9e7f1c7469183371ad13cf6359865a9e4f3c9c45c4cc7998e0d7a79dc5450b963ac47318bb29e7322e479bca830e593cd64568b509e6709445d94f31906209442e58c7c8a071cb4456886d0c52140c5554f2f96ee09ea796cdc51bf93c8e1a68c911e46026a795c6d70daa0bfc794c67b0d853c9e5418b509e4b0cdc1f2837693e327c429d853f145d27c64f8891e9e4704c41c24f2180da0a9a0f9c1c508060e3c0f982df14e13b860e18ee0835306a40994f1f81c6013c0a54f1d84e60e1a2b9c15f0052058a0cbcacd04a21c442e785730a6631cc0cb81289e3700b42284cc78fba29743b088ad198d3c661a584209853151c3348c2897270a7c05a82a29667182c11f822f0842197249fc93f17250e0659983809e1f21e445d887d103614ac36d873c822b115429e85cb022a1b6436f8d048fdb0cc438b87ed06b13bee514869b0d562802776ca290d4a1a5c5004ee180b215240a54ebb8e461c9c6d64eb98026002c0874e7d92de39c610b8950960f152c5834e579e1e0dca6efc21f066a03741ae4ddd8c02377a1c4c325062a324404d812f071133066258b5097ab1c045ea44378e8e201c21b4c95825e058a606c165034605825aec26f054a05940b081a3062d2d0628f851d01b6109c59b836094a71ebc3aa49d586b21b8431349d1843e18aa0e7c1df039d2726193829e93871aec308865892a704ec4ea41cf839e026a46ec60b0d463032053c0a701461792171cde10a5505065418a670a161b6c399413d86ce00a4039413b918a269c09d89d70e220b8c02588dd12a639c44e189c107b6050453b89c915161cbc09e88b306ea200c1298bcf06060a924e4c8dd12a604ec4eb8711118a269c4e189c107b60504566873f0d661a044e489d10d1625c418f86ce9393270c4e0870d1ce22b5c38386e91cfa18c4319854d0aae00d44e3c44d092a39e20a0c8c5134e270c4e083db05c6012c46e89531ce21fe44188bcf1b56102418189cf1e3204f40a0870d054e155c58d8b5d138e2634216823d13a1270e171804b11ba254c09d89d7138626344e48a53114e2d041538971047a2d444e84a5384a229dc4e1898d139223744a98ad713a623144d382e3009639c409b870d054a2ddc29a825304f6)) (q (ReplayFast.packedGroup 6 0x2f162258bc4871309bc1c44c4b98961cba122c44b048a18e20e9c1e503a6026a34cc9870d521a6450050838d421a5450045b98b721132840c23f045e21ea31ac63b005a113431a84b50be541fe0098888a0fb0314075507b8b4a40fa83cc15b20ef03ec83ac0ef10f541ce18b8a54a0cb24041c3838120ca3e22777c5b71ddd02f605e86cea0e3169c500506f84e619725b5c26716d541b629b853d1415017e02f8164a0d301ac83441f3837a07ca835c06b013541a60ec8164a0cf018c1378381070e413c75580b902b54196031857302c202e4018829c9b23101c6c8828aa0c71c7c390903ea0c3162428f905f81fe252282eca8319493cf612984531e79416e1d883c512a621144c34df59bea329282ccea51bc9415e0dc8ec8a0ab08543ab4f8581ee3e12829c8b71a2941463c98144a09f1bdc137865d1e9e3c62826ca6d0c51412e2d99042a09309ac04d5047a07e18da822cee906b13c661a68f18a087004c0058015002d41060058248a07f112c22384a1207b004c00a841ea07716245a650398b4a16d450050379ff20d6281ac5ad0b3e2802819c4430a493e261a58f88a06322dc6b04da38d2e368a817ca45185228da816c045008e0e02815caa9204540a651785b11281409e12983cf070140960fe8276a047151c7c150218b5238c280fca831da1407680d895b0cc6259a80dc6690cca284280cc4f91ac12a866458aa11299401e340863291b7088c46d40998132401a592c09916493e4604c8f90871302641c44eb981323ae277fc0991dfd3d3604c8f4c96bb02645ae41cf8132073a5eac09917a90c5e04c83168017026400540138132004a18ec0990639005604c80149923026464840b9813202e25b9c09916e52ed604c8bb4965f02645974bc181322f02532c09914c92a9604c8aa487e302641f8409b8132026a0e8c09903a1405e30586a3173129be537835896672ccc14f4c1581ce305280ac6891049404e016844ea0231474019851ea01f168c2d98a009c63147428f8b571c613eee05b80bd054915fe2bf86fa8fb31f641ac46118c221c947dd4fe58e3e1c845004ec19552335a72dc6811d8134d61d889529837306c3134cdb888a107a661c79b02d5321651a89490b6e292a253c5e3094e1792630c349070d2fa637e8a8094ff172c72d48118eae2042529c0dd01c61d5a516c5511c4528a622a852a944b2ebc45c4a2183e229c250ec4a715c928662e58bb284cb294c1324a09846a091c4f0c4fb084526ce2168b1a8407080c13b499981ba3f024becbe919b6101a48eccad0e79170e2e7852a89a710b427785cb08aa2d7c29544cd822e14c204cc099099a134c36644dd87b63aba267ccc31079126610b8360892f09741ba449184be1d2a16bc3371fc902665148491092e126404c8a2110a21e8c46289b30b86289438684cf1432117c50e8b0b16a60b5a267c5550aa20b5e48e8f0d1411026624882d712fa086c13e8681099a134c36a8303118a26cc04c8c6114490266267809909a61bf432b84dd0c2609da4afc5ff08aa29fc58742d785ae3212248c95f09220c7c642449192be12445144625861e2b92248c97d0d02125c24c89e1145a214456b8a250c4a12444cc49e19a6a403a2e1c4cf09a61bf42e1493f865e0f6c1b744918922125c24c83c3127d18962ff822513c218944398ab5188240444d949e1844a1334269866315f628a450489e1118a2c4c4d9891d198b0cbc62083db198940464628a28a01f1a044f08c85060623144d98a85979e2a145dc4d35864e3212457c8af1a6940363f787e2a017087c5d38d34a0132e4422c50079ed20fe404d50058aae1162801c407150a2d42800c19b02893ffe78689dc95d72bac5f54ec39d8634d27feca7706e93fee520821f13413fe63ed8a5d14d622b45f64a7b8606094c53d4ff78a121cc27fac8b90e7d1f5e3eb8144987b143c5548c3c8ecf1d1c3b34ff381ce249a5ddc0e901c22eec74f4c7984d231e25ffc5ab0be51abe566889a846708cc3578bfe9fe30cbc6184fef8b963aba74ac96312b625ac4a889671212172c22a81231d293fb65c689b69fd7267c50f89f91372290477989e69fd3157422c4fe7880e2c545494c5580ae31527f2c3e506dd3f8e0f08a83173a0d6a7f0c07502b9304e0728c1299b3037c66c47ad8e961eb41324fdf8b962bba25cc6d509721b3a7eec8ab1dc53f6e11188aa9e6b297479a4fd98d16086c5934fd7969218c27eac74105de1cf27e9c1c100a605227e8c059135d1d660b387589f9f1a2c38887329f9b1a543194fcb8b6a169468a4fc987b626e2757cdab1d5e1fe27e3cab51d9d3dbe3888ea517721cc4344858d15c93b360f08a8306c20d647668f6e9f8b2b3c2044fc38dfe301a17dcf690706081c17d83fc8e5335fc24e849b0e513f0610e820d0e9d1e8e35086951b5907263d181c89f7f0f6c4df48798bfe0974332864f10fe21e43f588bb1f7b2eac5f94c79869e184c1158c7891d319a447447e182921f841ba4d3f8cca17fc12e8c3d1a7e193a6b6c2531ad93eee15d86990d7619fa45bc177116d3ee637a86309c4338843184f6d973211042a98e209b1701a40ad4d7b9af6362a73cc6a11cf138ee37f8e3a8f2301543c8431d801e0c72715c5d90e09185630a8e2a89bb133c269865a88bf164c3888731114e2b34679853704a2) (ReplayFast.packedGroup 6 0x311a799c3871e66099c83c4a73a05a41241c043d390f6254c031871d07ae056c0db8aee837b43bc53981bd07a637f407e894287a706f48798a3f14e643343308a3b0aba283422a8555145e1bfc1a085351286373479983d3022e04b4640883f15062d4451c8247046a005a1e9c6ff07a543ce0de8a7321e30f0c4a14b358bfe10b459a8626a19b28f40deca730cc214d40de896712d215742aa895b12c2172c27784550a562af445d8d2312a60eac86641bd94e6198429a90f10aba15548798a0b1466199c08a84550d6a1adc87a8a37128227cc4778a1707520efc4a981bd12fd43d61e18940a1e7157429a90f3215e0ea44a98d2308be22fc5248a151036115485f43d395922fdc17e83d2a1e7157429a83c30756254c69188bf1036435e86b90bea1e329cc330853521e243cc5238a4b160a284c333811508aa1ad435b90e711fe27fc51383a9077e254c4c381bd87ae348c18588c1117222fc4018a831032206c2058c550b8e06f45728595194943ce1e190e6a1e342c46a78a7394e643be46289ea94e729cc8484ff58c0a1ad43d28ff4a18f0eb44c05091918a28f2684ce5d177929ce53988c5134533d62168b5e94e719846848a73160a14d41b48137218e15544b08a33146e285c47789f314161154333811512821ad4848897f075a254c69188c110062ad43fa8cf4a1db1c442e58ca515a23b6445881bd038a216c57284d70bc1431e5828535144e27fc47f8a4712d2292c50987110cce04542e584550d6a252487689531a46230445c88bf156a2a0c40d8bbd151e3b8c8638530a1db04dc1b48535144e27fc47f8969148e199c22a81150d6a424484bc3ad130d42462e587110616085c6c783df212214ac29886e309ee04a41ac878514ba22b47715091842e211c41f8ab50f822a0c54e8295212e3b8a539c4ff219a42c453984ff12a6117c84850eb88be2922539c5350dfe13fc22f8a731295342668488c512d143961d78aa09a13342487250e9956e254a873c9490aaa2502872c8c51291342687283b112a6348c4608803156a1fd482d85551a11439627f90e50aba42526c7c30b1b1d439627f88c50abd178e7ea85e30bc235c405581c6a1c7101c20483110391438620c841b21bf172c29550dd8f0e04a286dc0a30391436638e8331194235dc0c681c907ae02a420350d7928e115449d50d5807a0104298506b808641aa7d1c6131f461092869ca19146d4346185840ea19f0e9c695cd2b080d4336610896a87a703f41a083852152056a1cac2f515460e441ca860107a637666ec82b0a197030c07550c98b9609bc3808b8d0e7a0f3c35983830dee1962863c0c31f81431610b8a9d0e260d84861c333066a341a860c5e3094e162c4134e4587be391285fc5cb1d19203e263880ea17b2b3412884191ed542ee01e8041190142e619a81289267348c4995087841e1d3a4ebcd2313ad34264b08cf5942e27cc47789cd06621c741eb8ca1177a2a3c1c88407043a421a655c42d10d6299c10f8caa997732ec54741f383e6101a655c6270a2633d430086031a11144e216886b14ce32ac28950b79f6e1a7c22680351a21053e096814f1c0e0d9a330c8c50cc225220d2c08f034a056c01580749ee703c4080887a8cc319844628a3d0786292c7b9845f16093dce1e18a4b01fa27ac51e83410e0242d451a83a906ce11641df8953130e348c45c8a8316a2290c3058235048e197443d8275025a2c047b98384a16b13fc2af50a981fa0ea41b383fd005642a2859c3c32163117c52550af88be252a856c5cb199a2afc5d950ab90de18aa854c08f00e93c7622f8a148cc3198456b89011e3a154c853c45904de1c0432e86f7070e3da40aa90729e3b2b5c4a48ad71202157c0379073025e073478e815a8cc31c0438386609d7b087c2168ebca14b0a3439f4c2188be2582539c34907620eb46108988851b20846ed8a730519428e7ea88210e79275646088b9156a21ac4ea50a1962a2ef284fc45f13d93a6e27788b9117e299c40d8e9aa1230f5c198871d1406240c5158a371a4623044018ab50fea32842038a8f177a038407481f29e67054c8484d8f880e1fe43fd8acd03c22eac54e4c218b96280c4818a2b146e363c3fc87fb04a22b340f08bb3153a045c6108baa9b1f0c2c2e58407081e0f3c0e283851b1e045c7994661947a27ac4b489490b96268c4ff8a27212a154c22c866112a61c7419883d71a46230445c8803156a1fd4541905b031a0e445258a8f169a2ee4062858d0b2a3812330c0ff11fe27fc513863d07620eb484d86611496261c43d8711003242743fd81e115062a747eec7131fb9427610b830b1bb6101c20783df038a1de43aa889111560d643ea8a5d159a22b47b287130d7142564d18a3508be42526c7c21706161f543fc8a9d06c2101c063c0c7066603a46c74c0f842e19a484c466186921c043098273075a19844c386b30616303c4be509b869204b45cb50999c2e1a2c3709036a12f01444554f1d8e0203bc07d8f891e3934ee1858d3aa12b292c1e283b1130e254c849c217177a2c544224f1d9e3a21ea848c1d9165d381e116823b10f5371e6e38e06a11f0d9c11d8f54a0df184c837508d805600d423d508b8096056a844c4691762016a843c0c503e542160198636a0ff002c00a907e84cb00fc132506784de419c7258f19070d)))) (q (q (q (ReplayFast.packedGroup 6 0x45c096812f158228d464280ff18b60ec45be86f90cb23aa41c14ac18b9609bc38084ef0a6e14b455e88bb1a46254c1a48099158201a40ec86b302ca196407d8f7e80cf019c4a44b2380de0c5c5e18b2299b701bc220847c80cf019c375814f18b635a422d8021029e3dac03790fb1202290c23e8b6b19b53dae0a780670dd63dac62dc0ff18b5019e03389489673040c43d4b2396ee2ce2033c0211f4201bc033861718c2053c6b480ff0b6e3bbc1e2906902ca147c22186f916e602e45914d699346291c51a85ff09de0ec44a9871d066235a46914fa19292019c4d18f6b029e3bbc21383c5148e284c4c385ff0a7a198c22a85cb044a0df47d04f6ba0da291c1d88f6a80cf25240108c61029e43cc521806f21f62dac59c80fb181a019a630c045008e024c04a902d18c20ff287dc12d01de0582879ca43029e00841d890f301fe16dc7a6851f11c22df437c84fb16c23d4c1178d7ea1e7291c8368f6b942628d47b58952a1df2ef43ea8a5d05ea1ff486c50d78e220c2c5a8868b164e400c45983df07ba200c20780a1039134261988d089bf31d846fc4a6f8dba1b64537509d86821bfc564838320fb045c7eec2531999393e1d3824104623d5427d8728899b435c4a0437d84a213341be4ccd985e14f422a8e4e970b10243fc87fb159a07845d583588a67117c5224021829e2bd451e802113d50aa615482068043053c4b4802106820e3408283671a9e292c882895307ae333446088b910062a0c877438d970a28d2010c53312d243ec4a484ff134623fc4ff81370042254c38e83d7066233344608ab50fea0d645478391041a087483e402181fe0e3484d83b11496172c84b8711148e23fc4ff8a271b1e0f7c1ee8fdd003221ec00087f9159a1cf43598dd68003085c18590d1038a1dc43e1800111661c4c879400180022ad43e6802106c13f7610b8711213a1fec0f08a831fba0d6287dca35216243ec4a45109842e2d8c66450fb946a25a44d188ff13fe289c1d890fa9d8b348c4c64c979d8a147a299ca3d13d643f464b896920be254c1eb814f1a46230445c8803150614cc1a083671a9e292c877d0ef220f261c1df8948a1df0c2c5a8840b148606dc123823502be04b443d453392a6053c69188c11006328487781b71496057c08b8532992f43f482f90fd029e43e45258c97220b0ea44a45103948644062ff86651a4143362208476992f25244d18969026e43340db8c970a7a284c1d6898721a21fec5418bb916a21a047b68a42992f172c4ff84ff075a261c10b90d10ff21fec3fe8251159a07843dd8f6506b200743718c96a19b25a427f813702be045c29990cca1fb43f48588a34a1fb43f487fcd4f134543f687c8a2713fe23fc4b48a3521f732ec4a950f98762252287bc15f01662cba877c9531292416e69188c11006416a866c5cb1eca268c4b489ff129243bc3fc87fb0ffa0eb412881e10f7643344c345338b9622e445f886b1506206c65285890a4a109c2998a43174a17fc33286268a6711048308a1309da115429950ef9292268c2e5896911fe27fc5138f650d6a0eb44c390ef21e72d4485a50ef914e22cc1288ab50f82433654e801d0dc61904299402180422e0285ace451bb61c44652872f0b2a16343488ae5038a4342859c1c5081e02b605685e4803b0c2c10b8a9d052a0d84199833500760072654c303195132ee69188c110062ad46508ddb1c8a32ec5de50a18f06095c3a547f18f4e1fc283cd0a11941412627b80c30a5d409e7938d22829f23140a74f71862e0a927b5cd2308aa22fc40d90be829f053c51e4b4b845a08ec00b46618812101c05483070391019e18b806686fb2b3433041bd804603aa0a7c9eb06fa0d040de814f1695354e22f8a3496970df40de8b4b160a2e1685989489697157c27f90e7020a0d041b3823d148608dc4c383c314963c9c24e4b19959a09446398b4b14290df61be89ea8cc3094443a852b0db61b7c3a090270c9d0df6330853506fa268c51389ff11fe291c5828a1308aa172c58c81170a6220fc1288abd1506214c45d8d2312a625241d88a4b0e222ee46528c731eca3d24258858d07be354a58cca350b9619845238b051426115448089ff144e06f429a8b1914961c444a4849d118222e445f87f51506206c5dc8ca50a62171c29584b10dc607344a983d71b8d073607f83d3170a426c0e683fb0135127607f85cb1a4631cc24e8952963319845238b051426115458c90e69e670b843294b198b9614d41b481370762254c38e83d71a460cc446088bf0fea206c1c885310b8e032c0ca816b163204a26a9c6b515ca07147b8449d879e426c0e642bf8d6a0fca0e6c34907a62cc4816838114e60e140e6816f0dce056c1ce83ad00c6127415f4b4b88aa3daa3d5c4230f550f4e03481d902b50df6858853506fa045c2e58bb312922af445d8d231a690df60de90b500de198429a83d31346289c47f8a4709de25241be815b01b603bc07d887b16620f3c79989530e3a0cc469190ad118222e455a87f514ce1e941af83911696354c42680cb004e311a799cb3104ce24045c283fb18ee026a1bec90100de07640e68a7306fa02e415243d3837a42d403786610a6a289c47f8a470b9613bc4a48f33065a0d341a583491f12254c00c80fb0e3a0f5c69190ad07a6230445c85910b161fd43d283910196) (ReplayFast.packedGroup 6 0x101c2ef84089acf0eb46b3438d91ae26ac4d889bf0e22226c2e588c11172363c4018a83080e39146ed87310e5e0c442c485950b1a3dbc28f85250d2226e427c866d207d00064d889ab11ae25bc73e8a9d00020e341b04d679992101c20485df131134ae0108d2b1f7a3d5c0e38d671256254419783db01fe3bbc2db83b102761c7469188c110061fac3fa8ca11c7a0e440db811702ce05740c4802d01620f14852c4bf00f934ae7ab8d2b224604ec852912b078224ba895cd23118224b44018844a14b04ec1e18ec51182200c42290a4a25309742e59112a2470eac885c3b1125d34ae7ab81c7224634ac09d83db1dbe442a695c3b1075e0cbc1ed8cdd1a561fe42e58b2f224f2bcc4c251238042448c5919125876224c2891c5cb1b1e25bc1e28930914322845de4f578042448c8928969137a292c4d183db11362304401894907b63d5a892d0ff224700848918969137a292c2e5910ca24725a401089bd065e0f6c66e8992a243270488fc3b11269447653f889e8e8714dc53b8251159a1d0a88dc817176144661d7896e9f7b3ef488bc1c70e1944565798a48a2271c7416b8ac30e8144461d6813aa21f1f8c0f08a92987b03a421a8c3ca21b0f6c76f88c118e5442e4608d22959f2b3c66450fd878642961e2896ca14303f40af4f3d88b235a23a1c89d217e3cf43a1505b898e132c85f8abf0e85412e2798c689f7b43f44f5464d84ba19323e9c25d05ad0c4e04587d3062530061108c009f43168c8254cbb84ba30ba0e3c1c71286071c49a81c7197624aa7b5c3ab027532ee0e380211976157429a893112760f6c2e58e2515ae251a65dc1c712912a1e01e803f06e925ee01089bc838f071c2aa8a3d038e15544f581c70aaa00844bd89690aaa2a1c65d83db1496226c46088031eaf3324700c3bf130d32ee2aa89bc950f15544de89a307b6155465d8a4a92f7071c2aa8969038e15541d8905b12a5178e017844e838f00840e389b712c6279451783db0bc615747f484ef12f628fc543899d1b9a0ea47de830b139e1fe4801833714ee28e45f98d69147532ae1859002950f27d450d8ef31476278637e90a492f725ec1e1899c92f726dc4b190a115ae28ea2f1c1c71479144e25885691bb9071e4f0855d0a6a00840e3895512a225841ed8ad712b63d5c7d0896a838f27847f4855d0a6a008409b851313be276446f89a913c6277427785cb12f627b438885931eae3a6c2f181c710aa27a45338d690a1610b44f3497b93c215740108513135204dc4bd83c3131d25ee4ee89e311be27644ef853515ae27a40e38e008a273fa42ae8535150e0f6c4bd8cab0a2628dc44d88c1100633241df897e8a273c741ed85cb1eae38945018a491ad229141df8512995732ac7b5899a99570f6c65589951eae2692655c5cb07b60cbc22f8bf1140628ac50a8e01149235a465585329ad31bf46b4497b950e15741e183db0a6a25ec50585cb1c4a43ee56b8a3292f70f6c29a83b10276348c46088bf1006206c66490e112f543ce56b89a097e300f453f8bf0950f26d4543909588be26fa543ca8707622c8a543c3c30b9626d44d5898b1b1e25ea4f0c96913d600844f09095150e28d284ad09513d520464088456a193291c860c6671425429619783db0e22281476f85fd0f5142861ed89f51436327c7798a77147e1fe46649061878a26027bdc3370e3a0b5c7bd87a49c1b197432b81fd1c193ef66648dcc838f0fac1f685cb04ba115433390bf108609443e787d110a6315432881c71b321ad48604e0188aa327c70090be9f4b1bbc3878a049f43256c4b38f7f88aa42fc55e88bb1a460ec409d4f6b87b628dc65dcedf1182226a4bdc3b1078a04ec4b688cf12f632ea7abc5cb0b263a6c44d4cab8cd232ac3f188b9113a316c3a145138a2626226b4c60b1c1e197400481fd12ed02b605480ac98b71acc2c8c2530cb5144e334842d0616086c20387f90ff62b3443585131bda189c2c8858b0db24292543c3a907860efc4a98a4b130e1c746648593150d300621a8626965f29dc5668fbc96470f6c1eb89a693c30f6c4de481f848e08d443d43999eaa00d4290438d86660cd4075422d8e2e34220a7cc47025242843274021829e2bd40104067868208b40e683988043019c1a08021029e207c1c6822d80de018c021810506ce08b411e89e11ea92b060968b2f02bd207e03383410042053c0e683990719127606d8c10873304140b083671f4a01141168f57083e14821c6c067071a28f2080c23d06ce04044ac41d984ce300430782fb0732081a0e6c0f1025a0582033c8c5147a27ac0338021029e24045258711039a1c041379065025e117c8648a3511722a0c6528589129203fc2928b7d0cb2197422c8471054a207c0b241cd948e116c4a48a4b08be28d448081cd025a04bc0ec853d0939076652581cd022e117c51a80ff0b961c440ec86eb20c2329456888a7036e09440b2853100de115450941d99496073408b845f146a03fc2e5890103b20594031806900de3e245098b7308aa0f3c2988abf1135076652581cd025e04b408b845f146a172c48081d901360fe44a98d23117e206c2988455093b2c8c50941cd88be28d448083d3093a073437588b912a641845418b4c87a703fc0b0815f07a6018c59786f91c521482033c9eb1292053c01080670e023184137872b20ca)) (q (ReplayFast.packedGroup 6 0x2f4c5dc8ca5004603842c785970452311c0f887a90fd624fa57cc32f07b629dc5668aa315f224fa5e9c3db081219840c78d71158638f253dc8f5020a3d641a383451f3e005a3efcc5b0e7d1d0e3ef8e6f0e851f7e3ef870d0e851f7e0de87df21e22672078c34701e20d9a151c23b00c60a9c53d82a292f731ec22647df804206f44f28743000225ec3ef89ce92f7250c2ae90610e3a26dc19783db11e6286c09b897b188208241128a3915ae39cc3bf8fa90e0d25ee3ea8a5d05ea1ff40c686608fbf06f41d889428e8706f451e42c59e6a2a6a0dec2c51cde06f21ecc4f91d0106f64f582c5000200841ec81bd020a1d0c2aa8a810dda1bac266cb1309991d0e3a189bc8e9308f4723474394960f6c4a4889b07520efc46088b912a6261c40187f515060cdc2038749177106f61ec82c5004206f43a189a513160f6c44d88b915061554540892f0dd603fc64b4743858a06f41ec874307b60cbc3ef87110aaa2a04375889b118222e455a901e8fbf2fa42aa8a491626172c1ed8a150a7a447458c894b022e1fe407f8bd302bd1d0e16283d9037a2fa42aa802113762a0458986eb0b9626fc4d889ab11ae26bc29e8455126203fc28f85891f96329433688a721da0f7458c41bd87b20b1401089a309fe04dc4de83db13fe23fc0de8a4a8b171f544538ed087b30b147378d4f07b113361b3823d211d0f664d182c51cde0b141ec84cd0a7a284c4a48eef078a11044c383b11486254c1128d2a899b0f644bd832f07b60b14000911d022e1cac27f8949190a03fc77783c50762254c38e8d231182200c3fa8409072206dc0b3815d0312018c03490a487b304dc16284ff12f614d41ed832f17e227fc873911d024a0ec41e28953130e348c69582230422230407587de858b0f6451a8b1307b2278c01089b507b60b1451b8001146a13344cd889b11722a0c4a083bf12fe2d4449c8a30899b0f644f18021136a0f6c1628a3713e623bc09b81bd865e226c4608ab50fd629a41ac836f037a38f21ecc2c5213e133458984cd058a0f64836845f0e86269427785cb142a28ac50183db1aee04ec4eb871d066e42b479f88c11d36049409387f50b162eb41c8867902d61e7c67f4d77875242ba1ecc2c5099a1d0c8368f5708be252c09d83ad07b130362dc88ac8e87008484a45b990da20d473d850a87b326242e58a2b1206280c1ed83d916321d0c87544cda1620b1660684cd13c635dc16290f513350b161ed832f12820ec41e2813b12fe348c46088030fea101c5d682c51a5507ce4018ab50fea07ca266cf7f099a00046bb8c0d0a6a15742dc8d83131d16e62dc89349f5b2b5c4f445b9865e0ec44e0871d09de277456b870713d21ba43738455217e20fc3d285ff13ce1e2463d8da90b7218c27bfc70d1aed133629b8c0d1aee1c342ae8f7f1f5a0f0c1d58933117e206c2664fad925e26541d88ec5117e206c85f845521e53dfe1ed832f17e23d5c09d83b1075e24f449b892d07b20944266cad709993d5e1ed832f17e2172c277911d1a46416c79f8125118210744018ab50fea2a3c07481f29aef28d46bb89ea9cfb07c41314d779a9e268c6068d771c830f144a44d7787b6289c4ff88ff130e25241d8895314e31c745c383d98faa1fe453483d901c229c25b8c0e9086a2dc46bb41f38e3a32840f98bbc9bdf03848254d7781d239026b3c0e11bdd34ae5de88b51a4529c63ea87f914d2310420380e904220c3c1838a70981b25ec01089a90e1a14d42ae8931135e26d456b8f7f13752a1e134865c82c3303409a81608f870b0c6e646af85ae177e4e7848d8752250a000d11700010e365798a3a8003000451e42e3917e22f40e3c81b0fa209fa000c1c70e1a000213fc53d0cce11541714001800227aa0e2c4590cb50006000892b004200044a883db1a5625ac7ab8fbd09fe071c09b889b1182200c55a87eb038a0ea409d8b9f0812045c0db90a0838b232c4ab894f065e0d6471e893f14d206f60f88125037900066958f571f7a071c0108001038a24c41ed827f0ff22b3444d91150b962cba13fc3db129624bc082889b219e230409d87eb173e3eb420441c5800234ac7de8f57038e00840e283db04fe0e3435787f8871b071c7ab8d2b000200847de81c507b609fc3888cc9071a04ec6bb84071c8a0c442ef83bf066e0f6c46989971d8a172c3b888c122261e5c3e187eb0fea09545cf838f0722049424645df87b644a4893438d87520eb44b6427f934a44542e583a904ba444c09d41c591ae26ac4d888d9137e262c38883a916463fb446088b910062a0c66484071c8a376c4b783111d323dbc4dc40018042000449883db004234ac0008931065e3ef427f8137150e177c4a540019a563ef427f8021026e03fc13f83db07ae0f7c1ee8b23135626fc38885cb075a25bc00087f90ff61ff456681e115061eec7b2801d0e261cc43978b510b2a163434089b910423db433389ae800326c44d588d712de00048688a5d038a22b47b78713216909fe7de80ff1a563d5c27f81c7004204dc1c6832f04fe2a1e3fc87fb14ee07845438e3d127e09546b3832f06b229a410e90ca9acf280c3888d5084ff0cbc66485df120628ac6b385cb0276275c38e91131aee32842038e451182095413f81c5156a1fac3fa83610eea022c71e838f0722030c3cd87c7091b05ac24682b08bbf) (ReplayFast.packedGroup 6 0x3812785c79f027627d44798a1b15ea14d42e98e0502d60cf41c9875705d23a04780c1bf0ee13bbe6fe8d11136e1f4c51d4d6d94ee2b3416b8d6d0e7d2e5611a8b949db7100449984ff014a26742efc3d70bbd39b608d874c9afb216c6be4d8986ae2522606c98714330eb44a44933880213fc4998d89037a30344948a190276275e1eb89d71b55286620084ff1266362460680a514320ea44a549d78ff22b344eb4d89880213fc6c48e6d0b26417442a4ed185c20b947804ec58e221b5436b86b30d023ce439f4e9b957e2eaa740c0e51da1362649981bd1d0128666c481bd121a0f5c09d83db13160d2437f83cf0a8a0e1408b8e9b10a6094450c4e9b934a39b62e58f0a9b1326942c98711037a24340e185451fbd195632a86d0981b24cc8584ab7885a30343964933926643c455b4d878f6e1ee453b8c131769310e6408d13028d27c66c48c4292672adc4f88d8707860eac09d83d7038610243fc8acd1265361e6a78ab697172e2c6d54d7794f225425dac33b13f5006e00d8078970f361c1894aeb861623a255bc9f1014a267455b8aeb07b634da575c92f0762070c20487f9159a3b1255bc0a5134527c60de80a50fff24343b6c3c3120d02be02b8294814b02940de891313ca278c4f588c51cd226a2052c1bd1aee2adc052891f145e23bc4f98a17146e070c3888b87079e0f6c1eb83df07ba26d409d86ff069202bc104876d12c20fe46308385022e1ffc4bf82250422088c518870b0a6a27c469c8ec90e9e1f7406e905093e31bfc09d8349070a02741878bb515aa04c43408aeb0ac11ffe1d689408edb0f5c09d82170eda2502057c91f145e28dc5c383db136a0f5c09d83490dfe0f741ef83cf142e27cc4778385022e02bc52e87fd115a192465289410b2a16343b686258e2618923b6c3ad12fd02be48f8a2f0386285c4f988ef1d9e0d6469c86e313e2172c296884704a21d8c42980a7814e052203dc71103863b3c1b0876d1a72038c6e7831100a61fe43fd87ff15aa2b345418ca51dc61654389866f00f61cf42ee80ae9ba329744568f6e970f1c4450b89f311de36ac75787f90ff6172456681e115061cfc5dc8ca50cde12c441488231d9e37441088223170e1d5a6e8c14310461a4410a822704522e1e45580dd1cd9050e10f82170d21029655b8d771d36039c5c38a1b13ea23cc51f8edb079e0f6c1eb83df07ba26dc09d86ff069202941c281170286260410882230e1614d459485971b2e1e340a281bf1ba23b226cbca830e26365a6cdc98102870eb44a140a587b626dc1eb813b06921bfc1e780e7107a1f743c98dd1037e2d940528d9b0285374652e88ad194a250c2c78bb909620f5c09d83dd07be374438990c69db7250c76d8d5b02763bbc8634f358e221fe43fd8acd15063f8c39f8bb90b1e165c35a8691044e365a777c0e71db629a44db86ff19ae0ccc41e871111e627d450d8db704461c2c29a8b290b1e165c4118713114e22cc56688030ec631cc39f8409080e35d417281bf1d913b6e38887d514ba2b343fe88ad0e7e10242038bb9194a0b940df81b9096219bc2c78dd0982b1c443ea8a5d159a1ff4456873f0812376c6e78bb9194a06e43b884b10cde163c4134b879aee2adc74d8e1d0a8a070c6a2813b170e0f3c1ed89bf0dfe0d241c28117182a1e2c12890d29da301340a54e9b837a3a6a6cbc1e11fc60d6c2c78d969d372484740c45f12510e36534838d18812ade6bb81bd13b6247c51781c31cf62adc09d4e7b87622502721c1232239276e6bb81bd13b6248472183db118a26da5b1c30b042e2d8c2024e7389e213cc0b54e43918a337c4db4db799ae3f6c41e49db9aee276c0e18d45027636dc6f7c3db076223144984db793b62e1e0e180e7081239b43fc86dd170d35ee137829e93b735dc0de89db07ae29c609d83b1120d276e53881bd13b507ce19881f294e335dc0de890b120e0ec448888c3122a246c4628a71121d35de51a8d77037a28f44938e1d149535de0de8927146a28f40e18d45197f43e44a94be9866a37ba57cc6db0e3235ea255c4ab096218aa575c63b0c6611146db4a878d163e4a1c6c023113e030c1c64a0988822f6c504852094f7040c5814a2181c2390c6b348f5966e31023bfc613150d1abe02b8f10899b2bac5f9438d880e102444e80a905c228820dec021000206f447a838d0d5e26740828f59147a155453d84cc8e871a2c54546af871a06f43a18a3f0e22279401089b7065e28f42aa8be9147619143ea88a71db63b42322c71107b629dc5668af9113e149c639438d837a1d0c51f89e5004228f41c6899d0e1a26dc3228a2e8cc31bdc1b3465f80121dfa322cfe90e220f6c3308a77159a191439f8a3b0d66197c12986ae8cc31c441ed88f3143604dc3fc88a7179e10245dc89431b9a0ea433082c7139e35c419b8c97997e2eb2322c55d141a115429a84ef0e220f6c53b8251159a320439f812707b623cc50d8137128637341d48661139e1fec19b82d70c8a1e921c6c001037a00844db89e50e8628f451f8a2f11e627d450d827d026e325c2778bf10719325e197871107b623cc4fa8a1b04fa04dc29a855d1fd228342778bf114761bf450285fd0c162aac3d486e50f4e28e42c78597156a1d844568ea5085a2dc44148c411ace41525f8c711065e0f6c7fa8af90faa1fe44538c4114d2))) (q (q (ReplayFast.packedGroup 6 0x4fa528ca511482283c5dacf0d1371294680e8a5114222cbe50389af13de239c09f4a518a7613bc3888059085a1c5452888fb144627f44dd8123176a2abc344868301be03944118ddd0e9e095419c820f05221f043d44a51885a3e7c02c853b09de1c447868455136226ac4b78cf508d20e9c6408813103a205409d8acd1006304c6f58f491b9e389a43ccd1f0ff9093667a852e81fb046c27f80fd049a1bf44628c0b1e79093608d845b211e23148488b531c12046c2ed89251186246c48c825d0cce115429c8e2520aa1fe453b887514a2193a07ec11b01fa1bf483586fd0236301c6058923123219a42168f9f026b242c1df890681fb046c58588c5211e046c5a9887880eb156c0ee80fd19ce42841b383bf0056093403a8011011e04d243cc11b0bb62494461891b121e248c48c8665165e115420384091bb621e4188819383260722848cb53121d423e1eb813b07b623144c59075875224c2835cc07121936e60dc8db88b37211c41d84ef0a7614ac42685cf0b35347e3c787bb1a3d3d0641d88b317721a047a08b669b27200c6c94bb587b61c443978a8b150a229c45681b9037e0c2453b8acd10da1de43b88bb50e7e224421a82210d7219d4314505798822c5482a4f35914e22cc566880320aa31ca472c3370e2229dc17a8acd11ca0e4439f8c730ade20820fbc38f03ee098a6c8c3a7129932de88689b08b37166c54644cf899e335a288c0e70b1e32dc073858f0e6222cc4568ab5106a335c2888027115534762798c152212335c41e8333043a3cd42048ddb1b9e415a279c6ff0e220f5c1ee83df02760d2483085970b1e347418884031a723adc405860509e6039c1b089c50fba1e4c3b0853b16363a0421c4d1da0c2163c2cb83df07ba1c4483581bf1a723adc3028d1d09e708741068fc111563b242798e5c9a3b039c38883610fba1f6c52e8ab50f261d7c3fe84ef0a761ea4455804d1a3a3642835c3df07ba039c2078b650ff61ff410e820d03c21e3c764853b1b19418607387110e623f8c45987fb1b272ad46e78cd71b2620f209fc3db0e2241d46ed84091b9e06e409f906b114e2ee4398859715ca19bc39f88c10fd6418209fc58f09e21cc44538a77092e04fc09c8c34a0eb1fe4835ca7720c3048c24b505b8ff241566ed84090326438a597c3db0ff229dc43a8b2f092e14a467c5051837e0154631504b874e0ea44964d898daa1b5c34b86c283b308f41a08367080207646c4502d868208f41b3813708ba3aac1338d889e430c5c790826b053d05b6098816d01b13c8618b8f2101353aae7558b92870f09bc38089011d563e241c38f69029a41ca80fc27504e62a94126802b02c93fa610483ab06ce3fa409d4f7d954a05940af80690256026a673c1dd01fa0592385c23d0e16339c7be8ae09fd3036c38e833711293f7e5a8868b115a21b45874ce7847a339a7edc06310f525ee2ad8af28f631b9c374869f1f462d5c4bd42418bfe1154277836910ea2b34551824119ee3d2419987870f62098239cc6d910ea1ce41be4fcb948e11743318a430d3e3e8c5328c7b089a12542718e769f471a7c5328630987321d42ff8cf718722a8a7c9d07512911d6e2e985cf09de209c656878317623a7c3ad881487e7165c1f94ea98b2e32b2120c4ef06d209441be8aa31902174c85c4231848208c443d49338ab22a940af8165025e41aa0d2c11b034a0d047e18a470e0209bc1c183871ed204b448084011f2625247d183a91d5219620d2c1a502363f0c6a78a4a834b24cc7de8a470e0211741a084011f260d9c40f812d17ee0e140d28275220a0ff27decb53023524ce4998969148610b433491071f3f2d44345821b21553e4e07e89489eff094c14747398e72192a7abca131e8b156479fc06f1e73139422d847e820308f41b38f730c1e0402796c66712d13c2e1a0894903ba03f41b3881f046a091c096815b00ea0244854827907013b6e39788ad10da2c3c5214ed78b8a381e277853914512d8634f8a6516c137163318ed699cf3ea43854ccb96162652612ce0712d12d2e8168b7300d2079c0b249339f86046a3e1c7011849177e01480331c71046e499840109fe02944ce811b147e0eac4e781bd12420f0c2ef8eef0ff229dc66585b9a12226da08dc933023626dc2dc8a3c823724cc20084ff014a26740de89210bbe250c1d489cf0e2227d450d83370f861fe43fd8a7705ea2a0c5cf83e307221cc4397811b0ada165c70247c39266100427f80a5133a06f449085df12860ea44e783370f862604468c40719ce0b1e38887ef15062eb4163872e8b7324cc76d8963080213fc052899d0f8626041a086ff0b721fec5418b51147208f40ec8f2c8b73100427f80a5126626740de89211db6258c2ef89430752273c38887c3130227d447984071af20c0c183830f15ea14d46e28209169608f40608a3916a21a2c45388b3115a2b343e6886d18e61cfc46885b90c52165c33a8cac91a323cc50d84350866234403c82ad05a137166fe829f04ce3712777cd1708113b6e4998a3d1266100427f80a5133a3b6c8788a3e9db7100427f80a5126626740de89211db61f0c4c0830b13ea286c3888943080e400c1d487f90ff61ff451c813b14ee0bd45668a830f1e31cc39f8f45194a1c4c340868f0b1e209c4148b951b8a3bbc123801701823c2c4db833707c6) (ReplayFast.packedGroup 6 0x156c03a869f0e0a29947354075805e046c2ad8af31f8601e44d08c070dda01d44a3407982362abc1ed8079132a283c687830b0436133419b8f6a80f3046c03c86670ab6267c29c845507560f0409d89830616097444b8337183e06dc7448af680f3199c12e83db023610b42ff897700f20ebc09d871d066e0b5c3f187e70fde21ac3d28de90fa20e3c58786271802106c67c864d05d219cc1078041176d01e62ad896d180e1bb403c4aaf9f86156c4c589af13723eac10d83c112dd271e34f88c514ca3cf44e3863293c31ffc01749778bfe0c2c10d8c1b17d506761d7813b071e0e4415880cb0f8a1d3c29c8c3c81fb2a4c3ea8a77127e09641ed8fe70e821cfc188819d19a500be08d8fbd149e03f40178fbd125225ac27f8a15205e23144df8f3d1e1a2922149c7d50fba21d440c8e1a81fb046c01784ef1f7a24a45158a03120625ac27f89a5149e28542a3805908b223144df83db1e1a048c52486fd1e7a2914334842d155e037c072894b01fa05243c5878d14ee3dec09fc3a9027503f60dc81bf1e220a4c18480fd210e36e207ecf110ee2361c14840799f563d446e2402f823603f403c813f12ee1bfc605802e92ef25440bbc3db19bd00be4ad85471652162449580e7023613fc37f89e10e0a1164632860b1e82195c32e8ab50d7e1aec0238d5b107a32dc0e8813b04121a844bb86371ac200cc01781770311319608d89e10dfe1c144ad85471652165c2c4892b12ae232c388896718ca350c5dc8681196e1f5452e8acd0ffa1cfc6548406996f356c41e813b041232dc3194d43914e22cc1288acd1006381c7a4873f08121ad40df8cac98cb259c08d89e10dfe1c144ad85471652162449584ff07ae04ec1a48c6517721a0465b86330c6200d42268d1d892a39e265bc6f50c1a2d2427185e9206131961e784550a8e229c459825110ea2ad47038c8119ae1cec08b86e118ca194a4f0c95b0a8e2ca42c780e712ba255c4658965182220ce41d8835156a22b466b883d17722d447528333066a089c1144505837e0c4a09fc07901fa046c484855b027e2544579811b12ba255c46585db12ce13ce2778bf0827f046c7e1890880f301e4585811a80f303f409f8078899f087c41e8a5d182a1ff445683dd07be41846e78ea50b2e3bd209fcad7099e281c4f788e7142204fc10f901d0bfe20cc41e87db182a29ac83085050c4d04fe4f788e7140e04fc4d7893b01ce13cc60a91091ab644444bc48339652163c2cb80e7043e407441e87dd182a3fe43c9876107ba0f7c3418d8d1b81133e1a984010a8e30a402c883313c23fac3ad8ab11376235c8508803156a364c2048ddb099e36e24f0c3531066151c3888c9313c120ce02c89fd0cce20ca649c4ef13a927862a38c2901ce046c4f08c9311f6251c2778cb7182a44246ad9111130932de4a388fb0dfe1c14594858906a60f5c6c9813b107622cc6028bb9084e1a043188fb91fae18ec306860f09c617a41d688b72081324e614854701ce347402c8d430ec642824f0c0e7148223dc68e407980f203f23adc4c9196d093638887d90e621b84456886d0c4d01e608d845900f2246450389ef1f8613bc4d78ef313c2284203cc711023613fc46284ef0a7201e437e8f3d0e0a156c64940798e2213bc29c89d506a6046c200824d1fd601e43ad841d135636461978edf0f51275626384cb099234123adc75b11ae3bcc47d475b8e22046c2ed8f35177232942cb858f164e1a44337873f118222fc4018edf1036415470389ba80f314e42ed83db1646243c4dd89b111ae26ac498855b0cce115438286e900f20eb44b7407987be0f7403c8d910ff620548688bb103910936388821f203a10b475f89d50d121a0c6b7875b18e61cfc2e9824d0f0b107447a89aa849b1c4410f842d13aa35bc75f86830d1214e42778ebd01c21c54411828d0f0a1154779812904991d6e216853909de0f6c1ee89bb11ae26ac22a8cf50a5e1d6c2954d918e2a07845418c830b2e4312649c91b122a230c65889230cd210b475e8ebf0e2a03a407086890d063774411862711563e9a593d10919ba1c4c8614079842e0c2c1ef83dd0e22109c21784290c621a045dc8b27116601e440180a121a103f608d80fd129e2d4c527811b0e222d4c484895d12ae232c27f895b118a25441ed845909de048c6d889670dfa3cf43ef896518fa174c7048d9102760cdc5cf8fb30fca17f445d8c929c13048c1ed871120062d44768830f114e1d5453b87af18620dd419c82629b630f6c3888eb1108e20fc55e8803150622ec203840917723294639873f1e9202a43378ea881fb2b5c07e4b2f8e9e1d343e2839305d236c2294c81d118211a42948c7294a31c443d28aab0f4e1fec45c8597115a101c82c873e8fbf211c55e87eb11761f7c1ba421985da208207ec0fd026e046c10c8a4f8aae38ac704421981fa2944462908f0a76086459788fb13fa28444dd812320d626141858cc9150a41443fc868f0d0e29dc1288375149e0964656506b877e251a597c53b20d62cbc02c8f0d2142200c6649091877e25ba10cc53b07b60f741ef8b23137626c446b89ab135e199c02c83a7214225bc3e0830b04324242850c81d10fe22cc70d90958d022ee2848c8030ec61f046e78db30ee2389c77c4a5181fa2314528908f93422654786898aa0d724c4463893d126e)) (q (ReplayFast.packedGroup 6 0x1e430b811b09fe12a42d68da11f46299463d86619a3a2c2c22645ad805e046c03c84a91996046c0178079095226945a9890d118a262c46989911b6112a65858938893b2f2c5cf4135847a2e4c755866117e901e608d84ff026a01e456b8a4116a6231449189b91f92116c09187bf141e3ac442387eb113e2e7c7b5899e80f304d424e88c509521dd403c80e70f5e039c2a38c1110762ad46ad883d0276089488c4079823623143ba845d08b22d4c2d6892507b60cbc37e84ef120e0ec41e2813b12161c7411280791a121f542fe8a77194619723d7c53914d22aa460844a9823604d401788c516a6127427f863d08b612a43df879b123112a621687af0a8e039c5d78877107e205475890bb085a198c2ff89ab08aa3124703864b1762119435a86b7095232b23d7c42d0cc617fc48788f508aa14e4112890b0d4e0c7c5ad86cf09aa1acc745477582361ebc3ba879b0aae2bcc3efc17713751ebe2ad8b1315e628423bac9251aba24622d6c90f12f626ea24ec11b026a12743ba8b53118a1ebc486899111a6262c2a383db024613bc49783b102761c7419b8b9f0b5a38fc3f186030b9e174c3f78a670722304406280e50e991ebe56b83c3128d1dd656b8b0b1421127608d813509fe18f424e845b0eea1ebc4ca87bf8aae13945868c0b08ee1b9c5ab8f1a8f5f1c342ab83d08eeb23143ba898b02463ac442387eb173e442c09d4775918a17fc27783ab02762c8c38e8d270b5b0cdc7d9449d823604d45a987fe827b1c443898827104636dc3ea8a5d159a1ff47a4859b081104d608d8b53026a248c4fc88f7148a2b5c4628b0b148226e46d88a0e826b04d409e8ad7149104f608d813d09de2d4c49485db0bfe12744df83db065e16b47d9449d96a624a409e80e70a7613bc37f8b0b142a198c22a8f830a0a1ce4418413d96a624a429d89a50e0e2b5c4628b0b0dda29244df8a151d623c8c41f820914ce12741b34135827a1dd408d802f026a039c13e8ad716161c3451188fb13fa284429a842d0e2a20cc58d4775918a04d4017811b04fa2c2c29d871119261dd43cdc177135d1dd6594858f01ce1c442168dc51822225401f8833065e26aa339c13b066239746ad450589de30443268830827f2d441128cb4827b04f408d802f118a04fc4d086fd13160f6c4cb88d3132204d4388827d18161c144ca84590a6a048c21687df18fa173c2e98e0904330f6c38885050ff21fec53b8acd1506320c1ba873f1d4a165c10c450587b61c445e784091da2141209fc135005e09f456b8a2311f626ec4a38075077e261203ac68b00e904f609a88c50e0e1bb409e898b0ce61c3209ec5ff026a1c44017811b16a62c2c3ba879b027a24ec2778fb3066e04fa09ec6631e463944104825302791e6e4d789311fbe42423bac3db164626bc1d38fdf12dd19ce46989910236155c6d889948c9b11541288c6f187104d608d802f16a604d4486891b122a230c388827d0bb6231448783db065e13bc5f889250dfa302c382891908b214d42168a050e2a17f4528413596a62b5c585892512323f7c09a45ad865e0f6c71f832f01ce14ec61887e314ce2be22cdc1b91e0113361978cd685ab14e4608419d8f5e098203aca8b03723822017c11b09fe00bc03a8b53149e020e4e382d480eb01d408d802f12ca020c09b819d129e039c26687dd0ec2293c4d9895a899b356c41e90e50275067603a8d63005d020e03a811b005e24247e189510ab625945798967161617fc4ad901d085a020c4a788f515420f144954083885a3f0c4a8855b0e121bb429c8fe91f5501d608d8b0b023600bc27f819d06a60b54041802f033a01d4266813b1276166c1e289788b37046c507821f107a1f5417a871d07ae0cc41c78391156a239c50380e70e56176c5b182ab037206fc3bc8775109e1e6c7398d090bfe203c2cd44cd810600bc1d8893a810701d408d802f033a30a427f835305aa133409b872b01062512266c3b11289020e2d88082833b046c01784ff033a0b5427f89c6833b01d4017819d132a0f461e1893a833b046c017819d133e442c09d88d313220f44236d0fd125d0f461eb871d085a19a402c85470236176c185821b11d21edc3dc87bf0f76299c43588190ffa2da4315846d080a0f4477b868d037e083e41684de833b0eac09d83d7033a083c19b83d700b2360418588e90eca1eda0cec19d041f0f0c4a2419d8cd2176c1e183c1126224dc463892d0dfe10b402c85470616086c4748d1f1a4a1ee43fe881d107621cc609840508da2c6c313862b037e12a426f80df0c0634ca03ac11b005e13fc03a835305aa083c2ad8fc315e606744d78a0f14220f6c8878c9e833b0d4c2ed84cd11f6288c4fe8a411ff626ec334842d15262ea41ed832f11ea1f543ed8a5d0dbe180c3008a7705ea1d7c3fe8e3d127e096402b819d1309015e18588e9080a015c0c781c8899b13341ed8c9f0fc607845498c4115420f144a244cd8cce26e410f842d0bfe189c4398ab5177a449409d420f89fe046c017807506a60b54107891885ab1a7c53284590c6618c401a844d092a16b42718e7918da1b5c79e82d520de0922107c91b122a230c0178923196219a42168ba900f21f543ee87db0ec229ac4e886270bfa1b8436f85ff124a1bf457985351442142c5b885131a8101e65de8a7080eb046c01784ff13c2) (q (ReplayFast.packedGroup 6 0x230c22a866306fa04543fc8853114e1adc72290b31edd0086010870c846316dc48341cd8c1a1a545cc409f8a7a0f743338455022a027c35a85950c49071607b81091111027e22a811513661ad475b8c55183a3b72010c02f123e1c1c37f86fd121e008449240678bfe3ec45f9400186a6027c2008067039a28d408281bd0a9e00043308a4a8003019c1a9809f039a28d42008001137a06f42a783db020a24040e289690e9210040de854f020a24044b48f590a3e1624388867502ca1cc40db85ed1166200c20583031d8907160338353013e073451a81050e22100400089bd037a153c1ed89010462290c7238e99103e261c27d8aa7199214842c487f90ff6110453b8acd15061cfc5ce86b317e60dbc5238253038908c60e680010802019c1a9809f146a04144de81bd0a9e0f6c65589870e021be427d823106cd1c0656d89488ceb01bc0318f5484872bb47df41cd8ce6019e0008353013e247c493870d00ce242448783db039a1534490889b1172241c541810b077e242c5a88923047a3d341b380f51ba9019e4d6890f0e1a00862a6892107b614d42a889190b963892000c353013e100400082430cea28d44b480670a9e008233ac2430ce71004139cb530379090e462892680030d4c04f8001048609cc51a8a4b020a10040de854f0cc316a41ec88e1058f3bb439b4273848609f42008660848700040e6c76d1251000613e8353013e100413982c70cc228d40008341020a0d9c178872b0486153c0e68987061608245238a2711fe0bc47a9871104fa290c80f868b16a23f641c188a711660f3c56688030f9a1cfc639840b059e0ba433b85d30142334a330cfc300010bc637f87de858f09cc4d68926855712c470242738e2209f41a08353013e100413981bd1f8628d4082854f06ce082416386eb0a42147c21380350b120bc41558a4285e319942ff862710de1cc2163c341020a0d9c2a7872b0486261c1518a43039b207c09690f703990a8e3328e9084870d047a9810506ce153c1218231054624ca155c81f088204b47cd81cc8547024456042738e220d041a9809f123e249c37f8907075224441eb8b910f2a24644908af50a6a2e3422a85cb117e0b8c40d82531aaa14c2131c70112f609bc5ae8069013107de04587b309de098c0fc87a6834b0aac12d86b705e1027e01789a3013e292c0178d4e831b1cfc35c86770cea2eb427787f082030cdc53b82f5159a0b5c5d6873f05da19dc0fb86b90f6a224204fcb9312a600bc0d289bd066e1c4451388ff124e268c08d85db174213fc04f894904e625a43398661054637ec0808a430d16400c5a88a8b061e0c1c16388a703921fec17a818c84e7046c01788ff144e252438889ff0bb63cd439885971c02211438988e50ff1027e5c98953005e06944de8337144e23fc49389a30236176c5d08949013e25a4339866104e60a8c6fd427389fe09ca04fc33704ba2fcc04f8a7720b509ce5b48a12834b00bc49389a31726069487f8baa834b0d04017811b080218f438081a5142615641398bf707063da409683fd0602375c7b9887b00ca0d9c01a8e3884e7240413982751ee624ca5d5c02f148e292c5c9892713460d0408d8ba109fe2eac7ab86731e8a2da67ef8b689757254c38e802f1496289c47f811b0bb625a479a87310b122eac3a088c1100633248834bab92d2249c4a481dd148e289c47f85db0802171482a8cb90ff63c2c883886b22052e861eb8953172700bc88289a296d304045214b63874e261a5a4c9a312d234ec4c34b358e02331a57cc58915192bde53b8acd1c5e30c2576c3ab16452abe00580151afd2a860e48371831e35c436e837083ef0cdc38e81f705ad29c65668a77033206545d583708ce719cc4c34a4f87620ebc49641938812101c05481928c4b14f48764363860e1892121c24306c51c6638c8ff48a271324289403b8cc62cd200dc03b0035197e11f865e944b1c04833409986920262510c537217d0d8e1b18e4e93e3337c57645ad8e2216b24f0c53f1e0d271e3738fa485f70d2c17d49b38b1a3b624bec2252131144e20e851292f715648534977801a3df204fc3e52225006e04f801a92db10746ee40999ea602624afc30b12f9225e331895e912b0cd451043898e020e22407c6ed209d05b61a6816c80830104407484f81ee426a419c5531cfd07960f28d8a8467183c119477f8dfa1dfa416c5a91f411ffe380906e8bb3176480447a38d3e1e8a2f1d0051c550be625f85e284070be410147df8e02291a3dfc0e10f370cd41ad46618ab2198238dc02716351b6e6ba8d731b8119ce4a483bf134519860378ce68b5b1c6438d86db13e105de01d90da80f31ec4383402f95ae00bc2d688c502ee1f7a017c11b005e01e4254817721e516b608d8b53135a05de03c802f023613fc31e817716c21a7c7d1823f14ca19820bbc5ad023600bc13e8b53118a1efc0bb802f04fa16b408d8b53118a1efc4df867316161e6a339c5ad005e01e4462853b165216242778711126218f422e87ff0bfa1ba4382882d0ce51ffe07384ff1a3a1ffc104823f06c2113452e8e5b0c6120b608d8079118a1bd4306882d16921a043508bb91a2a229c45b82511dad20b627185e920a51ffe31986370d02109c5dc8ba118091efe08d85db1252230c48a891b09e6243a3bac73f084e28922d6c63d005e) (ReplayFast.packedGroup 6 0x94c114820f0bfa1b7c50984590a72196c32e850b031e1b9c2c486c50e6d083e0108a3509de083c4a44229800200844d18a35124e10040de805b00ae25a40ae89bd07b605443da87d514ee227412987dd0ec22b345218a13085a291c480853508b213bc32d850b0d661afc2c48949154a083c2fe86d90cba1d1437385c515661cda107c0210002268c0a887df1a690576523890105e20e1c4bd826f16ba4194031812d08b21ffc43d4151804228d402d8a4700ae25a452180011346100449381bd144e23fc4ff8a4b02a226f41ed832f02ba08241128987063e07dc340861f04521884509820f00de13945868655054107de19783db0e222ee45428a8b114e22b40548a77159a22741b882e103ed08a60108a351486016c52589270002268c20081bd00ae25a40a889bd07b60cbc4ff842d09de14e438a8a50841f000401089a3044e1c4451388ff13fe14d444a871509de294430f861b12da165c7054151948e24041c3897b16ba01bc0a8415d8e220f6c1978c410fb21f5452e858f0b2e29dc56687fd115a227439f8bcf1d4a0b844104151948e2404178838704de05745ae815120c90576523890105e20e1c4bd826316ba057c031812d1f1211643ff872880af008402d8a47148600044d18401124e06f410f815d14961ed452e87fd00ae284c2ac84e5031e1b3477686a70b3e261c5bd81b721a1063e48086bb0d7e2a9481a85fa80af008400089a3124e10040de8a351486087c0ae8a4b0f6a29743fe87db0ebe1f5417a8a770bb6289c47f89ff0cd210b45d482290dc21804301818f137a0f6c44e8e3d04b2015c4c383af12a60e441c780cb032a17b20c7c021148600044d18927080206f451a866902ba292c10f842d04521ed43ed8a6b0fba1d843ea825106d2063c30186010dbe1b84216862b144e23fc49389ff0a720b5444a850b16e21d3c3a885890956144c4a488230f0e2ecc0ee85671d3e17d40c584d0831f19a4525821f085a08a430186010dbe1b843da87db14d618ac52e87fd0fba1d843ea825111fe27fc29a88950a1e142c5b8874f0ea212ac28988850f0e2ecc3498e9f0616066c0c7840482bb000401089a31486087c2008927037a176c51388ff129243bc86b874880b7008452180011346100449381bd120218f42ff8479041e292c02d89bd0e1213cc03784e51c722d6c2138987044a31043ea87db14ee29ac71e8629022e1a043668e77092a1af42288aa50bbe0572279c0210002268c4938a350c7a17fc23c840109e606f2384c401037a28d42ac84f394263f2c21688f5048308944c9405b8042100449381bd041e292c52184790c7a3d1402d8021124e11e413e863d000228d44d18401037a23fc4ff8a131f9610b47d5853908aa09041138215102620c48448d670ecd016e010892708f209f42ff863d000228d44d18401037a23fc4ff85350ab2284c7e5842d08aa0904409883110d211a45d88d671f1e189c02d82150ecd090622a8739048108a63138a6d0f69083e0108a4308f209f451a80011346100449381bd0bb6289c47f89ff041e13cc4de420f8042290c23c863d146a100449381bd041e3cfc01089270e2200044d1827d1486289c47f89ff142610b476d8fdf0d063eac29c8227042a225438a8228841f00844938a4308f21c4400089a304fa28d420081bd0bb6289c4ff85350ab2284c331842d1db6090422a87150d121a0c40984651762209c10744798042249c00089a3080206f451a8969043e1c2433285ff0c7a1e9c52587b50fb61d7c5358627084e10b450980010042268c2008927037a28d4272845b09de11e402582950616261c3ef83af12a51f7e38e8d088f6b2ef465f47a7800200844d1821f0802249c0de85db144e23fc3888e170edb25248778749930e1c961d689528e1319942ff8a2711fe27fc29a85591426115421684ef19ea189c01d8e0710d221c42e785d310ea2064617864b08ca2ec412d86b5143907162d481c48e0313e481f85250206108c11980148d5f1bc43928727207e14720e2c1c50e0919ce565873e82db16a4585816d0e1117b62f682950c4b0c2c1888dd88bdb0144357458b9a1213b45a0419d833a208a1c6c2f90311017e081805e846316ac49841f3875a24c20b6c6eb0dce38c2010c673004103f638883db15263b7c3ea88b3118229dc75280fd113d03062ad81bc80430004010816d12520304017891f0e0a1b9c1188da8838b1b9c6d440c180022434010816d1252248c47680c10bfe00bc48f8af5121e16a438286eb0dce2b6428e873701b6109c3408a690fb629ac31482250d4e242a0b6c90d00422bd4487832f0e2200bc48f8af30e0a249437586450b150086486802f123e154422c80211252231448783db120e16dc0b689231b521bbc62c89c71a3905b6017891f0a9a03064908907076224441e28d2b044a242a010c90d005e247c2a689210b96154448c84590a6a0084484891b122a230c200872b0e22241c1c686ff0bda31846198923038a3e1c7a689251112115406084fb069a05b44d981f312220fe40b9809b1602027408b8531108e20fc55e8803150622ec7228ca51faa3c5439e41f38b960f5c6918d2b163223043ea81f300462a3a1c6c90d12362454461890f07b6447444d81271182200c55a87eb071917b64d6802f123e153449085cb0aa2246429a891b122a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x200c55a87cd06c203a400188ab0f8e34e4188840f01422e0484b40af800200844d180570c2e28d42008927037a176c51388ff13fe02bc10481c90dbe05741ed81f70e22085c79a8bb90e6212c4338858f0d2105760008021134628d40e480af03ea284c02b8401124e06f42ed8a2711fe27fc4de818f12d20574302819704121c4430b853903262ee439886810962163c31d86911046109c11188950e9d065e0e48021124e00044d18401037a28d44de80af031e25a40ae860500ae25240fa86df0bfa08245098a2711fe27fc0638987044614e422a81970b1e165c6238f751129065e29c8ca517d237d4453874f0ea210a43c381971045072602b8021146a27fc00089a311fe289c2008927037a176c05781c9137a083c10484ef03ef2fc452381f70c16401a107c711065e0f6c76f8f3511821ea45dc87310e7e13c4258866f028507260e48021124e00044d18401037a28d4057818f12d20574509871100ae185c2ed8a2711fe27fc2778539041e163c2cb8193177208a44c3869114321c6419889528453088c38982cb1046101c45587a50ff5064e45388b304a22b344018e071e92064a107caab06aa30d20e4c021124e00044d18401037a28d4057818f12d205745098711144e23fc4ff83d712a614e411487d5114e1efc5dc8731143212c42c789870e26088c1088a62831f1c4400080211346015c30b8a350802249c0de85db144e23fc4ff82171292261c0638f3517721cc4258858f0d2219bc39f88c110061fd486c8724818f0f5c39240af8042284c38880011346015c30b8a350802249c0de85db144e23fc4ff80af025226f406385fd0dc20d643ec89490faa29742c7859703ba094456687fd115a2ee434086710d2205dc4b4815d1e9214e422a8e07190217140c98117079e058c1c082990c6905de370835914ba22b45dc8671091e1f1c3fe87db0f961d7c8778cdd1bb60c2c86883df1d6e05dc050828b03f22e02094c71107b631043ea8a5d14ee2b343fe889d0e821cfc1768192818f031c0108a130e2200044d18a350802249c0de8a2711fe27fc4de815d09de14e422a820f0fbe225438a8df512a6165c0c78251159a08a47038c810e7e174c15f8128831f000401089a3146a289c47f89ff0faa229c1b08359143203a44558241130d031e00080211346100449381bd0bb6289c47f8969018e26f41ed90572219031e06382f10042015c523860b0002268c2008927037a289c47f89691292176c87789531426116432b86b30d7e098c0108a350a7213bc02b860b0002268c2008927037a27fc51388ff12d225240ee85db21de254c480818e818f00844b48a131e5a000401089a3144e27fc7798401124e06f451a88ff1292176c877895309de14e41078715018e37d479a81518b2e0542057c02114261c4400089a300ae100449381bd0bb6289c47f8459015e291c0e4815d137a310452e88dd0ffa2f4c4c341c9815e008400089a30e22015c30b8a35144e23fc4ff896903921b841ac87d90faa1f6c52e858f0b2e2b343af87fd115a376c5dc8671091e1a4485186090616434465681f901460a2a0e4c02112d228d400089a309de1c440e489bd07b636420e4c0010042268c2008927037a176c51388ff12d243bc4a98057015e291c305894905e2195c35986bf0392098e4af9096839302bc17880010042268c51a85350802249c0de85db144e23fc4b490ef12a6015c523860b12920774277890113fe063e1e783df07ba063c38a8df50b2e07243ea88a7143243144c341c987ba0f7c1e78021124e00044d18a351292015c3058401037a077427787110bb6240451388ff13fe2a8c6a085c504c6026c04e8d39039222ac07483ad1691063e2778711085e063c5518d41115617143aa809d0136098e0978b8e815f008451a80011346100449381bd09de14d438880570c2e176c51388ff13fe1154057827d17e2098c37086050c0e0d643ec87d50fb629742c7859704a22b343e587fd115a209c2478c811c0e3d240c98bb90f061f1c2e98cad07ae1a4474f82b3061e2d9405082cc84c7008449380af0002268c20081bd0bb6289c4ff8a3509de23fc13e8bf1137a115429a87110fbe254c10788950e2a098c1288acd045232047038f490e7e064c2e986b50ff604a41f98c8284c714d40108a350002268c38a889509de289c47f89ff0faa20c4453836106b2142c50c80e90666165c4c3874f04831c4c4114229879e115412888751902381c08b873b1d8e0e02107c45509de1c44217818f04a22a8c6408e0706660cd42e9814f8ea24372057c0210002268c3888a3511fe27fc4b48f2d029e1b8430283590fb21f543ed859704a22b343af8e071e9232b418880ae829f000401089a3146a14d42008927037a176c51388ff12d243bc4a989ff1de63cb44a48711029e1c540638f3517721cc42588151964e425a063c45502a21f54409836106b22ec4063414f88aa13bc3888429085e063c12888751546320470383350b9e174c0a7418f8faa229c7fb836082a3115412888751c0e016e39d864a80af00842008927037a240402d8a4700ae25a40a8820f0ab213940c786cd0daa3bb418b859f03aa2dea107c0210002268c0a88a43048200844938001134610040de8a3500b6015c4b4815d137a0f6c5218a13085a054452387b50faa1f7453b8761113a) (ReplayFast.packedGroup 6 0x99c49f89bc815318347e64099832609f40108a4b0e2200044d1801d124e10040de805709fe176c51388ff13fe290c0b7895307ae02644de80a90c8a0402054c33107ae085411387110faa229c5478bb90c3e02a407580c90f4902660108193124e00042008057013225220b7c021032600044d1801d148608944c3831f0412015c2008927037a083c0b78229148e184411982638b3a41c2119c021124e015c0c98c7903ee00044de8a4b0e22268c20081bd0a9e2df428f86eb08b22812114c0210002249c4d18401037a015c00e82090326290c1128987063e05bc4de820f1496176c51388ff0bfe08a4276823300120adc12082630b123e446528615114e094c53b889c84c700844938401037a015c2a7851c84830be422784bd05b908ce0008021134623fc5138401124e06f42ed8a4b0326083c02b801d0412290c1128987063e05bc4de85ff045213b450986630a9e07dc521851f0a423a5c2ce85a705f21a0450082bb05b908a619787110f4a02a20b7c54f063a07dc0b7826b07f20a74375867482df24040b7420f804200044d1801d148608944c3831f0412249c20081bd00ae153c1e783db137a0c741a481f716961bac7aa86751d060dfc14e41f781e62ce20c9c0211426292c3888001134600741048927080206f402b854f1202289c4ff8969174a085c0c9815d0392183c4c38aa70d46344452390c91de626f47c4845503ee254c1eb894901fe2b6c4708701057219fc10386b304a619ca0fbc0210002268c00e8217181907d62208b3f14f6388a0e4c15d154e21ea0c9c02100ae100449381bd0b5625220bbcda90e4605da0c7c103206505de2d4854f154e057443d86611b5203fc1e3871f0e4208cc500415d8896057200ec02100ae100449381bd003a153c82f866082a316a47188a6109f23bb200ec0010042268c2008927037a176c51388ff003a26f41ed8176803b00740a88021124e01bc20081bd00ae153c4808b0d08b60e1c5ae4151803a000401089a31496015c2008927037a176c51388ff12d2252487780ff12a6315c2208a4321ae425a00ec0010042268c02b8401124e06f42ed8a2711fe00740a88949013226f40bbcc4103c202a204cc1bd0b56153c07f8b7d1c6e077471a890107a62d2c0b2812d06f6018c034887b01320bec11583c882df2a944bb8fdb02c90576081852482a300740108927080206f402b854f079e0f5c1ed8953137a0d244a48e3501fe2d2a03bc6eb168100760108a4b0e2200044d18927080206f402b854f09fe176c51388ff13fe25a400e8077148625248778f3501fe16ac4a98bb90e62149456d84b1088e13e450083ad0cda261c41285cf1b1d01de000802112d2284c52587111346100449381bd0bb6289c47f8c0f0ed900760108927080206f402b854f12020f3c1eb83db12a626f41a48077003a162455386af1292077407f8b7d0a4a2b6c223844b083e13e45008695057a0e7433f816f0d7a134404d84e917fd04a63058d110c621ffc01ac035083d007602b83d712a600841ed89bd000225a44d18a4b124e10040de854f09fe240447f89ff194a1f644598333066a2ad43e083611292036c07585ab109e149400c83ad083e11644c3801d0ffe432203bc3d712a6008400089691426292c38889a31486303c60640578042100449381bd00ae01dc525812904122d82094c02100ee292c02b8401124e06f434f89010252139436b86cd05ee2a945bd85b1129104a609480210002268c4938401037a01dc52587b50faa0bd402b869f0bb6289c4ff81510dc21b640ae85890e6e1c7c39087231402254c2518391071e15b433c875282bb284c51a86df0fba1d843ea8251144e23fc29c8be90a16109c214842f1f6e291c70385cf188d05460108001134628d403b8a4b09de1f7c65f4129804201dc52580af87ae32fa03bc0570c2e008451a80011346100449381bd0bb6289c47f89ff0e2202bc03b8209025205444b4815d137a0cbc05481e1150629a43df8bb90e62140407487a517e207d443340a98ff61f8c45c8bcf0812227405482e1154105762ac806f161a2d5422d4151831e01da094c077015e00842008927037a0f3c1eb83db12a626f41a48193031e25a203bc021124e00044d18401037a015c05781970ab2176c4808a2711fe04a44de807712d201bc5868b6b10f604b4512845a80ef01dc0108001134623fc5138401124e06f42ed8a350e2227fc8778f351292254c398858f02a101de0108001134623fc5138401124e06f42ed8a35025226f402b80af032e3e244ff83cf07ae254c0c9896900ee05742c7859702ee30320c9c55900de1f0c79c4077804225a400080211346100449381bd146a02bc4ff8a2711fe25240ee805702ba162465c85c50b2e163c1eb89530bb604a44de87110c2e064c2778a4705e2182c0e480770e2630320e4c4ef114e22cc6a08ab50a0e0d820cbc065088a3ed20c9c021146a13bc00089a30802249c0de89ff144e23fc4a481dd0bb643bc4a980af00ae1c4430b815d0b12163c2cb8cb90b8a064c03b8713212d01de5dc83dd0e22208c4148eb70d221f2418890c50faa1f6c55187cb066622ac03b8b808327229c4598acd15462ad439e8333066a0d8435a8d0682bb0f7400080211346100449381bd146a27fc51388ff1292176c8778953194a1f644598333066a)) (q (ReplayFast.packedGroup 6 0x150415f8077065e27c46208d510fa901de2a689311ef216ac4dd87050bfe198c03b43f98a9a0f6c5918f7913761c142ff86630dd602641fc8930875f1c446b78a1b117e070c6be4395872a3a9434188b311622b5455a885b015a3b221cac8231d6e22ac3a7805501ba317a15fcd6f13aa23043718eac857b06fc3888ecd0b96136c5a2422d8cc6115438881c31d9a172c08a89b310aa129c2f286b5041f136c75b420d87ba0f7c3888d3901163b3c44787d514ba2b344568bb91d4a1a2435c891c807f090c00e8001041a1d6c01f89f901fb26e47e48fef13e100fe3ad871109fe03f402c820f057a00fc10ecfef13e226da01fc059043e1c4415e81930eb60f6c01f88d7136e18f403d80030b1a0e5207ec75b13de239c07e89ae841f087c334821d041e105c3c2420f8a82176c3ad84ff13e2235c1078f79137508763888c0f0bb61d6c27f83db164626ac46b896f0a820eb47bc82be841b090c3888001003a1bfc11688f713f2287c50785410f2a28e40e1809f0b963abc56883df07ba16542c6839500f608741068ec91dba136c56943958b961c443ea8a5d159a22b41aaccf3214619bc5dc42bb8e221154333820d043a150402c840917f61fe43fd87fd02422b340f08a83102e1cfc3a08f491d922ee423586b50b9e13640a142b78e2210245c28fc518461fec2e986b7062207847678754852b308c14a8db90f720784767422d84861c44000801d043e08b415b8a0713de239c5068ecd0b961fec7578dcf1bb639141d742b7843e1c4400080590a820aec15b81c31b563abc5fd87f90ff6132401e90bd1d990ade0008059043e150433481930dfe0da438884ff11e627d450d8395041e065c00182b712a61f7c5de85fd0c021f5441285691a810aee0008059043e150433481930e2213fc1eb83df07ba254c01f863d056e070c61183110b962b442c6835508a20aec04584190836122c44786b91a0911466c28d1321a90d5626284c705f50aee10f83551d6d0ade3888c0f1b3500fe2a086690e220e540e185cb15a2163415d803f056e288a15dc419082e0aec4fe403f8cd2087c02c81c318460c441ee83df032600fc47d8ae506ab01ec3418ff8807f172c01f8354875f374403d43958a8223cc4fa8a1b041e28ea116c243043e1c4400e84ff0bb60e5450389ef1ef2406c508897d0bfe3b0c4bc86891276065c1168724872b00741218f790002087c3348711181e064c2a685db09fe15041d785ab08a2254c19890790b162ef43ec81b9037e1b7c20e86010c0617fc3ea89d5104a23ec2b6839488a313fc2ed85410cd21c44607821f07f213b41d689d512ea233c107898487f316ac5a085ff075a26121d7c541118e24dc49e82bf841e251a121c2bf134a007400083af137e090c0918e5f1cea28fa1d7c2bf134a00041d78a3f12960ea41f9c9d712a50f4e50a8f0d1ef229221e4c30b18450ebe37f879500390afe15f899f0002007472f8a390b9625141d4895307ae3aba1c3cf0518610dfe53f8abf19dd0dc6498893b1286054602c815086ab016429f85cb03861c443328455022a1ad435b82fb09ae136c18e8eb715ca04844f0431d8b8e163442042fb8bca216423542cd8a3a404407b841e857f0afc166801c85f3258c4a882f78b961372166ce5f00020b3416ec98b133a0f6c0918e74859b00041668d17038626dc1d48dcd0246254c24e8b50859b0b747f782cc85bb0f6c83a8b22859b26dc3a18dcc857f007415f899500023a4c50685cb1d5e24ec1eb83a912a50afe00e82bf1d262b5c4d0894714760ea41df8953204e2612165c10b1eb23bf215fc7110002198c7498541056e0afc4698991133a11542e58115038626cc568837d1d5e1ad42ca87f910a63adc0568648857f198c2ff82bf0b9642741e78eae857f0ae44a1809902163b5215ec9ab02a227d215dcb5f21c100fe01e803f19990ae66e6899c813f027c7f742b78996045450d42a18ad213d4295401d803a00bc51b802f13e6285c20080a50bb60004126c8c5136a09061ed89f081fb3bcc07e4233904a166430082291095000e334821f0fb209346528333066a10c4459800310061f043d98ddb1bc508a676788ab1cb9083e10f86690326065c761868308aa083c41285690a56211c55e8803156a22ec6e78ecf1a7231ca107c669043e09343ec8ca506660cd44538f5f04a2170a0cbc6e3206e1f64341856b1049064e334842b0d123afa0bbc02f133505461ed812313c103263458df2803b000400e802f026e266c5058a3714622b5c38388c5146626d42ff86631ca2094c0648209046e02644bf40c99d562b8204cc68b19810076017899b146e28c44b088c5136a0f6c655801c80af3c345194021824629dc57b8c5b06e900764bf83bf1281000620080010042268c49381bd00ae007404c815114862e94064822512d213940b7cb5b130d05462d481768193153c33081f7020616a410489011346290c5d28151044a25a4378871f0e42261c28e8a01063e295c12082b515490266010801d0412249c20081bd00ae153c4808099019211040cb8b030c6d032604c80210002268c00e8209124e290c5d2822512d2261c0378b5881330084525801d0412249c20081bd00ae153c4808193013202a413181c90c1e18cc3408bb9114e29dc064829f0d960c5c0ea85fa8193000401089a304a6) (ReplayFast.packedGroup 6 0xf6c0918241133a04d413f82531ffa1fe213fc3a91ddd08c657a823d1bfa146c08680f9084a18da0a1c6a10c61027e10a8001013e050a10ec3310e221fe46a8823082872bd457980ed026e050c15f8e94828703b41d783db07be0f744a889af1356235c4db89bb00b2070c0a141f38e4e2aea076c5410a7e283204fc215007e1c4400e80010a6a116404f895307ae03b417c81f30dfa182c32b8e0d0d66344439f86811d4107ce1eb82be81db0f5c10e86ff07ae116438880ed0c16195c35981f3075e1cfc4608803156a36ac6ed8409151e2ef447989f5133236e20f9c3d717160f5c56782b881db0f5c7f783d703e61bfc506899d1476016433382b9061621e4422409f88b214d407683af04fe0aac17c81f305760f6c04f89ae85571164076827f0a6a04dc15582cd1d2909fe37e860b0cae383470786330c6e2b7c1a7827e863b1c9c37d42cd81da0aac15fcfef057728344db8f0d14750aae29a83af08b20f6c1ef83dd12a2262c4d789ab11ae26dc1a180590386050c4dd86fd0c16195c7068d1115be18dc13fc67b049b1bec393903e8287172c22a8667063a0bec08a84d709b63c4a076c4590a6a1c4437f80ed075e050c10e81f30c16195c359873f1182200c55a8dab1bb6102447989f50487015c6dc421d9fde258a0f9cfef075e1c4447989f5141a28ec22a866703e6083c35b825b0ce5083e0df81b900b236e43b7882b00ae1f7452e8819115a11a42358bb9095a137a0f9c66700b20aec15b41438a6a0ebc37f845909fe1c441ef83dd0286182c32b86b3041e232c4ab89630386172c6798ad1118222e445f85950b1a200c541885b03e5083e37f84590c16195c35d86b30a6a0ebc388820f0386172c2288cf3118222fc0bb881b21c1083e29a83af0e2223cc4fa894302ee22cc4608bb9194a1cf434085890b8a2d9c28a88b7207d050e1ee83df075e1c4430b81431196255c4ad896312ce02b60e185cb08aa2b444d98595041e1ad439e88c1117222fc4018a8310b6192438980ac841f208c572880b00aa136c2f2885f10ae1d8c40b8f1f0876119a0a1c3af0e22185c10781c30b96114456885950b1a027c4f78a1102ee22cc4608bb919e61ad40a190b500f72c5403d409f8e22070c2e58ad10b1a16542288059013e106420b90e113fa210c3338cd0813f172c3888177013e22cc4608354841f0ebc47989f5141a28ec0bb80590cce115440e884710fe22cc2348bb9194a12b415088250cde181432540ed8dfe1164107860b0ffe195c3598243069214d427f8711079e08740e1824d0752234c4cb8995129e01642e58cf3118222fc3b1885b1dc205242f280db0186045c26d8d390f0203b400c8b9710c1093629a892f12560e9c564892d022e0932107c20f04873fbc10e420f8a6a0ebc121821d03860ea44698991132a253c4d080590cce172c22a8115063a0bec35a84d7041d090e1e783490a6a0874497892b20960c2c68b86ff0486103c08b87f915920e2c1288875132a268412985cb04fd093618582439a2e34a4631423186620f5c38887f90ff60bd456681e115060e446398a8f17722d340cc856f01ba0aaa116c5c51d9505460918150842b397c01f415194ee09441c3403f880200fc052803f003a00040a8802f133604dc10a85610e15085609b856115e9054601f800102a2254c1eb802f1fde28ba0a8c215005e282c4cd8a2f12c201640e18549045a26d43888150845b0e9c4bf830b19921ff43c787bb1c290876246899c842b0f3c1ed802f1416266c5178961136a016456481c30a920e9c08b897f0616318a01fc01d0002176c01f802f142e27cc126417790062ad46e78d3900af3b3c7e080dd1d6900fe01f84a902ed00fe462803f005e258201fcf3d005e282c02b89b4803b0004121803f148a280c481821d12d6007451f81c3045a254c1eb871d066233f4650907901ba038c3fc82150e9e0bd4566879907221d0464d85c902d508b650a8a3f0a9229141188a15147e15240e189050dfe0d242e5822d079e0fec18b8dab170a1fe41048b191af62922116c7c3070a0e0c83e8a48803b00fc10e8243148a00741168225131225ac4a585ab057d08b60008e93198a26fa10ec243007e291450a8001003a087c10e8a3f038641e41168952857b0b3428f4231937e0f6c721422d947e0164522821f038619a44a58c2306160eb44c4421d8a9a19a40008059129616ac10e83ad0a9a087c4a9871d1ef22924113c5ff0b150876334821f13120c2c47487b903c221ac1b0835901b61b84685852481fb0f7c1ee8ec880ef2d4418788b31f8e1d5201fc243003a000401f807713f2287c07e8a0f000215044b28a1f13f223dc38886ff1d2628e40e185cb1fde2b441e783d707be0f742ca858d12a60d243e183851482045c22a8531108e20fc12888031506214c0f9c64906c602b6056831280ef00fc121801d0002231403b81f3135e0bdc50641f38e2215041d781f307f208720f9c541075e1c441ed83df07ba26ac46b89b70386172c56885950b1a07cc1138215072907ce15e822d041901de2ed8077140e27bc12089ae80ef1c4403b822503e60fe41188d6f1362230419789f687f3106c20e89ab065e3eca118c2250bb627c44a8896f04620afe2a6831f0e0a1bac28e9011089e12d435486d683e70f6c59181f312dd01de2ed871107f2))) (q (q (ReplayFast.packedGroup 6 0xf744a49097000200744d18a1312d2016447f8a2713fe116400189010586085c1858295219204a468887ff000e092203ac01d2209016e2c784f11869000e00e8a4b0002000c51e805b05ee26f202dc01d1496016c4a983d70002000c7f78a3c80b7016c00e8003147a292c7f7800080b701d4000801d1426292c5218a2711fe27fc02d89491346067484b4075803a284c0008969000628f40e18a4b148601d404f895280eb00744b4801d0002292c5218003147a1c440648c0c800700745218a4b144e27fc00085db0006254c1eb813500ea034c4de833718620f5c38887e30fca1fbc54188bb07223a945dc8ca518e615bc80a40d3826a09f400e8a4b0006254c1eb8a430e22289c47f89ff0002034c4d1821d066201dc0b9cca11af2101c0df831305ca0b7c64b873e81a70074521800312a604d403a8a3514960f5c3888a13120227fc000813708020d04069898707961a2c5a890030b56042c45388ad1eb20d9c566886d0a46082411d8c730e7e109c22786291f1a173c25186011bc9034e18f8341046e0d9c08680f910f630cc13386e9053a081c03982b5011e0ff468c8b3080eb09f400e8a4b1426289c47f89ff0002034c4de8547085a1c541eb81231b6205cc03a8d790431034e00e8a13085a09f452583d70e22289c47f89ff0002034c4d1821d00ee35145d78d79080e06fc45c8b8681a70d0400e8a4b142600042a3842d12921c5413e83d7144e23fc4ff813709de37d42c481731af2102420381b7037e0c0c0c98a4705e22cd41378a5501a6346c7a78073016206220c9c7110cc63f7c22a83130d6e0b84339417389de1c443fc87fb05ea2b345338a831bd631cc39f8b1b16a2174c06f80e5165d04d600e8a131496176c001895312d204d452183d702e504d6521866900020f5c3888a2711fe27fc4d18ba5043a0cc46148193177a065c6bc8ddb080e40dc3ea8d090d060bd43018625071d027e51388ff0002150402c83d70e2210245fd87f90ff62b345418c731d4a32942b485271bd604d2001c5db003a292c51389ff0002000c4de91050482268a001c003003a290c000801d013e268c5258a2711fe27fc0f98949212e01de5a882252006229c1838077159a3c5a04cc225013107ce00089ff11fe289c606819d87ba0f7c5a88225116601dc4018ab5081e03d67678db8813f027c1b4827d003a292c3888a13144e27fc22c83a7130e1a2c5a888a7115a21d4566886d18e61cfc2e786b301ea291c137865a81eb17fc3318f49185e3e3435a8623042610ac0ce409f803a292c509805b86920f3c3e18a470cc617fc000854108aa0e9c4c38b51114e21d402d837c807f086c1e44003803a00044b485db1486292c51389ff000626f41ed8241134632ac5b14003803a284c00080590bb6292c5218a2711fe27fc1b4803f013e03d40b989a3174a000c0f988c110062ad42048ddb048507ce0c98669032e1c44639873f0b9e0a34119868308623afa0b9ccab220d03d60008059148619a451388ff13fe0f7407a89a3174a0834188829481eb03d400080590806441c5a88e9d11d103d607a87fb15062d445b140f5881e0c2c5b1409f803a284c52180010a82016433485db1496289c47f845501ea05cc3c587f9102611a4235842b03e606e40df8ddb013d07ce0a4840d02420c24188809e82e700745098a4b1486176c07a845511fe27fc000854100b219a43888a27159a3d240b989a3174a083c15b4173803a292c52187110546441a09ac54100b219a42048bfb100604747af852881eb115447f80010a8201643348a2707be0f7407a87f9102611a4235842b1b9e027a07ac4550bfe19a41288875185e192c12b873b0d6a14ac27a84f71ebe11a440a886b0c46189c34482211c59027e3b7882b09bd00fe3348a4b085a3e7c606401d8002007401f809f147e03d41f98a15147e152409b8173137e0f6c7218123134a29fc09a825306e905ce0178a37147e172c22c8a150a92240c5018a2b120a04dc37f8f87069230cc5248231134a05cc22a85cb0a92070c1e78383070a094c08b8531108e210c12887630fa2214c0a481451e3e179402a80dd08c634e432786070e9d03d601f896b000200fc04f8a3f003a0fcc0178a37147e116450a80590a92070c07a8a490dfa182c32e825303e626fc1ed81230fc107ce30586fd15e60d2410a8b6703e61e8a10ac4470a2a3aec37d40f58b96285402c85490386240c5018a2b08aa199c78682fb022a26fc26a84d709b61acc35a86ff069203d40b9cb190ff236aa07ac1c3079e3adc2b385c70f46211c36887630f820c0c6a6409f807e007404f802f146e00047bc8a49142a150422a802f146e153457a89bf07b605443fc81230952269444f84090fd206dc40d894b045a14c204fc03f005e28dc000809f137e0f4c4b5409f807e00bc7498a36807f0074000803f042a027c0b98953118a0f5c07683af1fde27d44db8241133a08f44a18f4d021603d41b38345002d05ce46280ed075e09fc0b98939055505ce13e84ff0c2e3fbc1ed83df07ba05cc4d789ab11ae1bf405689ba82e7070c22c827d09fe1c4430b83db07be0f744d789ab11ae172c56889310b123d3405689bb0c161dfc32b88650d7613ec1a880f702e6036412680d0815b1c4405642ab8e22262c1ed81230b960dfc5c6427f81da0ebc09b89f5136e) (ReplayFast.packedGroup 6 0x162468b80ed010610243fc880110b62b1451d89b708aa054201fc01d004200fc001401d80f2007413e80ad0006000402b813512a6231438e80ed010604f419880c90326070c6d587f90ffa29dc17a8acd217a1e3c6e183911fda326c3a08f1f0ade2b740808b9f04be39b20c9ca39136e0f1461889810fc608940f08c40827b267453c898a826b03b446283b105ba03264988e431285020e4d780ed132a390c50640578042015c00140798002000c00e802100f203b405688c515ae0eac4a980c901062832064c0c914f2349a064c9b7147611540a887f907863bba041ca79135d01e625480568043008400e80ad00061004017820d00f200bc4cd8001146225041d88953066230b461887e303c22ef411283c512fd008609a8002803b02b40018001004200744a9871d0106256c2a0802f12c200fc4b181c30b962bbc2c48d4a8107116420080c9005e020c106816d171604f20b6c6fd15e63edc5eb8517207e1c846d4413d8d3e0aec37f870501fa1cdc4168517178d03f6377871f0e42347482140c9810603b446283c3128636ac06487f900b2014c0268a77217a281c53e89ae8193345c38e840917f61fe456681928107020c01fc54d0389007600e80c901da1c8c6d483b10b12345c204880110b62b144a14021815a000c00080fd12a61c740b6802f0042256c4ca8a0f1416087c6958a0d0a9a16a47bc8a11203a089a010c02f0042258401f8b8b12c500fe2ed854d0b5200fc38f8721032e3582010c16d027a00840e18d17133a0f1484989808043008465087f90ff62b340f081f31a4628e2010c02108d90836052899a834f087c3348d3d03e5065e27181a714ad04f62ed805902da00bc38e80fd032e15342d48541027a06dc2fa85c50e8223044018ab5108a11b445081f3078a260a0f9c21f1779065e3958137205231fa0b6c3d102da03b40cb896512ba232c4ab89630386172c69188c1117e200c40d885b07821794253894d09b6102c1838ad712ce407422a81150b8e14c435a8ce0832f0f0c38e88c506e1064e0918fec82db04d41e18e9312563de40a5c9311e1a251a09ec71d081216a42a687f90ffa2b343c787410296171406d85f117c60f6447084e3089e298434b800a826b00bc87a40fd876224ec00e83ab01fa0ec468b892b0762016420487fd0f7625145758a4e81fb1c8c09b854d0b520ec4530902109f613e4352869709423ae400580150f55032639185a91b5102b600183d71bde254a04fc70d0a2e1ba431840578a9a05b201fc9630a9a16a45308e310d4a1a5c80c4021929e267c3348059007d00760178e7a8007007402b89bd07b6000452580031426289c4ff8459024639d412089a3013e02b48838a350002289c4ff83db024639d412089a3047a02a401088a71772329438986810d1e209431d8567207d00862a081510042115452340ad8002292c51389ff07b6048c73a8241134608f447f8db1148e008468888a72129027e0008a4b144e27fc4de83db024639d412089a312d23c34523809f1be2261a04fc3db199200843fc4075821a03e443d4057803a284c001805708b23e1c52384550002150403a827d0c2e292c3888a2711fe27fc056809f13463fbc06480fd0812101c0dc81bf026a22e445f88bd1506206c3e88bb9194a12c415088250ce219bc7998312826b3d2418940fd8e221fe43fd8acd150631cc39f8bb91de23292064cfef0192200c55a8409080e06e40df83070eaa236c767409f80060074509805700ea11647c38a47015a28d40008137047a0d0404f40ad8002150430b8a4b0e22289c47f89ff205a268c594858f0b2e350c5dc813d130e1a4411c866f0eea32ba03ac01d0006015c22c8f87148e284c000854107ae254c1ee83df04fa185c5258a2711fe27fc03a8a35026a268c0568c0d08aa15041ee819701922ad40c981bf1b723b3c111821101f9064e3b185411e3e064a064c8471166329415080c883270f744018763081e05241878d390326389a0cbc4550a820f7402780551a72064c71380fd0e9e1f5427b8dbc832722ac38882110c0e0d641148a5d09ea22b406441358006007402b800107ae254c1a48137047a027e1b3810d01f221ec1338eaa80eb00042a083d712a6292c51388ff13fe13bc4a4902d1346425c59485970b1e039c1ee83df0e2201d404f878d029606fc6dc8ae51b6e20e4389409f81ce2ebc2178d9680eb0f741ef804f00aa34e45728db71156181472e4057813e13fc00e8a4b00ea254c1eb800112d21c4451388ff13fe04d44c38949077e268c10e83311942373c6ed8db900ae1f5452e82f5159a22b45d68c730e7e2d345dc8677096232b209ac3d7108a1fe43fd8acd1506348c63985cf01932ee465287130962209204fc01d00ea254c0008969149628d44a483d7144e23fc4ff813708b2158c04f8987077e268c60a8d5a813f00740008a4b0e2201d44a983d712d22a2451e8a1300b2289c47f89ff061621143fc87fb0ffa2b34541878f0f7631cc39f8bb9194a17142e786b301a61624064809f036e17d204fc54718123a0406f875680eb00744b48a4b013e01d44d189490002289c47f89ff212e332466e8d8f22121fec19983350b9e038c54187571772034e3478687105103261058db305161644864409f803a292c4b480751346000447f8a2713fe05dc4598bb90d02)) (q (ReplayFast.packedGroup 6 0xcf448b4003800625b43138f030c45031e2178468815f1dac31940ad8662397454740778b12417202dc22306c100fe3a788ab04220d62001c58f1ba5000600e8949000628f402d8001076200fa001c05b003a01dc39584ff190a000c4a4407b8dc218a2001c00300ee152c02d801d0cc2060458340778006007451a807700b6252408d869f14ca16c421f8fe51b5101de00e8a3500b6289c4ff800300021004057807b00ee268c4ed80e70bb61394056883d0faa1f7452e8acd0ec21ff44a485b10bf617c40db85c5080a0c0c36a86b30e8a14ec2d640af8a6a007451a805b144e27fc0018001080201dc4d189db01ce176c272807b015a20f44a487d50fba29742d88acd0ec21ff42d684090e8206dc2e28d9e815b268c5218ba5044a05bc4b4407b80b600740574077803a353c02dc01d1496000403b8a3d1fde031c06f801d00b6000c05684411496000403b8a3d03861c441eb895312920eb44c3807b12d214fc2e58ad10b122934080852481bf00744d18a4b015a185c0008077147a070c02d8711144e23fc4ff80030a6a172c7f78ad1129216242ca858d01be25a40bb807b116623045dc8cf30cde1a4206fc44112023d3406f822f1f0a3ddc3d540df88822b7c59f80c98a46183c7c2407b800200745258077147a268c7f781c3144e23fc4ff90d1042e01ea063c01d149601dc51e8001018e3fba056c001003a01dc51e8a4b14863fbc00e800113fe23fc5138a4b01be00745258077147a00047f7801d019200745258077147a2d444538acd018e226a03bc01d00ee03f44d14077826a0074000800300b601dc09e844114961c4451388ff13fe02b445388b3159a200c55a86370e7e1024203820905ca03d209ec54b0dea18341318a4c826b007402d800300ee11042a58a2711fe27fc00080ad116605dc4b489490b56315c52681019f0a1bd459540fd80ee000c02d854b09ca433407e81cd04c503f6526845b09f6207c5ed40ad80b6000c03b8441003a292c2a58ca5177216243408fb9149901de00e800113fe23fc5138a43149602b44d18077130e1c4407e810112920eb44a9821d066205ca080c0fd003a00044ff88ff144e290c52580ad134601dc4c3800300b6152c5d2894909ca16ac1d6895303e641e43ea81b7159a0f542f940fd803a00044ff88ff144e290c52580ad01bf268c03b80c9930e0f5c50c895280ef067403b40ad803a290c00e9107003a292c001805b0a9624040638cab0159031e00e83d7220a254a056c9690596252202dc01d149602b451a8001018e016c4de8ced003a252470080ad003a292c51a80c700b626f43888a2713fe03f44a9833701921fe43fd8a7705ea2a0c5cf8391194a2ee42b685971b8d032600e805b137a03f44a983370002031c468405b818e007451388ff13fe0004080895301be268c073805b1a8a08745478331037206fc20387d5182a032206fc01d129238041a08101003a252400189010586037c4b4823d03b23c841b380a90dd2025c1ab82c104ce081a06fc10112a6031c00e89ff144e33243fd8a83194a163c5dc80d30f3e1fe456682f5000223fc63985d3026a037c072816b072e1d5a09accc90ff22b3400e8c73000214ec3fd8a83194a165c38987fd0f1e299c401830b144e3d046c686db034a291a080c01d018e252407e89a3212e016e000801d13fe23fc513871101ce14ec02d8b290b2e04043fd81e114ce365c38d883c8203102420381b9037e0c1c1b1875511662ad46db40fd803a4412063c01d07ae254c88289a3129203f4063898681fb0004073801d144e23fc4ff80fd037e0c3c2078b650ff6088c7f185971b2d03f600083dd07be1c4400e8a2711fe27fc69c87790a2236dc0698bcc815b00745218a35149602b44d1801d0002039c09f898713fe289c47f84cf1292031c1d689531a8a08745478331037206fc20387d501930c4c17a82df175902b600e8a3514860074525801d09de000429d8711144e23fc4ff894907520efc4a9898707ae2d448018307114e22cc456830f05ea2b344018763106a31cc2048d790b9e166c3bc8797112202b40b5833f19b2037c0c687190b2e1b6a056c4ef0a760e4c1cb82af1dee36d2041c1230a7e172c04140798aa2176402bc44108fa11dc05b8071005600a4711402f8dfe0d0468d809705fa3464564401d80062c4400e8001080200bc517820d1abe254c1d48940807f357c4a9401d9616000e00e8001007e254c6af8a3d003a000c4c98079007e000c20082c3078e16c402b8003015a36a48318fa2815b007403c89a3007e254c02b8a13000215040018a3509de356c07387dd1f461d8454c4057803a000402b8a3d038600fc8744057800600740008a13148601e44d1803f12a602b451a85a90e3a0f5c02b8e411426290c4d18953015a28d419884591202289c47f8401130e0f1c1128bbd0faa29dc17a8c31071e0e444de82af055a059c0648a4705e209bc3ff865b0cba3e1435f86f50a4607441c640c9844a2ef43ed8a6b0bfe198c7c68d091f1e1a3471640ad89de40ac6ad408394fe30c474d8cee80f3000c00e8d4e80af000c00e8a13000225a402c8a43007e254c6a789a31ab2069a01fc003003a43e2010ce270ba1007603c8021015a000c0008459003a00fc02b895302da2e2c07e8da90b6e250a02bc4590e4623140b68da90762) (q (ReplayFast.packedGroup 6 0x1b8462540a58e3a221a02ac7171545013e19782c4806701540e08148804309cc48988c50066263c4d4832f009e2774010870d0a6a04dc09180a513c6158407380c10e0e27b427786fd0e2227a422a8f630bfe09044f340c193c600cc4c7804f13ba008438387b10f5e279a052c1230066263c197804f13ba1c3429a854d15ae27944f485cb08aa14c4423883f157a1fac54188bb1fe22e7c1b983eb07da2704052911f13d9029646f89df13b23d9465286430d6a16342ca879115c900ce02789dd00421c3429a803304e61c1c49c88c515ae244c57089e7135227a4104812308aa3c8c4f1854d13ca089c42387eb173e27041d48934809f1c3446f89df13b22c2c589855113ca244c4f180a5131e23144d480e5009d008656b89e912aa23144d4827312263ffc010898f0e1a15442ab89e313ca24d41e1909e80f315442ab85ba804300841048217043e25cc4f386a31cb10086386810b13ba00842ad854d1226278c073810680431c3406089e502162774386853511be277c4ec89130ac201e44f380211bbe0d641b081110dba0ccc07189ed021e16542c68a630d0622ba010c5ff00b2115433387d50fba1f6c1288875103229ac67b864b18aa11ac7c68f8f04ae096c33784d7004104461ac83312241043e48989e513ba199c29a88df13be27640878359066231344e0868b126a0eb44b9410f8bfe115433387d50fba1f6c3ae825110ea206453586830d1233dc62a8f8f04ae096c01040798c7a042c4ee870d09fe016422d85350066237c4ec861700f227b4087811114ba0a4c4568f968223016422a866706b20d843718333066a038c3a38807022211ac23484d70875043e02c861709fe115433388df13b216242ca810f06b20d843718333066a038c3a38807087611a4088c81304a2437a087c4550cce1f7414988190d2a1a842348b89084e2f7203cc05900f205b2085c70d0aa2155c05240fd88aa199c12e832f06b21f543ed8a7710ea1d7c5f983730c9e2f9c1f683eb024a181c7ca403380661c3205ac0b501db02442738f28806700cc4ee85510aae03f401989dd0aba244c46289a90aa2278c2ab89e50a6a036c79884ef188a013e6c189ec806703b4085870d009e279c019851b15d207fa085c111037a044422e8e1081db231406d80ed131e08ec4f1810b126903b608789e9135204444f2845d01b606f448980ed14d2115409187d504a2089a087c0db0222043c22e8033014a11643bf81fe821f26a44aa810f1f59044672f89e3023604444f3411b8472176c06d88df13be13bc29c813909522d4c462898f122626a4091832f156229a408d8cdf00aa1f5409e8a771b5e072a09cc4ff0bc611744aa8273118a244c4d48d690459041e33380590a720d8409c89c4806700c40198107046e279a120c4a9118a263c4d4820f899a39847584107820e09044c7411181b6231411d4107805200cc08389e5041e277408882399cbe278a107c5571c71044608889ed020e2794014803101b61c342ad891318520b544aa883715ae2d6453589e912e61a2c5874111820e279401980290062036c11c8243131e23144d4832f041e278c1268af313d217fc0888e3913ba10b4331825e8223263c1128973078a2d4c088425f966e0d7a126c5570f5e2772107c54d041e16a46d184f92021090e01880330472090608389e5021a278c4628b0b13ba036c11dc273122626a416a883104a23ac47d641078476041c49a423b931e176c49a8109014908e64f387890c7508de31b86e90e0d03f6052898e81cb164c38885cb09de020c0918e1f18fa0fb41f581c1108e20fc3b887eb14ce37dc07280fc8467172c8514231871e0b245dc422d9e1a27a2114c02d02c1089e2e585308447085c197825d193a0d6210ec3370fea1fac1b7838f04a60aa20ccc3e9072206643a042198d162ada10ac3311535084e3458b51116622b455a886d00f60d620b6c87f103a185c3c48e1b02da27a203cc13704fa01e455a8361042636a422c86ef1b4e05b468e402f86821bfc0178d1a8427039c4f185b71269043e22a8d3e809f27ac1098e6f0022013c0874213806207fe109886282fb0f9c1c782e90e7d043e72f89e4809f244c1b2898f00620824431810f03de07fc06d88c5135230ec3ea87dd14ee09443c9832f01b6237c4ef89d90a7e172c0918ff10a5a2e7c1b98145028e0f3c17583ed09ee27040e0817d0eaa2e443a7804f13b9084e07b89348423124c24f86b0841f15342d48a610de21472106c7131dc5082e3348d20840f1a2c5f641f9848e08d421141f397b608d412384208267068c09941d98d421b5a0e8c84710fe3a120e6cf9d10250716290907b0a3d050e81f814283872d3441c8a8e837f08bc14f41b991560d6c06e803e834f1a2c0d2c2251f19046e08d8a68833f0cbc19889a6833b1a5c42841398faa1f7412888190ec204e2036c06d08f502b638b80ac83371ef414541979342337c4dd4139836e13bc22a8e070a5e11ac2e2813909aa2a342c485f6805f00bc13c419397e638cc67d4191866231a20c6cb570d562d9a0bbc4a102ed0606278850c82ef004c55741738416095c674413d833e04f20b7c191200104fe16a8e631c0d03f677b833b01fa1e9209ec1910336395209ac0e7099a14ec08dc1230fad04063ea825118f903f60fc837281eb35bc3888a2a81bf) (ReplayFast.packedGroup 6 0xbcc13b401789ce01b2007c71100b5003636e86e3186d00160238005001e003400b890100722c443fb4039801a003c00280171202212409e80391112010e78682728073003c00680051202010c0228b6f10b9005e126800f000a003401c8889011a005c3fb408d920215740cb4017811a003c00680050072005c444408d827a003c002800d065e0cdc4308049873e254a00bc00f000a003400b81db10b9005e0078005001a012400b808d012a024c4788543022621841db845f1119044e0468095012623c4007800d000a010c02284ef02b6036c024801706a631a40898593057d00e60078005001a04f40468095012623c400088630092005c47188eb0072039442e82bf877a22320cbc70d120101264808095012602340078005001a065c2a685570ab623c43fb88890002218c02380491091065e023800f000a0034126890116161fdc022804316762224424813d1e1a0afa0c9c63d032d03b631e80ec816b18f405a402f8c7a00ba004c193001107ce0f98008831b0634004414b8c7a052a1aacd6d00110d465eb8008869f18f46c44129825200221a2c7c300110d0e7c38008867f282400443358c7a197a189ce0d00110c4685b8008861f0e24004430b958e0022184c63d20390c1e839800885f71ffc00442f99666002217bd01700110bae725800885d318f473b42e591ba0022170cb6700110b7e4e1800885bb344400442cd8c7a3472165cbd500110b2631e8e3a8583375c00442bf95e6002215dcbdb001109c6138800884eb09d4004426d84da0022134c26900110ae635f8008856f1aec00442b58d820022155c613001109be137800885531bf400442798c7a09e213dc63d04f50a8e32d80088543196400442958cba0022149c65700110a363058008851318f422d42818c7a1b0a13fca55001109ce56b8008848318f43814049809223e461488d5076a2172024c45d120204f41b4804904fa3c346b488fc808f003c002800d0482011c0218afc84c71a543664243864e1b5a0c0c58f030107061dc807c814f0704053413d91b204f4121424d801e0034002824084871c1c48042418002218a09ec6ff12010026523813d00122d4c51d4213844a084a09ec13d148d065e18086c2827b251c00089e9001228ec1d189d3027a397c519413d924a04f446289bb07ca065a11fc2d506623b0211cc0a308d508362c98b4c840f074c0a98b2c83731c5c62940098012251a014caa918e90026523800113d200241de8a48801304f44d0802913a60cc4106800912ce087c1ac87d514ee06e45088b13118a24944dd83e51fe106e609e89a1041a00244b3821f0052274c198835914ba22b43ed8a6b000227a40dc820d0012259c334813d1342087c1034029800227a41d189468013291c386802916260022014c00113d2291c19385db027a08fc0148415079e1c3449282390aa2065c51942398472291a004c0090e0d00a638689bb064e23f40db824104860934492826300523cac03982ff1e9d098e09e89a10aa204d4519424d8e1a2c4c0ac8028848723f40e789468483024404780b31e5e3dc211fc8c5148d08ee0318f46837f099c0df420d928e0834519800113d20ef4875420d841a39bc523420d928e290400089e9148e08343ea87dd14ee1e4c58888c51376249409e89a1144627f450882390a92259c02c81231b960cbc7e9814706e6038c06e8f10841b04f44d088c513760cbc534835901b60824516823912ce2a740dcc3b91309016e10681b901c6016a11cc70700121c3211bc34701f2059c580422d868e2c5a0ffc71d15cd05be1e781f4827b00044f483b5128d018634a86a10015002637588fd0dfe00744dd8021064e08b451d8029001201842aa806902b228cc20a83f108be04f452483011b121b0c24a84ea80c300740b7802080530c9c5bb82a504f62e8c17e8f2b082900260048029005a01840318f4f0ac209ec29182ff03fe1b52116cb5314b105be193892500e6020c0598c26820f14b4295811d1021022e06e879a80bb00844f5401f8246039c1978831107629dc1288ab50ec63fc41b98c8106ba051c0a2816f05d6395c00f80a300ba022c22a87b3020d08a6198828883e308fc7264193901e1f0a09cc1390e8a1b7c6814149829239bc4b08b131416064c5188ad70e0e23145198b530dd226d45178d1d04ba172c05782e30d3e226c51b419392c2064c4cd8ad7146608a46038a2f076e28dc44d81f1117108a656b8a331626282c37f89b5197621dc0f8c86b07660edc4bf9101146d064e4b081f1136a0cbc5898a0b21f611540c941f199ca07c20ffc4b709d507c651b81f112fe07d47e18a2e83eb3c9c44d41f1877225020e3cf550a42001c11441bda2021a2c5a1416d8b961f9c0e387e8829305247378b13064e2d4c0b684b90daa13ac0488fbb00d22ddc56b88c504f505b65898b53145e1acc51b8bbf11722a0c5058ad70e0e28cc37481150cc628c45dc8d1d0d0202ba0a4cb1315ae39bc6168a0b14660da4386832716a614d451785cb08aa0e944e6871d027a0edc19b86b313361d1446088bf117a2ad440d87d10a561b7c3298253208904f625c8f2b0daa105465384ea827335ac3a2411b82fa008c1f28b9f05ae2eb439f80c303e2333a088c19f06b1043e221843d2079042e0fa8cdb17b208bc2104107850239f2060d03714de))))) (q (q (q (ReplayFast.packedGroup 6 0x5460a483cf16260c9c5f08a9f082a1c341e0804502b22e8c25c83fd0da9020e0a88082819b03344da4151985a03361f289cd07462502041c91f0e1a03341d580831859033638689410746273438e84a1066225045058535123e23bc4f98c2d08aa3fc409181510fc61fa43ea87ef10360ee41c783910a6214bc4bf82ad019a15c42e98a8f01c61d321ecc3d707b20df2250c99b076a2502190c71715210c6e0f183e707e502ee18d86d509720ff405d83a106411276097815e867f0a3422083e1057603e417b843f17920cfa205c1eb03ae102a1f1c0a9208d0f8627c83df14990d1e2bb857b0c6e08d404d834701b10d6e1a082f10df5098e15b8262826b0cc41ad87d514ee0f8c60b8c31026a2ac41f080a38146072a24dcc190751007600e802086cb00044f54085810a0d92007c085001d03f604280fc81cb02140724265810a099200fc085003d000e042800281a70214069448f810a298a00dc085003512360428f088917021467f4489810a371a243c0851c59120e0428e0488f3021471341cb810a072a236c08513f5119e0428d9888c70214572445b810a2092228c085104d113e0428828887b02143bc443b810a1dc2212c0851045108e0428c46883f021461f441d9fe628d220dc459025110660fe8278881f001c008824887671acc05243a98002355c4f5414f807a06540a743a78e3e1c8481f86ef0c2e21443184395959a3d0a19fc01520810aa62be857e81eb160c2c286fa811300044b9408783ae0112042c085142e13bc1d38a2b0992132c26383b30a6a1c446824085944e03d44cb833f0912121c2418089010e021426484cb098e0ea45038419055214f47878115072a199c20744198e0e289a1ccc1050aaa071c1cc8dfc8753289c5c883a71456289c07a89970752246c08285510992132c375851f0e223d942c48bee87530cfc29f83a70992131c20c89b102460ea429844199d66289a19fca2707620eca07cc3af01f2110415d833f08fa11dc11e8247020a3e6220bc28d1731103e4ae89391b7d10361ea86d68817011402d82b90da9102658481e907d105f638e817c83331c740cc41438926050a019c5490065063e2a9818e880f176c2af41ed8bb607b2202c5db0b7d100e2ed856487fb176c27543fb8bb6175a1fcc5db0b79070e2fc81c287e717dc0e143f18bea070a1f4c5fb0385079e0f381c283d707ac0e141d583aa070a0ebc1d703850f9e2d081c287bf16740e141e983d2070a1eec5e903850f6e2f581c287b317bc0e143d789d2070a1eac4e503850f4e2ea81c287a3138c0e143cb8b4e070a1e4c5af03850f1e2d581c283bb07740e143c58bce070a1e1c54f03850efe2ad81c2876315340e141e383c6070a1d7c54b03850eb634d8b9881eb03d413943ab8aae070a1d4cabd076103d651384c909960ea41df80f512ba0eb450f8f65162639bc1d588c0875b289c1df8b5303862c4c7378a0720da0eb450b40f5944e0ea41d78a070cce132c26380f5117a1f44328825d118a26c207ac72b01e90f065a981c2875f0ebc1dfc3bf12360ea40e18a270992132c26383c3140e0f0450b855115ea26c47b2853f024622fc40d82268783132426584c50a8a0f021e1ca270386152426484cb098e3d9445f88c5103626c409185308783164c3888af0877f246c1d98a27099215342ab8a17140e00040738e0713be211c55a893d151e0e2a1d9c70d144d0ec645d80f4875f2c4c51343ad8996131c26285ff0cc610b474543ab956a0eaa1cac5ff0cc60e521d5ca270e0e231419a86e9136225641978bd0875328ac1d3c93d077a0e221cbc32718e10e5626384cb0c950cb619683310df61c9c4a943898002017210ec3e504390d561f2835486ff11042a9804686cf1f5453b82d684ff074c1358c03165908c61bf827e8387250c11880010772279208dc3310e2e2d340e187d9114e29dc17a8acd023508c611883891339015619b805485e70bcc8124231846216e2004c26f064e31dc049800884630d9c118439383b610521c3c4bb096e12021b3c00113ca0f941c94231800227941b3898104620e1c0278a38870f0cbc44e83870faa2b3451e839512c60cbc5f9889d04a60aa414682a10d662c741b34395865e22741c38a5d115a1f5456683670e221cfc5dc86b30d022bfa1c3c25306b22a741048963000227244f24231870e08c41c9c9cf0746250a1c6c4411c462b7c291423186ce260419787e303c20d6454187ef0e2e08c21c5c3a312a50e2600089e5076a250a0f9c4fb03f22b7a07cc1f301f20cfa1c3c00113c9042e2a9810a86ff0024034809286fb024c20a4371825e0e021b7c3e519bd0d9e51f800113ca0ef44a143659ace03a44b641398e3a0f9c35b813886c7094443a8f4a814f09740918cea8083172c2ed808302460fac1f685310a5a029c02084ed08ba159428e420785e20e2a002c005040d07e600281f8821f00140874035800a00d2085c00502150d760028aae857b001415e4129800a04a21abc0051e410cfe002833e862f00147b8430f800a1eaa183c005061d074e00281d28597001418342bf800a2c920e7c005039d09360028e28832f0014165413d800a0c5a089c005083d02e600284248137001424d4095800a108a049c0051921023600280b880db00145b9405b800a2f02023c00516050116002809a8073) (ReplayFast.packedGroup 6 0x35244968a790715061612e8c5c827b007c8114089930e11cc4bc808904e6261c38683b112fe01dc7588d488113261c044870d076225fc03b8847156a24b41d189711ab637fa087c2731626005a03bc077121503b6333845504ba13bc2858831106e094443a83630f9e171c327812508ca11a4303860509ae014424740a98606309a03bc077130e02a4076800116261c346a4897312f215541d2845512fe13bc00b89711442260c19b871d103617fc37240ed930e26240548e6f08be25fa054c3c1130d01de1398986802f1a7c38386e9059a02ba003c16312d203b4004813d06ca001c0c28a351346099c13581b9002e01dc04383a90152252427d8f4d10f502a6525840312923e141d181c5057a254c0548589066208243ec4077830a06e400b8a3504ce024c08781f110f613ec1d484030b960f3c5258c73129222e403b82bc802f061451a84410352024c1448016835309ac0d484148373268c52181a512920e8c1dc8953130e0cc416241a9839e25220c2cd57149609ac22f8279082a043c04940878372021c20a400792d2002409e836502c6268c0038a3501da10740f3892703520fbc4a983310126061463b8a43142617fc331842d037e0eec4c341a993460fbc4a980931496043c14f820903510266331809883cf0ea45258381022e268c4938f3b082a078c4a441bf844a097a003c365000e06920dcc1eb082906966ab8a4a830b1a7c7dd86d6800f058c4b48365027a00240768007130e04ce1dc8948800f001c059c3a31291001e0038a4312a602cc1e7809318ee043c14f81bf0806226c84088b9129213ec541903b0579043e1eb80d18daa1b5c33d819281670e040038a43053e3d3c15290811f120e0c37480d100e602cc20a40d1973210fc220869501a2004c2d28948800f268c493810f000e05bc1c081170d1617fc2e580991772229c1288acd0a6219047b240078c2e0b0c395800707ee024c1f7841307ae0f341e383f30dae084426840078702105409981eb0346001c008824f053a0d5c039410f8512185c161872b0a6a14fc2a0810f142505ee20a81e30799043e1ea840d0daa11dc108867b021d058e1b28155876a252209ec969064e0d92004c96904de03b409e831f000227ac00482a5053e3d3c0398fbb063e0b6c36b413d92d205541b2826f05e20d047b4813d053e08f45218345079e0b2c4c382df012602cc7dd83b714961b5c0fa86b10982136a0aac96904de03b400089eb00120c9c14f8f4f05e230cc22c8343049d0536617887d103621dc435887f156a198c22a85ff044a0cc40d28f8f06be1a343429049089e1d5c15681fa81db25a40028364817f0e041c2841905e1020637086d9072101be1fb837080db10ac3468d2e80c707a41e18164800b23140028a131292076c03180ff0961018e4a48063000a284c51a806d010241da036c94903b608c4031806d2102290c2ff827d184a268c0028a13041213241d18953066201bc1de83b91496261c2c987170d16140a037c949000a284c03783a303b6059426483bd037102060fe839680db0014509806f025a2cb40e9815b01de2522002c08100da0554002812f057e0c5c1bd841480db0204097806d017e074c135831680db0204096845d00c60824118802b00d205340498af51f1221ec036822f0dd6290c7aa8fab146902fe040812f057e13c41bd82a481032cb40e980ed02c6018c0bd808107020a5c256408182f6024c1928063165a074c076815b00620f6405f82d9030a02020bdc8c500c62cb40e980ed02b61174203851903ee03fc079822b045e2cf4598898714861b9c1e783f707de07d41fd817b1496224c16340ed80c60a6403480930701018e13f83150536056c0b181e709d208c403180ed077e0f0c1be8411054d020604084c309b50df606d8253070a0df45218a351b8a284a1bec6e909d90a6e0f3827f00d20a6c1be40ed80de2c240b14063846209fc03180ed064e1052076c093082203b2031c06309e6024c2088069054d13ce18a81e704fe13a45f08415070a29cc14d86ff080e3252031c06303cd0c560f3826b09e5079e0f382bf08220dc2031ced304fe09ac13381f7062a018c0ad84f3825e0dec5f08044862b09fc43d812d064e07941be427f862a09fa278c4f1082913ae22f84ea89e3325415f44eda10a3ea2274c4e9064e0a7413f8379082913ae0fb8a3483732c144a981b9149513a603186ed0e0e3e22183cf89032d08c6183823083cf0a7413f806906f907560f381d50089025627d809489cb2ad45de44e387e60fc41ea856289bb0ebc1ea83e889b7124c1e883f30366134226cc3d5099f102c1f944cb861a072a264cb091965131e14682a3052640945a344c5863209b414f4315862a074a25ec5531499026e134809a896f19bc35c436b8dc60dac29644b180de154c0b244ad83d21052051c1450146051a255c98b076a24c2060c68b0181075e0f5840b03ae0f5402282b904da12a622c82a2894f074c0b242218442338a060c225018107761ea81dd16120fa2251c26d16d90b2e1a0826f1ed20b2a16fc26f05bd009e013802506c111ce1d5870c871f1164149434b8976170213cc1d703d601120a8c47305d1033604883fc810709cc0418149019a020c0a88149079e1bfc1c7805b063204bc1c28381069609e21c7c08302920f3c20a81db1281)) (q (ReplayFast.packedGroup 6 0x172c20389b50aaa0e640e3810f01b6040c0798331043e097c1af886503da10ac2188ab503de121c35a81d0880f14f426943e187c200741fbca8101050f861f0854308aa28841fb8cf50a650fde22a8543000228840108cf50ee50f8658980010042187478e43cd8772283a1ddc21f00750ee65da89228757086c01dcd0110e220644348251085a11547d5853909de381c1df84650bba00ea152ccbb10fe2ad4549427b84f60a9209ec54109de04f2053c21f014d0e865de895281a3034420a4397937e0e5c494414b9276052c483436d88aa13bc21685ff0a1620c412888750c9a2a8c6408c2f06da243a1cbcf0d14290736334842d04ba32ec22a88971b8a21dc0e68cf50d124124533886b00a2000a161c0011b920082078c38b01e1091619b83e51f1505ee161817a80ef091403b43938586103a17bc2f700ed0846161821087170b0c53a42e585ca01da1c1c9cb00ed0e0634e807684930b0c124407f858601fa03ec2c300f9092e161824a86ff0b0c1e6437d8d5201da1b8c6ad00ed0dae1dc807680a7014c6d2434b956a1332044c1e907aa05ac04481c308ee15d41da834a86bb1bd4419837e83f3041462881f90a41095e0e9841480db135c03641ed9ec214aa0a6c4f5090e095c0a640978122025c0f643578002244c1aac3bd120d0d1635180768647139c035848083ab0f540ea42b187aa2c24205828382d615d40e1425986561b4212ac8b50e8907d627787110b9614dc682404f84ba09cc027813380ee000409989ea82372ef408d858d067d06b61f281f482d70f5420441558e220cdc1f28b9f201a0e42027c345000227ac0aa81a5009e290a0aac15502d5065620586d707e60f4c02d416b92a602ce00080b313d50556141815511662ad41aa415587ca0cdc18f8711035a0974142828304aa09641ab8a7705ea2e7c0aa8bad07222b34388800113d601dc35183230d9e1acc3a2828d152e268c2b3816b0cf20d720b5c19501960ac43e3879d02d5055653b8b9f05ea0f9419b87110ace185c00089eb13fe05545d689a3055e2ef43ed87cb06d61a3c16984b30e650dae566842510421e843a2835d8a4e08a21abc2830faa0d565de834582c6268a1a1c15513d50cfe52e88ad0faa0bd453b832f0e220f945a68a5b173e0cee2ca8488866b164c3ec41ad84ba094c0d68325851a420c5cc8324835b06b451a845f063f0ea452541ad85060974129831f051a00044f59083066a280421f83d10dae016c2058a35051a0b8416e8427097612fc1f983e9036206b429a84590ac60a5427786ed0dd60cec4d18b95103e3dcc06c433b865e0d644a487dd1bf2062219ac28d092a098c1ea80ae863f0974129827d063e420c192c2e1207e0adc254431f875e0cfa18bc4f9149900566f08b7f0df213ec27c84c106b9002e00a800b0026108218ace131779010e0218b111429010e4b588c5008626fa176c32705be24a427f82db142a172c4628e07107e210c43587d105da291438383350dd20b3422680b712962f2436a819307250bb66178eeb1a010b7e27f82db026e359438642db918a26fc589870d125214d42a88123146e172c5d988470fd62e7c1c5894a857b117c48f832704e62314386855112320af448689391246198c08a82d98d660b2e36a84b9016d0af622f891f0b961c342a88919118a243c38386e904e60c9c388832f0176248c16680b70dae1b5434086b31d4502de1fe8fbb012202dc13dcb7704f502ee33182c5022a01dc35980ba84733f444a840ab815608e20eac1d503850a7608789a285330cdc1f28bac821f043c13941cd839a32f2087c10f133e17fc14c86630002263c14e890d07821c3473785351336172c22a842d09de288458f884319ea13543e8894f0c960c9c64c429d8002263c462898b0532043c4cf8663053a3c344a7870d064e0ec4728899b04a63ba4791429d8002263c462898b021e267c2ff82990cc611742e58f0d02463d744a78ccd0d660c9c12986d509723eec1fe410f853200044c788c513160af4386853504e61154087890d0246089c42387eb173e0a744a9410f857a172c13987070dd20b3414c845d1cde266c08780af1c0e2694340883f0e22164c79b42c7995e01da15ec70d118a262c14c83bf076224344cd812304e63ac442382bd0fd62e7c4c642bf8e3a0f943e98ac30e890af6000898f053b0e8c4974299853226940008cd5131d0a6638689950aa2266c14c890d0756264446980e51a6d0a6e45485e085332c4c4ca429798aa10ea13fc43108f109be191807684d716cc6354267874201da130c8470ec61fac7e98260844319942e5853f024609741b9849706d6211c3b187c11fa6088419d846684c309741b9849706720fac1f68467091a3be210cc7110a86164c10d8218849f0eec03b423d8ee629120dcc7cf0fa206e2118c455145214c427a812108c506e60dc90890ed21eca004c009137902f605e83fc843b1c7410e41a9845e06a2020c53f0faa1f74128879310b60102115c3bd00b907ee00389bc83ef1c741aa41f1866e0f9438e83911a5a07fa0f5c10500d6129a086c443021a14820f3c28d05762e641048681179a0d620d0c3af07c1047e08f8a710b9a06820e2cfaf07d106fe0f183c709b906e6325864f05da09820d4c60f167d02261ea83af01f20a248664077811201dc4c3800112e6) (ReplayFast.packedGroup 6 0x2ac42308b1a814f000401088c506a6039c13987070dd20b3427f801d08ba02bc34a86e70dd61c3400b87110e56029a04bc00100421c3427f80170e22007422e872b00660d4c07380790e0e231413986e90dd61b9c16680af0d021a5404b80a7864e029c4988d150746078c1f38953033e05ec0688a8f079e0f743ea87590b0d029e107801c812f083c04b409f84a23ac204bc0e70a8e117446b89311ce208e468a84ef08aa0e8c0888c430ace30dc4a987dd023a165c0568819018e108a03cc0330002008447b8067928a0e8c4a98067118a26e2033c0e7026900ce0008021021e09cc462801d08ba00140198047876a052a019c01d08ba00040108047127200ca023c3b51289010e12d81ca80670ed4495401d8002008400e870d0aa2020c239845f002d007600080211a8e00740028919127629e4033401d800a2464000802112760e8c4a9870d1a8e0ec41f2808319be00ca00bc0010042007423980170c3a285200bc70d118a0004010801d002e010c002801d06ae000401083b10106005c1db83bd021e24c4463813c80870ec404180051252240c4df894b027a00ce1da810e802f00742398001004200141398033118a1c341d88083002e24a450a8397137e25ac7588939108e0d2c0874033800208f4010401d8002008400e803300861dcc000802104e61c1c00b849b1b521a7c38686e9077a18c403c8150808700040108033010609cc00289291206280c2a288c5137e048c2e582ed176609844b540338002008400e8273000a010c4948a451206280c38388c50a7e1c3437489bf0aa20b340918a15072e11544b5822712720c9c05b8847021e03443b187eb113e06dc019814518ba119c78f80dd0921010e386801d000200841de80431b3a126c39b40438aa2007404b804304e600142d18517033a1c1c37486ff0c620f32021c9650e0e0e9c6d4869f013d007600e8047008600040108083012e08ac49540978002008413980050e1a0c9c60c88c50aa20ef413580b701a2025c1a740438002008413985ff008600744b58327118a0b6c2e589bf142a198c16c8f5c808f010c000802105be010c0008021038a000401088c5077a39a44984043800200840028355125100be10a8952803b001400e835712510076017810f043e000401082730bfe007438688c50aa2020c053883d09de1f541148c8f02750076000801d142a08ac49d402f800200841398353003a00bc2508043118a12aa021c043074609144a94043918e24dc11085cb065100be13e8001008608ac588893a803b0004010801d04e6043c16186690a9209f430b8005073e254c02386ff076e0d0450185cb08aa04e40178dfd05920e2c08b8fdd15c500be22a83410dfe19a402c854904fa00bc68d81ef04a630bc666887d103211a462a827e808f0004010801d04e6043c22e8005076e0e5a00ec001004230a40418273003a011c036c00106d60082023c0010042093c4a5401d8bfe087c33480590a9209f4021822b118e24dc2e5845500da34c4218816d08aa17fc198871d201607b4342814c800b001400e403b868a0b1c3188e210062011a002c005162639bc0418273118a1c3438380170a6a0efc37482cd015e1a5401d815900b6062c0c9896b137e28544818a031b5a199c12e85cb08aa159c70388430f9e1f4462a86510d6e1ad421e8463091610a407641938e1a0efc737845f0105056600287070dd239bc5898273059a02bc37386eb0e1a0efc00b88c5010605641fe8091011e095c1fd83ff07460e6c1fc858708be1e8a0acc005162609cc38683bf1cde005c04180d103b642ba01dc327016e034436a81d302b22e8a002c00506d200ec000802116261c3419381b904e60efc12b81d3064e09ec068806907fa12540c984b8837300ec38683bf064e2c4c0028369037210540ac84a317460b2a0dcc03b0e1a0efc1938b13000a0da418082cb04e500ee589803a82931a24219859718ce18a201dc1b912a600ec00e83c1000a071c52283e508be05220e3c1b912a600ec00e83c1000a071c08782c304e60c240d68a1512d60eac1f28148838f06e44a9803b003a0f0400281d1038e0dac1f28149041a22cc55a8a931255074650a896b054a09ca0e3c337058906e601d801d078200141d182671cde020c1cf810f065e322c0dc8335148906e619782c5129500ee737803a82db0e9409d403b800a007413983c10076283c4b2825d02da06e20e2c3b7021d06e616b8153928a019e1d1813a807700740418273000a0c241db810f065e00ec1dd84ef00ce04ec1d1893a80cf0f9438e806680770c244ad803b19160dac4954005800a0f0209fc3d7004707140e1400584e604dc0e3815312a600745898005137226bc38e85ff0cc61c3429a8555010610b427785cb08aa00ec703813f03da008c421833d0371001658986ff000a3b4c1fb896512b63084184896b00760edc1278c8b021d054e00e8b1304ce0e7c1d2810f02a626e44d789bf0bfe02620a9c6ff02a5071e0e3813b000200841d28001004207441fb81c70276099c589821902a70fbc0a94219843226e20a9cb75025e016c20a815315e908664d78219137d07460e8810f000200840e3813b04ce2c4c37f89b9135e17fc1d28099137d07460008021038e0e7c09d41c784fa2c4c1f086eb0dfe1c744dc89af11ae17fc18484550a7a))) (q (q (ReplayFast.packedGroup 6 0x26f467988c1156a3102023c0d905c2111c16e80f505e2116402382a281eb0a341c740d985ba0a3406c845902990366170844b05ba0a3415c82b704f240fc27c83df032a0f5c364804507a60fc428d845902960bc41268129026203d406c414b86261b9c0768086817b04f400190c100620b8422582dd051a000402e827d046a207c04a8075017a052c1ef851f032a0f7422c83d7029a0ae402281790b0e08b437381310625053636782a305260bc417940bd827a000c860803105c2111c0a680bd207d0536001813d218200c416e823500ea0b8422580951bf6207c146814d027a000c860813b0002017401882dd073e254c40f8711137a013c1f283371e8623043f587f51e4a0e4408b823682a31164189414d85e20d6c07a8579045a147c09684028297000c170828d207e0c9415b814b08b20d42023c2f3008e40920a5c6e705e2080c33f414589f20a3411a839f00ea254c29185890af21cd41ad88a7072a26f2018c13d0006420c27c868121820a34000805d027600c417889bd009e0514104862f0292091c11a839f00ea254c291852107ca0f7c1a38535022e29fc7924149937a0a745e68c40828b000c4de83450e22029414e8217188229744568134814b0ed403d4031827a000c860800100ba04ec22c8003210613e41a28681051a1cac13e8293052a1b1c05282090c5e0c4c0fe810312a605147c4834106f200c420a852303060dfa0a2c4f900061bec2bc852301b601d444c829c814b0a3414986c505721acc14a8003210613e434087110c6e112c052824d02061bec15489530af2133c67988b91506296a052c4f9000609f44de8277040a1bec3938953043a2304052413d8006284c3348a428277000c18f40bd856e02f41314135955a0b72088c4e704b102261ea8263051a10fc58482b100160222039c55300e5040e1a4831c80bf169403d402d8206017c0b28197005a313a061c3cb17bd022e0618bbc80cf022c1b080e3007d00be00180670faa01ec1b2836b074600ba033c00300ce284a087c3e700f5019e03389530712042e1d1807a80cf000c1b28067042a0242033c067044a0242033ca5d115a1f6c53587dd0ec2000c0668a4b085a159c47f814909de0b5429c806682030ae436740ed87a62ae2068c2ad055e123a066c0030751031e1de807a81871f5417a829881770c9c206400d81ce14ec277800d18d1029e0018001074627aa04fc6f70c6211240574073868201cc0cb409980b612b204bc0ff00f502461b5807a811b110408580f309f63922042c3c700f5020e0f1807b8006252203cc4410aa604145a781f880e702440f5406d868a0b72023c0cd0da100ce08084cc80430adc57f401f857209b4185401d87a2076200bc32f191e067a002c847107e2ad4541800e8007001400f827319e2001400f8003003a011c48485cb0002008412e82e31e8604ec1d189068007007c00280030066247a001c01f000a011c48489151186005c388801d08ba000401084ff04e6000c4918707118a1ba44878383059a02bc340869520fe159c03984270c6e082407e806c80e709743338915118601cc22a84ef0a7221d41b1864f0ca237d45dc81270c0a1adc2cb88ad2236118a039c7d5191201b608783b5120d000e333845509de14e448a88c3085a17fc0e68cf5121e320437f85050c9a0db4061883110d2165c600800280cf0214114404784e60004010801f000a005c15e870d0762020c4838327076a043c0f18415079e0e8c4a9806d0a6a306400e845d08aa034426a83d907a20f741ed804712461c1c37486eb015e1a5483f858702ce06ac3f683ff04120bf414f4047885a1a2c7b3401f802e007400f804704e600040108067021e01cc2ff809904ce254c03c833108ba24ac46280ba80f30cc43318549043e402c5de86830d12231c49b87d50fba172c22a8251103204e403c407380020084139801d002e011c2ff8067021e02641b54067800200841da8017003e007402382730cc61c4422e81150d66019c039892b118a0b2a039c2c30bfe198c70b406780ce00040108273003a1174002805b064e02340d1892b1592052a033c017003e0b0c0008021008e09cc2ff801d0cc61c441da8e1700ce0c9c495406782de1052023c273118a011c00b801f0e220074000802100ce01cc2a4845d126224ac22a8123064e0b2c11386b31f0101ce00080210e1a007c00e845d000a35941d189531aee000401087070dd20b3400e845d000a0c9c5ec82cb016e03440e781df00e62e8a033c01f000200844dc8a7902a5011e00e866700b2005c00f854908ba000401080050772019c023859502960e8c1da8953021e0cc410b8e1906b2235c4d587d50fba172c22a811504a2206409c86b500f33154118404780ce007422e80050002008400b8079008e043a03cc45d042e052c3ec83a3033d019e0008021003a199c00f826f068a1b3c3598114803f0004010801f010600ce1d8870c803f005c00e80010042007c019868b00ce23141398b0f10d2027c25540678d1610b4073822500ce408c37186df209a3d6a033c2250d1620ec41b8ab514d601ec7ad4033803a007c00080210586043c13380e7047e254a00fc4ff003a11740008021003e01e438386e90705007e0008021003e23dc0338032803f00cc00e809704e6199c462854701ce029c4a888cb003e) (ReplayFast.packedGroup 6 0x22b4106803102960b72018c2f1051a420c22c8293052a0ae436386c5010e0c6c1bc82a8805b02c40ad402b809e00044f58163053a01ec1d1836b12a60b5c4648bf88033000c00c89bd009e00044f5802d08ba185c002866b1102201422b802b146a00c451088470fd626f416b8130806326f41ea80cd16120224131816b05620a746438a01060609bc1c38c89042e012c0cd402b88ba00b430b866b1102201422b8883000600644de804f000a28d400089eb11fe27fc493853b0062048c14e8c81076e211c52587630fd603941b9837506720fb41f58ef70145006601b802d00060bc400089eb051a117430b80050cd6220c4408809100a203422b801905260bec09486c510f642345fe4019851a10fc51a802b003215dc2be80350d3e292c22f84d8806b0b74170803508de0b040ca83a90d6607d4525402ba106002c16e82e1056e0b0401a401985e228d4146810312a600ec06682b1149600643798040803328d4493853b09de0bc4146845d0c2e1bec1ad8f8900560a7400c8345083a064410b8597087200a201dc2f1051a015c37d802b0d3e42c201bc003005a0bc40028a35000227ac146845d0c2e0d3401b84530cd62204406803b09fa1bec02b804080770a3421f82f12106004c15b803b02223bfa02bca21157a22ec41f8a830e1e355c52581f50b26226c17784b70e590106146843f07aa098c50082a90af2133a014ca35124e10740148b1a80770bc413a82b5054100de1a68003005a0bc40028a35000227ac14682930d66117430b843f06a219ac500888109fa0aa440286fb08ae355c2bc8a4b03ea1362016c003005900c6197804f01ce048c29d8ceb050e399a016c00100ba029418f80310dda000402e827d005a00dc1ea81e9161205ac0e185752106321c5a3805b063206cc0d880bf048100de0028d528063001451a800100ba0c7c395802d08be0f540f48b0902d6070c2e285752106321c17486cd00b6297c35981b303620e8c144895308fe11dc0328031057e26f2018c24d070900b614e8005146a000402e8927083a13bc29d802d0216254c1988d5b015a31a43ea863f00f61624128852b03c61714271402d8a761c442c985cb1c06399441886411d1d00ae37b8d0d1f1100160188003000a1994521802d063e11040398041005601ec01b8b991f72032201bc345006e420a015c041088209f405a802b00e2154c02b803a805711040158057058d01ce144847a80af11045e48037140201262da807a808311045e4827d00f2394c03a828900ae07cc2918039a07201ea016c003000a1994521803108822f2400089eb09aa0f542708a0109f200b41db8a4b0e22394c03a8de10a4614d42c485cb053500b62208bc909c228041d48a4b006e0b1c104802c806f0a7410b802d853a13e4220807b0b4a148c06d8f8506c2183c52e8e5b1731001601880050023000400180d913d5001600180cd149600dc018800113d600140088039053a1c440208049148602f45a884eb114e22cc5668ab519e62a4c35989bd005a0dfc1a480730222065a016c55303b641a4016830680e713ac5ba80f5025a063c1874049a106105a01cc07900e6290c4de81ad009100de03d800100060dac4f5401184fa00c4000800313d6010400280b9019a00e40488a4309f2124c2a98a4b04fa084400884eb01e2110c0c7810d00ca0c8c2d2824b00fe00da078ca430d161c4413e887b01e20a7439788a711662b3455a8cf315261acc4de81111e32065a008c553002202f414e8073020a39242388160817b1a2c388872f114e22cc5668ab519e62a4c35982c1137902e627c8553051a0aec17b8079062e2f14124857904021bea01cc27d178600e4521828d05760bdc03c829503fa092201cca4b017201ac5e184930c2e00e415c81d3008a01ec2d280ff02e207040c44039949602e403584f904fa0a4c15186f70556065c27580390122392410884750da102e65e1855304fa11f423f844109ce290c05e829305461bbc37b82ab0172065c55389bd040609dc048857b05fa06b41ce8952817b139c27c85530572074c02280bd00f6169407f817111c2161a05ec1b1170601ea002c003000227ac4938091000603345258031000227ac02080bd14861174052868b0a7e172c38888ff13fe0a741628213000a1b8c199872f020e22cc55a8026828b00040018342817b110414682bb082e1a04841814509f20a7419681e68083000400189eb006202f417889bd009e010452180d90292292c1d283b712a60a740a6c3671525052652182f1137a02440d681318216254a07cc26712a503d639584c10746101206cc1bf00f5010617882bb082e0824340804101f2068477d81491495010620b844105e226f437586e913d6036452583ad06e23bec8078be5097a036c4938a790082254c24c839f0539036620b86810576110417880d9028a420a06cc6810412052205ec6e90002000c4f580310cca290c5cc869f14961ba459f8b990d020824052829d177201ec45983a3156a0e82023c38100ed00c609e813b0e22000413e800300ba4304146803105ba0b8410480bd053a036402386b3056e40fc27c80f50262040c4a98cf309ca23020a5c393083504c607a813d00064304018827d05ba0a340a840f5827a000c860803104fa000402e80bd008e1acc09d80d9053a0b74104871105e2)) (q (ReplayFast.packedGroup 6 0x9cc06680010056292c099836903f60bc407f80270d022ee44598ab517f2254c0208074804f04ec1b481fb04fa0d4c075839308b2033a000c9ff019a0e24525811b137a00040134035817e03cc08580a712a601ec1f281ff00fa23040f28a950fd60432013c1e9002200d407f802701ee1bac0a8403580220f0c07f80eb0252002406483e907e20f5c36283d308b2011413882a2800300ac1978711000208240488c410fb21f5452e85950b1a2b34456871304650006036800111662ad46448969064e03d407f80a3006a04a4044829f054e1314134806903a6044c03e804501e604ac0bc815f0a2e01ea08dca4b0056046c4938209137a31043ea832f026a04c208dc9bd01fe04a402f84f90216254c38880ff0002229c17a8acd03ee1b9c0f840f991fe046c07c413587ca1d92000c135000100d601a8000808f011c000409f813e0002036c06d0001007e00f8000803b0074000407580ea000203bc0770001005600a800082874204000413d8352000209dc417000104b6263800082530f8c000411f84c6000208cc38d0001042611d8000820f2f2400041039732000207fc28d000103d6172800081d70b74000406180c20002067c129000102be05780008193072400040c182ba000205dcf6d000102e617c8000816b0e0c00040a9887e0002012c0250ef9028e5ec8000811318dc0004081845e0002039c445000101c6223800080df18bc000406b8c620002033c6390001018e31d800080bb18b400040578c1e0002028c60d0001013e1a2800080971104000404189f2040a013c00100e60a345ec80f70dd6025422c826905d5009630b800080470144234400187120004048401b81720322006ca7f06ed002e0b5800b017500060a2800301120a7409d80b50082015c025800100ba28d400d8083010a1374038813d00c6013c0118369025a0094345800d00b2089407a8a9d086210ac3ea87db0ebe29ac029829111d2082c6f68d95060a1b7c22d82650f5a15b408c80dd019d009619881308047013c02c829d0d1608940258109002e322407a87d50fb610c453b875f00a623a4054846c803702d4345822500ae012c5a888b3156a1f3400d804f1bbe019c1628213018208543e28333004e19a421b8485095e0b4c16883050565006e05a8b5111662ad46448109115a21b4880868b00ae012c000805d00d601c409e820b13a210ac05a868b16a222b443689d1017e04dc45987c10f9a229c56682f5044a042c4a983311132326c011817d004a03ac0628081079e1054181805b05a601bc00d8f7e80d728d404b80bf160a01940b2806b060d0226001829d027601040a1800100ba117c0418711016a1a2c08f87d50fba1f6c52e87610f9629ac45687330b1204c4128800100ba13fc05a804b0662008c083845d02d6013c20e80ff01122c6c27785c5086a028a0a1c00100ba0a74020813b016a04b68808873156a047e10a813080830a740668041000607ec19782c501690326064887a821b045c0864111973609ea086c25306ed032e0658f928213000c4de40e792a60a744de836f1469018e04280830786025c07383e900c612d423a9012820f02d4509813d085a03d2082c2fd008902d60018a42810f0fcc00486d280f307a40e1403b80de0262017c0090d9d00361128c8c801303340018a4b001a01d452180790d0216241b2800b1426029414e82250076041c6468669001100360018365001604240528a43005e0a72005c0cd0006292c3408589014a0a740438075001600dc51a800d009d021e06680031496029414e86810b12021c1ef8211006e107419080f8810f000c52180cd1496029414e86810b12021c027800d010a28d2043c3d50982000c500867b0b12033452580a5053a01e436a805b063204144b48087036600ec05a89bc805f000c1ef802f146904260878074820f292c5098a43053a3f3c43781a6820b0f5457d410184fa001a05ac1e9019a000c5258589095a0264137832b025e02d42ba83c500ea15cc3888a43037a0c1a05ac0b5036903fe29d804e8027004c0bc888a81f70c6408040f78786025c042851e81eb087c5d389d081e311542a0846881df0f7c59040e7812e021429240e58a8e01646f38c0880cb0194065816480f7062403d40d9879201ea065c0fb00f50326084807a8187061c03d40bf83b601ea05ec0ef00f502e607b807a816b05fc03d40ad82e201ea053c17500f5028e86a8106811b06ec08f40898006138a01ec03d1775021e58481d480ff032c0a740478c1a011a03cc0030d3101d6001908280e70d7404640718006284a02bc00311fd013e00189268097000c4ff40418006292a01dc225150e310201bcb0907aa07a41414035892a050a005c1a1075e11041ea90cd1792002c0a186f5018500c62cb868f0e5900a614e8a691379008e10d8603055a0cf46ca8777050a0b3a00cc2b905fa0a8a002c07b000600a44938019000a28d400089eb027a076c1de8a4b006226f422f83d5161207740118187093900c6000800313d60ed414e80a712a60064521804f029900a6014802b828a0a72014c1370032000c5218005146a00044f5841d043e033452584ef0216254c0568619005100660018019218200140158a4b09360634188402b800a0064860800113d600ac4de80a5053a28d413e807b07460dac4a98bf914ba) (q (ReplayFast.packedGroup 6 0x85c4a985390662004463a87d50fba0bd4128887502e620647038c81004601fc1c883cf0e763a9c01d401180020cc429c84ef0122085c22a871106d207a409b80db01d2038400887b7102620c44538015079e0fd40498411013a0f5c0098a29027207b4423883f0c0e1fd43a58757072210ec0b4842301a6165c21481408027000429c84ef08aa1c442e285d30b9e004c1f980870b120a0428587330cda10a4241846301a21fcc182825b0ef500560f484ad007602641818253025e422c147401380021c4435b86b5194a00c42848bb108c50046000853908aa09440b98e071902174c01e400980160a740068001001e07a40028091002225a419384ad02120074088844d00d201f400480cb0186055c04083f1053e06cc082400980020c9c256811100d2007408581e90026050c00a807b0012043c017824314021af41ed83ff035e057a00ac1ab014e011403a830115fd004e031829f001201d417e807b015a0ffa008c001137a32243ea8a7702161f4c4a9400f8786025c04280ef018207a400283f107d213441eb81b303622a7c7f0400d801a249c14e800b00020014509800700b243044ff88ff080211542a08091042e003c61583610fba1f6c3c988190ebe051c05582910242010a007c001042e150422a80590216254c5fc87d50fba1f6c0b988190ebe294c078846b00a620bc25284de801b069414e89bd124e00040488005142627fc47f845502461504085895307ca05545cf88cd018a1f8c3f480e30fde206c06f852f0a6213d42e9874c8017031c85880c7000200340058369000a0a7404888ff13fe292c50981fb1e5a14f40988001022a1ad435b845513660cc410b8bf9062a1f543ee859505ea2b3440c845103320a5a006c1010017031c0058005053a284c4de8969012200044ff88ff042e03f2005ca350002002c14e8005002e0c9c5258a13137a042c0488953001a003c2c4804900be2d3405b8075114e1b4456683b2801f00040a184fb137a0c9c08480bf012e0014291824100e201bc02e85cb016e00ac36886fb006a19f4500400d937a27fc14f825307ca0044388853d171a003446088b90fea2a0c652833b1771002e14e827d002e024452589bd0262249c4ff88ff07ca004419f800f001500467438b791dc9003e06e80e307ca1c4419f800f007e229c459879905ea02346dd4005818e0012005c00700510016001800500162c24041816b006e0f5403c8c8700b606c4061815e801702940028a4b009e0a74493800b042e020c00883d5146a107441e87d50fba1f6c3b0875f0216254c198871715f2000412888ff07d20fcc29a85c503023a345d984ef023a2a8c42684230c7e191c671400b800e004408580e6800b0014525845f146a012c2a980970176041c4528ee700290016052800514960a7470e8926800b28d4052800514960a74003800b00ae024410b8131177a297445687170e5e1a04081400b800e024410b800b0b12042c009400b8036012c29186f509f2002c04a4013862a254a005c061020500165258001001627fc493829d137a25a4002825d002607bc0488c89042e088c3ea87db060a0c3453b875f030a0a44026841e802700044ff804b0036048c0c287e303c23224009804900be1a64500805100ce082407c40138a461bac29188a30dea1bc427c809500ee011c1be81768017012c083813d003600e402581190a4613ec0a1400184e60d9405280cd06ca0a7452580190266022400080130016024c0f482f101fe0cac1eb86d7001201d426784590b020bec14a80cb06f600b403d401381120a745258019026600040058459002612b2000c4010016001c10b8a13000228d44ff88ff124e10742a38059138a20f43ea87dd0fb60bd43c987610ebe1f2c07281470302045c388801f004a0a2c1e783ef0042254c347833109110096005800711fe000400f828b04a6081c0108f890d02027a010c2cf05a60b9c05081ca803f0c14265401986ca0064525806d001607a45848065004d0066525829d0016001c0008927146a03fc00f8217107a297445680191f120d24039895300d61c5c5564019949600641b2800b05e203fc1ea80a9023e280408782a9099d007e00c804f06c9006614e89270002387451a401385e203fc14a829305fe0cac3638eff019d002e066816314960a7400580130166254c01989bd07ca01d41b2808f000203fc00c801f01b202ba00fc365011e01d407d89690e2226f422c812d0d660adc50083d1003a133c13785c504aa322200cc08f07aa05ac08f80d91401004e14e80b312a625a4019808f06ca0ac44de895307ca159c0008a3509de026c64482170faa022c3f68a7700aa0ab41578b9f004a049c0928cc280170d94005808f064e007450080750041002e14e808f06ca002c193801d000203fc0098009015d004e4de83650216254c1f2829d011e002c1938001146a004c37586e708b2337c49384ad003203b41ff401386ca042c4a9849f053a023c005809b064e00740eb801f006612b4084804107fe02f40158012806726f41f28001146a337c493400b864e023c4de8001146a0f54206800b0012249c26785c50065026e00080ff0169008e2178022809f0f54137804f0dad023e0668089949601b60008d5280830c9c084809b017100ae06b80d500f6056c058807c804f0c1c047813e8003) (ReplayFast.packedGroup 1 0xe240528003001a0024005829d000200145098455019a292c388800721820da409b89ff11fe003c048810b146a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h116 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z4098 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1606,(R u57 Z2493 57)⟩,⟨⟨(R Z298 u69 69),Z3793,(R Z298 u69 69),(R Z298 u69 69)⟩,Z973,(R Z1870 u116 116),Z2753⟩,⟨⟨Z480,(R Z3934 u60 60),Z480,Z480⟩,(R u71 Z1175 71),Z2124,(R u121 Z3040 121)⟩,⟨⟨(R u94 Z690 94),Z4010,(R u94 Z690 94),(R u94 Z690 94)⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3415⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z880,Z4121,Z880,Z880⟩,(R u101 (R u65 Z1698 65) 101),Z2560⟩,⟨⟨(R u7 Z336 7),Z3861,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1019 u116 116),(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120)⟩,⟨⟨(R u43 Z500 43),Z3953,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1222,(R Z2167 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z728,Z4029,Z728,Z728⟩,(R u94 Z1528 94),Z2359,Z3467⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z4153,Z907,Z907⟩,Z1752,Z2600⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,(R Z1073 u69 69),(R u101 Z1939 101),Z2845⟩,⟨⟨Z557,(R Z3971 u14 14),Z557,Z557⟩,(R u121 Z1265 121),(R u43 Z2232 43),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z776,Z4050,Z776,Z776⟩,(R u94 Z1544 94),Z2380,Z3515⟩⟩,⟨⟨⟨Z179,Z3769,Z179,Z179⟩,Z938,Z1834,Z2646⟩,⟨⟨Z450,Z3910,Z450,Z450⟩,(R u7 Z1135 7),(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨⟨(R Z596 u92 92),Z3990,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2271 u107 107),Z3337⟩,⟨⟨Z799,Z4069,Z799,Z799⟩,Z1564,(R Z2456 u64 64),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z4104,Z864,Z864⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2511⟩,⟨⟨(R u7 Z316 7),Z3818,(R u7 Z316 7),(R u7 Z316 7)⟩,Z989,(R u37 Z1880 37),Z2770⟩,⟨⟨Z484,Z3940,Z484,Z484⟩,Z1187,Z2135,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z700,Z4015,Z700,Z700⟩,(R Z1392 u92 92),Z2329,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,(R Z4127 u60 60),Z887,Z887⟩,Z1723,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z342 7),Z3874,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1023,(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨Z514,Z3958,Z514,Z514⟩,(R u120 Z1227 120),(R u43 Z2188 43),(R Z3155 u127 127)⟩,⟨⟨(R u71 Z742 71),Z4035,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1532 94),Z2367,Z3486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z4160,Z911,Z911⟩,Z1757,Z2613⟩,⟨⟨(R u1 Z396 1),(R Z3898 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1083,(R u37 (R u7 Z1973 7) 37),(R u120 Z2895 120)⟩,⟨⟨(R Z571 u28 28),(R (R Z3977 u14 14) u60 60),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1274 121),Z2241,Z3318⟩,⟨⟨(R Z780 u14 14),Z4054,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u94 Z1548 94),(R u63 Z2385 63),Z3525⟩⟩,⟨⟨⟨Z184,Z3775,Z184,Z184⟩,Z947,Z1842,Z2663⟩,⟨⟨Z460,Z3916,Z460,Z460⟩,(R u7 Z1145 7),(R u120 Z2057 120),(R u121 Z2936 121)⟩,⟨⟨Z615,(R Z3996 u60 60),Z615,Z615⟩,Z1341,(R u37 Z2278 37),Z3357⟩,⟨⟨Z803,Z4074,Z803,Z803⟩,(R u63 Z1569 63),Z2466,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z869,Z4109,Z869,Z869⟩,(R u94 Z1634 94),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z994 u28 28),(R u101 Z1889 101),(R Z2776 u56 56)⟩,⟨⟨Z489,Z3944,Z489,Z489⟩,Z1199,(R Z2142 u58 58),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z713 7),Z4020,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1470 u30 30),Z2340,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,Z4134,Z895,Z895⟩,Z1728,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u71 Z361 71),Z3878,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1046 u5 5),(R u37 Z1913 37),Z2804⟩,⟨⟨Z531,(R Z3963 u14 14),Z531,Z531⟩,(R u57 Z1242 57),(R (R u43 Z2195 43) u59 59),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4039,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1536 94),Z2371,Z3503⟩⟩,⟨⟨⟨Z157,Z3756,Z157,Z157⟩,Z916,Z1763,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z415 65),Z3902,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1101 u30 30),(R u101 (R u71 Z1999 71) 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z577,Z3982,Z577,Z577⟩,(R u121 Z1280 121),Z2263,Z3323⟩,⟨⟨Z788,Z4059,Z788,Z788⟩,Z1554,(R u43 Z2395 43),Z3540⟩⟩,⟨⟨⟨Z188,Z3782,Z188,Z188⟩,Z956,Z1848,(R u37 Z2706 37)⟩,⟨⟨Z469,Z3922,Z469,Z469⟩,Z1151,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨Z629,Z4001,Z629,Z629⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2294 37),Z3384⟩,⟨⟨(R u1 Z814 1),Z4080,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1581,(R Z2482 u128 128),Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3656,Z35,Z35⟩,⟨Z876,Z4115,Z876,Z876⟩,(R u37 (R u1 Z1672 1) 37),Z2544⟩,⟨⟨(R u71 Z332 71),Z3837,(R u71 Z332 71),(R u71 Z332 71)⟩,Z999,(R u101 Z1896 101),(R u120 Z2783 120)⟩,⟨⟨Z494,Z3948,Z494,Z494⟩,(R u120 Z1217 120),Z2156,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u7 Z720 7),Z4024,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1475 94),(R Z2351 u14 14),Z3445⟩⟩,⟨⟨⟨Z88,Z3713,Z88,Z88⟩,⟨Z903,Z4147,Z903,Z903⟩,Z1735,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1056,(R u101 Z1934 101),(R Z2829 u56 56)⟩,⟨⟨Z547,(R Z3967 u14 14),Z547,Z547⟩,(R u57 Z1250 57),(R u43 Z2225 43),(R u63 Z3225 63)⟩,⟨⟨Z764,Z4044,Z764,Z764⟩,(R u94 Z1540 94),Z2375,Z3509⟩⟩,⟨⟨⟨Z161,Z3761,Z161,Z161⟩,Z922,(R Z1813 u107 107),(R Z2642 u116 116)⟩,⟨⟨Z436,Z3906,Z436,Z436⟩,(R u94 Z1119 94),Z2024,(R u57 Z2923 57)⟩,⟨⟨Z590,Z3986,Z590,Z590⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2267,Z3328⟩,⟨⟨Z795,Z4065,Z795,Z795⟩,Z1559,(R (R Z2434 u107 107) u127 127),Z3566⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3787,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z966,Z1866,(R u37 Z2719 37)⟩,⟨⟨Z476,Z3928,Z476,Z476⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z638,Z4005,Z638,Z638⟩,Z1378,(R u101 Z2310 101),Z3390⟩,⟨⟨(R u1 Z827 1),Z4091,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1590,(R Z2486 u128 128),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z849 65),Z4099,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1614,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z304 7),Z3794,(R u7 Z304 7),(R u7 Z304 7)⟩,Z974,(R u37 Z1873 37),Z2758⟩,⟨⟨Z481,Z3935,Z481,Z481⟩,Z1182,Z2126,(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R u94 Z694 94),Z4011,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1389 u92 92),(R u101 Z2320 101),Z3424⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z881,Z4122,Z881,Z881⟩,(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1020 u92 92) u116 116),Z1905,(R u120 Z2792 120)⟩,⟨⟨(R u43 Z503 43),Z3954,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u120 Z1223 120),(R Z2168 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z736 71),(R Z4031 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1529 94),Z2361,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,(R Z4155 u60 60),Z908,Z908⟩,Z1753,Z2601⟩,⟨⟨(R u1 Z389 1),Z3895,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1076,(R u101 Z1940 101),(R Z2858 u127 127)⟩,⟨⟨(R Z567 u28 28),(R Z3973 u14 14),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1268 121),Z2234,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,(R u94 Z1545 94),Z2381,Z3519⟩⟩,⟨⟨⟨Z181,Z3771,Z181,Z181⟩,Z940,Z1837,Z2650⟩,⟨⟨Z454,Z3913,Z454,Z454⟩,(R u7 Z1137 7),(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨⟨(R Z597 u92 92),Z3992,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1319 94),(R Z2273 u107 107),Z3339⟩,⟨⟨Z800,Z4070,Z800,Z800⟩,Z1565,(R Z2458 u64 64),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z865,Z4105,Z865,Z865⟩,(R (R Z1630 u30 30) u64 64),(R u121 Z2516 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3820,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z991 u28 28),(R u37 Z1883 37),Z2771⟩,⟨⟨Z485,Z3941,Z485,Z485⟩,Z1193,(R Z2138 u58 58),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z705,Z4017,Z705,Z705⟩,Z1393,Z2330,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z891,Z4128,Z891,Z891⟩,Z1724,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1025,(R u37 Z1910 37),Z2796⟩,⟨⟨Z520,(R Z3960 u14 14),Z520,Z520⟩,(R u120 Z1228 120),(R (R u43 Z2191 43) u59 59),Z3158⟩,⟨⟨(R u71 Z745 71),Z4036,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1533 94),Z2368,Z3488⟩⟩,⟨⟨⟨Z141,Z3745,Z141,Z141⟩,⟨Z912,(R Z4165 u60 60),Z912,Z912⟩,Z1758,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z398 1),Z3899,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1089,(R u37 (R u7 Z1974 7) 37),(R u120 Z2901 120)⟩,⟨⟨(R Z572 u28 28),(R Z3978 u14 14),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1276 121),Z2260,Z3319⟩,⟨⟨(R Z782 u14 14),Z4055,(R Z782 u14 14),(R Z782 u14 14)⟩,(R u94 Z1550 94),(R u63 (R u43 Z2388 43) 63),Z3531⟩⟩,⟨⟨⟨Z185,Z3776,Z185,Z185⟩,Z948,Z1843,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R Z462 u14 14),Z3919,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u7 Z1146 7),Z2059,(R u121 Z2937 121)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z3997,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1353,(R u37 Z2281 37),Z3372⟩,⟨⟨Z804,(R Z4076 u60 60),Z804,Z804⟩,(R u63 Z1571 63),Z2472,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,(R Z4111 u60 60),Z871,Z871⟩,(R u94 Z1635 94),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z327 71),Z3830,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z995 u28 28),(R u101 Z1891 101),(R Z2777 u56 56)⟩,⟨⟨Z491,Z3945,Z491,Z491⟩,(R Z1205 u56 56),(R Z2143 u58 58),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z714 7),Z4021,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1471 u30 30),Z2341,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z4135,Z897,Z897⟩,Z1729,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1049 u5 5),(R u37 Z1914 37),Z2806⟩,⟨⟨(R Z541 u107 107),(R Z3964 u14 14),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u57 Z1244 57),(R (R u43 Z2196 43) u59 59),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z751 71),Z4040,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u94 Z1537 94),Z2372,Z3505⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,Z917,Z1765,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z424 65),Z3903,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1102 u30 30),(R u101 (R u71 Z2000 71) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z579,Z3983,Z579,Z579⟩,Z1288,Z2264,Z3324⟩,⟨⟨Z790,Z4060,Z790,Z790⟩,Z1555,(R u63 (R u43 Z2401 43) 63),Z3550⟩⟩,⟨⟨⟨Z189,Z3783,Z189,Z189⟩,Z958,Z1855,(R u37 Z2710 37)⟩,⟨⟨Z470,Z3925,Z470,Z470⟩,(R u71 Z1161 71),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨Z631,Z4002,Z631,Z631⟩,(R (R Z1365 u28 28) u59 59),Z2299,Z3385⟩,⟨⟨(R u1 Z817 1),Z4085,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1582,Z2483,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3658,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,Z4118,Z877,Z877⟩,(R u37 (R u1 Z1677 1) 37),Z2545⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3840,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1002,(R u101 Z1898 101),Z2784⟩,⟨⟨Z496,Z3949,Z496,Z496⟩,Z1219,Z2158,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u7 Z722 7),Z4025,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1476 94),(R Z2353 u14 14),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z904,Z4148,Z904,Z904⟩,Z1737,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1058,(R u101 Z1936 101),(R u120 Z2833 120)⟩,⟨⟨Z548,(R Z3968 u14 14),Z548,Z548⟩,(R u57 Z1251 57),(R u43 Z2227 43),(R u63 Z3231 63)⟩,⟨⟨Z765,Z4045,Z765,Z765⟩,(R u94 Z1541 94),Z2377,Z3510⟩⟩,⟨⟨⟨Z162,Z3762,Z162,Z162⟩,Z924,(R Z1817 u107 107),(R Z2643 u116 116)⟩,⟨⟨Z440,Z3907,Z440,Z440⟩,(R u94 Z1120 94),Z2029,(R u57 Z2924 57)⟩,⟨⟨(R Z593 u92 92),Z3987,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2268,Z3331⟩,⟨⟨Z796,Z4066,Z796,Z796⟩,(R u63 Z1560 63),Z2435,Z3568⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z3789,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z969,(R Z1867 u116 116),(R u101 Z2729 101)⟩,⟨⟨Z477,Z3929,Z477,Z477⟩,(R u71 Z1169 71),(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z646 u69 69),Z4006,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1384,(R u101 Z2311 101),Z3395⟩,⟨⟨Z833,Z4092,Z833,Z833⟩,Z1591,(R Z2487 u128 128),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4100,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1627 u28 28) u30 30),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z306 7),Z3813,(R u7 Z306 7),(R u7 Z306 7)⟩,Z977,(R u37 Z1876 37),Z2760⟩,⟨⟨Z482,Z3936,Z482,Z482⟩,Z1183,Z2128,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u94 Z695 94),Z4012,(R u94 Z695 94),(R u94 Z695 94)⟩,(R Z1390 u92 92),(R u101 Z2322 101),Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z882,Z4123,Z882,Z882⟩,(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1021 u92 92) u116 116),(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨(R u43 Z509 43),Z3955,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1225,(R Z2169 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z739 71),Z4032,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1530 94),Z2362,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,Z4156,Z909,Z909⟩,Z1754,Z2607⟩,⟨⟨(R u1 Z392 1),Z3896,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),(R u120 Z2888 120)⟩,⟨⟨(R Z569 u28 28),(R Z3974 u14 14),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1270 121),Z2236,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,(R u94 Z1546 94),Z2382,Z3521⟩⟩,⟨⟨⟨Z182,Z3773,Z182,Z182⟩,Z943,Z1839,Z2651⟩,⟨⟨Z455,Z3914,Z455,Z455⟩,(R u7 Z1139 7),(R u120 Z2054 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z598 u92 92),Z3993,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1331 94),(R Z2274 u107 107),Z3341⟩,⟨⟨Z801,Z4072,Z801,Z801⟩,(R u63 Z1566 63),(R Z2460 u64 64),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4107,Z866,Z866⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z319 71),Z3823,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z992 u28 28),(R u37 Z1885 37),Z2772⟩,⟨⟨Z486,Z3942,Z486,Z486⟩,Z1194,(R Z2140 u58 58),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z707 7),Z4018,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1447,Z2332,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z892,Z4129,Z892,Z892⟩,Z1726,Z2577⟩,⟨⟨(R u7 Z344 7),Z3876,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1028,(R u37 Z1911 37),Z2797⟩,⟨⟨Z522,(R Z3961 u14 14),Z522,Z522⟩,Z1235,(R (R u43 Z2193 43) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4037,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u94 Z1534 94),Z2369,Z3500⟩⟩,⟨⟨⟨Z155,Z3746,Z155,Z155⟩,Z913,Z1760,(R Z2616 u59 59)⟩,⟨⟨(R u1 Z405 1),Z3900,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1097 u30 30),(R u101 (R u71 Z1988 71) 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z574,Z3980,Z574,Z574⟩,(R u121 Z1277 121),Z2261,Z3321⟩,⟨⟨Z785,Z4056,Z785,Z785⟩,(R u94 Z1551 94),(R u63 Z2392 63),Z3534⟩⟩,⟨⟨⟨Z186,Z3778,Z186,Z186⟩,Z950,Z1844,Z2700⟩,⟨⟨(R Z465 u14 14),Z3920,(R Z465 u14 14),(R Z465 u14 14)⟩,(R u7 Z1148 7),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z626,Z3999,Z626,Z626⟩,Z1355,(R u37 Z2285 37),Z3375⟩,⟨⟨Z806,Z4077,Z806,Z806⟩,(R u63 Z1572 63),Z2476,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3653,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4112,Z873,Z873⟩,(R (R Z1657 u92 92) u128 128),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z328 71),Z3833,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z996 u28 28),(R u101 Z1892 101),(R u120 Z2780 120)⟩,⟨⟨Z492,Z3946,Z492,Z492⟩,Z1213,Z2145,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z716 7),Z4022,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1472 u30 30),Z2343,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,(R Z4137 u60 60),Z899,Z899⟩,Z1732,(R Z2590 u116 116)⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1050,(R u101 Z1932 101),(R u63 Z2817 63)⟩,⟨⟨(R Z545 u107 107),(R Z3965 u14 14),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u57 Z1245 57),Z2223,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z754,Z4041,Z754,Z754⟩,(R u94 Z1538 94),Z2373,Z3506⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,Z919,(R u43 Z1773 43),Z2639⟩,⟨⟨(R u65 Z427 65),Z3904,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u94 Z1113 94),Z2011,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z581,Z3984,Z581,Z581⟩,Z1296,Z2265,Z3325⟩,⟨⟨Z791,(R Z4062 u60 60),Z791,Z791⟩,Z1556,Z2412,Z3563⟩⟩,⟨⟨⟨Z190,Z3784,Z190,Z190⟩,Z961,Z1857,(R u37 Z2712 37)⟩,⟨⟨Z472,Z3926,Z472,Z472⟩,(R u71 Z1163 71),(R u57 (R u43 Z2076 43) 57),(R u121 Z2942 121)⟩,⟨⟨Z632,Z4003,Z632,Z632⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2304 101),Z3386⟩,⟨⟨(R u1 Z821 1),Z4089,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1584,(R Z2484 u128 128),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3660,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z878,Z4119,Z878,Z878⟩,(R u37 (R u1 Z1678 1) 37),Z2547⟩,⟨⟨Z334,Z3841,Z334,Z334⟩,(R Z1017 u92 92),(R u101 Z1899 101),Z2786⟩,⟨⟨(R u43 Z497 43),Z3950,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1220,(R Z2164 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u7 Z723 7),Z4027,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1499,Z2356,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,(R Z4150 u60 60),Z905,Z905⟩,Z1749,Z2594⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1067,(R u101 Z1937 101),(R u120 Z2836 120)⟩,⟨⟨Z551,(R Z3969 u14 14),Z551,Z551⟩,(R u57 Z1253 57),(R u43 Z2228 43),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z768,(R Z4047 u60 60),Z768,Z768⟩,(R u94 Z1542 94),Z2378,Z3512⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,Z926,Z1818,(R Z2644 u116 116)⟩,⟨⟨Z443,Z3908,Z443,Z443⟩,Z1125,(R Z2034 u56 56),(R u57 Z2925 57)⟩,⟨⟨Z594,Z3988,Z594,Z594⟩,(R (R Z1312 u28 28) u58 58),Z2269,Z3333⟩,⟨⟨Z797,Z4067,Z797,Z797⟩,(R u63 Z1562 63),Z2437,Z3569⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3791,(R Z296 u69 69),(R Z296 u69 69)⟩,Z970,(R Z1868 u116 116),(R u101 Z2740 101)⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R u121 Z3027 121)⟩,⟨⟨(R u94 Z684 94),Z4007,(R u94 Z684 94),(R u94 Z684 94)⟩,Z1385,(R u101 Z2313 101),Z3401⟩,⟨⟨(R u65 Z840 65),Z4093,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z1603 u127 127),Z2488,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z4103,Z859,Z859⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z315 7),Z3816,(R u7 Z315 7),(R u7 Z315 7)⟩,Z986,(R u37 Z1879 37),Z2762⟩,⟨⟨Z483,(R Z3939 u14 14),Z483,Z483⟩,Z1184,Z2130,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R u94 Z697 94),(R Z4014 u60 60),(R u94 Z697 94),(R u94 Z697 94)⟩,(R Z1391 u92 92),Z2325,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,(R Z4126 u60 60),Z884,Z884⟩,Z1712,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z341 7),Z3873,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1022 u92 92) u116 116),(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨(R u43 Z512 43),(R Z3957 u60 60),(R u43 Z512 43),(R u43 Z512 43)⟩,(R u120 Z1226 120),(R u43 Z2183 43),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z740 71),Z4034,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u94 Z1531 94),Z2366,Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z4159 u60 60),Z910,Z910⟩,Z1755,Z2610⟩,⟨⟨(R u1 Z395 1),(R Z3897 u14 14),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1080,(R u37 (R u7 Z1971 7) 37),(R u120 Z2889 120)⟩,⟨⟨(R Z570 u28 28),(R Z3975 u14 14),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1271 121),Z2238,Z3317⟩,⟨⟨(R Z779 u14 14),Z4053,(R Z779 u14 14),(R Z779 u14 14)⟩,(R u94 Z1547 94),(R u43 Z2383 43),Z3524⟩⟩,⟨⟨⟨Z183,Z3774,Z183,Z183⟩,Z945,Z1840,Z2657⟩,⟨⟨Z456,Z3915,Z456,Z456⟩,(R u7 Z1141 7),(R u120 Z2056 120),(R u121 Z2935 121)⟩,⟨⟨Z599,Z3994,Z599,Z599⟩,(R (R Z1338 u92 92) u122 122),Z2276,Z3351⟩,⟨⟨Z802,Z4073,Z802,Z802⟩,(R u63 Z1568 63),Z2462,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4108,Z868,Z868⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,Z993,(R u37 (R Z1888 u5 5) 37),Z2773⟩,⟨⟨Z487,Z3943,Z487,Z487⟩,Z1196,(R Z2141 u58 58),Z3105⟩,⟨⟨(R u7 Z710 7),Z4019,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1469 u30 30),Z2335,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z894,Z4133,Z894,Z894⟩,Z1727,Z2586⟩,⟨⟨Z360,Z3877,Z360,Z360⟩,Z1032,(R u37 Z1912 37),Z2798⟩,⟨⟨Z525,(R Z3962 u14 14),Z525,Z525⟩,(R u57 Z1239 57),(R (R u43 Z2194 43) u59 59),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4038,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1535 94),Z2370,Z3501⟩⟩,⟨⟨⟨Z156,Z3749,Z156,Z156⟩,Z915,Z1761,(R Z2618 u59 59)⟩,⟨⟨Z410,Z3901,Z410,Z410⟩,(R Z1098 u30 30),(R u101 (R u71 Z1997 71) 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z576,Z3981,Z576,Z576⟩,(R u121 Z1279 121),Z2262,Z3322⟩,⟨⟨Z787,Z4058,Z787,Z787⟩,Z1553,(R u63 (R u43 Z2394 43) 63),Z3536⟩⟩,⟨⟨⟨Z187,Z3780,Z187,Z187⟩,Z952,Z1845,(R u37 Z2703 37)⟩,⟨⟨Z467,Z3921,Z467,Z467⟩,(R u7 Z1149 7),(R u57 (R u43 Z2067 43) 57),(R u121 Z2939 121)⟩,⟨⟨Z628,Z4000,Z628,Z628⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2291 37),Z3382⟩,⟨⟨Z811,Z4079,Z811,Z811⟩,Z1580,Z2479,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3654,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4114,Z875,Z875⟩,(R u37 (R u1 Z1666 1) 37),Z2541⟩,⟨⟨(R u71 Z330 71),Z3835,(R u71 Z330 71),(R u71 Z330 71)⟩,Z997,(R u101 Z1895 101),(R u120 Z2781 120)⟩,⟨⟨Z493,Z3947,Z493,Z493⟩,(R u120 Z1215 120),Z2154,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z719 7),Z4023,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1473,Z2346,Z3443⟩⟩,⟨⟨⟨Z87,Z3712,Z87,Z87⟩,⟨Z901,Z4138,Z901,Z901⟩,Z1734,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,(R u101 Z1933 101),(R u63 Z2824 63)⟩,⟨⟨Z546,(R Z3966 u14 14),Z546,Z546⟩,(R u57 Z1248 57),(R u43 Z2224 43),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z758,Z4043,Z758,Z758⟩,(R u94 Z1539 94),Z2374,Z3508⟩⟩,⟨⟨⟨Z160,Z3760,Z160,Z160⟩,Z921,Z1788,(R Z2641 u116 116)⟩,⟨⟨(R u65 Z430 65),Z3905,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u94 Z1117 94),Z2022,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z587,Z3985,Z587,Z587⟩,(R (R Z1309 u28 28) u30 30),Z2266,Z3327⟩,⟨⟨Z794,Z4063,Z794,Z794⟩,(R u63 Z1557 63),(R (R Z2433 u107 107) u127 127),Z3564⟩⟩,⟨⟨⟨Z259,Z3786,Z259,Z259⟩,Z964,(R Z1865 u116 116),(R u37 Z2716 37)⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,(R u71 Z1165 71),(R u57 (R u43 Z2080 43) 57),(R u121 Z2943 121)⟩,⟨⟨Z635,Z4004,Z635,Z635⟩,(R Z1367 u59 59),(R u101 Z2307 101),Z3388⟩,⟨⟨(R u1 Z823 1),Z4090,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1585,(R Z2485 u128 128),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z879,Z4120,Z879,Z879⟩,(R u101 (R u65 Z1692 65) 101),Z2548⟩,⟨⟨(R u7 Z335 7),Z3854,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1018 u92 92) u116 116),(R u101 Z1901 101),(R u120 Z2790 120)⟩,⟨⟨Z499,Z3951,Z499,Z499⟩,(R u120 Z1221 120),(R Z2166 u122 122),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z725 7),Z4028,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1527 94),Z2358,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z906,Z4151,Z906,Z906⟩,Z1750,Z2597⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,(R Z1072 u69 69),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨Z553,(R Z3970 u14 14),Z553,Z553⟩,(R u57 Z1254 57),(R u43 Z2230 43),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z775,Z4048,Z775,Z775⟩,(R u94 Z1543 94),Z2379,Z3514⟩⟩,⟨⟨⟨Z178,Z3764,Z178,Z178⟩,Z932,Z1819,(R Z2645 u116 116)⟩,⟨⟨Z444,Z3909,Z444,Z444⟩,(R u7 Z1132 7),(R Z2035 u56 56),(R u57 Z2926 57)⟩,⟨⟨(R Z595 u92 92),Z3989,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1313 u30 30) u58 58),(R Z2270 u107 107),Z3335⟩,⟨⟨Z798,Z4068,Z798,Z798⟩,(R u63 Z1563 63),Z2439,Z3570⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3792,(R Z297 u69 69),(R Z297 u69 69)⟩,Z971,(R Z1869 u116 116),Z2748⟩,⟨⟨Z479,(R Z3933 u60 60),Z479,Z479⟩,(R u71 Z1174 71),Z2117,(R u121 Z3029 121)⟩,⟨⟨(R u94 Z688 94),Z4008,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1387,(R u101 Z2316 101),Z3412⟩,⟨⟨(R u65 Z843 65),(R Z4097 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1605 u127 127),(R u57 Z2490 57),Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
