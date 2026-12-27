import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506491) (lf 155653) (lf 155653)) (lf 123708011454621) (lf 35738356211743) (lf 123710025113761)) (node (node (lf 148437157003280) (lf 3506535) (lf 148437157003280) (lf 148437157003280)) (lf 1368229) (lf 12101460473106039078920) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (lf 12953460909) (lf 12544200349672429617172) (lf 8523800663)) (node (lf 981886983952629915) (lf 1405154423445291032) (lf 53332555816989) (lf 3178765))) (node (node (node (lf 78582687194285503361908741) (lf 3424585) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11476967587) (lf 96716463925156082222497824) (lf 15504007331)) (node (node (lf 10805715081) (lf 3391859) (lf 10805715081) (lf 10805715081)) (lf 129205167022243) (lf 7315497029) (lf 132507057627309)) (node (node (lf 47832447049751) (lf 1572928) (lf 47832447049751) (lf 47832447049751)) (lf 3959873587) (lf 122610110882003) (lf 139104127525053)) (node (lf 121508719763613) (lf 35738222026781) (lf 123709890977949) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (lf 10773348923200854310916) (lf 55531042021381) (lf 61029808136231)) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (lf 130304812884139) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 48933972287513) (lf 8523849841)) (node (lf 10805829787) (lf 68723570810909) (lf 9298167940976811278492) (lf 3227941))) (node (node (node (lf 9887797112474236461060) (lf 3375457) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239724199971) (lf 1630279) (lf 1925227)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 5704933395) (lf 1007735)) (node (lf 972861642219094152) (lf 34638307581975) (lf 1794139) (lf 3252619)) (node (lf 53328528777233) (lf 139101174472877) (lf 123710025162911) (lf 3424565)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (lf 123708011454609) (lf 69823216705591) (lf 1013431976714698912)) (node (node (lf 11678236816) (lf 3539307) (lf 11678236816) (lf 11678236816)) (lf 1450121) (lf 14564270217) (lf 68726792429645)) (node (node (lf 117110136283269) (lf 139650057355316) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607917) (lf 121510330671253) (lf 7986667575)) (node (lf 18143888236557) (lf 94905178124558541550665770) (lf 68725987057749) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (lf 15235080355) (lf 106115489988768) (lf 59930162520101)) (node (node (lf 14027202705) (lf 3539315) (lf 14027202705) (lf 14027202705)) (lf 1417261) (lf 100344827939109294114897932) (lf 9298240007368016167084)) (node (node (lf 100615582834835) (lf 1638472) (lf 100615582834835) (lf 100615582834835)) (lf 12550840499) (lf 972895731106496662) (lf 139104060407996)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 123709890928845) (lf 3244315))) (node (node (node (lf 9731907717) (lf 3539285) (lf 9731907717) (lf 9731907717)) (lf 99517413499043) (lf 117111747322053) (lf 13208400238163494748198)) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486540) (lf 62127843385361) (lf 1080995317913796782)) (node (lf 84628054252196339615170568) (lf 11363464596172608667668) (lf 119311441764505) (lf 8523751489)) (node (lf 14966579355) (lf 106115557187741) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (lf 1324114368627269666) (lf 179227241136199) (lf 16040960235)) (node (node (lf 46732801122309) (lf 98967589650476) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622125) (lf 14430150867) (lf 1007715)) (node (lf 32437673631771) (lf 93696104730988573316399126) (lf 6241869851) (lf 3326211)) (node (lf 87046201075363972919820304) (lf 139100905971869) (lf 1008928926708973726) (lf 3359031)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773776) (lf 96114251522628260181950494) (lf 6913040483)) (node (node (lf 2214731785) (lf 3375473) (lf 2214731785) (lf 2214731785)) (lf 32438613270563) (lf 1925325) (lf 110016824881924623630434348)) (node (node (lf 7822230220957885309060) (lf 131953610063926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16174686353) (lf 990909030104334484) (lf 8389615707)) (node (lf 85837127537679366701088780) (lf 103366643826858) (lf 68725718556749) (lf 3326223))) (node (node (node (lf 11074183301) (lf 3293515) (lf 11074183301) (lf 11074183301)) (lf 1351717) (lf 46734412161093) (lf 1603336999258325028)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 59926403964941) (lf 14832738501) (lf 1957999)) (node (node (lf 118209782161559) (lf 1753174) (lf 118209782161559) (lf 118209782161559)) (lf 12282388643) (lf 53332287348821) (lf 8523833439)) (node (lf 1302559) (lf 35738221977645) (lf 123709890863261) (lf 3490077))) (node (node (node (lf 110511187435657) (lf 3473751) (lf 110511187435657) (lf 110511187435657)) (lf 15369347237) (lf 117111747289221) (lf 1892581)) (node (node (lf 29139004465171) (lf 3211649) (lf 29139004465171) (lf 29139004465171)) (lf 3288719403) (lf 132506252353737) (lf 7584211053)) (node (lf 84122774184073) (lf 103366241173668) (lf 123709622493385) (lf 8389402689)) (node (lf 18144022470681) (lf 139100906021045) (lf 52232909938719) (lf 3457325))) (node (node (node (lf 95118293049477) (lf 3424613) (lf 95118293049477) (lf 95118293049477)) (lf 12282355879) (lf 1646665) (lf 16040943787)) (node (node (lf 99516339626131) (lf 1409068) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672337) (lf 14430134419) (lf 811059)) (node (lf 10404368998033204142098) (lf 12282380438) (lf 14832853203) (lf 3449251)) (node (lf 106113677910169) (lf 9298023808194401697948) (lf 53332690051105) (lf 3506487)))) (node (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (lf 2617548835) (lf 4362592313) (lf 6913024035)) (node (node (lf 82209907429036952849055752) (lf 3482023) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102815948431523) (lf 5436448837) (lf 139104127639725)) (node (node (lf 30238650343447) (lf 131953878499386) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 103367511432038939215151174) (lf 8255135803)) (node (lf 103914654638235) (lf 102816283967642) (lf 105180088500219139439820828) (lf 3211543))) (node (node (node (lf 1122313) (lf 3227987) (lf 1122313) (lf 1122313)) (lf 29140078338053) (lf 46734143692805) (lf 15906676933)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 90671650296583557193433100) (lf 14832738445) (lf 69826438324327)) (node (node (lf 819742003801809042) (lf 1867876) (lf 819742003801809042) (lf 819742003801809042)) (lf 1482805) (lf 53332287348761) (lf 2089198)) (node (lf 4228112407) (lf 68723839311917) (lf 139103053717661) (lf 3359011))) (node (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (lf 99517413499013) (lf 954875284611965060) (lf 1974501)) (node (node (lf 29139004497941) (lf 1245208) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122169894) (lf 1080978823225868432) (lf 132507192107217)) (node (lf 88520954912905) (lf 103366241058964) (lf 1008925627905638600) (lf 3187075)) (node (lf 18143888220177) (lf 106115557138605) (lf 123710025195735) (lf 3457327))) (node (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 12101460473106039095364) (lf 62129722712109)) (node (node (lf 99516339658901) (lf 102266661453876) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 12544200349672429731908) (lf 1859763)) (node (lf 102814874558611) (lf 35737953558581) (lf 14698569883) (lf 3547567)) (node (lf 106113677893785) (lf 35738356244527) (lf 123710025212113) (lf 3359035))))) (node (node (node (node (node (lf 141839281831940) (lf 3522875) (lf 141839281831940) (lf 141839281831940)) (lf 106113677861009) (lf 69823350956087) (lf 123709890961569)) (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (lf 1450151) (lf 14564270277) (lf 62129722662957)) (node (node (lf 99516339626117) (lf 131953475846196) (lf 99516339626117) (lf 99516339626117)) (lf 11879686289) (lf 117112149942421) (lf 8523800631)) (node (lf 981886983818403986) (lf 1531963) (lf 68725718605909) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (lf 15235063971) (lf 106115489988768) (lf 15772442787)) (node (node (lf 14026940553) (lf 3424627) (lf 14026940553) (lf 14026940553)) (lf 1053937981860438178) (lf 5167947789) (lf 139104127590605)) (node (node (lf 10256632915856673923090) (lf 138551351017536) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959840803) (lf 122610110881943) (lf 16980476124)) (node (lf 121506572181645) (lf 68723839311931) (lf 139103053766869) (lf 3490073))) (node (node (node (lf 1188963496839159812) (lf 3424597) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 11611185315) (lf 11953868503918762827780) (lf 13208400242012121219142)) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (lf 6936768500368374268044) (lf 62127843418185) (lf 140203773485287)) (node (node (lf 84626873552489231146975240) (lf 2080894) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782356) (lf 53332287234073) (lf 8523849825)) (node (lf 10805829783) (lf 68723570745373) (lf 9298154428528259072156) (lf 3211559))) (node (node (node (lf 9887797121270329483268) (lf 3408225) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628540137507) (lf 56630687899719) (lf 7449976939)) (node (node (lf 29139004465157) (lf 1277980) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 6107619411) (lf 974947)) (node (lf 972865490711134344) (lf 93696104730989123407855654) (lf 6376104027) (lf 3260675)) (node (lf 53330676293661) (lf 139101174472861) (lf 140202833862815) (lf 3473717)))) (node (node (node (node (lf 10872832132) (lf 3440961) (lf 10872832132) (lf 10872832132)) (lf 7084274890716363292816) (lf 69823216705583) (lf 1013431976446263456)) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (lf 96768164659336) (lf 7969930299079227113608) (lf 68726792429613)) (node (node (lf 6641530511650192507012) (lf 105565330604086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 990910679573217476) (lf 13798732086115580952630)) (node (lf 51129237069845) (lf 94905178124558541550665754) (lf 53332555767837) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (lf 12013887651) (lf 12953452704) (lf 59930162274341)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055131685) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 118207768879251) (lf 1736788) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 999917878962077846) (lf 139104060407996)) (node (lf 8117414157133615939724) (lf 33539064438813) (lf 139103322218709) (lf 3277083))) (node (node (node (lf 10268778629) (lf 3359063) (lf 10268778629) (lf 10268778629)) (lf 125906229436579) (lf 125908377215173) (lf 13208400242012120989734)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 8707709974640019669132) (lf 123709085556937) (lf 1144046262788374702)) (node (lf 84628054252200188107210760) (lf 103915996995749) (lf 123709622509769) (lf 8523620417)) (node (lf 14966579351) (lf 139101174472891) (lf 69825498701911) (lf 3309867))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (lf 11745419427) (lf 14362935495) (lf 15906726115)) (node (node (lf 86321931657363) (lf 102266124582956) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688749) (lf 14698586323) (lf 1007699)) (node (lf 32437539397651) (lf 100617327796375) (lf 8255168603) (lf 3350935)) (node (lf 88521357631641) (lf 139100905906333) (lf 1144037465621479582) (lf 3408183)))) (node (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624741008) (lf 1581121) (lf 7181475939)) (node (node (lf 3288473609) (lf 3408241) (lf 3288473609) (lf 3288473609)) (lf 58827831877675) (lf 1925339) (lf 139104396091627)) (node (node (lf 1237015) (lf 1490998) (lf 1237015) (lf 1237015)) (lf 132504104607889) (lf 990910679573102740) (lf 8389615675)) (node (lf 85837127663781805736280084) (lf 103366643826842) (lf 51132995575837) (lf 3490065))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (lf 29140078338083) (lf 55530505183301) (lf 13134568224772871192612)) (node (node (lf 5570224147) (lf 3219847) (lf 5570224147) (lf 5570224147)) (lf 26941055082509) (lf 15906480325) (lf 62129856929895)) (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (lf 12282388627) (lf 48934106603593) (lf 8523735135)) (node (lf 4228128799) (lf 35738221977629) (lf 139103322218653) (lf 3522845))) (node (node (node (lf 13490069641) (lf 3490135) (lf 13490069641) (lf 13490069641)) (lf 12148056197) (lf 125907840311429) (lf 16175128777)) (node (node (lf 46731190509587) (lf 98966247473176) (lf 46731190509587) (lf 46731190509587)) (lf 3154468903) (lf 123709085524113) (lf 7584210993)) (node (lf 119307280507029) (lf 103366241173652) (lf 123709622493337) (lf 7584096321)) (node (lf 35736342749213) (lf 103916399599773) (lf 12913153249393756520478) (lf 3506477))) (node (node (node (lf 112710479093893) (lf 3457381) (lf 112710479093893) (lf 112710479093893)) (lf 15503581351) (lf 40136939708425) (lf 1071986469458690218)) (node (node (lf 117108525670547) (lf 138550008840236) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126800) (lf 981902380739747986) (lf 679987)) (node (lf 10404369013426501148690) (lf 100617260679318) (lf 14832853147) (lf 3482023)) (node (lf 123705863954585) (lf 9298023808194401632412) (lf 6510338129) (lf 3522871)))) (node (node (node (node (lf 2483200005) (lf 3260743) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 4362592305) (lf 15772459235)) (node (node (lf 10805715085) (lf 3506545) (lf 10805715085) (lf 10805715085)) (lf 129205167038635) (lf 6241787981) (lf 139104396091621)) (node (node (lf 47830836387863) (lf 1523770) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 103367511432038939215151126) (lf 114248139091603012690067514)) (node (lf 103914386186381) (lf 1548349) (lf 105181121531399715726917660) (lf 3277079))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 13745036271621) (lf 13745036271621)) (lf 55528894341157) (lf 55530236715013) (lf 15369543845)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307651620) (lf 15906480269) (lf 13503584176538450182190)) (node (node (lf 963857191877664914) (lf 1884262) (lf 963857191877664914) (lf 963857191877664914)) (lf 31339638579237) (lf 48934106505241) (lf 2089182)) (node (lf 6375596055) (lf 68723839311901) (lf 139103053652125) (lf 3391779))) (node (node (node (lf 24740957921293) (lf 3244383) (lf 24740957921293) (lf 24740957921293)) (lf 125906229436549) (lf 1026932878649892996) (lf 1876169)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 1728595) (lf 16175194289)) (node (lf 119307817394313) (lf 1499191) (lf 977398781112287384) (lf 3195139)) (node (lf 35736342732825) (lf 106115557138589) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 918828892453732493) (lf 3408231) (lf 918828892453732493) (lf 918828892453732493)) (lf 1035927981531652258) (lf 12101424440460528091144) (lf 68726792478821)) (node (node (lf 117108525703317) (lf 105565196386356) (lf 117108525703317) (lf 117108525703317)) (lf 12953460911) (lf 12544200349672429731860) (lf 1728691)) (node (lf 120409073885339) (lf 31339772813337) (lf 999920078253867162) (lf 3178761)) (node (lf 123705863938201) (lf 35738356244511) (lf 123710025212065) (lf 3391803))))) (node (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 34638576148527) (lf 1013431976714764496)) (node (node (lf 1433745) (lf 3359083) (lf 1433745) (lf 1433745)) (lf 1450149) (lf 13490495625) (lf 68727060930605)) (node (node (lf 117108525670533) (lf 1474612) (lf 117108525670533) (lf 117108525670533)) (lf 16174686381) (lf 121510599237829) (lf 7986798679)) (node (lf 981886983952621714) (lf 67624193450027) (lf 51133398294557) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (lf 11476983971) (lf 12953551024) (lf 1053968771944571042)) (node (node (lf 11879587985) (lf 3473779) (lf 11879587985) (lf 11879587985)) (lf 1053944579064430763) (lf 6241755149) (lf 139104127590573)) (node (node (lf 10256777031044749778962) (lf 139650862661696) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840787) (lf 999917878962176198) (lf 16980476092)) (node (lf 121508719730829) (lf 33539064504365) (lf 121510733455517) (lf 3522841))) (node (node (node (lf 1188989885118226436) (lf 3473749) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12148056227) (lf 11953940561512800755716) (lf 13208400242012121219110)) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486564) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 84628054144109948558278664) (lf 139654889193596) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11363446580124630417428) (lf 123709622509781) (lf 8523849793)) (node (lf 14966595743) (lf 106115557187765) (lf 9298167940976408625308) (lf 3227943))) (node (node (node (lf 86321394720901) (lf 3440993) (lf 86321394720901) (lf 86321394720901)) (lf 56628540203047) (lf 179226167279687) (lf 7449960547)) (node (node (lf 46731190509573) (lf 138548935098396) (lf 46731190509573) (lf 46731190509573)) (lf 1071953480082866342) (lf 5839151123) (lf 974931)) (node (lf 972865490711117960) (lf 93696104730989123407855638) (lf 6241869907) (lf 3285391)) (node (lf 35736342700049) (lf 103915996946589) (lf 140202699612375) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (lf 8264866511433774596240) (lf 69823216705567) (lf 1013430876934635680)) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (lf 1400875) (lf 181426532859980) (lf 59930162339885)) (node (node (lf 7822230220957885309074) (lf 117659958689846) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953460881) (lf 990910679573217428) (lf 8523849851)) (node (lf 51129505521685) (lf 94905178124558541550600218) (lf 53332555702301) (lf 3260687))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (lf 15235113123) (lf 106115489988768) (lf 1603340847750594628)) (node (node (lf 1543675923) (lf 3277175) (lf 1543675923) (lf 1543675923)) (lf 59926672416811) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 100615985504407) (lf 126458199326806) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 999917328870719638) (lf 2089087)) (node (lf 8117414155484147122316) (lf 68723570860077) (lf 123709890928797) (lf 3391773))) (node (node (node (lf 13490004101) (lf 3408215) (lf 13490004101) (lf 13490004101)) (lf 12148121765) (lf 117111478853765) (lf 1071983720075411622)) (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 132506252353741) (lf 1144045712696983726)) (node (lf 84628054252200188107194376) (lf 103915996995733) (lf 123709622509721) (lf 8389533793)) (node (lf 999887088878043286) (lf 103916399665325) (lf 53332690001951) (lf 3391789))) (node (node (node (lf 112710479126669) (lf 3375461) (lf 112710479126669) (lf 112710479126669)) (lf 12282290339) (lf 15436677319) (lf 15906726059)) (node (node (lf 99516071190675) (lf 105564659515436) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 14295916691) (lf 1007667)) (node (lf 50031738724379) (lf 100617260679318) (lf 6107586587) (lf 3375365)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 1843297) (lf 3424567)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (lf 8265006124671490523280) (lf 35738356260897) (lf 6778806307)) (node (node (lf 5435957257) (lf 3441009) (lf 5435957257) (lf 5435957257)) (lf 10994736874783114616866) (lf 15705260236) (lf 132507057873069)) (node (node (lf 30238247673875) (lf 105565599039546) (lf 30238247673875) (lf 30238247673875)) (lf 8855301943827497320592) (lf 1761367) (lf 8523833403)) (node (lf 85837127663780156267462668) (lf 103366643761306) (lf 68725718556701) (lf 3424531))) (node (node (node (lf 13221798021) (lf 3440973) (lf 13221798021) (lf 13221798021)) (lf 55528357404707) (lf 42336097181701) (lf 1603340847750348836)) (node (node (lf 5570256915) (lf 3277179) (lf 5570256915) (lf 5570256915)) (lf 59926672416781) (lf 13758931085) (lf 69826572574823)) (node (node (lf 118209782145171) (lf 1835104) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 48934106603545) (lf 115457101795695841518534718)) (node (lf 2080595991) (lf 68723839311925) (lf 139103053717709) (lf 3440927))) (node (node (node (lf 13490135177) (lf 3539287) (lf 13490135177) (lf 13490135177)) (lf 15369412773) (lf 125908377182341) (lf 1974503)) (node (node (lf 46732801122323) (lf 100065759117336) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 132506252353681) (lf 13577312605488510795824)) (node (lf 88520954929289) (lf 99517749035156) (lf 119311307448473) (lf 1729450434148171840)) (node (lf 53328528793629) (lf 139100906021037) (lf 12913288357932669026334) (lf 3522861))) (node (node (node (lf 774704907479523460) (lf 3506533) (lf 774704907479523460) (lf 774704907479523460)) (lf 15503646887) (lf 44535120453641) (lf 1941613)) (node (node (lf 117110136283283) (lf 139649520484396) (lf 117110136283283) (lf 117110136283283)) (lf 11879702701) (lf 1744981) (lf 13651140118577370775602)) (node (lf 87421711769747) (lf 12282282134) (lf 14967070931) (lf 3514795)) (node (lf 123708011454623) (lf 9298010295745849426076) (lf 106389051217826615441096736) (lf 3178809)))) (node (node (node (node (lf 4630683653) (lf 3375433) (lf 4630683653) (lf 4630683653)) (lf 87650737709102135901454371) (lf 4362592289) (lf 15369789603)) (node (node (lf 11879456909) (lf 3539313) (lf 11879456909) (lf 11879456909)) (lf 102816082649251) (lf 5436448781) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 138550948364346) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 103367511405016791359471638) (lf 2072701)) (node (lf 121508719730843) (lf 35738222026805) (lf 123709890978005) (lf 3375385))) (node (node (node (lf 40133315338245) (lf 3342675) (lf 40133315338245) (lf 40133315338245)) (lf 55528357404677) (lf 55531042086981) (lf 1062975421309026468)) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 90673421184014633310388236) (lf 8707854109071898083468) (lf 140203907735787)) (node (node (lf 963870386419859607) (lf 1966192) (lf 963870386419859607) (lf 963870386419859607)) (lf 31339638579221) (lf 53332287332425) (lf 17114710238)) (node (lf 6375858207) (lf 33538661785629) (lf 8265136760400524181660) (lf 3522851))) (node (node (node (lf 24740957888517) (lf 3318163) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113556504708) (lf 1026937276696404100) (lf 1974473)) (node (node (lf 29138736029701) (lf 98966515908636) (lf 29138736029701) (lf 29138736029701)) (lf 16040468655) (lf 5839167571) (lf 132507057660081)) (node (lf 720660063086346376) (lf 34638441930791) (lf 1008925627905540248) (lf 3219847)) (node (lf 53328528777241) (lf 139101174472885) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 918828892453707908) (lf 3424615) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879637157) (lf 12101460469257547055112) (lf 59930565189677)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (lf 16174686383) (lf 12544182333624451366932) (lf 15168323762)) (node (lf 837756402579759250) (lf 35737953558553) (lf 1810525) (lf 3211529)) (node (lf 106113677893777) (lf 69823350956091) (lf 123710025179345) (lf 3440955))))) (node (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 34638576148511) (lf 1013431976714764448)) (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (lf 1351817) (lf 14564335817) (lf 62129722466349)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 121510599237781) (lf 7986798647)) (node (lf 1286173) (lf 94902964506261946789871642) (lf 68725718605853) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (lf 12013854883) (lf 12953551008) (lf 1876069)) (node (node (lf 14027071633) (lf 3506547) (lf 14027071633) (lf 14027071633)) (lf 1053944579064422562) (lf 7315496973) (lf 139104127393965)) (node (node (lf 10256777044239291965458) (lf 117661166649416) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12282405043) (lf 999917878962176150) (lf 16980345020)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 139103053766813) (lf 3195163))) (node (node (node (lf 84122371432581) (lf 3490133) (lf 84122371432581) (lf 84122371432581)) (lf 15369281699) (lf 11953940565911115702276) (lf 13208364209366475784230)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (lf 8707655931444491223180) (lf 53331750363153) (lf 140203773452463)) (node (lf 84628054252200188107210772) (lf 11363464594523139899412) (lf 119311441764553) (lf 8523751521)) (node (lf 10671579287) (lf 106115557187757) (lf 1826911) (lf 3260711))) (node (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (lf 1324087980348203042) (lf 179227241021511) (lf 109412288176133265261609002)) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 12470404365078758055954) (lf 974899)) (node (lf 1269787) (lf 93696104703966975552176150) (lf 8255152219) (lf 3293443)) (node (lf 53330676293657) (lf 139100905971885) (lf 140202699579551) (lf 3522869)))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (lf 8265006124671624773784) (lf 96114251527134608856825886) (lf 1859683)) (node (node (lf 3288473613) (lf 3342703) (lf 3288473613) (lf 3288473613)) (lf 32438747504683) (lf 1794253) (lf 110016382146554406048989228)) (node (node (lf 7822230220957683957892) (lf 126456051843126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174817457) (lf 972894631594852500) (lf 8389615723)) (node (lf 85835946946058649289785356) (lf 94905178115550791936065562) (lf 68725987057693) (lf 3293455))) (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (lf 8338730055520019054755) (lf 1613893) (lf 1603340847750594596)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (lf 59926403964965) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 118208171548823) (lf 131955757547606) (lf 118208171548823) (lf 118208171548823)) (lf 12550856883) (lf 1777753) (lf 8523833455)) (node (lf 8117414157133615890572) (lf 68723570860061) (lf 139103322218701) (lf 3440925))) (node (node (node (lf 10268844169) (lf 3424599) (lf 10268844169) (lf 10268844169)) (lf 11611185285) (lf 125908377247941) (lf 15504023753)) (node (node (lf 29138736029715) (lf 3539327) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 132505178579089) (lf 1974385)) (node (lf 88520954929301) (lf 103915996881045) (lf 119311441666201) (lf 8389533761)) (node (lf 1318945) (lf 103916399665309) (lf 69825364451415) (lf 3440941))) (node (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (lf 15503515811) (lf 15436792007) (lf 16040943843)) (node (node (lf 117108257235091) (lf 131952938975276) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 14698602707) (lf 811091)) (node (lf 10404224882845128286226) (lf 12282380454) (lf 14967087323) (lf 3424517)) (node (lf 123705863954589) (lf 9298023808194401697964) (lf 6510338141) (lf 3473719)))) (node (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (lf 1335331) (lf 4362592317) (lf 7181492323)) (node (node (lf 5436088337) (lf 3457393) (lf 5436088337) (lf 5436088337)) (lf 102816082665643) (lf 1679437) (lf 139104127639781)) (node (node (lf 47830433718291) (lf 117660227125306) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 48934106488855) (lf 8255266875)) (node (lf 85837127663781805736230924) (lf 846779546229620890) (lf 68725718491165) (lf 3522835))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894275619) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926403915789) (lf 15906611405) (lf 62129856897071)) (node (node (lf 118209782210711) (lf 138553498501216) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 53332287348809) (lf 17114710238)) (node (lf 4228112411) (lf 35738221912093) (lf 121510330736797) (lf 3178785))) (node (node (node (lf 900803498022609028) (lf 3277149) (lf 900803498022609028) (lf 900803498022609028)) (lf 15369281669) (lf 1026937276964864197) (lf 1892553)) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 1008921229187940496) (lf 16175194349)) (node (lf 119307817394327) (lf 846776247694688404) (lf 123709622395033) (lf 3162371)) (node (lf 35736342749209) (lf 139100906021021) (lf 12913288357382577635358) (lf 3359023))) (node (node (node (lf 918820095555379332) (lf 3539301) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 48933166964745) (lf 62129722712165)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 48933972369477) (lf 1859795)) (node (lf 102815008792731) (lf 100617260679318) (lf 14967070875) (lf 3522821)) (node (lf 88521223381137) (lf 35738356244535) (lf 123710025212121) (lf 3277113)))) (node (node (node (node (lf 4630814725) (lf 3408201) (lf 4630814725) (lf 4630814725)) (lf 11208532131) (lf 4362575929) (lf 15772475619)) (node (node (lf 14026940557) (lf 3359091) (lf 14026940557) (lf 14026940557)) (lf 129204361715875) (lf 6241755205) (lf 139104396091565)) (node (node (lf 47832446984211) (lf 139650460008506) (lf 47832446984211) (lf 47832446984211)) (lf 3557187603) (lf 103367511432038939215052822) (lf 14020088513050138345532)) (node (lf 103914654638229) (lf 35738222026797) (lf 139103322218715) (lf 3408153))) (node (node (node (lf 40133852209157) (lf 3375445) (lf 40133852209157) (lf 40133852209157)) (lf 55528894275589) (lf 46734412128261) (lf 1892455)) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 90673421238059478307602444) (lf 1712209) (lf 140203907735783)) (node (node (lf 963870386419851410) (lf 138554572243056) (lf 963870386419851410) (lf 963870386419851410)) (lf 31339638464533) (lf 53332287332377) (lf 17114710238)) (node (lf 86441664369572614550798358) (lf 68723570810925) (lf 9298167940976811344028) (lf 3178789))) (node (node (node (lf 42334217805837) (lf 3342687) (lf 42334217805837) (lf 42334217805837)) (lf 1368103) (lf 1026937276964839556) (lf 131956832239816)) (node (node (lf 46730922074117) (lf 102265050841116) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 6107603027) (lf 1085498367919390896)) (node (lf 972865490711134356) (lf 31339772698647) (lf 1008925627771322520) (lf 3227907)) (node (lf 35736342732817) (lf 106115557073053) (lf 140202833862871) (lf 3391797))) (node (node (node (lf 253969) (lf 3457383) (lf 253969) (lf 253969)) (lf 11208532105) (lf 12101460473106039095304) (lf 68727060930661)) (node (node (lf 117108257235077) (lf 117659824472116) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607919) (lf 12544200348022960848916) (lf 8523800679)) (node (lf 981871590655615122) (lf 35737953542169) (lf 53332555817045) (lf 3227913)) (node (lf 123705863938193) (lf 35738356211759) (lf 123710025179297) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27e449041919252044c47183391372266c4fa818f0f5e1dc442188710322058c0b080ed057a07cc0e289350e96275639d8942857b2544005899b011209ac4ea89bb051605f432e865705ea0af447849d584d60a744dd822f0c1e18c20c8c52f0aae14042c58934817b00f44948039007a02f40c38a1d022606423d3c3d70e4d06460c3865d0f4d02f603b8113012200f40458013002200540078039001a24a44718905017a0e6c1e083b3077a25040c889bd935623c205ec8e3031e1ebc3b887e111c62414507816302c202f41a3831913a902f648288e31256043c1a389fb017a0c6449a891303e60224138836c8323044c4958921137a24d42c589fb03220e6c1d383bd0f5e246c47887711086281c0b1816103e2043c04480bb017a27aa4eac4f513aa27cc4894a2987d21c9a03bc03b00ee236203fc0f106a501de03f8077022600e400688e3129703e40ae81f903f6248449a899b12960fa4513c7511281132e265860c944b16e4511c3e30e4d28861d8839d11d501fe03b803d007600e403f88d9143b044c49488e3124207e44de8935143a287e32e893c943b1d344a083e3084d277e3a389428adb09c4044407f807a01fc494416f931e13f203fc03b11b201dc0898013002a00e432b865b127624e447189050c2218c443987730fc601fc2b6855501f6058203fc077007601fc009801100020d241a2839d0632277c0b7484785320b123d3c8e3127a1d4c49a855703f6058a3aec98f068d15b603b803b00fe004c0088015000224144a381230f321d743d3817102de15b42b4831b073a0d1c3f288691256211c27f4a1b849228523d6c8bb0f5901de01d807711b1286634f872a8417181430681c50415285e25984b10e4528561f3835080ef00f403b892894271a6c3914a118d4a1c8a4e2c6bf0e7101de4e280770766024401d807f0026004400a800f0002195c32d893b12721844318887110e61dc43b987af0fc6065c1a3856906320c6c0b989df93be048a507c557139a27ec49a481b911a206a506c3f70841282e4b7864880ef27140b38093012200f40458013002200540078039001a24a4089865d0cae196c49e893b127224144dc8611057a18c4478887110e61dc43b987af108a281c0b1807705ea0224504c1f31409281e29789e9136d01de126828b030e058c0b080ed001609ac112808900ee07cc1cd89350b16065a502c7531269280e42188af0f5d271601d88d9124200f44e2892893c3259c318407785860b1425d8076938b00e408989bd138a0c040458013002a003450186570cb624e449a893b0c2218c44398773108a27844e689d502c6090c0f8828b04d602224f0c091007601fc0098011002a003c00089fb0b1613fc1d3856d09ba27824eac9d51255280e01c8113001a27e2500c873113221124fcc9bd0cba241449a893d133627e44fec74d128127164e289fc93ff09c41ba49fd807a24a24f9c26d06620db24e2c8f1001a003c00a80130126059c4f9865d0cae196c49c893b120a24f41de89c493f7162c0cb87af0ee21f8442183470de613fa4f9c9f311e11ece3bc87b293e7196c4f989388fa322643e847cd8f9a224a4fcc3dd129527de17d808893eb0e6c4a5486f917621ba4f9c65d0cae0af24f8c24506a10af649e893b0d0627144cd82bd07360eac1468397123527be34f872493db0f042c7819693d70a5c1cb49e989ba13f24f3c5df0a4d27961e085950e3d278e18088f093c304940b989df8f32277645987a68f9b22ec3e649db81ea271a4ecc3dd06a51f3e19680ed06a50af631a87cf0579275e4cd835493a715544e949d58aaa002c4e9c0ef02c126e648289b9125527461948350939f155c49a49cd8aaa24aa4e5c1f101112726268860c938f13b406449c58c221a0c4e1c2bf0c661f3e3e789c1915e21c24dfc3dd0e4d26f62ab820702c526ee32d8938937304042aa8160936f153c49847c7911a1f1a4dac1c902fd26ce0a387e98fd2231c3ce49b1810212343c489af916620aa4d6c1cb0e7526ae39287270d3225824d4c5b90e4d269e2d5850c90cf21a443349a589d214a24d1c32d01ea0d4a4d0c0f5001521f6457887c8fe71de43f948c5918e23124cfc35106a603d44a8499d864e0dc24cdc32d13330cac0054997838e02fc09c47ed915e1fb2427c8af109d1f9e3bc87e6932b13a4292499382921f7e3ef899191761e7a4c7c9770fc9263607784ed0a19262e10280889313227c37a4987861e07c42154985810201143c388b10ef5260e08383568f2301ac166476b81021dac3c84981877e25fe11d834092fb137437a497b86361c7c1a1897992a622f24bbc775108d25d618d834292e70b341648221054d22e645d88b892e31354304496f90da21e6463887892db201c4b5c8c70fd1088e111862492d3065c0c9805d02d605a43c2c00301021d6c45987888ec3065c0c9806302d61e143afc0030ec21d7a4b3c7e312cb2264439496386320d0a406c779101925862d1895f8b6a12524aec8bb1081256e2cf85af09292566001848d0ebe22ac41649578b561c8a4aac3dd0e49254e3b887e08ed3000c3b587688fb722ec3ef42f381020bcc3c388b10fb507be0ff81ef0111254612282530015253e1a8835304a603b4005494d8896142a4a5c35106a603b407e8949848a002a4a3c3791209234e1bc837d11a5) (ReplayFast.packedGroup 6 0x1a7424a48b385220e22458c10301e2002a457c0e1068522b63418a5a9157002c03fc32d00fd000e00187cb052922a61498958914f1a9c24a48a58b8e1cea451c28f0f091b2e33486ca8133016c263809891431c0c1b1489989aa18323c8c3d30f21225e18c883d068622363ed87ea9113186c37e4887865e0e62442c31d063e1d7a43fc4b709661442244c4890a1d21a602480aa90bb184c18548538df6144241ec31906c920ee18c836280770f4c01d48178e122b8a281c0330a05123642e848c81032174040400390ba000a3b1c88d0ec5139e45584e68f8b22ac3e247c191561f023d8c8b30f611d6e459875a902722cc409478391661e0a3bbc8b10eed203e4588816843b203c10e40b7901e02da010c80f00411f5640787d48faf22bc3eb4787915e1e1a3b6c8af0ed9208645788208f7b22ec3de478b91761e2a3fdc8bb0ff502664348098907321a4429482590d220923cac8990f291e4e44c8792906f226444b4835913221fa411c89910451eee46387ba85b3231c16c478f918e1e3a38dc8b50e351c2e456870a8deb229437a4831914e1bd23ecc8a90de91f5e45186f48f7b228437a4667910e199a3ddc8850ccd1ee6444866689cf20e427347b5907a139a3cbc83b09cd12a641a84a88f2b20dc254448d9062123216cc7d705b11e4e3ec82d8843b1ef410e478f8f7208723c5c7bb043906fe3da81be816f1e5c05b47878f2a02da04cc793013102063c780808eef1e1c040476f8f160202010c77700411db63b780208ecf1db401040038ece000a3b1c7630005281e3828a0692d30eac4b4403b865e00ea571c53515c521c61bc887094fb13ac53e42cb8d320b2a415c3211055286e1958a1a954b0b845524ae389ba047428d478d8f1a0202332c0030cca1e62570c5d3135f12344d788588eb71d6c0014adf80920a2a401c80f10051fe646387f880ef0c0c03b4add8c3a08ba56dc6f10c5d1efe09a83708eaf000c120875711621efa4c4c5df09a2152c302430b918e262217cc30b05f2022256cc29907212b5e025816280fb013c5568165097200ac03e4ad5826e0dc2569c56f0e7529ae5358342959f0cbc1e98ace95a30cbc567c29b07212b3635e8738959717e436f4ac9895a12dc36f4ac78452089c37e47b781021e1c45887b6900b04bc2f0852a881f103c40280808f1b22343c645738ae60e4a562c3c708512b0e0e784288b87061c2e14ac180a602aa55fc6bd0d2a1b7a55ec12b0a4d2aee26e84fa95730dc41b7812d0ad92ade138836e956b19a424a410f8062043a2b8c5710ade1492559c05502c92ac618689f6955f04c40b14aad809e02aa555c4dd0a391716014828a8b7f171424785be95531b9c3728a8e954f0c3c2154aa58ce20a8a551c24305320b0a550c299045d2a7e18d83a9068d2a7627185c90a312a6e03581f7035d2a664588757000520564558814952f04740a44a95822614723bfc8ab0efd2a4e23c851910962072548c30108490566050802502b2015a547c343131e13ea546c5b90a22144c274855c924b0ed4492483390661232545c3430fbe050a544c53f01c22a12543c329079a0d5a542c14d15071f7c1a14a8186360e741a14a7f86360fdc3d24a7d8b4615ea1b6c36d04fe0d5253dc3550df6143a53cc029090a015a53bc4dd0a6610dc27e8a010c5929d630b861912b129ce2c484fa92db0df41fb8321084225b43d24a718dd613ea51cc319147129be08c81150f0929b618c834492eb0ea44ba497d886e25f2535c6f309f5252e38f894b09f51e9608e870906c90c1e231864885ef0c1c17b80888f4322bc3d047798ef21e923c4c789010129a63ef814c94cf259c1a340bb81760612532c2db0549298e12a835094c312d431e4a5f84620d52416c82d0919264633e895890832644420497d8c2218b244fc61109ba1c1427e897d107e231c44f4a5d826214a22f8c5f1028d296e21b863494b314fc0f381468f4702fc3d14a5781ce293e2c58a4e94ab1a0c3174a538c621bbc27e4a4f8a7a293a528c5c70be927a621b89e8949f10dc2804a4d826a0dca525c0e109f929261f5872a948f08ec4dc862c948b04c41b84a4382aa0a2a520c6a70e5521ce136836e905f215c3b2c48d0eca20ba3f0c2df044a0a9a3d1c1c703091dce43487a28ee31f843f187710ee622f4439871f0dd218ba165c3d505360b2a4c5c1f3131528fe09883728a07140c22c4a318b4628c251ec0e10691212e463884a94770cbc1c94a39877e0d0251bc203061a10aa4e8c3c513a110460408411100b1e344468804946b0714519c0a5011128c62758510945f177c39b4a2d8d861ce2515c5d909de149250ec12d0111283e17e8088862703fc28742ff86260bfc0444829814a0b7404447598eb220a42464a0d86360e741a04a0786ca0d8c08f826504c61e12332c8b30eb50856237865708d5083e10780830429198e33186650c5927ee26e851a93f311f404a847893eb097c13a893b0c221bfc32249eb8e2a0e224dcc9670681252e45e8843915e210a415c70308120d9201dc03b011205dc1c9403b852e0e42008c03b002223623d8c82b09191dd63ba87b090e30e7450647af8bbe1cea15ec243051506461978370817b07041c9407785ea0222008c0770226024c048803d0116004c0088015001e00e400680bd1296044c0c889290672)) (q (ReplayFast.packedGroup 6 0x212c41289770a3a11f427e81130072032c0b04c1f81fa094c1aa4c1d90da18c260dcb9b027d306614d8396982f0e741fb889696b31a643924539823a14e45ac4c15898a11e2609c083009e04fc0b14c11887608fc31841118a7604425e4c07f13e22f240054c0f89561362606c92b09d224c259cc52f0a8614dc29e88d912622ce44954c0b88c62dd6425887916ea1472604c39b077e301e4f1842295bf0c3456f4105820a002a602c0e1180710dc27e4c01865e0dba5ffc24f15bd2ff634b872497f71bec1b5852c97f31f9c4354bf795aa02225fac32f156d2fce1f185bb0e552fc611d868311a927de1f189f695230f8454842a7859a0b1c1e382a697df24141bd891282e30ba40b847bb85261eea5f6c4f1026a14b2572c61115c90c1e308830691af0d7c32448d3886610ec4ac47ab8f56234c46b4beb886e118c308881e97d310dc59a478b864218443838263052208d4324878b10f52f9e28e8be5907220c25f1c6b30526199a5f0c4dd0b2a036c4a545fd8bfe17f40554bdf907221d25eec6830476299c46a4bdb8e0e118c08e87d90c852f66199813a97af08d44ac4b358e3e22f442189c116692f561df823b068d2f4e27689510df60d525e8c451006d2f3e287850d0962116a52fc6310196297a5e6c66f0df921ce1988872963f2c7c28e4bcb84ea0dca0e3c0bf038d27c619589f09793040c5e24bc786520f441c94bc584a60d625e1c57d0e4d2f065528886934326842864aeb8eba2baa5dfc36f08562ef613881ec97731b0439c48d58c2218ba469c8d311a9242e4ae8b2c87cb0f941ac47ab8f562ee448547ab86fe1eaa5ddc08916fe10aa1b4c32108120da25dcc8fb06f6235a3d5c8d311ed05c63c687ab136205c438b838a80e703dc03981a6976f0f441ee891b07fa24820e3c1c702752ed606e803f0299269e2a289a69767176c39d4adb95b60d1a5a2c7510ea624fa526c3331499091e12b824700152c3627485450b562d12519c697161907060e08a3297631a74530c693092912ee25d8a60975f0eac1c549c98aa227225d6c4fd17571bbc3164ba984be0a2a30ac6130c292e9e18682fb011204b41ba4ba58252274a5d1c131174315244d24443953220442214b9f8d8e1ce25cec12d02c52e6e0b281c302c12e6613a836e972f08dc3af4b95859a0b0c34a82a683db07f40f6808897271a4c3924b918e72109c2128b7f10512e3e00a8446971b073c21549938a6a047418c80e1132622ba5c5c8590ba92e2621c84fc968f1c1c08e853b08c62e2428e86f30dde0d9c5a3864897131c1c42a88510fe620d41b386f10c912e1e1b386f30a392e16383811d08c62aaa40fc62d103e11e25c1c1cb027d2e0641a884496ff071439d4b7d8afa142a50ac46308fd26ce217862c8fb32d5428f462b8fb20c2c3f3883f116e0d1c27f862b0e3d20f64d9883c827314a429281cb017204e23c0c24d142901863bb878100c12dee0b280b9027d2de626e851896ef13a42854b758dde190a5b9c61f0df92dc62d1850c889b11341894a8390f2190a088ca83028d04360868005022127de5b8842703da27dc2124b7183fa0c342164b6f8b162db626e84fb0a322dae4ae884c96d320e43f24b6781c2225a5b2c62d16c7280427c4b6184760d225afc1db09f62106420814696bb0c2c3ee4aed8a362bb40a34b5b865621ca5acc1dd028d2d5641c888094f70d5453d832d06562d525abc5470a1d2d5622a800a94970ed41d188f891570e8c455481983ce0dfc544446585c61ce216fc6e509ba1384324875b10321192112c2df044905be06e816f029a1e7c3ed895d068a007c5254b53847e0d120b7c013002a05ba56cc33515b12d4619b81790725089611282a2941f0c445074b4f807e1e125a6c31908060d925a5c24d06520f341a8416f82de0d125a4c1c302712d1e41a87ee968b142c2868b438066116a5a0c5a9099a1832060c0c1027d2cfe2ce85db0c0d09e61b7837104f2287259ec32706e52cee27184e512b1174628e851f09ca1d7c2e84b398262269259bc3310666002a2e8c82d0ba21dba409c8130ef92c6e362873891570e6c1da83b9077623e447588df1636096412488aa966b18b437784f896670f642134b319156236a597c32706a92cb629a8aba94e714fc5394b2b880e10143b74b29917a210c2804b27917a210c27c4b2589c213f2591c03100152c86309862c96270c8408c8b12963f1bbc3244b1d8d7a1cda30ac82d0c2a1d7a58dc35106b20cb41958b06905f0e8c1d488fa8d1f1a3c246888a836f0e3c1c481b702e11666417859896330cb40054b1783ca1dba58ac61d0c792c4e203836496230c9c1b74b0f899a1822586c6a309292c2e268860896130c6c4574b078206002a582c8570b352c0e193835290af13ec24f84fc8b371d9442b859a8f6f0384540466589ba1384332812683d31edc0f44b0184b20d622bfc4df0afe13ea57fc059015525ce037897295fb1c044984afb8b8e146a57cc16b071d2bde15f82bb00c20a4c57ac7590f0102ee0d780bb0355207e437881e95e721dc3184af18cd21b22577c0b902752bb6425879c95d714fc06d858b09f52ba606186fc95cf0c9c1a84ae5886e18c22f8c11d09ba14fc3ee87e510961dcc4bb85f095c7184432445f1902e17c427d48c787c228623c7c2910c321e3a45dc8ef116b) (q (ReplayFast.packedGroup 6 0x24c2652c74f1281328610a864c9937032c2894c798e9e067c49e4c758e9e24f2082c0f302093096361861f0c992aa61da8940905f0ce441748e191c207f61d9839d11bd05ee0fe8ca1126a24ac070853f02f624843948aa894ab27dc471417b926a07f449586e714aa24ec38389130ea205ec45787e50ee629640898cad02821e44236855f0a52302637d83708f231d4c50f417b92820e6c1d983b1073a238c478891b065e2b4419a803b16a20e4c181800b02f6093c24a86a70f2129560fe892b01c224d429f8ca514aa2aa6554857d0b12162c64d894094ab3284652872987362e42323c9210ea630922dac753127911d634b863c83fb29546568729194224d449d85b512822ef44948cab061e1c1c489842b039e150c4af86e30dce1ce464a873b0d6207f42e388e301b2163c63c83430fba1f9443c877310ce051c2fa811308ea0dd412f8646977b1974655495f8782302463a8bbd11c516d649d8cad0dce28944de8a910e721cec47188f10bca03641a187e312ca112c49c844f97e224f45d886bd12be1c8a225c93b0e0e244c65684e90b6a112c519849508da186c444844f166e095c31e4cad92621c1449d4a55951a1ca4650893514aa2714655c941194f1d3449e4a558dce289447180d9194e24e44de83430fc6259464186e30e721b0c35783e111e208ec52a49bd944a238c1cd83bd137932a634c88f0994f28b42da8bed892a2bfe2f2873a951b32844d6c14112621c24489827506de0dd419989ad0275127e24f847886ef0cbc1bb4729924224d43a88728948f179c2934729924213d465081410dc61b9c4a08ca512761c144988c0d0e52281449e865d0cb224e457f80cb01b2238c6368a8d19261c8c21788f10cea291a57fc93512823284652893b0e0a24c427a8921181a1ca4502893d192a1974494854308da0c440f381410dce0d0c54287e500721dcc3ba8867028e044c29685c70bca2ec4391857d18da16e42fa8197041e12fc57f444f88aa113c59b86fd1112187424a800b0bca2fb2652cca1194a30964e2893c8e5325041cd83b307620e744718c6d11e2246c39486a70d3212542f28c24994b24d4651c753124132865268942993f16a424a44cb8b5215442654c9d897e1b7a2dac5b50d461c8a64dc727145f0f8c47146af8e4e30fc2d18494833f1afc517410b8bbe13a42a285ab0d5e149c64087270c0e02e40cf810a993324c460685df0a8a149264bc59f092925361eb891a8c9f0cbc37e444b89d2151c225894d0c9e143c2da85a31276125451987070c362224489863d06620ccc5914c958e761ce42f38b458d82022249bcb45126d30164c7892d8a823012487c90f0e0e3252487c90f0e1224b264ac7051219324e1f589a8924706e4208482f92360e7441789229923169c34c8494924b24944a24c8f8ae61252470c8e1074e246a646c74112792966070837f14b132163a58934949b1bfc49d8a4d12821d046414c758752300448d4c738e8a2502526c70312261bfc49d82750dca1b9c52680e1190a195c49485410ca224e460288490fce31cc4908c01123632341a3823b11e20f8463a4c8d87360e94645cc7511e131ce3728a4d0dfe24ec3808931190a195c49485410ca224e460288490fce0384373837f115e2a0448d839b07620ecc47888e30b661ca434c86a7092a176463b4a4d8e06244c37f893b04ea1c04498892b181a32142a285ab190229346394c89927609d46004c8787ae26a2642c9350dfe24ec3a38c838caa24f2640c50b0066143263fc74b12412d0e285850d142e2d0a63ec9650c5931ee2b78494929b151c4a64c798dce0f040ee8a8498ef13bc6124c758e4e16bc2cf8b59092931ce00583310c421bf2638c50b0a1a31be0198b3698db24ac47185b9128131ae31286fc98d30f2c3924c5b87d2316a633c463182931961978a4498c714bc27c4c61819e03743b449a7823a269a62fc057051531762318518987730ec1a44c5b81f22c0a62cc4ed0015315e094837298ab16cc1eb872a950f0934543463b8a22143431d80350906116a616c24f1859314e126835891430c844504c518a922652505c61108c6282c4be4c4f83b625b2626c5bb0b4e1252625c3b106320de44dccbf1047626e2624c31906f20d02623c1b9028d1f7e3ef814695332a643bd4c4581c2236219ac3d315b10b26137833485870b241618675046218ba621c939127a19fc4a04c4186321e9261fc725096e1c9a450c409114130f619483529877038c4424c398fbe0d2261bc5b30e4d1b3632a86cc986b16242804c3386362f52618c30f085130be349872a985b01c41664be98d162fa254fc3bf0d1608ec4bcc713153e25e438f4c2b82f60e4a55ec4f1157930a63c6879b024d2a862ef854d0c0d1fa63f48364866b0cd4310824315412d363818b4c8d2b1a8434a8494984f162c07384dd0a622a3a612c17b0af52d9e2d1872296bf036c5af49a786f62d9a3dbc37f0f6d1abe27489a68d531aa424886ae85bf1bbc16f4c218e0a30825edc53b17b520f61bd883c982f0de460b4b758e0a2dd204cc1e10131264e1bd8992970b14cc5c2478f86461e3a5ffc30317fd0da63818368917722ec453c699114d308e1e981af035201c40bc800a96bf16545af4b818c2213742318533086e19245c084fc984314cc23184dd0c2210dc318886d10ea) (ReplayFast.packedGroup 6 0x25441ac4b2581aa2c9265dc8f3074623aa65cc4dd09c20492580c0fd1601306619b81791832125265bc4e1151d0b2e03882ca908f0924423425b8496096c0054cb181ce258a017c02f08b531f642286e918f900ee352803a99232f3c01a850e98f3093c0054949864e324463c894899230154025810106aa091412a8c59179d25260808355183e252263fc531125531e6076812902c1274e4e98c3b81fe002a575c31b15d5302630d86728fb30c1c29b84630fb115e62bc84f295770e8455d4bd987a20d42056c4e5015a14725dec24300ee0a2a5ddc30301112dbe0738b6e973f0e841ce88dc96c7012c07b82f5049e2cf6138828a964731fc49a4afd8eb61f0c13346e3976e250207bc04b01ee1b8a0fbc04f03ee0572371c15d03d707ac371456d8ada0dd257ac611086e2d8c3184aeb96ba2832535c7db12ba29aa568c79b02452aee47088f8954309d459e8129064e25441aa4a4b8b16039c55d41d383a6077c3b74a2198760d02483ca2111f20e7c474482f949620bc4834a9b81da03f4005474b926a24843a58942951b09d45884a7393e20d4c5918350949b03d4084800a948f2bf44a149cb88fa27e4021470180da06ba189c4bf08f105ee22a8312802f05ec00b88d90e0232b449d86ff0e0e250c489813106ea1cec23285e7146e02224dec12d06e11c0600b817b11b21c045cf895b137a1c0448987091262005c215873b0bce2ac24dec01702f62364215895f88d204b4558470182f623643808942903700e4065815c8e031c0c48987011035256e10189ca8c8f143c0148bce802f005c489870912621c1c49d892102f623644af8647126a256c63c894092b7177c39b86c30d8e262c4ad8aa08d2b1a5447848118bca1cda323c95f002e244c383864712751b9e62688e28dcb057c0b2812f009e0222371c1f7011100ee1ea8724802f257c0bd88d9124200ec0988375002e1b8a283c7511269005e136827102f6236401d8507127604c40c8891b0a5e15242a7854d125624a42368935002e2ae404485e717f5005e1ce817b11b21b94373808b009e203c47181e301ce162c27d897710921f9443a87b3068e065c3a98017127a196449c897d047608dc2538760901f07dc0ae87ff81ee03ac00546e384e205ec46c803b02621b8402781630dc6081610289348dc705ec46c803b0262141c3c8846d18122972370c1311572022437d8a46807732b401d89410caa31d201dc811126a05ec46c8cad137a09d449886e3007629340968129101e022c0278205057a1954478893d05de1ffc2a9855702a624ac494846b0ca2309449c8683086e29dc4e180e700b21b8447147ff82f623646568a4d025a203c0278655127a09d409482bd11e208144de86e702ca032c1a387e312ca195c494846b0ca2309449c87ff115a24aa526c469195926f613a837504ea04b4094880f009e0af44788651134b08ec49c4811995a1d4c64147ff92c22d0c37d836e8dc31b843738187189a069c0d7816707ae246c3d1856110220d1c07480d50ffe0e2c1c783f907f60a443c247ff8dc61ff43ff89c10fa218cc21e8af690231b8c37086e70fba1f8c3fc87d112ca0e2c15f863307f20fec251801900c1203e13a8ab901121be4164c6c719410af65ff8303057a002a01dc3b311c60e6c1d8839d007623c448d8ad1189900ee1d8839d007623c448d80f701d60b24005403b87360ec41ce88f10076246a233c25700ca00da023c04702c9014602881f702c911162228467101e20424afc95f12861c0c489495f82f6250c46c86ff0e0224ec40dc9310a0f09d409883748963153449a446984ea0dd2227c3b30762112e3938c3f0e4a239c64888f480772a6c01d417b949a250c2348cad0f5e05ec19c8bef149a250c1bf89210e5221cc2348cad0e1600340a086e50dc224d42258939089e24ac070853f096225042c48a731296212462186890cf61a2c3d9830f085623c421281cf16fe0f7c1e388e3041a246c4f681930116018c0b68af4896305ec227892b01c2112c49c8935149a250c1bf89210e521b943738b9115220f8c47888e304762baa227c17b06fe248419c846917de29344a18cad126a112c40d844f177a32ac187842b127211b44a088730e161b9c39d8739177232542f286bd03da026c05384950c4a238c06c858f096208c4127834711e21a2c3b844b188a2012418784e9051600dc36b84bd0a0e1bf41b589a4889f05ec19c8bef149a250c1bf89211036112c49c8469127632b43738b9115220f8c39d873911e2238c2f2823b01b20d1c3f18965089d112e0bd893506722fbc526894306fe24842348cad0282112c25889410e9a26b2258c8730e16095c5c883e30e7604342f285e714662ac4391842b0b7a12c41068069009200da225c469149a250c225894112be26b632c893c92bf1d3449a444b995a2bfc225481b92be26f44a0470b966e1efc0054469949a250c0a0846917b224d2234c17b06722fbc526894306fe2484328893904ea0dbc4e2893d166e1bec1ba863f06f61b8c54685150cae04dc38589291562206c2a184c508d21cec5cf8bbb0a462ffc56f88f1006200d4341850f103e10dc495417b82f629344a189ad19612f663d789310e12244c13a873b06ea0dbc2f18bd8935b05ec52689430f5e26b265ac30511e132ce5d9849499631ebc6564caf8f5e)))) (q (q (ReplayFast.packedGroup 6 0x2364523893b122604c41938bca83130884482843f12761d246414011864227ac1c5828f05220a4c0b5816902da004421081df03a606244d887c50ebe1a34134823d057e1f443f74011864227ac148828f100e202c4b5882b04d21f0c3e4875b0102039402e823d088200443b6443f8e8a25046428749127a335c1f388f107a2246c1f488e30736336446c82b71386244c19086590cba24e44948611086e0abc3f5882b11420994131843f0ffa27043eb863112fa137c270823d0d1a264221fc2af10120adc4f5838b02d605a452f842103be074c21f823d0ebd297e30882ed055a1e344be879b10da32e418549c38e9224f41938cd519a6196449889390a66118c30884370e6625744378a5f0e151cce43d884d0c861ccc5bc443f8c2227ac1c5828f05220a4c0b5816d03121e243ad89b1087e1a344e14a738d1218b2110c40307fa246c48288d912260884639422d845a18923f4c8f116622a1a2bcc37d0fd2210203fc3e900fe29ca063c0c70af109a6190871504d22282583c0e70766258a55ec43d0d022eaa541c8d91986241206bc3d707aa236a010c0d7004120be1dc882e9497005c55e4a0b8e0a282a33cc679150514c62988a4a931f104c4c74b058e0a2f9a315c0170c55008621d802095d7005c575482f877620ba579c70516a92b2e0468ccc957b14c45b747d98e0a1f6255dc70518152a8619a8c2295071c5c5f1483d802e20f244bc017112d29261f58c7688cf012423349a78e12269a520c3a1189d28ae00b8c1693eb1c145c04979875225e20bac33302e927a61f58cb685370f5414d49d78e0a30f2226c55508990c1e3828306931f061c55d4847879a211a4c5c3d3183123961bc8b4c9077005c41d48058a9a201246fc3dd13e112d61ec8c52805f12d401748cf809e0a2a1a8c137011108861978bb7160608841a8484183b6036c0a3482f88260e8c4178cbb19a2237a3fbc6eb16091fd62998963131e27a23e3c54103b6036c42089e88e6319ac312472f863222ba385c53313d11bd62d78a408dc716cc52446678b661e9a22fc1d7162d03c647280f1160d09a61c4821b04d10ade15b8929083f19741b44381942e117a1b4c74912790ade097837f120a0df44898c730e3a32143a4893d19b2196466b893907361b8c1f483d111c6246c0ed8a8d01b610dc2a0878111e224ec3088021056e2c42010c05d047a00fc0108af2856f10dc12f83690c220e0441f8849108a21e43d9896513ea25f431886b90d1a0adc0cb818f0b0a05ac4ac4381886e097c1b4850109fa164c2c286f309c20abc3b4887b10661ae44fa43698c2208d43c78c1c867b00941454175826605d4064426790e61c2a097c749127a19543a4893d067604bc49d826712261d144a0894711b2330c1e8891b06420f9c4788cbf190a1d2449e8cd90832107c238846d0cb224e46728ce31262201450782af0fd60cf41b48951069613c455e812b0bb20604064436986aa339c145433d84be0da40898161009609fc4eb42af886e18443fd886f055e0e22097c93b04ce244c3a28941128e236466183d112360c841f388f1197e32143a4893d19b2106420f80ed15360d3c32c89390cba24a42368ce519c6233c097893083072ec424a81518b5e1c8a097ca2b1762060c09782fd04d60a2c0a8852b0b8e1cd416bc7230d622b2a097c98b05ae04bc2f081cc85af262c507808909aa01f430642678e9224f432a8749127a19744948ccf1276184464287490e8a2504133890511b211c421b82d708da0cfc19e863110da259442583811262153466f438189ba30f439886f48677197449442d79276184464287490e8a2504133890511b211c423682d719be24c4231833b0a6627a43978a83107d0b5e30888d9190a14bc2a6893108c627a441f8277909621e461e87330c85099e1ad893d11b20ce466b83d112360e043fb87f50f8e099c13b8aa084cf335449884dd064e253c4788c5b11c624f466c835b1276334c29989ad1272184421b826706aa08c457a86310b2616144e08759052619f435c866684cf1844299846301962a6c4f48b81042e20fc133887905ae190a13bca9b04ee2c42673c04b13352eae5d584fe919f10dc30888cf1192200c43789eb055f25f4157863099cb13742998be699c714bc2a6893109ba2f9a670c04f02c90cee29984370675337e0988a5d06ea27cc278800b04e2262c56b433b98420cfc19d889e99bb188460f800a97b309545ec4cdb8b2610f427c4cd98e2a246c1e88cd78e4e1c942cf8bb099ab0c9c522494f87ce286c4a74cd3943e24a2668c24d07c930f626e853318b9088654d822107212d56299846315562d543254b07960e23925ecc32917b122c645888e2966323c466888e291570e6c1dc83bb187a22ac1a88031169627c45984cd1866a22c2667c65912712c165828a7085472d2c1514ccd801e01823c0c3270f0131de3938b5918990d5e4a88356976b169c63b4885910a139c18542c58a5e2ed214dc69905360b1265bc5bb14810c7e18f8cb687cb03e41f24ccb93c231225f3c4630c221ef45f3887b11ad186e19680ed06a911d630d847496e313ac5b84cc98ed21ed2663cbd30a1930f61cd8c3d1155331610c826896a703a42208b53131e140265bc0d5196d2d4e0748b52998727c4660ca9b06b20d4c1968950997f0fa465ec0f900fe) (q (ReplayFast.packedGroup 6 0x244c49a893d064e1ebc5d98caf0e761ce426e85350bc61b0435e849506e202240a08113038e2bbc5af88e303de16c4332c06d034d107e33786248733094c59740bb8e761ce45d985e301750a862ad8a0f158108961738ac081771b0435e81ef011212542d8806d017507260088943083a105c20c874f0ea20ca415081c9079a0892151c577136908964718935127a107c657816709ba14d41cc8b5f022604744898377159a08920e4c32907260e4439d87390aee0724170867102fe0024151441f91c624d406d8595195e064c5018b2c8543061c33282a90fd10a7619483cf072605dc1c88c2b030e24d420f829d054212540f780890b621c02332c329079e0e4439c89f11549166e1be8912887f1ebc486441f86520da41c883fd954a1ce21b4c3cf11c50b4606580e111ba2a8447442b78c2a18c2159c323052227aa157c31b16ba25d206bc0d7185e1cac34f88bb1856236a14dc36306ca09941318a6e84ef0fa43994011883e0042134c26d0015062606c8962825f1bdc310854c802332146398011130502be66b893c802332140578c73002216ac0c440af98e600440578749127a32142a2843e80230e6c0978011120a0dfc4948c73082624ac59187490a82038449e826912360ff438a831b0f6e1f743f287e312a61fe44bb896510160e2c1c4827711e20fac47181db02d22a14210804105a20bca13bc91b0bda241449589290e3a0aa414983ed030e333c0708541047610dc49685010dde137c319868d0b3509a66398011120a24ac3a4893d073624a409783d511e2333c070854106fe08ec21b83490fca1f8c4bb896514a500460088c84841730a4093828f0f320e24191875a802300444c18c7280231d2449e86590e9224f40978c7307d202bc0a0872d082600442d584e90a8a2c342858491099a12cc105808506221b3436f4011825e24a46398bb707a2246c1f388f107d2238c0ed893904d21d2449e8715073602bc4958541086e036c00882e905da09dc2be8501107e21243fc87b312d20c8c459401181b610dc2a081db0e2a1084403880910161fe44ae87a109fa21040a686f3007e0e2c157838902d20044148866484ef24e4495843707a2246c38a83e911c60f9c4788bb707361c8c33a8bb10d2613bc2ec857b02ce09dc489832107161ff4400884313821dd427e818f0dde0acc3194277864e1bf4588827504da1892134cc73015e1454097837d12261db44958c0d0b5615145ad854c83131d24509893c815f09dc6428c73025e24a44988939015e24140c4891b04d224ac38a83fd0e9224f414d869f12ad0a6e49489311272241448d831b073a0dfc478823b141a1f743fc838905260a44110823b141a1f8c4b2861111aa2bac608868d167509a626e8c050f6d062649c80af120a24c46398189125616ac3938c73025e0dfc494853b07360f541eb88f111c608ec0ed80d906921f943f1877312ca051c08e8913065e1d2449e89570cea2ec427586fd0c1e18ba0c4c12f06fe24a4639874909ba24f4496826910921f9c51e8231047623c4182869f07aa1bd414d8188815f32146398929025e24c429d899112360ff438a82b70b560da466b880507360fa447888e303b6265c489837d064204744b687a505d20bb43f687f10ffa1dcc4f5838b0296051c1488169015e2d3a4cbc32701ea0d543e3c28106dd03d608480f516b6002a399c327133d0ade6398939125204bc498853b0e5a291c4958749056e24f466b83e911c6036c3e3870b022604744ae8913064e2f2c49d861108c61cca4c8cc7307a2260e66b83688e8b041c3a281a902f22542472c11d112d20161f38a188f8b036453483488f8714b44cb857a8e8b0ca43a2476d8e9224f415b86ff04411d2e1e9832f159e30ac24a4745879e260a371c6170c85190606c889681e703cc2864557805e144a2a6cc81134103ce64080f3001511f62b184e30a3111ee2ce8c9e88ef03bc61d412f84ee107c46c812f0e5a104c3a58c730aa61d2449e843f8b562d0c4ab84eb1761100e35a864285af00d4005412f825e09de3a489ac847b1d8c568412f8e9224f409782218caa24ea0c4cc970e5504be49c8749127a1d144a08221122619743968189120a236400b892b025e1d2449e863f0c2209dc209874b04d224a42368437047a332c498823b100a23c4507869f05ae1f744b180e70dc6238a16bc92b0e9224f434f8189120a005c39684130e9609a4201812f12d621e4462883b11ca044c29585c705ae190c39a86eb0e2a10fc48d80e718aa238a21fc963087e1f944bb847709f90b5e16b852a887f1a7c00b89630fca20944bb843f0c821cd4375871509fe246c2be83d50e5510fe321847b0d62327213bc4130e9609a449585570a9a24a411e893084d30e741d883b3123623c4471869f18a908f621b8ccb0fea08ec07388f111c61a7c37142218e9224f449c865d047a236431f81891256241439684130e9624a4236843719be24c4610853308c6088411f8237103a20fc4e58b25153108f646c8611031224ac482872d08261d2c29785570a9a24a4498843708c6088440e883f10da11f44fc8b25182218c40218237153108862318611002e09da023c0ff008d077e5b88bb112ad062619c81890e5a104c46c892b02021d2c2a98745128216ac66341d380aa012c5e741898e5a062437f8703120a) (ReplayFast.packedGroup 6 0x246c1908578834b177c0cf8b1d0306167c4c4846d0f85066e4a0891300da066c29a8cae83371ebc49884dd023a2d7a03fc68b199d01b6036859b06fe066c4a0890511c60c9c03f419b8a0e01b42cd837f09ea050448288e3179231d44718327156e07bc1128b5b033622c40d283550d9a13541888690844b177c20d8bf68337160c2f18089113219742ad406d91c615a4502806c82e30f5c338406d81ae01b447a80e10ad2112c0cd857d14d620243cf8863044a292449e881702e22532112c57d127a24d440b8c4d192a079c0d081a5163a053421085c700720b9c2fa84bf0155066e2b488f500da1c9c3d383eb1236066c0b8c7b70fba112c3f2897701c21dcc4a9880b0ff20c6c06b88f1126a24c40f3881914b215fc26e84210126045c08d885702e1066e2b488f500da1e9c48d87b70fca254c40587730e461c9c06b893d126a2ec464a81e714b2204427785e50842044c35f86d90af614b42368199033608922b4c8e311ea03840368c370cce0fac47f891b0f6e0c6c3ee87e512a61fe44bb880b0bda1c7406b88f105de10840eb81e50f5e24c426e8535165a215c3fb838907160a4c1478569136123fe03688ff12791fde38b87190fed240611d8a5a8b771c8c2dd869317d923fe2d9872311ef16ec3498cb28f8713bc2f287c291eb2414471806d11bb0fa45e448b3916616d449a406d928201b428342af8e260aba036cc7511c62b345d9806d0b62125245ac9050e5e244a457c931120a269c489488b83761752348c2870155106e0f789710b42106a2c1cb0b0ab6181a279cbc911c5112e29f893488371cdc35e84950b622c3a20cc9310f5e105e283894087f30c6c5474385876e2d2c47a42b983b6036c0c941c987360e7c1d0844a81af035c0088942837b16bc353872281af107420b80d682df0dc429a84dd01c20c5c547857d116a1c8a06bc41906fe035c3a480e10a6a005c26e81bd0b060ce40e484131226106c39d87390b8e2bb408981170322246c1fc87b706361f743f287e3150a05bc54789770fa225942be8857057224f43a9893517661c9c39186750cd228cc49c8385092a1a9c1f64385830e0fac56588f104760afa15cc31b002e1b3c4e28a13127624e4308830b0e2e1c641c289591362123411b808d11160ae4348862e81af133c20e80d6899f14fc17cc8051261035e4988417100a160c20c80e106fe0ce420984f30ea6244c49e82f90f3e1f6c5358a3d115e1edc2be858b062e246c06b8a1313490be664a873b0bca1ce435e8495099e179c3d78141028e0534089803906e20cbc59b88e90b7601a41f6820f05f113ce402841901c20dfc00b83ff08021cbc3ee87e510f21dcc4bb81470afe0d843a9873b0e7224f42f285e70d621af435f86c1092a24ec0448497011626c430b864485f30be40554419883213ca37ac05b1309107e40289350e761ce42f1813b15de030c1aa86fd04aa107a2b9c39b11c624d41db8c8a815f02bc49a44f38ae6160c27989048b771a742dd87228aeb15d437e46718e721c9c56988e885c319c417086c889e713cc28a83270a6a137439d87390b8e237447181db01b6267408986f515d9225644a86d491d330fc55a872491bb0fa451487250cd23132279c73b0e72244c1fb891b06522f1c2bb83d1072230fc33884948453002411486fd0aea13ca459c3e9102f1c9c39285a7176120163d789348ae724c42b9890507ee1ebc50287af08260504489893d192a1cec39c85e50d7a040e1938371026a040a2c1c1c912810b1e03382c68ae715cc2c188ff0f5e1d4c48047ed8bca2ed22c1c91b0ae60ca43f683d10b051fb63f686cf039224da3f6c1c90f5e0ca449983d1187e1c9439383910cda325a2c8c58b032515ce0e48573127e240c48c83d10652160e1c88739187e1c9c3388c8e8ae707242c1893311fe245c1e883290e4e30fc392857314c1160e48d81c9088b2414208c7390d7a1cec2f28941092a0f4461f41c98022250c0e4850685a3003c4c241c985a210740e480e106fe005c39d85c7195e137429a8aed02261fb416881c9076a32bc1bf873b0b8e005c070841d0a6a13745768117022606f42f1801108221c4c3db831b055e1f743f28a85151e05bc42589770b06164430a8b7909fa29d4239844488230d6c48d841106ee022c23280888fdb0fe43d5c191123510561978bca837b06f420a40c78ce219bc44380c70c9d0a860d98c4680db1ce435e86c10e76178c3d78bb309ea050424a88e30d9a07bc266806d054222620e4c1c912090b4616883f712250b46283874f05a110560d981b915d90b4648d82d1082a1fb23a4c0e10e5e14d421fc11d0fbd10563d7843f082a150429a865d124d10fe1ff8912882b1ebc39c86bf121e1cec2e3841d0392104c0a087ab0022105447b843f01c21b3426e8aed0116248a20ac7af0e721afc487873b0b8e072420981410f5624143a48cae85a3072420981410f5610541dd83b9076a240c46e88f70f5e1b340ff873b11fe1ce45d985c709ba14d408e87090d7a125457685b105a11fb60e4841302821eac48189110f5e038439d892f12c6171c3b6c7dd1096205a3a4c0e109ba0474576470185f21b7a081cad5092a24f41338951141e133c034804906aa02ac081820e8deb2e6465646cd8e761ce42f18b44839300444a181c912360fdc3a8874f0832))) (q (ReplayFast.packedGroup 6 0x12bc265808b00c21834162892883ff003c49585b9142624f450280d792ae2ecc51940bb816a250414e89390ea2250406b8413126a02ec49a88f11282035c482823b0d16003c495832f18ea106439c86cd044a1ac435f81ff1682132c49d852f12520dc446a846302262dd443640bb87de02ec63a40d7801e24ac1938107156e0d545e9895104aa05d4007892b01ae16b428340d781121434288875118ea24d4507841b0aa200bc14385fc816b02d438e8187001e104c0a0892b11e231b415a82b907360ec41cf89051236041c194820b06ae02f406b821285730ad449a89130572241416882e9059624e2174c23b18910b4648282b5126a003c49581870e3a31b448987dd12d61d4c49e8c870b76246c53f89308597061c007871d18da284c2da42b9801e061c38e8c6d14510ad6007892b030e1c7463689131352321c51487af0736246c482893107ee31043f5896b0fb61fec403832107ee003c495895702ee28ac62480dd019e08cc11d875f1272284c519893d09d6176c2bd82ef02ce10841c3828f08bd02d651380b483cf1a2c0b7c23b11a902d60b788f1126a250420e8c7503ce246c489800f125616b40e789c9125205dc1dc829d12721a2c38983210caa24ec383861106ca1fac3fd886f11721ef41c4838b0c5a1c7c05a856505260a44469429d9282196463a41e7801e24ac2d681cf1226250410581e71209082e1e7874482df23c40b78913128231d4007893502ee082c48d420f938a24ea105c71306420fdc1dc86550cb224ec49c87070c221a2c1b287eb12d61fec4378807071218bc155842082df003c489894111e224ac0b7890518ea079e18c86550cb224ec49c868b047626040e4c96711a906b639d87390b8e1ac45ed419b887e258a0bbc92b022604744988c0d0a8a279a0b7c1070539035e0bc80d6812708fc5cb400f8022024c007841302de2424492839b089d05be0088093001e05bc48f83a3039225120b7c093002205bc4738385001d05be46e809300220ca400788ab1289049e3c088ea817f1cec39c82a30d9202fc20a411b8f02236a06bc1ad013606a2058c8a711761a4c47740938126035c0584103866a2d441c8839300160a5c0bb8bbb1859035e007839d12360ec447883b311c603841cd80d7186e27a449a844b0206079c3f6893102361d2c489411b823a20f2081c335092a262c005824f059502c6049800f073602c44718573076e23c44f785b481632414049800f073630dc45940939282024c05840498092093c01b40b1801e0ed44824093801e25041dd83b907461fa448d400f8022003c4a140639262050408981c715de2bb40e781db0cca238a00ccbb90111003e007859b06fe24141938b99001e006449a859b06fe241420980630b6a0c9c049869b176221cc39d87310ae9024e0a0872300db1b3c1938ab715a60dc439d873903961af404481030bd1018e20b8019801e166c1bf8905064e2e6400785ed0b360dfc0a08905064e21cc20f8370801f024c49a8753127a27140368093126a162c06d81db01ae006449882b5127a24ec00c893100c6003c0368093082e061c39d8931127a13d42b785e90b7a072c248899d02de2412031c06d0126105c49a858b0896036c0ed8723142619d434f893911e22cb417482ed109221143bc87b312ca21040a6819712fa046c1684019927a003c1ad806d0126105c49a858b0896036c0ed80d70a2a3254045819b0842201c404880b0ff21eb44ae8a6b0f4216440cb8a710a0224144208167036a02c42518019024e1e643c1806304162f1c48d419b8126105c49e80af0e760b9c0368093127a003c64a89350b16104c0c38141041e112c06d81db09ea17942de8491095a12e40558039029a1e7c53581031209003e04989350b6a271449d873b00da061c0498417033602bc27a85e50bce16f425684b9001d031e50786de801f244c38384170e3a24d42c5844b01b6076c06b87390d82022404582b9100e2024405896b0f5a1f6c3d08197116a05340078411018d0ae60458707082e1c7449a858b0826061c0a0820f0896036c0ed80d708420b9c0558039029a1e743cf896b0f5a257453581970a02111400c80c792360c8414d40af8e462bfc5d840938572031c0498ca5015e16bc2cf8182815f1cec06385db015e060e5168494815f01b40578093194a1c9c06b818703b6031c20981bd11e20bbc210880b0f42060c42040c7818e0ae629a84ce818f1ebc49884dd195a01b40578093194a036c0ed818709ea1ce439d85c715da044c15c80c70cd2246c391899d0afa0fe448242b98e722ecc47486cf08261b2424a8465037a26741bb83ec8307044c13a8bcb06ee0c9c1f64093927a024c5d9806d0f5e24c406d81db01ae2ec40c186cd0e461af426a857d0dbe0b9c15ac42112162022049c93d138a24f40498225959a32ca049c93b0f5e32b403681db1282165406d8931165a21243d981970a6a1de40a6800f01ae20342108093057213745af8117107e125c112891b0e2605b44a58a75056a0c2c1918760844b1ebc03689411262137429a8b5f0226064405741a5832e129c38f40af80da02bc65287af0337036c06b8913115e24c429a811d0e1215e442083210f3e246c4ae83d117862cb20a8c69d02a102be2f6806d01ae0504489893d033602bc0d288af12620f4429a811d0e12) (q (ReplayFast.packedGroup 6 0xaa435441ef875607ba222c0d90782258a21fca710e3d107e37686f312950b8631f82e0817702ec49d441d8c7e2bc2097c12f1275106e66e893a88332e6449d441796e624ea20ac95f1275104631f8cac880328b449d43ff984a24ea1fec46912750fee650893a84f309e449d427384e624ea137c26f12750fe6363893a87df1b0c49d43d38c4224ea13ac27512750f3e328893a876b195c49d439d8ca624ea1c2c63f0d9109ee31f827a86ef193449d43738d7e24ea111c63f04450d5e31f862486a7187c49d43458c7e11ba19ac63f0cbd0cb631f846c864731f427c42fd877a26e2176c3a719610b4611d810685970f2c21342b980aa04c415c89ff12b50b26282850902c90b1e1f08b5882af256c0ab89fe858b024c41642b98a9e2aba15ac30f08562ee44ad42a18796109214ec1f908550a3627485490a190a1e00b888484ef0cb44ed4253823207440a34107820e22b2125c10906b108b6198826d119e2ae2112c1dd0f89020602a8549026227cc4e98160802704740708319002e20fc424896b10961f9c3bc8c4106ce2aac1a28149028e0a8416a80130122261404084630f923312109c01706361c54185420b89e204ac29441ef8e2a0e2c4f5816902d6228a0cccbcf0a1e00140cc41df89ca138c59d88d314e506e6183896f11a904961b38363037204920edcbcd0e71075e0a780b9169107265f7811d0c81071e5f8896702e101860308942837f1bec26d8a9506e506f6389830a835b036429c41a78b9a05a428f884f037d06865b48b84833f27841a3419d8b8e2de20ccc029017d060e152822e82ef1acc3714171863608ec1d2834082a3018446c4135891e124c355410b891e124c356410794021c2a081c26d177903d619387be818b0bf4232828a817f306c0b040bb84e60b22017c107017e00bc5e98510805f0c9c0838355005e092c31b82d709da1bf2017c107064e0d5405f802f08922f4c31d402f820e0c9c1aa803506a60f3c05f802f08b6123c06280ba817f02fc0838bd2817f03d40ce85b70b4a16b419381070206042c0048175092a271c5b981350dfa02fc337873e82170c9c24a86fd0c460e6400541038b6e16941938889092903d60838b0281af070c09d40c5820e0c9c5818ab706aa06640d081eb03de2f4c12982450a1a144400589c7026a120c2ae40bf8bd2124c63540bb864e069c3d18370816b00fc21a848080ff0ff4443406d86661efa035c25108e9018e3ef896280c3018403680630f022414035893d001e24ac03f8a04815f093c163407f837a255c34c8cb280d7003c49589ab07aa246c64988e301b2076c34f83050e46255c2be8961126a2afc58e84bf0b8e197449485430bea2fe45404063928231d4007806100da250403f890500d6076c06c80b5030e1d4449a8bb3060a250403f84130e721b3403186bd0d820fc424a86a112e5018e19787390e76171c35e893100fe24141da8017001e24ac32e847b0d9a178c11289290a760dc408980630de60442035c06100da003c495814111c602ec28380af0e7601ac2f1810515de27ca035c7390d821cec36685ad03de2ecc2f1806b034e1e8c0c280c506e102ee00780b4815f0cbc1e9874b0d42040a03fc00f12560c9c12680f506a901b6007892b00c2244c05d8c9311c601b449e89ab07360f9c1ea8905123603641fb88e51262003c49589ab07ce0504085406d801e24ac34f81d70e45018606b806100fe238c007892b082601b448280d9015e24d42da81e507da1cec39c89c50d7a25843918a13176213ac2bb864f045a221a057c90511c623c41db84130b56255c393867507da2ecc39c8bb1146619a449e893905de08ec1a487e30fa2259415d8bf1051a24ec44386c7017d01b6007892b082605041938b5b149a2f4c1aa825504a601b449e8a050b56255c2a6851110fe02ba036c32716b629341aa825304aa2f4c37e815100da1c8c32a873082a316ac0a881df0a2202be2a8845a80ff2504057806111e2003c49580d7082605040b8890518ea238c06c83b70caa24ec03f8659127208ec0e4834882e31ccc5ad83f303221ce40e38bc0815f05c4007892b028202bc49e81770217042c502417781ae003c4958171015e24f45028327156e177c4ab8a8d15e21cda0b8c9410e9e2504007893d016b141c28a892b016a05c40cf846c81af02ec03088f111c606b450282ef03b60edc007892b122605040bb89570b5619d4393820b07a22414085831901b224c406b893905d208ec3f287e31516225c3b987d107fe10040c181468417244c48d87af148224c20ffc36115c506b60d6893c83cb2e4c35741ad801e24ac48986590caa197449c893b1252184405781ad126102be05781d7959a258205dc9410e9e02ea0c1c2bf0a76017437a40bb92820a7449c87510176244a0b8c5df13122c7423d40bb801e24d449e86550cba24ec494846d016a18440d640b5993224aa030c0b511e202ec007892b04ee24140ff893900c224d42dc8753127a1c8c36b873880c308ec1d8800f125616e40c3872d12ae05c433a891b141a1f943f189530ee61f444b28837101623dc49e82ef11aa0afc15d893b05260a3c10581cf03ae07943b5888f0d760184494855109962cfc0c140618c6a1b5424c843b00c1082e007892b030e10841fd87390e762ecc51686c70bc612540f78089092e) (ReplayFast.packedGroup 6 0x3c409889f3004e0e0c1d288e102ea23b2078c39b026227cc093838307420e8c1cf80f1173e05d448340f181e232f408d40f191e603c4629412782620ae40fe8191024e17b448e41fd826227cc63288f9120e07f40bac17516c6002a15cc131055233540c88906856b0a2c36d873882eb0ccc51f84f104e205d214ec0fd073109fe17a8b3c84870c4410284d5048509e626a8334848700b4434421f86361cba0fbc2070d8501f603e85fc821f10cc346881e81d720fc298402781d6009c43987fe804f03ac013892900aa172c0968ab1053903ae2b480eb12a224140138929057224c402a823111c6043c48d81f71256039c0ab87e512ee14c410f41f78ad203ac4a889050636091c49c8027125209e427a81f701961ccc121865d11e21cbc49e41f7804e24a42aa840f09de11ec2268b37156d043e0758027125215a40fb800b021e00c42aa8bf509dd043e2b480eb03ee002c12788f111c6091c49c8951120a009c49482b91262015413c892b021e172c13f84690a62250c42282b512ca2fc449e45cb93fe256c0ae4469804e24a415c8931125613742b480eb12a2241413c8411022609fc63f85cb0a622dac28d427f80aa087e10389cf0e8907de1978569043e0dba075c02712520ae449880550ad208c40fb8ba50252241449589ff12b61d2c0ae80cb01d6238c29888490fce1eac0abc31b08d1009e2b48027026227fc13f895b02ba00c41334027804e1e0c0ab8798829f118c5558bdf15c9009e013874504061e0c0a7847b025215a4118827912622ae44398b3705ae095c28787a11271009e2b48027009e2cdc55c47a1984224aa3ccc12d09311e0e2b489ff12b60dd413e842a84ff15a413f83748eb326dc494474b80aa273c0b14749954e24f23a2c42b173a2ac2277c95b09de28740af47318ade17a22b4c7310ad11cce23b892a8e630a0c5d3472f874a2f72083c939120a24a4498892b11e2238c0738106882b1d044a04279946e09e437c83fd025a04c404480bb08291bd62a9892a882b1054110842b040e1b8e4ef893c8ad315a421540a38a26028c60746d9840a07cc04441bf879e09b423181be8d9b0aa41f646c989a617f2363c5530b562632361c9cf15651afe272811f0a351aee17d895a805706a401581aa8d3b006c34e440f80aa15540b241e9840e10aa0a4c14703d2052216ac7590ef502461b082d501b2258c3f2877304a605240318091081d1abe1ee85fe8d5b0f74125c9a313e22544125800a8d3b1a3433e8bd686db18b407280d30c290d26195835483ef03b4094836c82eb04a407581f702ea022200fc463116e22f4425882110862aac50a84fb0226206a00ec01f003a0d2234dc5ab0e4504ce09983748d33167c2d784948d2307d42ef86048d1f0c9c4de46718c0212b430246678b3e157c2b843298b5e1c8a05ec329084a109c05e8ab085371fe414d466582d605b44ac45ff884a109c0fa8ab08a97177439d42f783ea0bdc212445d8a9617fa153c1f5041202220f3c96703cd01be03784bd08ba00d400382a68cbf1c4c4bd419b8782066a32bc3c7084918260b580cd032517c640a882c851b0a344c680be8687005c18d83430fba25ac58985f10f4a18244c9840503d302440f444fb89ba14cc27d4655988a24aa329c4cd0bf919460088920847b0f7457341b5836a08f2327c4d3091519361ee8955084a109c18782fb146a190620e873c8c7f07d4044463b8b5217f231bc5bb163918962d7872a8c4316ac393461f939e081c2fe429b875607ba0eac7070535004e1bd801283930ce40e441a783aa069a0cdc37b0335018e1bd8062855f005c157437986f22c1a306c70518b906b61bd81ac8c171a0c480460986f61d22201c6ff08050ba61d882e88c0f0dec39745ed8e3a20ba2acc5ed0ab1157e2f6855e841b17b410642118bda08422e0c5ed0b8116f62f685bc8abb17b42ae44d78bda135a2f5c5ed0bd517a62f685e88b7f17b42df46058c1624d2301c6091269180630389348bff181449a45fd8c1a24d2104c209126907ce0f9893483eb07d449a45d98bb224d22d0c5a11269167e2cf89348b3b167449a45fb8c0624d2103c207126917e62ff89348a8b151449a454b8a9624d226ac4d5126917de300893489a7134c49a44d189a224d22f1c5fb126917862fc89348bbf178449a45dd8bc624d22edc5dd126917362ed89348b77177c49a44cd899a24d22d4c5a9126916c62d889348b5f16bc49a45ad8b5a24d20fdc1fb126916ce2d989348b6f17dc49a45538aa624d22d5c5ab1269080610089348aa3154449a45a58796133a2c1c3bd12fd15e600880608aeb0b143474573861210922b4c95b04e2290c4ff453986020f64212444b878e112a283c129032114161998c56883f01640c742df8c221a2c1d687130b2a10fc59a8be912961c7c20f887b0882230c16f8291046a087221fc8b912ba0f0c2ca843e837b0c840de44ef84063382051c0a302c9133e187842486db0c9c4ff895b06da0572265c61d001512e60b68192894f07c417f41c187960a8451d842705f60702251c2d70b8907be15981ee89332ac42154481809e2ae223dc6fb04062ae2040c081065a2e8a237c3bd16c111b650e80f688d30e9c1a3446586be192a22fc1010519116e231870515562f7c4be444f909621e458f444b884e10940f882f68893))))) (q (q (q (ReplayFast.packedGroup 6 0x9d41e7828b1272029404e8073091e011c27a8457053a00dc48280cb05a1011e01389211256011c04fc7530aa501ce025806904ea0a2c04e8027124200444a180810a2a0004019846b07fe001c24a807312561ccc5e84073800a020c01389210022250c0348275180206140408515000200cc23583ff092a23c41e7893900960a2c05284f501de0a74482823b020e16c4039406981de0814034892b0aa6011a034c0271242027c1938905040a021400080331252012c00388f10022250c04080f700d2059406587ff01d6238a07bc327010200cc4948533065e246c0138921120a1be423185150822012c36788f10022250c07b815d11c60fb40658c6f01e2087c5b689390b8e190431e40698a66081423185150822012c0a0811302a62aac4268851107225744378823106a05dc034409f840a000401989290102118c28a8411009623c401389210022250c0a080ff02ca05742978553022624ac555884d10a220e44ae886f104620d40bb8c1f120a01a626e84630a2a10440068bf1127201a44718467085e13e459284791396130c3be87b10eb6159c18e8619106101a626e80e709f613f42ca842f128200dc23a809f00d2040c24a40ff8102001c01389210022250c06587ff0e66238c075815306e103c62be85950e4e2502075c53309ba08142318515082203c40898aab109a257460184fb127215f42ca89410c021c8c2e68a328067012c47880810a2a0ed41a280ef139e01c455c82050c9e00cc0b2407193761bec193832f089a241448d892b043e032c07386c3009307ec471400180e20124075800b0096093c13f80010db2197449e80ef804e328a000c04b004e24840778939053a19642da800081df24a4127804b00e2009c49080111286020407f847701de0e64197819106de0004089825f04ea048e45287d881ff012413f81eb11c6020449584dd0a6610dc07f828b04be09d418389f510f6039c4ae890509f21e042ca894081ff01240138921060a01dc504893c81df189c025804900e2009c4908011128611dc1cc800101de0c142da40ef8732012c127827f03d60a2c13a833501de2dfc04440ef814e019c01b8b9508a20fc434f8abf16ce1252075c33302520dc2024c071004e2484040851500920ccc09485071572246c0278303101e05740b188e3019603b407787330742241400085590a62078c2c588490f66065c02c8487155901c6198848102450126005804b049e09fc07581a311c61ffc038846d02ca120c02440eb8016012c013892101fe0af412f827501d62a6c1cc40eb9252020423185150822009c49080ff08d6012c4828001167206d4495855902c6059408987ff089e03ac47141b58102118c28a84110096011c23b815d02260b54227881c81ff012c127827f0102145455c8089064e04b45ce800102ba03fc2ac41a38096093c13f800d004e2484040851502820d6c1da841103462ae40448327065e04b45ce865b120a000448d898f0a5e273449c853101ce078c26e883f1092212c3f387b302ae164411b816702d606d457d81cc83470ed402580271242196c32e85b50345048e004833104da0af455c41038b9a167c3014001800208140f9808904fe093c13881030a0a002a000c0010022048c4a1854b0ad9048e094812d0112040c63c827e817709d4040851515721be41ba80bb1439000648282b9000209d428282bc8003273c49485531256020c08180810002068c49c800b025214140ae825f019627d2000c9cf125202042318553125614bc04181030606022c154801702820d6c313865904a224f4145825f05ea044c0ae8191101e032c48d88e306262db427d81bb107e212443c87e70c92192c0ab86190d6e1e343b7879b0f82048c0008240862715f42ca8a1112810bd618182510516097c32c893d0102118c26e852f0106040c5558af3089e215442886b3103a20fc41a86490de2186416a815d0322203c065891b11c613f427d88570872161453a8665016d0b56297808302060c0c09481530016019c02480ab085e0c4a15cc08302060c0c0458905002e02040a080f102ca044c09480cb0572196412883cf0516097c32d84771256002c3ff8929127a1374579800d00ce238c23185330d6602ac22784bf103a20fc23f84fb10ae010c2c282d4857303c4094808302060ae413a8bff00150ae607881290106040c00581a38606068a13ccc2113ea08c45d441a380ce09e4055407d840a013c055816500fa068c2fe427989a609e20fec55301fe05820bac7b1171504c60408515009603fc22a825702620a2c04e808915720b7442987310e7d04c622a8257006d049e0b681691361046e1c386ed071903c6027820502c502064988131148a1bec04084b1166e149c56b85df040a15b2040c93118ca246c66a813107fa02040fe8175002218441ba827104be291437d831700da03c44f98905001624ac4a18017001a03dc47180e703c6162c15c812714ba1b84230808b0cba24f410f8649110621ec3f387b312ba21bc1a38abd02350ae62c580e7002e184412f83170a5e153c3ac832d086e295c5fd819f107e212442288430b8e08dc43c87b312ca21943228591032e17d4331849d0cc907f60ba89390cb216d20bac0271241049e0988a4507fa1bec1968a5c823708dc3b040f18736330c078802711f6046c63289148237) (q (ReplayFast.packedGroup 6 0x184187893d15620c044788471000223641938ad5126214ec588826d04fa011c11e892b128201ec3428a6313a22cbc1cd891b11621c4c5f0406180022364016c921001e001c4958905005a011e136827d005f2934597402d9242000446c80071622241200dc00111b2006c490800700c1006e00d86cf04ea000401783b512520f3c01689390d52011c03e80a909d20294367807d04ea105c59b8071010200d42e240718e4201c4055cb91128502a613a80a90cd219ac1fd40a98d5202964b086ab09660dbc040cb3710a600c419e407d84ea2ac417d836f06ea1be40e5813707f61cec365402d8002006c1e78939008e0204016802f11e20f3c49c8c89123609d446c8905063608ec20c887306ea1bec59b80a5128201f420a89430152144408283f5172102a656f84710d9e303c53c828b15621d340e581c30c0502963918071013f258404ec4011285020600083cf1272011c00d802f11e2322448d827511b208c4588841910e6241418b86fb06662cdc16b80310a2201c44a1807d128210044b0407d8afa0e94341877117aa0364471874d0b5901c620a872d0d9e1b8c2d54069920a0e9418d83470e8e0364032ca2f0bfd011e000801b005e23c4644891b008e0186016890480a31f943f1897712ca2eb2023c92b063608ec1d2865514ce182a017c419060209d41ba8333152225043a6842b01ae20143a08942805b0c9c20c401b844224f2003c01106fe0182000c007127a0884003893d06760004003801b127a00b40408515068a196449c841111e2009c490891b073e11c459c8463008e097c138826d060e21ec440886f10722a7402889050d1e283c044802f009e24ac2ac827914162b94056869c805f0c9c01389210022250c3478477005e0e645e98b2f001604a44e381810dfa124c1114051860e220441c887b10de220c3f384630c2208ec18d816f18220d1c346867d015a20cc3b482910439011e0008007003624f40408659127223c401389210022250c282836f064e0cc459b8905009608ec15a82d700620dd428a834516721044089812d029e24ac42987310e7500ce518810a803724f432c865d1252006c1b78027124200444a18b3700960ad412183750e7204b45a2401b84be24e40408515082223c4231830710f622044ae886f107200cc55c831109aa01f429785531256137450584370e162b944eb868d0cfa13e4056801b046a158c4ac403384be0204183887b10de0c9c59b836b120a012c0fe823b15ca24aa016c93d004e24840088081065e0644283836f00a22ae4089825f04da09d402583110cba24a4019802d199d00ce4a1893d09aa081439d807f01560194151402d8022048c4a14007800e00b419787c6805b001c118800111e2009c49082ef0022250c040835b12360e7c02386fb064e0ccc1988b37120a091c006801712721a0c01680bb17e2087c436887710961f5415d828f05221d4c03889290372118c57e80d101aa02b4471892b0a5e16b4079402d81de0ccc12389390d062cdc018802d0096009c4908327120a1be417780810a2a0814361815d02ca24a4089836b0aa600cc49583fb050a182c3588869138212fc44a40478002009c49080070d9e2ae40278069001204a44078047127209540524047801204a4002862704ba2a6c023815c80d3009c4908ab9009e0004478891b000e02044a88247120a24e4439800b006201a40ae8165022600cc20c4069804e248455c80478ea60812019c017073e0bbc0198929139a137402340338a5e1a0c22d87530de9001e0008027124200444a180810a2a001c59b8ab700a200cc13a83b50a0a11ac034800a8067009c4908051166e2ae402786cf013e24e4019800b013a04a440780a587da31d44a087530e4e1c942cf8a328067027c49c8051006613d459b826d045a2b7432d8a65092219b422c8b14813f020428a8345082223c4013892100a2246c1cf803309ba13d459b8ab9009e0bbc313807b008e241404e89f3045a02a41aa815309161d3c1c08940813b186c0054051966e141c134836e808f1a0c11d8bf110ee1f5415f887512ee21b4308808b0636087c18580cb01d2039c38c8af711c610f42528c6300a100ce01389210022250c59b8ab9009e2adc47880810a2a24ac019828b0a0a300410a80a50016246c0348047139a103c4dd8949019601ce10f8904808f009c490801112862adc60080810a2a2ae4027821500d20a2c05286cf12520cd430e8add008e29942a98491111219b40b285030c7901a61e983ff0305011e04085151572013c10a8b3918020a2c1e7861d15ba10442318a65111219b40df863d10a210bc4118c14806724ac0138921166e2ae4027826d00161ccc094809f02c1001e3678001004e24840088943000e012c0198047157202ec37d806912561ccc04e8375066a04b40bd81310aa501a60198929004e2484008894301760204231851508222ae437c804b0d9e1374299806900f601cc217845301d60a2c31c831505ba0b6c39f86730b8e125454984c50b9903ae55c809d84e20dac0448b7f02b901ee367833480e7012c0348037004e2484008894315721be425d807b08da09c414582dd0e7101a601389210022250c55c8327010200cc4948533065e02ec23185150822001c06587ff11c60fb407888a516d9011e0408001006624a402588f100d2) (ReplayFast.packedGroup 6 0x15c00dc025001209b4138825f008e00b400d800111b200c407a89510c9a2504017892b004614fc1938539084a2efc47883c511c6246c06d8cab05be333a018c73b0b8e011c012832706e2044c016800904e2008c00d825f126200c449e865912721f6419d4031808e009400d864d128200b4004827100f500960048271008e00b400d800111b200c4495802500a601b403780230e76020c13885e909260e1439c406f801209c4044802d008e01bc0e2842a80df1cec012406d84e213a4036808906a2179c29685270a8e0cb2036c425127a01b41f089410e761d342dd406d810609b413888f100da099c49e89050e7610ac2f281ed02fe238c03f80d912360fd410f89390e72095c22a8a33070a19bc31e40538cba2414018892b099e09c421581ed00de2dfc04486591272184446c88e301b2008c00b826d04be014c133806d0e76179415187390d621af4322849511061f9c03e88f100fe08ec045c157123501f61e387e10d4202ba029c9290aba1cec49885c70e621f640898c7106e10096000801b005a011c004803111b2009432c8943120a097c49c807d0736014c4a083e307c20f2c47188f11236036411d871502ae1f743c7833b01b208ec0ab87e312ca1f943ba87dd0ff20c6c308816f0042022c33e84a10cca0e3c1588b8d031d014e029894280fb24ac0f2894112861d0c2ff4025805a011c012800880df1bec27684e901ae0dc2018c06f00622504138893d00f710ac3a682a680df00c446c890501c213d4136827104be01ec21581ed021a0a0432e89290cb224e44fa893100da099c2158b7f0112028404d80a7054e07b42df84cf0cba00dc32c8457091e1244259817f00de01fc1fa407b928600c44a0805384e21d0c0114035814a23c2018c90511b200c407081c112362a44478831b0cba196449489390c2210dc045403189ea09c40128739004627dc20e83850922124c2de8722804b09c43718023815218fc215400986de2c440048905000219544958047005a006c46c86f9062e1bec199832f06622cdc48d84a3006a24a42a0807d06ea00c402982470cb218f449e802305520094519807b1722277c2ff407b87c610ac0e180d7041a05f42ec857a804b24f403d8940804700b4023833306622cdc251801b16222414004892b0002195418b832f123600d446c89290a8201f401880530df2091c31e86750516008c01280390c4e0dd4089800d002e23c435289410e260ea405689790e3e252c46088b70dde1374270877310f224c43ab814506a208640e7864508461ac416082e4815b16242ca88e304020f7c0d74053925224e419a8611086e022c47888c71282014c2c485950bfe02961ef88e281170e94040c23b033d01f6197891b166e0c5c0568bff15be24e447882310c2210dc1d2819e806315f446c892b0caa00d4494854106660cc459b84a3065e246c18b86f906ea044c01889410e260ea40298247051618f401c86750e3e230c3bc8b8d0289014e1d48713125224e419a8611153e10dc367862b166a067c26f84e10cf61a242ba403186ea195401a832d12522cdc199832f12361bec18b892b0856070c06b80310abe199c29285eb0e5227dc10680ad15be24e41188611086e067a01acb37065e246c32d804d0cba24e4145893d049e087c47840318bfe17ec2f183e10a4a23c4196865b0cba24e410f893c80132c44023802d00360004004894106ea00c41b7833306622cdc01a81370946020421585b9041a16aa01ac33300fa0dd2018c375120a020c01a805305160dbc37d833306622cdc09d82d700622d5a01ac9410106022c1ba84f511b224a405d89390c2230041b7891b062e1bec1998b3702762ffc56f8031006a23c41188c9101020e94291857d08562584636873b039e198406c8943068e067c05287e50866102c2068775097226c205dc36f015b0ccc59b824715bd02a6104842a814b036418d861104760d1c010829b0fb900a623186b50e6a23344658839106a00a428c40099622011c016801b00020022014c6ef0805002600488f106ea0dbc37d8b37049e0a2c0128029009a020428780a50aba148c3a189d4814b17ec215407d81ae10aa004c00912720aa46008659127a01ee38e874d00f5002648283bf09ea005c46c86110d160024600891b06361c4c03e886d10ee27043fc830b0fce22f4619871f01b203740678565050e1ed43d48c61052206da03ec16f1209002631382a90a2a002202bc743128500261ba842b01ae02e406180050012097414580a114f2122402b407b8856109410083f480d314d43458be080c31abc4a04047800223644908007120a0c9c1b7800111b224840038905064e003c495826d149a0d5400088d91242003c4958007120a00444a1801b04aa254427683270dfa076c111402d8002236401682830002006c023892900c22ac418088f1061e24f446c813306ea072c39d894300f6241403489ba80f7254411e406986722fc411d887703821f9c034891a80c301844a18ab112820c3c49e807b0e9a1772030c941061e3232023c01b00020184187830115620c344788047120a0a0c0998375022604dc0e581c306de2364498853b127a11c437c807b0e76250c35a8747157621b45f88939048e01f460784d90d4618f203ec6030c0a16ac2ad407b927a25043a089d480e3176c30140478036))) (q (ReplayFast.packedGroup 6 0x1b7a040c6d9040a18442668017196a1b7c3588643110220e40d580810ca6180c495852f033906ae2d485b112560de447141858476079c51c416f8ca205461078942828b1944063cacd128501e632880718596250a028c6511286054449040478bb206ea015c30f03d10096367871d004a15842cf8a13030a104c12689390056014406188d10ea900ae063894300562364023892b004a167c0c289bf120a0b5c126807912360e9458487dd142624e4268839d0c22084c26e814512610146012859f030a26fc01588d9120a0b5c0238655049a284c49c892b00e224a447184370a82014423741458bb21172086c0db01b223f2038c0250b3e288c0c2402b830a081c01583e300e1022e49c893117d624a2015c02b096200942cf8185021a26fc023824d1426238c49c8905126224a4495823b01ce1c2c42480790fce022a038c185004a167c395842d05fe1b740384079830a0f2c036402b804a167c5098185049a26fc0238207021a051430085db05fe123c2fe84d50aee00ac4718939120a24c4494892b0476039c3858849085a1f9c1e5808a80570f8c0d5802b00f1011e0c280250b3e284c0b7810d0aa6011a0b7c185004a18841e58a2511c61a6c33a859f137e093450988d91272241448d80d90476055c3f1896502de08820c2c0c70ca2250a06fc291115100960638943004a1942040c5530309009601280df0102238a09bc2070859037e2d983e3185d0206012869312aa241434d892b01ce037c0048913061e088432e83191252150446c82070b4a246c21683a701de1964040893881bf009406f891b0d2631a206fc0250d26255448283a706361a6c49580e704da196449c823b057a0cea012cbb1092a16bc3128bf3142609341cd83cb07ba238c49c891b120a08ec18d8025040e043432989290a5e154c49580e7057900962d78a13127218941ee89050796246c18d824d04762fcc471839b092e031c4a188d901b20d1c3ee87e50fc61fe44bb896505aa1a6c495813701be009405d41378b5e0934509893904760c6c1a387e312ca0b543ee8497018e250c2a081371252084c308839c85af00245f740258812009448942d58c2619f4317412787122ebc147812685a30a4c05d42a987360f8c1548962859b167c24a40c7859a0ca40638495059a167c39142cd97620b2e2e6873a818f1af439b86930d7a1c8c34985dd0bc2031a163c16502ba148c5c140198032250a162cb1b12850b0e30184af0481007e382801e8583032c07c8a4f11c50af621b8347033e1f94377897718050ae624687ca8173013c05c8c12856b278c077842c81f703ec47141458b3e0512155c3b10569046e17582f105562cac3c4816902350ad61de80a18142238a158c5ad11c50aa606c88e2854b14dc63342018402238a151c47d0b32126c24f42a18e2e217213fc9e304fd0a7e0fe81530e490a763b686068537102448d41a18342181a14cc0e106f60d0a034c3c300d10a5e1e284ce817b10dc29e80bc850f1d7c59540bd81ce02f20cdc0d90335037e22080df14a50a0e45c886f0c2219fc4d983210e260ebc3de871f09b62df2127c283049d0a1625984b70a15048e09188f080670aa40194135855204d2141c2f711e10a0638088f084ff195c478427d960223c203bc07711e109e62b988f084eb14e4478426d858e23c2035c06b11e100ee01d88f084d30f944784267929e23c2130c9ef11e1097625a88f084b30b0c478425795b223c2128ca9111e1093e59988f0849b231c4784249954623c2033c06711e1090e16088f084830aa4355423d853223c2116c3eb11e101d6154807480f30aa403c422385520a9210ec6a711e1086616688f0842b0aa41f9420d85520fd2102c6a111e107f634f88f083f71a9447841ef87aa23c20f6c3cd11e107ae12788f083bf092447841db84b223c20e6c24d11e1070e1ec88f08383211c47841bf84aa29ea0ddc4b10c0106e6594871e819b1be420d40bd8e261654280884910861f9c45e80bd02ad02de192816b019a139405b88550a3906de06c837b112d06d63028601095a136205ec0bd0c52279205ec843117a20fc11b823f002e1c4c18d89e5061619ec34480bc8347188c135829f045d064614b88f080fb01f4150418f889623c205cc163017205920c2c6d90ca5043e260810e83072f9428c415387ce23c20a2c5d90c0104de37784f709c2137c162819e8103184421b8080826716ec39e4131943623c2096c40504c220ea094c47f171e11e2091c30915890436268861e82171c34345871e820f0ef46134105835a036461c41038c2e19e207fc321081227aa07bc3cb0c4103d625f860281e70c2447840f1878e23c2077c3e111e103ae06c846e81d317c42234097808211fc04b814a81af212c271830b0ad6183206ac5451329030e33e868d0f6102f627084df12b102ee1d58715175e0acc33240b389be161427c40af8db217f2056c7e710de2b6a050c0a11255029e5f788d8814b150c46c40a1944a248203fc009122501f635d82ca80f70f1405e406f8dde077a036c427084a07d417f40578a8a2dda029c709109621e42278a9d0c92047c53a40478b4613ac5a140318b562d0a017c0b3023a139a016c05d00b60c840f740238d720a4c3dc880313d50026023800904e200bc0168022805f00940048047005e2504140823c805f) (q (ReplayFast.packedGroup 6 0xdb20f9c1f3084106360458025124224ac00788d9125224f40af8009122624c40ed8a83120a0f4438e836312721a0c0e7818d0c1e184406082cb05721a6416140c180120af4166827d057203041118089009e057454d834f069a089c117418d8a6610dc26e8b65031a29da0f9c533086e1c2426e8807101225ac4ae886f06ca1c2c0598cdb0c5a047c072861483b724e400788d918960ba40bcc7e312ca182c07c892882bf022c490892b12720ac400788d9001209c4000890512260de43ee894701ce077c012893d0e3a24c426e87f5125203e40af843d088205e4102891a82f3005c18c8611061625ac51582a100ee1c6408f826312b1057e1bc87dd002e0c6426e861106161f8c4b287e512ee21e407384fd0c5a13fc33b86810da2161432187650a2e28ac38d40f9939e03e4165836f057207cc34c860081f30af41b782cc811724840ed892b06f60ac40048941124224e41dc8369127a244c00d89050116165419d83231261022e49884dd12721a2c02480f90d8624a4299815f02f20c8c2be8603097e022c13441798e12171c2db817912360c8438982210c22118c0c1425b964e1c7a0afc15f0226096c11043698e9e24821acc055139e2dec3a5417986d20d640d4817912a10dee49c892103b6002400089050037250400d891286eb178c14c82ca815b2154056884c85870b0c391437384b60d7c505417d8b56154c363817c82a725040a9862086e307bc31041eb8b5207aa1b7c9cf04fa0ae436c80890d321b22191c4dd0a660c8a102c1ef04090c8e345843706462fa21a2c34509150dae116862086c724144a082f506670b5c393427185ea08b4393400380060e2209dc02703ea0a9c13889ff06de0ccc4ea819502750d5e13e86d886a7080416d842682fb18040f9817c81c3164c02f843110ae130c42184a88027038400940478b3e081c023401380262cb216ac30f05a906665e9819886a30b440fc84268693171c1804135826a0be21a1c6fd059a09b41ab433d840e0ce62158ab1057a2752134c2690595030e26080c2865725643328719175d0ac60ca89d484f70cac13d41af856215141008557035d0cc62a8810100aa1b1c05f40d5832a0352197c56f13a90c9e0908174864b258c03f431d98f60b2a16ac20105a210b210cc21911b10ade0998940855b246c1d2890481871a342c6805f08661e5201ec4090e2a1f743f287e30ff2259407f8baf05660b54147816b02d205b446986350d1a0ab415b80c3007a0262188c319068e0e9418843178476039c52783bd0eb90c5648283dd15050c4e18783dd08490c462d2891a81871e244d880c316410c262748545032a149a182c53b152d0c0e4b5884b170d0c0635882ca85ff0d4c15c82cb06ee065423542fb84f20b320c3c1870d9908560c382148423061c10842f9830e16f217bc1870b8108360c3820c80eb061c03a417f830e05fa0c0c187030105f60c3817c835306a4471422d845a238a17ac5b311c50bb62d088e283f307e447142df8b72238a16ec3d711c50b6e1e488e285af0fa447142d187b6238a07cc0f911c505e60bc88e2859b1ce44a142cb8e7a250a15ec5dd12850ae61f7894285331b144a142958bca250a140c5e7128509f61fc894284f31b044a1426d8d7a250a134c3731285049e1d5812682370eac08d402d875600b2011c71700450726007829881af1c1406b40298dfe00a208bc35b039104161bd8104816f045c05b42678752197a114c53517c1004e29a8012844f089c114425d86f61112041c58b010501de1908076833b1c5c0ce41b7878206da0a7c705029d096e299845a849f1c2435f424d83be3122124cc59134108f619c82d68433166c490413f8d2e3022060c13f01822ba2107c025127908163938725187e32a4166414f8a66053a0d2c597034907b62e6894283d7167424a41e7800e23620efcaa907620e6c1d988e30e4a32a410e84950b4e1c9a0edc92b001e23620e6c0e301a225620e0c193032e017433241bb8642102445e87fd0736070c1ed810b01fe238c2cb82d08107036c0ee819680ef0fdc1b14067810601dc03381eb043106562dd8942826f0c3c09b40a181b203840504131920a244c5f78962818b1bac37983ab032e0e2402d8291051e29ba02cc76f13621d7c149832515f1000600080c5128224f463a8059124103160a9826704fa266a02cc1c30e9a093a000c0011242070c13c4001818a04c44a081df04d2238c0dd81011256165406586591272000448980110776250c32e8cb5044224a402c891b06421c4c3a882f9086e14cc44f4059865607b411e81c104920e5c33a805902ce25f40ca87b310ed06ee06281df0691031654d80c504ba2482062c0c5153607341aa40c58022250c000899b03b632d4025828b0442031413d41af835e238a0d5c57d0215067633e87ba828b266c12d81448323228444682ec82df27441e287cf04b5051656e800a82670eb448d40878b4e238a036c3c500d90206519869a80f306441538c068037248400d8c7480a30e241c5829502da0ae200dc3391242251c328894300f2014400d8637096216ec24a84cd0c0a1b643608132803719444a180810036244a040c33b02de01e40a28495099a24c402886511286248400b80251282118c0c28205033a220c3f38081010e1b04140419d88c6184432186b1196a) (ReplayFast.packedGroup 6 0x1560138913011e015411d83bd17e20c6443b87e7068e1d3406580e7128224ac4e6840f051a256c1628960811f01340fc8aa7195501360fc8a2f084d001e0038920807321e4183884b0ff21844231810f0642035c1af835d0a3a147c37584e50be60e2440f843b01bd00de02f84c1095100ce3be8859008a175c04a85f4800f003c51380070037236400d807e800f003c3a98007009a24aa003ca1f1252003c019893d0012330c1e881511236001c01c83b703c624e42c5808f0136186c1aa899b059a27540258279058e28d401b409b801e24e4118808b09b603e201bc4f5001e330c0a880071272032407a8559059a275413c826d052a14842918089092a057404d8a1701f2186c1aa8037133103e6122834b068503d6004816502c2084404280f506aa09ec14540f5822608c44a8814f025624c2064cb9b0ab202c614089d4811f162c0658a9b0582085c42488450f662594061897d0cfa0702026c93d01ea1b5c1664033807224e40078007144e1d4c4828033125624f40a8893d047601fc12687e312ca235433a80f48067241403f8319062e1e4449440078162003c49080070ea60132003c921120a001c46c89390072241411d89210162023c03f82e90fc6259406482df01f61c8c33a8bb1006610bc319861104410326490807f05d21f8c4b2823b1256197406440cd8dce1c9a064c92915ca0542047c9210b6a003a01cc00f016224840648039127a07f4110829f00fe24144a380cd03de246c047892b01eb1c8c0638960811f077c38381e30b160de407387dd0fca254c4b58775101601dc2c8819710e209940b4808f05e50336130893c819324843a9800e816325044908751001d022e29e8af480e730fc39281350e4d013616b83330e4a021c5d8893c807308b43928727010e02c2007c939001e00e4012893d009a0e6c1ee8a2f019203bc1e5891b019a0a9c09d809300e62fbc04540739272043403940cd8672003a064c00f007224e446c807d009a28bc48d8207056a0c54064892b0aa616ac30082bd0931032611d8025127a039c0ab821f02f1024e13e82cc809b109c02682cb0bc61c9a045c2b112622414489803101b205c40e388970fba1f943f1808b10961dcc4b289d51252171c0494013926224144898013125503063928c3f0cd20902059cc3f092900e601c8940815f278c05740758412154c05c406981b616542a0843703710136213842503ea20a201cc9d5001e0af45588039027610aa01cc0b30282003c15e8ab103da065449c813d00721094215839b04020a9c10485e30bf217dc03f893117de09d41e2868b123606043898321045224ac13b80f912a201a432e8449009a09ac5268bd30a990136145804d090a01d44cd8249097a068c24a406980fe0504494853b160a136c2a68c8104d6317a01cc0b302820af40ca813d001e2ac40f685c7127201fc498811d0e12030434580c907061c4c19080cd00d2060449580f50aa203f413b842b12a2073c15385e30cba03e449e82830fd61e7c1b3825f051600e42428c9b028503f6482823b02e21f8c4b288d5076903d649c800f0166171c0ca82bd15620304064871312620334034892b03da0e0c0c0807f06421c240a0813d125214ec07a82770856254415385e30bf203e43088b4708c6097c0c1828b09b6056432340f9825e09f413983fa81eb241410680ed9586066a066c939001e171c0ca82bd156202cc06483ad00fe1a2c498820108520b4448281c9047605c449587dd0fc6212c4b280cd127208ec345807f0e120474494853b0a361bbc31740c98d1624c403f8709023a104c48d807b120a0efc14e8319047624ac4bf87dd0fc625ac4b287a506ce0324048853b1252033646a808a8193080416d84288183065449c800f016624c403f8709023a0af455881ed0b8e09d405789050782036414e81170632097449587dd0fca1f8c4b5884b0ee625941b380c11236024c494808b0c22098c0de84e50cba310c46a82670c5a08fc2cb844281271c2408e853b060a093c28d851f008211cc3778b2b012618c2060c0f100f20e441ca833702fd02fe0e1824a81670af40078499040e2362057c201006a10a2045c551059a275413e82b9057a07b41538089092a134c31d4031822604741848930801f01fc490800f11b2006e1be8578801f0d6c007801b0b56154c018810108be0cc40cc40318036003c4908025127a022c49c890504760ba462587e312ca03e4007801b0b56154c158892101161a6c33a8025127211ac01886350dee10bc289847704de0bfc1bb824104fa12bc057408b8d361c741b5815306e232a410e890503ce12540f6817d14f9006e03f801b12420d6c46c82190af1006e00789390aa6002400d890502022f4c286850f03a607ac16483750db1003e158808b124224ac00788d90012244c0af8025127a076c48280b3139e0154002838113aa01544e78009057a0d642fb834501f1001600280fd017d02ce04589211256003c46c80091226009449e815f1262076c541890507a2246c1fb83210e3a0d8c1db82ef12721a0c4948533031a07cc1b980b3109a224c06082cb0d6209f415c86d50db21a6407a40c18012244c49887091256171c15e81ed13f6060408980c1019a03b406440c181820d5c16640c98dee1be406480cc816714cc21b84dd12ba21bc38580b319b6)))) (q (q (ReplayFast.packedGroup 6 0x1b448d8321081206ec01189c10fae23543168235085e10cc03780bb12621fe402b88b7035501a632e8929009e001c022870d12721a2c03383c300d1019e017805505aa0062027c05511b20064017820700ce013c4954067805e19744948019026e0b44022871d052e0adc00389390d16165408588bd138225f411040558ca2001a027c553020205940808bd303a50116017803d841e2502019c3ab01be03fa017c93d000e1d0c0038019128200441898920803324f411089390032001c49e871d00222484060830f006607a200cc9051282001c0088921009e01141e5891b06361c5449c893d04421844495802500320ef403f8009081200f446c80a701b20aa40ee88970fba1f943fc82130eea03fc016838b0526065c0b6858d005e20b201ec00700fe10240088921127a241418d871512720884308802500320ef411d80170cba24a401e83110196038c02a868d0cfa02ec3fe89c10fae18c426d842f0a1e152449884630f162cea02ac0070e2a24e4308802311aa21b44e087f9071602ec0c58433006d013e4a08939127a009448280190442015419d4045927a07944954019800e0044490801904021d2200cc019128200ce3a180068033001c0088921127a28bc043400f852a2752003c007003209d4482804f00e60064003800f127200cc3a68009047a03641e081dd0b1e24f448981310fba1f944a987730eea22f40d681931262059c022891b01e2095c09182fb072627540e28337052a0224005869500cd011606c81dd13da0f042c781930632005c389860904ce05b40d2867b04421ec43b286110efa06f43cb80bd0a7e2a245a9808d0089013e019890511b2020c00380730032003c49c804f001e1d34039404f927a01fc004892b01e6063c48d808b039e080c4ad81f104f20b2c2e382210cba0cb4494804f0cea1b7c26b84ad091e12ac2f484e90a9214a40eb8512809f184438983c1002e163c38f88b7118622f446081bd0f6627044338c110c5a18bc2198231046e013c19f81930ec205ac0b684c70ec61e5c29b85f4809f163c38983c10e3e22dc43c896b0632005c13380cb01a2013c3b1825f0f360c1c092408b81e610aa041c8d90032001c041818f1235020e039800f1272329c05e833a809f022c4f1828b009e10ac4ad815b04f20b9412186df09ae12ac564851280e7250400c800701de1c946548727065e02ca019c0070032009e01a89e30849006601980270032001c1ee82210171013638e804c804f009c019c9410032003c3a681511279009e482807f063202ac1de89390476009c46c80d9068e1f8c4b287e510ce003c00480a7006624ac0828c0d1262077400c8221127a1a0c04e89d512c2171c14a8723092a125c142852f0a8e08940318929007e0454262862f0bea160430a403381d61f9443389770eea1dcc3ee896b077a08ec082831901b207742c5853f062e020c2c88a89063e2d4c129857f00b600cc4c289dd0eb604b40b9404d98da1c9a013c007004e01f448d4027800e013400c8221127a241418d80b1004e244c482831b077a24e43418019000e08ec007807312560ed449484c5012a15244988093146e2754166895b0112171c358842b03620b9c36a8891113a212c3f387d5049e0d1c15d82bf01c60a44147805b0f09025600383b5013e025404989d512b6022421581cb0512058a04fc92b0a2a027a058c04d0032003c297807312560ed44948537013f303404f8b4280e724e400c800f062e0ed4494401980e6003c00c8caa8073040c43e81768033001c058801900f6246a00cc0b11272003c003861100322364039894100fe0c3c06480c7125603141e1858f03ba1a2c389871f11861ecc3048707116e06f445e89c1117e035c32e892900422354061862d046a10bc3b180db01ea1ac4564803909260bda01cc93912820f0c2c7868b0e261c7c45b81dd11861ecc3048611004222f44e088d5046a1d8c38381bd092a158401c40f590f21fe419087070c220674322835d0655031e1e1868b0e2601a419d40c58032236406b80c7016224e4007801911b201cc4a0807f000e0c3c06486110e0e0f0c2c7868b0e261c7c45b81bd12d62c4c062892b03ba230c3d98609117a27043bc88bf0cba24a401088d5018618b411a842f0ec6036c07a86b115920c7207cc3211656075207ac8790ff20c843838611033a1914321832b08e60d840a540db89b6142c288855d019614540c9816d0f2d035e0078543067503161e1858f0d161c4c38f88bd1086230c3d98779116e1fe40ee853f01b601a461a8083029a051c220805b018a10144c240c985a21092039c00701620f7400780c901ae092c03940d7800e0c4c05840c987ba237c45889d9178a2c62058c939003202c4060c90500fe250400480a7030902c600c80070826003c49c80b1015624141de823b002e184449488d900fe002405380a5004202840ee83190b0608940cf80630fba0104239896b10f207fc0ea40ab8156001a05cc0c1059902c6482865d127a01fc18c80ab0012029c17e40ab945e02aa04dc90500fe029c32a8a6c810f1c9439380871761022e21284a7084d015611d858b062e1bcc045401980321b3c02a8334809b01340034019800e24f44c38a37003100e601c8796812b009c10180b8811f02c455840559272197449e800f000e050402a831513f9) (q (ReplayFast.packedGroup 6 0x172416586b100222204400889b0fca190c32586d50dd218641ae8687011200ba008c01903c2016c17884c50eea209404c8197054a005419f806f0d0e0afc3e686d48017006400b84c508c600e403485370016050403980111102226c3e9805f0d0e014c00e84350085007600c8687054a208401b400f803224ac058891b04a2008c494801708c600e429b807f14aa0c6c0a084c5001e0164430886b10ca212c3f387b30faa208454e8a15054a10bc00e805500de0bc402d81e1092e1a1c15f81970462032c02b8a310929002e203800a8087006400b87770ede1dec0218a15103a212c04786b10da60b2c15f85c70466093c3af408f8032118c2328aba80a7006417586b70da9004600c801700e61f942318039011200642318537098a014c40e8a150022204c02140538032212c029826504c60d7c2e8408981c602b2039c01908c600e429b84c5104a20e450a82a5153a0054021806f0ef61dfc3438b2b00161ddc175828f0d6e099416c88910da901a600c84630a6e16042c685ef105a2054008881d00c7212c43c85190a3e1bbc46b4059803202c448d8251004624a400b8463007214dc03f8a550636131400780590fe2200444d87e50032005c01c831b064a0d0407180d104661d7c3ad811b00c607842fa85c70b920b2c0e686b10d0e1b52031c0191656002c5034059803202c448d8251004624a4231853700fe29540a084c5104a2854152801500aa07842fa85c713a9015600c80430efe2cac005876f140e0bac14786b704ca1e4c3f7400f8032118c29b85810b1a20b440a8011104e1f9c510832504660732003c041013e02ac52a8251011a02c4156891b004624a426289051262001c04784f50b16039c29e800f0856015402881cf12b6218443588630e460b3c3fc87e70f66257417c8157032e1644538857f092e08e4119805b02d2016202ac42b13aa073c528400b8242069a003c92b0032008c1968931181a023c2a48ba118a20154105829500e6002c0038051158e1bf43918069051608ac4b0850902aa022414c86e48083008c49489050156104c46c80a5013e094452a80a1077a0774058891b0032241403f83190012029c46c80a300c62a143ee8115008200fc4b580f903aa1d7c1b082330f1d02c61e58c690e4e02be1978050815b08e40ab40ab8e8e0232051c8d9001204c204fc941013b1d3404640938e4a024c393409b91162aaa04ac1ed05da1802019c4090a6613741de80e71962225c3ee87e5023e1fe44bb8b890065024e2cf8050809b0134194406d85ba01b4066407180e20142046c03d1279001e265800681030204003408b82de001a044c13f000d021e0a2800680d701ac0034083837e001a03cc1fb000d00460088128807700ec0034073848e001a037c01101d101b65fe800680d32c54003406797b2001a02bc475000d01560bd800680a328cc003404f8d2e001a026c6a3000d00f632c8006805b095400340238cb6001a00cc3cf000d004631380078046001c016892a800f001c01e8009009e029a003c019000e0044490820713c610aa01ec019000e004449080af007a001c0088921003209fa01ec91b127201342ca804f120a039c4ba82670fba19ec34487f9007a01fa027c0070022248400c8274807b0c6c1d380070e2a0064204819101fe0b4c01e404d9282001c0088921003203bc2ff403d84360142016c007002200640168921006b25040778620805b013c0038651003224f465a81e9127a006401e807f001202fc32e89290442241418c88d917de001c3818019196a1c3449c84f50c220cb402a8931006a00b412e83c101b21f743f287e312d61fe4185877512ca3044026891b186201e40e7839504b2059c20f404d881220ac4508057071500d649c86110632001c3868019073600d4078804d01b2246c3ee87e3055e10244b587f912ca06dc41d838b1822015e08a826302da332202ac0190a76015407680ae80ab0064003839b006a03c414d8116805b13a42a2802c809b0e6c0c48034805b04e40d74023800e1d0c0038011124200643a3893d128203cc077842480430f7446f8cc080330064003874100aa250427a8023125200640038011124224e4341807f00121c0c3568905004208ec15583190b56013401688d9014e03641a080ad0fca1f8c3b989650c6a18bc21786ef00ae24c429d811d060a11cc28e402d8b560044490831909ea0aac36782070aa601f42fe86011236171c01683470196028a016c4090e2a1c0c3ee87e30ff223143e8802d0e6a1b4c15f404d89ea28bc02640558032013c4a080070022248401086af000e0044490800900fe24ac0118929003224e4482823b0c160c6443688770ff21f9c04d820700fa246c156871508120d1c1c580cb01ce059c51782f5035100be332838a804700bc4a080070022248402a86ad00aa002403f89410046001c0088921003224e448283bd0632008407b891b076a26e410f80a7019607da02ac00712820044490805507ba00842ff4055925601fc01180191272241411d83bd0632039c1a387e312ca2fc41da404f8e82001a022c2d109e500be00387410031008e00c80070e82001c0088921128200845178201084e2482010c0190e8e001a00cc93d0442019c49c80450cba24a4308804f0042001c37f83c3003201a449580550e1a1a2c017807f0496) (ReplayFast.packedGroup 5 0x9e04e8025802a001c4a08955015e26fa00ac015000e02ac0304011808a001a007c4dd01ce0c6400b8cb1151e1f742c28593109626bc008400b803214cc26e84630d0a165421f80e112962db4426870f0e220c9c5554007801e001c005833c8027065425886010ce215c42e1401181362de2007c00900322364003800b004624a44828913001e00444958013128209441de802480272364008892b001e001c00585950562004a008c019120a236400780d912260c640538023125202340058017000e0cb420980d5006224c4231853b168e09941318011077a04440e881d90ed61e2442f8027128202c434d891b00a202dc01c85610eb620cc2ea8239007e017421a851f10961d9a013c019077a036400b825d036e1a143ee89530122099c42581030b0e165c0ba851e802300640118929065a0354498853b08c600c400b803504ba1f744258abb0692147a007c019120a244c46c80070016008c4948065001e250448d83a9002224ac012c1a1003b0ac449840118032001c0328941120a002c007891b0752244c18c80a7004624a404688d9002e0cb420984f501aa00c449884630a762d1c13280270d0a00e400880a3112e04443f281b30039004600c8b4704c614ec23187130752005c06e80cf00221d7c3ce881d116e1c7c15188550fe6025c07c401d8ee60522008c019002e25ac42583031626147428f826309c61754630885e8017002400c8007004624a400e8207122624140128011005e1d044a0804d0d6a1b3c00b807d12361c54204800b1256039c014803309b206d42e38735119200dc2fe895d126215f427d4037840e1a4424c4033861a02a2014c01901ce102438a86b50632005c29784b11262118c26e80290072173c01980370fba20fc044815710ae08cc05d89590cca1ff408f8786806f21e4047403389ba039c1de8319151e164c019400b809a081c0118553001616ac03a84d90bf900be12884148023001c008801c804b01944a0874100210076004801911b224140118929000e0cb42098913014e00544a0802504a201940508093127a0f2c48d801908121c5435a83bd0632005c1928117112e1f743f289531262044c08c81150ff223144128103175e0acc39a816d0b8e174c570852b10b6130c29780b50ebd00563a0808c8023081c3a4400f800e0d4a005c0470101001e00c809f01562954482808d0162246c18d8251055a010400b8023125201fc003853708c6002c0838531149620fc2e388790602023a005c0190162246c12880231252005c23180390a6e01fc52a84c5001e01a400581e1002217d4031886080230064178801708c600e418d84c50b8e))) (q (ReplayFast.packedGroup 4 0x2340118929120a244c00f801b00da00fc3ee8879128e077c00b802b004e00e400740038022007c00d804d120a244c18c894703be005c13880790076009401f872312361f743f2857d0d320fdc4b587f912ee198403b8031006601ac2178023005200543758035001a000a009c00b0561003e0078020800b00140094007800e0852021c04900250106003818680030004009403f86f2008201ec9cf002500661c28018807305dc00c40379986004a01ac4e1004100ce13280188063098c00c402f8096004a00ac01508b100ae2998020805313fc010402788c60062012c0e7004324ac00ac01f000e194400d8014803f001c49089410e9e023200dc0071946023200ac0710d35004e00d8011800e2482005c651000f002400c800700460cb400a80110002009c103802106a224a4489808b056e0094383891b06421c4c014893d0d0a004c4988463007200ac49585950a66137438f800b04b622dc00f80e501a610c43fc830b0992049c30c82868057009c00380110202154c041401381aa004a014c011004e00aa012c011000e00844a04011804a00f449e88d90022009c003807b04ea246c09986850e2600a449882291256009c00c800700f600544ea82cd03da0af41708ab1027a06042158277054e17e417180830212021a014c0150561) (q (ReplayFast.packedGroup 2 0xdc006800f000e008c026802d0e461a6402b8015005e00142db89d48023006c009400f800600440468067194900360018011011a00dc16b8ca480030004001c0090016007c04686cf0036024c0268003001a010402182f50e46014402781ed012a180c01e84d9010a0064165400d8016006c00e80110016) (ReplayFast.packedGroup 0 0x480030002002c00d800d006e003c00380710002000c00d800b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h84 h92 h95 h116 h122 h123 h124 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R u1 Z5 1),(R u1 Z5 1)⟩,Z800,Z1559,Z2470⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3791,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u116 (R u84 Z1000 84) 116),(R Z1844 u52 52),Z2765⟩,⟨⟨Z482,Z4027,Z482,Z482⟩,(R u84 Z1219 84),(R Z2143 u58 58),(R u57 Z3011 57)⟩,⟨(R Z649 u69 69),(R (R Z1418 u20 20) u60 60),Z2333,Z3372⟩⟩,⟨⟨⟨Z61,Z3654,Z61,Z61⟩,(R u65 Z843 65),Z1627,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z365 71),Z3835,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1067,(R u37 Z1911 37),Z2795⟩,⟨⟨Z512,(R (R Z4076 u60 60) u124 124),Z512,Z512⟩,(R u57 Z1248 57),Z2197,Z3204⟩,⟨Z694,Z1503,Z2359,Z3434⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,(R Z887 u20 20),Z1732,Z2613⟩,⟨⟨(R u65 Z427 65),Z3878,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1111,Z2022,Z2841⟩,⟨⟨Z546,(R (R Z4165 u60 60) u124 124),Z546,Z546⟩,(R Z1310 u58 58),Z2238,(R u64 Z3266 64)⟩,⟨(R u71 Z733 71),Z1519,Z2379,Z3491⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3758,(R Z269 u5 5),(R Z269 u5 5)⟩,Z928,Z1765,Z2700⟩,⟨⟨Z456,Z3965,Z456,Z456⟩,(R u71 Z1171 71),(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨(R Z596 u92 92),Z1358,Z2276,Z3322⟩,⟨Z773,Z1541,Z2415,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,Z804,Z1566,(R Z2485 u128 128)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3809,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u116 (R u84 Z1015 84) 116),(R u116 Z1864 116),Z2770⟩,⟨⟨Z486,Z4033,Z486,Z486⟩,Z1223,Z2161,(R u57 Z3015 57)⟩,⟨Z654,Z1469,Z2341,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z853 65),(R (R Z1656 u95 95) u128 128),Z2548⟩,⟨⟨(R u71 Z370 71),Z3841,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1076,Z1931,Z2801⟩,⟨⟨Z522,(R (R Z4111 u60 60) u124 124),Z522,Z522⟩,(R u121 Z1268 121),(R Z2220 u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨Z701,Z1507,Z2366,Z3445⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3715,(R u84 Z179 84),(R u84 Z179 84)⟩,Z895,Z1749,(R Z2618 u52 52)⟩,⟨⟨Z436,Z3882,Z436,Z436⟩,Z1126,Z2030,(R Z2855 u103 103)⟩,⟨Z570,(R Z1314 u58 58),Z2253,(R u64 Z3273 64)⟩,⟨(R u71 Z746 71),Z1529,Z2383,Z3505⟩⟩,⟨⟨⟨Z286,Z3763,Z286,Z286⟩,(R (R Z940 u3 3) u20 20),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2729 101)⟩,⟨⟨Z460,Z3999,Z460,Z460⟩,Z1184,(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨Z602,Z1367,(R u37 Z2285 37),Z3327⟩,⟨Z782,Z1545,(R Z2430 u103 103),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,Z808,Z1579,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z339 7),Z3826,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1028,(R u101 Z1892 101),Z2777⟩,⟨⟨Z492,Z4046,Z492,Z492⟩,(R u84 Z1227 84),(R Z2168 u122 122),(R u57 Z3111 57)⟩,⟨Z674,(R (R Z1495 u95 95) u125 125),Z2346,Z3390⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R u65 Z69 65),(R u65 Z69 65)⟩,Z864,Z1723,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1086,(R u101 Z1936 101),Z2806⟩,⟨⟨Z529,(R (R Z4144 u60 60) u124 124),Z529,Z529⟩,(R u121 Z1276 121),Z2224,(R u64 Z3214 64)⟩,⟨Z705,Z1511,Z2370,Z3456⟩⟩,⟨⟨⟨Z185,Z3721,Z185,Z185⟩,(R u84 Z903 84),Z1756,(R u116 (R u84 Z2677 84) 116)⟩,⟨⟨Z446,Z3888,Z446,Z446⟩,(R u7 Z1132 7),Z2054,(R u64 Z2861 64)⟩,⟨Z574,(R (R Z1336 u92 92) u122 122),Z2260,(R u64 Z3280 64)⟩,⟨Z759,Z1533,Z2395,Z3531⟩⟩,⟨⟨⟨Z290,Z3778,Z290,Z290⟩,(R u84 Z948 84),Z1818,(R u101 Z2742 101)⟩,⟨⟨Z472,(R (R Z4014 u60 60) u124 124),Z472,Z472⟩,Z1198,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R Z621 u5 5),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u101 Z2307 101),Z3333⟩,⟨Z790,Z1549,Z2439,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z814 1),(R u64 Z1613 64),(R u57 Z2503 57)⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,Z1054,(R u37 Z1906 37),Z2788⟩,⟨⟨Z499,Z4061,Z499,Z499⟩,(R u57 Z1239 57),Z2191,(R u57 Z3124 57)⟩,⟨Z681,(R (R Z1499 u95 95) u125 125),Z2351,Z3424⟩⟩,⟨⟨⟨Z141,Z3701,Z141,Z141⟩,Z881,Z1727,(R u116 Z2579 116)⟩,⟨⟨(R u65 Z415 65),Z3874,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1097,(R u101 Z1940 101),Z2817⟩,⟨⟨(R Z540 u67 67),(R (R Z4155 u60 60) u124 124),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1288,Z2230,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨(R u7 Z722 7),Z1515,Z2374,Z3477⟩⟩,⟨⟨⟨Z247,Z3752,Z247,Z247⟩,Z907,(R Z1760 u97 97),(R u116 (R u84 Z2686 84) 116)⟩,⟨⟨Z452,(R (R Z3957 u60 60) u124 124),Z452,Z452⟩,Z1151,(R Z2060 u103 103),Z2888⟩,⟨Z583,(R (R Z1340 u92 92) u122 122),(R Z2270 u124 124),Z3318⟩,⟨Z769,Z1537,Z2409,Z3540⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,Z961,(R Z1839 u52 52),Z2757⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,Z1212,(R Z2138 u58 58),(R u121 Z2943 121)⟩,⟨Z631,Z1395,(R u101 Z2320 101),Z3339⟩,⟨Z796,Z1555,Z2463,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3596,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z801,Z1560,Z2474⟩,⟨⟨(R u71 Z320 71),Z3792,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u116 (R u84 Z1003 84) 116),(R u116 Z1858 116),Z2766⟩,⟨⟨Z483,Z4030,Z483,Z483⟩,(R u84 Z1220 84),Z2152,(R u57 Z3012 57)⟩,⟨(R Z650 u69 69),Z1447,Z2335,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z847 65),(R (R Z1653 u92 92) u95 95),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z367 71),Z3837,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1072 u69 69),(R u37 Z1912 37),Z2796⟩,⟨⟨(R Z514 u3 3),Z4077,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 Z1253 57),Z2203,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z696,Z1504,Z2361,Z3437⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3710,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z891 84),(R Z1734 u33 33),(R Z2615 u52 52)⟩,⟨⟨(R u65 Z428 65),Z3879,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1123,Z2023,Z2843⟩,⟨⟨Z567,(R (R Z4166 u60 60) u124 124),Z567,Z567⟩,(R Z1311 u58 58),Z2241,(R u64 Z3267 64)⟩,⟨(R u71 Z736 71),Z1520,Z2380,Z3500⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3759,(R Z270 u5 5),(R Z270 u5 5)⟩,Z932,Z1773,(R u37 Z2703 37)⟩,⟨⟨Z457,(R (R Z3977 u60 60) u124 124),Z457,Z457⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨(R Z597 u92 92),Z1363,(R u37 Z2278 37),Z3323⟩,⟨Z774,Z1542,Z2418,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3616,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z805,Z1568,(R Z2486 u128 128)⟩,⟨⟨Z334,Z3816,Z334,Z334⟩,(R (R u84 Z1017 84) u92 92),Z1866,Z2771⟩,⟨⟨Z487,Z4035,Z487,Z487⟩,Z1224,(R Z2164 u122 122),(R Z3024 u60 60)⟩,⟨Z659,Z1470,Z2342,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z854 65),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2560⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,Z1077,(R u101 Z1932 101),Z2802⟩,⟨⟨Z523,(R (R Z4137 u60 60) u124 124),Z523,Z523⟩,(R u121 Z1270 121),(R Z2221 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨Z702,Z1508,Z2367,Z3446⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3716,(R u84 Z181 84),(R u84 Z181 84)⟩,Z899,Z1752,(R Z2619 u52 52)⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,Z1127,Z2048,(R Z2856 u103 103)⟩,⟨Z571,Z1319,Z2254,(R u64 Z3274 64)⟩,⟨(R u71 Z749 71),Z1530,Z2388,Z3524⟩⟩,⟨⟨⟨Z287,Z3764,Z287,Z287⟩,(R u84 Z944 84),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2732 101)⟩,⟨⟨Z467,Z4001,Z467,Z467⟩,Z1186,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨Z605,Z1381,(R u37 Z2290 37),Z3328⟩,⟨Z785,Z1546,(R Z2432 u103 103),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,Z809,Z1606,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z340 7),Z3827,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1032,(R u101 Z1901 101),Z2781⟩,⟨⟨Z493,(R (R Z4047 u60 60) u124 124),Z493,Z493⟩,Z1228,(R Z2169 u122 122),(R u57 Z3112 57)⟩,⟨Z675,(R (R Z1496 u95 95) u125 125),Z2347,Z3397⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,Z869,Z1724,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z402 1),Z3868,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1088,(R u101 Z1937 101),Z2807⟩,⟨⟨Z531,Z4145,Z531,Z531⟩,(R u121 Z1277 121),Z2225,(R u64 Z3219 64)⟩,⟨(R u7 Z713 7),Z1512,Z2371,Z3458⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3722,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z904 84),Z1757,(R u116 Z2679 116)⟩,⟨⟨Z447,Z3942,Z447,Z447⟩,(R u7 Z1141 7),Z2055,(R u64 Z2868 64)⟩,⟨Z576,(R (R Z1337 u92 92) u122 122),Z2262,(R u64 Z3284 64)⟩,⟨Z761,Z1534,(R Z2404 u39 39),Z3533⟩⟩,⟨⟨⟨Z291,Z3780,Z291,Z291⟩,(R u84 Z950 84),Z1822,(R Z2748 u125 125)⟩,⟨⟨Z473,Z4015,Z473,Z473⟩,(R Z1205 u20 20),(R Z2112 u97 97),(R u57 Z2928 57)⟩,⟨(R Z625 u5 5),(R (R Z1391 u92 92) u123 123),(R u101 Z2311 101),Z3335⟩,⟨Z791,Z1550,(R u64 Z2443 64),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3647,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),(R u64 Z1615 64),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z362 71),Z3831,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1058,(R u37 Z1907 37),Z2790⟩,⟨⟨Z500,(R (R Z4062 u60 60) u124 124),Z500,Z500⟩,(R u57 Z1242 57),Z2193,Z3129⟩,⟨Z686,Z1500,Z2353,Z3427⟩⟩,⟨⟨⟨Z152,Z3703,Z152,Z152⟩,Z882,Z1728,(R u116 Z2583 116)⟩,⟨⟨(R u65 Z418 65),Z3875,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1098,(R u101 Z1941 101),(R Z2832 u39 39)⟩,⟨⟨(R Z541 u67 67),(R (R Z4159 u60 60) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1290,Z2232,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨(R u7 Z723 7),Z1516,Z2375,Z3479⟩⟩,⟨⟨⟨Z261,Z3753,Z261,Z261⟩,Z910,(R Z1761 u97 97),(R u116 (R u84 Z2689 84) 116)⟩,⟨⟨Z453,Z3961,Z453,Z453⟩,(R u71 Z1158 71),Z2064,(R u116 Z2892 116)⟩,⟨Z590,Z1341,(R Z2273 u124 124),Z3319⟩,⟨Z770,Z1538,Z2411,Z3545⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3786,(R Z297 u69 69),(R Z297 u69 69)⟩,(R Z969 u67 67),(R Z1841 u52 52),Z2758⟩,⟨⟨Z479,Z4019,Z479,Z479⟩,(R u84 Z1213 84),(R Z2140 u58 58),(R u121 Z2944 121)⟩,⟨Z635,Z1397,(R Z2325 u125 125),Z3351⟩,⟨Z797,Z1556,Z2465,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,Z1564,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z321 71),Z3801,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u116 (R u84 Z1009 84) 116),(R u116 Z1860 116),Z2768⟩,⟨⟨Z484,(R (R Z4031 u60 60) u124 124),Z484,Z484⟩,(R u84 Z1221 84),Z2154,(R u57 Z3013 57)⟩,⟨(R Z651 u69 69),Z1462,Z2336,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z849 65),(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2537 u97 97)⟩,⟨⟨(R u71 Z368 71),Z3839,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1073 u69 69),(R u37 Z1914 37),Z2797⟩,⟨⟨(R Z515 u3 3),Z4078,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1254 57),(R Z2217 u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z698,Z1505,Z2362,Z3439⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3712,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z892 84),(R Z1735 u33 33),(R Z2616 u52 52)⟩,⟨⟨(R u65 Z430 65),Z3880,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1124,Z2028,Z2847⟩,⟨⟨Z568,Z4167,Z568,Z568⟩,(R Z1312 u58 58),Z2250,(R u64 Z3268 64)⟩,⟨(R u71 Z740 71),Z1527,Z2381,Z3501⟩⟩,⟨⟨⟨Z284,Z3760,Z284,Z284⟩,Z935,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2712 37)⟩,⟨⟨Z458,Z3978,Z458,Z458⟩,(R Z1177 u95 95),(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨(R Z598 u92 92),Z1364,(R u37 Z2281 37),Z3324⟩,⟨Z775,Z1543,Z2420,Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,Z806,Z1569,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1023,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2772⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,(R u84 Z1225 84),(R Z2166 u122 122),(R u57 Z3106 57)⟩,⟨Z665,Z1471,Z2344,Z3386⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z856 65),(R (R Z1658 u92 92) u128 128),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z389 1),Z3855,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1080,(R u101 Z1933 101),Z2804⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3211⟩,⟨Z703,Z1509,Z2368,Z3452⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3718,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z901 84),Z1753,(R Z2646 u123 123)⟩,⟨⟨Z441,Z3885,Z441,Z441⟩,Z1128,Z2051,(R Z2858 u103 103)⟩,⟨Z572,Z1320,Z2256,(R u64 Z3278 64)⟩,⟨(R Z754 u95 95),Z1531,Z2389,Z3528⟩⟩,⟨⟨⟨Z288,Z3775,Z288,Z288⟩,(R u84 Z945 84),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2736 101)⟩,⟨⟨Z469,Z4002,Z469,Z469⟩,Z1196,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨Z609,(R (R Z1388 u92 92) u95 95),(R u37 Z2294 37),Z3329⟩,⟨Z787,Z1547,Z2435,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,Z810,Z1609,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z341 7),Z3828,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1046 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2783⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,Z1232,Z2170,(R u57 Z3118 57)⟩,⟨Z677,(R (R Z1497 u95 95) u125 125),Z2348,Z3405⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R u65 Z71 65),(R u65 Z71 65)⟩,Z871,Z1725,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z405 1),Z3870,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1092,(R u101 Z1938 101),Z2811⟩,⟨⟨Z535,(R (R Z4150 u60 60) u124 124),Z535,Z535⟩,(R u121 Z1279 121),Z2227,Z3237⟩,⟨(R u7 Z716 7),Z1513,Z2372,Z3463⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3724,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z905 84),Z1758,(R u116 (R u84 Z2680 84) 116)⟩,⟨⟨Z450,Z3943,Z450,Z450⟩,(R u7 Z1146 7),Z2057,(R Z2882 u52 52)⟩,⟨Z577,(R (R Z1338 u92 92) u122 122),Z2264,(R u64 (R Z3290 u60 60) 64)⟩,⟨Z762,Z1535,(R Z2406 u39 39),Z3534⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3782,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u84 Z952 84),Z1825,Z2753⟩,⟨⟨Z476,Z4016,Z476,Z476⟩,(R u84 Z1209 84),Z2117,(R (R u57 Z2929 57) u58 58)⟩,⟨Z626,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u101 Z2313 101),Z3337⟩,⟨Z794,Z1551,Z2457,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3652,(R u1 Z44 1),(R u1 Z44 1)⟩,Z833,(R u64 Z1616 64),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z363 71),Z3832,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1060,(R u37 Z1909 37),Z2793⟩,⟨⟨Z503,Z4063,Z503,Z503⟩,(R u57 Z1244 57),Z2194,Z3158⟩,⟨Z688,Z1501,Z2356,Z3432⟩⟩,⟨⟨⟨Z154,Z3706,Z154,Z154⟩,Z883,Z1729,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z421 65),Z3876,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1099,Z1957,Z2834⟩,⟨⟨(R Z544 u67 67),(R (R Z4162 u60 60) u124 124),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1291,Z2234,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨(R u7 Z725 7),Z1517,Z2377,Z3486⟩⟩,⟨⟨⟨Z264,Z3756,Z264,Z264⟩,Z915,(R Z1762 u97 97),(R u116 (R u84 Z2692 84) 116)⟩,⟨⟨Z454,Z3962,Z454,Z454⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z2901⟩,⟨(R Z593 u92 92),Z1346,(R Z2274 u124 124),Z3320⟩,⟨Z771,Z1539,Z2412,Z3563⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3787,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z997 84),(R Z1842 u52 52),Z2760⟩,⟨⟨Z480,Z4025,Z480,Z480⟩,(R u84 Z1215 84),(R Z2141 u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R Z646 u69 69),Z1400,Z2329,Z3352⟩,⟨Z798,Z1557,Z2466,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,Z1565,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3805,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u116 (R u84 Z1012 84) 116),(R u116 Z1861 116),Z2769⟩,⟨⟨Z485,Z4032,Z485,Z485⟩,Z1222,Z2156,(R u57 Z3014 57)⟩,⟨Z652,Z1468,Z2339,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z851 65),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2541⟩,⟨⟨(R u71 Z369 71),Z3840,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1075 u69 69),(R u37 Z1915 37),Z2799⟩,⟨⟨(R Z519 u3 3),Z4106,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u121 Z1265 121),(R Z2219 u123 123),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z700,Z1506,Z2365,Z3443⟩⟩,⟨⟨⟨Z178,Z3713,Z178,Z178⟩,(R u84 Z894 84),(R Z1737 u33 33),(R Z2617 u52 52)⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1125,Z2029,Z2850⟩,⟨Z569,(R Z1313 u58 58),Z2251,(R u64 Z3272 64)⟩,⟨(R u71 Z742 71),Z1528,Z2382,Z3503⟩⟩,⟨⟨⟨Z285,Z3762,Z285,Z285⟩,(R (R Z938 u3 3) u20 20),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2722⟩,⟨⟨Z459,Z3979,Z459,Z459⟩,Z1182,(R Z2086 u33 33),(R u57 Z2922 57)⟩,⟨Z599,Z1365,(R u37 Z2284 37),Z3325⟩,⟨Z777,Z1544,Z2427,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,Z807,Z1577,Z2488⟩,⟨⟨(R u7 Z337 7),Z3825,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1025,(R u101 Z1891 101),Z2776⟩,⟨⟨Z491,Z4045,Z491,Z491⟩,(R u84 Z1226 84),(R Z2167 u122 122),(R u57 Z3110 57)⟩,⟨Z673,Z1472,Z2345,Z3388⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,Z859,Z1712,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z392 1),Z3861,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1083,(R u101 Z1934 101),Z2805⟩,⟨⟨Z526,Z4143,Z526,Z526⟩,(R u121 Z1274 121),Z2223,(R u64 Z3213 64)⟩,⟨Z704,Z1510,Z2369,Z3454⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3719,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z902 84),Z1755,(R u116 Z2676 116)⟩,⟨⟨Z443,Z3886,Z443,Z443⟩,Z1129,Z2053,Z2859⟩,⟨Z573,Z1331,Z2258,(R u64 Z3279 64)⟩,⟨Z758,Z1532,Z2394,Z3530⟩⟩,⟨⟨⟨Z289,Z3776,Z289,Z289⟩,(R u84 Z947 84),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2738 101)⟩,⟨⟨Z470,Z4013,Z470,Z470⟩,Z1197,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R Z620 u5 5),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u101 Z2304 101),Z3332⟩,⟨Z788,Z1548,(R u64 Z2438 64),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,Z811,(R u64 Z1610 64),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z343 7),Z3829,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1051,Z1905,Z2784⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,Z1235,Z2179,(R u57 Z3123 57)⟩,⟨Z678,(R Z1498 u125 125),Z2349,Z3410⟩⟩,⟨⟨⟨Z87,Z3675,Z87,Z87⟩,Z873,Z1726,Z2577⟩,⟨⟨Z410,Z3873,Z410,Z410⟩,Z1095,(R u101 Z1939 101),Z2813⟩,⟨⟨Z538,Z4151,Z538,Z538⟩,(R u121 Z1280 121),Z2228,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u7 Z719 7),Z1514,Z2373,Z3469⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3746,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z906 84),(R Z1759 u97 97),(R u116 (R u84 Z2683 84) 116)⟩,⟨⟨Z451,Z3945,Z451,Z451⟩,(R u7 Z1148 7),(R Z2059 u103 103),(R u116 Z2886 116)⟩,⟨Z579,(R Z1339 u122 122),Z2267,Z3317⟩,⟨Z764,Z1536,(R Z2408 u39 39),Z3536⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3783,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,Z1827,Z2754⟩,⟨⟨Z477,Z4017,Z477,Z477⟩,Z1210,Z2119,(R u121 Z2942 121)⟩,⟨Z628,(R (R Z1393 u95 95) u123 123),(R u101 Z2317 101),Z3338⟩,⟨Z795,Z1554,Z2462,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3653,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z840 65),(R u64 Z1619 64),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z364 71),Z3833,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1062,(R u37 Z1910 37),Z2794⟩,⟨⟨Z509,Z4064,Z509,Z509⟩,(R u57 Z1245 57),Z2195,(R Z3183 u58 58)⟩,⟨Z690,Z1502,Z2358,Z3433⟩⟩,⟨⟨⟨Z156,Z3707,Z156,Z156⟩,Z884,Z1730,Z2594⟩,⟨⟨(R u65 Z424 65),Z3877,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1102,Z2011,Z2837⟩,⟨⟨(R Z545 u67 67),Z4163,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1302,Z2236,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z728,Z1518,Z2378,Z3488⟩⟩,⟨⟨⟨Z267,Z3757,Z267,Z267⟩,Z917,(R Z1763 u97 97),(R (R u116 Z2694 116) u124 124)⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R Z2909 u128 128)⟩,⟨(R Z595 u92 92),Z1349,(R Z2275 u124 124),Z3321⟩,⟨Z772,Z1540,Z2414,Z3564⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3789,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z999 84),(R Z1843 u52 52),Z2764⟩,⟨⟨Z481,Z4026,Z481,Z481⟩,Z1217,(R Z2142 u58 58),(R u57 Z3010 57)⟩,⟨(R Z647 u69 69),Z1406,Z2330,Z3353⟩,⟨Z799,Z1558,Z2468,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
